//! CLI Command Router, Dynamic Metadata Registry & Typo Suggestion Engine
//!
//! Defines the canonical `CLI_SUBCOMMANDS` (`SUBCOMMANDS`), `GLOBAL_FLAGS`, `COMPILE_FLAGS`,
//! `CHECK_FLAGS`, `TRANSLATE_C_FLAGS`, `FMT_FLAGS`, `UPGRADE_FLAGS`, and `LSP_FLAGS` tables.
//!
//! Parses command-line arguments in a single pass, dispatches compilation, C11/C23 header translation,
//! formatting, LSP, upgrade, and check workflows, emits `E0001`–`E0006` diagnostics with stack-allocated
//! Levenshtein typo suggestions (`help: did you mean \`…\`?`), and renders monochrome help menus.

const std = @import("std");
const builtin = @import("builtin");
const mem = @import("../mem_foundation.zig");
const vfs = @import("../vfs_sourcemap.zig");
const style = @import("style.zig");
const box_draw = @import("box_draw.zig");
const init_scaffold = @import("init_scaffold.zig");
const diag = @import("../diag/diagnostic.zig");
const explain_cards = @import("../diag/explain_cards.zig");
const renderer = @import("../diag/renderer.zig");
const json_renderer = @import("../diag/json_renderer.zig");
const doc_engine = @import("../doc_engine.zig");
const bench_harness = @import("../bench/harness.zig");
const fmt_engine = @import("../fmt_engine.zig");
const lint_filter = @import("../lint_filter.zig");
const check_audit = @import("../check_audit.zig");
const upgrade_engine = @import("../upgrade_engine.zig");
const upgrade_rules = @import("../upgrade_rules.zig");
const lsp_server = @import("../lsp_server.zig");
const query_db = @import("../query_db.zig");
const codegen_abi = @import("../codegen_abi.zig");
const diff_oracle = @import("../diff_oracle.zig");
const c_frontend = @import("../c_frontend.zig");
const c_translate = @import("../c_translate.zig");
const syntax_arenas = @import("../syntax_arenas.zig");
const parser = @import("../parser.zig");
const symbol_resolver = @import("../symbol_resolver.zig");
const mir_sast = @import("../mir_sast.zig");
const pkg_manifest = @import("../pkg_manifest.zig");
const pkg_cache = @import("../pkg_cache.zig");
const pkg_resolver = @import("../pkg_resolver.zig");

const ColorMode = style.ColorMode;
const Glyphs = style.Glyphs;
const StyleConfig = style.StyleConfig;
const CardRenderer = box_draw.CardRenderer;
const CliDiagFormat = diag.CliDiagFormat;
const DiagnosticSink = diag.DiagnosticSink;
const DiagnosticRenderer = renderer.DiagnosticRenderer;
const JsonDiagRenderer = json_renderer.JsonDiagRenderer;

// ---------------------------------------- TYPES ----------------------------------------

/// Canonical CoreX CLI subcommand identifiers indexed 1-to-1 (alphabetically) into `SUBCOMMANDS`.
pub const SubcommandId = enum(u8) {
    /// `corex bench` – run statistical performance benchmarks and emit monochrome report tables (`0`).
    bench = 0,
    /// `corex build` – compile package or source file into a native or WebAssembly artifact (`1`).
    build = 1,
    /// `corex check` – run fast syntax, type, region, and SAST verification without codegen (`2`).
    check = 2,
    /// `corex doc` – query symbol signatures, inline error sets, contracts, and the LLM guide (`3`).
    doc = 3,
    /// `corex fmt` – format CoreX source files canonically using the lossless CST (`4`).
    fmt = 4,
    /// `corex init` – initialize a canonical CoreX package workspace (`5`).
    init = 5,
    /// `corex lsp` – start the CoreX Language Server Protocol (LSP) daemon over stdio (`6`).
    lsp = 6,
    /// `corex run` – compile and immediately execute a CoreX binary (`7`).
    run = 7,
    /// `corex test` – compile and execute unit, snapshot, and safety verification suites (`8`).
    @"test" = 8,
    /// `corex translate-c` – translate a C11/C23 header into canonical CoreX (`.cx`) bindings (`9`).
    translate_c = 9,
    /// `corex upgrade` – apply automated AST/CST migrations and machine-applicable fixes (`10`).
    upgrade = 10,

    /// Ergonomic identifier alias for `.@"test"`.
    pub const test_cmd: SubcommandId = .@"test";

    /// Returns the static `SubcommandDescriptor` for this `SubcommandId` in $O(1)$ time.
    pub inline fn asDescriptor(self: SubcommandId) SubcommandDescriptor {
        return SUBCOMMANDS[@backingInt(self)];
    }

    /// Returns the canonical CLI subcommand token string (e.g., `"build"`).
    pub inline fn asName(self: SubcommandId) []const u8 {
        return self.asDescriptor().name;
    }

    /// Resolves a CLI token string to its `SubcommandId` in $O(1)$ time via `SUBCOMMAND_NAME_MAP`.
    pub inline fn fromName(name_str: []const u8) ?SubcommandId {
        return SUBCOMMAND_NAME_MAP.get(name_str);
    }
};

/// Static metadata entry in `SUBCOMMANDS` driving both CLI dispatch and `corex --help`.
pub const SubcommandDescriptor = struct {
    /// Strongly typed subcommand enum tag.
    id: SubcommandId,
    /// Exact CLI subcommand token.
    name: []const u8,
    /// Positional argument synopsis for help rendering.
    usage: []const u8,
    /// Concise one-line summary displayed in `corex --help`.
    summary: []const u8,
};

/// Canonical global CLI option identifiers indexed 1-to-1 into `GLOBAL_FLAGS`.
pub const GlobalFlagId = enum(u8) {
    /// `-h` / `--help` – display help menu.
    help = 0,
    /// `-V` / `--version` – display toolchain version.
    version = 1,
    /// `--color=<when>` – configure terminal ANSI color output.
    color = 2,
};

/// Static metadata entry in `GLOBAL_FLAGS` driving both flag parsing and `corex --help`.
pub const GlobalFlagDescriptor = struct {
    /// Strongly typed global flag enum tag.
    id: GlobalFlagId,
    /// Optional short flag token (e.g., `"-h"`).
    short_flag: ?[]const u8,
    /// Canonical long flag token (e.g., `"--help"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<when>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex --help`.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex fmt` (`FMT_FLAGS`).
pub const FmtFlagId = enum(u8) {
    /// `--check` – verify formatting without writing files (`0`).
    check = 0,
    /// `--fix` – apply canonical identifier casing and missing `;` autofixes (`1`).
    fix = 1,
    /// `--internal-core` – permit direct `core.*` kernel imports without `E0218` (`2`).
    internal_core = 2,
};

/// Static metadata entry in `FMT_FLAGS` describing `corex fmt` flags.
pub const FmtFlagDescriptor = struct {
    /// Strongly typed `corex fmt` flag enum tag.
    id: FmtFlagId,
    /// Canonical long flag token (e.g., `"--check"`).
    long_flag: []const u8,
    /// Concise one-line summary.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex build` (`BUILD_FLAGS`).
pub const BuildFlagId = enum(u8) {
    /// `--explain=<code_or_slug>` – display rule contract and bad/good `.cx` rewrite card (`0`).
    explain = 0,
    /// `--format=<fmt>` – select diagnostic and artifact wire format (`1`).
    format = 1,
};

/// Static metadata entry in `BUILD_FLAGS` describing `corex build` flags.
pub const BuildFlagDescriptor = struct {
    /// Strongly typed `corex build` flag enum tag.
    id: BuildFlagId,
    /// Canonical long flag token (e.g., `"--format"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<fmt>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex build --help`.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex check` (`CHECK_FLAGS`).
pub const CheckFlagId = enum(u8) {
    /// `--caps` – render supply-chain package capability audit table (`0`).
    caps = 0,
    /// `--deny-warnings` – treat all compiler and lint warnings as fatal errors (`1`).
    deny_warnings = 1,
    /// `--disable=<rule,…>` – disable specific lint rules for this invocation (`2`).
    disable = 2,
    /// `--explain=<code_or_slug>` – display rule contract and bad/good `.cx` rewrite card (`3`).
    explain = 3,
    /// `--explain-caps[=<pkg[,cap]>]` – render shortest call-chain capability witnesses (`4`).
    explain_caps = 4,
    /// `--fix` – apply machine-applicable compiler and lint autofixes (`5`).
    fix = 5,
    /// `--fix-code=<code_or_slug,…>` – apply autofixes only for matching diagnostic codes/slugs (`6`).
    fix_code = 6,
    /// `--fix-unsafe` – apply both machine-applicable and unsafe (`MaybeIncorrect`) autofixes (`7`).
    fix_unsafe = 7,
    /// `--format=<fmt>` – select diagnostic wire output format (`8`).
    format = 8,
    /// `--only=<rule,…>` – run exclusively the specified lint rules (`9`).
    only = 9,
    /// `--unsafe-fixes` – include unsafe (`MaybeIncorrect`) autofixes when paired with `--fix` (`10`).
    unsafe_fixes = 10,
};

/// Static metadata entry in `CHECK_FLAGS` describing `corex check` flags.
pub const CheckFlagDescriptor = struct {
    /// Strongly typed `corex check` flag enum tag.
    id: CheckFlagId,
    /// Canonical long flag token (e.g., `"--caps"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"[=<pkg[,cap]>]"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex check --help`.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex upgrade` (`UPGRADE_FLAGS`).
pub const UpgradeFlagId = enum(u8) {
    /// `--accept-caps[=<cap,…>]` – authorize package capability escalations (`0`).
    accept_caps = 0,
    /// `--check` – verify conformance without writing files to disk (`1`).
    check = 1,
    /// `--explain=<rule_or_code>` – display rule rationale and before/after `.cx` examples (`2`).
    explain = 2,
    /// `--format=<fmt>` – select upgrade wire output format (`3`).
    format = 3,
    /// `--internal-core` – permit direct `core.*` kernel imports without `E0218` (`4`).
    internal_core = 4,
    /// `--list` – list all canonical Zero-Legacy upgrade rules (`5`).
    list = 5,
    /// `--max-errors=<n>` – cap maximum error diagnostics emitted (`6`).
    max_errors = 6,
    /// `--rule=<id,…>` – run only the specified comma-separated upgrade rule IDs (`7`).
    rule = 7,
};

/// Static metadata entry in `UPGRADE_FLAGS` describing `corex upgrade` flags.
pub const UpgradeFlagDescriptor = struct {
    /// Strongly typed `corex upgrade` flag enum tag.
    id: UpgradeFlagId,
    /// Canonical long flag token (e.g., `"--internal-core"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<rule>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex lsp` (`LSP_FLAGS`).
pub const LspFlagId = enum(u8) {
    /// `--internal-core` – permit direct `core.*` kernel imports without `E0218` (`0`).
    internal_core = 0,
    /// `--stdio` – communicate over JSON-RPC 2.0 standard input/output (`1`).
    stdio = 1,
};

/// Static metadata entry in `LSP_FLAGS` describing `corex lsp` flags.
pub const LspFlagDescriptor = struct {
    /// Strongly typed `corex lsp` flag enum tag.
    id: LspFlagId,
    /// Canonical long flag token (e.g., `"--stdio"`).
    long_flag: []const u8,
    /// Concise one-line summary displayed in `corex lsp --help`.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex test` (`TEST_FLAGS`).
pub const TestFlagId = enum(u8) {
    /// `--check-determinism` – verify bit-exact `ExecutionDigest` replay across repeated `--sim` runs (`0`).
    check_determinism = 0,
    /// `--explain=<code_or_slug>` – display rule contract and bad/good `.cx` rewrite card (`1`).
    explain = 1,
    /// `--filter=<pattern>` – run only `test` items whose name or module matches `<pattern>` (`2`).
    filter = 2,
    /// `--format=<fmt>` – select diagnostic and test failure wire format (`3`).
    format = 3,
    /// `--fuzz-input=<hex>` – deterministically replay a single hex-encoded counterexample (`4`).
    fuzz_input = 4,
    /// `--fuzz-max-len=<bytes>` – maximum mutated input byte length in `--fuzz` mode (`5`).
    fuzz_max_len = 5,
    /// `--fuzz-runs=<count>` – maximum fuzzing iterations to execute before exiting (`6`).
    fuzz_runs = 6,
    /// `--fuzz-shrink-time=<ms>` – post-crash shortlex shrinking time budget in milliseconds (`7`).
    fuzz_shrink_time = 7,
    /// `--fuzz-time=<ms>` – maximum total fuzzing duration in milliseconds (`8`).
    fuzz_time = 8,
    /// `--fuzz-timeout=<ms>` – per-iteration hang detection timeout in milliseconds (`9`).
    fuzz_timeout = 9,
    /// `--jobs=<n>` / `-j` – number of parallel test or fuzz worker threads (`10`).
    jobs = 10,
    /// `--seed=<u64>` – seed deterministic `context.rng_seed` PRNG (`11`).
    seed = 11,
    /// `--sim` – execute tests under deterministic simulation mode (`12`).
    sim = 12,
    /// `--sim-seeds=<count>` – number of deterministic `--sim` seeds to sweep (`13`).
    sim_seeds = 13,
    /// `--sim-strict` – promote `W0332` pointer-to-integer ASLR entropy warnings to errors (`14`).
    sim_strict = 14,
    /// `--update-snapshots` / `-u` – atomically update golden `.snap` files on mismatch (`15`).
    update_snapshots = 15,
};

/// Static metadata entry in `TEST_FLAGS` describing `corex test` flags.
pub const TestFlagDescriptor = struct {
    /// Strongly typed `corex test` flag enum tag.
    id: TestFlagId,
    /// Optional short flag token (e.g., `"-j"`, `"-u"`).
    short_flag: ?[]const u8 = null,
    /// Canonical long flag token (e.g., `"--sim"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<u64>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex test --help`.
    summary: []const u8,
};

/// Subcommand-specific CLI option identifiers for `corex bench` (`BENCH_FLAGS`).
pub const BenchFlagId = enum(u8) {
    /// `--baseline=<name>` – compare results against a saved benchmark baseline (`0`).
    baseline = 0,
    /// `--filter=<pattern>` – run only `bench` items whose name or module matches `<pattern>` (`1`).
    filter = 1,
    /// `--format=<table|json>` – select benchmark report output format (`2`).
    format = 2,
    /// `--measurement-ms=<ms>` – target measurement window per benchmark in milliseconds (`3`).
    measurement_ms = 3,
    /// `--min-iters=<count>` – minimum iterations per batch sample (`4`).
    min_iters = 4,
    /// `--quick` / `-q` – run fast inner-loop verification with reduced warmup and sample counts (`5`).
    quick = 5,
    /// `--sample-count=<count>` – number of batch timing samples to collect (`6`).
    sample_count = 6,
    /// `--save-baseline=<name>` – save benchmark results under baseline `<name>` (`7`).
    save_baseline = 7,
    /// `--warmup-ms=<ms>` – warmup duration before sampling in milliseconds (`8`).
    warmup_ms = 8,
};

/// Static metadata entry in `BENCH_FLAGS` describing `corex bench` flags.
pub const BenchFlagDescriptor = struct {
    /// Strongly typed `corex bench` flag enum tag.
    id: BenchFlagId,
    /// Optional short flag token (e.g., `"-q"`).
    short_flag: ?[]const u8 = null,
    /// Canonical long flag token (e.g., `"--warmup-ms"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<ms>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex bench --help`.
    summary: []const u8,
};

/// Report output format selectable via `corex bench --format=<table|json|csv>`.
pub const BenchReportFormat = enum(u8) {
    /// Monochrome Unicode box-drawing summary table (`table`, default).
    table = 0,
    /// Machine-readable JSON report (`json`).
    json = 1,
    /// Machine-readable RFC 4180 CSV report (`csv`).
    csv = 2,

    /// Parses `"table"`, `"json"`, or `"csv"` into a `BenchReportFormat`.
    pub fn parse(raw_format: []const u8) ?BenchReportFormat {
        if (std.mem.eql(u8, raw_format, "table")) {
            return .table;
        } else if (std.mem.eql(u8, raw_format, "json")) {
            return .json;
        } else if (std.mem.eql(u8, raw_format, "csv")) {
            return .csv;
        }
        return null;
    }

    /// Returns the canonical lowercase CLI token for `self`.
    pub inline fn asStr(self: BenchReportFormat) []const u8 {
        return switch (self) {
            .table => "table",
            .json => "json",
            .csv => "csv",
        };
    }
};

/// Subcommand-specific CLI option identifiers for `corex translate-c` (`TRANSLATE_C_FLAGS`).
pub const TranslateCFlagId = enum(u8) {
    /// `--define=<name[=val]>` / `-D` – define C preprocessor macro (`0`).
    define = 0,
    /// `--include-dir=<dir>` / `-I` – add C `#include` search directory (`1`).
    include_dir = 1,
    /// `--internal-core` – emit `use core.ffi.*` instead of `use cx.ffi.*` (`2`).
    internal_core = 2,
    /// `--output=<path>` / `-o` – write translated `.cx` bindings to `<path>` (`3`).
    output = 3,
    /// `--target=<triple>` – select target C ABI triple (`4`).
    target = 4,
};

/// Static metadata entry in `TRANSLATE_C_FLAGS` describing `corex translate-c` flags.
pub const TranslateCFlagDescriptor = struct {
    /// Strongly typed `corex translate-c` flag enum tag.
    id: TranslateCFlagId,
    /// Optional short flag token (e.g., `"-D"`, `"-I"`, `"-o"`).
    short_flag: ?[]const u8 = null,
    /// Canonical long flag token (e.g., `"--define"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<dir>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in `corex translate-c --help`.
    summary: []const u8,
};

/// Codegen backend family selectable via `--ofmt=<c|llvm>`.
pub const OutputFormat = enum(u8) {
    /// Tier A deterministic ISO C99 backend (`--ofmt=c`).
    c = 0,
    /// Tier B LLVM 20–23 backend (`--ofmt=llvm`, default).
    llvm = 1,

    /// Parses `"c"` or `"llvm"` into an `OutputFormat`.
    pub fn parse(raw_format: []const u8) ?OutputFormat {
        if (std.mem.eql(u8, raw_format, "c")) {
            return .c;
        } else if (std.mem.eql(u8, raw_format, "llvm")) {
            return .llvm;
        }
        return null;
    }
};

/// Subcommand-specific CLI option identifiers for compilation/verification subcommands (`COMPILE_FLAGS`).
pub const CompileFlagId = enum(u8) {
    /// `--comptime-limit=<steps>` – configure `MirVm` compile-time execution step budget (`0`).
    comptime_limit = 0,
    /// `--define=<name[=val]>` / `-D` – define C preprocessor macro for `@c_import` (`1`).
    define = 1,
    /// `--dev` – compile in fast development mode (`2`).
    dev = 2,
    /// `--diff-backends` – run 4-tier `MirVm` / C99 / LLVM differential oracle (`3`).
    diff_backends = 3,
    /// `--emit-c` – emit deterministic ISO C99 source text (`4`).
    emit_c = 4,
    /// `--emit-llvm` – emit deterministic LLVM 20–23 `.ll` IR text (`5`).
    emit_llvm = 5,
    /// `--emit-obj` – emit relocatable `.o` / `.obj` object file without linking (`6`).
    emit_obj = 6,
    /// `--features=<feat,…>` / `-F` – activate package feature flags (`7`).
    features = 7,
    /// `--frozen` – require up-to-date `corex.lock` and warm offline cache (`8`).
    frozen = 8,
    /// `--fuzz` – instrument output with `SanitizerCoverage` edge counters (`9`).
    fuzz = 9,
    /// `--include-dir=<dir>` / `-I` – add C `#include` search directory (`10`).
    include_dir = 10,
    /// `--internal-core` – permit direct `core.*` kernel imports without `E0218` (`11`).
    internal_core = 11,
    /// `--lib=<name_or_def>` / `-l` – link C library or `.def`/`.lib`/`.a` input (`12`).
    lib = 12,
    /// `--lib-dir=<dir>` / `-L` – add library search directory (`13`).
    lib_dir = 13,
    /// `--link=<auto|static|dynamic>` – configure binary linkage mode (`14`).
    link = 14,
    /// `--locked` – require `corex.lock` to match `corex.toml` without modifying lockfile (`15`).
    locked = 15,
    /// `--manifest-path=<path>` – explicit path to `corex.toml` or single-file `.cx` script (`16`).
    manifest_path = 16,
    /// `--max-errors=<n>` – cap maximum error diagnostics emitted before stopping (`17`).
    max_errors = 17,
    /// `--no-default-features` – do not activate the `default` feature on the target package (`18`).
    no_default_features = 18,
    /// `--offline` – resolve and build strictly from local `COREX_HOME` cache (`19`).
    offline = 19,
    /// `--ofmt=<c|llvm>` – select Tier A (`c`) or Tier B (`llvm`) codegen backend (`20`).
    ofmt = 20,
    /// `--output=<path>` / `-o` – write compiled artifact to `<path>` (`21`).
    output = 21,
    /// `--release` – compile in production release mode (`22`).
    release = 22,
    /// `--sast-strict` – emit `W0314` warnings on unproven bounds checks (`23`).
    sast_strict = 23,
    /// `--target=<triple>` – select cross-compilation target triple (`24`).
    target = 24,
    /// `--verify-checksums` – re-verify `BLAKE3` digests of all cached `.cxtree` and blob artifacts (`25`).
    verify_checksums = 25,
};

/// Static metadata entry in `COMPILE_FLAGS` describing `build`/`run`/`check`/`test` flags.
pub const CompileFlagDescriptor = struct {
    /// Strongly typed compilation flag enum tag.
    id: CompileFlagId,
    /// Optional short flag token (e.g., `"-D"`, `"-I"`, `"-l"`, `"-L"`, `"-o"`).
    short_flag: ?[]const u8 = null,
    /// Canonical long flag token (e.g., `"--comptime-limit"`).
    long_flag: []const u8,
    /// Optional value placeholder suffix (e.g., `"=<steps>"`).
    value_suffix: ?[]const u8 = null,
    /// Concise one-line summary displayed in subcommand `--help`.
    summary: []const u8,
};

/// Resolved subcommand execution payload carried inside `CommandAction.execute_subcommand`.
pub const ExecuteSubcommandAction = struct {
    /// Target subcommand to run.
    subcommand: SubcommandId,
    /// Slice of positional arguments allocated in `DiagnosticSink.arena`.
    positional_args: []const []const u8,
    /// Number of `positional_args` preceding `--` (remaining entries are `run_args`).
    pre_dash_arg_count: usize = 0,
    /// Arguments forwarded after `--` to child binary during `corex run`.
    run_args: []const []const u8 = &.{},
    /// Whether `--check` was passed (e.g., `corex fmt --check`).
    is_check_only: bool = false,
    /// Whether `--fix` was passed (e.g., `corex fmt --fix`).
    is_fix_mode: bool = false,
    /// Maximum `MirVm` compile-time execution step budget (`--comptime-limit`).
    comptime_step_limit: u64 = DEFAULT_COMPTIME_STEP_LIMIT,
    /// Whether `--release` optimization mode was selected (`false` for `--dev` default).
    is_release_mode: bool = false,
    /// Whether `--sast-strict` was passed to warn (`W0314`) on unproven bounds checks.
    is_sast_strict: bool = false,
    /// Whether `--diff-backends` 4-tier differential verification was enabled.
    is_diff_backends: bool = false,
    /// Whether `--emit-c` textual C99 emission was requested.
    is_emit_c: bool = false,
    /// Whether `--emit-llvm` textual LLVM `.ll` IR emission was requested.
    is_emit_llvm: bool = false,
    /// Whether `--emit-obj` relocatable object file emission was requested.
    is_emit_obj: bool = false,
    /// Whether `--fuzz` `SanitizerCoverage` instrumentation was requested.
    is_fuzz_enabled: bool = false,
    /// Whether `--internal-core` was passed to permit direct `core.*` kernel imports.
    is_internal_core: bool = false,
    /// Selected codegen backend family (`llvm` by default, or `c` with `--ofmt=c`).
    output_format: OutputFormat = .llvm,
    /// Selected binary linkage mode (`auto` by default, `static`, or `dynamic`).
    link_mode: codegen_abi.LinkMode = .auto,
    /// Arena-allocated `-D` / `--define` C preprocessor macro definitions.
    c_defines: []const c_frontend.MacroDefine = &.{},
    /// Arena-allocated `-I` / `--include-dir` C `#include` search directories.
    include_dirs: []const []const u8 = &.{},
    /// Arena-allocated `-l` / `--lib` C libraries or `.def`/`.lib`/`.a` inputs.
    extra_libs: []const []const u8 = &.{},
    /// Arena-allocated `-L` / `--lib-dir` library search directories.
    lib_dirs: []const []const u8 = &.{},
    /// Optional explicit output artifact path (`-o <path>` / `--output=<path>`).
    output_path: ?[]const u8 = null,
    /// Optional explicit target specification (`--target=<triple>`).
    target_spec: ?codegen_abi.TargetSpec = null,
    /// Arena-allocated `-F` / `--features` package feature tokens.
    features: []const []const u8 = &.{},
    /// Optional explicit `--manifest-path=<path>` pointing to `corex.toml` or `.cx` script.
    manifest_path: ?[]const u8 = null,
    /// Whether `--locked` (or `--frozen`) was passed.
    is_locked: bool = false,
    /// Whether `--offline` (or `--frozen`) was passed.
    is_offline: bool = false,
    /// Whether `--frozen` was passed.
    is_frozen: bool = false,
    /// Whether `--no-default-features` was passed.
    has_no_default_features: bool = false,
    /// Whether `--verify-checksums` was passed.
    is_verifying_checksums: bool = false,
    /// Whether `corex check --caps` was requested.
    is_check_caps: bool = false,
    /// Whether `corex check --deny-warnings` was requested.
    is_deny_warnings: bool = false,
    /// Whether `corex check --explain-caps` was requested.
    is_explain_caps: bool = false,
    /// Optional `[pkg]` selector extracted from `--explain-caps=<pkg[,cap]>`.
    explain_caps_pkg: ?[]const u8 = null,
    /// Optional `[cap]` filter extracted from `--explain-caps=<pkg[,cap]>`.
    explain_caps_cap: ?[]const u8 = null,
    /// Whether unsafe (`MaybeIncorrect`) lint fixes are enabled (`--fix-unsafe` or `--fix --unsafe-fixes`).
    allow_unsafe_fixes: bool = false,
    /// Ephemeral `--only` / `--disable` lint rule bitmasks passed to `corex check` (`DR-25` §3.3).
    cli_lint_filter: lint_filter.CliLintFilter = .{},
    /// Whether `corex upgrade --list` was requested.
    is_upgrade_list: bool = false,
    /// Optional rule ID passed to `corex upgrade --explain=<rule>`.
    upgrade_explain_rule: ?[]const u8 = null,
    /// Optional comma-separated rule IDs passed to `corex upgrade --rule=<id,…>`.
    upgrade_rule_csv: ?[]const u8 = null,
    /// Whether `corex upgrade --accept-caps[=<cap,…>]` was requested.
    has_accept_caps: bool = false,
    /// Optional comma-separated capability names passed to `--accept-caps=<cap,…>`.
    accept_caps_csv: ?[]const u8 = null,
    /// Whether `corex lsp --stdio` was requested (`true` by default).
    is_lsp_stdio: bool = true,
    /// Whether `corex test --sim` deterministic simulation mode was requested.
    is_sim_mode: bool = false,
    /// Optional explicit deterministic seed passed via `corex test --seed=<u64>`.
    sim_seed: ?u64 = null,
    /// Whether `corex test --check-determinism` bit-exact replay check was requested.
    is_check_determinism: bool = false,
    /// Whether `corex test --sim-strict` (`W0332` error promotion) was requested.
    is_sim_strict: bool = false,
    /// Whether `corex test --update-snapshots` / `-u` was requested.
    is_update_snapshots: bool = false,
    /// Optional substring filter passed via `corex test --filter=<pattern>`.
    test_filter: ?[]const u8 = null,
    /// Optional parallel worker thread count passed via `corex test --jobs=<n>` / `-j <n>`.
    test_jobs: ?u32 = null,
    /// Optional number of deterministic `--sim` seeds to sweep (`--sim-seeds=<count>`).
    sim_seeds: ?u32 = null,
    /// Optional maximum mutated byte length in `--fuzz` mode (`--fuzz-max-len=<bytes>`).
    fuzz_max_len: ?usize = null,
    /// Optional maximum fuzz iteration count (`--fuzz-runs=<count>`).
    fuzz_runs: ?u64 = null,
    /// Optional maximum total fuzz duration in milliseconds (`--fuzz-time=<ms>`).
    fuzz_time_ms: ?u64 = null,
    /// Optional per-iteration fuzz hang timeout in milliseconds (`--fuzz-timeout=<ms>`).
    fuzz_timeout_ms: ?u64 = null,
    /// Optional post-crash shortlex shrink budget in milliseconds (`--fuzz-shrink-time=<ms>`).
    fuzz_shrink_time_ms: ?u64 = null,
    /// Optional saved benchmark baseline comparison name (`--baseline=<name>`).
    bench_baseline: ?[]const u8 = null,
    /// Optional substring filter passed via `corex bench --filter=<pattern>`.
    bench_filter: ?[]const u8 = null,
    /// Selected benchmark report output format (`table` by default, or `json`).
    bench_format: BenchReportFormat = .table,
    /// Optional target measurement window per benchmark in milliseconds (`--measurement-ms=<ms>`).
    bench_measurement_ms: ?u64 = null,
    /// Optional minimum iterations per batch sample (`--min-iters=<count>`).
    bench_min_iters: ?u64 = null,
    /// Optional batch timing sample count (`--sample-count=<count>`).
    bench_sample_count: ?u32 = null,
    /// Optional baseline name under which benchmark results are saved (`--save-baseline=<name>`).
    bench_save_baseline: ?[]const u8 = null,
    /// Optional warmup duration before sampling in milliseconds (`--warmup-ms=<ms>`).
    bench_warmup_ms: ?u64 = null,
    /// Whether `corex bench --quick` / `-q` fast inner-loop sampling was requested.
    is_bench_quick: bool = false,
    /// Diagnostic and machine-readable wire output format (`pretty`, `ndjson`, `json`, or `sarif`).
    diag_format: CliDiagFormat = .pretty,
    /// Optional explicit `--max-errors=<N>` CLI cap (`null` uses format default; `0` = `1000`).
    max_errors_cli: ?u32 = null,
    /// Optional `--explain=<code_or_slug>` selector on `build`, `check`, or `test`.
    explain_selector: ?[]const u8 = null,
    /// `true` when `--fix-code=<codes_or_slugs>` restricted `corex check` autofixes.
    has_fix_code_filter: bool = false,
    /// 256-bit `DiagnosticCode` allowlist populated by `--fix-code`.
    fix_code_bitset: std.StaticBitSet(256) = std.StaticBitSet(256).empty,
    /// Optional lowercase hex byte string passed via `corex test --fuzz-input=<hex>`.
    fuzz_input_hex: ?[]const u8 = null,
    /// Raw subcommand arguments forwarded to `doc_engine.runDocCommand` or `init_scaffold.runInitCommand`.
    raw_subcommand_args: []const []const u8 = &.{},
};

/// Resolved CLI action produced by `parseArgs`.
pub const CommandAction = union(enum) {
    /// Render the global or subcommand-specific `--help` menu and exit `0`.
    show_help: ?SubcommandId,
    /// Render the `--version` banner and exit `0`.
    show_version: void,
    /// Execute the selected `subcommand` with remaining `positional_args`.
    execute_subcommand: ExecuteSubcommandAction,
    /// Invalid CLI invocation; errors have been emitted into `DiagnosticSink`.
    invalid: void,
};

/// Resolved `COREX_HOME` and `COREX_HERMETIC` environment variables (`DR-11` §3.5).
pub const ToolchainEnvConfig = struct {
    /// Owned `COREX_HOME` cache root directory path.
    corex_home_dir: []u8,
    /// `true` when `COREX_HERMETIC=1` is set (`--frozen` + `--offline` + zero ambient nondeterminism).
    is_hermetic: bool = false,

    /// Releases `corex_home_dir` back to `allocator`.
    pub fn deinit(self: *ToolchainEnvConfig, allocator: std.mem.Allocator) void {
        allocator.free(self.corex_home_dir);
        self.* = undefined;
    }
};

/// Result of parsing process command-line arguments via `parseArgs`.
pub const ParsedCommand = struct {
    /// Requested terminal color policy (`auto` by default).
    color_mode: ColorMode = .auto,
    /// Resolved command action to execute.
    action: CommandAction = .{ .show_help = null },
    /// Whether `--check` was passed on `corex fmt` or `corex upgrade`.
    is_check_only: bool = false,
    /// Whether `--fix` was passed on `corex fmt` or `corex check`.
    is_fix_mode: bool = false,
    /// Maximum `MirVm` compile-time execution step budget (`--comptime-limit`).
    comptime_step_limit: u64 = DEFAULT_COMPTIME_STEP_LIMIT,
    /// Whether `--release` optimization mode was selected (`false` for `--dev` default).
    is_release_mode: bool = false,
    /// Whether `--sast-strict` was passed on a compile/check subcommand.
    is_sast_strict: bool = false,
    /// Whether `--diff-backends` was passed on `corex test`.
    is_diff_backends: bool = false,
    /// Whether `--emit-c` was passed on a compile subcommand.
    is_emit_c: bool = false,
    /// Whether `--emit-llvm` was passed on a compile subcommand.
    is_emit_llvm: bool = false,
    /// Whether `--emit-obj` was passed on a compile subcommand.
    is_emit_obj: bool = false,
    /// Whether `--fuzz` was passed on a compile subcommand.
    is_fuzz_enabled: bool = false,
    /// Whether `--internal-core` was passed on a compile/check/translate-c/fmt/upgrade/lsp subcommand.
    is_internal_core: bool = false,
    /// Selected codegen backend family (`llvm` by default).
    output_format: OutputFormat = .llvm,
    /// Selected binary linkage mode (`auto` by default, `static`, or `dynamic`).
    link_mode: codegen_abi.LinkMode = .auto,
    /// Arena-allocated `-D` / `--define` C preprocessor macro definitions.
    c_defines: []const c_frontend.MacroDefine = &.{},
    /// Arena-allocated `-I` / `--include-dir` C `#include` search directories.
    include_dirs: []const []const u8 = &.{},
    /// Arena-allocated `-l` / `--lib` C libraries or `.def`/`.lib`/`.a` inputs.
    extra_libs: []const []const u8 = &.{},
    /// Arena-allocated `-L` / `--lib-dir` library search directories.
    lib_dirs: []const []const u8 = &.{},
    /// Optional explicit output path (`-o` / `--output`).
    output_path: ?[]const u8 = null,
    /// Optional explicit target specification (`--target`).
    target_spec: ?codegen_abi.TargetSpec = null,
    /// Arena-allocated `-F` / `--features` package feature tokens.
    features: []const []const u8 = &.{},
    /// Optional explicit `--manifest-path=<path>`.
    manifest_path: ?[]const u8 = null,
    /// Whether `--locked` (or `--frozen`) was passed.
    is_locked: bool = false,
    /// Whether `--offline` (or `--frozen`) was passed.
    is_offline: bool = false,
    /// Whether `--frozen` was passed.
    is_frozen: bool = false,
    /// Whether `--no-default-features` was passed.
    has_no_default_features: bool = false,
    /// Whether `--verify-checksums` was passed.
    is_verifying_checksums: bool = false,
    /// Whether `corex check --caps` was requested.
    is_check_caps: bool = false,
    /// Whether `corex check --deny-warnings` was requested.
    is_deny_warnings: bool = false,
    /// Whether `corex check --explain-caps` was requested.
    is_explain_caps: bool = false,
    /// Optional `[pkg]` selector extracted from `--explain-caps=<pkg[,cap]>`.
    explain_caps_pkg: ?[]const u8 = null,
    /// Optional `[cap]` filter extracted from `--explain-caps=<pkg[,cap]>`.
    explain_caps_cap: ?[]const u8 = null,
    /// Whether unsafe (`MaybeIncorrect`) lint fixes are enabled (`--fix-unsafe` or `--fix --unsafe-fixes`).
    allow_unsafe_fixes: bool = false,
    /// Ephemeral `--only` / `--disable` lint rule bitmasks passed to `corex check` (`DR-25` §3.3).
    cli_lint_filter: lint_filter.CliLintFilter = .{},
    /// Whether `corex upgrade --list` was requested.
    is_upgrade_list: bool = false,
    /// Optional rule ID passed to `corex upgrade --explain=<rule>`.
    upgrade_explain_rule: ?[]const u8 = null,
    /// Optional comma-separated rule IDs passed to `corex upgrade --rule=<id,…>`.
    upgrade_rule_csv: ?[]const u8 = null,
    /// Whether `corex upgrade --accept-caps[=<cap,…>]` was requested.
    has_accept_caps: bool = false,
    /// Optional comma-separated capability names passed to `--accept-caps=<cap,…>`.
    accept_caps_csv: ?[]const u8 = null,
    /// Whether `corex lsp --stdio` was requested (`true` by default).
    is_lsp_stdio: bool = true,
    /// Whether `corex test --sim` deterministic simulation mode was requested.
    is_sim_mode: bool = false,
    /// Optional explicit deterministic seed passed via `corex test --seed=<u64>`.
    sim_seed: ?u64 = null,
    /// Whether `corex test --check-determinism` bit-exact replay check was requested.
    is_check_determinism: bool = false,
    /// Whether `corex test --sim-strict` (`W0332` error promotion) was requested.
    is_sim_strict: bool = false,
    /// Whether `corex test --update-snapshots` / `-u` was requested.
    is_update_snapshots: bool = false,
    /// Optional substring filter passed via `corex test --filter=<pattern>`.
    test_filter: ?[]const u8 = null,
    /// Optional parallel worker thread count passed via `corex test --jobs=<n>` / `-j <n>`.
    test_jobs: ?u32 = null,
    /// Optional number of deterministic `--sim` seeds to sweep (`--sim-seeds=<count>`).
    sim_seeds: ?u32 = null,
    /// Optional maximum mutated byte length in `--fuzz` mode (`--fuzz-max-len=<bytes>`).
    fuzz_max_len: ?usize = null,
    /// Optional maximum fuzz iteration count (`--fuzz-runs=<count>`).
    fuzz_runs: ?u64 = null,
    /// Optional maximum total fuzz duration in milliseconds (`--fuzz-time=<ms>`).
    fuzz_time_ms: ?u64 = null,
    /// Optional per-iteration fuzz hang timeout in milliseconds (`--fuzz-timeout=<ms>`).
    fuzz_timeout_ms: ?u64 = null,
    /// Optional post-crash shortlex shrink budget in milliseconds (`--fuzz-shrink-time=<ms>`).
    fuzz_shrink_time_ms: ?u64 = null,
    /// Optional saved benchmark baseline comparison name (`--baseline=<name>`).
    bench_baseline: ?[]const u8 = null,
    /// Optional substring filter passed via `corex bench --filter=<pattern>`.
    bench_filter: ?[]const u8 = null,
    /// Selected benchmark report output format (`table` by default, or `json`).
    bench_format: BenchReportFormat = .table,
    /// Optional target measurement window per benchmark in milliseconds (`--measurement-ms=<ms>`).
    bench_measurement_ms: ?u64 = null,
    /// Optional minimum iterations per batch sample (`--min-iters=<count>`).
    bench_min_iters: ?u64 = null,
    /// Optional batch timing sample count (`--sample-count=<count>`).
    bench_sample_count: ?u32 = null,
    /// Optional baseline name under which benchmark results are saved (`--save-baseline=<name>`).
    bench_save_baseline: ?[]const u8 = null,
    /// Optional warmup duration before sampling in milliseconds (`--warmup-ms=<ms>`).
    bench_warmup_ms: ?u64 = null,
    /// Whether `corex bench --quick` / `-q` fast inner-loop sampling was requested.
    is_bench_quick: bool = false,
    /// Arguments passed after `--` (forwarded to the child executable on `corex run`).
    run_args: []const []const u8 = &.{},
    /// Diagnostic and machine-readable wire output format (`pretty`, `ndjson`, `json`, or `sarif`).
    diag_format: CliDiagFormat = .pretty,
    /// Detected subcommand (preserved even when `action == .invalid` for NDJSON/JSON `"cmd"` headers).
    diag_subcommand: ?SubcommandId = null,
    /// Optional explicit `--max-errors=<N>` CLI cap (`null` uses format default; `0` = `1000`).
    max_errors_cli: ?u32 = null,
    /// Optional `--explain=<code_or_slug>` selector on `build`, `check`, or `test`.
    explain_selector: ?[]const u8 = null,
    /// `true` when `--fix-code=<codes_or_slugs>` restricted `corex check` autofixes.
    has_fix_code_filter: bool = false,
    /// 256-bit `DiagnosticCode` allowlist populated by `--fix-code`.
    fix_code_bitset: std.StaticBitSet(256) = std.StaticBitSet(256).empty,
    /// Optional lowercase hex byte string passed via `corex test --fuzz-input=<hex>`.
    fuzz_input_hex: ?[]const u8 = null,
    /// Raw subcommand arguments forwarded to `doc_engine.runDocCommand` or `init_scaffold.runInitCommand`.
    raw_subcommand_args: []const []const u8 = &.{},
};

/// Outcome of parsing a `--fuzz-input=<hex>` counterexample payload.
pub const FuzzInputHexResult = union(enum) {
    /// Validated lowercase hexadecimal byte string (`<= MAX_FUZZ_REPLAY_HEX_CHARS`).
    ok: []const u8,
    /// Odd length or non-hexadecimal character encountered.
    invalid_hex: void,
    /// Hexadecimal byte string exceeds `MAX_FUZZ_REPLAY_HEX_CHARS` (`64 KiB`).
    exceeds_max_bytes: void,
};

/// Cross-file `.pretty` error cap and deferred truncation-footer state (`--max-errors`).
const PrettyErrorCapState = struct {
    /// Number of `.err` diagnostics rendered to `stderr_writer` so far (`<= max_errors`).
    emitted_errors: u32 = 0,
    /// Total excess `.err` diagnostics suppressed across all files in the run.
    truncated_errors: u32 = 0,
    /// Total diagnostics (`.err` or `.warning`) rendered so far (inserts blank separator line when `> 0`).
    rendered_diag_count: u32 = 0,
    /// `true` once any file sink or cross-file total reached `max_errors`.
    has_reached_limit: bool = false,
};

/// Key-value tuple entry used to populate `StaticStringMap(void)` tables at `comptime`.
const FlagVoidKv = struct { []const u8, void };

/// Streaming NDJSON v1, Batch JSON, and SARIF 2.1.0 output state shared across CLI command stages (`ADR-28A`).
const MachineOutputCollector = struct {
    /// General allocator owning batch JSON event buffers and copied metadata strings.
    allocator: std.mem.Allocator,
    /// Active non-pretty wire output format (`ndjson`, `json`, or `sarif`).
    format: CliDiagFormat,
    /// Canonical subcommand string (`"check"`, `"build"`, `"test"`, `"upgrade"`, or `"doc"`).
    cmd_name: []const u8,
    /// Destination `stdout` writer receiving pure JSON / NDJSON / SARIF bytes.
    stdout_writer: *std.Io.Writer,
    /// Outer `VfsSourceMap` living for the full `runCli` invocation.
    outer_source_map: *vfs.VfsSourceMap,
    /// Outer `StringInterner` living for the full `runCli` invocation.
    outer_interner: *mem.StringInterner,
    /// Monotonic start timestamp captured at `runCli` entry for `sum.ms`.
    start_ts: std.Io.Clock.Timestamp,
    /// Effective `--max-errors` cap governing emitted error diagnostics.
    max_errors: u32,
    /// `true` once the NDJSON `"k": "hdr"` line has been written to `stdout_writer`.
    has_emitted_ndjson_header: bool = false,
    /// Optional workspace or standalone package name (`owned`).
    pkg_name: ?[]u8 = null,
    /// Optional 64-bit simulation or fuzz PRNG seed (`"0x{X:0>16}"`).
    seed: ?u64 = null,
    /// Optional workspace root directory stripped from emitted POSIX relative paths (`owned`).
    workspace_root: ?[]u8 = null,
    /// Total unfixed `.err` diagnostics emitted into the stream.
    errors_emitted: u32 = 0,
    /// Total unfixed `.warning` diagnostics emitted into the stream.
    warnings_emitted: u32 = 0,
    /// Total excess `.err` diagnostics suppressed by `max_errors`.
    truncated_errors: u32 = 0,
    /// Cursor tracking already-emitted diagnostics in `runCli`'s outer `DiagnosticSink`.
    outer_sink_cursor: usize = 0,
    /// Cursor tracking already-folded `truncated_error_count` in `runCli`'s outer `DiagnosticSink`.
    outer_sink_truncated: u32 = 0,
    /// Total autofixes or upgrade edits applied (`sum.fixed`).
    fixed_count: u32 = 0,
    /// Optional count of passed test items (`corex test`).
    passed_tests: ?u32 = null,
    /// Optional count of failed test items (`corex test`).
    failed_tests: ?u32 = null,
    /// Pre-serialized JSON event objects (without trailing `\n`) accumulated for `--format=json`.
    batch_raw_events: std.ArrayListUnmanaged([]u8) = .empty,
    /// Deep-cloned diagnostics (with `TextEdit.replacement_id` re-interned into `outer_interner`) for `--format=sarif`.
    sarif_sink: DiagnosticSink,

    /// Initializes a `MachineOutputCollector` starting monotonic timing via `io`.
    fn init(
        allocator: std.mem.Allocator,
        io: std.Io,
        format: CliDiagFormat,
        cmd_name: []const u8,
        stdout_writer: *std.Io.Writer,
        outer_source_map: *vfs.VfsSourceMap,
        outer_interner: *mem.StringInterner,
        max_errors: u32,
        seed: ?u64,
    ) MachineOutputCollector {
        return .{
            .allocator = allocator,
            .format = format,
            .cmd_name = cmd_name,
            .stdout_writer = stdout_writer,
            .outer_source_map = outer_source_map,
            .outer_interner = outer_interner,
            .start_ts = std.Io.Clock.Timestamp.now(io, .awake),
            .max_errors = max_errors,
            .seed = seed,
            .sarif_sink = DiagnosticSink.initWithLimit(allocator, std.math.maxInt(u32)),
        };
    }

    /// Releases owned batch JSON strings, metadata buffers, and `sarif_sink`.
    fn deinit(self: *MachineOutputCollector) void {
        if (self.pkg_name) |pkg_buf| self.allocator.free(pkg_buf);
        if (self.workspace_root) |ws_buf| self.allocator.free(ws_buf);
        for (self.batch_raw_events.items) |raw_obj| self.allocator.free(raw_obj);
        self.batch_raw_events.deinit(self.allocator);
        self.sarif_sink.deinit();
        self.* = undefined;
    }

    /// Updates `(pkg_name, workspace_root, seed)` metadata lazily prior to NDJSON/JSON header emission.
    fn setMetadata(
        self: *MachineOutputCollector,
        pkg_opt: ?[]const u8,
        workspace_root_opt: ?[]const u8,
        seed_opt: ?u64,
    ) !void {
        if (pkg_opt) |pkg_str| {
            if (pkg_str.len > 0) {
                if (self.pkg_name) |old_pkg| self.allocator.free(old_pkg);
                self.pkg_name = try self.allocator.dupe(u8, pkg_str);
            }
        }
        if (workspace_root_opt) |ws_str| {
            if (ws_str.len > 0) {
                if (self.workspace_root) |old_ws| self.allocator.free(old_ws);
                self.workspace_root = try self.allocator.dupe(u8, ws_str);
            }
        }
        if (seed_opt) |seed_val| {
            self.seed = seed_val;
        }
    }

    /// Constructs a `JsonDiagRenderer` bound to `active_source_map` and `active_interner`.
    fn makeRenderer(
        self: *const MachineOutputCollector,
        active_source_map: ?*vfs.VfsSourceMap,
        active_interner: ?*const mem.StringInterner,
    ) JsonDiagRenderer {
        return JsonDiagRenderer.init(
            active_source_map orelse self.outer_source_map,
            active_interner orelse self.outer_interner,
            self.workspace_root,
        );
    }

    /// Writes the NDJSON v1 `"k": "hdr"` line once on `stdout_writer`.
    fn ensureNdjsonHeader(self: *MachineOutputCollector) !void {
        if (self.format != .ndjson or self.has_emitted_ndjson_header) return;
        self.has_emitted_ndjson_header = true;
        try self.makeRenderer(null, null).writeStreamHeader(self.stdout_writer, .{
            .cmd = self.cmd_name,
            .pkg = self.pkg_name,
            .seed = self.seed,
        });
    }

    /// Clones `diag_item` into `sarif_sink`, re-interning `TextEdit.replacement_id` strings into `outer_interner`.
    fn appendClonedSarifDiag(
        self: *MachineOutputCollector,
        diag_item: diag.Diagnostic,
        active_interner: ?*const mem.StringInterner,
    ) !void {
        const before_len = self.sarif_sink.diagnostics.items.len;
        try self.sarif_sink.emit(diag_item);
        if (self.sarif_sink.diagnostics.items.len <= before_len) return;
        const src_interner = active_interner orelse return;
        if (src_interner == self.outer_interner) return;

        const cloned_ptr = &self.sarif_sink.diagnostics.items[self.sarif_sink.diagnostics.items.len - 1];
        if (cloned_ptr.suggestions.len == 0) return;
        const arena_alloc = self.sarif_sink.arena.asAllocator();
        const mut_fixes = try arena_alloc.alloc(diag.SuggestedFix, cloned_ptr.suggestions.len);
        for (cloned_ptr.suggestions, 0..) |fix_item, fix_i| {
            const mut_edits = try arena_alloc.alloc(diag.TextEdit, fix_item.edits.len);
            for (fix_item.edits, 0..) |edit_item, edit_i| {
                var updated_edit = edit_item;
                if (!edit_item.replacement_id.isNone() and edit_item.replacement_id.asInt() < src_interner.countStrings()) {
                    updated_edit.replacement_id = try self.outer_interner.intern(src_interner.get(edit_item.replacement_id));
                } else {
                    updated_edit.replacement_id = .empty;
                }
                mut_edits[edit_i] = updated_edit;
            }
            mut_fixes[fix_i] = .{
                .message = fix_item.message,
                .applicability = fix_item.applicability,
                .priority = fix_item.priority,
                .edits = mut_edits,
            };
        }
        cloned_ptr.suggestions = mut_fixes;
    }

    /// Emits `"fixed": true` audit diagnostics using each entry's exact pass-local pre-patch source coordinates.
    fn emitFixedAuditDiags(
        self: *MachineOutputCollector,
        fixed_entries: []const check_audit.FixedAuditEntry,
        active_source_map: ?*vfs.VfsSourceMap,
        active_interner: ?*const mem.StringInterner,
        applied_fix_count: u32,
    ) !void {
        self.fixed_count +|= applied_fix_count;
        if (self.format == .sarif or fixed_entries.len == 0) return;

        var line_index_cache: std.AutoHashMapUnmanaged(usize, vfs.LineIndex) = .empty;
        defer {
            var val_it = line_index_cache.valueIterator();
            while (val_it.next()) |cached_idx| cached_idx.deinit(self.allocator);
            line_index_cache.deinit(self.allocator);
        }

        for (fixed_entries) |audit_entry| {
            const fixed_item = audit_entry.diag;
            if (fixed_item.severity != .err and fixed_item.severity != .warning) continue;

            var jrend = self.makeRenderer(active_source_map, active_interner);
            var stack_overrides: [8]json_renderer.SourceOverride = undefined;
            var dynamic_map: std.AutoHashMapUnmanaged(u32, json_renderer.SourceOverride) = .empty;
            defer dynamic_map.deinit(self.allocator);

            if (audit_entry.pass_snapshots.len <= stack_overrides.len) {
                for (audit_entry.pass_snapshots, 0..) |snap_item, snap_i| {
                    const cache_key = @intFromPtr(snap_item.source.ptr);
                    const gop = try line_index_cache.getOrPut(self.allocator, cache_key);
                    if (!gop.found_existing) {
                        gop.value_ptr.* = try vfs.LineIndex.build(self.allocator, snap_item.source);
                    }
                    stack_overrides[snap_i] = .{
                        .file_id = snap_item.file_id,
                        .source = snap_item.source,
                        .line_index = gop.value_ptr.*,
                    };
                }
                jrend.source_overrides = stack_overrides[0..audit_entry.pass_snapshots.len];
            } else {
                try dynamic_map.ensureTotalCapacity(self.allocator, @intCast(audit_entry.pass_snapshots.len));
                for (audit_entry.pass_snapshots) |snap_item| {
                    const cache_key = @intFromPtr(snap_item.source.ptr);
                    const gop = try line_index_cache.getOrPut(self.allocator, cache_key);
                    if (!gop.found_existing) {
                        gop.value_ptr.* = try vfs.LineIndex.build(self.allocator, snap_item.source);
                    }
                    try dynamic_map.put(self.allocator, snap_item.file_id.asInt(), .{
                        .file_id = snap_item.file_id,
                        .source = snap_item.source,
                        .line_index = gop.value_ptr.*,
                    });
                }
                jrend.source_override_map = &dynamic_map;
            }

            if (self.format == .ndjson) {
                try self.ensureNdjsonHeader();
                _ = try jrend.writeDiagnosticEvent(self.stdout_writer, fixed_item);
            } else if (self.format == .json) {
                var alloc_writer = std.Io.Writer.Allocating.init(self.allocator);
                errdefer alloc_writer.deinit();
                if (try jrend.writeDiagnosticEventObject(&alloc_writer.writer, fixed_item)) {
                    const owned_slice = try alloc_writer.toOwnedSlice();
                    errdefer self.allocator.free(owned_slice);
                    try self.batch_raw_events.append(self.allocator, owned_slice);
                } else {
                    alloc_writer.deinit();
                }
            }
        }
    }

    /// Emits a single live `.err` or `.warning` diagnostic while enforcing `max_errors` and tracking `truncated_errors`.
    fn emitDiagnostic(
        self: *MachineOutputCollector,
        diag_item: diag.Diagnostic,
        active_source_map: ?*vfs.VfsSourceMap,
        active_interner: ?*const mem.StringInterner,
    ) !void {
        if (diag_item.severity == .err) {
            if (self.errors_emitted >= self.max_errors) {
                self.truncated_errors +|= 1;
                return;
            }
            self.errors_emitted +|= 1;
        } else if (diag_item.severity == .warning) {
            self.warnings_emitted +|= 1;
        } else {
            return;
        }

        const jrend = self.makeRenderer(active_source_map, active_interner);
        switch (self.format) {
            .pretty => {},
            .ndjson => {
                try self.ensureNdjsonHeader();
                _ = try jrend.writeDiagnosticEvent(self.stdout_writer, diag_item);
            },
            .json => {
                var alloc_writer = std.Io.Writer.Allocating.init(self.allocator);
                errdefer alloc_writer.deinit();
                if (try jrend.writeDiagnosticEventObject(&alloc_writer.writer, diag_item)) {
                    const owned_slice = try alloc_writer.toOwnedSlice();
                    errdefer self.allocator.free(owned_slice);
                    try self.batch_raw_events.append(self.allocator, owned_slice);
                } else {
                    alloc_writer.deinit();
                }
            },
            .sarif => {
                try self.appendClonedSarifDiag(diag_item, active_interner);
            },
        }
    }

    /// Emits all diagnostics in `sink_ptr` and folds `sink_ptr.truncated_error_count` into `truncated_errors`.
    fn emitSink(
        self: *MachineOutputCollector,
        sink_ptr: *const DiagnosticSink,
        active_source_map: ?*vfs.VfsSourceMap,
        active_interner: ?*const mem.StringInterner,
    ) !void {
        for (sink_ptr.asSlice()) |diag_item| {
            try self.emitDiagnostic(diag_item, active_source_map, active_interner);
        }
        self.truncated_errors +|= sink_ptr.truncated_error_count;
    }

    /// Incrementally emits newly appended diagnostics from `runCli`'s outer `sink_ptr` without mutating `sink_ptr`.
    fn emitOuterSinkIncremental(
        self: *MachineOutputCollector,
        sink_ptr: *const DiagnosticSink,
        active_source_map: ?*vfs.VfsSourceMap,
        active_interner: ?*const mem.StringInterner,
    ) !void {
        const all_items = sink_ptr.asSlice();
        if (self.outer_sink_cursor < all_items.len) {
            for (all_items[self.outer_sink_cursor..]) |diag_item| {
                try self.emitDiagnostic(diag_item, active_source_map, active_interner);
            }
            self.outer_sink_cursor = all_items.len;
        }
        if (sink_ptr.truncated_error_count > self.outer_sink_truncated) {
            self.truncated_errors +|= (sink_ptr.truncated_error_count - self.outer_sink_truncated);
            self.outer_sink_truncated = sink_ptr.truncated_error_count;
        }
    }

    /// Emits a `corex build` `"k": "artifact"` record.
    fn recordArtifact(self: *MachineOutputCollector, file_path: []const u8, target_triple: []const u8) !void {
        const jrend = self.makeRenderer(null, null);
        const event: json_renderer.ArtifactEvent = .{ .file = file_path, .target = target_triple };
        if (self.format == .ndjson) {
            try self.ensureNdjsonHeader();
            try jrend.writeArtifactEvent(self.stdout_writer, event);
        } else if (self.format == .json) {
            var alloc_writer = std.Io.Writer.Allocating.init(self.allocator);
            errdefer alloc_writer.deinit();
            try jrend.writeArtifactEventObject(&alloc_writer.writer, event);
            const owned_slice = try alloc_writer.toOwnedSlice();
            errdefer self.allocator.free(owned_slice);
            try self.batch_raw_events.append(self.allocator, owned_slice);
        }
    }

    /// Emits a `corex upgrade` `"k": "upgraded"` record and increments `fixed_count`.
    fn recordUpgrade(
        self: *MachineOutputCollector,
        file_path: []const u8,
        rules_slice: []const []const u8,
        edits_applied: u32,
    ) !void {
        const clamped_edits = @max(edits_applied, 1);
        self.fixed_count +|= clamped_edits;
        const jrend = self.makeRenderer(null, null);
        const event: json_renderer.UpgradeEvent = .{
            .file = file_path,
            .rules = rules_slice,
            .edits_applied = clamped_edits,
        };
        if (self.format == .ndjson) {
            try self.ensureNdjsonHeader();
            try jrend.writeUpgradeEvent(self.stdout_writer, event);
        } else if (self.format == .json) {
            var alloc_writer = std.Io.Writer.Allocating.init(self.allocator);
            errdefer alloc_writer.deinit();
            try jrend.writeUpgradeEventObject(&alloc_writer.writer, event);
            const owned_slice = try alloc_writer.toOwnedSlice();
            errdefer self.allocator.free(owned_slice);
            try self.batch_raw_events.append(self.allocator, owned_slice);
        }
    }

    /// Emits a pre-normalized `cx.test` IPC JSON object (`owned_json_obj`, taking ownership in `.json` mode).
    fn recordRawJsonEventOwned(self: *MachineOutputCollector, owned_json_obj: []u8) !void {
        if (self.format == .ndjson) {
            defer self.allocator.free(owned_json_obj);
            try self.ensureNdjsonHeader();
            try self.stdout_writer.writeAll(owned_json_obj);
            try self.stdout_writer.writeByte('\n');
        } else if (self.format == .json) {
            try self.batch_raw_events.append(self.allocator, owned_json_obj);
        } else {
            self.allocator.free(owned_json_obj);
        }
    }

    /// Emits a fallback `TestFailureEvent` (`"k": "test_fail"`) when a runner fails without IPC frames.
    fn recordTestFailure(
        self: *MachineOutputCollector,
        event: json_renderer.TestFailureEvent,
        active_source_map: ?*vfs.VfsSourceMap,
    ) !void {
        const jrend = self.makeRenderer(active_source_map, null);
        if (self.format == .ndjson) {
            try self.ensureNdjsonHeader();
            try jrend.writeTestFailureEvent(self.stdout_writer, event);
        } else if (self.format == .json) {
            var alloc_writer = std.Io.Writer.Allocating.init(self.allocator);
            errdefer alloc_writer.deinit();
            try jrend.writeTestFailureEventObject(&alloc_writer.writer, event);
            const owned_slice = try alloc_writer.toOwnedSlice();
            errdefer self.allocator.free(owned_slice);
            try self.batch_raw_events.append(self.allocator, owned_slice);
        } else if (self.format == .sarif) {
            try self.sarif_sink.emit(.{
                .code = .e0007_codegen_backend_failure,
                .severity = .err,
                .message = event.msg orelse event.test_name,
            });
        }
    }

    /// Emits a fallback `FuzzFailureEvent` (`"k": "fuzz_fail"`) when a fuzz runner fails without IPC frames.
    fn recordFuzzFailure(
        self: *MachineOutputCollector,
        event: json_renderer.FuzzFailureEvent,
        active_source_map: ?*vfs.VfsSourceMap,
    ) !void {
        const jrend = self.makeRenderer(active_source_map, null);
        if (self.format == .ndjson) {
            try self.ensureNdjsonHeader();
            try jrend.writeFuzzFailureEvent(self.stdout_writer, event);
        } else if (self.format == .json) {
            var alloc_writer = std.Io.Writer.Allocating.init(self.allocator);
            errdefer alloc_writer.deinit();
            try jrend.writeFuzzFailureEventObject(&alloc_writer.writer, event);
            const owned_slice = try alloc_writer.toOwnedSlice();
            errdefer self.allocator.free(owned_slice);
            try self.batch_raw_events.append(self.allocator, owned_slice);
        } else if (self.format == .sarif) {
            try self.sarif_sink.emit(.{
                .code = .e0007_codegen_backend_failure,
                .severity = .err,
                .message = event.msg orelse event.test_name,
            });
        }
    }

    /// Records final `(passed, failed)` counts for `corex test` summary emission.
    fn setTestCounts(self: *MachineOutputCollector, passed_count: u32, failed_count: u32) void {
        self.passed_tests = passed_count;
        self.failed_tests = failed_count;
    }

    /// Finalizes the NDJSON `"k": "sum"` line, batch JSON envelope, or SARIF 2.1.0 report onto `stdout_writer`.
    fn finish(self: *MachineOutputCollector, io: std.Io, force_fail: bool) !void {
        const end_ts = std.Io.Clock.Timestamp.now(io, .awake);
        const raw_ns = self.start_ts.durationTo(end_ts).raw.nanoseconds;
        const elapsed_ns: u64 = @intCast(@max(@as(i96, 0), raw_ns));
        const is_ok = !force_fail and self.errors_emitted == 0 and (self.failed_tests orelse 0) == 0;
        const summary: json_renderer.StreamSummary = .{
            .ok = is_ok,
            .errors = self.errors_emitted,
            .warnings = self.warnings_emitted,
            .fixed = self.fixed_count,
            .passed = self.passed_tests,
            .failed = self.failed_tests,
            .truncated = self.truncated_errors,
            .elapsed_ns = elapsed_ns,
        };
        const header: json_renderer.StreamHeader = .{
            .cmd = self.cmd_name,
            .pkg = self.pkg_name,
            .seed = self.seed,
        };
        const jrend = self.makeRenderer(null, null);
        switch (self.format) {
            .pretty => {},
            .ndjson => {
                try self.ensureNdjsonHeader();
                try jrend.writeStreamSummary(self.stdout_writer, summary);
            },
            .json => {
                const stream_events = try self.allocator.alloc(
                    json_renderer.StreamEvent,
                    self.batch_raw_events.items.len,
                );
                defer self.allocator.free(stream_events);
                for (self.batch_raw_events.items, 0..) |raw_obj, idx| {
                    stream_events[idx] = .{ .raw_json_object = raw_obj };
                }
                try jrend.writeBatchJsonEnvelope(
                    self.stdout_writer,
                    header,
                    &.{},
                    &.{},
                    stream_events,
                    summary,
                );
            },
            .sarif => {
                try jrend.writeSarifReport(
                    self.stdout_writer,
                    self.sarif_sink.asSlice(),
                    COREX_VERSION,
                );
            },
        }
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage 0 toolchain version string.
pub const COREX_VERSION: []const u8 = "0.1.0-dev";
/// Default compile-time virtual machine instruction step fuel budget (`DR-05` Section 3.3).
pub const DEFAULT_COMPTIME_STEP_LIMIT: u64 = 10_000_000;
/// Maximum Levenshtein edit distance eligible for typo suggestions.
pub const MAX_EDIT_DISTANCE: usize = 2;

/// Canonical alphabetical subcommand table (`PLAN.md` Phase 8 & `AGENTS.md` Section 6).
pub const SUBCOMMANDS = [_]SubcommandDescriptor{
    .{
        .id = .bench,
        .name = "bench",
        .usage = "[filter]",
        .summary = "Run statistical performance benchmarks and emit monochrome report tables",
    },
    .{
        .id = .build,
        .name = "build",
        .usage = "[path]",
        .summary = "Compile a CoreX package or source file into a native or WebAssembly artifact",
    },
    .{
        .id = .check,
        .name = "check",
        .usage = "[path…]",
        .summary = "Run fast syntax, type, region, and SAST verification without codegen",
    },
    .{
        .id = .doc,
        .name = "doc",
        .usage = "[symbol]",
        .summary = "Query symbol signatures, inline error sets, contracts, and the LLM guide",
    },
    .{
        .id = .fmt,
        .name = "fmt",
        .usage = "[path…]",
        .summary = "Format CoreX source files canonically using the lossless CST",
    },
    .{
        .id = .init,
        .name = "init",
        .usage = "[name]",
        .summary = "Initialize a canonical CoreX package workspace in <5 ms",
    },
    .{
        .id = .lsp,
        .name = "lsp",
        .usage = "",
        .summary = "Start the CoreX Language Server Protocol (LSP) daemon over stdio",
    },
    .{
        .id = .run,
        .name = "run",
        .usage = "[path] [-- args…]",
        .summary = "Compile and immediately execute a CoreX binary",
    },
    .{
        .id = .@"test",
        .name = "test",
        .usage = "[filter]",
        .summary = "Compile and execute unit, snapshot, and safety verification suites",
    },
    .{
        .id = .translate_c,
        .name = "translate-c",
        .usage = "<header.h>",
        .summary = "Translate a C11/C23 header into canonical CoreX (.cx) bindings",
    },
    .{
        .id = .upgrade,
        .name = "upgrade",
        .usage = "[path…]",
        .summary = "Apply automated AST/CST migrations and machine-applicable fixes",
    },
};

/// Canonical alias for the alphabetical `SUBCOMMANDS` registry.
pub const CLI_SUBCOMMANDS = SUBCOMMANDS;

/// Canonical alphabetical `corex doc` option table (`DR-28` `ADR-28B` & `ADR-28C`).
pub const DOC_FLAGS = doc_engine.DOC_FLAGS;

/// Canonical alphabetical `corex init` option table (`DR-28` `ADR-28C`).
pub const INIT_FLAGS = init_scaffold.INIT_FLAGS;

/// $O(1)$ compile-time lookup table mapping CLI subcommand tokens to `SubcommandId`.
const SUBCOMMAND_NAME_MAP = std.StaticStringMap(SubcommandId).initComptime(blk: {
    var entries: [SUBCOMMANDS.len]struct { []const u8, SubcommandId } = undefined;
    for (SUBCOMMANDS, 0..) |descriptor, i| {
        entries[i] = .{ descriptor.name, descriptor.id };
    }
    break :blk entries;
});

/// Canonical global option table (`phase0_spec.md` Section 9.1).
pub const GLOBAL_FLAGS = [_]GlobalFlagDescriptor{
    .{
        .id = .help,
        .short_flag = "-h",
        .long_flag = "--help",
        .value_suffix = null,
        .summary = "Display this help menu or subcommand documentation",
    },
    .{
        .id = .version,
        .short_flag = "-V",
        .long_flag = "--version",
        .value_suffix = null,
        .summary = "Display the CoreX toolchain version",
    },
    .{
        .id = .color,
        .short_flag = null,
        .long_flag = "--color",
        .value_suffix = "=<when>",
        .summary = "Configure terminal ANSI color output (default: auto)",
    },
};

/// Canonical `corex fmt` option table (`DR-14` Section 1.5 & `DR-21` `ADR-21B`).
pub const FMT_FLAGS = [_]FmtFlagDescriptor{
    .{
        .id = .check,
        .long_flag = "--check",
        .summary = "Verify that source files are formatted without writing changes to disk",
    },
    .{
        .id = .fix,
        .long_flag = "--fix",
        .summary = "Apply canonical identifier casing and missing semicolon autofixes",
    },
    .{
        .id = .internal_core,
        .long_flag = "--internal-core",
        .summary = "Permit direct `core.*` kernel imports without `E0218`",
    },
};

/// Canonical alphabetical `corex build` option table (`DR-28` `ADR-28A`).
pub const BUILD_FLAGS = [_]BuildFlagDescriptor{
    .{
        .id = .explain,
        .long_flag = "--explain",
        .value_suffix = "=<code_or_slug>",
        .summary = "Display rule contract and violating vs. canonical `.cx` examples",
    },
    .{
        .id = .format,
        .long_flag = "--format",
        .value_suffix = "=<fmt>",
        .summary = "Select wire output format: pretty, ndjson, json, sarif (default: pretty)",
    },
};

/// Canonical alphabetical `corex check` option table (`DR-14`, `DR-17`, `DR-25` §3.3, & `DR-28` `ADR-28A`).
pub const CHECK_FLAGS = [_]CheckFlagDescriptor{
    .{
        .id = .caps,
        .long_flag = "--caps",
        .summary = "Render supply-chain package capability audit table (DR-17)",
    },
    .{
        .id = .deny_warnings,
        .long_flag = "--deny-warnings",
        .summary = "Treat all compiler and lint warnings as fatal errors",
    },
    .{
        .id = .disable,
        .long_flag = "--disable",
        .value_suffix = "=<rule,…>",
        .summary = "Disable specific lint rules (`kebab-case` slug or `W0xxx` code)",
    },
    .{
        .id = .explain,
        .long_flag = "--explain",
        .value_suffix = "=<code_or_slug>",
        .summary = "Display rule contract and violating vs. canonical `.cx` examples",
    },
    .{
        .id = .explain_caps,
        .long_flag = "--explain-caps",
        .value_suffix = "[=<pkg[,cap]>]",
        .summary = "Render shortest call-chain witnesses for package capabilities",
    },
    .{
        .id = .fix,
        .long_flag = "--fix",
        .summary = "Apply machine-applicable compiler and lint autofixes",
    },
    .{
        .id = .fix_code,
        .long_flag = "--fix-code",
        .value_suffix = "=<code_or_slug,…>",
        .summary = "Apply autofixes restricted to matching diagnostic codes or lint slugs",
    },
    .{
        .id = .fix_unsafe,
        .long_flag = "--fix-unsafe",
        .summary = "Apply both machine-applicable and unsafe (`MaybeIncorrect`) autofixes",
    },
    .{
        .id = .format,
        .long_flag = "--format",
        .value_suffix = "=<fmt>",
        .summary = "Select wire output format: pretty, ndjson, json, sarif (default: pretty)",
    },
    .{
        .id = .only,
        .long_flag = "--only",
        .value_suffix = "=<rule,…>",
        .summary = "Run exclusively the specified lint rules (`kebab-case` slug or `W0xxx`)",
    },
    .{
        .id = .unsafe_fixes,
        .long_flag = "--unsafe-fixes",
        .summary = "Include unsafe (`MaybeIncorrect`) autofixes when paired with `--fix`",
    },
};

/// Canonical alphabetical `corex upgrade` option table (`DR-14`, `DR-17`, `DR-21`, `DR-22`, & `DR-28`).
pub const UPGRADE_FLAGS = [_]UpgradeFlagDescriptor{
    .{
        .id = .accept_caps,
        .long_flag = "--accept-caps",
        .value_suffix = "[=<cap,…>]",
        .summary = "Authorize package capability escalations in `corex.toml` and `corex.lock`",
    },
    .{
        .id = .check,
        .long_flag = "--check",
        .summary = "Verify that files and manifests need no upgrades without writing",
    },
    .{
        .id = .explain,
        .long_flag = "--explain",
        .value_suffix = "=<rule_or_code>",
        .summary = "Display detailed documentation and examples for an upgrade or diagnostic rule",
    },
    .{
        .id = .format,
        .long_flag = "--format",
        .value_suffix = "=<fmt>",
        .summary = "Select wire output format: pretty, ndjson, json, sarif (default: pretty)",
    },
    .{
        .id = .internal_core,
        .long_flag = "--internal-core",
        .summary = "Permit direct `core.*` kernel imports without `E0218`",
    },
    .{
        .id = .list,
        .long_flag = "--list",
        .summary = std.fmt.comptimePrint(
            "List all {d} canonical Zero-Legacy upgrade rules",
            .{upgrade_rules.UPGRADE_RULE_COUNT},
        ),
    },
    .{
        .id = .max_errors,
        .long_flag = "--max-errors",
        .value_suffix = "=<n>",
        .summary = "Cap maximum error diagnostics emitted before stopping (`0` = 1000)",
    },
    .{
        .id = .rule,
        .long_flag = "--rule",
        .value_suffix = "=<id,…>",
        .summary = "Run only the specified comma-separated upgrade rule IDs",
    },
};

/// Canonical alphabetical `corex lsp` option table (`DR-12`).
pub const LSP_FLAGS = [_]LspFlagDescriptor{
    .{
        .id = .internal_core,
        .long_flag = "--internal-core",
        .summary = "Permit direct `core.*` kernel imports without `E0218`",
    },
    .{
        .id = .stdio,
        .long_flag = "--stdio",
        .summary = "Communicate over JSON-RPC 2.0 standard input/output (default)",
    },
};

/// $O(1)$ compile-time lookup table mapping `corex build` long flags to `BuildFlagId`.
const BUILD_FLAG_MAP = std.StaticStringMap(BuildFlagId).initComptime(blk: {
    var entries: [BUILD_FLAGS.len]struct { []const u8, BuildFlagId } = undefined;
    for (BUILD_FLAGS, 0..) |descriptor, i| {
        entries[i] = .{ descriptor.long_flag, descriptor.id };
    }
    break :blk entries;
});

/// $O(1)$ compile-time lookup table mapping `corex fmt` long flags to `FmtFlagId`.
const FMT_FLAG_MAP = std.StaticStringMap(FmtFlagId).initComptime(blk: {
    var entries: [FMT_FLAGS.len]struct { []const u8, FmtFlagId } = undefined;
    for (FMT_FLAGS, 0..) |descriptor, i| {
        entries[i] = .{ descriptor.long_flag, descriptor.id };
    }
    break :blk entries;
});

/// $O(1)$ compile-time lookup table mapping `corex check` long flags to `CheckFlagId`.
const CHECK_FLAG_MAP = std.StaticStringMap(CheckFlagId).initComptime(blk: {
    var entries: [CHECK_FLAGS.len]struct { []const u8, CheckFlagId } = undefined;
    for (CHECK_FLAGS, 0..) |descriptor, i| {
        entries[i] = .{ descriptor.long_flag, descriptor.id };
    }
    break :blk entries;
});

/// $O(1)$ compile-time lookup table mapping `corex upgrade` long flags to `UpgradeFlagId`.
const UPGRADE_FLAG_MAP = std.StaticStringMap(UpgradeFlagId).initComptime(blk: {
    var entries: [UPGRADE_FLAGS.len]struct { []const u8, UpgradeFlagId } = undefined;
    for (UPGRADE_FLAGS, 0..) |descriptor, i| {
        entries[i] = .{ descriptor.long_flag, descriptor.id };
    }
    break :blk entries;
});

/// $O(1)$ compile-time lookup table mapping `corex lsp` long flags to `LspFlagId`.
const LSP_FLAG_MAP = std.StaticStringMap(LspFlagId).initComptime(blk: {
    var entries: [LSP_FLAGS.len]struct { []const u8, LspFlagId } = undefined;
    for (LSP_FLAGS, 0..) |descriptor, i| {
        entries[i] = .{ descriptor.long_flag, descriptor.id };
    }
    break :blk entries;
});

/// Canonical alphabetical `corex test` option table (`DR-18`, `DR-28`, `STD-01` §3.3 & `STD-04` §3).
pub const TEST_FLAGS = [_]TestFlagDescriptor{
    .{
        .id = .check_determinism,
        .long_flag = "--check-determinism",
        .summary = "Verify bit-exact `ExecutionDigest` replay across repeated `--sim` runs",
    },
    .{
        .id = .explain,
        .long_flag = "--explain",
        .value_suffix = "=<code_or_slug>",
        .summary = "Display rule contract and violating vs. canonical `.cx` examples",
    },
    .{
        .id = .filter,
        .long_flag = "--filter",
        .value_suffix = "=<pattern>",
        .summary = "Run only `test` items whose name or module matches `<pattern>`",
    },
    .{
        .id = .format,
        .long_flag = "--format",
        .value_suffix = "=<fmt>",
        .summary = "Select wire output format: pretty, ndjson, json, sarif (default: pretty)",
    },
    .{
        .id = .fuzz_input,
        .long_flag = "--fuzz-input",
        .value_suffix = "=<hex>",
        .summary = "Deterministically replay a single hex-encoded fuzz counterexample",
    },
    .{
        .id = .fuzz_max_len,
        .long_flag = "--fuzz-max-len",
        .value_suffix = "=<bytes>",
        .summary = "Set maximum mutated input byte length in `--fuzz` mode (default: 4096)",
    },
    .{
        .id = .fuzz_runs,
        .long_flag = "--fuzz-runs",
        .value_suffix = "=<count>",
        .summary = "Stop `--fuzz` campaign after `<count>` total executions",
    },
    .{
        .id = .fuzz_shrink_time,
        .long_flag = "--fuzz-shrink-time",
        .value_suffix = "=<ms>",
        .summary = "Set post-crash shortlex shrinking time budget in ms (default: 5000)",
    },
    .{
        .id = .fuzz_time,
        .long_flag = "--fuzz-time",
        .value_suffix = "=<ms>",
        .summary = "Stop `--fuzz` campaign after `<ms>` elapsed milliseconds",
    },
    .{
        .id = .fuzz_timeout,
        .long_flag = "--fuzz-timeout",
        .value_suffix = "=<ms>",
        .summary = "Set per-iteration `--fuzz` hang timeout in ms (default: 1000)",
    },
    .{
        .id = .jobs,
        .short_flag = "-j",
        .long_flag = "--jobs",
        .value_suffix = "=<n>",
        .summary = "Set number of parallel test or fuzz worker threads (`-j <n>`)",
    },
    .{
        .id = .seed,
        .long_flag = "--seed",
        .value_suffix = "=<u64>",
        .summary = "Seed deterministic `context.rng_seed` PRNG (`0x…` hex or decimal)",
    },
    .{
        .id = .sim,
        .long_flag = "--sim",
        .summary = "Execute tests under deterministic simulation mode",
    },
    .{
        .id = .sim_seeds,
        .long_flag = "--sim-seeds",
        .value_suffix = "=<count>",
        .summary = "Sweep `<count>` deterministic `--sim` seeds (default: 1000)",
    },
    .{
        .id = .sim_strict,
        .long_flag = "--sim-strict",
        .summary = "Promote `W0332` nondeterministic `--sim` source warnings to errors",
    },
    .{
        .id = .update_snapshots,
        .short_flag = "-u",
        .long_flag = "--update-snapshots",
        .summary = "Atomically update golden `.snap` files on mismatch (`-u`)",
    },
};

/// $O(1)$ compile-time lookup table mapping `corex test` long and short flags to `TestFlagId`.
const TEST_FLAG_MAP = std.StaticStringMap(TestFlagId).initComptime(.{
    .{ "--check-determinism", .check_determinism },
    .{ "--explain", .explain },
    .{ "--filter", .filter },
    .{ "--format", .format },
    .{ "--fuzz-input", .fuzz_input },
    .{ "--fuzz-max-len", .fuzz_max_len },
    .{ "--fuzz-runs", .fuzz_runs },
    .{ "--fuzz-shrink-time", .fuzz_shrink_time },
    .{ "--fuzz-time", .fuzz_time },
    .{ "--fuzz-timeout", .fuzz_timeout },
    .{ "--jobs", .jobs },
    .{ "-j", .jobs },
    .{ "--seed", .seed },
    .{ "--sim", .sim },
    .{ "--sim-seeds", .sim_seeds },
    .{ "--sim-strict", .sim_strict },
    .{ "--update-snapshots", .update_snapshots },
    .{ "-u", .update_snapshots },
});

/// Canonical alphabetical `corex bench` option table (`STD-04` §3.4).
pub const BENCH_FLAGS = [_]BenchFlagDescriptor{
    .{
        .id = .baseline,
        .long_flag = "--baseline",
        .value_suffix = "=<name>",
        .summary = "Compare benchmark timings against saved baseline `<name>`",
    },
    .{
        .id = .filter,
        .long_flag = "--filter",
        .value_suffix = "=<pattern>",
        .summary = "Run only `bench` items whose name or module matches `<pattern>`",
    },
    .{
        .id = .format,
        .long_flag = "--format",
        .value_suffix = "=<table|json|csv>",
        .summary = "Select benchmark report output format (`table`, `json`, or `csv`)",
    },
    .{
        .id = .measurement_ms,
        .long_flag = "--measurement-ms",
        .value_suffix = "=<ms>",
        .summary = "Set target measurement window per benchmark in milliseconds",
    },
    .{
        .id = .min_iters,
        .long_flag = "--min-iters",
        .value_suffix = "=<count>",
        .summary = "Set minimum iterations executed per batch sample",
    },
    .{
        .id = .quick,
        .short_flag = "-q",
        .long_flag = "--quick",
        .summary = "Run fast inner-loop benchmark verification (`-q`)",
    },
    .{
        .id = .sample_count,
        .long_flag = "--sample-count",
        .value_suffix = "=<count>",
        .summary = "Set number of batch timing samples to collect (default: 100)",
    },
    .{
        .id = .save_baseline,
        .long_flag = "--save-baseline",
        .value_suffix = "=<name>",
        .summary = "Persist benchmark results under baseline `<name>`",
    },
    .{
        .id = .warmup_ms,
        .long_flag = "--warmup-ms",
        .value_suffix = "=<ms>",
        .summary = "Set warmup duration before sampling in milliseconds (default: 150)",
    },
};

/// $O(1)$ compile-time lookup table mapping `corex bench` long and short flags to `BenchFlagId`.
const BENCH_FLAG_MAP = std.StaticStringMap(BenchFlagId).initComptime(.{
    .{ "--baseline", .baseline },
    .{ "--filter", .filter },
    .{ "--format", .format },
    .{ "--measurement-ms", .measurement_ms },
    .{ "--min-iters", .min_iters },
    .{ "--quick", .quick },
    .{ "-q", .quick },
    .{ "--sample-count", .sample_count },
    .{ "--save-baseline", .save_baseline },
    .{ "--warmup-ms", .warmup_ms },
});

/// Canonical alphabetical `corex translate-c` option table (`DR-10` Section 2 & `PLAN.md` Phase 8).
pub const TRANSLATE_C_FLAGS = [_]TranslateCFlagDescriptor{
    .{
        .id = .define,
        .short_flag = "-D",
        .long_flag = "--define",
        .value_suffix = "=<name[=val]>",
        .summary = "Define C preprocessor macro (`-D <name[=val]>`)",
    },
    .{
        .id = .include_dir,
        .short_flag = "-I",
        .long_flag = "--include-dir",
        .value_suffix = "=<dir>",
        .summary = "Add C `#include` search directory (`-I <dir>`)",
    },
    .{
        .id = .internal_core,
        .short_flag = null,
        .long_flag = "--internal-core",
        .value_suffix = null,
        .summary = "Emit `use core.ffi.*` instead of `use cx.ffi.*`",
    },
    .{
        .id = .output,
        .short_flag = "-o",
        .long_flag = "--output",
        .value_suffix = "=<path>",
        .summary = "Write translated `.cx` bindings atomically to `<path>`",
    },
    .{
        .id = .target,
        .short_flag = null,
        .long_flag = "--target",
        .value_suffix = "=<triple>",
        .summary = "Select target C ABI triple (default: host)",
    },
};

/// Canonical alphabetical compilation and verification option table (`build`, `run`, `check`, `test`).
pub const COMPILE_FLAGS = [_]CompileFlagDescriptor{
    .{
        .id = .comptime_limit,
        .long_flag = "--comptime-limit",
        .value_suffix = "=<steps>",
        .summary = std.fmt.comptimePrint(
            "Set maximum compile-time VM step budget (default: {d})",
            .{DEFAULT_COMPTIME_STEP_LIMIT},
        ),
    },
    .{
        .id = .define,
        .short_flag = "-D",
        .long_flag = "--define",
        .value_suffix = "=<name[=val]>",
        .summary = "Define C preprocessor macro (`-D <name[=val]>`)",
    },
    .{
        .id = .dev,
        .long_flag = "--dev",
        .value_suffix = null,
        .summary = "Compile in fast development mode with local constant folding",
    },
    .{
        .id = .diff_backends,
        .long_flag = "--diff-backends",
        .value_suffix = null,
        .summary = "Verify 4-tier parity across MirVm, C99, and LLVM backends",
    },
    .{
        .id = .emit_c,
        .long_flag = "--emit-c",
        .value_suffix = null,
        .summary = "Emit deterministic ISO C99 source text without linking",
    },
    .{
        .id = .emit_llvm,
        .long_flag = "--emit-llvm",
        .value_suffix = null,
        .summary = "Emit deterministic LLVM 20–23 IR text without linking",
    },
    .{
        .id = .emit_obj,
        .long_flag = "--emit-obj",
        .value_suffix = null,
        .summary = "Emit relocatable `.o` / `.obj` object file without linking",
    },
    .{
        .id = .features,
        .short_flag = "-F",
        .long_flag = "--features",
        .value_suffix = "=<feat,…>",
        .summary = "Space- or comma-separated package features to activate",
    },
    .{
        .id = .frozen,
        .long_flag = "--frozen",
        .value_suffix = null,
        .summary = "Require up-to-date `corex.lock` and warm offline cache",
    },
    .{
        .id = .fuzz,
        .long_flag = "--fuzz",
        .value_suffix = null,
        .summary = "Instrument compiled output with SanitizerCoverage counters",
    },
    .{
        .id = .include_dir,
        .short_flag = "-I",
        .long_flag = "--include-dir",
        .value_suffix = "=<dir>",
        .summary = "Add C `#include` search directory (`-I <dir>`)",
    },
    .{
        .id = .internal_core,
        .long_flag = "--internal-core",
        .value_suffix = null,
        .summary = "Permit direct `core.*` kernel imports without `E0218`",
    },
    .{
        .id = .lib,
        .short_flag = "-l",
        .long_flag = "--lib",
        .value_suffix = "=<name_or_def>",
        .summary = "Link C library or `.def`/`.lib`/`.a` input (`-l <name>`)",
    },
    .{
        .id = .lib_dir,
        .short_flag = "-L",
        .long_flag = "--lib-dir",
        .value_suffix = "=<dir>",
        .summary = "Add library search directory (`-L <dir>`)",
    },
    .{
        .id = .link,
        .long_flag = "--link",
        .value_suffix = "=<auto|static|dynamic>",
        .summary = "Configure binary linkage mode (`auto`, `static`, or `dynamic`)",
    },
    .{
        .id = .locked,
        .long_flag = "--locked",
        .value_suffix = null,
        .summary = "Require `corex.lock` to match `corex.toml` without modifying lockfile",
    },
    .{
        .id = .manifest_path,
        .long_flag = "--manifest-path",
        .value_suffix = "=<path>",
        .summary = "Explicit path to `corex.toml` or single-file `.cx` script",
    },
    .{
        .id = .max_errors,
        .long_flag = "--max-errors",
        .value_suffix = "=<n>",
        .summary = "Cap maximum error diagnostics emitted before stopping (`0` = 1000)",
    },
    .{
        .id = .no_default_features,
        .long_flag = "--no-default-features",
        .value_suffix = null,
        .summary = "Do not activate the `default` feature on the target package",
    },
    .{
        .id = .offline,
        .long_flag = "--offline",
        .value_suffix = null,
        .summary = "Resolve and build strictly from local `COREX_HOME` cache",
    },
    .{
        .id = .ofmt,
        .long_flag = "--ofmt",
        .value_suffix = "=<c|llvm>",
        .summary = "Select Tier A C99 (`c`) or Tier B LLVM (`llvm`) backend",
    },
    .{
        .id = .output,
        .short_flag = "-o",
        .long_flag = "--output",
        .value_suffix = "=<path>",
        .summary = "Write compiled binary, object, or IR artifact to `<path>`",
    },
    .{
        .id = .release,
        .long_flag = "--release",
        .value_suffix = null,
        .summary = "Compile in production release mode with full SSA optimization",
    },
    .{
        .id = .sast_strict,
        .long_flag = "--sast-strict",
        .value_suffix = null,
        .summary = "Emit W0314 warnings when bounds checks cannot be elided",
    },
    .{
        .id = .target,
        .long_flag = "--target",
        .value_suffix = "=<triple>",
        .summary = "Cross-compile for target triple (e.g., `wasm32-wasi`)",
    },
    .{
        .id = .verify_checksums,
        .long_flag = "--verify-checksums",
        .value_suffix = null,
        .summary = "Re-verify BLAKE3 digests of all cached `.cxtree` and blob artifacts",
    },
};

/// Maximum CLI `-F` / `--features` tokens accepted per invocation (`AGENTS.md` §2).
const MAX_CLI_FEATURES: usize = 256;
/// Maximum hexadecimal characters accepted by `--fuzz-input` (`64 KiB` = `65,536` decoded bytes).
pub const MAX_FUZZ_REPLAY_HEX_CHARS: usize = 131_072;
/// Maximum parent directory hops searched upward when discovering `corex.toml`.
const MAX_MANIFEST_ANCESTOR_HOPS: usize = 64;

/// $O(1)$ lookup table of build/cache/VCS child directories skipped during recursive `.cx` walks.
const SKIPPED_WALK_DIR_SET = std.StaticStringMap(void).initComptime(.{
    .{ ".corex", {} },
    .{ ".corex-cache", {} },
    .{ ".git", {} },
    .{ ".zig-cache", {} },
    .{ "build", {} },
    .{ "node_modules", {} },
    .{ "target", {} },
    .{ "vendor", {} },
    .{ "zig-out", {} },
});
/// Deduplicated `[N]FlagVoidKv` array of space-separated value-taking CLI flags derived dynamically from `*_FLAGS`.
const PRESCAN_VALUE_FLAG_PAIRS = blk: {
    @setEvalBranchQuota(50_000);
    var scratch: [128][]const u8 = undefined;
    var count: usize = 0;
    const flag_tables = .{
        GLOBAL_FLAGS,
        BUILD_FLAGS,
        CHECK_FLAGS,
        UPGRADE_FLAGS,
        TEST_FLAGS,
        BENCH_FLAGS,
        TRANSLATE_C_FLAGS,
        COMPILE_FLAGS,
        DOC_FLAGS,
        INIT_FLAGS,
    };
    for (flag_tables) |table_slice| {
        for (table_slice) |desc| {
            const takes_required_val = if (desc.value_suffix) |sfx|
                (sfx.len > 0 and sfx[0] == '=')
            else
                false;
            if (takes_required_val) {
                var seen_long = false;
                for (scratch[0..count]) |existing| {
                    if (std.mem.eql(u8, existing, desc.long_flag)) {
                        seen_long = true;
                        break;
                    }
                }
                if (!seen_long) {
                    scratch[count] = desc.long_flag;
                    count += 1;
                }
                if (@hasField(@TypeOf(desc), "short_flag")) {
                    if (desc.short_flag) |short_str| {
                        var seen_short = false;
                        for (scratch[0..count]) |existing| {
                            if (std.mem.eql(u8, existing, short_str)) {
                                seen_short = true;
                                break;
                            }
                        }
                        if (!seen_short) {
                            scratch[count] = short_str;
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    var out: [count]FlagVoidKv = undefined;
    for (scratch[0..count], 0..) |flag_tok, idx| {
        out[idx] = .{ flag_tok, {} };
    }
    break :blk out;
};

/// $O(1)$ lookup table of required-value CLI flags derived dynamically from canonical `*_FLAGS` tables.
const PRESCAN_VALUE_FLAG_MAP = std.StaticStringMap(void).initComptime(PRESCAN_VALUE_FLAG_PAIRS);

/// Monotonic atomic counter preventing scratch-path collisions across concurrent `corex run` calls.
var next_run_scratch_seq = std.atomic.Value(u32).init(1);

// -------------------------------------- INTERNALS --------------------------------------

/// Renders the single aggregated `.pretty` `--max-errors` truncation footer once at the end of a diagnostic pass.
fn renderPrettyErrorCapFooter(
    diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    cap_state: PrettyErrorCapState,
    max_errors_limit: u32,
) !void {
    if (!cap_state.has_reached_limit and cap_state.truncated_errors == 0) return;
    if (cap_state.rendered_diag_count > 0) {
        try stderr_writer.writeByte('\n');
    }
    try diag_renderer.style_config.writeStyled(stderr_writer, .warning, "warning");
    const shown_errors = if (cap_state.emitted_errors > 0) cap_state.emitted_errors else max_errors_limit;
    if (cap_state.truncated_errors > 0) {
        try stderr_writer.print(
            ": aborting due to {d} previous errors ({d} additional error(s) suppressed; maximum error limit reached)\n",
            .{ shown_errors, cap_state.truncated_errors },
        );
    } else {
        try stderr_writer.print(
            ": aborting due to {d} previous errors (maximum error limit reached)\n",
            .{shown_errors},
        );
    }
}

/// Renders `sink_ptr` to `stderr_writer` (accumulating cross-file `max_errors_limit` truncation) or `collector_opt`.
fn renderOrCollectSinkCapped(
    allocator: std.mem.Allocator,
    collector_opt: ?*MachineOutputCollector,
    active_source_map: *vfs.VfsSourceMap,
    active_interner: *const mem.StringInterner,
    diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    sink_ptr: *const DiagnosticSink,
    pretty_cap_io: ?*PrettyErrorCapState,
    max_errors_limit: u32,
) !void {
    _ = allocator;
    if (sink_ptr.diagnostics.items.len == 0 and !sink_ptr.has_reached_limit and sink_ptr.truncated_error_count == 0) {
        return;
    }
    if (collector_opt) |collector| {
        try collector.emitSink(sink_ptr, active_source_map, active_interner);
        return;
    }

    var local_cap = PrettyErrorCapState{};
    const cap_state = pretty_cap_io orelse &local_cap;

    for (sink_ptr.diagnostics.items) |diag_item| {
        if (diag_item.severity == .err) {
            if (cap_state.emitted_errors >= max_errors_limit) {
                cap_state.truncated_errors +|= 1;
                cap_state.has_reached_limit = true;
                continue;
            }
            cap_state.emitted_errors +|= 1;
            if (cap_state.emitted_errors >= max_errors_limit) {
                cap_state.has_reached_limit = true;
            }
        }
        if (cap_state.rendered_diag_count > 0) {
            try stderr_writer.writeByte('\n');
        }
        try diag_renderer.renderDiagnostic(stderr_writer, diag_item);
        cap_state.rendered_diag_count +|= 1;
    }
    if (sink_ptr.truncated_error_count > 0) {
        cap_state.truncated_errors +|= sink_ptr.truncated_error_count;
        cap_state.has_reached_limit = true;
    } else if (sink_ptr.has_reached_limit and cap_state.emitted_errors >= max_errors_limit) {
        cap_state.has_reached_limit = true;
    }

    if (pretty_cap_io == null) {
        try renderPrettyErrorCapFooter(diag_renderer, stderr_writer, local_cap, max_errors_limit);
    }
}

/// Flushes newly emitted diagnostics in `runCli`'s outer `sink_ptr` once to `collector_opt` or `stderr_writer`.
fn flushOuterCliSink(
    allocator: std.mem.Allocator,
    collector_opt: ?*MachineOutputCollector,
    source_map: *vfs.VfsSourceMap,
    interner: *const mem.StringInterner,
    diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    sink_ptr: *DiagnosticSink,
    max_errors_limit: u32,
) !void {
    if (collector_opt) |collector| {
        try collector.emitOuterSinkIncremental(sink_ptr, source_map, interner);
        return;
    }
    if (sink_ptr.diagnostics.items.len == 0 and sink_ptr.truncated_error_count == 0) return;
    try renderOrCollectSinkCapped(
        allocator,
        null,
        source_map,
        interner,
        diag_renderer,
        stderr_writer,
        sink_ptr,
        null,
        max_errors_limit,
    );
    sink_ptr.diagnostics.clearRetainingCapacity();
    sink_ptr.truncated_error_count = 0;
    sink_ptr.has_reached_limit = false;
}

/// Emits `E0022` (`e0022_invalid_cli_output_format`) for an unrecognized or empty `--format` CLI selector.
fn emitInvalidCliFormatDiagnostic(
    sink: *DiagnosticSink,
    raw_fmt_val: []const u8,
    expected_desc: []const u8,
    help_note: []const u8,
) !void {
    const arena_alloc = sink.arena.asAllocator();
    const message = if (raw_fmt_val.len == 0)
        try std.fmt.allocPrint(arena_alloc, "missing CLI output format for `--format`; expected {s}", .{expected_desc})
    else
        try std.fmt.allocPrint(
            arena_alloc,
            "invalid CLI output format `{s}` for `--format`; expected {s}",
            .{ raw_fmt_val, expected_desc },
        );
    try sink.emit(.{
        .code = .e0022_invalid_cli_output_format,
        .severity = .err,
        .message = message,
        .notes = &.{help_note},
    });
}

/// Returns `true` when `token` is `--format` or `--format=…` so missing-value flags never swallow format selectors.
inline fn isFormatFlagToken(token: []const u8) bool {
    return std.mem.eql(u8, token, "--format") or std.mem.startsWith(u8, token, "--format=");
}

/// Returns the first positional token before `--` in `raw_args`, skipping values of `PRESCAN_VALUE_FLAG_MAP` flags.
fn prescanFirstPositionalToken(raw_args: []const []const u8) ?[]const u8 {
    var idx: usize = 0;
    while (idx < raw_args.len) : (idx += 1) {
        const tok = raw_args[idx];
        if (std.mem.eql(u8, tok, "--")) return null;
        if (std.mem.startsWith(u8, tok, "-")) {
            if (PRESCAN_VALUE_FLAG_MAP.has(tok) and
                idx + 1 < raw_args.len and
                !std.mem.startsWith(u8, raw_args[idx + 1], "-"))
            {
                idx += 1;
            }
            continue;
        }
        return tok;
    }
    return null;
}

/// Parses `(passed, failed)` test counts from `cx.test` `stdout`/`stderr` banners, falling back to discovered count.
fn extractCxTestPassFailCounts(
    stdout_bytes: []const u8,
    stderr_bytes: []const u8,
    discovered_count: usize,
    ipc_fail_count: usize,
    did_fail: bool,
) struct { passed: u32, failed: u32 } {
    if (std.mem.indexOf(u8, stderr_bytes, "suite summary: ")) |sum_pos| {
        const after_sum = stderr_bytes[sum_pos + "suite summary: ".len ..];
        if (std.mem.indexOf(u8, after_sum, " passed, ")) |pass_end| {
            const parsed_pass = std.fmt.parseUnsigned(u32, std.mem.trim(u8, after_sum[0..pass_end], " "), 10) catch null;
            const after_comma = after_sum[pass_end + " passed, ".len ..];
            if (std.mem.indexOf(u8, after_comma, " failed")) |fail_end| {
                const parsed_fail = std.fmt.parseUnsigned(
                    u32,
                    std.mem.trim(u8, after_comma[0..fail_end], " "),
                    10,
                ) catch null;
                if (parsed_pass != null and parsed_fail != null) {
                    return .{
                        .passed = parsed_pass.?,
                        .failed = @max(parsed_fail.?, if (did_fail) @as(u32, 1) else 0),
                    };
                }
            }
        }
    }
    if (!did_fail and ipc_fail_count == 0) {
        if (std.mem.indexOf(u8, stdout_bytes, " passed")) |passed_pos| {
            var num_start = passed_pos;
            while (num_start > 0 and std.ascii.isDigit(stdout_bytes[num_start - 1])) : (num_start -= 1) {}
            if (num_start < passed_pos) {
                if (std.fmt.parseUnsigned(u32, stdout_bytes[num_start..passed_pos], 10)) |exact_passed| {
                    return .{ .passed = exact_passed, .failed = 0 };
                } else |_| {}
            }
        }
        return .{ .passed = @intCast(discovered_count), .failed = 0 };
    }
    const total_u32: u32 = @intCast(discovered_count);
    const failed_u32: u32 = @max(@as(u32, @intCast(ipc_fail_count)), if (did_fail) @as(u32, 1) else 0);
    return .{
        .passed = total_u32 -| @min(failed_u32, total_u32),
        .failed = failed_u32,
    };
}

/// Extracts the first informative failure message line from raw `cx.test` / VM / oracle `stderr_bytes`.
fn extractFallbackTestFailureMsg(stderr_bytes: []const u8, default_msg: []const u8) []const u8 {
    var line_it = std.mem.splitScalar(u8, stderr_bytes, '\n');
    while (line_it.next()) |raw_line| {
        const trimmed = std.mem.trim(u8, raw_line, " \t\r");
        if (trimmed.len == 0) continue;
        if (std.mem.indexOf(u8, trimmed, json_renderer.CX_TEST_IPC_PREFIX) != null) continue;
        return trimmed;
    }
    return default_msg;
}

/// Resolves `arg_text` in $O(1)$ against `BUILD_FLAGS` via `BUILD_FLAG_MAP` without hardcoded string drift.
fn matchBuildFlag(arg_text: []const u8) ?BuildFlagId {
    return BUILD_FLAG_MAP.get(arg_text);
}

/// Resolves `arg_text` in $O(1)$ against `FMT_FLAGS` via `FMT_FLAG_MAP` without hardcoded string drift.
fn matchFmtFlag(arg_text: []const u8) ?FmtFlagId {
    return FMT_FLAG_MAP.get(arg_text);
}

/// Resolves `arg_text` in $O(1)$ against `CHECK_FLAGS` via `CHECK_FLAG_MAP` without hardcoded string drift.
fn matchCheckFlag(arg_text: []const u8) ?CheckFlagId {
    return CHECK_FLAG_MAP.get(arg_text);
}

/// Resolves `arg_text` in $O(1)$ against `UPGRADE_FLAGS` via `UPGRADE_FLAG_MAP` without hardcoded string drift.
fn matchUpgradeFlag(arg_text: []const u8) ?UpgradeFlagId {
    return UPGRADE_FLAG_MAP.get(arg_text);
}

/// Resolves `arg_text` in $O(1)$ against `LSP_FLAGS` via `LSP_FLAG_MAP` without hardcoded string drift.
fn matchLspFlag(arg_text: []const u8) ?LspFlagId {
    return LSP_FLAG_MAP.get(arg_text);
}

/// Resolves `arg_text` in $O(1)$ against `TEST_FLAGS` via `TEST_FLAG_MAP` without hardcoded string drift.
fn matchTestFlag(arg_text: []const u8) ?TestFlagId {
    return TEST_FLAG_MAP.get(arg_text);
}

/// Resolves `arg_text` in $O(1)$ against `BENCH_FLAGS` via `BENCH_FLAG_MAP` without hardcoded string drift.
fn matchBenchFlag(arg_text: []const u8) ?BenchFlagId {
    return BENCH_FLAG_MAP.get(arg_text);
}

/// Parses an unsigned decimal integer (allowing `_` separators) strictly `>= min_val`, or `null`.
fn parseBoundedU64Flag(raw_val: []const u8, min_val: u64, max_val: u64) ?u64 {
    if (raw_val.len == 0 or raw_val[0] == '+' or raw_val[0] == '-') return null;
    const parsed = std.fmt.parseUnsigned(u64, raw_val, 10) catch return null;
    if (parsed < min_val or parsed > max_val) return null;
    return parsed;
}

/// Parses a decimal or `0x`-prefixed unsigned 64-bit seed (supporting `_` separators).
fn parseSimSeedValue(raw_val: []const u8) ?u64 {
    if (raw_val.len == 0 or raw_val[0] == '+' or raw_val[0] == '-') return null;
    return std.fmt.parseInt(u64, raw_val, 0) catch null;
}

/// Extracts a strictly positive ASCII decimal step count (`> 0`), rejecting empty, signed, or zero values.
fn extractPositiveStepLimit(raw_val: []const u8) ?u64 {
    if (raw_val.len == 0) return null;
    for (raw_val) |byte_val| {
        if (!std.ascii.isDigit(byte_val)) return null;
    }
    const parsed_val = std.fmt.parseUnsigned(u64, raw_val, 10) catch return null;
    return if (parsed_val > 0) parsed_val else null;
}

/// Extracts a C preprocessor `MacroDefine` (`NAME` or `NAME=VALUE`), validating the ASCII identifier.
fn extractMacroDefine(
    arena_alloc: std.mem.Allocator,
    raw_spec: []const u8,
) !?c_frontend.MacroDefine {
    if (raw_spec.len == 0) return null;
    const eq_idx_opt = std.mem.indexOfScalar(u8, raw_spec, '=');
    const raw_name = if (eq_idx_opt) |eq_idx| raw_spec[0..eq_idx] else raw_spec;
    if (raw_name.len == 0) return null;
    if (!std.ascii.isAlphabetic(raw_name[0]) and raw_name[0] != '_') return null;
    for (raw_name[1..]) |byte_val| {
        if (!std.ascii.isAlphanumeric(byte_val) and byte_val != '_') return null;
    }
    const owned_name = try arena_alloc.dupe(u8, raw_name);
    const owned_val: ?[]const u8 = if (eq_idx_opt) |eq_idx|
        try arena_alloc.dupe(u8, raw_spec[eq_idx + 1 ..])
    else
        null;
    return .{ .name = owned_name, .value = owned_val };
}

/// Emits an `E0003` diagnostic for a missing CLI option argument.
fn emitMissingCliArgDiagnostic(
    sink: *DiagnosticSink,
    message_text: []const u8,
    help_note: []const u8,
) !void {
    try sink.emit(.{
        .code = .e0003_missing_cli_argument,
        .severity = .err,
        .message = message_text,
        .notes = &.{help_note},
    });
}

/// Matches `--long=<val>`, `--long <val>`, `-S<val>`, or `-S <val>` and extracts its arena-cloned value.
fn tryExtractStringFlagValue(
    raw_args: []const []const u8,
    arg_idx: *usize,
    long_flag: []const u8,
    short_flag: []const u8,
    missing_msg: []const u8,
    missing_help: []const u8,
    sink: *DiagnosticSink,
    out_value: *?[]const u8,
) !bool {
    const arg_text = raw_args[arg_idx.*];
    if (std.mem.startsWith(u8, arg_text, long_flag) and
        arg_text.len > long_flag.len and
        arg_text[long_flag.len] == '=')
    {
        const raw_val = arg_text[long_flag.len + 1 ..];
        if (raw_val.len == 0) {
            try emitMissingCliArgDiagnostic(sink, missing_msg, missing_help);
            out_value.* = null;
        } else {
            out_value.* = try sink.arena.asAllocator().dupe(u8, raw_val);
        }
        return true;
    }
    if (std.mem.eql(u8, arg_text, long_flag) or std.mem.eql(u8, arg_text, short_flag)) {
        if (arg_idx.* + 1 >= raw_args.len or
            raw_args[arg_idx.* + 1].len == 0 or
            isFormatFlagToken(raw_args[arg_idx.* + 1]))
        {
            try emitMissingCliArgDiagnostic(sink, missing_msg, missing_help);
            out_value.* = null;
        } else {
            arg_idx.* += 1;
            out_value.* = try sink.arena.asAllocator().dupe(u8, raw_args[arg_idx.*]);
        }
        return true;
    }
    if (short_flag.len == 2 and std.mem.startsWith(u8, arg_text, short_flag) and arg_text.len > 2) {
        const raw_val = if (arg_text[2] == '=') arg_text[3..] else arg_text[2..];
        if (raw_val.len == 0) {
            try emitMissingCliArgDiagnostic(sink, missing_msg, missing_help);
            out_value.* = null;
        } else {
            out_value.* = try sink.arena.asAllocator().dupe(u8, raw_val);
        }
        return true;
    }
    return false;
}

/// Emits an `E0001` diagnostic when `--comptime-limit` receives a non-numeric, negative, or zero value.
fn emitInvalidComptimeLimitDiagnostic(sink: *DiagnosticSink, raw_step_val: []const u8) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = try std.fmt.allocPrint(
            sink.arena.asAllocator(),
            "invalid step count `{s}` for `--comptime-limit`; expected positive integer > 0",
            .{raw_step_val},
        ),
        .notes = &.{"help: pass a positive integer such as `--comptime-limit=10000000`"},
    });
}

/// Emits an `E0001` diagnostic when `--define` / `-D` receives an invalid C macro identifier.
fn emitInvalidMacroDefineDiagnostic(sink: *DiagnosticSink, raw_define_spec: []const u8) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = try std.fmt.allocPrint(
            sink.arena.asAllocator(),
            "invalid C macro definition `{s}` for `--define` / `-D`",
            .{raw_define_spec},
        ),
        .notes = &.{"help: pass a valid C identifier such as `-DFOO` or `--define=FOO=1`"},
    });
}

/// Emits an `E0001` diagnostic when `--link` receives an unsupported linkage mode.
fn emitInvalidLinkModeDiagnostic(sink: *DiagnosticSink, raw_link_val: []const u8) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = try std.fmt.allocPrint(
            sink.arena.asAllocator(),
            "invalid linkage mode `{s}` for `--link`",
            .{raw_link_val},
        ),
        .notes = &.{"help: valid modes for `--link` are `auto`, `static`, or `dynamic`"},
    });
}

/// Emits an `E0001` diagnostic when both `--dev` and `--release` are passed together.
fn emitConflictingOptFlagsDiagnostic(sink: *DiagnosticSink) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = "conflicting CLI optimization flags `--dev` and `--release`",
        .notes = &.{"help: pass either `--dev` or `--release`, not both"},
    });
}

/// Emits an `E0001` diagnostic when mutually exclusive `--emit-c`, `--emit-llvm`, or `--emit-obj` flags collide.
fn emitConflictingEmitFlagsDiagnostic(sink: *DiagnosticSink) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = "conflicting CLI emission flags among `--emit-c`, `--emit-llvm`, and `--emit-obj`",
        .notes = &.{"help: pass at most one of `--emit-c`, `--emit-llvm`, or `--emit-obj`"},
    });
}

/// Emits an `E0001` diagnostic when `--ofmt` receives an unsupported backend name.
fn emitInvalidOutputFormatDiagnostic(sink: *DiagnosticSink, raw_fmt_val: []const u8) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = try std.fmt.allocPrint(
            sink.arena.asAllocator(),
            "invalid backend format `{s}` for `--ofmt`",
            .{raw_fmt_val},
        ),
        .notes = &.{"help: valid backend formats for `--ofmt` are `c` or `llvm`"},
    });
}

/// Emits an `E0001` diagnostic for an unrecognized CLI flag, attaching a typo hint if within distance 2.
fn emitUnknownFlagDiagnostic(
    sink: *DiagnosticSink,
    unknown_flag: []const u8,
    subcommand: ?SubcommandId,
) !void {
    const msg = try std.fmt.allocPrint(sink.arena.asAllocator(), "unknown CLI option `{s}`", .{unknown_flag});
    if (suggestFlagForSubcommand(unknown_flag, subcommand)) |suggested_flag| {
        try sink.emit(.{
            .code = .e0001_unknown_cli_flag,
            .severity = .err,
            .message = msg,
            .notes = &.{try std.fmt.allocPrint(sink.arena.asAllocator(), "help: did you mean `{s}`?", .{suggested_flag})},
        });
    } else {
        try sink.emit(.{
            .code = .e0001_unknown_cli_flag,
            .severity = .err,
            .message = msg,
            .notes = &.{"help: run `corex --help` to see all available options"},
        });
    }
}

/// Emits an `E0002` diagnostic for an unrecognized CLI subcommand, attaching a typo hint if within distance 2.
fn emitUnknownSubcommandDiagnostic(sink: *DiagnosticSink, unknown_cmd: []const u8) !void {
    const msg = try std.fmt.allocPrint(sink.arena.asAllocator(), "unknown CLI subcommand `{s}`", .{unknown_cmd});
    if (suggestSubcommand(unknown_cmd)) |suggested_cmd| {
        try sink.emit(.{
            .code = .e0002_unknown_cli_subcommand,
            .severity = .err,
            .message = msg,
            .notes = &.{try std.fmt.allocPrint(sink.arena.asAllocator(), "help: did you mean `{s}`?", .{suggested_cmd})},
        });
    } else {
        try sink.emit(.{
            .code = .e0002_unknown_cli_subcommand,
            .severity = .err,
            .message = msg,
            .notes = &.{"help: run `corex --help` to see all available subcommands"},
        });
    }
}

/// Emits an `E0001` diagnostic when `--color` receives an invalid value.
fn emitInvalidColorValueDiagnostic(sink: *DiagnosticSink, raw_color_val: []const u8) !void {
    try sink.emit(.{
        .code = .e0001_unknown_cli_flag,
        .severity = .err,
        .message = try std.fmt.allocPrint(
            sink.arena.asAllocator(),
            "invalid color value `{s}` for `--color`",
            .{raw_color_val},
        ),
        .notes = &.{"help: valid values for `--color` are `auto`, `always`, or `never`"},
    });
}

/// Orders UTF-8 relative paths ascending for deterministic directory traversal.
fn isLessThanUtf8Path(_: void, lhs_path: []u8, rhs_path: []u8) bool {
    return std.mem.order(u8, lhs_path, rhs_path) == .lt;
}

/// Returns `true` if any parent directory segment of `rel_path` matches `SKIPPED_WALK_DIR_SET`.
fn hasSkippedRelativeWalkSegment(rel_path: []const u8) bool {
    var seg_start: usize = 0;
    var cursor: usize = 0;
    while (cursor < rel_path.len) : (cursor += 1) {
        if (rel_path[cursor] == '/' or rel_path[cursor] == '\\') {
            if (cursor > seg_start and SKIPPED_WALK_DIR_SET.has(rel_path[seg_start..cursor])) {
                return true;
            }
            seg_start = cursor + 1;
        }
    }
    return false;
}

/// Appends `.cx` file paths inside `dir_path` (sorted lexicographically) into `out_paths`, or returns `false` if not a dir.
fn collectDirectoryCxPaths(
    allocator: std.mem.Allocator,
    io: std.Io,
    dir_path: []const u8,
    out_paths: *std.ArrayListUnmanaged([]u8),
) !bool {
    var opened_dir = std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true }) catch return false;
    defer opened_dir.close(io);

    const start_idx = out_paths.items.len;
    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".cx")) continue;
        if (hasSkippedRelativeWalkSegment(entry.path)) continue;
        const joined_path = if (std.mem.eql(u8, dir_path, "."))
            try allocator.dupe(u8, entry.path)
        else
            try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dir_path, entry.path });
        errdefer allocator.free(joined_path);
        for (joined_path) |*ch_ptr| {
            if (ch_ptr.* == '\\') ch_ptr.* = '/';
        }
        try out_paths.append(allocator, joined_path);
    }

    std.mem.sort([]u8, out_paths.items[start_idx..], {}, isLessThanUtf8Path);
    return true;
}

/// Mounts a single VFS `file_id` (`file_path`) into `db` with explicit `(pkg_id, durability, is_core_kernel)` metadata.
fn mountSeedFileIntoDb(
    source_map: *vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    file_id: mem.FileId,
    file_path: []const u8,
    durability: query_db.Durability,
    pkg_id: vfs.PackageId,
    is_core_kernel: bool,
) !bool {
    _ = source_map.getLineIndex(file_id) catch {};
    const src_bytes = source_map.getFileSource(file_id) orelse return false;
    if (file_id.asInt() < source_map.entries.items.len) {
        source_map.entries.items[file_id.asInt()].package_id = pkg_id;
    }
    try db.setFilePackageId(file_id, pkg_id);
    if (is_core_kernel) {
        try db.symbol_table.markCoreKernelFile(file_id);
    }
    try db.setFilePath(file_id, file_path);
    _ = try db.setInput(file_id, src_bytes, durability);
    return true;
}

/// Resolves `core/lib.cx` on disk (falling back to `core/root.cx` only when `allow_legacy_upgrade_fallback` is `true`).
fn resolveStdlibRepoPrefix(
    allocator: std.mem.Allocator,
    io: std.Io,
    source_map: *vfs.VfsSourceMap,
    allow_legacy_upgrade_fallback: bool,
) !?struct { prefix: []u8, core_path: []u8, core_fid: mem.FileId } {
    const core_candidates: []const []const u8 = if (allow_legacy_upgrade_fallback)
        &.{ "core/lib.cx", "core/root.cx" }
    else
        &.{"core/lib.cx"};

    for (core_candidates) |rel_core| {
        if (source_map.resolveOrCreatePath(io, rel_core, .std_core)) |cwd_core_fid| {
            const prefix_dup = try allocator.dupe(u8, "");
            errdefer allocator.free(prefix_dup);
            const core_dup = try allocator.dupe(u8, rel_core);
            return .{ .prefix = prefix_dup, .core_path = core_dup, .core_fid = cwd_core_fid };
        } else |_| {}
    }

    const exe_dir = std.process.executableDirPathAlloc(io, allocator) catch return null;
    defer allocator.free(exe_dir);

    const rel_parents = [_][]const u8{ "..", "../..", "../../.." };
    for (rel_parents) |rel_up| {
        const cand_prefix = try std.fmt.allocPrint(allocator, "{s}/{s}/", .{ exe_dir, rel_up });
        var has_matched = false;
        defer if (!has_matched) allocator.free(cand_prefix);
        for (core_candidates) |rel_core| {
            const cand_core = try std.fmt.allocPrint(allocator, "{s}{s}", .{ cand_prefix, rel_core });
            if (source_map.resolveOrCreatePath(io, cand_core, .std_core)) |found_fid| {
                has_matched = true;
                return .{ .prefix = cand_prefix, .core_path = cand_core, .core_fid = found_fid };
            } else |_| {
                allocator.free(cand_core);
            }
        }
    }
    return null;
}

/// Returns `true` when `path` resolves inside the internal `core/` kernel source tree.
fn isCoreKernelTargetPath(path: []const u8) bool {
    return std.mem.startsWith(u8, path, "core/") or
        std.mem.startsWith(u8, path, "core\\") or
        std.mem.startsWith(u8, path, "./core/") or
        std.mem.startsWith(u8, path, ".\\core\\") or
        std.mem.indexOf(u8, path, "/core/") != null or
        std.mem.indexOf(u8, path, "\\core\\") != null;
}

/// Returns `true` when `path` resolves inside the internal `core/` or `stdlib/cx/` source tree.
fn isStdCoreTargetPath(path: []const u8) bool {
    if (isCoreKernelTargetPath(path)) return true;
    return std.mem.startsWith(u8, path, "stdlib/cx/") or
        std.mem.startsWith(u8, path, "stdlib\\cx\\") or
        std.mem.startsWith(u8, path, "./stdlib/cx/") or
        std.mem.startsWith(u8, path, ".\\stdlib\\cx\\") or
        std.mem.indexOf(u8, path, "/stdlib/cx/") != null or
        std.mem.indexOf(u8, path, "\\stdlib\\cx\\") != null;
}

/// Returns `true` when `paths` is non-empty and every entry resolves inside `core/`.
fn areAllCoreKernelTargetPaths(paths: []const []const u8) bool {
    if (paths.len == 0) return false;
    for (paths) |target_path| {
        if (!isCoreKernelTargetPath(target_path)) return false;
    }
    return true;
}

/// Registers `core/lib.cx` and `stdlib/cx/lib.cx` (`PackageId.std_core`) on `db`, returning the owned repo prefix.
fn registerWorkspaceCoreModuleIfNeeded(
    allocator: std.mem.Allocator,
    io: std.Io,
    source_map: *vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    allow_legacy_upgrade_fallback: bool,
) !?[]u8 {
    return registerWorkspaceCoreModuleWithOptions(
        allocator,
        io,
        source_map,
        db,
        false,
        allow_legacy_upgrade_fallback,
    );
}

/// Registers `core/lib.cx` and (unless `skip_cx_stdlib` is `true`) `stdlib/cx/lib.cx` on `db`, returning owned repo prefix.
fn registerWorkspaceCoreModuleWithOptions(
    allocator: std.mem.Allocator,
    io: std.Io,
    source_map: *vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    skip_cx_stdlib: bool,
    allow_legacy_upgrade_fallback: bool,
) !?[]u8 {
    const resolved = (try resolveStdlibRepoPrefix(
        allocator,
        io,
        source_map,
        allow_legacy_upgrade_fallback,
    )) orelse return null;
    errdefer allocator.free(resolved.prefix);
    defer allocator.free(resolved.core_path);

    const core_fid = resolved.core_fid;
    _ = try mountSeedFileIntoDb(source_map, db, core_fid, resolved.core_path, .high, .std_core, true);
    try db.registerRootModule("core", core_fid);

    if (skip_cx_stdlib) {
        try db.discoverAndMountReachableUseGraph(&.{core_fid}, .{
            .io = io,
            .vfs_map = source_map,
            .stdlib_repo_prefix = resolved.prefix,
            .default_durability = .high,
        });
        try db.registerRootModule("cx", core_fid);
        return resolved.prefix;
    }

    const stdlib_candidates: []const []const u8 = if (allow_legacy_upgrade_fallback)
        &.{ "stdlib/cx/lib.cx", "stdlib/cx/mod.cx" }
    else
        &.{"stdlib/cx/lib.cx"};

    var mounted_cx_fid: ?mem.FileId = null;
    for (stdlib_candidates) |rel_std| {
        const cx_lib_path = try std.fmt.allocPrint(allocator, "{s}{s}", .{ resolved.prefix, rel_std });
        defer allocator.free(cx_lib_path);
        if (source_map.resolveOrCreatePath(io, cx_lib_path, .std_core)) |cx_fid| {
            _ = try mountSeedFileIntoDb(source_map, db, cx_fid, cx_lib_path, .high, .std_core, false);
            mounted_cx_fid = cx_fid;
            break;
        } else |_| {}
    }

    if (mounted_cx_fid) |cx_fid| {
        try db.registerCxStdlibPreludeRoot(cx_fid);
        try db.discoverAndMountReachableUseGraph(&.{ core_fid, cx_fid }, .{
            .io = io,
            .vfs_map = source_map,
            .stdlib_repo_prefix = resolved.prefix,
            .default_durability = .high,
        });
    } else {
        try db.discoverAndMountReachableUseGraph(&.{core_fid}, .{
            .io = io,
            .vfs_map = source_map,
            .stdlib_repo_prefix = resolved.prefix,
            .default_durability = .high,
        });
        try db.registerRootModule("cx", core_fid);
    }
    return resolved.prefix;
}

/// Returns `true` if `file_id` declares a top-level `fn main` entrypoint.
fn fileDeclaresMainEntrypoint(db: *query_db.CompilerDb, file_id: mem.FileId) !bool {
    const item_tree = try db.extractItemTree(file_id);
    for (item_tree.entries) |entry| {
        if (entry.kind == .fn_decl and std.mem.eql(u8, entry.name_text, "main")) {
            return true;
        }
    }
    return false;
}

/// Counts warning-severity diagnostics inside `sink`.
fn countWarningsInSink(sink: *const DiagnosticSink) u32 {
    var count: u32 = 0;
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.severity == .warning) count +|= 1;
    }
    return count;
}

/// Renders `sink` for non-`check` compile subcommands while honoring `EffectiveFileRules` and `SuppressionTable`.
fn renderBuildSinkFiltered(
    allocator: std.mem.Allocator,
    db: *query_db.CompilerDb,
    file_id: mem.FileId,
    sink: *const DiagnosticSink,
    diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    pretty_cap_io: *PrettyErrorCapState,
    max_errors_limit: u32,
    has_errors_io: *bool,
    warning_count_io: *u32,
) !void {
    if (sink.diagnostics.items.len == 0 and sink.truncated_error_count == 0) return;
    const active_vfs = diag_renderer.source_map;
    if (!db.isLintTargetFile(file_id)) {
        var non_lint_sink = DiagnosticSink.initWithLimit(allocator, std.math.maxInt(u32));
        defer non_lint_sink.deinit();
        non_lint_sink.truncated_error_count = sink.truncated_error_count;
        for (sink.diagnostics.items) |diag_item| {
            if (diag_item.code.asLintRuleId() != null) continue;
            try non_lint_sink.emit(diag_item);
        }
        if (non_lint_sink.diagnostics.items.len > 0 or non_lint_sink.truncated_error_count > 0) {
            try renderOrCollectSinkCapped(
                allocator,
                collector_opt,
                active_vfs,
                &db.interner,
                diag_renderer,
                stderr_writer,
                &non_lint_sink,
                pretty_cap_io,
                max_errors_limit,
            );
            if (non_lint_sink.hasErrors()) has_errors_io.* = true;
            warning_count_io.* +|= countWarningsInSink(&non_lint_sink);
        }
        return;
    }

    const eff_rules = try db.effectiveFileRules(file_id);
    const sup_table = try db.suppressionTable(file_id);
    var tracker = try lint_filter.FulfillmentTracker.init(allocator, sup_table);
    defer tracker.deinit(allocator);
    var filtered_sink = DiagnosticSink.initWithLimit(allocator, std.math.maxInt(u32));
    defer filtered_sink.deinit();
    filtered_sink.truncated_error_count = sink.truncated_error_count;

    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code.asLintRuleId()) |rule_id| {
            if (!eff_rules.isEnabled(rule_id)) continue;
            if (lint_filter.isCandidateSuppressed(sup_table, &tracker, .{
                .rule_id = rule_id,
                .start_byte = diag_item.primary_span.start_byte,
                .end_byte = diag_item.primary_span.end_byte,
            })) continue;
        }
        try filtered_sink.emit(diag_item);
    }
    if (filtered_sink.diagnostics.items.len > 0 or filtered_sink.truncated_error_count > 0) {
        try renderOrCollectSinkCapped(
            allocator,
            collector_opt,
            active_vfs,
            &db.interner,
            diag_renderer,
            stderr_writer,
            &filtered_sink,
            pretty_cap_io,
            max_errors_limit,
        );
        if (filtered_sink.hasErrors()) has_errors_io.* = true;
        warning_count_io.* +|= countWarningsInSink(&filtered_sink);
    }
}

/// Verifies all reachable module files from `root_files`, renders diagnostics, and returns `(has_errors, warning_count)`.
fn verifyAndRenderModuleDiagnosticsWithWarnings(
    allocator: std.mem.Allocator,
    db: *query_db.CompilerDb,
    root_files: []const mem.FileId,
    raw_diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    is_check_only: bool,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !struct { has_errors: bool, warning_count: u32 } {
    const active_vfs = raw_diag_renderer.source_map;
    const diag_renderer = DiagnosticRenderer.init(
        active_vfs,
        &db.interner,
        raw_diag_renderer.style_config,
    );
    var reachable_files: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer reachable_files.deinit(allocator);
    if (root_files.len > 0) {
        try db.collectReachableModuleFiles(root_files[0], root_files[1..], &reachable_files);
    }

    var has_errors = false;
    var warning_count: u32 = 0;
    var pretty_cap = PrettyErrorCapState{};

    if (is_check_only) {
        var has_std_core_root = false;
        for (root_files) |rfid| {
            if (db.getFilePackageId(rfid) == .std_core) {
                has_std_core_root = true;
                break;
            }
        }
        if (has_std_core_root) {
            var explicit_files: std.ArrayListUnmanaged(mem.FileId) = .empty;
            defer explicit_files.deinit(allocator);
            try db.collectExplicitModSubtreeFiles(root_files, &explicit_files);
            try db.setExplicitLintTargetFiles(explicit_files.items);
        }

        for (reachable_files.items) |mod_fid| {
            if ((has_std_core_root and !db.isLintTargetFile(mod_fid)) or
                (!has_std_core_root and db.getFilePackageId(mod_fid) == .std_core and !db.isLintTargetFile(mod_fid)))
            {
                const parsed_art = try db.parseCst(mod_fid);
                if (parsed_art.diagnostics.hasErrors()) {
                    try renderOrCollectSinkCapped(
                        allocator,
                        collector_opt,
                        active_vfs,
                        &db.interner,
                        diag_renderer,
                        stderr_writer,
                        &parsed_art.diagnostics,
                        &pretty_cap,
                        max_errors_limit,
                    );
                    has_errors = true;
                }
                const sig_err_count = (try db.resolveSignatures(mod_fid)).error_count;
                if (db.getSignatureDiagnostics(mod_fid)) |sig_sink| {
                    if (sig_sink.hasErrors()) {
                        try renderOrCollectSinkCapped(
                            allocator,
                            collector_opt,
                            active_vfs,
                            &db.interner,
                            diag_renderer,
                            stderr_writer,
                            sig_sink,
                            &pretty_cap,
                            max_errors_limit,
                        );
                        has_errors = true;
                    }
                }
                if (sig_err_count > 0) has_errors = true;
                continue;
            }

            const proj_sink = try db.projectFileDiagnostics(mod_fid);
            if (proj_sink.diagnostics.items.len > 0 or proj_sink.truncated_error_count > 0) {
                try renderOrCollectSinkCapped(
                    allocator,
                    collector_opt,
                    active_vfs,
                    &db.interner,
                    diag_renderer,
                    stderr_writer,
                    proj_sink,
                    &pretty_cap,
                    max_errors_limit,
                );
                warning_count +|= countWarningsInSink(proj_sink);
            }
            if (proj_sink.hasErrors()) {
                has_errors = true;
                continue;
            }

            var entry_idx: usize = 0;
            while (entry_idx < (try db.extractItemTree(mod_fid)).entries.len) : (entry_idx += 1) {
                const entry = (try db.extractItemTree(mod_fid)).entries[entry_idx];
                if (entry.kind == .const_decl or entry.kind == .extern_block) {
                    const ct_art_opt: ?query_db.ComptimeEvalArtifact =
                        db.evalComptimeDef(entry.def_id) catch |ct_err| switch (ct_err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            else => blk: {
                                has_errors = true;
                                break :blk null;
                            },
                        };
                    if (db.getComptimeDiagnostics(entry.def_id)) |ct_sink| {
                        if (ct_sink.diagnostics.items.len > 0 or ct_sink.truncated_error_count > 0) {
                            try renderOrCollectSinkCapped(
                                allocator,
                                collector_opt,
                                active_vfs,
                                &db.interner,
                                diag_renderer,
                                stderr_writer,
                                ct_sink,
                                &pretty_cap,
                                max_errors_limit,
                            );
                            warning_count +|= countWarningsInSink(ct_sink);
                        }
                        if (ct_sink.hasErrors()) has_errors = true;
                    }
                    if (ct_art_opt) |ct_art| {
                        if (ct_art.has_errors) has_errors = true;
                    }
                }
            }
        }
        if (collector_opt == null) {
            try renderPrettyErrorCapFooter(diag_renderer, stderr_writer, pretty_cap, max_errors_limit);
        }
        return .{ .has_errors = has_errors, .warning_count = warning_count };
    }

    for (reachable_files.items) |mod_fid| {
        const parsed_art = try db.parseCst(mod_fid);
        try renderBuildSinkFiltered(
            allocator,
            db,
            mod_fid,
            &parsed_art.diagnostics,
            diag_renderer,
            stderr_writer,
            collector_opt,
            &pretty_cap,
            max_errors_limit,
            &has_errors,
            &warning_count,
        );
        if (parsed_art.diagnostics.hasErrors()) has_errors = true;

        if (db.isLintTargetFile(mod_fid)) {
            const sup_table = try db.suppressionTable(mod_fid);
            if (sup_table.directive_errors.len > 0) {
                has_errors = true;
                var dir_err_sink = DiagnosticSink.initWithLimit(allocator, max_errors_limit);
                defer dir_err_sink.deinit();
                try lint_filter.emitDirectiveErrorsIntoSink(
                    try db.getSourceText(mod_fid),
                    mod_fid,
                    sup_table,
                    &dir_err_sink,
                );
                try renderOrCollectSinkCapped(
                    allocator,
                    collector_opt,
                    active_vfs,
                    &db.interner,
                    diag_renderer,
                    stderr_writer,
                    &dir_err_sink,
                    &pretty_cap,
                    max_errors_limit,
                );
            }
        }

        const sig_err_count = (try db.resolveSignatures(mod_fid)).error_count;
        if (db.getSignatureDiagnostics(mod_fid)) |sig_sink| {
            try renderBuildSinkFiltered(
                allocator,
                db,
                mod_fid,
                sig_sink,
                diag_renderer,
                stderr_writer,
                collector_opt,
                &pretty_cap,
                max_errors_limit,
                &has_errors,
                &warning_count,
            );
            if (sig_sink.hasErrors()) has_errors = true;
        }
        if (sig_err_count > 0) has_errors = true;
    }

    var active_defs: std.ArrayListUnmanaged(query_db.DefId) = .empty;
    defer active_defs.deinit(allocator);
    try db.collectActiveModuleDefIds(allocator, root_files, reachable_files.items, &active_defs);

    for (active_defs.items) |active_def_id| {
        const def_fid = active_def_id.fileId();
        const item_tree = try db.extractItemTree(def_fid);
        const entry = item_tree.getEntry(active_def_id) orelse continue;
        const body_err_count = (try db.typecheckBody(entry.def_id)).error_count;
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            try renderBuildSinkFiltered(
                allocator,
                db,
                def_fid,
                body_sink,
                diag_renderer,
                stderr_writer,
                collector_opt,
                &pretty_cap,
                max_errors_limit,
                &has_errors,
                &warning_count,
            );
            if (body_sink.hasErrors()) has_errors = true;
        }
        if (body_err_count > 0) has_errors = true;

        const is_verified_sound = (try db.verifySastMir(entry.def_id)).is_verified_sound;
        if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
            try renderBuildSinkFiltered(
                allocator,
                db,
                def_fid,
                sast_sink,
                diag_renderer,
                stderr_writer,
                collector_opt,
                &pretty_cap,
                max_errors_limit,
                &has_errors,
                &warning_count,
            );
            if (sast_sink.hasErrors()) has_errors = true;
        }
        if (!is_verified_sound) has_errors = true;

        if (!has_errors and (entry.kind == .const_decl or entry.kind == .extern_block)) {
            const ct_art_opt: ?query_db.ComptimeEvalArtifact =
                db.evalComptimeDef(entry.def_id) catch |ct_err| switch (ct_err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => blk: {
                        has_errors = true;
                        break :blk null;
                    },
                };
            if (db.getComptimeDiagnostics(entry.def_id)) |ct_sink| {
                try renderBuildSinkFiltered(
                    allocator,
                    db,
                    def_fid,
                    ct_sink,
                    diag_renderer,
                    stderr_writer,
                    collector_opt,
                    &pretty_cap,
                    max_errors_limit,
                    &has_errors,
                    &warning_count,
                );
                if (ct_sink.hasErrors()) has_errors = true;
            }
            if (ct_art_opt) |ct_art| {
                if (ct_art.has_errors) has_errors = true;
            }
        }
    }
    if (collector_opt == null) {
        try renderPrettyErrorCapFooter(diag_renderer, stderr_writer, pretty_cap, max_errors_limit);
    }
    return .{ .has_errors = has_errors, .warning_count = warning_count };
}

/// Verifies all reachable module files from `root_files` and renders any front-end/SAST/comptime diagnostics.
fn verifyAndRenderModuleDiagnostics(
    allocator: std.mem.Allocator,
    db: *query_db.CompilerDb,
    root_files: []const mem.FileId,
    diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !bool {
    return (try verifyAndRenderModuleDiagnosticsWithWarnings(
        allocator,
        db,
        root_files,
        diag_renderer,
        stderr_writer,
        false,
        collector_opt,
        max_errors_limit,
    )).has_errors;
}

/// Builds a `CodegenBackend` matching `(output_format, target_spec, is_release_mode, is_fuzz_enabled)`.
fn buildConfiguredBackend(
    output_format: OutputFormat,
    target_spec: codegen_abi.TargetSpec,
    is_release_mode: bool,
    is_fuzz_enabled: bool,
) codegen_abi.CodegenBackend {
    return switch (output_format) {
        .c => .{
            .tier_a_c99 = .{
                .target = target_spec,
                .is_release_mode = is_release_mode,
                .is_fuzz_instrumented = is_fuzz_enabled,
                .has_line_directives = true,
            },
        },
        .llvm => .{
            .tier_b_llvm = .{
                .target = target_spec,
                .opt_level = if (is_release_mode)
                    (if (target_spec.isFreestanding()) .release_small_oz else .release_fast_o2)
                else
                    .debug_o0,
                .is_release_mode = is_release_mode,
                .is_fuzz_instrumented = is_fuzz_enabled,
            },
        },
    };
}

/// Renders a single aligned CLI option row (`short_flag`, `long_flag`, `value_suffix`, and `summary`).
fn renderOptionLine(
    writer: *std.Io.Writer,
    style_config: StyleConfig,
    short_flag: ?[]const u8,
    long_flag: []const u8,
    value_suffix: ?[]const u8,
    col_width: usize,
    summary: []const u8,
) std.Io.Writer.Error!void {
    var flag_buf: [64]u8 = undefined;
    var flag_writer = std.Io.Writer.fixed(&flag_buf);
    if (short_flag) |short_str| {
        flag_writer.print("{s}, {s}", .{ short_str, long_flag }) catch unreachable;
    } else {
        flag_writer.print("    {s}", .{long_flag}) catch unreachable;
    }
    if (value_suffix) |suffix_str| {
        flag_writer.writeAll(suffix_str) catch unreachable;
    }
    const formatted_flag = flag_writer.buffered();
    const visual_cols = std.unicode.utf8CountCodepoints(formatted_flag) catch formatted_flag.len;
    try writer.writeAll("  ");
    try style_config.writeStyled(writer, .bold, formatted_flag);
    if (visual_cols < col_width) {
        try writer.splatByteAll(' ', col_width - visual_cols);
    } else {
        try writer.writeByte(' ');
    }
    try writer.writeAll(summary);
    try writer.writeByte('\n');
}

/// Loads `file_path` into `source_map` with its `LineIndex`, emitting `E0004` or `E0005` on failure.
fn loadSourceFileIntoVfs(
    io: std.Io,
    source_map: *vfs.VfsSourceMap,
    file_path: []const u8,
    sink: *DiagnosticSink,
) !?mem.FileId {
    const file_id = source_map.resolveOrCreatePath(io, file_path, .root) catch |vfs_err| switch (vfs_err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.FileTooLarge => {
            try sink.emit(.{
                .code = .e0005_source_file_size_exceeded,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "source file `{s}` exceeds the 64 MiB maximum size limit",
                    .{file_path},
                ),
            });
            return null;
        },
        else => {
            try sink.emit(.{
                .code = .e0004_source_file_io_error,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "failed to open or read source file `{s}`",
                    .{file_path},
                ),
            });
            return null;
        },
    };
    _ = try source_map.getLineIndex(file_id);
    return file_id;
}

/// Executes `corex translate-c <header.h>` and writes canonical `.cx` bindings to `-o <path>` or `stdout_writer`.
fn executeTranslateCSubcommand(
    allocator: std.mem.Allocator,
    io: std.Io,
    source_map: *vfs.VfsSourceMap,
    interner: *mem.StringInterner,
    sink: *DiagnosticSink,
    positional_args: []const []const u8,
    target_spec_opt: ?codegen_abi.TargetSpec,
    c_defines: []const c_frontend.MacroDefine,
    include_dirs: []const []const u8,
    is_internal_core: bool,
    output_path_opt: ?[]const u8,
    stdout_style: StyleConfig,
    stderr_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
) !u8 {
    // [1] Require a single `<header.h>` positional input path:
    if (positional_args.len == 0) {
        try emitMissingCliArgDiagnostic(
            sink,
            "missing required `<header.h>` argument for `corex translate-c`",
            "help: run `corex translate-c <header.h>` or `corex translate-c -o bindings.cx <header.h>`",
        );
        try DiagnosticRenderer.init(source_map, interner, stderr_style).renderAll(stderr_writer, sink);
        return 1;
    }
    if (positional_args.len > 1) {
        try sink.emit(.{
            .code = .e0001_unknown_cli_flag,
            .severity = .err,
            .message = try std.fmt.allocPrint(
                sink.arena.asAllocator(),
                "unexpected extra positional argument `{s}` for `corex translate-c`",
                .{positional_args[1]},
            ),
            .notes = &.{"help: `corex translate-c` accepts a single `<header.h>` path"},
        });
        try DiagnosticRenderer.init(source_map, interner, stderr_style).renderAll(stderr_writer, sink);
        return 1;
    }

    // [2] Load `<header.h>` into `VfsSourceMap` so `E0009` C spans render with source snippets:
    const header_path = positional_args[0];
    const active_target = target_spec_opt orelse codegen_abi.TargetSpec.host();
    const header_fid = (try loadSourceFileIntoVfs(io, source_map, header_path, sink)) orelse {
        try DiagnosticRenderer.init(source_map, interner, stderr_style).renderAll(stderr_writer, sink);
        return 1;
    };
    const header_source = source_map.getFileSource(header_fid) orelse "";

    // [3] Assemble `-I` search directories plus `<header.h>`'s parent directory for `#include "…"`:
    var effective_include_dirs: std.ArrayListUnmanaged([]const u8) = .empty;
    defer effective_include_dirs.deinit(allocator);
    var seen_include_dirs: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_include_dirs.deinit(allocator);
    for (include_dirs) |inc_dir| {
        if (!(try seen_include_dirs.getOrPut(allocator, inc_dir)).found_existing) {
            try effective_include_dirs.append(allocator, inc_dir);
        }
    }
    const header_dir = std.fs.path.dirname(header_path) orelse ".";
    if (!seen_include_dirs.contains(header_dir)) {
        try effective_include_dirs.append(allocator, header_dir);
    }

    // [4] Preprocess, parse, and translate C11/C23 declarations into formatted CoreX v1.0 `.cx` source:
    const translated_cx = c_translate.translateHeaderSource(
        allocator,
        header_source,
        header_path,
        header_fid,
        .{
            .target = active_target,
            .defines = c_defines,
            .include_dirs = effective_include_dirs.items,
            .include_loader = .{ .host_fs = io },
        },
        .{
            .is_internal_core = is_internal_core,
        },
        sink,
    ) catch |trans_err| switch (trans_err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => {
            if (sink.hasErrors()) {
                try DiagnosticRenderer.init(source_map, interner, stderr_style).renderAll(stderr_writer, sink);
            }
            return 1;
        },
    };
    defer allocator.free(translated_cx);

    if (sink.hasErrors()) {
        try DiagnosticRenderer.init(source_map, interner, stderr_style).renderAll(stderr_writer, sink);
        return 1;
    }

    // [5] Emit atomically to `-o <path>` or write directly to `stdout_writer`:
    if (output_path_opt) |dest_path| {
        codegen_abi.writeArtifactAtomic(io, allocator, dest_path, translated_cx) catch {
            try sink.emit(.{
                .code = .e0004_source_file_io_error,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "failed to write translated CoreX bindings file `{s}`",
                    .{dest_path},
                ),
            });
            try DiagnosticRenderer.init(source_map, interner, stderr_style).renderAll(stderr_writer, sink);
            return 1;
        };
        try stdout_style.writeStatusHeader(
            stdout_writer,
            .success,
            Glyphs.SUCCESS,
            "translate-c",
            dest_path,
        );
        try stdout_writer.writeByte('\n');
        return 0;
    }

    try stdout_writer.writeAll(translated_cx);
    return 0;
}

/// Splits a comma- or whitespace-separated `-F` / `--features` string into `out_features` (`<= MAX_CLI_FEATURES`).
fn extractCliFeatureTokens(
    arena_alloc: std.mem.Allocator,
    raw_spec: []const u8,
    out_features: *std.ArrayListUnmanaged([]const u8),
) !void {
    var seen_features: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_features.deinit(arena_alloc);
    for (out_features.items) |existing_feat| {
        try seen_features.put(arena_alloc, existing_feat, {});
    }

    var cursor: usize = 0;
    while (cursor < raw_spec.len and out_features.items.len < MAX_CLI_FEATURES) {
        while (cursor < raw_spec.len and
            (raw_spec[cursor] == ',' or std.ascii.isWhitespace(raw_spec[cursor]))) : (cursor += 1)
        {}
        const start = cursor;
        while (cursor < raw_spec.len and
            raw_spec[cursor] != ',' and !std.ascii.isWhitespace(raw_spec[cursor])) : (cursor += 1)
        {}
        if (cursor > start) {
            const token_slice = raw_spec[start..cursor];
            if (!seen_features.contains(token_slice)) {
                const duped_feat = try arena_alloc.dupe(u8, token_slice);
                try seen_features.put(arena_alloc, duped_feat, {});
                try out_features.append(arena_alloc, duped_feat);
            }
        }
    }
}

/// Walks upward from `start_dir` up to `MAX_MANIFEST_ANCESTOR_HOPS` directories looking for `corex.toml`.
fn discoverNearestManifestFromDirUpward(
    allocator: std.mem.Allocator,
    io: std.Io,
    start_dir: []const u8,
) !?[]u8 {
    const start_real = std.Io.Dir.cwd().realPathFileAlloc(io, start_dir, allocator) catch {
        const fallback_toml = try std.fs.path.join(allocator, &.{ start_dir, "corex.toml" });
        if (std.Io.Dir.cwd().openFile(io, fallback_toml, .{ .mode = .read_only })) |local_file| {
            local_file.close(io);
            return fallback_toml;
        } else |_| {
            allocator.free(fallback_toml);
            return null;
        }
    };
    defer allocator.free(start_real);

    var cur_dir: []const u8 = start_real;
    var hop: usize = 0;
    while (hop < MAX_MANIFEST_ANCESTOR_HOPS) : (hop += 1) {
        const cand_toml = try std.fs.path.join(allocator, &.{ cur_dir, "corex.toml" });
        if (std.Io.Dir.cwd().openFile(io, cand_toml, .{ .mode = .read_only })) |opened| {
            opened.close(io);
            return cand_toml;
        } else |_| {
            allocator.free(cand_toml);
        }
        const parent_opt = std.fs.path.dirname(cur_dir) orelse break;
        if (std.mem.eql(u8, parent_opt, cur_dir)) break;
        cur_dir = parent_opt;
    }
    return null;
}

/// Walks upward from `.` up to `MAX_MANIFEST_ANCESTOR_HOPS` directories looking for `corex.toml`.
fn discoverNearestManifestUpward(allocator: std.mem.Allocator, io: std.Io) !?[]u8 {
    return discoverNearestManifestFromDirUpward(allocator, io, ".");
}

/// Returns `true` when `cx_path` is a `src/` or configured entry/member source file of `toml_path`.
fn isCxFileOwnedByManifest(
    allocator: std.mem.Allocator,
    io: std.Io,
    interner: *mem.StringInterner,
    source_map: *vfs.VfsSourceMap,
    toml_path: []const u8,
    cx_path: []const u8,
    cfg_env: *const symbol_resolver.CfgEnv,
) !bool {
    const raw_canon_cx = std.Io.Dir.cwd().realPathFileAlloc(io, cx_path, allocator) catch return false;
    defer allocator.free(raw_canon_cx);
    const norm_cx = try allocator.alloc(u8, raw_canon_cx.len);
    defer allocator.free(norm_cx);
    for (raw_canon_cx, 0..) |ch_val, i| {
        norm_cx[i] = if (ch_val == '\\') '/' else ch_val;
    }

    if (std.Io.Dir.cwd().realPathFileAlloc(io, std.fs.path.dirname(toml_path) orelse ".", allocator)) |raw_canon_toml_dir| {
        defer allocator.free(raw_canon_toml_dir);
        const norm_toml_dir = try allocator.alloc(u8, raw_canon_toml_dir.len);
        defer allocator.free(norm_toml_dir);
        for (raw_canon_toml_dir, 0..) |ch_val, i| {
            norm_toml_dir[i] = if (ch_val == '\\') '/' else ch_val;
        }
        const src_prefix = try std.fmt.allocPrint(allocator, "{s}/src/", .{std.mem.trimEnd(u8, norm_toml_dir, "/")});
        defer allocator.free(src_prefix);
        if (std.mem.startsWith(u8, norm_cx, src_prefix)) return true;
    } else |_| {}

    var probe_sink = DiagnosticSink.init(allocator);
    defer probe_sink.deinit();
    const toml_fid = (loadSourceFileIntoVfs(io, source_map, toml_path, &probe_sink) catch null) orelse return false;
    var bundle = pkg_manifest.loadWorkspaceManifestBundle(
        io,
        allocator,
        interner,
        toml_path,
        toml_fid,
        cfg_env,
        &probe_sink,
    ) catch return false;
    defer bundle.deinit();
    if (probe_sink.hasErrors()) return false;

    for (bundle.members) |member| {
        if (std.Io.Dir.cwd().realPathFileAlloc(io, member.abs_dir, allocator)) |raw_mem_dir| {
            defer allocator.free(raw_mem_dir);
            const norm_mem_dir = try allocator.alloc(u8, raw_mem_dir.len);
            defer allocator.free(norm_mem_dir);
            for (raw_mem_dir, 0..) |ch_val, i| {
                norm_mem_dir[i] = if (ch_val == '\\') '/' else ch_val;
            }
            const mem_src_prefix = try std.fmt.allocPrint(allocator, "{s}/src/", .{std.mem.trimEnd(u8, norm_mem_dir, "/")});
            defer allocator.free(mem_src_prefix);
            if (std.mem.startsWith(u8, norm_cx, mem_src_prefix)) return true;
        } else |_| {}

        var cand_rels: [8][]const u8 = undefined;
        var cand_len: usize = 0;
        if (member.manifest.package) |pkg_meta| {
            if (pkg_meta.root_module != .empty and cand_len < cand_rels.len) {
                cand_rels[cand_len] = interner.get(pkg_meta.root_module);
                cand_len += 1;
            }
        }
        if (member.manifest.lib_target) |lib_tgt| {
            if (lib_tgt.path != .empty and cand_len < cand_rels.len) {
                cand_rels[cand_len] = interner.get(lib_tgt.path);
                cand_len += 1;
            }
        }
        for (member.manifest.bin_targets) |bin_tgt| {
            if (bin_tgt.path != .empty and cand_len < cand_rels.len) {
                cand_rels[cand_len] = interner.get(bin_tgt.path);
                cand_len += 1;
            }
        }
        for (cand_rels[0..cand_len]) |rel_entry| {
            const joined = try std.fs.path.join(allocator, &.{ member.abs_dir, rel_entry });
            defer allocator.free(joined);
            if (std.Io.Dir.cwd().realPathFileAlloc(io, joined, allocator)) |canon_entry| {
                defer allocator.free(canon_entry);
                var is_match = canon_entry.len == norm_cx.len;
                if (is_match) {
                    for (canon_entry, 0..) |ch_val, i| {
                        const norm_ch: u8 = if (ch_val == '\\') '/' else ch_val;
                        if (norm_ch != norm_cx[i]) {
                            is_match = false;
                            break;
                        }
                    }
                }
                if (is_match) return true;
            } else |_| {}
        }
    }
    return false;
}

/// Scans a `.cx` source buffer for active inline `use "…"` imports and bare top-level `use <root>/…` identifiers.
fn scanRootCxSourceImports(
    allocator: std.mem.Allocator,
    interner: *mem.StringInterner,
    cfg_env: *const symbol_resolver.CfgEnv,
    file_id: mem.FileId,
    source: []const u8,
    inline_out: *std.ArrayListUnmanaged(symbol_resolver.InlineUseImport),
    bare_roots_out: *std.ArrayListUnmanaged([]u8),
    sink: *DiagnosticSink,
) !void {
    var tok_buf = syntax_arenas.TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = syntax_arenas.LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = syntax_arenas.AstArena.init(allocator);
    defer ast_arena.deinit();
    var local_parse_sink = DiagnosticSink.init(allocator);
    defer local_parse_sink.deinit();

    _ = try parser.parseSource(
        source,
        file_id,
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &local_parse_sink,
        interner,
    );

    const extracted_inlines = try symbol_resolver.extractActiveInlineUseImports(
        allocator,
        interner,
        cfg_env,
        file_id,
        source,
        &tok_buf,
        &cst_arena,
        sink,
    );
    defer allocator.free(extracted_inlines);
    for (extracted_inlines) |inl_item| {
        try inline_out.append(allocator, inl_item);
    }

    // Collect first identifier segment of bare `use <ident>/…;` declarations for zero-friction auto-sync:
    var seen_bare_roots: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_bare_roots.deinit(allocator);
    for (bare_roots_out.items) |existing_root| {
        try seen_bare_roots.put(allocator, existing_root, {});
    }
    var cursor: usize = 0;
    const node_cnt = cst_arena.countNodes();
    while (cursor < node_cnt) : (cursor += 1) {
        const node_id = mem.CstNodeIndex.fromInt(@intCast(cursor));
        const node = cst_arena.getNode(node_id);
        if (node.kind == .file_cfg_directive) {
            const is_file_active = symbol_resolver.evaluateFileCfgFromTokens(
                cfg_env,
                file_id,
                &tok_buf,
                source,
                null,
            );
            if (!is_file_active) break;
            cursor += @max(@as(usize, node.subtree_size), 1) - 1;
            continue;
        }
        if (node.kind != .use_item) continue;
        const sub_end = @min(cursor + @max(@as(usize, node.subtree_size), 1), node_cnt);
        if (symbol_resolver.extractHeaderUseSpecView(source, file_id, &tok_buf, &cst_arena, node_id)) |hdr_view| {
            if (hdr_view.kind == .rooted_path and hdr_view.segment_count > 0) {
                const seg_slice = hdr_view.segmentSlice(0);
                if (seg_slice.len > 0 and
                    !std.mem.eql(u8, seg_slice, "self") and
                    !pkg_manifest.RESERVED_PKG_NAME_MAP.has(seg_slice) and
                    !seen_bare_roots.contains(seg_slice))
                {
                    const duped_root = try allocator.dupe(u8, seg_slice);
                    try seen_bare_roots.put(allocator, duped_root, {});
                    try bare_roots_out.append(allocator, duped_root);
                }
            }
            cursor = sub_end - 1;
            continue;
        }
        if (parser.extractInlineUseDeclView(source, file_id, &tok_buf, &cst_arena, node_id, .none) != null) {
            cursor = sub_end - 1;
            continue;
        }
        var sub_cur = cursor + 1;
        while (sub_cur < sub_end) : (sub_cur += 1) {
            const sub_node = cst_arena.getNode(mem.CstNodeIndex.fromInt(@intCast(sub_cur)));
            if (sub_node.kind != .use_tree and sub_node.kind != .use_module_spec) continue;
            const tree_end = @min(sub_cur + @max(@as(usize, sub_node.subtree_size), 1), sub_end);
            var leaf_cur = sub_cur + 1;
            while (leaf_cur < tree_end) : (leaf_cur += 1) {
                const leaf = cst_arena.getNode(mem.CstNodeIndex.fromInt(@intCast(leaf_cur)));
                if (leaf.subtree_size <= 1 and !leaf.flags.is_missing_or_injected and
                    !leaf.token.isNone() and leaf.token.asInt() < tok_buf.countTokens())
                {
                    const tok_rec = tok_buf.getToken(leaf.token);
                    if (tok_rec.kind == .ident) {
                        const seg_slice = source[tok_rec.byte_offset .. tok_rec.byte_offset + tok_rec.byte_len];
                        if (!pkg_manifest.RESERVED_PKG_NAME_MAP.has(seg_slice) and !seen_bare_roots.contains(seg_slice)) {
                            const duped_root = try allocator.dupe(u8, seg_slice);
                            try seen_bare_roots.put(allocator, duped_root, {});
                            try bare_roots_out.append(allocator, duped_root);
                        }
                        break;
                    }
                }
            }
            break;
        }
        cursor = sub_end - 1;
    }
}

/// Mounted executable `[[bin]]` target entry for `.root` multi-binary workspaces.
const RootBinEntry = struct {
    /// Executable binary target name (`[[bin]].name` or `pkg_node.canonical_name`).
    bin_name: []const u8,
    /// Mounted `FileId` of the binary entry `.cx` file.
    bin_fid: mem.FileId,
};

/// Parsed `@test(…)` / `@bench(…)` attribute overrides forwarded into synthesized `cx.test` / `cx.bench` hooks.
const RunnerItemAttrMeta = struct {
    /// `true` when `ignore: true` or a non-empty `ignore: "reason"` string is present.
    is_ignored: bool = false,
    /// Normalized boolean literal (`"true"` or `"false"`) when `should_panic` is set on `@test`.
    should_panic_expr: ?[]const u8 = null,
    /// Expected panic substring literal when `@test(should_panic: "…")` specifies a message.
    expected_panic_msg_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `timeout_ms` is set on `@test`.
    timeout_ms_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `sim_liveness` is set on `@test`.
    sim_liveness_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `prop_runs` is set on `@test`.
    prop_runs_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `warmup_ms` is set on `@bench`.
    warmup_ms_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `measurement_ms` is set on `@bench`.
    measurement_ms_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `sample_count` is set on `@bench`.
    sample_count_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `min_iters` is set on `@bench`.
    min_iters_expr: ?[]const u8 = null,
    /// Raw or resolved expression slice when `outlier_z_threshold` is set on `@bench`.
    outlier_z_threshold_expr: ?[]const u8 = null,
};

/// Discovered `test "…"` or `bench "…"` declaration metadata for synthesized VFS runner generation.
const DiscoveredRunnerItem = struct {
    /// Symbol table index of the `.fn_sym` test or benchmark declaration.
    sym_idx: symbol_resolver.SymbolIndex,
    /// Defining source `FileId`.
    file_id: mem.FileId,
    /// Unquoted human-readable test or benchmark description slice.
    display_name: []const u8,
    /// `true` when declared with `async test "…"`.
    is_async: bool,
    /// `true` when returning `unit!E` (`Result[unit, E]`) rather than `unit`.
    is_fallible_result: bool,
    /// Error payload `TypeId` `E` when `is_fallible_result` is `true` (`.err_ty` otherwise).
    err_ty: mem.TypeId = .err_ty,
    /// Formal parameter count (`0` or `1`).
    param_count: usize,
    /// Parameter `TypeId` when `param_count == 1` (`.err_ty` otherwise).
    param_ty: mem.TypeId,
    /// `true` when `param_count == 1` and `param_ty` is `&[u8]`.
    is_raw_byte_slice_param: bool,
    /// Optional `@test(…)` / `@bench(…)` keyword argument overrides.
    attr_meta: RunnerItemAttrMeta = .{},
};

/// Renders diagnostics from `sink` or `db` when `compileModuleArtifact` aborts so `stderr` is never empty.
fn renderCompileFailureDiagnostics(
    allocator: std.mem.Allocator,
    db: *query_db.CompilerDb,
    primary_root_fid: mem.FileId,
    verify_files: []const mem.FileId,
    is_release_mode: bool,
    sink: *DiagnosticSink,
    diag_renderer: DiagnosticRenderer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !void {
    const active_vfs = diag_renderer.source_map;
    if (sink.diagnostics.items.len > 0 or sink.truncated_error_count > 0) {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            active_vfs,
            &db.interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return;
    }
    var combined_verify: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer combined_verify.deinit(allocator);
    if (!primary_root_fid.isNone()) {
        try combined_verify.append(allocator, primary_root_fid);
    }
    for (verify_files) |vfid| {
        if (vfid != primary_root_fid) try combined_verify.append(allocator, vfid);
    }
    if (try verifyAndRenderModuleDiagnostics(
        allocator,
        db,
        combined_verify.items,
        diag_renderer,
        stderr_writer,
        collector_opt,
        max_errors_limit,
    )) {
        return;
    }
    if (db.getOptimizedMirDiagnostics(primary_root_fid, is_release_mode)) |opt_sink| {
        if (opt_sink.diagnostics.items.len > 0 or opt_sink.truncated_error_count > 0) {
            try renderOrCollectSinkCapped(
                allocator,
                collector_opt,
                active_vfs,
                &db.interner,
                diag_renderer,
                stderr_writer,
                opt_sink,
                null,
                max_errors_limit,
            );
            return;
        }
    }
    try sink.emit(.{
        .code = .e0007_codegen_backend_failure,
        .severity = .err,
        .primary_span = mem.Span.init(primary_root_fid, 0, 0),
        .message = "module compilation aborted due to front-end or MIR verification errors",
    });
    try flushOuterCliSink(
        allocator,
        collector_opt,
        active_vfs,
        &db.interner,
        diag_renderer,
        stderr_writer,
        sink,
        max_errors_limit,
    );
}

/// Returns `true` when `raw_ty` unwraps to a shared byte slice (`&[u8]` or `[u8]`).
fn isSharedByteSliceParamType(
    pool: *const @TypeOf(@as(query_db.CompilerDb, undefined).type_pool),
    raw_ty: mem.TypeId,
) bool {
    const unwrapped = pool.unwrapUnderlyingType(raw_ty);
    if (unwrapped.isError() or unwrapped.isPrimitiveOrSentinel()) return false;
    const outer_node = pool.getNode(unwrapped);
    if (outer_node.tag == .slice_ty) {
        return pool.unwrapUnderlyingType(mem.TypeId.fromInt(outer_node.lhs)) == .u8_ty;
    }
    if (outer_node.tag == .ref_ty) {
        const pointee = pool.unwrapUnderlyingType(mem.TypeId.fromInt(outer_node.lhs));
        if (!pointee.isError() and !pointee.isPrimitiveOrSentinel()) {
            const inner_node = pool.getNode(pointee);
            return inner_node.tag == .slice_ty and
                pool.unwrapUnderlyingType(mem.TypeId.fromInt(inner_node.lhs)) == .u8_ty;
        }
    }
    return false;
}

/// Resolved scalar literal kind extracted from an `@test` / `@bench` argument or module-scope `const`.
const ResolvedAttrLiteralKind = enum(u8) {
    /// Boolean literal (`true` or `false`).
    bool_lit,
    /// String or raw-string literal (`"…"` or `r#"…"#`).
    str_lit,
    /// Numeric or arbitrary scalar expression slice.
    other_expr,
};

/// Resolved literal token slice and classification for `@test` / `@bench` option synthesis.
const ResolvedAttrLiteral = struct {
    /// Classification of `expr_text`.
    kind: ResolvedAttrLiteralKind,
    /// Interned or source-backed CoreX expression slice safe to splice into `__corex_test_runner.cx`.
    expr_text: []const u8,
};

/// Resolves a module-scope `const` identifier in `enclosing_scope` to its underlying literal token slice.
fn resolveRunnerAttrConstBinding(
    db: *query_db.CompilerDb,
    enclosing_scope: symbol_resolver.ScopeId,
    raw_ident: []const u8,
) !?ResolvedAttrLiteral {
    if (enclosing_scope.isNone() or raw_ident.len == 0) return null;
    var cur_scope = enclosing_scope;
    var cur_name = raw_ident;
    var hop: u8 = 0;
    while (hop < 8) : (hop += 1) {
        const name_id = db.interner.lookup(cur_name) orelse return null;
        const found_idx = switch (db.symbol_table.lookupLexical(
            cur_scope,
            name_id,
            symbol_resolver.NamespaceMask.VALUE_OR_CONST,
        )) {
            .found => |idx| db.symbol_table.unwrapAliasSymbolIdx(idx),
            else => return null,
        };
        if (found_idx.isNone() or found_idx.asInt() >= db.symbol_table.symbols.items.len) return null;
        const const_sym = db.symbol_table.getSymbol(found_idx).*;
        if (const_sym.kind != .const_sym or const_sym.ast_node.isNone()) return null;
        const const_fid = const_sym.decl_span.file_id;
        if (const_fid.isNone()) return null;
        const const_parsed = try db.parseCst(const_fid);
        if (const_sym.ast_node.asInt() >= const_parsed.ast_arena.countNodes()) return null;
        const decl_node = const_parsed.ast_arena.getNode(const_sym.ast_node);
        if (decl_node.rhs.tag != .node) return null;
        const init_idx = mem.NodeIndex.fromInt(decl_node.rhs.payload);
        if (init_idx.isNone() or init_idx.asInt() >= const_parsed.ast_arena.countNodes()) return null;
        const init_node = const_parsed.ast_arena.getNode(init_idx);
        const const_src = try db.getSourceText(const_fid);
        if (init_node.main_token.isNone() or init_node.main_token.asInt() >= const_parsed.token_buffer.countTokens()) {
            return null;
        }
        const init_tok = init_node.main_token;
        const init_kind = const_parsed.token_buffer.getToken(init_tok).kind;
        const init_lex = symbol_resolver.extractTokenSlice(const_src, &const_parsed.token_buffer, init_tok);
        if (init_kind == .kw_true) {
            return .{ .kind = .bool_lit, .expr_text = "true" };
        } else if (init_kind == .kw_false) {
            return .{ .kind = .bool_lit, .expr_text = "false" };
        } else if (init_node.tag == .string_lit or init_kind == .string_lit) {
            const str_id = try db.interner.intern(init_lex);
            return .{ .kind = .str_lit, .expr_text = db.interner.get(str_id) };
        } else if (init_kind == .int_lit or init_kind == .float_lit) {
            const num_id = try db.interner.intern(init_lex);
            return .{ .kind = .other_expr, .expr_text = db.interner.get(num_id) };
        } else if (init_node.tag == .ident_expr and symbol_resolver.isIdentifierToken(init_kind)) {
            cur_scope = const_sym.scope_id;
            cur_name = init_lex;
            continue;
        } else {
            const init_cst = const_parsed.ast_arena.getCstOrigin(init_idx);
            if (!init_cst.isNone() and init_cst.asInt() < const_parsed.cst_arena.countNodes()) {
                if (symbol_resolver.computeCstSubtreeSpan(
                    const_fid,
                    &const_parsed.token_buffer,
                    &const_parsed.cst_arena,
                    init_cst,
                )) |sp| {
                    if (sp.start_byte <= sp.end_byte and sp.end_byte <= const_src.len) {
                        const trimmed = std.mem.trim(u8, const_src[sp.start_byte..sp.end_byte], " \t\r\n");
                        if (trimmed.len > 0) {
                            const expr_id = try db.interner.intern(trimmed);
                            return .{ .kind = .other_expr, .expr_text = db.interner.get(expr_id) };
                        }
                    }
                }
            }
            return null;
        }
    }
    return null;
}

/// Scans an item's CST header tokens before top-level `test` / `bench` / `{` for `@test(…)` or `@bench(…)` options.
fn extractRunnerItemAttrMeta(
    db: *query_db.CompilerDb,
    file_id: mem.FileId,
    enclosing_scope: symbol_resolver.ScopeId,
    cst_node_idx: @TypeOf(@as(symbol_resolver.SymbolRecord, undefined).cst_node),
    is_bench_sub: bool,
) !RunnerItemAttrMeta {
    var meta: RunnerItemAttrMeta = .{};
    if (cst_node_idx.isNone()) return meta;
    const parsed_art = try db.parseCst(file_id);
    if (cst_node_idx.asInt() >= parsed_art.cst_arena.countNodes()) return meta;
    const cst_node = parsed_art.cst_arena.getNode(cst_node_idx);
    if (cst_node.token.isNone()) return meta;
    const source_text = try db.getSourceText(file_id);
    const tok_count: u32 = @intCast(parsed_art.token_buffer.countTokens());
    const start_tok: u32 = cst_node.token.asInt();
    const TokIdx = @TypeOf(cst_node.token);
    const target_attr_name: []const u8 = if (is_bench_sub) "bench" else "test";

    var outer_paren_depth: u32 = 0;
    var tok_i: u32 = start_tok;
    while (tok_i < tok_count) : (tok_i += 1) {
        const tok_idx = TokIdx.fromInt(tok_i);
        const kind = parsed_art.token_buffer.getToken(tok_idx).kind;
        if (outer_paren_depth > 0) {
            if (kind == .lparen or kind == .lbracket) {
                outer_paren_depth += 1;
            } else if (kind == .rparen or kind == .rbracket) {
                outer_paren_depth -= 1;
            }
            continue;
        }
        if (kind == .lbrace or kind == .eof) break;
        if (kind == .lparen or kind == .lbracket) {
            outer_paren_depth += 1;
            continue;
        }
        if (kind == .ident) {
            const ident_lex = symbol_resolver.extractTokenSlice(source_text, &parsed_art.token_buffer, tok_idx);
            if ((std.mem.eql(u8, ident_lex, "test") or std.mem.eql(u8, ident_lex, "bench")) and
                (tok_i == start_tok or parsed_art.token_buffer.getToken(TokIdx.fromInt(tok_i - 1)).kind != .at))
            {
                break;
            }
        }
        if (kind != .at or tok_i + 3 >= tok_count) continue;

        const attr_name_tok = TokIdx.fromInt(tok_i + 1);
        const attr_lex = symbol_resolver.extractTokenSlice(source_text, &parsed_art.token_buffer, attr_name_tok);
        if (!std.mem.eql(u8, attr_lex, target_attr_name)) continue;
        if (parsed_art.token_buffer.getToken(TokIdx.fromInt(tok_i + 2)).kind != .lparen) continue;

        var paren_depth: u32 = 1;
        var seg_start: u32 = tok_i + 3;
        var scan_i: u32 = seg_start;
        while (scan_i < tok_count and paren_depth > 0) : (scan_i += 1) {
            const scan_tok = TokIdx.fromInt(scan_i);
            const scan_kind = parsed_art.token_buffer.getToken(scan_tok).kind;
            const is_seg_end = (paren_depth == 1 and (scan_kind == .comma or scan_kind == .rparen));
            if (is_seg_end and scan_i >= seg_start + 2) {
                const key_tok = TokIdx.fromInt(seg_start);
                const sep_tok = TokIdx.fromInt(seg_start + 1);
                const key_kind = parsed_art.token_buffer.getToken(key_tok).kind;
                const sep_kind = parsed_art.token_buffer.getToken(sep_tok).kind;
                if (symbol_resolver.isIdentifierToken(key_kind) and (sep_kind == .colon or sep_kind == .eq)) {
                    const key_lex = symbol_resolver.extractTokenSlice(source_text, &parsed_art.token_buffer, key_tok);
                    const val_first_tok = TokIdx.fromInt(seg_start + 2);
                    const val_last_tok = TokIdx.fromInt(scan_i - 1);
                    const first_sp = parsed_art.token_buffer.getTokenSpan(file_id, val_first_tok);
                    const last_sp = parsed_art.token_buffer.getTokenSpan(file_id, val_last_tok);
                    const val_first_kind = parsed_art.token_buffer.getToken(val_first_tok).kind;
                    const raw_val_slice = if (first_sp.start_byte <= last_sp.end_byte and last_sp.end_byte <= source_text.len)
                        std.mem.trim(u8, source_text[first_sp.start_byte..last_sp.end_byte], " \t\r\n")
                    else
                        "";
                    var eff_kind: ResolvedAttrLiteralKind = if (val_first_kind == .kw_true or val_first_kind == .kw_false)
                        .bool_lit
                    else if (val_first_kind == .string_lit)
                        .str_lit
                    else
                        .other_expr;
                    var val_slice: []const u8 = raw_val_slice;
                    if (val_first_tok == val_last_tok and symbol_resolver.isIdentifierToken(val_first_kind) and
                        val_first_kind != .kw_true and val_first_kind != .kw_false)
                    {
                        if (try resolveRunnerAttrConstBinding(db, enclosing_scope, raw_val_slice)) |resolved_lit| {
                            eff_kind = resolved_lit.kind;
                            val_slice = resolved_lit.expr_text;
                        }
                    }
                    if (std.mem.eql(u8, key_lex, "ignore")) {
                        if (eff_kind == .bool_lit and std.mem.eql(u8, val_slice, "true")) {
                            meta.is_ignored = true;
                        } else if (eff_kind == .str_lit and val_slice.len > 2 and
                            !std.mem.eql(u8, val_slice, "\"\""))
                        {
                            meta.is_ignored = true;
                        }
                    } else if (!is_bench_sub) {
                        if (std.mem.eql(u8, key_lex, "should_panic")) {
                            if (eff_kind == .str_lit and val_slice.len >= 2) {
                                meta.should_panic_expr = "true";
                                meta.expected_panic_msg_expr = val_slice;
                            } else if (eff_kind == .bool_lit) {
                                meta.should_panic_expr = val_slice;
                            } else if (val_slice.len > 0) {
                                meta.should_panic_expr = val_slice;
                            }
                        } else if (std.mem.eql(u8, key_lex, "timeout_ms") and val_slice.len > 0) {
                            meta.timeout_ms_expr = val_slice;
                        } else if (std.mem.eql(u8, key_lex, "sim_liveness") and val_slice.len > 0) {
                            meta.sim_liveness_expr = val_slice;
                        } else if (std.mem.eql(u8, key_lex, "prop_runs") and val_slice.len > 0) {
                            meta.prop_runs_expr = val_slice;
                        }
                    } else {
                        if (std.mem.eql(u8, key_lex, "warmup_ms") and val_slice.len > 0) {
                            meta.warmup_ms_expr = val_slice;
                        } else if (std.mem.eql(u8, key_lex, "measurement_ms") and val_slice.len > 0) {
                            meta.measurement_ms_expr = val_slice;
                        } else if (std.mem.eql(u8, key_lex, "sample_count") and val_slice.len > 0) {
                            meta.sample_count_expr = val_slice;
                        } else if (std.mem.eql(u8, key_lex, "min_iters") and val_slice.len > 0) {
                            meta.min_iters_expr = val_slice;
                        } else if (std.mem.eql(u8, key_lex, "outlier_z_threshold") and val_slice.len > 0) {
                            meta.outlier_z_threshold_expr = val_slice;
                        }
                    }
                }
            }
            if (scan_kind == .lparen or scan_kind == .lbracket or scan_kind == .lbrace) {
                paren_depth += 1;
            } else if (scan_kind == .rparen or scan_kind == .rbracket or scan_kind == .rbrace) {
                paren_depth -= 1;
                if (paren_depth == 0) {
                    tok_i = scan_i;
                    break;
                }
            } else if (paren_depth == 1 and scan_kind == .comma) {
                seg_start = scan_i + 1;
            }
        }
    }
    return meta;
}

/// Checks whether a mounted `stdlib/cx/<submod_name>.cx` module exports `fn_name` in `db.symbol_table`.
fn hasMountedCxStdlibRunnerFn(
    db: *const query_db.CompilerDb,
    submod_name: []const u8,
    fn_name: []const u8,
) bool {
    if (db.cx_stdlib_root_fid.isNone()) return false;
    const fn_sym_id = db.interner.lookup(fn_name) orelse return false;

    var suffix_buf: [128]u8 = undefined;
    if (std.fmt.bufPrint(&suffix_buf, "stdlib/cx/{s}.cx", .{submod_name})) |expected_suffix| {
        var fp_it = db.file_paths.iterator();
        while (fp_it.next()) |fp_kv| {
            const fid = mem.FileId.fromInt(fp_kv.key_ptr.*);
            if (db.getFilePackageId(fid) != .std_core) continue;
            if (std.mem.endsWith(u8, fp_kv.value_ptr.*, expected_suffix)) {
                if (db.symbol_table.file_module_scopes.get(fid.asInt())) |mod_scope| {
                    const fn_idx = db.symbol_table.unwrapAliasSymbolIdx(
                        db.symbol_table.lookupInScopeDirect(
                            mod_scope,
                            fn_sym_id,
                            symbol_resolver.NamespaceMask.VALUE_ONLY,
                        ),
                    );
                    if (!fn_idx.isNone() and db.symbol_table.getSymbol(fn_idx).visibility == .public) {
                        return true;
                    }
                }
            }
        }
    } else |_| {}

    const submod_id = db.interner.lookup(submod_name) orelse return false;
    const root_scope = if (!db.symbol_table.cx_prelude_scope.isNone())
        db.symbol_table.cx_prelude_scope
    else
        db.symbol_table.cx_root_scope;
    if (root_scope.isNone()) return false;

    const mod_sym_idx = db.symbol_table.unwrapAliasSymbolIdx(
        db.symbol_table.lookupInScopeDirect(root_scope, submod_id, symbol_resolver.NamespaceMask.VALUE_ONLY),
    );
    if (mod_sym_idx.isNone()) return false;
    const mod_sym = db.symbol_table.getSymbol(mod_sym_idx);
    if (mod_sym.flags.is_builtin or mod_sym.target_scope.isNone()) return false;

    const fn_idx = db.symbol_table.unwrapAliasSymbolIdx(
        db.symbol_table.lookupInScopeDirect(
            mod_sym.target_scope,
            fn_sym_id,
            symbol_resolver.NamespaceMask.VALUE_ONLY,
        ),
    );
    return !fn_idx.isNone() and db.symbol_table.getSymbol(fn_idx).visibility == .public;
}

/// Appends `raw_text` as an escaped CoreX string literal body (without surrounding quotes) into `out`.
fn appendEscapedCxStringBody(allocator: std.mem.Allocator, out: *std.ArrayListUnmanaged(u8), raw_text: []const u8) !void {
    for (raw_text) |byte_val| {
        switch (byte_val) {
            '\\' => try out.appendSlice(allocator, "\\\\"),
            '"' => try out.appendSlice(allocator, "\\\""),
            '\n' => try out.appendSlice(allocator, "\\n"),
            '\r' => try out.appendSlice(allocator, "\\r"),
            '\t' => try out.appendSlice(allocator, "\\t"),
            else => {
                if (byte_val < 0x20 or byte_val == 0x7F) {
                    var hex_buf: [4]u8 = undefined;
                    const esc = std.fmt.bufPrint(&hex_buf, "\\x{X:0>2}", .{byte_val}) catch unreachable;
                    try out.appendSlice(allocator, esc);
                } else {
                    try out.append(allocator, byte_val);
                }
            },
        }
    }
}

/// Writes `raw_text` as a JSON-escaped UTF-8 string body (without surrounding quotes) to `writer`.
fn writeJsonEscapedSlice(writer: *std.Io.Writer, raw_text: []const u8) !void {
    for (raw_text) |byte_val| {
        switch (byte_val) {
            '"' => try writer.writeAll("\\\""),
            '\\' => try writer.writeAll("\\\\"),
            '\n' => try writer.writeAll("\\n"),
            '\r' => try writer.writeAll("\\r"),
            '\t' => try writer.writeAll("\\t"),
            else => {
                if (byte_val < 0x20) {
                    try writer.print("\\u{X:0>4}", .{byte_val});
                } else {
                    try writer.writeByte(byte_val);
                }
            },
        }
    }
}

/// Synthesizes a minimal `--internal-core` fallback runner invoking `__cx_runner_item_<panic_idx>()` in isolation.
fn buildFallbackPanicRunnerSrc(
    allocator: std.mem.Allocator,
    async_use_stmt: []const u8,
    async_mod_prefix: []const u8,
    is_async: bool,
    panic_idx: usize,
    out_src: *std.ArrayListUnmanaged(u8),
) !void {
    var call_buf: [256]u8 = undefined;
    const call_stmt = if (is_async)
        std.fmt.bufPrint(
            &call_buf,
            "    _ = {s}.block_on(__cx_runner_item_{d}());\n",
            .{ async_mod_prefix, panic_idx },
        ) catch unreachable
    else
        std.fmt.bufPrint(&call_buf, "    _ = __cx_runner_item_{d}();\n", .{panic_idx}) catch unreachable;
    try out_src.appendSlice(allocator, "/# Fallback should_panic runner.\n\n");
    if (is_async and async_use_stmt.len > 0) {
        try out_src.appendSlice(allocator, async_use_stmt);
        try out_src.append(allocator, '\n');
    }
    try out_src.appendSlice(allocator, "/| Runs expected-panic test.\npub fn main(): i32 {\n");
    try out_src.appendSlice(allocator, call_stmt);
    try out_src.appendSlice(allocator, "    return 0;\n}\n");
}

/// Emits a CLI error and returns `true` when `--update-snapshots` (`-u`) conflicts with `--locked`/`--frozen`/CI/hermetic mode.
fn rejectForbiddenUpdateSnapshots(
    sink: *DiagnosticSink,
    exec_info: ExecuteSubcommandAction,
    environ_map: ?*const std.process.Environ.Map,
    is_hermetic_cfg: bool,
) !bool {
    if (exec_info.subcommand != .@"test" or !exec_info.is_update_snapshots) return false;
    var active_gate: ?[]const u8 = null;
    if (exec_info.is_frozen) {
        active_gate = "--frozen";
    } else if (exec_info.is_locked) {
        active_gate = "--locked";
    } else if (is_hermetic_cfg) {
        active_gate = "COREX_HERMETIC=1";
    } else if (environ_map) |env_m| {
        if (env_m.get("COREX_HERMETIC")) |raw_herm| {
            const trimmed = std.mem.trim(u8, raw_herm, " \t\r\n");
            if (std.mem.eql(u8, trimmed, "1") or std.ascii.eqlIgnoreCase(trimmed, "true")) {
                active_gate = "COREX_HERMETIC=1";
            }
        }
        if (active_gate == null) {
            if (env_m.get("CI")) |raw_ci| {
                const trimmed = std.mem.trim(u8, raw_ci, " \t\r\n");
                if (trimmed.len > 0 and
                    !std.mem.eql(u8, trimmed, "0") and
                    !std.ascii.eqlIgnoreCase(trimmed, "false"))
                {
                    active_gate = "CI";
                }
            }
        }
    }
    if (active_gate) |gate_label| {
        try sink.emit(.{
            .code = .e0001_unknown_cli_flag,
            .severity = .err,
            .message = try std.fmt.allocPrint(
                sink.arena.asAllocator(),
                "cannot use `--update-snapshots` (`-u`) when `{s}` is active",
                .{gate_label},
            ),
            .notes = &.{"help: golden `.snap` files are read-only under `--locked`, `--frozen`, `COREX_HERMETIC=1`, and `CI`"},
        });
        return true;
    }
    return false;
}

/// Discovers all active, non-ignored `test` or `bench` items in `target_fids` (including inline `mod`s) matching `filter_pattern`.
fn discoverTestOrBenchItems(
    allocator: std.mem.Allocator,
    source_map: *const vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    target_fids: []const mem.FileId,
    is_bench_sub: bool,
    filter_pattern: ?[]const u8,
    out_items: *std.ArrayListUnmanaged(DiscoveredRunnerItem),
) !void {
    var target_set: std.AutoHashMapUnmanaged(u32, void) = .empty;
    defer target_set.deinit(allocator);
    for (target_fids) |fid| {
        try target_set.put(allocator, fid.asInt(), {});
    }

    var mod_segments: std.ArrayListUnmanaged([]const u8) = .empty;
    defer mod_segments.deinit(allocator);
    var qualified_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer qualified_buf.deinit(allocator);

    var sym_i: usize = 0;
    while (sym_i < db.symbol_table.symbols.items.len) : (sym_i += 1) {
        const sym_idx = symbol_resolver.SymbolIndex.fromInt(@intCast(sym_i));
        const sym = db.symbol_table.symbols.items[sym_i];
        if (sym.kind != .fn_sym or sym.flags.is_cfg_disabled) continue;
        const is_matching_kind = if (is_bench_sub) sym.extra_flags.is_bench else sym.extra_flags.is_test;
        if (!is_matching_kind) continue;

        const fid = sym.decl_span.file_id;
        if (fid.isNone() or !target_set.contains(fid.asInt())) continue;
        if (db.getFileLiveSymbolBounds(fid)) |live_bounds| {
            if (sym_idx.asInt() < live_bounds.sym_start or sym_idx.asInt() >= live_bounds.sym_end) continue;
        }
        if (sym.scope_id.isNone()) continue;
        const item_scope_rec = db.symbol_table.scope_arena.getScope(sym.scope_id);
        if (item_scope_rec.kind != .module_scope) continue;
        if (!sym.owner_def_id.isNone()) {
            const file_mod_scope = db.symbol_table.file_module_scopes.get(fid.asInt()) orelse .none;
            if (sym.scope_id == file_mod_scope) continue;
        }

        // Walk enclosing inline `mod` scopes to check `@cfg` gates and build qualified inline-module prefix:
        mod_segments.clearRetainingCapacity();
        const file_root_scope = db.symbol_table.file_module_scopes.get(fid.asInt()) orelse .none;
        var cur_scope = sym.scope_id;
        var is_ancestor_cfg_disabled = false;
        var depth_guard: u8 = 0;
        while (!cur_scope.isNone() and cur_scope != file_root_scope and depth_guard < 32) : (depth_guard += 1) {
            const cur_rec = db.symbol_table.scope_arena.getScope(cur_scope);
            if (cur_rec.kind != .module_scope or cur_rec.parent.isNone()) break;
            var matched_mod_sym: ?symbol_resolver.SymbolRecord = null;
            for (db.symbol_table.getScopeMembers(cur_rec.parent)) |parent_mem_idx| {
                const parent_mem = db.symbol_table.getSymbol(parent_mem_idx).*;
                if (parent_mem.kind == .module_sym and parent_mem.target_scope == cur_scope and
                    parent_mem.decl_span.file_id == fid)
                {
                    matched_mod_sym = parent_mem;
                    break;
                }
            }
            if (matched_mod_sym) |mod_sym| {
                if (mod_sym.flags.is_cfg_disabled) {
                    is_ancestor_cfg_disabled = true;
                    break;
                }
                if (mod_sym.name_text.len > 0) {
                    try mod_segments.append(allocator, mod_sym.name_text);
                }
            }
            cur_scope = cur_rec.parent;
        }
        if (is_ancestor_cfg_disabled) continue;

        const decoded_opt = symbol_resolver.decodeDr24PlainStringAlloc(allocator, sym.name_text) catch null;
        defer if (decoded_opt) |decoded_buf| allocator.free(decoded_buf);
        const base_display_name: []const u8 = if (decoded_opt) |unescaped| blk_disp: {
            const disp_id = try db.interner.intern(unescaped);
            break :blk_disp db.interner.get(disp_id);
        } else if (sym.name_text.len >= 2 and
            sym.name_text[0] == '"' and
            sym.name_text[sym.name_text.len - 1] == '"')
            sym.name_text[1 .. sym.name_text.len - 1]
        else
            sym.name_text;

        const display_name: []const u8 = if (mod_segments.items.len > 0) blk_qual: {
            qualified_buf.clearRetainingCapacity();
            var rev_idx: usize = mod_segments.items.len;
            while (rev_idx > 0) {
                rev_idx -= 1;
                if (qualified_buf.items.len > 0) try qualified_buf.append(allocator, '.');
                try qualified_buf.appendSlice(allocator, mod_segments.items[rev_idx]);
            }
            try qualified_buf.appendSlice(allocator, " :: ");
            try qualified_buf.appendSlice(allocator, base_display_name);
            const qual_id = try db.interner.intern(qualified_buf.items);
            break :blk_qual db.interner.get(qual_id);
        } else base_display_name;

        if (filter_pattern) |pat_str| {
            const matches_name = std.mem.indexOf(u8, display_name, pat_str) != null;
            const matches_path = std.mem.indexOf(u8, source_map.getFilePath(fid), pat_str) != null;
            if (!matches_name and !matches_path) continue;
        }

        const attr_meta = try extractRunnerItemAttrMeta(db, fid, sym.scope_id, sym.cst_node, is_bench_sub);
        if (attr_meta.is_ignored) continue;

        const sig = db.type_pool.getFnSignatureView(sym.type_id) orelse continue;
        if (sig.paramCount() > 1) continue;
        const param_ty = if (sig.paramCount() == 1) sig.getParamType(0) else .err_ty;
        const is_fallible = sig.ret_ty != .unit_ty;
        const err_ty: mem.TypeId = if (is_fallible) blk_err_ty: {
            const uw_ret = db.type_pool.unwrapUnderlyingType(sig.ret_ty);
            if (!uw_ret.isError() and !uw_ret.isPrimitiveOrSentinel()) {
                const r_node = db.type_pool.getNode(uw_ret);
                if (r_node.tag == .result_ty) break :blk_err_ty mem.TypeId.fromInt(r_node.rhs);
            }
            break :blk_err_ty .err_ty;
        } else .err_ty;

        try out_items.append(allocator, .{
            .sym_idx = sym_idx,
            .file_id = fid,
            .display_name = display_name,
            .is_async = sig.is_async,
            .is_fallible_result = is_fallible,
            .err_ty = err_ty,
            .param_count = sig.paramCount(),
            .param_ty = param_ty,
            .is_raw_byte_slice_param = sig.paramCount() == 1 and
                isSharedByteSliceParamType(&db.type_pool, param_ty),
            .attr_meta = attr_meta,
        });
    }
}

/// Clones `base_env` and injects `COREX_TEST_*` / `COREX_BENCH_*` runtime configuration variables.
fn buildChildRunnerEnvironMap(
    allocator: std.mem.Allocator,
    base_env: ?*const std.process.Environ.Map,
    exec_info: ExecuteSubcommandAction,
) !std.process.Environ.Map {
    var child_env = if (base_env == null)
        ((std.process.Environ{ .block = .global }).createMap(allocator) catch std.process.Environ.Map.init(allocator))
    else
        std.process.Environ.Map.init(allocator);
    errdefer child_env.deinit();
    if (base_env) |existing_map| {
        var env_it = existing_map.iterator();
        while (env_it.next()) |entry| {
            try child_env.put(entry.key_ptr.*, entry.value_ptr.*);
        }
    }

    if (exec_info.is_diff_backends) {
        try child_env.put("COREX_DIFF_BACKENDS", "1");
    }
    var num_buf: [32]u8 = undefined;
    if (exec_info.subcommand == .@"test") {
        if (exec_info.diag_format.isMachineFormat()) {
            try child_env.put("COREX_TEST_FORMAT", "ndjson");
        }
        if (exec_info.fuzz_input_hex) |fuzz_hex| {
            try child_env.put("COREX_FUZZ_INPUT_HEX", fuzz_hex);
        }
        if (exec_info.is_sim_mode or exec_info.sim_seed != null or
            exec_info.sim_seeds != null or exec_info.is_sim_strict or exec_info.is_check_determinism)
        {
            try child_env.put("COREX_SIM_MODE", "1");
            const init_seed: u64 = exec_info.sim_seed orelse 0x9E37_79B9_7F4A_7C15;
            const seed_s = std.fmt.bufPrint(&num_buf, "{d}", .{init_seed}) catch "0";
            try child_env.put("COREX_SIM_SEED", seed_s);
        }
        if (exec_info.is_update_snapshots) {
            try child_env.put("COREX_UPDATE_SNAPSHOTS", "1");
        }
        if (exec_info.test_filter) |flt| {
            try child_env.put("COREX_TEST_FILTER", flt);
        }
        if (exec_info.test_jobs) |jobs_n| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{jobs_n}) catch "1";
            try child_env.put("COREX_TEST_JOBS", val_s);
        }
        if (exec_info.fuzz_max_len) |max_len| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{max_len}) catch "4096";
            try child_env.put("COREX_FUZZ_MAX_LEN", val_s);
        }
        if (exec_info.fuzz_runs) |runs_n| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{runs_n}) catch "0";
            try child_env.put("COREX_FUZZ_RUNS", val_s);
        }
        if (exec_info.fuzz_time_ms) |time_ms| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{time_ms}) catch "0";
            try child_env.put("COREX_FUZZ_TIME_MS", val_s);
        }
        if (exec_info.fuzz_timeout_ms) |timeout_ms| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{timeout_ms}) catch "1000";
            try child_env.put("COREX_FUZZ_TIMEOUT_MS", val_s);
        }
        if (exec_info.fuzz_shrink_time_ms) |shrink_ms| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{shrink_ms}) catch "5000";
            try child_env.put("COREX_FUZZ_SHRINK_TIME_MS", val_s);
        }
    } else if (exec_info.subcommand == .bench) {
        try child_env.put("COREX_BENCH_FORMAT", exec_info.bench_format.asStr());
        if (exec_info.bench_filter) |flt| {
            try child_env.put("COREX_BENCH_FILTER", flt);
        }
        if (exec_info.bench_baseline) |base_name| {
            try child_env.put("COREX_BENCH_BASELINE", base_name);
        }
        if (exec_info.bench_save_baseline) |save_name| {
            try child_env.put("COREX_BENCH_SAVE_BASELINE", save_name);
        }
        if (exec_info.bench_warmup_ms) |warmup_ms| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{warmup_ms}) catch "150";
            try child_env.put("COREX_BENCH_WARMUP_MS", val_s);
        } else if (exec_info.is_bench_quick) {
            try child_env.put("COREX_BENCH_WARMUP_MS", "15");
        }
        if (exec_info.bench_measurement_ms) |meas_ms| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{meas_ms}) catch "0";
            try child_env.put("COREX_BENCH_MEASUREMENT_MS", val_s);
        } else if (exec_info.is_bench_quick) {
            try child_env.put("COREX_BENCH_MEASUREMENT_MS", "50");
        }
        if (exec_info.bench_min_iters) |min_it| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{min_it}) catch "1";
            try child_env.put("COREX_BENCH_MIN_ITERS", val_s);
        }
        if (exec_info.bench_sample_count) |samp_n| {
            const val_s = std.fmt.bufPrint(&num_buf, "{d}", .{samp_n}) catch "100";
            try child_env.put("COREX_BENCH_SAMPLE_COUNT", val_s);
        } else if (exec_info.is_bench_quick) {
            try child_env.put("COREX_BENCH_SAMPLE_COUNT", "10");
        }
    }
    return child_env;
}

/// Synthesizes a fallback `test_fail` or `fuzz_fail` event when a runner fails without structured IPC frames.
fn emitFallbackRunnerFailure(
    allocator: std.mem.Allocator,
    collector: *MachineOutputCollector,
    source_map: *vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    items: []const DiscoveredRunnerItem,
    fallback_fid: mem.FileId,
    stem_label: []const u8,
    info: ExecuteSubcommandAction,
    active_seed_opt: ?u64,
    mode: json_renderer.TestExecMode,
    raw_stderr: []const u8,
    default_msg: []const u8,
) !void {
    const first_opt: ?DiscoveredRunnerItem = if (items.len > 0) items[0] else null;
    const test_name = if (first_opt) |first_item| first_item.display_name else stem_label;
    const item_fid = if (first_opt) |first_item| first_item.file_id else fallback_fid;
    const decl_span = if (first_opt) |first_item|
        db.symbol_table.getSymbol(first_item.sym_idx).decl_span
    else
        mem.Span.init(item_fid, 0, 0);
    const span4 = json_renderer.resolveSpan4(source_map, decl_span);
    const raw_path = if (!item_fid.isNone()) source_map.getFilePath(item_fid) else "<cli>";
    const msg_slice = extractFallbackTestFailureMsg(raw_stderr, default_msg);

    const is_fuzz_item = if (first_opt) |first_item|
        (first_item.param_count == 1 or info.is_fuzz_enabled or info.fuzz_input_hex != null)
    else
        (info.is_fuzz_enabled or info.fuzz_input_hex != null);

    const needs_filter_quotes = test_name.len == 0 or
        std.mem.indexOfAny(u8, test_name, " \t\r\n\"'\\$&|;()<>?*[]`!#") != null;
    var filter_arg_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer filter_arg_buf.deinit(allocator);
    if (needs_filter_quotes) {
        try filter_arg_buf.appendSlice(allocator, "--filter=\"");
        for (test_name) |ch_byte| {
            if (ch_byte == '"' or ch_byte == '\\') {
                try filter_arg_buf.append(allocator, '\\');
            }
            try filter_arg_buf.append(allocator, ch_byte);
        }
        try filter_arg_buf.append(allocator, '"');
    } else {
        try filter_arg_buf.appendSlice(allocator, "--filter=");
        try filter_arg_buf.appendSlice(allocator, test_name);
    }

    if (is_fuzz_item) {
        const hex_in = info.fuzz_input_hex orelse "";
        const replay_cmd = try std.fmt.allocPrint(
            allocator,
            "corex test --fuzz-input=0x{s} {s}",
            .{ hex_in, filter_arg_buf.items },
        );
        defer allocator.free(replay_cmd);
        try collector.recordFuzzFailure(.{
            .test_name = test_name,
            .runs = 1,
            .shrunk = @intCast(hex_in.len / 2),
            .seed = active_seed_opt orelse 0,
            .file = raw_path,
            .span = span4,
            .input_hex = hex_in,
            .msg = msg_slice,
            .replay = replay_cmd,
        }, source_map);
    } else {
        const replay_cmd = if (mode == .diff_backends)
            try std.fmt.allocPrint(allocator, "corex test --diff-backends {s}", .{filter_arg_buf.items})
        else if (active_seed_opt) |seed_val|
            try std.fmt.allocPrint(
                allocator,
                "corex test --sim --seed=0x{X:0>16} {s}",
                .{ seed_val, filter_arg_buf.items },
            )
        else
            try std.fmt.allocPrint(allocator, "corex test {s}", .{filter_arg_buf.items});
        defer allocator.free(replay_cmd);
        try collector.recordTestFailure(.{
            .test_name = test_name,
            .mode = mode,
            .seed = active_seed_opt,
            .file = raw_path,
            .span = span4,
            .msg = msg_slice,
            .replay = replay_cmd,
        }, source_map);
    }
}

/// Synthesizes `__corex_test_runner.cx` / `__corex_bench_runner.cx` (or runs standalone `fn main`) for `test` and `bench`.
fn executeCxTestOrBenchSuite(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    source_map: *vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    sink: *DiagnosticSink,
    exec_info: ExecuteSubcommandAction,
    root_entry_fids: []const mem.FileId,
    target_fids: []const mem.FileId,
    primary_stem: []const u8,
    workspace_root: []const u8,
    extra_libs: []const []const u8,
    is_core_kernel_only: bool,
    diag_renderer: DiagnosticRenderer,
    stdout_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !u8 {
    const is_bench_sub = exec_info.subcommand == .bench;
    const sub_label = if (is_bench_sub) "bench" else "test";
    const is_machine = collector_opt != null;
    if (try rejectForbiddenUpdateSnapshots(sink, exec_info, environ_map, false)) {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            &db.interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }
    const prev_fuzz = db.active_fuzz_instrumented;
    const prev_sim = db.is_sim_mode;
    db.setFuzzInstrumented(exec_info.is_fuzz_enabled);
    const is_sim_requested = !is_bench_sub and
        (exec_info.is_sim_mode or exec_info.sim_seed != null or
            exec_info.sim_seeds != null or exec_info.is_sim_strict or exec_info.is_check_determinism);
    db.setSimMode(is_sim_requested);
    if (db.active_fuzz_instrumented != prev_fuzz or db.is_sim_mode != prev_sim) {
        var mounted_fids: std.ArrayListUnmanaged(mem.FileId) = .empty;
        defer mounted_fids.deinit(allocator);
        var src_it = db.source_inputs.keyIterator();
        while (src_it.next()) |raw_fid_ptr| {
            try mounted_fids.append(allocator, mem.FileId.fromInt(raw_fid_ptr.*));
        }
        std.mem.sort(mem.FileId, mounted_fids.items, {}, struct {
            /// Orders mounted `FileId`s monotonically so `core` and `stdlib` resolve before user modules.
            fn lessThan(_: void, lhs: mem.FileId, rhs: mem.FileId) bool {
                return lhs.asInt() < rhs.asInt();
            }
        }.lessThan);
        for (mounted_fids.items) |mfid| {
            _ = try db.resolveSignatures(mfid);
        }
    }

    // [1] Promote `W0332` nondeterministic `--sim` source warnings to fatal errors under `--sim-strict`:
    if (!is_bench_sub and exec_info.is_sim_strict) {
        var has_sim_strict_violation = false;
        for (target_fids) |tfid| {
            const item_tree = try db.extractItemTree(tfid);
            for (item_tree.entries) |entry| {
                _ = db.verifySastMir(entry.def_id) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.Canceled => return error.Canceled,
                    else => continue,
                };
                if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
                    for (sast_sink.diagnostics.items) |diag_item| {
                        if (diag_item.code == .w0332_nondeterministic_sim_source) {
                            has_sim_strict_violation = true;
                            try sink.emit(.{
                                .code = .w0332_nondeterministic_sim_source,
                                .severity = .err,
                                .primary_span = diag_item.primary_span,
                                .message = diag_item.message,
                                .labels = diag_item.labels,
                                .notes = &.{"promoted to hard error by `--sim-strict`"},
                            });
                        }
                    }
                }
            }
        }
        if (has_sim_strict_violation) {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                &db.interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        }
    }

    const active_filter: ?[]const u8 = if (is_bench_sub) exec_info.bench_filter else exec_info.test_filter;
    var discovered_items: std.ArrayListUnmanaged(DiscoveredRunnerItem) = .empty;
    defer discovered_items.deinit(allocator);
    try discoverTestOrBenchItems(
        allocator,
        source_map,
        db,
        target_fids,
        is_bench_sub,
        active_filter,
        &discovered_items,
    );

    var has_standalone_main = false;
    for (root_entry_fids) |cand_fid| {
        if (try fileDeclaresMainEntrypoint(db, cand_fid)) {
            has_standalone_main = true;
            break;
        }
    }

    const base_sim_seed: u64 = exec_info.sim_seed orelse
        if (is_sim_requested) @as(u64, 0x9E37_79B9_7F4A_7C15) else 0;
    if (collector_opt) |collector| {
        const hdr_seed: ?u64 = if (is_sim_requested or exec_info.sim_seed != null) base_sim_seed else null;
        try collector.setMetadata(primary_stem, workspace_root, hdr_seed);
    }

    var child_env = try buildChildRunnerEnvironMap(allocator, environ_map, exec_info);
    defer child_env.deinit();

    // [2] Preserve standalone `fn main` verification when no `test` / `bench` items are present:
    if (discovered_items.items.len == 0 and has_standalone_main and active_filter == null) {
        if (exec_info.is_diff_backends) {
            var tested_main_count: usize = 0;
            for (root_entry_fids) |main_fid| {
                if (!(try fileDeclaresMainEntrypoint(db, main_fid))) continue;
                tested_main_count += 1;
                var oracle_report = diff_oracle.runFourTierDiffOracleOnDb(
                    allocator,
                    db,
                    main_fid,
                    .{
                        .io = io,
                        .environ_map = &child_env,
                        .vfs_source_map = source_map,
                        .workspace_root = workspace_root,
                        .comptime_step_limit = exec_info.comptime_step_limit,
                        .sim_seed = base_sim_seed,
                        .diagnostic_sink = sink,
                    },
                ) catch |oracle_err| switch (oracle_err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => {
                        if (sink.hasErrors()) {
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                source_map,
                                &db.interner,
                                diag_renderer,
                                stderr_writer,
                                sink,
                                max_errors_limit,
                            );
                        }
                        return 1;
                    },
                };
                defer oracle_report.deinit(allocator);
                if (!oracle_report.is_all_matching) {
                    if (collector_opt) |collector| {
                        try emitFallbackRunnerFailure(
                            allocator,
                            collector,
                            source_map,
                            db,
                            &.{},
                            main_fid,
                            primary_stem,
                            exec_info,
                            if (is_sim_requested or exec_info.sim_seed != null) base_sim_seed else null,
                            .diff_backends,
                            oracle_report.rendered_diff_table,
                            "4-tier differential backend mismatch",
                        );
                        collector.setTestCounts(0, 1);
                    } else {
                        try stderr_writer.writeAll(oracle_report.rendered_diff_table);
                    }
                    return 1;
                }
            }
            if (collector_opt) |collector| {
                collector.setTestCounts(@intCast(tested_main_count), 0);
            } else {
                var msg_buf: [128]u8 = undefined;
                const status_msg = std.fmt.bufPrint(
                    &msg_buf,
                    "4-tier differential oracle verified ({d} module(s))",
                    .{tested_main_count},
                ) catch "4-tier differential oracle verified";
                try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, sub_label, status_msg);
                try stdout_writer.writeByte('\n');
            }
            return 0;
        }
        if (is_sim_requested) {
            const sweep_count: u32 = exec_info.sim_seeds orelse 1;
            for (root_entry_fids) |main_fid| {
                if (!(try fileDeclaresMainEntrypoint(db, main_fid))) continue;
                var seed_i: u32 = 0;
                while (seed_i < sweep_count) : (seed_i += 1) {
                    const iter_seed = if (seed_i == 0)
                        base_sim_seed
                    else
                        base_sim_seed +% (@as(u64, seed_i) *% 0x9E37_79B9_7F4A_7C15);
                    var vm_trap_sink = DiagnosticSink.init(allocator);
                    defer vm_trap_sink.deinit();
                    var sim_out = diff_oracle.runSimulatedVmOnDb(
                        allocator,
                        db,
                        main_fid,
                        exec_info.is_release_mode,
                        .{
                            .io = io,
                            .environ_map = &child_env,
                            .vfs_source_map = source_map,
                            .workspace_root = workspace_root,
                            .comptime_step_limit = exec_info.comptime_step_limit,
                            .sim_seed = iter_seed,
                            .diagnostic_sink = &vm_trap_sink,
                        },
                    ) catch |sim_err| switch (sim_err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => {
                            if (vm_trap_sink.hasErrors()) {
                                try renderOrCollectSinkCapped(
                                    allocator,
                                    collector_opt,
                                    source_map,
                                    &db.interner,
                                    diag_renderer,
                                    stderr_writer,
                                    &vm_trap_sink,
                                    null,
                                    max_errors_limit,
                                );
                            }
                            return 1;
                        },
                    };
                    defer sim_out.deinit(allocator);
                    if (!is_machine and seed_i == 0) {
                        if (sim_out.stdout_bytes.len > 0) try stdout_writer.writeAll(sim_out.stdout_bytes);
                        if (sim_out.stderr_bytes.len > 0) try stderr_writer.writeAll(sim_out.stderr_bytes);
                    }
                    if (sim_out.has_trapped or sim_out.exit_code != 0) {
                        if (collector_opt) |collector| {
                            const trap_msg = if (vm_trap_sink.diagnostics.items.len > 0)
                                vm_trap_sink.diagnostics.items[0].message
                            else
                                "simulated VM execution trapped or exited non-zero";
                            try emitFallbackRunnerFailure(
                                allocator,
                                collector,
                                source_map,
                                db,
                                &.{},
                                main_fid,
                                primary_stem,
                                exec_info,
                                iter_seed,
                                .sim,
                                sim_out.stderr_bytes,
                                trap_msg,
                            );
                            collector.setTestCounts(0, 1);
                        } else if (vm_trap_sink.hasErrors()) {
                            try renderOrCollectSinkCapped(
                                allocator,
                                null,
                                source_map,
                                &db.interner,
                                diag_renderer,
                                stderr_writer,
                                &vm_trap_sink,
                                null,
                                max_errors_limit,
                            );
                        }
                        return if (sim_out.exit_code > 0 and sim_out.exit_code <= 255)
                            @intCast(sim_out.exit_code)
                        else
                            1;
                    }
                    if (exec_info.is_check_determinism) {
                        var replay_out = diff_oracle.runSimulatedVmOnDb(
                            allocator,
                            db,
                            main_fid,
                            exec_info.is_release_mode,
                            .{
                                .io = io,
                                .environ_map = &child_env,
                                .vfs_source_map = source_map,
                                .workspace_root = workspace_root,
                                .comptime_step_limit = exec_info.comptime_step_limit,
                                .sim_seed = iter_seed,
                                .diagnostic_sink = sink,
                            },
                        ) catch return 1;
                        defer replay_out.deinit(allocator);
                        if (!sim_out.eql(replay_out)) {
                            if (collector_opt) |collector| {
                                try emitFallbackRunnerFailure(
                                    allocator,
                                    collector,
                                    source_map,
                                    db,
                                    &.{},
                                    main_fid,
                                    primary_stem,
                                    exec_info,
                                    iter_seed,
                                    .sim,
                                    "",
                                    "--check-determinism: replay output diverged across identical seed",
                                );
                                collector.setTestCounts(0, 1);
                            } else {
                                try stderr_writer.writeAll(
                                    "✗ --check-determinism: replay output diverged across identical seed\n",
                                );
                            }
                            return 1;
                        }
                    }
                }
            }
        }
        if (collector_opt) |collector| {
            collector.setTestCounts(1, 0);
        } else if (!is_bench_sub or exec_info.bench_format == .table) {
            try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, sub_label, primary_stem);
            try stdout_writer.writeByte('\n');
        }
        return 0;
    }

    if (discovered_items.items.len == 0) {
        if (collector_opt) |collector| {
            collector.setTestCounts(0, 0);
            return 0;
        }
        if (is_bench_sub and exec_info.bench_format != .table) {
            if (exec_info.bench_format == .json) {
                try stdout_writer.writeAll("{\"suite\":\"");
                try writeJsonEscapedSlice(stdout_writer, primary_stem);
                try stdout_writer.writeAll("\",\"benchmarks\":0}\n");
            } else if (exec_info.bench_format == .csv) {
                try stdout_writer.writeAll(
                    "name,batch_iters,sample_count,outlier_count,min_ns,median_ns,mean_ns,stddev_ns," ++
                        "mad_ns,scaled_mad_ns,p95_ns,p99_ns,throughput_bytes_sec,allocs_per_iter,bytes_per_iter,peak_live_bytes\n",
                );
            }
            return 0;
        }
        var zero_buf: [192]u8 = undefined;
        const zero_label = std.fmt.bufPrint(
            &zero_buf,
            "{s} (0 {s})",
            .{ primary_stem, if (is_bench_sub) "benchmarks" else "tests" },
        ) catch primary_stem;
        try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, sub_label, zero_label);
        try stdout_writer.writeByte('\n');
        return 0;
    }

    // [3] Bind discovered `test` / `bench` items into `prelude_scope` and synthesize VFS runner:
    var has_any_async_item = false;
    for (discovered_items.items) |disc_item| {
        if (disc_item.is_async) {
            has_any_async_item = true;
            break;
        }
    }

    var runner_stdlib_prefix_opt: ?[]u8 = null;
    defer if (runner_stdlib_prefix_opt) |owned_pfx| allocator.free(owned_pfx);
    if (try resolveStdlibRepoPrefix(allocator, io, source_map, false)) |resolved_std| {
        allocator.free(resolved_std.core_path);
        runner_stdlib_prefix_opt = resolved_std.prefix;
        var harness_seeds: std.ArrayListUnmanaged(mem.FileId) = .empty;
        defer harness_seeds.deinit(allocator);

        if (!is_core_kernel_only and !db.cx_stdlib_root_fid.isNone()) {
            const harness_rel = if (is_bench_sub) "stdlib/cx/bench.cx" else "stdlib/cx/test.cx";
            const harness_path = try std.fmt.allocPrint(allocator, "{s}{s}", .{ resolved_std.prefix, harness_rel });
            defer allocator.free(harness_path);
            if (source_map.resolveOrCreatePath(io, harness_path, .std_core)) |h_fid| {
                if (!db.source_inputs.contains(h_fid.asInt())) {
                    if (try mountSeedFileIntoDb(source_map, db, h_fid, harness_path, .high, .std_core, false)) {
                        try harness_seeds.append(allocator, h_fid);
                    }
                } else if (!db.resolved_signatures.contains(h_fid.asInt())) {
                    _ = db.resolveSignatures(h_fid) catch {};
                }
            } else |_| {}
        }
        if (has_any_async_item) {
            const is_core_async = is_core_kernel_only or db.is_internal_core;
            const async_rel = if (is_core_async) "core/async.cx" else "stdlib/cx/async.cx";
            const async_path = try std.fmt.allocPrint(allocator, "{s}{s}", .{ resolved_std.prefix, async_rel });
            defer allocator.free(async_path);
            if (source_map.resolveOrCreatePath(io, async_path, .std_core)) |a_fid| {
                if (!db.source_inputs.contains(a_fid.asInt())) {
                    if (try mountSeedFileIntoDb(source_map, db, a_fid, async_path, .high, .std_core, is_core_async)) {
                        try harness_seeds.append(allocator, a_fid);
                    }
                } else if (!db.resolved_signatures.contains(a_fid.asInt())) {
                    _ = db.resolveSignatures(a_fid) catch {};
                }
            } else |_| {}
        }
        if (harness_seeds.items.len > 0) {
            try db.discoverAndMountReachableUseGraph(harness_seeds.items, .{
                .io = io,
                .vfs_map = source_map,
                .stdlib_repo_prefix = resolved_std.prefix,
                .default_durability = .high,
            });
            for (harness_seeds.items) |h_seed| {
                _ = db.resolveSignatures(h_seed) catch {};
            }
        }
    }

    const allow_cx_stdlib = !is_core_kernel_only and !db.cx_stdlib_root_fid.isNone();
    const has_cx_unit = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "run_unit_test");
    const has_cx_unit_res = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "run_unit_test_fallible");
    const has_cx_fuzz_bytes = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "run_fuzz_bytes");
    const has_cx_fuzz_bytes_res = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "run_fuzz_bytes_fallible");
    const has_cx_prop = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "run_prop_test");
    const has_cx_prop_res = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "run_prop_test_fallible");
    const has_cx_test_finish = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "test", "finish_test_suite");
    const has_cx_bench = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "bench", "run_bench_item");
    const has_cx_bench_res = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "bench", "run_bench_item_fallible");
    const has_cx_bench_finish = allow_cx_stdlib and hasMountedCxStdlibRunnerFn(db, "bench", "finish_bench_suite");
    const use_suite_finish = if (is_bench_sub) has_cx_bench_finish else has_cx_test_finish;
    const fail_tail: []const u8 = if (use_suite_finish) " { has_suite_failure = true; }\n" else " { return 1; }\n";

    const needs_cx_bench_import = is_bench_sub and (has_cx_bench or has_cx_bench_res or has_cx_bench_finish);
    const needs_cx_test_import = !is_bench_sub and (has_cx_unit or has_cx_unit_res or has_cx_fuzz_bytes or
        has_cx_fuzz_bytes_res or has_cx_prop or has_cx_prop_res or has_cx_test_finish);
    const async_use_stmt: []const u8 = if (!has_any_async_item)
        ""
    else if (is_core_kernel_only or db.is_internal_core)
        "use core/async as cx_async_rt;\n"
    else
        "use cx/async as cx_async_rt;\n";
    const async_mod_prefix: []const u8 = "cx_async_rt";
    const fallback_bench_iters: u64 = exec_info.bench_min_iters orelse 1;

    var async_shims_src: std.ArrayListUnmanaged(u8) = .empty;
    defer async_shims_src.deinit(allocator);
    var runner_body_src: std.ArrayListUnmanaged(u8) = .empty;
    defer runner_body_src.deinit(allocator);
    var fallback_panic_aliases: std.ArrayListUnmanaged(usize) = .empty;
    defer fallback_panic_aliases.deinit(allocator);
    if (use_suite_finish) {
        try runner_body_src.appendSlice(allocator, "    var has_suite_failure = false;\n");
    }

    for (discovered_items.items, 0..) |item, idx| {
        db.symbol_table.getSymbolMut(item.sym_idx).flags.is_used = true;
        const target_sym = db.symbol_table.getSymbol(item.sym_idx).*;

        var fn_alias_buf: [48]u8 = undefined;
        const fn_alias_name = std.fmt.bufPrint(&fn_alias_buf, "__cx_runner_item_{d}", .{idx}) catch unreachable;
        const fn_alias_id = try db.interner.intern(fn_alias_name);
        _ = try db.symbol_table.defineSymbol(.{
            .name = fn_alias_id,
            .name_text = db.interner.get(fn_alias_id),
            .kind = .use_alias_sym,
            .namespace = .value_ns,
            .visibility = .public,
            .flags = .{
                .is_pub = true,
                .is_used = true,
                .is_builtin = true,
                .is_imported = true,
                .is_must_use = target_sym.flags.is_must_use,
            },
            .scope_id = db.symbol_table.prelude_scope,
            .type_id = target_sym.type_id,
            .target_symbol = item.sym_idx,
            .contract_flags = target_sym.contract_flags,
        }, null);

        var ty_alias_buf: [48]u8 = undefined;
        const ty_alias_name = std.fmt.bufPrint(&ty_alias_buf, "CxRunnerParam{d}", .{idx}) catch unreachable;
        if (item.param_count == 1 and !item.param_ty.isError()) {
            var bound_ty = item.param_ty;
            if (is_bench_sub and !bound_ty.isPrimitiveOrSentinel()) {
                const p_node = db.type_pool.getNode(bound_ty);
                if (p_node.tag == .mut_ref_ty or p_node.tag == .ref_ty) {
                    bound_ty = mem.TypeId.fromInt(p_node.lhs);
                }
            }
            const ty_alias_id = try db.interner.intern(ty_alias_name);
            _ = try db.symbol_table.defineSymbol(.{
                .name = ty_alias_id,
                .name_text = db.interner.get(ty_alias_id),
                .kind = .type_alias_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{
                    .is_pub = true,
                    .is_used = true,
                    .is_builtin = true,
                },
                .scope_id = db.symbol_table.prelude_scope,
                .type_id = bound_ty,
            }, null);
        }

        var err_alias_buf: [48]u8 = undefined;
        const err_alias_name = std.fmt.bufPrint(&err_alias_buf, "CxRunnerErr{d}", .{idx}) catch unreachable;
        if (item.is_fallible_result and !item.err_ty.isError()) {
            const err_alias_id = try db.interner.intern(err_alias_name);
            _ = try db.symbol_table.defineSymbol(.{
                .name = err_alias_id,
                .name_text = db.interner.get(err_alias_id),
                .kind = .type_alias_sym,
                .namespace = .type_ns,
                .visibility = .public,
                .flags = .{
                    .is_pub = true,
                    .is_used = true,
                    .is_builtin = true,
                },
                .scope_id = db.symbol_table.prelude_scope,
                .type_id = item.err_ty,
            }, null);
        }

        var line_buf: [512]u8 = undefined;
        if (is_bench_sub) {
            if ((!item.is_fallible_result and has_cx_bench) or (item.is_fallible_result and has_cx_bench_res)) {
                if (item.is_fallible_result) {
                    const pfx = std.fmt.bufPrint(
                        &line_buf,
                        "    if not cx_bench_rt.run_bench_item_fallible[{s}](\n        \"",
                        .{err_alias_name},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, pfx);
                } else {
                    try runner_body_src.appendSlice(allocator, "    if not cx_bench_rt.run_bench_item(\n        \"");
                }
                try appendEscapedCxStringBody(allocator, &runner_body_src, item.display_name);
                const arg_sep = std.fmt.bufPrint(&line_buf, "\",\n        {s}", .{fn_alias_name}) catch unreachable;
                try runner_body_src.appendSlice(allocator, arg_sep);
                const bench_kvs = [_]struct { key: []const u8, val: ?[]const u8 }{
                    .{ .key = "warmup_ms", .val = item.attr_meta.warmup_ms_expr },
                    .{ .key = "measurement_ms", .val = item.attr_meta.measurement_ms_expr },
                    .{ .key = "sample_count", .val = item.attr_meta.sample_count_expr },
                    .{ .key = "min_iters", .val = item.attr_meta.min_iters_expr },
                    .{ .key = "outlier_z_threshold", .val = item.attr_meta.outlier_z_threshold_expr },
                };
                for (bench_kvs) |kv| {
                    if (kv.val) |v_txt| {
                        try runner_body_src.appendSlice(allocator, ",\n        ");
                        try runner_body_src.appendSlice(allocator, kv.key);
                        try runner_body_src.appendSlice(allocator, ": ");
                        try runner_body_src.appendSlice(allocator, v_txt);
                    }
                }
                try runner_body_src.appendSlice(allocator, ",\n    )");
                try runner_body_src.appendSlice(allocator, fail_tail);
            } else {
                const hdr_line = std.fmt.bufPrint(
                    &line_buf,
                    "    {{\n        var raw_b: [usize; 8] = [0_usize, {d}_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize];\n" ++
                        "        let b_ptr = (&raw mut raw_b).cast[{s}]();\n        if not b_ptr.is_null() {{\n" ++
                        "            let b_ref: &mut {s} = unsafe {{ &mut b_ptr.* }};\n",
                    .{ fallback_bench_iters, ty_alias_name, ty_alias_name },
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, hdr_line);
                if (item.is_fallible_result) {
                    const call_line = std.fmt.bufPrint(
                        &line_buf,
                        "            if {s}(b_ref) is .Err(_) {{ return 1; }}\n        }}\n    }}\n",
                        .{fn_alias_name},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, call_line);
                } else {
                    const call_line = std.fmt.bufPrint(
                        &line_buf,
                        "            {s}(b_ref);\n        }}\n    }}\n",
                        .{fn_alias_name},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, call_line);
                }
            }
        } else if (item.param_count == 0) {
            const use_unit_hook = (!item.is_fallible_result and has_cx_unit) or
                (item.is_fallible_result and has_cx_unit_res and !item.err_ty.isError());
            if (use_unit_hook) {
                var shim_name_buf: [48]u8 = undefined;
                const unit_callable: []const u8 = if (item.is_async) blk_shim: {
                    const shim_name = std.fmt.bufPrint(&shim_name_buf, "__cx_async_shim_{d}", .{idx}) catch unreachable;
                    if (item.is_fallible_result) {
                        const shim_fn = std.fmt.bufPrint(
                            &line_buf,
                            "/| Blocking fallible runner wrapper for async test.\nfn {s}(): unit!{s} {{\n    return {s}.block_on({s}());\n}}\n\n",
                            .{ shim_name, err_alias_name, async_mod_prefix, fn_alias_name },
                        ) catch unreachable;
                        try async_shims_src.appendSlice(allocator, shim_fn);
                    } else {
                        const shim_fn = std.fmt.bufPrint(
                            &line_buf,
                            "/| Blocking runner wrapper for async test.\nfn {s}() {{\n    {s}.block_on({s}());\n}}\n\n",
                            .{ shim_name, async_mod_prefix, fn_alias_name },
                        ) catch unreachable;
                        try async_shims_src.appendSlice(allocator, shim_fn);
                    }
                    break :blk_shim shim_name;
                } else fn_alias_name;

                if (item.is_fallible_result) {
                    const pfx = std.fmt.bufPrint(
                        &line_buf,
                        "    if not cx_test_rt.run_unit_test_fallible[{s}](\n        \"",
                        .{err_alias_name},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, pfx);
                } else {
                    try runner_body_src.appendSlice(allocator, "    if not cx_test_rt.run_unit_test(\n        \"");
                }
                try appendEscapedCxStringBody(allocator, &runner_body_src, item.display_name);
                const arg_sep = std.fmt.bufPrint(&line_buf, "\",\n        {s}", .{unit_callable}) catch unreachable;
                try runner_body_src.appendSlice(allocator, arg_sep);
                const test_kvs = [_]struct { key: []const u8, val: ?[]const u8 }{
                    .{ .key = "should_panic", .val = item.attr_meta.should_panic_expr },
                    .{ .key = "expected_panic_msg", .val = item.attr_meta.expected_panic_msg_expr },
                    .{ .key = "timeout_ms", .val = item.attr_meta.timeout_ms_expr },
                    .{ .key = "sim_liveness", .val = item.attr_meta.sim_liveness_expr },
                };
                for (test_kvs) |kv| {
                    if (kv.val) |v_txt| {
                        try runner_body_src.appendSlice(allocator, ",\n        ");
                        try runner_body_src.appendSlice(allocator, kv.key);
                        try runner_body_src.appendSlice(allocator, ": ");
                        try runner_body_src.appendSlice(allocator, v_txt);
                    }
                }
                try runner_body_src.appendSlice(allocator, ",\n    )");
                try runner_body_src.appendSlice(allocator, fail_tail);
            } else if (std.mem.eql(u8, item.attr_meta.should_panic_expr orelse "false", "true")) {
                try fallback_panic_aliases.append(allocator, idx);
            } else if (item.is_async) {
                if (item.is_fallible_result) {
                    const async_line = std.fmt.bufPrint(
                        &line_buf,
                        "    if {s}.block_on({s}()) is .Err(_) {{ return 1; }}\n",
                        .{ async_mod_prefix, fn_alias_name },
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, async_line);
                } else {
                    const async_line = std.fmt.bufPrint(
                        &line_buf,
                        "    {s}.block_on({s}());\n",
                        .{ async_mod_prefix, fn_alias_name },
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, async_line);
                }
            } else if (item.is_fallible_result) {
                const sync_line = std.fmt.bufPrint(
                    &line_buf,
                    "    if {s}() is .Err(_) {{ return 1; }}\n",
                    .{fn_alias_name},
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, sync_line);
            } else {
                const sync_line = std.fmt.bufPrint(&line_buf, "    {s}();\n", .{fn_alias_name}) catch unreachable;
                try runner_body_src.appendSlice(allocator, sync_line);
            }
        } else if (item.is_raw_byte_slice_param) {
            if (!item.is_fallible_result and has_cx_fuzz_bytes) {
                try runner_body_src.appendSlice(allocator, "    if not cx_test_rt.run_fuzz_bytes(\n        \"");
                try appendEscapedCxStringBody(allocator, &runner_body_src, item.display_name);
                const tail = std.fmt.bufPrint(&line_buf, "\",\n        {s},\n    ){s}", .{ fn_alias_name, fail_tail }) catch unreachable;
                try runner_body_src.appendSlice(allocator, tail);
            } else if (item.is_fallible_result and has_cx_fuzz_bytes_res and !item.err_ty.isError()) {
                const pfx = std.fmt.bufPrint(
                    &line_buf,
                    "    if not cx_test_rt.run_fuzz_bytes_fallible[{s}](\n        \"",
                    .{err_alias_name},
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, pfx);
                try appendEscapedCxStringBody(allocator, &runner_body_src, item.display_name);
                const tail = std.fmt.bufPrint(&line_buf, "\",\n        {s},\n    ){s}", .{ fn_alias_name, fail_tail }) catch unreachable;
                try runner_body_src.appendSlice(allocator, tail);
            } else if (exec_info.fuzz_input_hex) |replay_hex| {
                const byte_count = replay_hex.len / 2;
                try runner_body_src.appendSlice(allocator, "    {\n        let replay_buf: [u8; ");
                const len_str = std.fmt.bufPrint(&line_buf, "{d}] = [", .{byte_count}) catch unreachable;
                try runner_body_src.appendSlice(allocator, len_str);
                var hex_i: usize = 0;
                while (hex_i + 1 < replay_hex.len) : (hex_i += 2) {
                    if (hex_i > 0) try runner_body_src.appendSlice(allocator, ", ");
                    const byte_lit = std.fmt.bufPrint(
                        &line_buf,
                        "0x{s}_u8",
                        .{replay_hex[hex_i .. hex_i + 2]},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, byte_lit);
                }
                try runner_body_src.appendSlice(allocator, "];\n");
                if (item.is_fallible_result) {
                    const replay_call = std.fmt.bufPrint(
                        &line_buf,
                        "        if {s}(&replay_buf) is .Err(_) {{ return 1; }}\n    }}\n",
                        .{fn_alias_name},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, replay_call);
                } else {
                    const replay_call = std.fmt.bufPrint(
                        &line_buf,
                        "        {s}(&replay_buf);\n    }}\n",
                        .{fn_alias_name},
                    ) catch unreachable;
                    try runner_body_src.appendSlice(allocator, replay_call);
                }
            } else {
                try runner_body_src.appendSlice(
                    allocator,
                    "    {\n        let s0: [u8; 0] = [];\n        let s1: [u8; 1] = [0_u8];\n" ++
                        "        let s2: [u8; 5] = [b'c', b'o', b'r', b'e', b'x'];\n        let s3: [u8; 16] = [0xA5_u8; 16];\n",
                );
                for ([_][]const u8{ "&s0", "&s1", "&s2", "&s3" }) |seed_expr| {
                    if (item.is_fallible_result) {
                        const seed_line = std.fmt.bufPrint(
                            &line_buf,
                            "        if {s}({s}) is .Err(_) {{ return 1; }}\n",
                            .{ fn_alias_name, seed_expr },
                        ) catch unreachable;
                        try runner_body_src.appendSlice(allocator, seed_line);
                    } else {
                        const seed_line = std.fmt.bufPrint(
                            &line_buf,
                            "        {s}({s});\n",
                            .{ fn_alias_name, seed_expr },
                        ) catch unreachable;
                        try runner_body_src.appendSlice(allocator, seed_line);
                    }
                }
                try runner_body_src.appendSlice(allocator, "    }\n");
            }
        } else {
            if (!item.is_fallible_result and has_cx_prop) {
                const pfx = std.fmt.bufPrint(
                    &line_buf,
                    "    if not cx_test_rt.run_prop_test[{s}](\n        \"",
                    .{ty_alias_name},
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, pfx);
                try appendEscapedCxStringBody(allocator, &runner_body_src, item.display_name);
                const call_head = std.fmt.bufPrint(&line_buf, "\",\n        {s}", .{fn_alias_name}) catch unreachable;
                try runner_body_src.appendSlice(allocator, call_head);
                if (item.attr_meta.prop_runs_expr) |runs_txt| {
                    try runner_body_src.appendSlice(allocator, ",\n        prop_runs: ");
                    try runner_body_src.appendSlice(allocator, runs_txt);
                }
                try runner_body_src.appendSlice(allocator, ",\n    )");
                try runner_body_src.appendSlice(allocator, fail_tail);
            } else if (item.is_fallible_result and has_cx_prop_res and !item.err_ty.isError()) {
                const pfx = std.fmt.bufPrint(
                    &line_buf,
                    "    if not cx_test_rt.run_prop_test_fallible[{s}, {s}](\n        \"",
                    .{ ty_alias_name, err_alias_name },
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, pfx);
                try appendEscapedCxStringBody(allocator, &runner_body_src, item.display_name);
                const call_head = std.fmt.bufPrint(&line_buf, "\",\n        {s}", .{fn_alias_name}) catch unreachable;
                try runner_body_src.appendSlice(allocator, call_head);
                if (item.attr_meta.prop_runs_expr) |runs_txt| {
                    try runner_body_src.appendSlice(allocator, ",\n        prop_runs: ");
                    try runner_body_src.appendSlice(allocator, runs_txt);
                }
                try runner_body_src.appendSlice(allocator, ",\n    )");
                try runner_body_src.appendSlice(allocator, fail_tail);
            } else if (item.is_fallible_result) {
                const prop_line = std.fmt.bufPrint(
                    &line_buf,
                    "    if {s}(@default_init[{s}]()) is .Err(_) {{ return 1; }}\n",
                    .{ fn_alias_name, ty_alias_name },
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, prop_line);
            } else {
                const prop_line = std.fmt.bufPrint(
                    &line_buf,
                    "    {s}(@default_init[{s}]());\n",
                    .{ fn_alias_name, ty_alias_name },
                ) catch unreachable;
                try runner_body_src.appendSlice(allocator, prop_line);
            }
        }
    }

    if (is_bench_sub and has_cx_bench_finish) {
        try runner_body_src.appendSlice(
            allocator,
            "    let finish_rc: i32 = cx_bench_rt.finish_bench_suite();\n" ++
                "    if finish_rc != 0 { return finish_rc; }\n" ++
                "    if has_suite_failure { return 1; }\n",
        );
    } else if (!is_bench_sub and has_cx_test_finish) {
        try runner_body_src.appendSlice(
            allocator,
            "    let finish_rc: i32 = cx_test_rt.finish_test_suite();\n" ++
                "    if finish_rc != 0 { return finish_rc; }\n" ++
                "    if has_suite_failure { return 1; }\n",
        );
    }
    try runner_body_src.appendSlice(allocator, "    return 0;\n}\n");

    var runner_src: std.ArrayListUnmanaged(u8) = .empty;
    defer runner_src.deinit(allocator);
    try runner_src.appendSlice(allocator, "/# Synthesized CoreX test and benchmark runner entrypoint.\n\n");
    if (needs_cx_bench_import) {
        try runner_src.appendSlice(allocator, "use cx/bench as cx_bench_rt;\n");
    }
    if (needs_cx_test_import) {
        try runner_src.appendSlice(allocator, "use cx/test as cx_test_rt;\n");
    }
    if (async_use_stmt.len > 0) {
        try runner_src.appendSlice(allocator, async_use_stmt);
    }
    if (needs_cx_bench_import or needs_cx_test_import or async_use_stmt.len > 0) {
        try runner_src.append(allocator, '\n');
    }
    if (async_shims_src.items.len > 0) {
        try runner_src.appendSlice(allocator, async_shims_src.items);
    }
    try runner_src.appendSlice(allocator, "/| Executes discovered items.\npub fn main(): i32 {\n");
    try runner_src.appendSlice(allocator, runner_body_src.items);

    const runner_basename = if (is_bench_sub) "__corex_bench_runner.cx" else "__corex_test_runner.cx";
    const runner_path = try std.fs.path.join(allocator, &.{ workspace_root, runner_basename });
    defer allocator.free(runner_path);

    const runner_fid = try source_map.setOverlay(runner_path, runner_src.items, .root);
    _ = try source_map.getLineIndex(runner_fid);
    _ = try db.setInput(runner_fid, runner_src.items, .low);
    try db.setFilePath(runner_fid, runner_path);
    try db.discoverAndMountReachableUseGraph(&.{runner_fid}, .{
        .io = io,
        .vfs_map = source_map,
        .stdlib_repo_prefix = runner_stdlib_prefix_opt,
        .default_durability = .low,
    });

    // [4] Execute synthesized runner across `--diff-backends`, `--sim`, or host native binary:
    if (exec_info.is_diff_backends) {
        var oracle_report = diff_oracle.runFourTierDiffOracleOnDb(
            allocator,
            db,
            runner_fid,
            .{
                .io = io,
                .environ_map = &child_env,
                .vfs_source_map = source_map,
                .workspace_root = workspace_root,
                .extra_file_ids = target_fids,
                .comptime_step_limit = exec_info.comptime_step_limit,
                .sim_seed = base_sim_seed,
                .diagnostic_sink = sink,
            },
        ) catch |oracle_err| switch (oracle_err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => {
                if (sink.hasErrors()) {
                    try flushOuterCliSink(
                        allocator,
                        collector_opt,
                        source_map,
                        &db.interner,
                        diag_renderer,
                        stderr_writer,
                        sink,
                        max_errors_limit,
                    );
                }
                return 1;
            },
        };
        defer oracle_report.deinit(allocator);
        if (!oracle_report.is_all_matching) {
            if (collector_opt) |collector| {
                const jrend = collector.makeRenderer(source_map, &db.interner);
                var ipc_objs: std.ArrayListUnmanaged([]u8) = .empty;
                defer ipc_objs.deinit(allocator);
                try jrend.extractCxTestIpcEventObjectsAlloc(allocator, oracle_report.rendered_diff_table, &ipc_objs);
                const ipc_count = ipc_objs.items.len;
                for (ipc_objs.items) |owned_obj| {
                    try collector.recordRawJsonEventOwned(owned_obj);
                }
                if (ipc_count == 0) {
                    try emitFallbackRunnerFailure(
                        allocator,
                        collector,
                        source_map,
                        db,
                        discovered_items.items,
                        runner_fid,
                        primary_stem,
                        exec_info,
                        if (is_sim_requested or exec_info.sim_seed != null) base_sim_seed else null,
                        .diff_backends,
                        oracle_report.rendered_diff_table,
                        "4-tier differential backend mismatch",
                    );
                }
                const counts = extractCxTestPassFailCounts(
                    "",
                    oracle_report.rendered_diff_table,
                    discovered_items.items.len,
                    ipc_count,
                    true,
                );
                collector.setTestCounts(counts.passed, counts.failed);
            } else {
                try stderr_writer.writeAll(oracle_report.rendered_diff_table);
            }
            return 1;
        }
        if (collector_opt) |collector| {
            collector.setTestCounts(@intCast(discovered_items.items.len), 0);
        } else {
            var msg_buf: [128]u8 = undefined;
            const status_msg = std.fmt.bufPrint(
                &msg_buf,
                "4-tier differential oracle verified ({d} {s})",
                .{ discovered_items.items.len, if (is_bench_sub) "benchmark(s)" else "test(s)" },
            ) catch "4-tier differential oracle verified";
            try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, sub_label, status_msg);
            try stdout_writer.writeByte('\n');
        }
        return 0;
    }

    if (is_sim_requested) {
        const sweep_count: u32 = exec_info.sim_seeds orelse 1;
        var last_sim_passed: u32 = @intCast(discovered_items.items.len);
        var seed_i: u32 = 0;
        while (seed_i < sweep_count) : (seed_i += 1) {
            const iter_seed = if (seed_i == 0)
                base_sim_seed
            else
                base_sim_seed +% (@as(u64, seed_i) *% 0x9E37_79B9_7F4A_7C15);
            var iter_seed_buf: [32]u8 = undefined;
            const iter_seed_str = std.fmt.bufPrint(&iter_seed_buf, "{d}", .{iter_seed}) catch "0";
            try child_env.put("COREX_SIM_SEED", iter_seed_str);
            var vm_trap_sink = DiagnosticSink.init(allocator);
            defer vm_trap_sink.deinit();
            var sim_out = diff_oracle.runSimulatedVmOnDb(
                allocator,
                db,
                runner_fid,
                exec_info.is_release_mode,
                .{
                    .io = io,
                    .environ_map = &child_env,
                    .vfs_source_map = source_map,
                    .workspace_root = workspace_root,
                    .extra_file_ids = target_fids,
                    .comptime_step_limit = exec_info.comptime_step_limit,
                    .sim_seed = iter_seed,
                    .diagnostic_sink = &vm_trap_sink,
                },
            ) catch |sim_err| switch (sim_err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    if (vm_trap_sink.hasErrors()) {
                        try renderOrCollectSinkCapped(
                            allocator,
                            collector_opt,
                            source_map,
                            &db.interner,
                            diag_renderer,
                            stderr_writer,
                            &vm_trap_sink,
                            null,
                            max_errors_limit,
                        );
                    }
                    return 1;
                },
            };
            defer sim_out.deinit(allocator);
            if (!is_machine and seed_i == 0) {
                if (sim_out.stdout_bytes.len > 0) try stdout_writer.writeAll(sim_out.stdout_bytes);
                if (sim_out.stderr_bytes.len > 0) try stderr_writer.writeAll(sim_out.stderr_bytes);
            }
            if (sim_out.has_trapped or sim_out.exit_code != 0) {
                if (collector_opt) |collector| {
                    const jrend = collector.makeRenderer(source_map, &db.interner);
                    var ipc_objs: std.ArrayListUnmanaged([]u8) = .empty;
                    defer ipc_objs.deinit(allocator);
                    try jrend.extractCxTestIpcEventObjectsAlloc(allocator, sim_out.stderr_bytes, &ipc_objs);
                    const ipc_count = ipc_objs.items.len;
                    for (ipc_objs.items) |owned_obj| {
                        try collector.recordRawJsonEventOwned(owned_obj);
                    }
                    if (ipc_count == 0) {
                        const trap_msg = if (vm_trap_sink.diagnostics.items.len > 0)
                            vm_trap_sink.diagnostics.items[0].message
                        else
                            "simulated VM test execution failed";
                        try emitFallbackRunnerFailure(
                            allocator,
                            collector,
                            source_map,
                            db,
                            discovered_items.items,
                            runner_fid,
                            primary_stem,
                            exec_info,
                            iter_seed,
                            .sim,
                            sim_out.stderr_bytes,
                            trap_msg,
                        );
                    }
                    const counts = extractCxTestPassFailCounts(
                        sim_out.stdout_bytes,
                        sim_out.stderr_bytes,
                        discovered_items.items.len,
                        ipc_count,
                        true,
                    );
                    collector.setTestCounts(counts.passed, counts.failed);
                } else if (vm_trap_sink.hasErrors()) {
                    try renderOrCollectSinkCapped(
                        allocator,
                        null,
                        source_map,
                        &db.interner,
                        diag_renderer,
                        stderr_writer,
                        &vm_trap_sink,
                        null,
                        max_errors_limit,
                    );
                }
                return if (sim_out.exit_code > 0 and sim_out.exit_code <= 255)
                    @intCast(sim_out.exit_code)
                else
                    1;
            }
            if (seed_i == 0) {
                last_sim_passed = extractCxTestPassFailCounts(
                    sim_out.stdout_bytes,
                    sim_out.stderr_bytes,
                    discovered_items.items.len,
                    0,
                    false,
                ).passed;
            }
            for (fallback_panic_aliases.items) |panic_idx| {
                const panic_item = discovered_items.items[panic_idx];
                var panic_src: std.ArrayListUnmanaged(u8) = .empty;
                defer panic_src.deinit(allocator);
                try buildFallbackPanicRunnerSrc(
                    allocator,
                    async_use_stmt,
                    async_mod_prefix,
                    panic_item.is_async,
                    panic_idx,
                    &panic_src,
                );
                _ = try source_map.setOverlay(runner_path, panic_src.items, .root);
                _ = try source_map.getLineIndex(runner_fid);
                _ = try db.setInput(runner_fid, panic_src.items, .low);
                var p_out = diff_oracle.runSimulatedVmOnDb(
                    allocator,
                    db,
                    runner_fid,
                    exec_info.is_release_mode,
                    .{
                        .io = io,
                        .environ_map = &child_env,
                        .vfs_source_map = source_map,
                        .workspace_root = workspace_root,
                        .extra_file_ids = target_fids,
                        .comptime_step_limit = exec_info.comptime_step_limit,
                        .sim_seed = iter_seed,
                        .diagnostic_sink = sink,
                    },
                ) catch return 1;
                defer p_out.deinit(allocator);
                if (!p_out.has_trapped) {
                    if (collector_opt) |collector| {
                        try emitFallbackRunnerFailure(
                            allocator,
                            collector,
                            source_map,
                            db,
                            &.{panic_item},
                            panic_item.file_id,
                            primary_stem,
                            exec_info,
                            iter_seed,
                            .sim,
                            "",
                            "expected panic did not occur",
                        );
                        collector.setTestCounts(@as(u32, @intCast(discovered_items.items.len)) -| 1, 1);
                    } else {
                        try stdout_style.writeStatusHeader(
                            stderr_writer,
                            .err,
                            Glyphs.FAILURE,
                            sub_label,
                            panic_item.display_name,
                        );
                        try stderr_writer.writeAll(" (expected panic did not occur)\n");
                    }
                    return 1;
                }
                if (panic_item.attr_meta.expected_panic_msg_expr) |raw_exp_lit| {
                    const dec_exp = symbol_resolver.decodeDr24PlainStringAlloc(allocator, raw_exp_lit) catch null;
                    defer if (dec_exp) |dec_buf| allocator.free(dec_buf);
                    const exp_sub: []const u8 = dec_exp orelse if (raw_exp_lit.len >= 2)
                        raw_exp_lit[1 .. raw_exp_lit.len - 1]
                    else
                        raw_exp_lit;
                    if (exp_sub.len > 0 and std.mem.indexOf(u8, p_out.stderr_bytes, exp_sub) == null) {
                        if (collector_opt) |collector| {
                            try emitFallbackRunnerFailure(
                                allocator,
                                collector,
                                source_map,
                                db,
                                &.{panic_item},
                                panic_item.file_id,
                                primary_stem,
                                exec_info,
                                iter_seed,
                                .sim,
                                p_out.stderr_bytes,
                                "panic message did not match expected substring",
                            );
                            collector.setTestCounts(@as(u32, @intCast(discovered_items.items.len)) -| 1, 1);
                        } else {
                            try stdout_style.writeStatusHeader(
                                stderr_writer,
                                .err,
                                Glyphs.FAILURE,
                                sub_label,
                                panic_item.display_name,
                            );
                            try stderr_writer.print(" (panic message did not contain `{s}`)\n", .{exp_sub});
                        }
                        return 1;
                    }
                }
            }
            if (fallback_panic_aliases.items.len > 0) {
                _ = try source_map.setOverlay(runner_path, runner_src.items, .root);
                _ = try source_map.getLineIndex(runner_fid);
                _ = try db.setInput(runner_fid, runner_src.items, .low);
            }
            if (exec_info.is_check_determinism) {
                var replay_out = diff_oracle.runSimulatedVmOnDb(
                    allocator,
                    db,
                    runner_fid,
                    exec_info.is_release_mode,
                    .{
                        .io = io,
                        .environ_map = &child_env,
                        .vfs_source_map = source_map,
                        .workspace_root = workspace_root,
                        .extra_file_ids = target_fids,
                        .comptime_step_limit = exec_info.comptime_step_limit,
                        .sim_seed = iter_seed,
                        .diagnostic_sink = sink,
                    },
                ) catch return 1;
                defer replay_out.deinit(allocator);
                if (!sim_out.eql(replay_out)) {
                    if (collector_opt) |collector| {
                        try emitFallbackRunnerFailure(
                            allocator,
                            collector,
                            source_map,
                            db,
                            discovered_items.items,
                            runner_fid,
                            primary_stem,
                            exec_info,
                            iter_seed,
                            .sim,
                            "",
                            "--check-determinism: replay output diverged across identical seed",
                        );
                        collector.setTestCounts(0, 1);
                    } else {
                        try stderr_writer.writeAll("✗ --check-determinism: replay output diverged across identical seed\n");
                    }
                    return 1;
                }
            }
        }
        if (collector_opt) |collector| {
            collector.setTestCounts(last_sim_passed, 0);
        } else {
            var sim_msg_buf: [160]u8 = undefined;
            const sim_msg = std.fmt.bufPrint(
                &sim_msg_buf,
                "{s} ({d} passed)",
                .{ primary_stem, discovered_items.items.len },
            ) catch primary_stem;
            try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, sub_label, sim_msg);
            try stdout_writer.writeByte('\n');
        }
        return 0;
    }

    const active_target = exec_info.target_spec orelse codegen_abi.TargetSpec.host();
    if (!std.meta.eql(active_target.arch, codegen_abi.TargetSpec.host().arch) or
        !std.meta.eql(active_target.os, codegen_abi.TargetSpec.host().os))
    {
        try sink.emit(.{
            .code = .e0006_invalid_target_triple,
            .severity = .err,
            .message = try std.fmt.allocPrint(
                sink.arena.asAllocator(),
                "cannot execute cross-compiled target directly via `corex {s}`",
                .{sub_label},
            ),
            .notes = &.{"help: pass `--sim` for deterministic VM execution or `corex check --target=<triple>`"},
        });
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            &db.interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }

    const scratch_dir = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/cx_{s}_{d}",
        .{ sub_label, next_run_scratch_seq.fetchAdd(1, .monotonic) },
    );
    defer allocator.free(scratch_dir);
    defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};

    const temp_exe_path = try std.fmt.allocPrint(
        allocator,
        "{s}/{s}_runner{s}",
        .{ scratch_dir, primary_stem, active_target.executableExtension() },
    );
    defer allocator.free(temp_exe_path);
    const final_exe_path = exec_info.output_path orelse temp_exe_path;

    const backend = buildConfiguredBackend(
        exec_info.output_format,
        active_target,
        exec_info.is_release_mode,
        exec_info.is_fuzz_enabled,
    );
    var runner_art = db.compileModuleArtifact(runner_fid, backend, .{
        .module_name = primary_stem,
        .extra_file_ids = target_fids,
        .vfs_source_map = source_map,
        .is_dev_got_enabled = false,
        .artifact_kind = .executable,
        .link_mode = exec_info.link_mode,
        .extra_libs = extra_libs,
        .lib_dirs = exec_info.lib_dirs,
        .output_path = final_exe_path,
        .io = io,
        .environ_map = environ_map,
        .diagnostic_sink = sink,
    }) catch |comp_err| switch (comp_err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => {
            try renderCompileFailureDiagnostics(
                allocator,
                db,
                runner_fid,
                target_fids,
                exec_info.is_release_mode,
                sink,
                diag_renderer,
                stderr_writer,
                collector_opt,
                max_errors_limit,
            );
            return 1;
        },
    };
    defer runner_art.deinit(allocator);

    const child_res = std.process.run(allocator, io, .{
        .argv = &.{final_exe_path},
        .environ_map = &child_env,
    }) catch {
        try sink.emit(.{
            .code = .e0007_codegen_backend_failure,
            .severity = .err,
            .message = "failed to spawn compiled CoreX runner executable",
        });
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            &db.interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    };
    defer allocator.free(child_res.stdout);
    defer allocator.free(child_res.stderr);

    if (!is_machine) {
        if (child_res.stdout.len > 0) try stdout_writer.writeAll(child_res.stdout);
        if (child_res.stderr.len > 0) try stderr_writer.writeAll(child_res.stderr);
    }

    const exit_status: u8 = switch (child_res.term) {
        .exited => |status_code| status_code,
        else => if (builtin.os.tag == .windows) 101 else 134,
    };
    if (exit_status != 0) {
        if (collector_opt) |collector| {
            const jrend = collector.makeRenderer(source_map, &db.interner);
            var ipc_objs: std.ArrayListUnmanaged([]u8) = .empty;
            defer ipc_objs.deinit(allocator);
            try jrend.extractCxTestIpcEventObjectsAlloc(allocator, child_res.stderr, &ipc_objs);
            const ipc_count = ipc_objs.items.len;
            for (ipc_objs.items) |owned_obj| {
                try collector.recordRawJsonEventOwned(owned_obj);
            }
            if (ipc_count == 0) {
                try emitFallbackRunnerFailure(
                    allocator,
                    collector,
                    source_map,
                    db,
                    discovered_items.items,
                    runner_fid,
                    primary_stem,
                    exec_info,
                    exec_info.sim_seed,
                    .unit,
                    child_res.stderr,
                    "test runner process exited with non-zero status",
                );
            }
            const counts = extractCxTestPassFailCounts(
                child_res.stdout,
                child_res.stderr,
                discovered_items.items.len,
                ipc_count,
                true,
            );
            collector.setTestCounts(counts.passed, counts.failed);
        } else {
            var fail_buf: [160]u8 = undefined;
            const fail_msg = std.fmt.bufPrint(
                &fail_buf,
                "{s} (exited with code {d})",
                .{ primary_stem, exit_status },
            ) catch primary_stem;
            try stdout_style.writeStatusHeader(stderr_writer, .err, Glyphs.FAILURE, sub_label, fail_msg);
            try stderr_writer.writeByte('\n');
        }
        return exit_status;
    }

    for (fallback_panic_aliases.items) |panic_idx| {
        const panic_item = discovered_items.items[panic_idx];
        var panic_src: std.ArrayListUnmanaged(u8) = .empty;
        defer panic_src.deinit(allocator);
        try buildFallbackPanicRunnerSrc(
            allocator,
            async_use_stmt,
            async_mod_prefix,
            panic_item.is_async,
            panic_idx,
            &panic_src,
        );
        _ = try source_map.setOverlay(runner_path, panic_src.items, .root);
        _ = try source_map.getLineIndex(runner_fid);
        _ = try db.setInput(runner_fid, panic_src.items, .low);
        try db.discoverAndMountReachableUseGraph(&.{runner_fid}, .{
            .io = io,
            .vfs_map = source_map,
            .stdlib_repo_prefix = runner_stdlib_prefix_opt,
            .default_durability = .low,
        });

        const panic_exe_path = try std.fmt.allocPrint(
            allocator,
            "{s}/{s}_panic_{d}{s}",
            .{ scratch_dir, primary_stem, panic_idx, active_target.executableExtension() },
        );
        defer allocator.free(panic_exe_path);
        var panic_art = db.compileModuleArtifact(runner_fid, backend, .{
            .module_name = primary_stem,
            .extra_file_ids = target_fids,
            .vfs_source_map = source_map,
            .is_dev_got_enabled = false,
            .artifact_kind = .executable,
            .link_mode = exec_info.link_mode,
            .extra_libs = extra_libs,
            .lib_dirs = exec_info.lib_dirs,
            .output_path = panic_exe_path,
            .io = io,
            .environ_map = environ_map,
            .diagnostic_sink = sink,
        }) catch {
            try renderCompileFailureDiagnostics(
                allocator,
                db,
                runner_fid,
                target_fids,
                exec_info.is_release_mode,
                sink,
                diag_renderer,
                stderr_writer,
                collector_opt,
                max_errors_limit,
            );
            return 1;
        };
        defer panic_art.deinit(allocator);

        const panic_res = std.process.run(allocator, io, .{
            .argv = &.{panic_exe_path},
            .environ_map = &child_env,
        }) catch return 1;
        defer allocator.free(panic_res.stdout);
        defer allocator.free(panic_res.stderr);
        const did_panic = switch (panic_res.term) {
            .exited => |status_code| status_code != 0,
            else => true,
        };
        if (!did_panic) {
            if (collector_opt) |collector| {
                try emitFallbackRunnerFailure(
                    allocator,
                    collector,
                    source_map,
                    db,
                    &.{panic_item},
                    panic_item.file_id,
                    primary_stem,
                    exec_info,
                    exec_info.sim_seed,
                    .unit,
                    "",
                    "expected panic did not occur",
                );
                collector.setTestCounts(@as(u32, @intCast(discovered_items.items.len)) -| 1, 1);
            } else {
                try stdout_style.writeStatusHeader(
                    stderr_writer,
                    .err,
                    Glyphs.FAILURE,
                    sub_label,
                    panic_item.display_name,
                );
                try stderr_writer.writeAll(" (expected panic did not occur)\n");
            }
            return 1;
        }
        if (panic_item.attr_meta.expected_panic_msg_expr) |raw_exp_lit| {
            const dec_exp = symbol_resolver.decodeDr24PlainStringAlloc(allocator, raw_exp_lit) catch null;
            defer if (dec_exp) |dec_buf| allocator.free(dec_buf);
            const exp_sub: []const u8 = dec_exp orelse if (raw_exp_lit.len >= 2)
                raw_exp_lit[1 .. raw_exp_lit.len - 1]
            else
                raw_exp_lit;
            if (exp_sub.len > 0 and std.mem.indexOf(u8, panic_res.stderr, exp_sub) == null) {
                if (collector_opt) |collector| {
                    try emitFallbackRunnerFailure(
                        allocator,
                        collector,
                        source_map,
                        db,
                        &.{panic_item},
                        panic_item.file_id,
                        primary_stem,
                        exec_info,
                        exec_info.sim_seed,
                        .unit,
                        panic_res.stderr,
                        "panic message did not match expected substring",
                    );
                    collector.setTestCounts(@as(u32, @intCast(discovered_items.items.len)) -| 1, 1);
                } else {
                    try stdout_style.writeStatusHeader(
                        stderr_writer,
                        .err,
                        Glyphs.FAILURE,
                        sub_label,
                        panic_item.display_name,
                    );
                    try stderr_writer.print(" (panic message did not contain `{s}`)\n", .{exp_sub});
                }
                return 1;
            }
        }
    }

    if (collector_opt) |collector| {
        const counts = extractCxTestPassFailCounts(
            child_res.stdout,
            child_res.stderr,
            discovered_items.items.len,
            0,
            false,
        );
        collector.setTestCounts(counts.passed, counts.failed);
        return 0;
    }

    if (is_bench_sub and exec_info.bench_format != .table) {
        if (child_res.stdout.len == 0) {
            if (exec_info.bench_format == .json) {
                try stdout_writer.writeAll("{\"suite\":\"");
                try writeJsonEscapedSlice(stdout_writer, primary_stem);
                try stdout_writer.print("\",\"benchmarks\":{d}}}\n", .{discovered_items.items.len});
            } else if (exec_info.bench_format == .csv) {
                try stdout_writer.writeAll(
                    "name,batch_iters,sample_count,outlier_count,min_ns,median_ns,mean_ns,stddev_ns," ++
                        "mad_ns,scaled_mad_ns,p95_ns,p99_ns,throughput_bytes_sec,allocs_per_iter,bytes_per_iter,peak_live_bytes\n",
                );
            }
        }
        return 0;
    }

    var pass_buf: [160]u8 = undefined;
    const pass_msg = std.fmt.bufPrint(
        &pass_buf,
        "{s} ({d} {s})",
        .{
            primary_stem,
            discovered_items.items.len,
            if (is_bench_sub) "benchmarked" else "passed",
        },
    ) catch primary_stem;
    try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, sub_label, pass_msg);
    try stdout_writer.writeByte('\n');
    return 0;
}

/// Resolves, mounts, verifies, locks, and compiles/runs/tests a Mode-A (`corex.toml`) or Mode-B (`.cx` script) project.
fn executePackageOrScriptWorkflow(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    source_map: *vfs.VfsSourceMap,
    interner: *mem.StringInterner,
    sink: *DiagnosticSink,
    exec_info: ExecuteSubcommandAction,
    env_cfg: ToolchainEnvConfig,
    manifest_bundle: *pkg_manifest.WorkspaceManifestBundle,
    lockfile_path: []const u8,
    script_entry_fid: ?mem.FileId,
    script_entry_path: ?[]const u8,
    pre_scanned_inlines: []const symbol_resolver.InlineUseImport,
    pre_scanned_bare_roots: []const []const u8,
    stdout_style: StyleConfig,
    stderr_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !u8 {
    const diag_renderer = DiagnosticRenderer.init(source_map, interner, stderr_style);
    const active_target = exec_info.target_spec orelse codegen_abi.TargetSpec.host();
    const is_effective_frozen = exec_info.is_frozen or env_cfg.is_hermetic;
    const is_effective_locked = exec_info.is_locked or is_effective_frozen;
    const is_effective_offline = exec_info.is_offline or is_effective_frozen;
    if (collector_opt) |collector| {
        const init_pkg_name: ?[]const u8 = if (manifest_bundle.root_manifest.package) |pkg_meta|
            (if (!pkg_meta.name_kebab.isNone() and interner.get(pkg_meta.name_kebab).len > 0)
                interner.get(pkg_meta.name_kebab)
            else
                null)
        else if (manifest_bundle.primary_member_index) |prim_idx| blk_prim: {
            if (prim_idx < manifest_bundle.members.len) {
                if (manifest_bundle.members[prim_idx].manifest.package) |mem_pkg| {
                    if (!mem_pkg.name_kebab.isNone() and interner.get(mem_pkg.name_kebab).len > 0) {
                        break :blk_prim interner.get(mem_pkg.name_kebab);
                    }
                }
            }
            break :blk_prim null;
        } else if (script_entry_path) |s_path|
            std.fs.path.stem(s_path)
        else
            null;
        try collector.setMetadata(init_pkg_name, manifest_bundle.workspace_root_dir, null);
    }
    if (try rejectForbiddenUpdateSnapshots(sink, exec_info, environ_map, env_cfg.is_hermetic)) {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }

    // [1] Parse existing `corex.lock` if present on disk:
    var lock_arena = mem.BumpArena.init(allocator);
    defer lock_arena.deinit();
    var existing_lock_val: ?pkg_manifest.Lockfile = null;
    if (std.Io.Dir.cwd().readFileAlloc(
        io,
        lockfile_path,
        allocator,
        .limited(pkg_manifest.MAX_TOML_BYTES),
    )) |lock_bytes| {
        defer allocator.free(lock_bytes);
        const lock_fid = try source_map.setOverlay(lockfile_path, lock_bytes, .root);
        _ = try source_map.getLineIndex(lock_fid);
        existing_lock_val = try pkg_manifest.parseLockfile(
            allocator,
            &lock_arena,
            interner,
            lock_fid,
            lock_bytes,
            if (is_effective_locked) manifest_bundle.root_manifest_blake3 else null,
            sink,
        );
        if (sink.hasErrors()) {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        }
    } else |_| {}

    // [2] Resolve full dependency graph (`Bounded-MVS` -> `PubGrub CDCL` + cryptographic CAS checks):
    var resolved_opt = try pkg_resolver.resolveProjectGraph(
        allocator,
        interner,
        source_map,
        manifest_bundle,
        if (existing_lock_val) |*lck| lck else null,
        .{
            .io = io,
            .target_spec = active_target,
            .cli_features = exec_info.features,
            .has_no_default_features = exec_info.has_no_default_features,
            .is_including_tests = exec_info.subcommand == .@"test" or exec_info.subcommand == .bench,
            .is_locked = is_effective_locked,
            .is_offline = is_effective_offline,
            .is_frozen = is_effective_frozen,
            .is_verifying_checksums = exec_info.is_verifying_checksums,
            .corex_home_dir = env_cfg.corex_home_dir,
            .environ_map = environ_map,
            .inline_imports = pre_scanned_inlines,
            .unresolved_use_roots = pre_scanned_bare_roots,
        },
        sink,
    );
    if (resolved_opt == null or sink.hasErrors()) {
        if (resolved_opt) |*res_g| res_g.deinit(allocator);
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }
    var resolved = resolved_opt.?;
    defer resolved.deinit(allocator);

    // Refresh `root_manifest_blake3` if unlocked auto-sync updated `corex.toml` on disk:
    var active_manifest_b3 = manifest_bundle.root_manifest_blake3;
    if (resolved.has_auto_synced_manifest and !manifest_bundle.is_script) {
        var cfg_for_reload = symbol_resolver.CfgEnv.fromTargetSpec(
            active_target,
            exec_info.subcommand == .@"test" or exec_info.subcommand == .bench,
        );
        cfg_for_reload.is_fuzz_mode = exec_info.is_fuzz_enabled;
        cfg_for_reload.is_sim_mode = exec_info.subcommand == .@"test" and
            (exec_info.is_sim_mode or exec_info.sim_seed != null or
                exec_info.sim_seeds != null or exec_info.is_sim_strict or exec_info.is_check_determinism);
        var reloaded = try pkg_manifest.loadWorkspaceManifestBundle(
            io,
            allocator,
            interner,
            manifest_bundle.root_manifest_path,
            manifest_bundle.root_manifest.file_id,
            &cfg_for_reload,
            null,
        );
        defer reloaded.deinit();
        active_manifest_b3 = reloaded.root_manifest_blake3;
    }

    // [3] Mount all resolved packages into `VfsSourceMap` & `CompilerDb`:
    var cache = try pkg_cache.PkgCache.init(
        allocator,
        env_cfg.corex_home_dir,
        pkg_cache.DEFAULT_MAX_LRU_ENTRIES,
        pkg_cache.DEFAULT_MAX_LRU_BYTES,
    );
    defer cache.deinit();
    const blobs_dir = try std.fmt.allocPrint(allocator, "{s}/blobs", .{cache.cas_root});
    defer allocator.free(blobs_dir);

    var db = try query_db.CompilerDb.init(allocator);
    defer db.deinit();
    db.setMaxErrors(max_errors_limit);
    db.setPackageGraphMounted(true);
    db.setVfsSourceMap(source_map);
    db.setSastStrict(exec_info.is_sast_strict);
    if (exec_info.is_internal_core) {
        try db.setInternalCore(true);
    }
    db.setIncludeTests(exec_info.subcommand == .@"test" or exec_info.subcommand == .bench);
    db.setFuzzInstrumented(exec_info.is_fuzz_enabled);
    db.setSimMode(
        exec_info.subcommand == .@"test" and
            (exec_info.is_sim_mode or exec_info.sim_seed != null or
                exec_info.sim_seeds != null or exec_info.is_sim_strict or exec_info.is_check_determinism),
    );
    db.setComptimeStepLimit(exec_info.comptime_step_limit);
    db.setEmbedSandbox(manifest_bundle.workspace_root_dir, null);
    db.setEmbedIo(io);
    db.setTargetSpec(active_target);
    db.setCliLintFilter(exec_info.cli_lint_filter);
    try db.setPackageLintSemanticSettings(.root, manifest_bundle.root_manifest.lint.settings, interner);
    try db.setPackageLintFilterConfig(
        .root,
        manifest_bundle.workspace_root_dir,
        manifest_bundle.root_manifest.lint,
        interner,
    );

    if (exec_info.c_defines.len > 0 or exec_info.include_dirs.len > 0) {
        var raw_defs: std.ArrayListUnmanaged([]u8) = .empty;
        defer {
            for (raw_defs.items) |owned_d| allocator.free(owned_d);
            raw_defs.deinit(allocator);
        }
        for (exec_info.c_defines) |mdef| {
            if (mdef.value) |mval| {
                try raw_defs.append(allocator, try std.fmt.allocPrint(allocator, "{s}={s}", .{ mdef.name, mval }));
            } else {
                try raw_defs.append(allocator, try allocator.dupe(u8, mdef.name));
            }
        }
        try db.setCImportConfig(raw_defs.items, exec_info.include_dirs);
    }

    var graph_seed_fids: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer graph_seed_fids.deinit(allocator);

    var pkg_root_fids: std.AutoHashMapUnmanaged(vfs.PackageId, mem.FileId) = .empty;
    defer pkg_root_fids.deinit(allocator);
    var pkg_files_owned: std.AutoHashMapUnmanaged(vfs.PackageId, std.ArrayListUnmanaged(mem.FileId)) = .empty;
    defer {
        var pf_it = pkg_files_owned.valueIterator();
        while (pf_it.next()) |list_ptr| list_ptr.deinit(allocator);
        pkg_files_owned.deinit(allocator);
    }
    var pkg_order: std.ArrayListUnmanaged(vfs.PackageId) = .empty;
    defer pkg_order.deinit(allocator);

    var root_bin_entries: std.ArrayListUnmanaged(RootBinEntry) = .empty;
    defer root_bin_entries.deinit(allocator);
    var root_lib_fid_opt: ?mem.FileId = null;
    var root_lib_custom_snake: ?[]const u8 = null;

    var primary_root_fid: mem.FileId = .none;
    var primary_stem: []const u8 = "app";

    for (resolved.packages) |pkg_node| {
        try pkg_order.append(allocator, pkg_node.pkg_id);
        const files_gop = try pkg_files_owned.getOrPut(allocator, pkg_node.pkg_id);
        if (!files_gop.found_existing) files_gop.value_ptr.* = .empty;

        const ver_str = try pkg_node.version.formatAlloc(allocator, interner);
        defer allocator.free(ver_str);

        const is_virtual_cxtree = (pkg_node.pkg_id != .root) and
            (pkg_node.source_kind != .workspace_member) and
            (pkg_node.source_kind != .local_path) and
            (pkg_node.cxtree_blake3 != null);

        var node_root_fid: mem.FileId = .none;
        var pkg_src_root_owned: ?[]u8 = null;
        defer if (pkg_src_root_owned) |owned_sr| allocator.free(owned_sr);

        if (is_virtual_cxtree) {
            const cxtree_bytes = cache.readVerifiedCxTreeAlloc(
                io,
                pkg_node.cxtree_blake3.?,
                sink,
                pkg_node.manifest_span,
            ) catch |cx_err| {
                if (cx_err != error.CacheIntegrityMismatch) {
                    try sink.emit(.{
                        .code = if (is_effective_offline) .e0016_offline_or_fetch_failed else .e0015_cache_integrity_mismatch,
                        .severity = .err,
                        .primary_span = pkg_node.manifest_span,
                        .message = "missing or unreadable `.cxtree` package manifest in `COREX_HOME`",
                    });
                }
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            };
            defer allocator.free(cxtree_bytes);

            if (exec_info.is_verifying_checksums) {
                if (vfs.validateCxTreeBytes(allocator, cxtree_bytes)) |view| {
                    for (view.entries) |t_entry| {
                        const verified_b = cache.readVerifiedBlobAlloc(
                            io,
                            t_entry.file_blake3,
                            sink,
                            pkg_node.manifest_span,
                        ) catch {
                            if (!sink.hasErrors()) {
                                try sink.emit(.{
                                    .code = .e0015_cache_integrity_mismatch,
                                    .severity = .err,
                                    .primary_span = pkg_node.manifest_span,
                                    .message = "missing or corrupt cached blob during `--verify-checksums`",
                                });
                            }
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                source_map,
                                interner,
                                diag_renderer,
                                stderr_writer,
                                sink,
                                max_errors_limit,
                            );
                            return 1;
                        };
                        defer allocator.free(verified_b);
                        if (verified_b.len != @as(usize, t_entry.file_size)) {
                            try sink.emit(.{
                                .code = .e0015_cache_integrity_mismatch,
                                .severity = .err,
                                .primary_span = pkg_node.manifest_span,
                                .message = "cached blob byte length does not match `.cxtree` `file_size`",
                            });
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                source_map,
                                interner,
                                diag_renderer,
                                stderr_writer,
                                sink,
                                max_errors_limit,
                            );
                            return 1;
                        }
                        const hex = std.fmt.bytesToHex(t_entry.file_blake3, .lower);
                        const obao_primary = try std.fmt.allocPrint(
                            allocator,
                            "{s}/{s}/{s}.obao",
                            .{ blobs_dir, hex[0..2], hex[2..64] },
                        );
                        defer allocator.free(obao_primary);
                        const obao_opt: ?[]u8 = std.Io.Dir.cwd().readFileAlloc(
                            io,
                            obao_primary,
                            allocator,
                            .limited(pkg_cache.MAX_CACHED_BLOB_BYTES),
                        ) catch |obao_err| blk_obao: {
                            if (obao_err != error.FileNotFound) {
                                try sink.emit(.{
                                    .code = .e0015_cache_integrity_mismatch,
                                    .severity = .err,
                                    .primary_span = pkg_node.manifest_span,
                                    .message = "unreadable companion `.obao` Bao outboard file in `COREX_HOME`",
                                });
                                try flushOuterCliSink(
                                    allocator,
                                    collector_opt,
                                    source_map,
                                    interner,
                                    diag_renderer,
                                    stderr_writer,
                                    sink,
                                    max_errors_limit,
                                );
                                return 1;
                            }
                            const obao_fallback = try std.fmt.allocPrint(
                                allocator,
                                "{s}/{s}/{s}/{s}.obao",
                                .{ blobs_dir, hex[0..2], hex[2..4], hex[0..64] },
                            );
                            defer allocator.free(obao_fallback);
                            break :blk_obao std.Io.Dir.cwd().readFileAlloc(
                                io,
                                obao_fallback,
                                allocator,
                                .limited(pkg_cache.MAX_CACHED_BLOB_BYTES),
                            ) catch |fb_err| {
                                if (fb_err != error.FileNotFound or verified_b.len >= pkg_cache.BAO_OUTBOARD_MIN_BYTES) {
                                    try sink.emit(.{
                                        .code = .e0015_cache_integrity_mismatch,
                                        .severity = .err,
                                        .primary_span = pkg_node.manifest_span,
                                        .message = "missing or unreadable `.obao` Bao outboard for `>= 64 KiB` cached blob",
                                    });
                                    try flushOuterCliSink(
                                        allocator,
                                        collector_opt,
                                        source_map,
                                        interner,
                                        diag_renderer,
                                        stderr_writer,
                                        sink,
                                        max_errors_limit,
                                    );
                                    return 1;
                                }
                                break :blk_obao null;
                            };
                        };
                        if (obao_opt) |obao_bytes| {
                            defer allocator.free(obao_bytes);
                            pkg_cache.verifyBaoOutboard(
                                t_entry.file_blake3,
                                obao_bytes,
                                verified_b,
                                sink,
                                pkg_node.manifest_span,
                            ) catch {
                                try flushOuterCliSink(
                                    allocator,
                                    collector_opt,
                                    source_map,
                                    interner,
                                    diag_renderer,
                                    stderr_writer,
                                    sink,
                                    max_errors_limit,
                                );
                                return 1;
                            };
                        }
                    }
                } else |_| {
                    try sink.emit(.{
                        .code = .e0015_cache_integrity_mismatch,
                        .severity = .err,
                        .primary_span = pkg_node.manifest_span,
                        .message = "cached `.cxtree` failed `--verify-checksums` structural validation",
                    });
                    try flushOuterCliSink(
                        allocator,
                        collector_opt,
                        source_map,
                        interner,
                        diag_renderer,
                        stderr_writer,
                        sink,
                        max_errors_limit,
                    );
                    return 1;
                }
            }

            const mounted_ids = try source_map.mountCxTreePackage(
                io,
                pkg_node.pkg_id,
                pkg_node.canonical_name,
                ver_str,
                cxtree_bytes,
                blobs_dir,
            );
            defer allocator.free(mounted_ids);

            const entry_rel = pkg_node.lib_root_rel_path orelse pkg_node.bin_root_rel_path orelse "src/lib.cx";
            const entry_vpath = try std.fmt.allocPrint(
                allocator,
                "/cx/{s}@{s}/{s}",
                .{ pkg_node.canonical_name, ver_str, entry_rel },
            );
            defer allocator.free(entry_vpath);

            const vpath_id = source_map.interner.lookup(entry_vpath) orelse {
                try sink.emit(.{
                    .code = .e0013_invalid_manifest_or_pkg_name,
                    .severity = .err,
                    .primary_span = pkg_node.manifest_span,
                    .message = try std.fmt.allocPrint(
                        sink.arena.asAllocator(),
                        "package `{s}` is missing entry module `{s}` inside `.cxtree`",
                        .{ pkg_node.canonical_name, entry_rel },
                    ),
                });
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            };
            node_root_fid = source_map.path_to_file_id.get(vpath_id) orelse .none;
            if (node_root_fid.isNone()) {
                try sink.emit(.{
                    .code = .e0004_source_file_io_error,
                    .severity = .err,
                    .primary_span = pkg_node.manifest_span,
                    .message = "failed to resolve mounted `.cxtree` root `FileId`",
                });
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            }
            if (!(try mountSeedFileIntoDb(source_map, &db, node_root_fid, entry_vpath, .high, pkg_node.pkg_id, false))) {
                if (source_map.hasIntegrityErrorFile() != null) {
                    try sink.emit(.{
                        .code = .e0015_cache_integrity_mismatch,
                        .severity = .err,
                        .primary_span = mem.Span.init(node_root_fid, 0, 0),
                        .message = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "cached `.cxtree` source blob `{s}` failed BLAKE3 integrity verification",
                            .{entry_vpath},
                        ),
                    });
                } else {
                    try sink.emit(.{
                        .code = .e0004_source_file_io_error,
                        .severity = .err,
                        .primary_span = mem.Span.init(node_root_fid, 0, 0),
                        .message = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "failed to read `.cxtree` module `{s}`",
                            .{entry_vpath},
                        ),
                    });
                }
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            }
            try graph_seed_fids.append(allocator, node_root_fid);
            // Mount sibling `.cx` files inside the `.cxtree` so `.cxi` & surface capability audits observe all modules:
            for (mounted_ids) |cxtree_fid| {
                if (cxtree_fid == node_root_fid) continue;
                const cxtree_vpath = source_map.getFilePath(cxtree_fid);
                if (!std.mem.endsWith(u8, cxtree_vpath, ".cx")) continue;
                if (vfs.isForbiddenHubBasename(cxtree_vpath)) continue;
                if (try mountSeedFileIntoDb(source_map, &db, cxtree_fid, cxtree_vpath, .high, pkg_node.pkg_id, false)) {
                    try graph_seed_fids.append(allocator, cxtree_fid);
                }
            }
            if (std.fs.path.dirname(entry_vpath)) |vdir| {
                pkg_src_root_owned = try allocator.dupe(u8, vdir);
            }
            const virtual_prefix = try std.fmt.allocPrint(
                allocator,
                "/cx/{s}@{s}",
                .{ pkg_node.canonical_name, ver_str },
            );
            defer allocator.free(virtual_prefix);
            try db.setPackageEmbedJail(pkg_node.pkg_id, .{
                .cxtree_only = .{
                    .pkg_id = pkg_node.pkg_id,
                    .virtual_root_prefix = virtual_prefix,
                },
            });
            const cxtree_toml_vpath = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{virtual_prefix});
            defer allocator.free(cxtree_toml_vpath);
            if (source_map.lookupCxTreeAsset(cxtree_toml_vpath) catch null) |cxtree_toml_bytes| {
                var exp_arena = mem.BumpArena.init(allocator);
                defer exp_arena.deinit();
                var exp_cfg = pkg_manifest.CfgEnv.fromTargetSpec(active_target, false);
                if (pkg_manifest.parseManifest(
                    allocator,
                    &exp_arena,
                    interner,
                    .none,
                    cxtree_toml_bytes,
                    &exp_cfg,
                    null,
                ) catch null) |parsed_dep_m_val| {
                    var parsed_dep_m = parsed_dep_m_val;
                    defer parsed_dep_m.doc.deinit(allocator);
                    if (parsed_dep_m.manifest.package) |dep_pkg_meta| {
                        try db.setPackageExportPatterns(pkg_node.pkg_id, dep_pkg_meta.exports);
                    }
                }
            }
        } else if (pkg_node.pkg_id == .root and script_entry_fid != null) {
            node_root_fid = script_entry_fid.?;
            const s_path = script_entry_path.?;
            primary_stem = std.fs.path.stem(s_path);
            const seed_pkg: vfs.PackageId = if (db.getFilePackageId(node_root_fid) == .std_core or
                (exec_info.is_internal_core and isStdCoreTargetPath(s_path)))
                .std_core
            else
                .root;
            _ = try mountSeedFileIntoDb(source_map, &db, node_root_fid, s_path, .low, seed_pkg, isCoreKernelTargetPath(s_path));
            try graph_seed_fids.append(allocator, node_root_fid);
            pkg_src_root_owned = try allocator.dupe(u8, std.fs.path.dirname(s_path) orelse ".");
            try db.setPackageEmbedJail(.root, .{ .host_dir_jailed = pkg_node.package_root_path });
            primary_root_fid = node_root_fid;
        } else {
            var root_pkg_manifest: *const pkg_manifest.Manifest = &manifest_bundle.root_manifest;
            if (pkg_node.pkg_id == .root and root_pkg_manifest.package == null) {
                for (manifest_bundle.members) |*ws_mem| {
                    if (ws_mem.manifest.package) |mem_pkg| {
                        if (std.mem.eql(u8, interner.get(mem_pkg.name_kebab), pkg_node.canonical_name)) {
                            root_pkg_manifest = &ws_mem.manifest;
                            break;
                        }
                    }
                }
            }
            const has_root_bins = pkg_node.pkg_id == .root and
                (pkg_node.bin_root_rel_path != null or root_pkg_manifest.bin_targets.len > 0);
            const is_bin_preferred = (pkg_node.pkg_id == .root) and
                (exec_info.subcommand == .run or (exec_info.subcommand == .build and has_root_bins));
            const dur: query_db.Durability = if (pkg_node.pkg_id == .root) .low else .medium;

            if (pkg_node.pkg_id == .root and
                ((pkg_node.lib_root_rel_path != null and has_root_bins) or root_pkg_manifest.bin_targets.len > 1))
            {
                if (pkg_node.lib_root_rel_path) |lib_rel| {
                    const lib_full_path = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, lib_rel });
                    defer allocator.free(lib_full_path);
                    const lib_fid = source_map.resolveOrCreatePath(io, lib_full_path, .root) catch {
                        try sink.emit(.{
                            .code = .e0023_invalid_or_missing_module_file,
                            .severity = .err,
                            .primary_span = pkg_node.manifest_span,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "failed to open package entry module `{s}`",
                                .{lib_full_path},
                            ),
                            .notes = &.{"help: verify `[lib].path` or run `corex upgrade` to migrate `src/root.cx` -> `src/lib.cx`"},
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    };
                    _ = try mountSeedFileIntoDb(source_map, &db, lib_fid, lib_full_path, .low, .root, false);
                    try graph_seed_fids.append(allocator, lib_fid);
                    if (pkg_src_root_owned == null) {
                        pkg_src_root_owned = try allocator.dupe(u8, std.fs.path.dirname(lib_full_path) orelse pkg_node.package_root_path);
                    }
                    root_lib_fid_opt = lib_fid;
                    if (root_pkg_manifest.lib_target) |lib_tgt| {
                        if (lib_tgt.name_snake != .empty and interner.get(lib_tgt.name_snake).len > 0) {
                            root_lib_custom_snake = interner.get(lib_tgt.name_snake);
                        }
                    }
                }

                if (root_pkg_manifest.bin_targets.len > 0) {
                    for (root_pkg_manifest.bin_targets) |bin_tgt| {
                        const bin_rel = if (bin_tgt.path != .empty and interner.get(bin_tgt.path).len > 0)
                            interner.get(bin_tgt.path)
                        else
                            (pkg_node.bin_root_rel_path orelse "src/main.cx");
                        const bin_name = if (bin_tgt.name_kebab != .empty and interner.get(bin_tgt.name_kebab).len > 0)
                            interner.get(bin_tgt.name_kebab)
                        else
                            pkg_node.canonical_name;
                        const bin_full_path = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, bin_rel });
                        defer allocator.free(bin_full_path);
                        const bin_fid = source_map.resolveOrCreatePath(io, bin_full_path, .root) catch {
                            try sink.emit(.{
                                .code = .e0023_invalid_or_missing_module_file,
                                .severity = .err,
                                .primary_span = pkg_node.manifest_span,
                                .message = try std.fmt.allocPrint(
                                    sink.arena.asAllocator(),
                                    "failed to open package entry module `{s}`",
                                    .{bin_full_path},
                                ),
                            });
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                source_map,
                                interner,
                                diag_renderer,
                                stderr_writer,
                                sink,
                                max_errors_limit,
                            );
                            return 1;
                        };
                        _ = try mountSeedFileIntoDb(source_map, &db, bin_fid, bin_full_path, .low, .root, false);
                        try graph_seed_fids.append(allocator, bin_fid);
                        if (pkg_src_root_owned == null) {
                            pkg_src_root_owned = try allocator.dupe(u8, std.fs.path.dirname(bin_full_path) orelse pkg_node.package_root_path);
                        }
                        try root_bin_entries.append(allocator, .{ .bin_name = bin_name, .bin_fid = bin_fid });
                    }
                } else if (pkg_node.bin_root_rel_path) |bin_rel| {
                    const bin_full_path = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, bin_rel });
                    defer allocator.free(bin_full_path);
                    if (source_map.resolveOrCreatePath(io, bin_full_path, .root)) |bin_fid| {
                        _ = try mountSeedFileIntoDb(source_map, &db, bin_fid, bin_full_path, .low, .root, false);
                        try graph_seed_fids.append(allocator, bin_fid);
                        if (pkg_src_root_owned == null) {
                            pkg_src_root_owned = try allocator.dupe(u8, std.fs.path.dirname(bin_full_path) orelse pkg_node.package_root_path);
                        }
                        try root_bin_entries.append(allocator, .{
                            .bin_name = pkg_node.canonical_name,
                            .bin_fid = bin_fid,
                        });
                    } else |_| {
                        if (root_lib_fid_opt == null) {
                            try sink.emit(.{
                                .code = .e0023_invalid_or_missing_module_file,
                                .severity = .err,
                                .primary_span = pkg_node.manifest_span,
                                .message = try std.fmt.allocPrint(
                                    sink.arena.asAllocator(),
                                    "failed to open package entry module `{s}`",
                                    .{bin_full_path},
                                ),
                            });
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                source_map,
                                interner,
                                diag_renderer,
                                stderr_writer,
                                sink,
                                max_errors_limit,
                            );
                            return 1;
                        }
                    }
                }

                node_root_fid = root_lib_fid_opt orelse root_bin_entries.items[0].bin_fid;
                if (is_bin_preferred and root_bin_entries.items.len > 0) {
                    primary_root_fid = root_bin_entries.items[0].bin_fid;
                    primary_stem = root_bin_entries.items[0].bin_name;
                } else {
                    primary_root_fid = node_root_fid;
                    primary_stem = pkg_node.canonical_name;
                }
            } else {
                const chosen_rel = if (is_bin_preferred)
                    (pkg_node.bin_root_rel_path orelse pkg_node.lib_root_rel_path orelse "src/main.cx")
                else
                    (pkg_node.lib_root_rel_path orelse pkg_node.bin_root_rel_path orelse "src/lib.cx");
                const full_entry_path = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, chosen_rel });
                defer allocator.free(full_entry_path);

                node_root_fid = source_map.resolveOrCreatePath(io, full_entry_path, pkg_node.pkg_id) catch {
                    const legacy_root_check = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, "src/root.cx" });
                    defer allocator.free(legacy_root_check);
                    const has_legacy_root = if (std.Io.Dir.cwd().statFile(io, legacy_root_check, .{})) |st|
                        st.kind == .file
                    else |_|
                        false;
                    try sink.emit(.{
                        .code = if (has_legacy_root) .e0023_invalid_or_missing_module_file else .e0004_source_file_io_error,
                        .severity = .err,
                        .primary_span = pkg_node.manifest_span,
                        .message = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "failed to open package entry module `{s}`",
                            .{full_entry_path},
                        ),
                        .notes = if (has_legacy_root)
                            &.{"help: `src/root.cx` is retired under `1 File == 1 Module`; run `corex upgrade` to migrate to `src/lib.cx`"}
                        else
                            &.{},
                    });
                    try flushOuterCliSink(
                        allocator,
                        collector_opt,
                        source_map,
                        interner,
                        diag_renderer,
                        stderr_writer,
                        sink,
                        max_errors_limit,
                    );
                    return 1;
                };
                if (pkg_node.pkg_id == .root) {
                    primary_root_fid = node_root_fid;
                    primary_stem = if (is_bin_preferred and root_pkg_manifest.bin_targets.len > 0 and
                        root_pkg_manifest.bin_targets[0].name_kebab != .empty and
                        interner.get(root_pkg_manifest.bin_targets[0].name_kebab).len > 0)
                        interner.get(root_pkg_manifest.bin_targets[0].name_kebab)
                    else
                        pkg_node.canonical_name;
                }
                _ = try mountSeedFileIntoDb(source_map, &db, node_root_fid, full_entry_path, dur, pkg_node.pkg_id, false);
                try graph_seed_fids.append(allocator, node_root_fid);
                pkg_src_root_owned = try allocator.dupe(u8, std.fs.path.dirname(full_entry_path) orelse pkg_node.package_root_path);
            }
            try db.setPackageEmbedJail(pkg_node.pkg_id, .{ .host_dir_jailed = pkg_node.package_root_path });

            if (pkg_node.source_kind == .local_path and pkg_node.pkg_id != .root) {
                const local_toml_path = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, "corex.toml" });
                defer allocator.free(local_toml_path);
                if (std.Io.Dir.cwd().readFileAlloc(io, local_toml_path, allocator, .limited(pkg_manifest.MAX_TOML_BYTES))) |lt_bytes| {
                    defer allocator.free(lt_bytes);
                    var exp_arena = mem.BumpArena.init(allocator);
                    defer exp_arena.deinit();
                    var exp_cfg = pkg_manifest.CfgEnv.fromTargetSpec(active_target, false);
                    if (pkg_manifest.parseManifest(
                        allocator,
                        &exp_arena,
                        interner,
                        .none,
                        lt_bytes,
                        &exp_cfg,
                        null,
                    ) catch null) |parsed_lm_val| {
                        var parsed_lm = parsed_lm_val;
                        defer parsed_lm.doc.deinit(allocator);
                        if (parsed_lm.manifest.package) |lm_pkg_meta| {
                            try db.setPackageExportPatterns(pkg_node.pkg_id, lm_pkg_meta.exports);
                        }
                    }
                } else |_| {}
            }
        }

        if (pkg_src_root_owned) |src_root_dir| {
            try db.setPackageSourceRoot(pkg_node.pkg_id, src_root_dir);
        }
        const own_pkg_snake = root_lib_custom_snake orelse pkg_node.default_snake_name;
        if (own_pkg_snake.len > 0) {
            try db.setPackageOwnName(pkg_node.pkg_id, own_pkg_snake);
        }

        try pkg_root_fids.put(allocator, pkg_node.pkg_id, node_root_fid);
        try db.registerPackageRootFile(pkg_node.pkg_id, node_root_fid);
        if (pkg_node.pkg_id == .root) {
            if (root_lib_fid_opt) |lib_fid| {
                if (pkg_node.default_snake_name.len > 0) {
                    try db.bindPackageDepFile(.root, try db.interner.intern(pkg_node.default_snake_name), lib_fid);
                }
                if (root_lib_custom_snake) |custom_snake| {
                    if (!std.mem.eql(u8, custom_snake, pkg_node.default_snake_name)) {
                        try db.bindPackageDepFile(.root, try db.interner.intern(custom_snake), lib_fid);
                    }
                }
            }
        }
        try db.setPackageCfgFeatures(
            pkg_node.pkg_id,
            pkg_node.enabled_features,
            if (pkg_node.has_feature_manifest) pkg_node.declared_features else null,
        );
        var pkg_policy = pkg_node.cap_policy;
        if (pkg_node.pkg_id != .root) {
            for (manifest_bundle.root_manifest.dependencies) |dep_spec| {
                if (dep_spec.has_comptime_io_cap and
                    std.mem.eql(u8, interner.get(dep_spec.package_kebab), pkg_node.canonical_name))
                {
                    pkg_policy.has_comptime_io_cap = true;
                    break;
                }
            }
            if (!pkg_policy.has_comptime_io_cap) {
                for (manifest_bundle.members) |ws_mem| {
                    for (ws_mem.manifest.dependencies) |dep_spec| {
                        if (dep_spec.has_comptime_io_cap and
                            std.mem.eql(u8, interner.get(dep_spec.package_kebab), pkg_node.canonical_name))
                        {
                            pkg_policy.has_comptime_io_cap = true;
                            break;
                        }
                    }
                    if (pkg_policy.has_comptime_io_cap) break;
                }
            }
            if (!pkg_policy.has_comptime_io_cap) {
                if (manifest_bundle.root_manifest.workspace) |ws_cfg| {
                    for (ws_cfg.dependencies) |dep_spec| {
                        if (dep_spec.has_comptime_io_cap and
                            std.mem.eql(u8, interner.get(dep_spec.package_kebab), pkg_node.canonical_name))
                        {
                            pkg_policy.has_comptime_io_cap = true;
                            break;
                        }
                    }
                }
            }
        }
        try db.setPackageCapPolicy(pkg_node.pkg_id, pkg_policy);
        try db.symbol_table.setPackageIdentityMeta(
            &db.interner,
            pkg_node.pkg_id,
            pkg_node.canonical_name,
            ver_str,
            own_pkg_snake,
            node_root_fid,
        );
        try db.symbol_table.markPackageDepsConfigured(pkg_node.pkg_id);

        if (pkg_node.pkg_id == .root) {
            var active_root_manifest: *const pkg_manifest.Manifest = &manifest_bundle.root_manifest;
            if (active_root_manifest.package == null) {
                for (manifest_bundle.members) |*ws_mem| {
                    if (ws_mem.manifest.package) |mem_pkg| {
                        if (std.mem.eql(u8, interner.get(mem_pkg.name_kebab), pkg_node.canonical_name)) {
                            active_root_manifest = &ws_mem.manifest;
                            break;
                        }
                    }
                }
            }
            if (active_root_manifest.package) |root_pkg_meta| {
                try db.setPackageExportPatterns(.root, root_pkg_meta.exports);
            }
            try db.setPackageLintSemanticSettings(.root, active_root_manifest.lint.settings, interner);
            try db.setPackageLintFilterConfig(
                .root,
                pkg_node.package_root_path,
                active_root_manifest.lint,
                interner,
            );
        } else if (pkg_node.source_kind == .workspace_member) {
            for (manifest_bundle.members) |*ws_mem| {
                if (ws_mem.manifest.package) |mem_pkg| {
                    if (std.mem.eql(u8, interner.get(mem_pkg.name_kebab), pkg_node.canonical_name)) {
                        try db.setPackageExportPatterns(pkg_node.pkg_id, mem_pkg.exports);
                        try db.setPackageLintSemanticSettings(pkg_node.pkg_id, ws_mem.manifest.lint.settings, interner);
                        try db.setPackageLintFilterConfig(
                            pkg_node.pkg_id,
                            ws_mem.abs_dir,
                            ws_mem.manifest.lint,
                            interner,
                        );
                        break;
                    }
                }
            }
        }
    }

    // Bind per-package dependency edges `(caller_pkg, alias_sym) -> target_root_fid` and build `WorkspacePackageEdge`s:
    var cap_edges: std.ArrayListUnmanaged(mir_sast.WorkspacePackageEdge) = .empty;
    defer cap_edges.deinit(allocator);
    for (resolved.packages) |pkg_node| {
        for (pkg_node.dependencies) |dep_bind| {
            const target_fid = pkg_root_fids.get(dep_bind.target_pkg_id) orelse continue;
            try db.bindPackageDepFile(pkg_node.pkg_id, try db.interner.intern(dep_bind.alias_text), target_fid);

            // Compute edge `allow_caps` ceiling for `verifyWorkspaceCapabilitySandbox`:
            var target_eff_allow = mir_sast.EffectCapabilityMask.fromBits(0x0FFF);
            for (resolved.packages) |cand_target| {
                if (cand_target.pkg_id == dep_bind.target_pkg_id) {
                    target_eff_allow = cand_target.cap_policy.asEffectiveAllowedCaps();
                    break;
                }
            }
            if (dep_bind.explicit_allow_caps) |exp_allow| {
                const non_os: u16 = 0x0FFF & ~mir_sast.EffectCapabilityMask.LOCKFILE_CAP_BITS;
                target_eff_allow = mir_sast.EffectCapabilityMask.fromBits(
                    target_eff_allow.asBits() & (exp_allow.asBits() | non_os) & ~dep_bind.explicit_deny_caps.asBits(),
                );
            } else if (!dep_bind.explicit_deny_caps.isEmpty()) {
                target_eff_allow = mir_sast.EffectCapabilityMask.fromBits(
                    target_eff_allow.asBits() & ~dep_bind.explicit_deny_caps.asBits(),
                );
            }
            try cap_edges.append(allocator, .{
                .caller_pkg = pkg_node.pkg_id,
                .callee_pkg = dep_bind.target_pkg_id,
                .edge_label = dep_bind.alias_text,
                .edge_span = dep_bind.decl_span,
                .allow_caps = target_eff_allow,
            });
        }
    }

    const stdlib_repo_prefix = try registerWorkspaceCoreModuleIfNeeded(
        allocator,
        io,
        source_map,
        &db,
        false,
    );
    defer if (stdlib_repo_prefix) |owned_pfx| allocator.free(owned_pfx);

    // Discover and mount the exact reachable `HeaderUseItem` module graph across all packages (`DR-30` `ADR-30A`–`30B`):
    try db.discoverAndMountReachableUseGraph(graph_seed_fids.items, .{
        .io = io,
        .vfs_map = source_map,
        .stdlib_repo_prefix = stdlib_repo_prefix,
        .default_durability = .medium,
        .include_inactive_cfg_edges = true,
    });
    for (pkg_order.items) |pkg_id| {
        if (pkg_files_owned.getPtr(pkg_id)) |list_ptr| {
            try db.collectMountedPackageFiles(pkg_id, list_ptr);
        }
    }
    if (collector_opt) |collector| {
        try collector.setMetadata(primary_stem, manifest_bundle.workspace_root_dir, null);
    }

    // [4] Run front-end, typechecker, MIR SAST, and comptime verification across ALL mounted packages:
    var root_verify_slices: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer root_verify_slices.deinit(allocator);
    if (!primary_root_fid.isNone()) {
        try root_verify_slices.append(allocator, primary_root_fid);
    }
    if (pkg_files_owned.get(.root)) |root_list| {
        for (root_list.items) |rfid| {
            if (rfid != primary_root_fid) try root_verify_slices.append(allocator, rfid);
        }
    }

    var all_verify_slices: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer all_verify_slices.deinit(allocator);
    var verify_seen: std.AutoHashMapUnmanaged(u32, void) = .empty;
    defer verify_seen.deinit(allocator);
    for (root_verify_slices.items) |rfid| {
        if (!(try verify_seen.getOrPut(allocator, rfid.asInt())).found_existing) {
            try all_verify_slices.append(allocator, rfid);
        }
    }
    for (pkg_order.items) |pkg_id| {
        if (pkg_files_owned.get(pkg_id)) |pkg_list| {
            for (pkg_list.items) |pfid| {
                if (!(try verify_seen.getOrPut(allocator, pfid.asInt())).found_existing) {
                    try all_verify_slices.append(allocator, pfid);
                }
            }
        }
    }
    var fix_candidate_slices: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer fix_candidate_slices.deinit(allocator);
    for (all_verify_slices.items) |cand_fid| {
        if (db.isLintTargetFile(cand_fid)) {
            try fix_candidate_slices.append(allocator, cand_fid);
        }
    }
    var check_fix_report: ?check_audit.CheckFixReport = if (exec_info.subcommand == .check and exec_info.is_fix_mode)
        try check_audit.applyCheckFixesOnDb(allocator, &db, .{
            .io = io,
            .vfs = source_map,
            .is_writing_to_disk = true,
            .allow_unsafe_fixes = exec_info.allow_unsafe_fixes,
            .candidate_files = fix_candidate_slices.items,
            .fix_code_bitset = if (exec_info.has_fix_code_filter) exec_info.fix_code_bitset else null,
            .collect_applied_audit_diags = collector_opt != null,
        })
    else
        null;
    defer if (check_fix_report) |*fix_rep_mut| fix_rep_mut.deinit(allocator);
    if (collector_opt) |collector| {
        if (check_fix_report) |fix_rep| {
            try collector.emitFixedAuditDiags(
                fix_rep.applied_audit_entries.items,
                source_map,
                &db.interner,
                fix_rep.applied_fix_count,
            );
        }
    }

    const mod_diag = try verifyAndRenderModuleDiagnosticsWithWarnings(
        allocator,
        &db,
        all_verify_slices.items,
        diag_renderer,
        stderr_writer,
        exec_info.subcommand == .check,
        collector_opt,
        max_errors_limit,
    );
    if (mod_diag.has_errors and
        !(exec_info.subcommand == .check and (exec_info.is_check_caps or exec_info.is_explain_caps)))
    {
        return 1;
    }
    if (source_map.hasIntegrityErrorFile() != null) {
        try sink.emit(.{
            .code = .e0015_cache_integrity_mismatch,
            .severity = .err,
            .message = "cached `.cxtree` blob failed lazy BLAKE3 integrity verification",
        });
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }

    // [5] Verify whole-workspace capability sandbox (`E0324` non-laundering & `W0330` dead capabilities):
    var pkg_files_slices: std.AutoHashMapUnmanaged(vfs.PackageId, []const mem.FileId) = .empty;
    defer pkg_files_slices.deinit(allocator);
    var pfs_it = pkg_files_owned.iterator();
    while (pfs_it.next()) |kv| {
        try pkg_files_slices.put(allocator, kv.key_ptr.*, kv.value_ptr.items);
    }

    const cap_reports = try db.verifyWorkspaceCapabilitySandbox(
        allocator,
        pkg_order.items,
        &pkg_files_slices,
        cap_edges.items,
        sink,
    );
    defer allocator.free(cap_reports);

    const total_warnings = mod_diag.warning_count +| countWarningsInSink(sink);
    if (sink.diagnostics.items.len > 0 or sink.truncated_error_count > 0) {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            &db.interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
    }

    var has_caps_audit_escalation = false;
    if (exec_info.subcommand == .check and exec_info.is_check_caps) {
        var scratch_caps = std.Io.Writer.Allocating.init(allocator);
        defer scratch_caps.deinit();
        const caps_writer = if (collector_opt != null) &scratch_caps.writer else stdout_writer;
        const audit_rep = try check_audit.renderCapabilityAuditTable(allocator, &db, caps_writer, .{
            .style_config = stdout_style,
            .resolved_graph = &resolved,
            .pkg_files_map = &pkg_files_slices,
            .cap_edges = cap_edges.items,
            .cap_reports = cap_reports,
            .lockfile = if (existing_lock_val) |*lck| lck else null,
            .has_contract_errors = mod_diag.has_errors,
        });
        if (audit_rep.has_escalation) has_caps_audit_escalation = true;
    }
    if (exec_info.subcommand == .check and exec_info.is_explain_caps) {
        var explain_sink = DiagnosticSink.initWithLimit(allocator, max_errors_limit);
        defer explain_sink.deinit();
        var scratch_exp = std.Io.Writer.Allocating.init(allocator);
        defer scratch_exp.deinit();
        const exp_writer = if (collector_opt != null) &scratch_exp.writer else stdout_writer;
        const exp_rep = try check_audit.renderExplainCapsReport(allocator, &db, exp_writer, &explain_sink, .{
            .style_config = stdout_style,
            .vfs = source_map,
            .resolved_graph = &resolved,
            .pkg_files_map = &pkg_files_slices,
            .target_pkg_arg = exec_info.explain_caps_pkg,
            .target_cap_arg = exec_info.explain_caps_cap,
        });
        if (explain_sink.diagnostics.items.len > 0 or explain_sink.truncated_error_count > 0) {
            try renderOrCollectSinkCapped(
                allocator,
                collector_opt,
                source_map,
                &db.interner,
                diag_renderer,
                stderr_writer,
                &explain_sink,
                null,
                max_errors_limit,
            );
        }
        if (exp_rep.has_cli_error or explain_sink.hasErrors()) return 1;
    }

    if (mod_diag.has_errors or sink.hasErrors() or has_caps_audit_escalation) {
        return 1;
    }
    if (exec_info.subcommand == .check and exec_info.is_deny_warnings and total_warnings > 0) {
        if (collector_opt == null) {
            try check_audit.renderDenyWarningsSummary(stderr_style, stderr_writer, total_warnings);
        }
        return 1;
    }

    // [6] Compute `.cxi` digests, verify `--locked` `.cxi` parity (`E0015`), publish `.cxi`, and write `corex.lock`:
    var cxi_digests: std.AutoHashMapUnmanaged(vfs.PackageId, [32]u8) = .empty;
    defer cxi_digests.deinit(allocator);
    var cap_summaries: std.AutoHashMapUnmanaged(vfs.PackageId, mir_sast.PackageCapSummary) = .empty;
    defer cap_summaries.deinit(allocator);

    for (resolved.packages) |pkg_node| {
        const p_files = pkg_files_slices.get(pkg_node.pkg_id) orelse &.{};
        var cxi_art = try db.computePackageCxiSummary(allocator, pkg_node.pkg_id, p_files);
        defer cxi_art.deinit(allocator);

        if (is_effective_locked and pkg_node.pkg_id != .root and
            pkg_node.source_kind != .workspace_member and pkg_node.source_kind != .local_path)
        {
            if (pkg_node.locked_cxi_blake3) |expected_cxi| {
                const empty_cxi = @import("../pkg_cxi_seam.zig").computeCxiBlake3(0, 0, &.{});
                if (!std.mem.eql(u8, &expected_cxi, &empty_cxi) and
                    !std.crypto.timing_safe.eql([32]u8, cxi_art.cxi_blake3, expected_cxi))
                {
                    try sink.emit(.{
                        .code = .e0015_cache_integrity_mismatch,
                        .severity = .err,
                        .primary_span = pkg_node.manifest_span,
                        .message = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "compiled `.cxi` digest for `{s}` does not match `corex.lock` `cxi_blake3`",
                            .{pkg_node.canonical_name},
                        ),
                    });
                    try flushOuterCliSink(
                        allocator,
                        collector_opt,
                        source_map,
                        interner,
                        diag_renderer,
                        stderr_writer,
                        sink,
                        max_errors_limit,
                    );
                    return 1;
                }
            }
        }
        cache.publishCxiSummary(io, cxi_art.bytes, cxi_art.cxi_blake3, null, pkg_node.manifest_span) catch {};
        try cxi_digests.put(allocator, pkg_node.pkg_id, cxi_art.cxi_blake3);
        try cap_summaries.put(allocator, pkg_node.pkg_id, cxi_art.caps);
    }

    if (!is_effective_locked) {
        var out_lock_arena = mem.BumpArena.init(allocator);
        defer out_lock_arena.deinit();
        const built_lock = try pkg_resolver.buildLockfileFromResolvedGraph(
            &out_lock_arena,
            allocator,
            interner,
            active_manifest_b3,
            &resolved,
            &cxi_digests,
            &cap_summaries,
        );
        const lock_text = try pkg_manifest.serializeLockfile(allocator, &built_lock, interner);
        defer allocator.free(lock_text);
        codegen_abi.writeArtifactAtomic(io, allocator, lockfile_path, lock_text) catch {};
    }

    // [7] Merge `ordered_native_link_libs` (`links = "…"`) + CLI `-l` `extra_libs` and execute subcommand:
    var merged_libs: std.ArrayListUnmanaged([]const u8) = .empty;
    defer merged_libs.deinit(allocator);
    var seen_libs: std.StringHashMapUnmanaged(void) = .empty;
    defer seen_libs.deinit(allocator);
    for (resolved.ordered_native_link_libs) |nat_lib| {
        if (!(try seen_libs.getOrPut(allocator, nat_lib)).found_existing) {
            try merged_libs.append(allocator, nat_lib);
        }
    }
    for (exec_info.extra_libs) |cli_lib| {
        if (!(try seen_libs.getOrPut(allocator, cli_lib)).found_existing) {
            try merged_libs.append(allocator, cli_lib);
        }
    }

    switch (exec_info.subcommand) {
        .check => {
            if (collector_opt != null) return 0;
            if (check_fix_report) |fix_rep| {
                if (!exec_info.is_check_caps and !exec_info.is_explain_caps) {
                    try check_audit.renderCheckFixSummary(stdout_style, stdout_writer, fix_rep);
                }
                return 0;
            }
            if (exec_info.is_check_caps or exec_info.is_explain_caps) {
                return 0;
            }
            try stdout_style.writeStatusHeader(
                stdout_writer,
                .success,
                Glyphs.SUCCESS,
                "check",
                primary_stem,
            );
            try stdout_writer.writeByte('\n');
            return 0;
        },
        .build => {
            const backend = buildConfiguredBackend(
                exec_info.output_format,
                active_target,
                exec_info.is_release_mode,
                exec_info.is_fuzz_enabled,
            );

            if (root_bin_entries.items.len > 1 and exec_info.output_path == null and
                !exec_info.is_emit_c and !exec_info.is_emit_llvm and !exec_info.is_emit_obj)
            {
                const bin_ext = active_target.executableExtension();
                for (root_bin_entries.items) |bin_entry| {
                    var bin_extra_files: std.ArrayListUnmanaged(mem.FileId) = .empty;
                    defer bin_extra_files.deinit(allocator);
                    for (all_verify_slices.items) |cand_fid| {
                        if (cand_fid == bin_entry.bin_fid) continue;
                        var is_sibling_bin = false;
                        for (root_bin_entries.items) |other_bin| {
                            if (other_bin.bin_fid != bin_entry.bin_fid and cand_fid == other_bin.bin_fid) {
                                is_sibling_bin = true;
                                break;
                            }
                        }
                        if (!is_sibling_bin) try bin_extra_files.append(allocator, cand_fid);
                    }

                    const ws_build_dir = try std.fmt.allocPrint(
                        allocator,
                        "{s}/build",
                        .{manifest_bundle.workspace_root_dir},
                    );
                    defer allocator.free(ws_build_dir);
                    codegen_abi.ensureIgnoredDirectoryMarker(io, allocator, ws_build_dir);

                    const bin_out_path = try std.fmt.allocPrint(
                        allocator,
                        "{s}/build/{s}{s}",
                        .{ manifest_bundle.workspace_root_dir, bin_entry.bin_name, bin_ext },
                    );
                    defer allocator.free(bin_out_path);

                    var multi_art = db.compileModuleArtifact(bin_entry.bin_fid, backend, .{
                        .module_name = bin_entry.bin_name,
                        .extra_file_ids = bin_extra_files.items,
                        .vfs_source_map = source_map,
                        .is_dev_got_enabled = false,
                        .artifact_kind = .executable,
                        .link_mode = exec_info.link_mode,
                        .extra_libs = merged_libs.items,
                        .lib_dirs = exec_info.lib_dirs,
                        .output_path = bin_out_path,
                        .io = io,
                        .environ_map = environ_map,
                        .diagnostic_sink = sink,
                    }) catch |comp_err| switch (comp_err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => {
                            try renderCompileFailureDiagnostics(
                                allocator,
                                &db,
                                bin_entry.bin_fid,
                                all_verify_slices.items,
                                exec_info.is_release_mode,
                                sink,
                                diag_renderer,
                                stderr_writer,
                                collector_opt,
                                max_errors_limit,
                            );
                            return 1;
                        },
                    };
                    defer multi_art.deinit(allocator);

                    if (collector_opt) |collector| {
                        try collector.recordArtifact(bin_out_path, active_target.asTripleStr());
                    } else {
                        try stdout_style.writeStatusHeader(
                            stdout_writer,
                            .success,
                            Glyphs.SUCCESS,
                            "build",
                            bin_out_path,
                        );
                        try stdout_writer.writeByte('\n');
                    }
                }
                return 0;
            }

            const has_main = try fileDeclaresMainEntrypoint(&db, primary_root_fid);
            const artifact_kind: codegen_abi.OutputArtifactKind =
                if (exec_info.is_emit_c or exec_info.is_emit_llvm)
                    .source_text
                else if (exec_info.is_emit_obj)
                    .object_file
                else if (has_main or active_target.isFreestandingWasm())
                    .executable
                else
                    .object_file;

            const default_ext: []const u8 = switch (artifact_kind) {
                .source_text => if (exec_info.output_format == .c) ".c" else ".ll",
                .executable => active_target.executableExtension(),
                .object_file => active_target.objectExtension(),
                .static_library => active_target.defaultStaticLibExtension(),
                .shared_library => active_target.defaultSharedLibExtension(),
            };
            const default_out = try std.fmt.allocPrint(
                allocator,
                "{s}/build/{s}{s}",
                .{ manifest_bundle.workspace_root_dir, primary_stem, default_ext },
            );
            defer allocator.free(default_out);
            if (exec_info.output_path == null) {
                const ws_build_dir = try std.fmt.allocPrint(
                    allocator,
                    "{s}/build",
                    .{manifest_bundle.workspace_root_dir},
                );
                defer allocator.free(ws_build_dir);
                codegen_abi.ensureIgnoredDirectoryMarker(io, allocator, ws_build_dir);
            }
            const final_out_path = exec_info.output_path orelse default_out;

            var filtered_extra_files: std.ArrayListUnmanaged(mem.FileId) = .empty;
            defer filtered_extra_files.deinit(allocator);
            for (all_verify_slices.items) |cand_fid| {
                if (cand_fid == primary_root_fid) continue;
                var is_sibling_bin = false;
                for (root_bin_entries.items) |other_bin| {
                    if (other_bin.bin_fid != primary_root_fid and cand_fid == other_bin.bin_fid) {
                        is_sibling_bin = true;
                        break;
                    }
                }
                if (!is_sibling_bin) try filtered_extra_files.append(allocator, cand_fid);
            }

            var build_art = db.compileModuleArtifact(primary_root_fid, backend, .{
                .module_name = primary_stem,
                .extra_file_ids = filtered_extra_files.items,
                .vfs_source_map = source_map,
                .is_dev_got_enabled = false,
                .artifact_kind = artifact_kind,
                .link_mode = exec_info.link_mode,
                .extra_libs = merged_libs.items,
                .lib_dirs = exec_info.lib_dirs,
                .output_path = final_out_path,
                .io = io,
                .environ_map = environ_map,
                .diagnostic_sink = sink,
            }) catch |comp_err| switch (comp_err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    try renderCompileFailureDiagnostics(
                        allocator,
                        &db,
                        primary_root_fid,
                        all_verify_slices.items,
                        exec_info.is_release_mode,
                        sink,
                        diag_renderer,
                        stderr_writer,
                        collector_opt,
                        max_errors_limit,
                    );
                    return 1;
                },
            };
            defer build_art.deinit(allocator);

            if (collector_opt) |collector| {
                try collector.recordArtifact(final_out_path, active_target.asTripleStr());
            } else {
                try stdout_style.writeStatusHeader(
                    stdout_writer,
                    .success,
                    Glyphs.SUCCESS,
                    "build",
                    final_out_path,
                );
                try stdout_writer.writeByte('\n');
            }
            return 0;
        },
        .run => {
            if (!std.meta.eql(active_target.arch, codegen_abi.TargetSpec.host().arch) or
                !std.meta.eql(active_target.os, codegen_abi.TargetSpec.host().os))
            {
                try sink.emit(.{
                    .code = .e0006_invalid_target_triple,
                    .severity = .err,
                    .message = "cannot execute cross-compiled target directly via `corex run`",
                    .notes = &.{"help: use `corex build --target=<triple>` to emit a cross-target binary"},
                });
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            }

            const scratch_dir = try std.fmt.allocPrint(
                allocator,
                ".zig-cache/cx_run_{d}",
                .{next_run_scratch_seq.fetchAdd(1, .monotonic)},
            );
            defer allocator.free(scratch_dir);
            defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};

            const run_artifact_kind: codegen_abi.OutputArtifactKind =
                if (exec_info.is_emit_obj) .object_file else .executable;
            const run_ext = if (exec_info.is_emit_obj)
                active_target.objectExtension()
            else
                active_target.executableExtension();
            const temp_exe_path = try std.fmt.allocPrint(
                allocator,
                "{s}/{s}{s}",
                .{ scratch_dir, primary_stem, run_ext },
            );
            defer allocator.free(temp_exe_path);
            const final_exe_path = exec_info.output_path orelse temp_exe_path;

            const backend = buildConfiguredBackend(
                exec_info.output_format,
                active_target,
                exec_info.is_release_mode,
                exec_info.is_fuzz_enabled,
            );
            var run_extra_files: std.ArrayListUnmanaged(mem.FileId) = .empty;
            defer run_extra_files.deinit(allocator);
            for (all_verify_slices.items) |cand_fid| {
                if (cand_fid == primary_root_fid) continue;
                var is_sibling_bin = false;
                for (root_bin_entries.items) |other_bin| {
                    if (other_bin.bin_fid != primary_root_fid and cand_fid == other_bin.bin_fid) {
                        is_sibling_bin = true;
                        break;
                    }
                }
                if (!is_sibling_bin) try run_extra_files.append(allocator, cand_fid);
            }
            var run_art = db.compileModuleArtifact(primary_root_fid, backend, .{
                .module_name = primary_stem,
                .extra_file_ids = run_extra_files.items,
                .vfs_source_map = source_map,
                .is_dev_got_enabled = false,
                .artifact_kind = run_artifact_kind,
                .link_mode = exec_info.link_mode,
                .extra_libs = merged_libs.items,
                .lib_dirs = exec_info.lib_dirs,
                .output_path = final_exe_path,
                .io = io,
                .environ_map = environ_map,
                .diagnostic_sink = sink,
            }) catch |comp_err| switch (comp_err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    try renderCompileFailureDiagnostics(
                        allocator,
                        &db,
                        primary_root_fid,
                        all_verify_slices.items,
                        exec_info.is_release_mode,
                        sink,
                        diag_renderer,
                        stderr_writer,
                        collector_opt,
                        max_errors_limit,
                    );
                    return 1;
                },
            };
            defer run_art.deinit(allocator);

            if (exec_info.is_emit_obj) {
                try stdout_style.writeStatusHeader(stdout_writer, .success, Glyphs.SUCCESS, "run", final_exe_path);
                try stdout_writer.writeByte('\n');
                return 0;
            }

            var child_argv: std.ArrayListUnmanaged([]const u8) = .empty;
            defer child_argv.deinit(allocator);
            try child_argv.append(allocator, final_exe_path);
            try child_argv.appendSlice(allocator, exec_info.run_args);

            const child_res = std.process.run(allocator, io, .{
                .argv = child_argv.items,
                .environ_map = environ_map,
            }) catch {
                try sink.emit(.{
                    .code = .e0007_codegen_backend_failure,
                    .severity = .err,
                    .message = "failed to spawn compiled CoreX executable",
                });
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            };
            defer allocator.free(child_res.stdout);
            defer allocator.free(child_res.stderr);

            if (child_res.stdout.len > 0) try stdout_writer.writeAll(child_res.stdout);
            if (child_res.stderr.len > 0) try stderr_writer.writeAll(child_res.stderr);
            return switch (child_res.term) {
                .exited => |status_code| status_code,
                else => if (builtin.os.tag == .windows) 101 else 134,
            };
        },
        .@"test", .bench => {
            return try executeCxTestOrBenchSuite(
                allocator,
                io,
                environ_map,
                source_map,
                &db,
                sink,
                exec_info,
                root_verify_slices.items,
                root_verify_slices.items,
                primary_stem,
                manifest_bundle.workspace_root_dir,
                merged_libs.items,
                false,
                diag_renderer,
                stdout_style,
                stdout_writer,
                stderr_writer,
                collector_opt,
                max_errors_limit,
            );
        },
        else => return 0,
    }
}

/// Loads `toml_path`, scans root workspace `.cx` imports, and executes Mode A (`executePackageOrScriptWorkflow`).
fn executeManifestTomlMode(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    source_map: *vfs.VfsSourceMap,
    interner: *mem.StringInterner,
    sink: *DiagnosticSink,
    exec_info: ExecuteSubcommandAction,
    env_cfg: ToolchainEnvConfig,
    cfg_env: *const symbol_resolver.CfgEnv,
    toml_path: []const u8,
    diag_renderer: DiagnosticRenderer,
    stdout_style: StyleConfig,
    stderr_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !u8 {
    const toml_fid = (try loadSourceFileIntoVfs(io, source_map, toml_path, sink)) orelse {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    };
    var bundle = pkg_manifest.loadWorkspaceManifestBundle(
        io,
        allocator,
        interner,
        toml_path,
        toml_fid,
        cfg_env,
        sink,
    ) catch |load_err| switch (load_err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => {
            if (!sink.hasErrors()) {
                try sink.emit(.{
                    .code = .e0004_source_file_io_error,
                    .severity = .err,
                    .message = try std.fmt.allocPrint(
                        sink.arena.asAllocator(),
                        "failed to load manifest `{s}`",
                        .{toml_path},
                    ),
                });
            }
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        },
    };
    defer bundle.deinit();
    if (sink.hasErrors()) {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }

    var scanned_inlines: std.ArrayListUnmanaged(symbol_resolver.InlineUseImport) = .empty;
    defer {
        for (scanned_inlines.items) |inl| allocator.free(inl.spec_text);
        scanned_inlines.deinit(allocator);
    }
    var scanned_bare_roots: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (scanned_bare_roots.items) |br| allocator.free(br);
        scanned_bare_roots.deinit(allocator);
    }
    const primary_idx = bundle.primary_member_index orelse 0;
    const primary_dir = if (primary_idx < bundle.members.len)
        bundle.members[primary_idx].abs_dir
    else
        bundle.workspace_root_dir;
    var root_cx_paths: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (root_cx_paths.items) |p_str| allocator.free(p_str);
        root_cx_paths.deinit(allocator);
    }
    _ = try collectDirectoryCxPaths(allocator, io, primary_dir, &root_cx_paths);
    for (root_cx_paths.items) |rcx_path| {
        if (loadSourceFileIntoVfs(io, source_map, rcx_path, sink) catch null) |rcx_fid| {
            const rcx_src = source_map.getFileSource(rcx_fid) orelse "";
            try scanRootCxSourceImports(
                allocator,
                interner,
                cfg_env,
                rcx_fid,
                rcx_src,
                &scanned_inlines,
                &scanned_bare_roots,
                sink,
            );
        }
    }
    if (sink.hasErrors()) {
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }

    const lock_path = try std.fs.path.join(allocator, &.{ bundle.workspace_root_dir, "corex.lock" });
    defer allocator.free(lock_path);
    return try executePackageOrScriptWorkflow(
        allocator,
        io,
        environ_map,
        source_map,
        interner,
        sink,
        exec_info,
        env_cfg,
        &bundle,
        lock_path,
        null,
        null,
        scanned_inlines.items,
        scanned_bare_roots.items,
        stdout_style,
        stderr_style,
        stdout_writer,
        stderr_writer,
        collector_opt,
        max_errors_limit,
    );
}

/// Inspects CLI flags and inputs for Mode A (`corex.toml`) or Mode B (`.cx` script), returning `null` for Mode C.
fn tryExecutePackageOrScriptMode(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    source_map: *vfs.VfsSourceMap,
    interner: *mem.StringInterner,
    sink: *DiagnosticSink,
    exec_info: ExecuteSubcommandAction,
    input_positional: []const []const u8,
    stdout_style: StyleConfig,
    stderr_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !?u8 {
    if (!isCompileSubcommand(exec_info.subcommand)) return null;
    const diag_renderer = DiagnosticRenderer.init(source_map, interner, stderr_style);
    const active_target = exec_info.target_spec orelse codegen_abi.TargetSpec.host();
    var cfg_env = symbol_resolver.CfgEnv.fromTargetSpec(
        active_target,
        exec_info.subcommand == .@"test" or exec_info.subcommand == .bench,
    );
    cfg_env.is_fuzz_mode = exec_info.is_fuzz_enabled;
    cfg_env.is_sim_mode = exec_info.subcommand == .@"test" and
        (exec_info.is_sim_mode or exec_info.sim_seed != null or
            exec_info.sim_seeds != null or exec_info.is_sim_strict or exec_info.is_check_determinism);

    var env_cfg = try resolveToolchainEnvConfig(allocator, environ_map);
    defer env_cfg.deinit(allocator);

    // [1] Determine candidate `corex.toml` or `.cx` script path:
    var owned_manifest_toml: ?[]u8 = null;
    defer if (owned_manifest_toml) |buf| allocator.free(buf);
    var candidate_script_path: ?[]const u8 = null;

    if (exec_info.manifest_path) |explicit_mp| {
        if (std.mem.endsWith(u8, explicit_mp, ".cx")) {
            candidate_script_path = explicit_mp;
        } else if (std.Io.Dir.cwd().openDir(io, explicit_mp, .{})) |opened_d| {
            var dir_mut = opened_d;
            dir_mut.close(io);
            owned_manifest_toml = try std.fs.path.join(allocator, &.{ explicit_mp, "corex.toml" });
        } else |_| {
            owned_manifest_toml = try allocator.dupe(u8, explicit_mp);
        }
    } else if (input_positional.len == 1) {
        const single_arg = input_positional[0];
        if (std.mem.endsWith(u8, single_arg, "corex.toml") or std.mem.endsWith(u8, single_arg, ".toml")) {
            owned_manifest_toml = try allocator.dupe(u8, single_arg);
        } else if (std.Io.Dir.cwd().openDir(io, single_arg, .{})) |opened_d| {
            var dir_mut = opened_d;
            dir_mut.close(io);
            const joined_toml = try std.fs.path.join(allocator, &.{ single_arg, "corex.toml" });
            if (std.Io.Dir.cwd().openFile(io, joined_toml, .{ .mode = .read_only })) |tf| {
                tf.close(io);
                owned_manifest_toml = joined_toml;
            } else |_| {
                allocator.free(joined_toml);
            }
        } else |_| {
            if (std.mem.endsWith(u8, single_arg, ".cx")) {
                candidate_script_path = single_arg;
            }
        }
    } else if (input_positional.len == 0) {
        owned_manifest_toml = try discoverNearestManifestUpward(allocator, io);
    }

    const has_explicit_pkg_flags = exec_info.is_locked or
        exec_info.is_frozen or
        exec_info.is_offline or
        exec_info.manifest_path != null or
        exec_info.features.len > 0 or
        exec_info.has_no_default_features or
        exec_info.is_verifying_checksums;

    // [2] Mode A: `corex.toml` Manifest / Workspace Mode:
    if (owned_manifest_toml) |toml_path| {
        return try executeManifestTomlMode(
            allocator,
            io,
            environ_map,
            source_map,
            interner,
            sink,
            exec_info,
            env_cfg,
            &cfg_env,
            toml_path,
            diag_renderer,
            stdout_style,
            stderr_style,
            stdout_writer,
            stderr_writer,
            collector_opt,
            max_errors_limit,
        );
    }

    if (candidate_script_path == null and input_positional.len > 1 and
        (exec_info.is_locked or exec_info.is_frozen or env_cfg.is_hermetic))
    {
        if (try discoverNearestManifestUpward(allocator, io)) |anc_toml| {
            defer allocator.free(anc_toml);
            return try executeManifestTomlMode(
                allocator,
                io,
                environ_map,
                source_map,
                interner,
                sink,
                exec_info,
                env_cfg,
                &cfg_env,
                anc_toml,
                diag_renderer,
                stdout_style,
                stderr_style,
                stdout_writer,
                stderr_writer,
                collector_opt,
                max_errors_limit,
            );
        }
        try sink.emit(.{
            .code = .e0014_lockfile_drift_or_corrupt,
            .severity = .err,
            .message = "cannot enforce `--locked` / `--frozen` without a `corex.toml` manifest or `corex.lock`",
        });
        try flushOuterCliSink(
            allocator,
            collector_opt,
            source_map,
            interner,
            diag_renderer,
            stderr_writer,
            sink,
            max_errors_limit,
        );
        return 1;
    }

    // [3] Mode B: Single-File `.cx` Script (`#!` / `---` TOML frontmatter or inline `use "<spec>" as <alias>;`):
    if (candidate_script_path) |script_path| {
        const raw_script = std.Io.Dir.cwd().readFileAlloc(
            io,
            script_path,
            allocator,
            .limited(vfs.MAX_SOURCE_FILE_BYTES),
        ) catch {
            if (has_explicit_pkg_flags) {
                _ = try loadSourceFileIntoVfs(io, source_map, script_path, sink);
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            }
            return null;
        };
        defer allocator.free(raw_script);

        const raw_fid = source_map.resolveOrCreatePath(io, script_path, .root) catch
            try source_map.setEditorOverlay(io, script_path, raw_script, .root, false);
        _ = try source_map.getLineIndex(raw_fid);

        var fm_arena = mem.BumpArena.init(allocator);
        defer fm_arena.deinit();
        const extracted_fm = (try pkg_manifest.extractScriptFrontmatter(&fm_arena, raw_fid, raw_script, sink)) orelse {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        };
        if (sink.hasErrors()) {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        }

        var scanned_inlines: std.ArrayListUnmanaged(symbol_resolver.InlineUseImport) = .empty;
        defer {
            for (scanned_inlines.items) |inl| allocator.free(inl.spec_text);
            scanned_inlines.deinit(allocator);
        }
        var scanned_bare_roots: std.ArrayListUnmanaged([]u8) = .empty;
        defer {
            for (scanned_bare_roots.items) |br| allocator.free(br);
            scanned_bare_roots.deinit(allocator);
        }

        const cx_body_src = if (extracted_fm.prefix_end_byte > 0) extracted_fm.blanked_cx_source else raw_script;
        try scanRootCxSourceImports(
            allocator,
            interner,
            &cfg_env,
            raw_fid,
            cx_body_src,
            &scanned_inlines,
            &scanned_bare_roots,
            sink,
        );
        if (sink.hasErrors()) {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        }

        if (!extracted_fm.has_frontmatter and scanned_inlines.items.len == 0 and exec_info.manifest_path == null) {
            if (try discoverNearestManifestFromDirUpward(
                allocator,
                io,
                std.fs.path.dirname(script_path) orelse ".",
            )) |anc_toml| {
                defer allocator.free(anc_toml);
                if (has_explicit_pkg_flags or try isCxFileOwnedByManifest(
                    allocator,
                    io,
                    interner,
                    source_map,
                    anc_toml,
                    script_path,
                    &cfg_env,
                )) {
                    return try executeManifestTomlMode(
                        allocator,
                        io,
                        environ_map,
                        source_map,
                        interner,
                        sink,
                        exec_info,
                        env_cfg,
                        &cfg_env,
                        anc_toml,
                        diag_renderer,
                        stdout_style,
                        stderr_style,
                        stdout_writer,
                        stderr_writer,
                        collector_opt,
                        max_errors_limit,
                    );
                }
            }
            if (!has_explicit_pkg_flags) {
                if (extracted_fm.prefix_end_byte > 0) {
                    // Shebang-only standalone `.cx` script; keep `#!` blanked in `source_map` and run fast Mode C:
                    _ = try source_map.getLineIndex(
                        try source_map.setEditorOverlay(io, script_path, extracted_fm.blanked_cx_source, .root, false),
                    );
                }
                return null;
            }
        }

        const script_fid = try source_map.setEditorOverlay(io, script_path, cx_body_src, .root, false);
        _ = try source_map.getLineIndex(script_fid);

        var manifest_arena = mem.BumpArena.init(allocator);
        defer manifest_arena.deinit();
        var script_manifest: pkg_manifest.Manifest = undefined;
        if (extracted_fm.has_frontmatter) {
            var parsed_fm = try pkg_manifest.parseScriptFrontmatterManifest(
                allocator,
                &manifest_arena,
                interner,
                script_fid,
                raw_script,
                extracted_fm,
                &cfg_env,
                sink,
            );
            defer parsed_fm.doc.deinit(allocator);
            if (sink.hasErrors()) {
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            }
            script_manifest = parsed_fm.manifest;
        } else {
            script_manifest = .{
                .file_id = script_fid,
                .is_script = true,
                .package = .{
                    .name_kebab = try interner.intern("script-pkg"),
                    .module_snake = try interner.intern("script_pkg"),
                    .version = .{ .major = 0, .minor = 1, .patch = 0 },
                    .edition = try interner.intern(pkg_manifest.DEFAULT_COREX_EDITION),
                    .publish = .{ .is_allowed = false },
                },
            };
            script_manifest.root_manifest_blake3 = pkg_manifest.computeNormalizedManifestBlake3(
                &script_manifest,
                interner,
            );
        }

        // Fold inline `use "…"` specs into `script_manifest.root_manifest_blake3` so `--locked` catches inline edits:
        if (scanned_inlines.items.len > 0) {
            var inl_h = std.crypto.hash.Blake3.init(.{});
            inl_h.update(&script_manifest.root_manifest_blake3);
            for (scanned_inlines.items) |inl| {
                inl_h.update(inl.alias_text);
                inl_h.update(&[1]u8{0});
                inl_h.update(inl.spec_text);
                inl_h.update(&[1]u8{0});
            }
            inl_h.final(&script_manifest.root_manifest_blake3);
        }

        const script_dir = std.fs.path.dirname(script_path) orelse ".";
        var bundle = try pkg_manifest.buildBundleFromSingleManifest(
            allocator,
            script_dir,
            script_path,
            script_manifest,
            true,
        );
        defer bundle.deinit();

        codegen_abi.ensureIgnoredDirectoryMarker(io, allocator, env_cfg.corex_home_dir);
        const script_lock_path = try pkg_manifest.computeScriptLockfilePath(
            io,
            allocator,
            env_cfg.corex_home_dir,
            script_path,
        );
        defer allocator.free(script_lock_path);

        return try executePackageOrScriptWorkflow(
            allocator,
            io,
            environ_map,
            source_map,
            interner,
            sink,
            exec_info,
            env_cfg,
            &bundle,
            script_lock_path,
            script_fid,
            script_path,
            scanned_inlines.items,
            &.{},
            stdout_style,
            stderr_style,
            stdout_writer,
            stderr_writer,
            collector_opt,
            max_errors_limit,
        );
    }

    return null;
}

/// Parses `--explain-caps=<spec>` (`<cap>`, `<pkg>`, or `<pkg>,<cap>`), returning `false` on empty/malformed `<spec>`.
fn extractExplainCapsInlineSpec(
    raw_spec: []const u8,
    pkg_out: *?[]const u8,
    cap_out: *?[]const u8,
) bool {
    const trimmed = std.mem.trim(u8, raw_spec, " \t");
    if (trimmed.len == 0) return false;
    if (std.mem.indexOfScalar(u8, trimmed, ',')) |comma_idx| {
        const left = std.mem.trim(u8, trimmed[0..comma_idx], " \t");
        const right = std.mem.trim(u8, trimmed[comma_idx + 1 ..], " \t");
        if (left.len == 0 or right.len == 0 or std.mem.indexOfScalar(u8, right, ',') != null) {
            return false;
        }
        pkg_out.* = left;
        cap_out.* = right;
        return true;
    }
    if (pkg_manifest.MANIFEST_CAPABILITY_MAP.has(trimmed) or std.mem.eql(u8, trimmed, "unsafe")) {
        pkg_out.* = null;
        cap_out.* = trimmed;
    } else {
        pkg_out.* = trimmed;
        cap_out.* = null;
    }
    return true;
}

/// Returns `true` when `token` looks like an `--explain-caps` `[pkg]` or `[cap]` selector rather than a filesystem path.
fn isExplainCapsSelectorToken(io: std.Io, token: []const u8) bool {
    if (token.len == 0 or std.mem.eql(u8, token, ".") or std.mem.eql(u8, token, "..")) return false;
    if (std.mem.endsWith(u8, token, ".cx") or std.mem.endsWith(u8, token, ".toml")) return false;
    if (std.mem.indexOfAny(u8, token, "/\\") != null) return false;
    if (std.Io.Dir.cwd().openDir(io, token, .{})) |opened_d| {
        var dir_mut = opened_d;
        dir_mut.close(io);
        return false;
    } else |_| {}
    if (std.Io.Dir.cwd().openFile(io, token, .{ .mode = .read_only })) |opened_f| {
        opened_f.close(io);
        return false;
    } else |_| {}
    return true;
}

/// Collects observed exported `surface_caps` for non-root packages in a `corex.toml` workspace for `--accept-caps`.
fn collectWorkspaceObservedPackageCaps(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    toml_path: []const u8,
    target_spec: codegen_abi.TargetSpec,
    out_observed: *std.ArrayListUnmanaged(upgrade_engine.PackageObservedCaps),
    owned_pkg_names: *std.ArrayListUnmanaged([]u8),
) !void {
    var local_interner = try mem.StringInterner.init(allocator);
    defer local_interner.deinit();
    var local_vfs = vfs.VfsSourceMap.init(allocator, &local_interner);
    defer local_vfs.deinit(io);
    var local_sink = DiagnosticSink.init(allocator);
    defer local_sink.deinit();

    var env_cfg = try resolveToolchainEnvConfig(allocator, environ_map);
    defer env_cfg.deinit(allocator);
    const cfg_env = symbol_resolver.CfgEnv.fromTargetSpec(target_spec, true);

    const toml_fid = (try loadSourceFileIntoVfs(io, &local_vfs, toml_path, &local_sink)) orelse return;
    var bundle = upgrade_engine.loadUpgradedWorkspaceManifestBundle(
        io,
        allocator,
        &local_interner,
        toml_path,
        toml_fid,
        &cfg_env,
        &local_sink,
    ) catch return;
    defer bundle.deinit();
    if (local_sink.hasErrors()) return;

    var resolved_opt = pkg_resolver.resolveProjectGraph(
        allocator,
        &local_interner,
        &local_vfs,
        &bundle,
        null,
        .{
            .io = io,
            .target_spec = target_spec,
            .is_including_tests = true,
            .corex_home_dir = env_cfg.corex_home_dir,
            .environ_map = environ_map,
        },
        &local_sink,
    ) catch return;
    if (resolved_opt == null or local_sink.hasErrors()) {
        if (resolved_opt) |*rg| rg.deinit(allocator);
        return;
    }
    var resolved = resolved_opt.?;
    defer resolved.deinit(allocator);
    if (resolved.packages.len <= 1) return;

    var cache = pkg_cache.PkgCache.init(
        allocator,
        env_cfg.corex_home_dir,
        pkg_cache.DEFAULT_MAX_LRU_ENTRIES,
        pkg_cache.DEFAULT_MAX_LRU_BYTES,
    ) catch return;
    defer cache.deinit();
    const blobs_dir = try std.fmt.allocPrint(allocator, "{s}/blobs", .{cache.cas_root});
    defer allocator.free(blobs_dir);

    var db = try query_db.CompilerDb.init(allocator);
    defer db.deinit();
    db.setIdeLosslessMode(true);
    db.setPackageGraphMounted(true);
    db.setVfsSourceMap(&local_vfs);
    db.setEmbedIo(io);
    db.setTargetSpec(target_spec);

    var graph_seed_fids: std.ArrayListUnmanaged(mem.FileId) = .empty;
    defer graph_seed_fids.deinit(allocator);
    var pkg_root_fids: std.AutoHashMapUnmanaged(vfs.PackageId, mem.FileId) = .empty;
    defer pkg_root_fids.deinit(allocator);
    var pkg_files_owned: std.AutoHashMapUnmanaged(vfs.PackageId, std.ArrayListUnmanaged(mem.FileId)) = .empty;
    defer {
        var pf_it = pkg_files_owned.valueIterator();
        while (pf_it.next()) |list_ptr| list_ptr.deinit(allocator);
        pkg_files_owned.deinit(allocator);
    }

    for (resolved.packages) |pkg_node| {
        if (pkg_node.pkg_id == .root or pkg_node.pkg_id == .std_core) continue;
        const files_gop = try pkg_files_owned.getOrPut(allocator, pkg_node.pkg_id);
        if (!files_gop.found_existing) files_gop.value_ptr.* = .empty;

        const ver_str = try pkg_node.version.formatAlloc(allocator, &local_interner);
        defer allocator.free(ver_str);

        if (pkg_node.source_kind != .workspace_member and pkg_node.source_kind != .local_path) {
            const cxtree_hash = pkg_node.cxtree_blake3 orelse continue;
            const cxtree_bytes = cache.readVerifiedCxTreeAlloc(
                io,
                cxtree_hash,
                &local_sink,
                pkg_node.manifest_span,
            ) catch continue;
            defer allocator.free(cxtree_bytes);

            const mounted_ids = local_vfs.mountCxTreePackage(
                io,
                pkg_node.pkg_id,
                pkg_node.canonical_name,
                ver_str,
                cxtree_bytes,
                blobs_dir,
            ) catch continue;
            defer allocator.free(mounted_ids);

            const primary_rel = pkg_node.lib_root_rel_path orelse pkg_node.bin_root_rel_path orelse "src/lib.cx";
            const cand_rels = [_][]const u8{ primary_rel, "src/root.cx" };
            var root_fid: mem.FileId = .none;
            var root_vpath_owned: ?[]u8 = null;
            defer if (root_vpath_owned) |rv| allocator.free(rv);

            for (cand_rels) |cand_rel| {
                const entry_vpath = try std.fmt.allocPrint(
                    allocator,
                    "/cx/{s}@{s}/{s}",
                    .{ pkg_node.canonical_name, ver_str, cand_rel },
                );
                if (local_vfs.interner.lookup(entry_vpath)) |vpath_id| {
                    if (local_vfs.path_to_file_id.get(vpath_id)) |found_fid| {
                        root_fid = found_fid;
                        root_vpath_owned = entry_vpath;
                        break;
                    }
                }
                allocator.free(entry_vpath);
            }
            if (root_fid.isNone()) continue;
            const entry_vpath = root_vpath_owned.?;
            if (!(try mountSeedFileIntoDb(&local_vfs, &db, root_fid, entry_vpath, .high, pkg_node.pkg_id, false))) {
                continue;
            }
            try graph_seed_fids.append(allocator, root_fid);
            if (std.fs.path.dirname(entry_vpath)) |vdir| {
                try db.setPackageSourceRoot(pkg_node.pkg_id, vdir);
            }
            for (mounted_ids) |cxtree_fid| {
                if (cxtree_fid == root_fid) continue;
                const cxtree_vpath = local_vfs.getFilePath(cxtree_fid);
                if (!std.mem.endsWith(u8, cxtree_vpath, ".cx")) continue;
                if (try mountSeedFileIntoDb(&local_vfs, &db, cxtree_fid, cxtree_vpath, .high, pkg_node.pkg_id, false)) {
                    try graph_seed_fids.append(allocator, cxtree_fid);
                }
            }
            const virtual_prefix = try std.fmt.allocPrint(
                allocator,
                "/cx/{s}@{s}",
                .{ pkg_node.canonical_name, ver_str },
            );
            defer allocator.free(virtual_prefix);
            try db.setPackageEmbedJail(pkg_node.pkg_id, .{
                .cxtree_only = .{
                    .pkg_id = pkg_node.pkg_id,
                    .virtual_root_prefix = virtual_prefix,
                },
            });
            try pkg_root_fids.put(allocator, pkg_node.pkg_id, root_fid);
            try db.registerPackageRootFile(pkg_node.pkg_id, root_fid);
        } else {
            if (pkg_node.package_root_path.len == 0) continue;
            const primary_rel = pkg_node.lib_root_rel_path orelse pkg_node.bin_root_rel_path orelse "src/lib.cx";
            const cand_rels = [_][]const u8{ primary_rel, "src/root.cx" };
            var root_fid: mem.FileId = .none;
            var root_path_owned: ?[]u8 = null;
            defer if (root_path_owned) |rp| allocator.free(rp);

            for (cand_rels) |cand_rel| {
                const entry_path = try std.fs.path.join(allocator, &.{ pkg_node.package_root_path, cand_rel });
                if (local_vfs.resolveOrCreatePath(io, entry_path, pkg_node.pkg_id)) |found_fid| {
                    root_fid = found_fid;
                    root_path_owned = entry_path;
                    break;
                } else |_| {
                    allocator.free(entry_path);
                }
            }
            if (root_fid.isNone()) continue;
            const entry_path = root_path_owned.?;
            if (!(try mountSeedFileIntoDb(&local_vfs, &db, root_fid, entry_path, .medium, pkg_node.pkg_id, false))) {
                continue;
            }
            try graph_seed_fids.append(allocator, root_fid);
            const src_dir = std.fs.path.dirname(entry_path) orelse pkg_node.package_root_path;
            try db.setPackageSourceRoot(pkg_node.pkg_id, src_dir);
            var dep_cx_paths: std.ArrayListUnmanaged([]u8) = .empty;
            defer {
                for (dep_cx_paths.items) |owned_dp| allocator.free(owned_dp);
                dep_cx_paths.deinit(allocator);
            }
            if (try collectDirectoryCxPaths(allocator, io, src_dir, &dep_cx_paths)) {
                for (dep_cx_paths.items) |sub_cx_path| {
                    if (local_vfs.resolveOrCreatePath(io, sub_cx_path, pkg_node.pkg_id)) |sub_fid| {
                        if (sub_fid == root_fid) continue;
                        if (try mountSeedFileIntoDb(&local_vfs, &db, sub_fid, sub_cx_path, .medium, pkg_node.pkg_id, false)) {
                            try graph_seed_fids.append(allocator, sub_fid);
                        }
                    } else |_| {}
                }
            }
            try pkg_root_fids.put(allocator, pkg_node.pkg_id, root_fid);
            try db.registerPackageRootFile(pkg_node.pkg_id, root_fid);
        }
        if (pkg_node.default_snake_name.len > 0) {
            try db.setPackageOwnName(pkg_node.pkg_id, pkg_node.default_snake_name);
        }
        try db.symbol_table.markPackageDepsConfigured(pkg_node.pkg_id);
    }

    for (resolved.packages) |pkg_node| {
        for (pkg_node.dependencies) |dep_bind| {
            const target_fid = pkg_root_fids.get(dep_bind.target_pkg_id) orelse continue;
            try db.bindPackageDepFile(pkg_node.pkg_id, try db.interner.intern(dep_bind.alias_text), target_fid);
        }
    }
    const stdlib_repo_prefix = try registerWorkspaceCoreModuleIfNeeded(allocator, io, &local_vfs, &db, true);
    defer if (stdlib_repo_prefix) |owned_pfx| allocator.free(owned_pfx);

    try db.discoverAndMountReachableUseGraph(graph_seed_fids.items, .{
        .io = io,
        .vfs_map = &local_vfs,
        .stdlib_repo_prefix = stdlib_repo_prefix,
        .default_durability = .medium,
        .include_inactive_cfg_edges = true,
    });
    for (resolved.packages) |pkg_node| {
        if (pkg_node.pkg_id == .root or pkg_node.pkg_id == .std_core) continue;
        if (pkg_files_owned.getPtr(pkg_node.pkg_id)) |list_ptr| {
            try db.collectMountedPackageFiles(pkg_node.pkg_id, list_ptr);
        }
    }

    for (resolved.packages) |pkg_node| {
        if (pkg_node.pkg_id == .root or pkg_node.pkg_id == .std_core) continue;
        const p_files = if (pkg_files_owned.get(pkg_node.pkg_id)) |lst| lst.items else &.{};
        if (p_files.len == 0) continue;
        var cxi_art = db.computePackageCxiSummary(allocator, pkg_node.pkg_id, p_files) catch continue;
        defer cxi_art.deinit(allocator);

        const duped_name = try allocator.dupe(u8, pkg_node.canonical_name);
        errdefer allocator.free(duped_name);
        try owned_pkg_names.append(allocator, duped_name);
        try out_observed.append(allocator, .{
            .package_kebab = duped_name,
            .actual_surface_caps = cxi_art.caps.surface_caps,
        });
    }
}

/// Forwards accumulated `UpgradedFileReport` records to `collector_opt` using $O(k)$ `@ctz` bit iteration.
fn flushUpgradedReportsToCollector(
    collector_opt: ?*MachineOutputCollector,
    reports: []const upgrade_engine.UpgradedFileReport,
) !void {
    const collector = collector_opt orelse return;
    var rules_buf: [upgrade_rules.UPGRADE_RULE_COUNT][]const u8 = undefined;
    for (reports) |rep_item| {
        var rule_len: usize = 0;
        var remaining_mask: u64 = rep_item.rules_mask;
        while (remaining_mask != 0) : (remaining_mask &= remaining_mask - 1) {
            const bit_idx: usize = @ctz(remaining_mask);
            if (bit_idx < upgrade_rules.UPGRADE_RULE_CATALOG.len and rule_len < rules_buf.len) {
                rules_buf[rule_len] = upgrade_rules.UPGRADE_RULE_CATALOG[bit_idx].rule_code;
                rule_len += 1;
            }
        }
        if (rule_len == 0) {
            if (rep_item.fallback_rule_label) |fallback_label| {
                rules_buf[0] = fallback_label;
                rule_len = 1;
            }
        }
        try collector.recordUpgrade(rep_item.file_path, rules_buf[0..rule_len], rep_item.edits_applied);
    }
}

/// Emits structured pending-migration diagnostics into `collector_opt` for `corex upgrade --check` (`ndjson`/`json`/`sarif`).
fn flushPendingUpgradeReportsToCollector(
    allocator: std.mem.Allocator,
    collector_opt: ?*MachineOutputCollector,
    source_map: *vfs.VfsSourceMap,
    interner: *const mem.StringInterner,
    reports: []const upgrade_engine.UpgradedFileReport,
) !void {
    const collector = collector_opt orelse return;
    for (reports) |rep_item| {
        var diag_code: diag.DiagnosticCode = .w0403_deprecated_symbol;
        var has_primary_code = false;
        var rule_list_buf: std.ArrayListUnmanaged(u8) = .empty;
        defer rule_list_buf.deinit(allocator);

        var remaining_mask: u64 = rep_item.rules_mask;
        while (remaining_mask != 0) : (remaining_mask &= remaining_mask - 1) {
            const bit_idx: usize = @ctz(remaining_mask);
            if (bit_idx < upgrade_rules.UPGRADE_RULE_CATALOG.len) {
                const cat_entry = upgrade_rules.UPGRADE_RULE_CATALOG[bit_idx];
                if (!has_primary_code) {
                    if (cat_entry.related_diagnostic) |rel_code| {
                        diag_code = rel_code;
                        has_primary_code = true;
                    }
                }
                if (rule_list_buf.items.len > 0) {
                    try rule_list_buf.appendSlice(allocator, ", ");
                }
                try rule_list_buf.appendSlice(allocator, cat_entry.rule_code);
            }
        }
        if (rule_list_buf.items.len == 0) {
            const fallback_lbl = rep_item.fallback_rule_label orelse "edition-2026";
            try rule_list_buf.appendSlice(allocator, fallback_lbl);
            if (std.mem.eql(u8, fallback_lbl, "accept-caps") or std.mem.endsWith(u8, rep_item.file_path, "corex.lock")) {
                diag_code = .e0014_lockfile_drift_or_corrupt;
            } else if (std.mem.endsWith(u8, rep_item.file_path, "corex.toml")) {
                diag_code = .e0013_invalid_manifest_or_pkg_name;
            }
        }

        const pending_fid: mem.FileId = blk_fid: {
            if (source_map.interner.lookup(rep_item.file_path)) |existing_sid| {
                if (source_map.path_to_file_id.get(existing_sid)) |existing_fid| {
                    break :blk_fid existing_fid;
                }
            }
            break :blk_fid try source_map.setOverlay(rep_item.file_path, "", .root);
        };
        const msg = try std.fmt.allocPrint(
            allocator,
            "pending CoreX 2026 migration ({d} pending edit(s): {s})",
            .{ @max(rep_item.edits_applied, 1), rule_list_buf.items },
        );
        defer allocator.free(msg);

        try collector.emitDiagnostic(
            .{
                .code = diag_code,
                .severity = .err,
                .primary_span = mem.Span.init(pending_fid, 0, 0),
                .message = msg,
                .notes = &.{"help: run `corex upgrade` to apply pending migrations"},
            },
            source_map,
            interner,
        );
    }
}

/// Mounts `file_path` into `source_map` and resolves the byte `Span` of `package_name` inside `file_bytes`.
fn resolveManifestOrLockPackageSpan(
    source_map: *vfs.VfsSourceMap,
    file_path: []const u8,
    file_bytes: []const u8,
    package_name: []const u8,
) !mem.Span {
    const file_id = try source_map.setOverlay(file_path, file_bytes, .root);
    if (package_name.len > 0) {
        if (std.mem.indexOf(u8, file_bytes, package_name)) |byte_pos| {
            const start_u32: u32 = @intCast(@min(byte_pos, std.math.maxInt(u32)));
            const end_u32: u32 = @intCast(@min(byte_pos + package_name.len, std.math.maxInt(u32)));
            return mem.Span.init(file_id, start_u32, end_u32);
        }
    }
    return mem.Span.init(file_id, 0, @intCast(@min(file_bytes.len, 1)));
}

/// Dispatches `corex upgrade` (`--list`, `--explain`, `--rule`, `--check`, `--accept-caps`, and zero-arg discovery).
fn executeUpgradeSubcommand(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    source_map: *vfs.VfsSourceMap,
    interner: *mem.StringInterner,
    sink: *DiagnosticSink,
    exec_info: ExecuteSubcommandAction,
    stdout_style: StyleConfig,
    stderr_style: StyleConfig,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
    collector_opt: ?*MachineOutputCollector,
    max_errors_limit: u32,
) !u8 {
    const diag_renderer = DiagnosticRenderer.init(source_map, interner, stderr_style);

    // [1] Informational `--list` and `--explain=<rule_or_code>` modes:
    if (exec_info.is_upgrade_list) {
        if (exec_info.diag_format.isMachineFormat()) {
            try upgrade_engine.renderUpgradeRuleCatalogJson(stdout_writer, exec_info.diag_format);
        } else {
            try upgrade_engine.renderUpgradeRuleList(allocator, stdout_writer, stdout_style);
        }
        return 0;
    }
    if (exec_info.upgrade_explain_rule) |rule_str| {
        if (upgrade_rules.lookupUpgradeRule(rule_str)) |rule_id| {
            if (exec_info.diag_format.isMachineFormat()) {
                try upgrade_engine.renderUpgradeRuleExplanationJson(
                    stdout_writer,
                    rule_id,
                    exec_info.diag_format,
                );
            } else {
                try upgrade_engine.renderUpgradeRuleExplanation(allocator, stdout_writer, stdout_style, rule_id);
            }
            return 0;
        }
        if (explain_cards.resolveExplainSelector(rule_str)) |diag_code| {
            try explain_cards.renderExplainCard(stdout_writer, diag_code, exec_info.diag_format, stdout_style);
            return 0;
        }
        const trimmed_rule = std.mem.trim(u8, rule_str, " \t\r\n");
        if (std.ascii.startsWithIgnoreCase(trimmed_rule, "UR-")) {
            try sink.emit(.{
                .code = .e0001_unknown_cli_flag,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "unknown upgrade rule `{s}` for `--explain`",
                    .{rule_str},
                ),
                .notes = &.{
                    std.fmt.comptimePrint(
                        "help: run `corex upgrade --list` to see all {d} canonical Zero-Legacy upgrade rules",
                        .{upgrade_rules.UPGRADE_RULE_COUNT},
                    ),
                },
            });
        } else {
            try explain_cards.emitUnknownExplainSelectorDiagnostic(sink, rule_str);
        }
        if (!exec_info.diag_format.isMachineFormat() or collector_opt != null) {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
        }
        return 1;
    }

    // [2] Validate `--rule=<id,…>` and `--accept-caps[=<cap,…>]`:
    var rule_mask: u64 = upgrade_rules.ALL_UPGRADE_RULES_MASK;
    var has_explicit_rule_filter = false;
    if (exec_info.upgrade_rule_csv) |csv_str| {
        rule_mask = upgrade_engine.parseRuleFilterMask(csv_str) orelse {
            try sink.emit(.{
                .code = .e0001_unknown_cli_flag,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "invalid or unknown upgrade rule ID in `--rule={s}`",
                    .{csv_str},
                ),
                .notes = &.{"help: run `corex upgrade --list` to see valid rule IDs (e.g., `--rule=UR-21-00,UR-22-04`)"},
            });
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        };
        has_explicit_rule_filter = true;
    }

    var accept_caps_bits: u16 = 0;
    if (exec_info.has_accept_caps) {
        accept_caps_bits = upgrade_engine.parseAcceptCapsFilter(exec_info.accept_caps_csv) orelse {
            try sink.emit(.{
                .code = .e0001_unknown_cli_flag,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "invalid capability name in `--accept-caps={s}`",
                    .{exec_info.accept_caps_csv orelse ""},
                ),
                .notes = &.{
                    "help: valid capabilities are `fs`, `net`, `env`, `process`, `ffi`, `unsafe_op`, `clock`, `entropy`",
                },
            });
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        };
    }

    // [3] Discover `.cx` and `corex.toml` targets (defaulting to nearest workspace or `.` on zero args):
    var cx_paths: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (cx_paths.items) |owned_p| allocator.free(owned_p);
        cx_paths.deinit(allocator);
    }
    var owned_manifest_path: ?[]u8 = null;
    defer if (owned_manifest_path) |mp_buf| allocator.free(mp_buf);

    if (exec_info.positional_args.len == 0) {
        if (try discoverNearestManifestUpward(allocator, io)) |anc_toml| {
            owned_manifest_path = anc_toml;
            _ = try collectDirectoryCxPaths(allocator, io, std.fs.path.dirname(anc_toml) orelse ".", &cx_paths);
        } else {
            _ = try collectDirectoryCxPaths(allocator, io, ".", &cx_paths);
            if (cx_paths.items.len == 0) {
                try emitMissingCliArgDiagnostic(
                    sink,
                    "no `corex.toml` manifest or `.cx` source files found in current directory",
                    "help: pass a `.cx` file, `corex.toml` manifest, or directory to `corex upgrade`",
                );
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    source_map,
                    interner,
                    diag_renderer,
                    stderr_writer,
                    sink,
                    max_errors_limit,
                );
                return 1;
            }
        }
    } else {
        for (exec_info.positional_args) |raw_arg| {
            if (std.mem.endsWith(u8, raw_arg, ".toml")) {
                if (std.Io.Dir.cwd().openFile(io, raw_arg, .{ .mode = .read_only })) |opened_f| {
                    opened_f.close(io);
                    if (owned_manifest_path) |prev_mp| allocator.free(prev_mp);
                    owned_manifest_path = try allocator.dupe(u8, raw_arg);
                } else |_| {
                    _ = try loadSourceFileIntoVfs(io, source_map, raw_arg, sink);
                }
            } else if (try collectDirectoryCxPaths(allocator, io, raw_arg, &cx_paths)) {
                if (owned_manifest_path == null) {
                    const cand_toml = try std.fs.path.join(allocator, &.{ raw_arg, "corex.toml" });
                    if (std.Io.Dir.cwd().openFile(io, cand_toml, .{ .mode = .read_only })) |opened_t| {
                        opened_t.close(io);
                        owned_manifest_path = cand_toml;
                    } else |_| {
                        allocator.free(cand_toml);
                    }
                }
            } else if (std.mem.endsWith(u8, raw_arg, ".cx")) {
                if (std.Io.Dir.cwd().openFile(io, raw_arg, .{ .mode = .read_only })) |opened_cx| {
                    opened_cx.close(io);
                    const duped_cx = try allocator.dupe(u8, raw_arg);
                    errdefer allocator.free(duped_cx);
                    try cx_paths.append(allocator, duped_cx);
                } else |_| {
                    _ = try loadSourceFileIntoVfs(io, source_map, raw_arg, sink);
                }
            } else {
                try sink.emit(.{
                    .code = .e0001_unknown_cli_flag,
                    .severity = .err,
                    .message = try std.fmt.allocPrint(
                        sink.arena.asAllocator(),
                        "unsupported input `{s}` for `corex upgrade`; expected `.cx`, `corex.toml`, or directory",
                        .{raw_arg},
                    ),
                });
            }
        }
        if (sink.hasErrors()) {
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        }
    }

    if (collector_opt) |collector| {
        const ws_dir: ?[]const u8 = if (owned_manifest_path) |mp_str|
            (std.fs.path.dirname(mp_str) orelse ".")
        else
            null;
        var owned_upg_pkg_name: ?[]u8 = null;
        defer if (owned_upg_pkg_name) |pkg_buf| allocator.free(pkg_buf);
        if (owned_manifest_path) |mp_str| {
            if (std.Io.Dir.cwd().readFileAlloc(
                io,
                mp_str,
                allocator,
                .limited(pkg_manifest.MAX_TOML_BYTES),
            )) |raw_toml| {
                defer allocator.free(raw_toml);
                const cfg_env = pkg_manifest.CfgEnv.fromTargetSpec(
                    exec_info.target_spec orelse codegen_abi.TargetSpec.host(),
                    true,
                );
                if (upgrade_engine.upgradeManifestToml(
                    allocator,
                    raw_toml,
                    mem.FileId.fromInt(1),
                    &cfg_env,
                    .{},
                )) |upg_toml_val| {
                    var upg_toml = upg_toml_val;
                    defer upg_toml.deinit(allocator);
                    var meta_arena = mem.BumpArena.init(allocator);
                    defer meta_arena.deinit();
                    var meta_interner = try mem.StringInterner.init(allocator);
                    defer meta_interner.deinit();
                    if (pkg_manifest.parseManifest(
                        allocator,
                        &meta_arena,
                        &meta_interner,
                        mem.FileId.fromInt(1),
                        upg_toml.upgraded_toml,
                        &cfg_env,
                        null,
                    )) |parsed_meta_val| {
                        var parsed_meta = parsed_meta_val;
                        defer parsed_meta.doc.deinit(allocator);
                        if (parsed_meta.manifest.package) |pkg_meta| {
                            if (!pkg_meta.name_kebab.isNone()) {
                                const name_str = meta_interner.get(pkg_meta.name_kebab);
                                if (name_str.len > 0) {
                                    owned_upg_pkg_name = try allocator.dupe(u8, name_str);
                                }
                            }
                        }
                    } else |_| {}
                } else |_| {}
            } else |_| {}
        }
        try collector.setMetadata(owned_upg_pkg_name, ws_dir, null);
    }

    var upgraded_reports: std.ArrayListUnmanaged(upgrade_engine.UpgradedFileReport) = .empty;
    defer {
        for (upgraded_reports.items) |*rep_item| rep_item.deinit(allocator);
        upgraded_reports.deinit(allocator);
    }

    var env_cfg = try resolveToolchainEnvConfig(allocator, environ_map);
    defer env_cfg.deinit(allocator);

    const upg_options: upgrade_engine.UpgradeOptions = .{
        .rule_mask = rule_mask,
        .has_explicit_rule_filter = has_explicit_rule_filter,
        .is_check_only = exec_info.is_check_only,
        .is_internal_core = exec_info.is_internal_core,
        .has_accept_caps = exec_info.has_accept_caps,
        .accept_caps_filter_bits = accept_caps_bits,
        .target_spec = exec_info.target_spec,
        .comptime_step_limit = exec_info.comptime_step_limit,
        .io = io,
        .corex_home_dir = env_cfg.corex_home_dir,
        .environ_map = environ_map,
        .suppress_human_output = collector_opt != null,
        .upgraded_reports_out = if (collector_opt != null) &upgraded_reports else null,
    };

    var cx_const_slices = try allocator.alloc([]const u8, cx_paths.items.len);
    defer allocator.free(cx_const_slices);
    for (cx_paths.items, 0..) |item_p, i| cx_const_slices[i] = item_p;

    // [4] Evaluate `--accept-caps` against `corex.toml` + `corex.lock` when a manifest is present:
    if (exec_info.has_accept_caps) {
        if (owned_manifest_path) |toml_path| {
            const active_target = exec_info.target_spec orelse codegen_abi.TargetSpec.host();
            var observed_caps: std.ArrayListUnmanaged(upgrade_engine.PackageObservedCaps) = .empty;
            defer observed_caps.deinit(allocator);
            var owned_pkg_names: std.ArrayListUnmanaged([]u8) = .empty;
            defer {
                for (owned_pkg_names.items) |nm| allocator.free(nm);
                owned_pkg_names.deinit(allocator);
            }
            try collectWorkspaceObservedPackageCaps(
                allocator,
                io,
                environ_map,
                toml_path,
                active_target,
                &observed_caps,
                &owned_pkg_names,
            );

            if (observed_caps.items.len > 0) {
                const raw_toml = std.Io.Dir.cwd().readFileAlloc(
                    io,
                    toml_path,
                    allocator,
                    .limited(pkg_manifest.MAX_TOML_BYTES),
                ) catch |read_err| switch (read_err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.StreamTooLong => {
                        try sink.emit(.{
                            .code = .e0005_source_file_size_exceeded,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "manifest file `{s}` exceeds the maximum size limit",
                                .{toml_path},
                            ),
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    },
                    else => {
                        try sink.emit(.{
                            .code = .e0004_source_file_io_error,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "failed to read manifest file `{s}`",
                                .{toml_path},
                            ),
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    },
                };
                defer allocator.free(raw_toml);
                const cfg_env = pkg_manifest.CfgEnv.fromTargetSpec(active_target, true);
                var pre_upg_toml = try upgrade_engine.upgradeManifestToml(
                    allocator,
                    raw_toml,
                    mem.FileId.fromInt(1),
                    &cfg_env,
                    upg_options,
                );
                defer pre_upg_toml.deinit(allocator);

                const lock_path = try std.fs.path.join(
                    allocator,
                    &.{ std.fs.path.dirname(toml_path) orelse ".", "corex.lock" },
                );
                defer allocator.free(lock_path);
                const lock_bytes_opt: ?[]u8 = std.Io.Dir.cwd().readFileAlloc(
                    io,
                    lock_path,
                    allocator,
                    .limited(pkg_manifest.MAX_TOML_BYTES),
                ) catch |lock_err| switch (lock_err) {
                    error.FileNotFound => null,
                    error.OutOfMemory => return error.OutOfMemory,
                    error.StreamTooLong => {
                        try sink.emit(.{
                            .code = .e0005_source_file_size_exceeded,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "lockfile `{s}` exceeds the maximum size limit",
                                .{lock_path},
                            ),
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    },
                    else => {
                        try sink.emit(.{
                            .code = .e0004_source_file_io_error,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "failed to read lockfile `{s}`",
                                .{lock_path},
                            ),
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    },
                };
                defer if (lock_bytes_opt) |lb| allocator.free(lb);

                var accept_outcome = try upgrade_engine.evaluateAndApplyAcceptCaps(
                    allocator,
                    mem.FileId.fromInt(1),
                    pre_upg_toml.upgraded_toml,
                    mem.FileId.fromInt(2),
                    lock_bytes_opt,
                    observed_caps.items,
                    &cfg_env,
                    accept_caps_bits,
                );
                defer accept_outcome.deinit(allocator);

                if (accept_outcome.has_denied_cap_violation or accept_outcome.unaccepted_escalation_bits != 0) {
                    if (collector_opt != null) {
                        const eff_viol_bits = if (accept_outcome.violating_cap_bits != 0)
                            accept_outcome.violating_cap_bits
                        else
                            accept_outcome.unaccepted_escalation_bits;
                        const cap_names_str = try upgrade_engine.formatCapabilityMaskList(allocator, eff_viol_bits);
                        defer allocator.free(cap_names_str);

                        const viol_span = if (accept_outcome.is_lockfile_violation and lock_bytes_opt != null)
                            try resolveManifestOrLockPackageSpan(
                                source_map,
                                lock_path,
                                lock_bytes_opt.?,
                                accept_outcome.offending_package,
                            )
                        else
                            try resolveManifestOrLockPackageSpan(
                                source_map,
                                toml_path,
                                raw_toml,
                                accept_outcome.offending_package,
                            );

                        try sink.emit(.{
                            .code = .e0324_package_capability_violation,
                            .severity = .err,
                            .primary_span = viol_span,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "package `{s}` exceeds authorized capability policy during `corex upgrade --accept-caps`",
                                .{accept_outcome.offending_package},
                            ),
                            .witness = .{
                                .contract_or_pkg = accept_outcome.offending_package,
                                .violating_effect_or_budget = if (cap_names_str.len > 0) cap_names_str else "capability",
                                .hops = &.{},
                            },
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    }
                    return try upgrade_engine.renderCapabilityEscalationError(
                        allocator,
                        stderr_writer,
                        stderr_style,
                        &accept_outcome,
                    );
                }

                var extra_pending: std.ArrayListUnmanaged(upgrade_engine.PendingUpgradeItem) = .empty;
                defer extra_pending.deinit(allocator);
                if (exec_info.is_check_only) {
                    if (pre_upg_toml.is_changed or accept_outcome.is_toml_changed) {
                        try extra_pending.append(allocator, .{ .kind = .manifest_toml, .path = toml_path });
                    }
                    if (accept_outcome.is_lock_changed) {
                        try extra_pending.append(allocator, .{ .kind = .lockfile, .path = lock_path });
                    }
                }
                var path_upg_options = upg_options;
                path_upg_options.extra_pending_items = extra_pending.items;

                const upg_code = upgrade_engine.executeUpgradePaths(
                    allocator,
                    io,
                    cx_const_slices,
                    toml_path,
                    path_upg_options,
                    stdout_style,
                    stderr_style,
                    stdout_writer,
                    stderr_writer,
                ) catch |upg_err| switch (upg_err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.WriteFailed => return error.WriteFailed,
                    error.StreamTooLong, error.FileTooLarge => {
                        try sink.emit(.{
                            .code = .e0005_source_file_size_exceeded,
                            .severity = .err,
                            .message = "input file exceeds the maximum size limit during `corex upgrade`",
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    },
                    else => {
                        try sink.emit(.{
                            .code = .e0004_source_file_io_error,
                            .severity = .err,
                            .message = "failed to read or write workspace files during `corex upgrade`",
                        });
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            diag_renderer,
                            stderr_writer,
                            sink,
                            max_errors_limit,
                        );
                        return 1;
                    },
                };
                if (upg_code != 0 or exec_info.is_check_only) {
                    if (exec_info.is_check_only) {
                        try flushPendingUpgradeReportsToCollector(
                            allocator,
                            collector_opt,
                            source_map,
                            interner,
                            upgraded_reports.items,
                        );
                    } else {
                        try flushUpgradedReportsToCollector(collector_opt, upgraded_reports.items);
                    }
                    return upg_code;
                }

                if (!exec_info.is_check_only) {
                    if (accept_outcome.is_toml_changed) {
                        codegen_abi.writeArtifactAtomic(
                            io,
                            allocator,
                            toml_path,
                            accept_outcome.updated_toml,
                        ) catch |write_err| switch (write_err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            else => {
                                try sink.emit(.{
                                    .code = .e0004_source_file_io_error,
                                    .severity = .err,
                                    .message = try std.fmt.allocPrint(
                                        sink.arena.asAllocator(),
                                        "failed to write manifest file `{s}`",
                                        .{toml_path},
                                    ),
                                });
                                try flushOuterCliSink(
                                    allocator,
                                    collector_opt,
                                    source_map,
                                    interner,
                                    diag_renderer,
                                    stderr_writer,
                                    sink,
                                    max_errors_limit,
                                );
                                return 1;
                            },
                        };
                    }
                    if (accept_outcome.is_lock_changed) {
                        if (accept_outcome.updated_lock) |new_lock| {
                            codegen_abi.writeArtifactAtomic(
                                io,
                                allocator,
                                lock_path,
                                new_lock,
                            ) catch |write_err| switch (write_err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => {
                                    try sink.emit(.{
                                        .code = .e0004_source_file_io_error,
                                        .severity = .err,
                                        .message = try std.fmt.allocPrint(
                                            sink.arena.asAllocator(),
                                            "failed to write lockfile `{s}`",
                                            .{lock_path},
                                        ),
                                    });
                                    try flushOuterCliSink(
                                        allocator,
                                        collector_opt,
                                        source_map,
                                        interner,
                                        diag_renderer,
                                        stderr_writer,
                                        sink,
                                        max_errors_limit,
                                    );
                                    return 1;
                                },
                            };
                        }
                    }
                }
                try flushUpgradedReportsToCollector(collector_opt, upgraded_reports.items);
                return 0;
            }
        }
    }

    const final_upg_code = upgrade_engine.executeUpgradePaths(
        allocator,
        io,
        cx_const_slices,
        owned_manifest_path,
        upg_options,
        stdout_style,
        stderr_style,
        stdout_writer,
        stderr_writer,
    ) catch |upg_err| switch (upg_err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.WriteFailed => return error.WriteFailed,
        error.StreamTooLong, error.FileTooLarge => {
            try sink.emit(.{
                .code = .e0005_source_file_size_exceeded,
                .severity = .err,
                .message = "input file exceeds the maximum size limit during `corex upgrade`",
            });
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        },
        else => {
            try sink.emit(.{
                .code = .e0004_source_file_io_error,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    sink.arena.asAllocator(),
                    "failed to read or write workspace files during `corex upgrade` ({s})",
                    .{@errorName(upg_err)},
                ),
            });
            try flushOuterCliSink(
                allocator,
                collector_opt,
                source_map,
                interner,
                diag_renderer,
                stderr_writer,
                sink,
                max_errors_limit,
            );
            return 1;
        },
    };
    if (exec_info.is_check_only) {
        try flushPendingUpgradeReportsToCollector(
            allocator,
            collector_opt,
            source_map,
            interner,
            upgraded_reports.items,
        );
    } else {
        try flushUpgradedReportsToCollector(collector_opt, upgraded_reports.items);
    }
    return final_upg_code;
}

/// Parses a comma-separated `--disable=<r1,r2>` or `--only=<r1,r2>` rule list into `filter_io` (`E0019` on error).
fn parseCliLintSelectorCsv(
    arena_alloc: std.mem.Allocator,
    flag_name: []const u8,
    raw_csv: []const u8,
    is_only_mode: bool,
    filter_io: *lint_filter.CliLintFilter,
    sink: *DiagnosticSink,
) !void {
    var seg_iter = std.mem.splitScalar(u8, raw_csv, ',');
    while (seg_iter.next()) |raw_seg| {
        const seg = std.mem.trim(u8, raw_seg, " \t");
        if (seg.len == 0) {
            try sink.emit(.{
                .code = .e0019_invalid_lint_rule_or_glob,
                .severity = .err,
                .message = try std.fmt.allocPrint(
                    arena_alloc,
                    "empty lint rule selector in `{s}`",
                    .{flag_name},
                ),
            });
            continue;
        }
        switch (diag.lookupLintRuleBySelector(seg)) {
            .rule => |rule_id| {
                if (is_only_mode) {
                    filter_io.has_only = true;
                    filter_io.only_mask |= rule_id.bit();
                } else {
                    filter_io.disable_mask |= rule_id.bit();
                }
            },
            .forbidden_category_or_wildcard => {
                try sink.emit(.{
                    .code = .e0019_invalid_lint_rule_or_glob,
                    .severity = .err,
                    .message = try std.fmt.allocPrint(
                        arena_alloc,
                        "category or wildcard selector `{s}` is forbidden in `{s}`; list explicit rule slugs or `W0xxx` codes",
                        .{ seg, flag_name },
                    ),
                });
            },
            .non_suppressible_error_code => {
                try sink.emit(.{
                    .code = .e0019_invalid_lint_rule_or_glob,
                    .severity = .err,
                    .message = try std.fmt.allocPrint(
                        arena_alloc,
                        "compiler error `{s}` cannot be filtered or disabled via `{s}`",
                        .{ seg, flag_name },
                    ),
                });
            },
            .non_suppressible_subsystem_warning => {
                try sink.emit(.{
                    .code = .e0019_invalid_lint_rule_or_glob,
                    .severity = .err,
                    .message = try std.fmt.allocPrint(
                        arena_alloc,
                        "non-lint subsystem warning `{s}` cannot be filtered via `{s}`",
                        .{ seg, flag_name },
                    ),
                });
            },
            .unknown => {
                const notes_slice: []const []const u8 = if (diag.suggestClosestLintRule(seg)) |closest| blk: {
                    const help_arr = try arena_alloc.alloc([]const u8, 1);
                    help_arr[0] = try std.fmt.allocPrint(arena_alloc, "help: did you mean `{s}`?", .{closest});
                    break :blk help_arr;
                } else &.{};
                try sink.emit(.{
                    .code = .e0019_invalid_lint_rule_or_glob,
                    .severity = .err,
                    .message = try std.fmt.allocPrint(
                        arena_alloc,
                        "unknown lint rule `{s}` in `{s}`",
                        .{ seg, flag_name },
                    ),
                    .notes = notes_slice,
                });
            },
        }
    }
}

/// Computes `file_path` relative to `base_dir` with `/` separators into `scratch_buf`.
fn computePosixRelativePath(file_path: []const u8, base_dir: []const u8, scratch_buf: *[1024]u8) []const u8 {
    const copy_len = @min(file_path.len, scratch_buf.len);
    for (file_path[0..copy_len], 0..) |ch_b, i| {
        scratch_buf[i] = if (ch_b == '\\') '/' else ch_b;
    }
    var view: []const u8 = scratch_buf[0..copy_len];
    if (base_dir.len > 0 and !std.mem.eql(u8, base_dir, ".") and base_dir.len < 512) {
        var root_buf: [512]u8 = undefined;
        for (base_dir, 0..) |ch_b, i| {
            root_buf[i] = if (ch_b == '\\') '/' else ch_b;
        }
        const root_trim = std.mem.trimEnd(u8, root_buf[0..base_dir.len], "/");
        if (view.len > root_trim.len + 1 and view[root_trim.len] == '/' and
            std.ascii.eqlIgnoreCase(view[0..root_trim.len], root_trim))
        {
            view = view[root_trim.len + 1 ..];
        }
    }
    if (std.mem.startsWith(u8, view, "./")) view = view[2..];
    return view;
}

/// Flushes any newly appended outer CLI diagnostics into `collector_opt`, finalizes machine output, and returns `exit_code`.
fn finishWithExit(
    collector_opt: ?*MachineOutputCollector,
    io: std.Io,
    outer_sink: *const DiagnosticSink,
    source_map: *vfs.VfsSourceMap,
    interner: *const mem.StringInterner,
    exit_code: u8,
) !u8 {
    if (collector_opt) |collector| {
        try collector.emitOuterSinkIncremental(outer_sink, source_map, interner);
        try collector.finish(io, exit_code != 0);
    }
    return exit_code;
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Validates and normalizes a `--fuzz-input=<hex>` argument (`<= 64 KiB`) to lowercase hexadecimal.
pub fn parseAndNormalizeFuzzInputHex(arena_alloc: std.mem.Allocator, raw_input: []const u8) !FuzzInputHexResult {
    var trimmed = std.mem.trim(u8, raw_input, " \t\r\n");
    if (std.mem.startsWith(u8, trimmed, "0x") or std.mem.startsWith(u8, trimmed, "0X")) {
        trimmed = trimmed[2..];
    }
    if (trimmed.len > MAX_FUZZ_REPLAY_HEX_CHARS) return .exceeds_max_bytes;
    if ((trimmed.len % 2) != 0) return .invalid_hex;
    const normalized = try arena_alloc.alloc(u8, trimmed.len);
    for (trimmed, 0..) |ch_byte, idx| {
        if (!std.ascii.isHex(ch_byte)) return .invalid_hex;
        normalized[idx] = std.ascii.toLower(ch_byte);
    }
    return .{ .ok = normalized };
}

/// Executes synthesized `corex test` / `corex bench` runner generation against a pre-mounted `CompilerDb` (`STD-04`).
pub fn runSuiteOnMountedDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    source_map: *vfs.VfsSourceMap,
    db: *query_db.CompilerDb,
    exec_info: ExecuteSubcommandAction,
    target_fids: []const mem.FileId,
    primary_stem: []const u8,
    workspace_root: []const u8,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
) !u8 {
    const eff_limit = diag.resolveEffectiveMaxErrors(exec_info.max_errors_cli, exec_info.diag_format);
    db.setMaxErrors(eff_limit);
    var sink = DiagnosticSink.initWithLimit(allocator, eff_limit);
    defer sink.deinit();
    const diag_renderer = DiagnosticRenderer.init(source_map, &db.interner, StyleConfig.MONOCHROME);
    var collector_inst: ?MachineOutputCollector = if (exec_info.diag_format.isMachineFormat())
        MachineOutputCollector.init(
            allocator,
            io,
            exec_info.diag_format,
            exec_info.subcommand.asName(),
            stdout_writer,
            source_map,
            &db.interner,
            eff_limit,
            exec_info.sim_seed,
        )
    else
        null;
    defer if (collector_inst) |*col_ptr| col_ptr.deinit();

    const suite_rc = try executeCxTestOrBenchSuite(
        allocator,
        io,
        environ_map,
        source_map,
        db,
        &sink,
        exec_info,
        target_fids,
        target_fids,
        primary_stem,
        workspace_root,
        &.{},
        false,
        diag_renderer,
        StyleConfig.MONOCHROME,
        stdout_writer,
        stderr_writer,
        if (collector_inst != null) &collector_inst.? else null,
        eff_limit,
    );
    if (collector_inst) |*col_ptr| {
        try col_ptr.emitOuterSinkIncremental(&sink, source_map, &db.interner);
        try col_ptr.finish(io, suite_rc != 0);
    }
    return suite_rc;
}

/// Resolves `COREX_HOME` and `COREX_HERMETIC=1` from `environ_map` (`DR-11` §3.5).
pub fn resolveToolchainEnvConfig(
    allocator: std.mem.Allocator,
    environ_map: ?*const std.process.Environ.Map,
) !ToolchainEnvConfig {
    const home_dir = try pkg_cache.resolveCorexHome(allocator, environ_map);
    var is_hermetic = false;
    if (environ_map) |env_m| {
        if (env_m.get("COREX_HERMETIC")) |raw_hermetic| {
            const trimmed = std.mem.trim(u8, raw_hermetic, " \t\r\n");
            is_hermetic = std.mem.eql(u8, trimmed, "1") or std.ascii.eqlIgnoreCase(trimmed, "true");
        }
    }
    return .{
        .corex_home_dir = home_dir,
        .is_hermetic = is_hermetic,
    };
}

/// Computes bounded Wagner–Fischer Levenshtein edit distance using a fixed stack buffer (zero heap allocations).
pub fn computeLevenshteinDistance(input_text: []const u8, candidate_text: []const u8) usize {
    if (input_text.len > 63 or candidate_text.len > 63) {
        return std.math.maxInt(usize);
    }
    if (std.mem.eql(u8, input_text, candidate_text)) return 0;
    if (input_text.len == 0) return candidate_text.len;
    if (candidate_text.len == 0) return input_text.len;

    var row_buffer: [64]usize = undefined;
    var j: usize = 0;
    while (j <= candidate_text.len) : (j += 1) {
        row_buffer[j] = j;
    }

    for (input_text, 0..) |input_byte, i| {
        var prev_diagonal = row_buffer[0];
        row_buffer[0] = i + 1;
        for (candidate_text, 0..) |cand_byte, col_idx| {
            const old_upper = row_buffer[col_idx + 1];
            row_buffer[col_idx + 1] = @min(
                @min(row_buffer[col_idx] + 1, old_upper + 1),
                prev_diagonal + @as(usize, if (input_byte == cand_byte) 0 else 1),
            );
            prev_diagonal = old_upper;
        }
    }
    return row_buffer[candidate_text.len];
}

/// Returns the closest subcommand name in `SUBCOMMANDS` within edit distance `<= 2`, or `null`.
pub fn suggestSubcommand(unknown_subcommand: []const u8) ?[]const u8 {
    var best_match: ?[]const u8 = null;
    var best_distance: usize = MAX_EDIT_DISTANCE + 1;
    for (SUBCOMMANDS) |descriptor| {
        const dist = computeLevenshteinDistance(unknown_subcommand, descriptor.name);
        if (dist < best_distance) {
            best_distance = dist;
            best_match = descriptor.name;
        }
    }
    return best_match;
}

/// Returns the closest global flag in `GLOBAL_FLAGS` within edit distance `<= 2`, or `null`.
pub fn suggestGlobalFlag(unknown_flag: []const u8) ?[]const u8 {
    return suggestFlagForSubcommand(unknown_flag, null);
}

/// Returns `true` if `subcommand` accepts `COMPILE_FLAGS` (`bench`, `build`, `run`, `check`, `test`).
pub inline fn isCompileSubcommand(subcommand: SubcommandId) bool {
    return switch (subcommand) {
        .bench, .build, .run, .check, .@"test" => true,
        else => false,
    };
}

/// Returns the closest global or subcommand-specific flag within edit distance `<= 2`, or `null`.
pub fn suggestFlagForSubcommand(unknown_flag: []const u8, subcommand: ?SubcommandId) ?[]const u8 {
    const flag_name = if (std.mem.indexOfScalar(u8, unknown_flag, '=')) |eq_idx|
        unknown_flag[0..eq_idx]
    else
        unknown_flag;
    const is_long_input = std.mem.startsWith(u8, flag_name, "--");

    var best_match: ?[]const u8 = null;
    var best_distance: usize = MAX_EDIT_DISTANCE + 1;
    for (GLOBAL_FLAGS) |descriptor| {
        const long_dist = computeLevenshteinDistance(flag_name, descriptor.long_flag);
        if (long_dist < best_distance) {
            best_distance = long_dist;
            best_match = descriptor.long_flag;
        }
        if (descriptor.short_flag) |short_str| {
            const short_dist = computeLevenshteinDistance(flag_name, short_str);
            if (short_dist < best_distance) {
                best_distance = short_dist;
                best_match = short_str;
            }
        }
    }
    if (subcommand == .fmt) {
        for (FMT_FLAGS) |fmt_desc| {
            const fmt_dist = computeLevenshteinDistance(flag_name, fmt_desc.long_flag);
            if (fmt_dist < best_distance) {
                best_distance = fmt_dist;
                best_match = fmt_desc.long_flag;
            }
        }
    } else if (subcommand == .doc) {
        for (DOC_FLAGS) |doc_desc| {
            const doc_dist = computeLevenshteinDistance(flag_name, doc_desc.long_flag);
            if (doc_dist < best_distance) {
                best_distance = doc_dist;
                best_match = doc_desc.long_flag;
            }
            if (!is_long_input) {
                if (doc_desc.short_flag) |short_str| {
                    const short_dist = computeLevenshteinDistance(flag_name, short_str);
                    if (short_dist < best_distance) {
                        best_distance = short_dist;
                        best_match = short_str;
                    }
                }
            }
        }
    } else if (subcommand == .init) {
        for (INIT_FLAGS) |init_desc| {
            const init_dist = computeLevenshteinDistance(flag_name, init_desc.long_flag);
            if (init_dist < best_distance) {
                best_distance = init_dist;
                best_match = init_desc.long_flag;
            }
        }
    } else if (subcommand == .upgrade) {
        for (UPGRADE_FLAGS) |upg_desc| {
            const upg_dist = computeLevenshteinDistance(flag_name, upg_desc.long_flag);
            if (upg_dist < best_distance) {
                best_distance = upg_dist;
                best_match = upg_desc.long_flag;
            }
        }
    } else if (subcommand == .lsp) {
        for (LSP_FLAGS) |lsp_desc| {
            const lsp_dist = computeLevenshteinDistance(flag_name, lsp_desc.long_flag);
            if (lsp_dist < best_distance) {
                best_distance = lsp_dist;
                best_match = lsp_desc.long_flag;
            }
        }
    } else if (subcommand == .translate_c) {
        for (TRANSLATE_C_FLAGS) |tc_desc| {
            const tc_dist = computeLevenshteinDistance(flag_name, tc_desc.long_flag);
            if (tc_dist < best_distance) {
                best_distance = tc_dist;
                best_match = tc_desc.long_flag;
            }
            if (!is_long_input) {
                if (tc_desc.short_flag) |short_str| {
                    const short_dist = computeLevenshteinDistance(flag_name, short_str);
                    if (short_dist < best_distance) {
                        best_distance = short_dist;
                        best_match = short_str;
                    }
                }
            }
        }
    } else if (subcommand) |sub_id| {
        if (sub_id == .build) {
            for (BUILD_FLAGS) |bld_desc| {
                const bld_dist = computeLevenshteinDistance(flag_name, bld_desc.long_flag);
                if (bld_dist < best_distance) {
                    best_distance = bld_dist;
                    best_match = bld_desc.long_flag;
                }
            }
        } else if (sub_id == .check) {
            for (CHECK_FLAGS) |chk_desc| {
                const chk_dist = computeLevenshteinDistance(flag_name, chk_desc.long_flag);
                if (chk_dist < best_distance) {
                    best_distance = chk_dist;
                    best_match = chk_desc.long_flag;
                }
            }
        } else if (sub_id == .@"test") {
            for (TEST_FLAGS) |tst_desc| {
                const tst_dist = computeLevenshteinDistance(flag_name, tst_desc.long_flag);
                if (tst_dist < best_distance) {
                    best_distance = tst_dist;
                    best_match = tst_desc.long_flag;
                }
                if (!is_long_input) {
                    if (tst_desc.short_flag) |short_str| {
                        const short_dist = computeLevenshteinDistance(flag_name, short_str);
                        if (short_dist < best_distance) {
                            best_distance = short_dist;
                            best_match = short_str;
                        }
                    }
                }
            }
        } else if (sub_id == .bench) {
            for (BENCH_FLAGS) |bench_desc| {
                const bench_dist = computeLevenshteinDistance(flag_name, bench_desc.long_flag);
                if (bench_dist < best_distance) {
                    best_distance = bench_dist;
                    best_match = bench_desc.long_flag;
                }
                if (!is_long_input) {
                    if (bench_desc.short_flag) |short_str| {
                        const short_dist = computeLevenshteinDistance(flag_name, short_str);
                        if (short_dist < best_distance) {
                            best_distance = short_dist;
                            best_match = short_str;
                        }
                    }
                }
            }
        }
        if (isCompileSubcommand(sub_id)) {
            for (COMPILE_FLAGS) |comp_desc| {
                const comp_dist = computeLevenshteinDistance(flag_name, comp_desc.long_flag);
                if (comp_dist < best_distance) {
                    best_distance = comp_dist;
                    best_match = comp_desc.long_flag;
                }
                if (!is_long_input) {
                    if (comp_desc.short_flag) |short_str| {
                        const short_dist = computeLevenshteinDistance(flag_name, short_str);
                        if (short_dist < best_distance) {
                            best_distance = short_dist;
                            best_match = short_str;
                        }
                    }
                }
            }
        }
    }
    return best_match;
}

/// Parses CLI arguments (excluding `argv[0]`), emitting `E0001`–`E0006`/`E0019`/`E0022` into `sink` on error.
pub fn parseArgs(raw_args: []const []const u8, sink: *DiagnosticSink) !ParsedCommand {
    // [0] Pre-scan subcommand, `--format`, and `--max-errors` in O(N) via `PRESCAN_VALUE_FLAG_MAP`:
    const prescan_first_pos = prescanFirstPositionalToken(raw_args);
    const prescan_sub: ?SubcommandId = if (prescan_first_pos) |first_tok| SubcommandId.fromName(first_tok) else null;
    const has_direct_script_target = if (prescan_first_pos) |first_tok|
        (prescan_sub == null and std.mem.endsWith(u8, first_tok, ".cx"))
    else
        false;

    var prescan_fmt: CliDiagFormat = .pretty;
    {
        const allows_machine_diag_fmt = if (prescan_sub) |sub_id|
            (sub_id == .build or sub_id == .check or sub_id == .@"test" or sub_id == .upgrade)
        else
            (prescan_first_pos == null);

        var prescan_max_err: ?u32 = null;
        var ps_idx: usize = 0;
        while (ps_idx < raw_args.len) : (ps_idx += 1) {
            const ps_tok = raw_args[ps_idx];
            if (std.mem.eql(u8, ps_tok, "--")) break;
            if (!std.mem.startsWith(u8, ps_tok, "-")) continue;

            if (std.mem.startsWith(u8, ps_tok, "--format=")) {
                const raw_fval = ps_tok["--format=".len..];
                if (prescan_sub == .doc) {
                    if (std.mem.eql(u8, raw_fval, "json")) {
                        prescan_fmt = .json;
                    } else if (doc_engine.DocOutputFormat.parse(raw_fval) != null) {
                        prescan_fmt = .pretty;
                    }
                } else if (allows_machine_diag_fmt) {
                    if (CliDiagFormat.parse(raw_fval)) |valid_fmt| {
                        prescan_fmt = valid_fmt;
                    }
                }
            } else if (std.mem.eql(u8, ps_tok, "--format")) {
                if (ps_idx + 1 < raw_args.len and !std.mem.startsWith(u8, raw_args[ps_idx + 1], "-")) {
                    ps_idx += 1;
                    const raw_fval = raw_args[ps_idx];
                    if (prescan_sub == .doc) {
                        if (std.mem.eql(u8, raw_fval, "json")) {
                            prescan_fmt = .json;
                        } else if (doc_engine.DocOutputFormat.parse(raw_fval) != null) {
                            prescan_fmt = .pretty;
                        }
                    } else if (allows_machine_diag_fmt) {
                        if (CliDiagFormat.parse(raw_fval)) |valid_fmt| {
                            prescan_fmt = valid_fmt;
                        }
                    }
                }
            } else if (std.mem.startsWith(u8, ps_tok, "--max-errors=")) {
                if (parseBoundedU64Flag(ps_tok["--max-errors=".len..], 0, 1_000_000)) |valid_lim| {
                    prescan_max_err = @intCast(valid_lim);
                }
            } else if (std.mem.eql(u8, ps_tok, "--max-errors")) {
                if (ps_idx + 1 < raw_args.len and !isFormatFlagToken(raw_args[ps_idx + 1])) {
                    ps_idx += 1;
                    if (parseBoundedU64Flag(raw_args[ps_idx], 0, 1_000_000)) |valid_lim| {
                        prescan_max_err = @intCast(valid_lim);
                    }
                }
            }
        }
        sink.max_errors = diag.resolveEffectiveMaxErrors(prescan_max_err, prescan_fmt);
    }

    const arena_alloc = sink.arena.asAllocator();
    var color_mode: ColorMode = .auto;
    var has_help_flag = false;
    var has_version_flag = false;
    var is_check_only = false;
    var is_fix_mode = false;
    var comptime_step_limit: u64 = DEFAULT_COMPTIME_STEP_LIMIT;
    var has_seen_dev = false;
    var has_seen_release = false;
    var is_sast_strict = false;
    var is_diff_backends = false;
    var is_emit_c = false;
    var is_emit_llvm = false;
    var is_emit_obj = false;
    var is_fuzz_enabled = false;
    var is_internal_core = false;
    var output_format: OutputFormat = .llvm;
    var link_mode: codegen_abi.LinkMode = .auto;
    var c_defines_list: std.ArrayListUnmanaged(c_frontend.MacroDefine) = .empty;
    var include_dirs_list: std.ArrayListUnmanaged([]const u8) = .empty;
    var extra_libs_list: std.ArrayListUnmanaged([]const u8) = .empty;
    var lib_dirs_list: std.ArrayListUnmanaged([]const u8) = .empty;
    var output_path: ?[]const u8 = null;
    var target_spec: ?codegen_abi.TargetSpec = null;
    var features_list: std.ArrayListUnmanaged([]const u8) = .empty;
    var manifest_path: ?[]const u8 = null;
    var is_locked = false;
    var is_offline = false;
    var is_frozen = false;
    var has_no_default_features = false;
    var is_verifying_checksums = false;
    var is_check_caps = false;
    var is_deny_warnings = false;
    var is_explain_caps = false;
    var explain_caps_pkg: ?[]const u8 = null;
    var explain_caps_cap: ?[]const u8 = null;
    var allow_unsafe_fixes = false;
    var has_unsafe_fixes_flag = false;
    var cli_lint_filter = lint_filter.CliLintFilter{};
    var is_upgrade_list = false;
    var upgrade_explain_rule: ?[]const u8 = null;
    var upgrade_rule_csv: ?[]const u8 = null;
    var has_accept_caps = false;
    var accept_caps_csv: ?[]const u8 = null;
    var is_lsp_stdio = true;
    var is_sim_mode = false;
    var sim_seed: ?u64 = null;
    var is_check_determinism = false;
    var is_sim_strict = false;
    var is_update_snapshots = false;
    var test_filter: ?[]const u8 = null;
    var test_jobs: ?u32 = null;
    var sim_seeds: ?u32 = null;
    var fuzz_max_len: ?usize = null;
    var fuzz_runs: ?u64 = null;
    var fuzz_time_ms: ?u64 = null;
    var fuzz_timeout_ms: ?u64 = null;
    var fuzz_shrink_time_ms: ?u64 = null;
    var bench_baseline: ?[]const u8 = null;
    var bench_filter: ?[]const u8 = null;
    var bench_format: BenchReportFormat = .table;
    var bench_measurement_ms: ?u64 = null;
    var bench_min_iters: ?u64 = null;
    var bench_sample_count: ?u32 = null;
    var bench_save_baseline: ?[]const u8 = null;
    var bench_warmup_ms: ?u64 = null;
    var is_bench_quick = false;
    var diag_format: CliDiagFormat = prescan_fmt;
    var pre_subcommand_format_flag: ?[]const u8 = null;
    var pre_subcommand_format_value: ?[]const u8 = null;
    var max_errors_cli: ?u32 = null;
    var explain_selector: ?[]const u8 = null;
    var has_fix_code_filter = false;
    var fix_code_bitset: std.StaticBitSet(256) = .empty;
    var fuzz_input_hex: ?[]const u8 = null;
    var raw_subcommand_args_list: std.ArrayListUnmanaged([]const u8) = .empty;
    var doc_has_query_arg = false;
    var selected_subcommand: ?SubcommandId = null;
    var positional_list: std.ArrayListUnmanaged([]const u8) = .empty;
    var is_after_double_dash = false;
    var is_direct_script_invocation = false;
    var pre_dash_count: ?usize = null;

    var arg_idx: usize = 0;
    while (arg_idx < raw_args.len) : (arg_idx += 1) {
        const arg_text = raw_args[arg_idx];
        if (!is_after_double_dash and std.mem.eql(u8, arg_text, "--")) {
            is_after_double_dash = true;
            pre_dash_count = positional_list.items.len;
            if (selected_subcommand == .doc or selected_subcommand == .init) {
                try raw_subcommand_args_list.append(arena_alloc, arg_text);
            }
            continue;
        }

        if (!is_after_double_dash and std.mem.startsWith(u8, arg_text, "-")) {
            const is_compile_sub = (selected_subcommand != null and isCompileSubcommand(selected_subcommand.?)) or
                (selected_subcommand == null and has_direct_script_target);
            const is_compile_or_translate = is_compile_sub or selected_subcommand == .translate_c;
            const supports_post_sub_diag_format = selected_subcommand == .build or selected_subcommand == .check or
                selected_subcommand == .@"test" or selected_subcommand == .upgrade;
            const supports_diag_explain = selected_subcommand == .build or selected_subcommand == .check or
                selected_subcommand == .@"test";
            const is_ofmt_spelling = std.mem.eql(u8, arg_text, "-ofmt") or
                std.mem.startsWith(u8, arg_text, "-ofmt=");
            var extracted_str: ?[]const u8 = null;

            if (std.mem.eql(u8, arg_text, "-h") or std.mem.eql(u8, arg_text, "--help")) {
                has_help_flag = true;
            } else if (std.mem.eql(u8, arg_text, "-V") or std.mem.eql(u8, arg_text, "--version")) {
                has_version_flag = true;
            } else if (selected_subcommand == .doc and !std.mem.startsWith(u8, arg_text, "--color")) {
                if (std.mem.eql(u8, arg_text, "--llm-guide")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                } else if (std.mem.eql(u8, arg_text, "--internal-core")) {
                    is_internal_core = true;
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                } else if (std.mem.eql(u8, arg_text, "--signatures")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_idx + 1 < raw_args.len and !std.mem.startsWith(u8, raw_args[arg_idx + 1], "-") and !doc_has_query_arg) {
                        arg_idx += 1;
                        doc_has_query_arg = true;
                        try raw_subcommand_args_list.append(arena_alloc, raw_args[arg_idx]);
                    }
                } else if (std.mem.startsWith(u8, arg_text, "--signatures=")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_text["--signatures=".len..].len > 0) doc_has_query_arg = true;
                } else if (std.mem.eql(u8, arg_text, "--search")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_idx + 1 >= raw_args.len or
                        raw_args[arg_idx + 1].len == 0 or
                        isFormatFlagToken(raw_args[arg_idx + 1]))
                    {
                        try emitMissingCliArgDiagnostic(
                            sink,
                            "`--search` requires a `<query>` argument",
                            "help: usage: `corex doc --search <query>`",
                        );
                    } else {
                        arg_idx += 1;
                        doc_has_query_arg = true;
                        try raw_subcommand_args_list.append(arena_alloc, raw_args[arg_idx]);
                    }
                } else if (std.mem.startsWith(u8, arg_text, "--search=")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_text["--search=".len..].len == 0) {
                        try emitMissingCliArgDiagnostic(
                            sink,
                            "`--search=` requires a non-empty `<query>` argument",
                            "help: usage: `corex doc --search=<query>`",
                        );
                    } else {
                        doc_has_query_arg = true;
                    }
                } else if (std.mem.eql(u8, arg_text, "--format")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_idx + 1 >= raw_args.len) {
                        try emitInvalidCliFormatDiagnostic(
                            sink,
                            "",
                            "`pretty`, `md`, or `json`",
                            "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                        );
                    } else {
                        arg_idx += 1;
                        const next_doc_fmt = raw_args[arg_idx];
                        try raw_subcommand_args_list.append(arena_alloc, next_doc_fmt);
                        if (doc_engine.DocOutputFormat.parse(next_doc_fmt)) |parsed_doc_fmt| {
                            diag_format = if (parsed_doc_fmt == .json) .json else .pretty;
                        } else {
                            try emitInvalidCliFormatDiagnostic(
                                sink,
                                next_doc_fmt,
                                "`pretty`, `md`, or `json`",
                                "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                            );
                        }
                    }
                } else if (std.mem.startsWith(u8, arg_text, "--format=")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    const raw_doc_fmt = arg_text["--format=".len..];
                    if (doc_engine.DocOutputFormat.parse(raw_doc_fmt)) |parsed_doc_fmt| {
                        diag_format = if (parsed_doc_fmt == .json) .json else .pretty;
                    } else {
                        try emitInvalidCliFormatDiagnostic(
                            sink,
                            raw_doc_fmt,
                            "`pretty`, `md`, or `json`",
                            "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                        );
                    }
                } else if (!is_ofmt_spelling and
                    !std.mem.eql(u8, arg_text, "-out") and
                    !std.mem.startsWith(u8, arg_text, "-out=") and
                    try tryExtractStringFlagValue(
                        raw_args,
                        &arg_idx,
                        "--out",
                        "-o",
                        "`--out` / `-o` requires a destination file `<path>`",
                        "help: pass `--out=<path>`, `-o=<path>`, or `-o <path>`",
                        sink,
                        &extracted_str,
                    ))
                {
                    if (extracted_str) |out_val| {
                        output_path = out_val;
                        try raw_subcommand_args_list.append(arena_alloc, "-o");
                        try raw_subcommand_args_list.append(arena_alloc, out_val);
                    }
                } else if (std.mem.eql(u8, arg_text, "--pkg")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_idx + 1 >= raw_args.len or
                        raw_args[arg_idx + 1].len == 0 or
                        isFormatFlagToken(raw_args[arg_idx + 1]))
                    {
                        try emitMissingCliArgDiagnostic(
                            sink,
                            "`--pkg` requires a dependency package `<name>`",
                            "help: pass `--pkg=<name>` or `--pkg <name>`",
                        );
                    } else {
                        arg_idx += 1;
                        try raw_subcommand_args_list.append(arena_alloc, raw_args[arg_idx]);
                    }
                } else if (std.mem.startsWith(u8, arg_text, "--pkg=")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                    if (arg_text["--pkg=".len..].len == 0) {
                        try emitMissingCliArgDiagnostic(
                            sink,
                            "`--pkg=` requires a non-empty dependency `<name>`",
                            "help: pass `--pkg=<name>`",
                        );
                    }
                } else {
                    try emitUnknownFlagDiagnostic(sink, arg_text, .doc);
                }
            } else if (selected_subcommand == .init and !std.mem.startsWith(u8, arg_text, "--color")) {
                if (std.mem.eql(u8, arg_text, "--agents")) {
                    try raw_subcommand_args_list.append(arena_alloc, arg_text);
                } else {
                    try emitUnknownFlagDiagnostic(sink, arg_text, .init);
                }
            } else if (selected_subcommand == null and !has_direct_script_target and
                std.mem.startsWith(u8, arg_text, "--format="))
            {
                pre_subcommand_format_flag = arg_text;
                pre_subcommand_format_value = arg_text["--format=".len..];
            } else if (selected_subcommand == null and !has_direct_script_target and
                std.mem.eql(u8, arg_text, "--format"))
            {
                pre_subcommand_format_flag = arg_text;
                if (arg_idx + 1 >= raw_args.len) {
                    pre_subcommand_format_value = "";
                } else {
                    arg_idx += 1;
                    pre_subcommand_format_value = raw_args[arg_idx];
                }
            } else if (supports_post_sub_diag_format and std.mem.startsWith(u8, arg_text, "--format=")) {
                const raw_dfmt = arg_text["--format=".len..];
                if (CliDiagFormat.parse(raw_dfmt)) |parsed_dfmt| {
                    diag_format = parsed_dfmt;
                } else {
                    try emitInvalidCliFormatDiagnostic(
                        sink,
                        raw_dfmt,
                        "`pretty`, `ndjson`, `json`, or `sarif`",
                        "help: pass `--format=pretty`, `--format=ndjson`, `--format=json`, or `--format=sarif`",
                    );
                }
            } else if (supports_post_sub_diag_format and std.mem.eql(u8, arg_text, "--format")) {
                if (arg_idx + 1 >= raw_args.len) {
                    try emitInvalidCliFormatDiagnostic(
                        sink,
                        "",
                        "`pretty`, `ndjson`, `json`, or `sarif`",
                        "help: pass `--format=pretty`, `--format=ndjson`, `--format=json`, or `--format=sarif`",
                    );
                } else {
                    arg_idx += 1;
                    const next_dfmt = raw_args[arg_idx];
                    if (CliDiagFormat.parse(next_dfmt)) |parsed_dfmt| {
                        diag_format = parsed_dfmt;
                    } else {
                        try emitInvalidCliFormatDiagnostic(
                            sink,
                            next_dfmt,
                            "`pretty`, `ndjson`, `json`, or `sarif`",
                            "help: pass `--format=pretty`, `--format=ndjson`, `--format=json`, or `--format=sarif`",
                        );
                    }
                }
            } else if (supports_diag_explain and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--explain",
                "",
                "missing diagnostic code or lint rule slug for `--explain`",
                "help: pass `--explain=E0321` or `--explain unused-mut-binding`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |sel_str| {
                    explain_selector = sel_str;
                }
            } else if ((is_compile_sub or selected_subcommand == .upgrade) and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--max-errors",
                "",
                "missing error count limit for `--max-errors`",
                "help: pass `--max-errors=20` (`0` = 1000 hard cap)",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_max_err| {
                    if (parseBoundedU64Flag(raw_max_err, 0, 1_000_000)) |valid_max_err| {
                        max_errors_cli = @intCast(valid_max_err);
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--max-errors` value `{s}`; expected unsigned integer in `0..=1000000`",
                                .{raw_max_err},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .check and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--fix-code",
                "",
                "missing diagnostic code or lint rule slug(s) for `--fix-code`",
                "help: pass `--fix-code=E0446` or `--fix-code=E0446,unused-import`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |fix_csv| {
                    var step_bitset: std.StaticBitSet(256) = .empty;
                    if (diag.parseFixCodeFilter(fix_csv, &step_bitset)) |bad_tok| {
                        const bad_tok_trimmed = std.mem.trim(u8, bad_tok, " \t\r\n");
                        const is_empty_seg = bad_tok_trimmed.len == 0;
                        const is_forbidden = !is_empty_seg and diag.isForbiddenLintSelector(bad_tok_trimmed);
                        const notes_slice: []const []const u8 = if (is_empty_seg)
                            &.{"help: remove empty comma-separated segments (e.g., `--fix-code=E0446,unused-import`)"}
                        else if (is_forbidden)
                            &.{"help: list explicit diagnostic codes (`E0446`) or lint slugs (`unused-import`)"}
                        else blk_hint: {
                            if (explain_cards.suggestClosestExplainSelector(bad_tok_trimmed)) |closest_sel| {
                                const hint_arr = try arena_alloc.alloc([]const u8, 1);
                                hint_arr[0] = try std.fmt.allocPrint(
                                    arena_alloc,
                                    "help: did you mean `{s}`?",
                                    .{closest_sel},
                                );
                                break :blk_hint hint_arr;
                            }
                            break :blk_hint &.{};
                        };
                        try sink.emit(.{
                            .code = .e0019_invalid_lint_rule_or_glob,
                            .severity = .err,
                            .message = if (is_empty_seg)
                                "empty rule selector segment in `--fix-code`"
                            else if (std.mem.eql(u8, bad_tok_trimmed, "*"))
                                "wildcard selector `*` is forbidden in `--fix-code`"
                            else if (is_forbidden)
                                try std.fmt.allocPrint(
                                    arena_alloc,
                                    "blanket or category selector `{s}` is forbidden in `--fix-code`",
                                    .{bad_tok_trimmed},
                                )
                            else
                                try std.fmt.allocPrint(
                                    arena_alloc,
                                    "unknown diagnostic code or lint rule selector `{s}` in `--fix-code`",
                                    .{bad_tok_trimmed},
                                ),
                            .notes = notes_slice,
                        });
                    } else {
                        has_fix_code_filter = true;
                        fix_code_bitset.setUnion(step_bitset);
                        is_fix_mode = true;
                    }
                }
            } else if (selected_subcommand == .@"test" and std.mem.startsWith(u8, arg_text, "--fuzz-input=")) {
                const raw_hex = arg_text["--fuzz-input=".len..];
                switch (try parseAndNormalizeFuzzInputHex(arena_alloc, raw_hex)) {
                    .ok => |norm_hex| fuzz_input_hex = norm_hex,
                    .exceeds_max_bytes => try sink.emit(.{
                        .code = .e0001_unknown_cli_flag,
                        .severity = .err,
                        .message = "`--fuzz-input` payload exceeds maximum 64 KiB replay size (`131072` hex chars)",
                    }),
                    .invalid_hex => try sink.emit(.{
                        .code = .e0001_unknown_cli_flag,
                        .severity = .err,
                        .message = try std.fmt.allocPrint(
                            arena_alloc,
                            "invalid hexadecimal counterexample `{s}` for `--fuzz-input`; expected even-length hex bytes",
                            .{raw_hex},
                        ),
                    }),
                }
            } else if (selected_subcommand == .@"test" and std.mem.eql(u8, arg_text, "--fuzz-input")) {
                if (arg_idx + 1 >= raw_args.len or isFormatFlagToken(raw_args[arg_idx + 1])) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing hex byte string for `--fuzz-input`",
                        "help: pass `--fuzz-input=<hex>` (e.g., `--fuzz-input=0x2d30`)",
                    );
                } else {
                    arg_idx += 1;
                    const next_hex = raw_args[arg_idx];
                    switch (try parseAndNormalizeFuzzInputHex(arena_alloc, next_hex)) {
                        .ok => |norm_hex| fuzz_input_hex = norm_hex,
                        .exceeds_max_bytes => try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = "`--fuzz-input` payload exceeds maximum 64 KiB replay size (`131072` hex chars)",
                        }),
                        .invalid_hex => try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid hexadecimal counterexample `{s}` for `--fuzz-input`; expected even-length hex bytes",
                                .{next_hex},
                            ),
                        }),
                    }
                }
            } else if (selected_subcommand == .build and blk_bld: {
                if (matchBuildFlag(arg_text)) |bld_flag| {
                    switch (bld_flag) {
                        .explain, .format => break :blk_bld false,
                    }
                }
                break :blk_bld false;
            }) {} else if (selected_subcommand == .fmt and blk_fmt: {
                if (matchFmtFlag(arg_text)) |fmt_flag| {
                    switch (fmt_flag) {
                        .check => is_check_only = true,
                        .fix => is_fix_mode = true,
                        .internal_core => is_internal_core = true,
                    }
                    break :blk_fmt true;
                }
                break :blk_fmt false;
            }) {} else if (selected_subcommand == .lsp and blk_lsp: {
                if (matchLspFlag(arg_text)) |lsp_flag| {
                    switch (lsp_flag) {
                        .internal_core => is_internal_core = true,
                        .stdio => is_lsp_stdio = true,
                    }
                    break :blk_lsp true;
                }
                break :blk_lsp false;
            }) {} else if (selected_subcommand == .check and std.mem.startsWith(u8, arg_text, "--explain-caps=")) {
                is_explain_caps = true;
                const raw_spec = arg_text["--explain-caps=".len..];
                if (raw_spec.len == 0) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing package or capability filter for `--explain-caps`",
                        "help: pass `--explain-caps`, `--explain-caps=net`, or `--explain-caps=pkg,net`",
                    );
                } else {
                    var parsed_pkg: ?[]const u8 = null;
                    var parsed_cap: ?[]const u8 = null;
                    if (extractExplainCapsInlineSpec(raw_spec, &parsed_pkg, &parsed_cap)) {
                        if (parsed_pkg) |pkg_s| explain_caps_pkg = try arena_alloc.dupe(u8, pkg_s);
                        if (parsed_cap) |cap_s| explain_caps_cap = try arena_alloc.dupe(u8, cap_s);
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "malformed selector `{s}` for `--explain-caps`; expected `<pkg>`, `<cap>`, or `<pkg>,<cap>`",
                                .{raw_spec},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .check and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--disable",
                "",
                "missing lint rule selector(s) for `--disable`",
                "help: pass `--disable=single-char-ident` or `--disable=W0202,unused-binding`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |disable_csv| {
                    try parseCliLintSelectorCsv(
                        arena_alloc,
                        "--disable",
                        disable_csv,
                        false,
                        &cli_lint_filter,
                        sink,
                    );
                }
            } else if (selected_subcommand == .check and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--only",
                "",
                "missing lint rule selector(s) for `--only`",
                "help: pass `--only=unused-binding` or `--only=W0202,W0402`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |only_csv| {
                    try parseCliLintSelectorCsv(
                        arena_alloc,
                        "--only",
                        only_csv,
                        true,
                        &cli_lint_filter,
                        sink,
                    );
                }
            } else if (selected_subcommand == .check and blk_chk: {
                if (matchCheckFlag(arg_text)) |chk_flag| {
                    switch (chk_flag) {
                        .caps => is_check_caps = true,
                        .deny_warnings => is_deny_warnings = true,
                        .explain_caps => is_explain_caps = true,
                        .fix => is_fix_mode = true,
                        .fix_unsafe => {
                            is_fix_mode = true;
                            allow_unsafe_fixes = true;
                        },
                        .unsafe_fixes => has_unsafe_fixes_flag = true,
                        .disable, .explain, .fix_code, .format, .only => break :blk_chk false,
                    }
                    break :blk_chk true;
                }
                break :blk_chk false;
            }) {} else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--filter",
                "",
                "missing pattern for `--filter`",
                "help: pass `--filter=<pattern>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |pat_str| {
                    test_filter = pat_str;
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--jobs",
                "-j",
                "missing thread count for `--jobs` / `-j`",
                "help: pass `--jobs=4` or `-j 4`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_jobs| {
                    if (parseBoundedU64Flag(raw_jobs, 1, 1024)) |valid_jobs| {
                        test_jobs = @intCast(valid_jobs);
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--jobs` value `{s}`; expected integer in `1..=1024`",
                                .{raw_jobs},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--sim-seeds",
                "",
                "missing seed count for `--sim-seeds`",
                "help: pass `--sim-seeds=1000`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_seeds| {
                    if (parseBoundedU64Flag(raw_seeds, 1, 1_000_000)) |valid_seeds| {
                        sim_seeds = @intCast(valid_seeds);
                        is_sim_mode = true;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--sim-seeds` value `{s}`; expected positive integer",
                                .{raw_seeds},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--fuzz-max-len",
                "",
                "missing byte limit for `--fuzz-max-len`",
                "help: pass `--fuzz-max-len=4096`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_max_len| {
                    if (parseBoundedU64Flag(raw_max_len, 1, 64 * 1024 * 1024)) |valid_len| {
                        fuzz_max_len = @intCast(valid_len);
                        is_fuzz_enabled = true;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--fuzz-max-len` value `{s}`; expected integer in `1..=67108864`",
                                .{raw_max_len},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--fuzz-runs",
                "",
                "missing iteration count for `--fuzz-runs`",
                "help: pass `--fuzz-runs=10000`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_runs| {
                    if (parseBoundedU64Flag(raw_runs, 1, std.math.maxInt(u64))) |valid_runs| {
                        fuzz_runs = valid_runs;
                        is_fuzz_enabled = true;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--fuzz-runs` value `{s}`; expected positive integer",
                                .{raw_runs},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--fuzz-time",
                "",
                "missing duration in ms for `--fuzz-time`",
                "help: pass `--fuzz-time=5000`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_ftime| {
                    if (parseBoundedU64Flag(raw_ftime, 1, std.math.maxInt(u64))) |valid_ftime| {
                        fuzz_time_ms = valid_ftime;
                        is_fuzz_enabled = true;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--fuzz-time` value `{s}`; expected positive milliseconds",
                                .{raw_ftime},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--fuzz-timeout",
                "",
                "missing duration in ms for `--fuzz-timeout`",
                "help: pass `--fuzz-timeout=1000`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_fto| {
                    if (parseBoundedU64Flag(raw_fto, 1, std.math.maxInt(u64))) |valid_fto| {
                        fuzz_timeout_ms = valid_fto;
                        is_fuzz_enabled = true;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--fuzz-timeout` value `{s}`; expected positive milliseconds",
                                .{raw_fto},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--fuzz-shrink-time",
                "",
                "missing duration in ms for `--fuzz-shrink-time`",
                "help: pass `--fuzz-shrink-time=5000`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_fshrink| {
                    if (parseBoundedU64Flag(raw_fshrink, 0, std.math.maxInt(u64))) |valid_fshrink| {
                        fuzz_shrink_time_ms = valid_fshrink;
                        is_fuzz_enabled = true;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--fuzz-shrink-time` value `{s}`; expected unsigned milliseconds",
                                .{raw_fshrink},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--seed",
                "",
                "missing seed integer for `--seed`",
                "help: pass `--seed=0x5EED_CAFE` or `--seed=12345`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_seed| {
                    if (parseSimSeedValue(raw_seed)) |valid_seed| {
                        sim_seed = valid_seed;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--seed` value `{s}`; expected unsigned 64-bit decimal or `0x…` literal",
                                .{raw_seed},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .@"test" and blk_tst: {
                if (matchTestFlag(arg_text)) |tst_flag| {
                    switch (tst_flag) {
                        .check_determinism => {
                            is_check_determinism = true;
                            is_sim_mode = true;
                        },
                        .sim => is_sim_mode = true,
                        .sim_strict => {
                            is_sim_strict = true;
                            is_sim_mode = true;
                        },
                        .update_snapshots => is_update_snapshots = true,
                        .explain,
                        .filter,
                        .format,
                        .fuzz_input,
                        .fuzz_max_len,
                        .fuzz_runs,
                        .fuzz_shrink_time,
                        .fuzz_time,
                        .fuzz_timeout,
                        .jobs,
                        .seed,
                        .sim_seeds,
                        => break :blk_tst false,
                    }
                    break :blk_tst true;
                }
                break :blk_tst false;
            }) {} else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--baseline",
                "",
                "missing baseline name for `--baseline`",
                "help: pass `--baseline=main`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |base_str| {
                    bench_baseline = base_str;
                }
            } else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--filter",
                "",
                "missing pattern for `--filter`",
                "help: pass `--filter=<pattern>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |pat_str| {
                    bench_filter = pat_str;
                }
            } else if (selected_subcommand == .bench and std.mem.startsWith(u8, arg_text, "--format=")) {
                const raw_bfmt = arg_text["--format=".len..];
                if (BenchReportFormat.parse(raw_bfmt)) |parsed_bfmt| {
                    bench_format = parsed_bfmt;
                } else {
                    try emitInvalidCliFormatDiagnostic(
                        sink,
                        raw_bfmt,
                        "`table`, `json`, or `csv`",
                        "help: pass `--format=table`, `--format=json`, or `--format=csv`",
                    );
                }
            } else if (selected_subcommand == .bench and std.mem.eql(u8, arg_text, "--format")) {
                if (arg_idx + 1 >= raw_args.len) {
                    try emitInvalidCliFormatDiagnostic(
                        sink,
                        "",
                        "`table`, `json`, or `csv`",
                        "help: pass `--format=table`, `--format=json`, or `--format=csv`",
                    );
                } else {
                    arg_idx += 1;
                    const next_bfmt = raw_args[arg_idx];
                    if (BenchReportFormat.parse(next_bfmt)) |parsed_bfmt| {
                        bench_format = parsed_bfmt;
                    } else {
                        try emitInvalidCliFormatDiagnostic(
                            sink,
                            next_bfmt,
                            "`table`, `json`, or `csv`",
                            "help: pass `--format=table`, `--format=json`, or `--format=csv`",
                        );
                    }
                }
            } else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--measurement-ms",
                "",
                "missing duration in ms for `--measurement-ms`",
                "help: pass `--measurement-ms=500`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_mms| {
                    if (parseBoundedU64Flag(raw_mms, 1, std.math.maxInt(u64))) |valid_mms| {
                        bench_measurement_ms = valid_mms;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--measurement-ms` value `{s}`; expected positive milliseconds",
                                .{raw_mms},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--min-iters",
                "",
                "missing iteration count for `--min-iters`",
                "help: pass `--min-iters=100`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_min_it| {
                    if (parseBoundedU64Flag(raw_min_it, 1, std.math.maxInt(u64))) |valid_min_it| {
                        bench_min_iters = valid_min_it;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--min-iters` value `{s}`; expected positive integer",
                                .{raw_min_it},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--sample-count",
                "",
                "missing sample count for `--sample-count`",
                "help: pass `--sample-count=100`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_sc| {
                    if (parseBoundedU64Flag(raw_sc, 10, 10_000)) |valid_sc| {
                        bench_sample_count = @intCast(valid_sc);
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--sample-count` value `{s}`; expected integer in `10..=10000`",
                                .{raw_sc},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--save-baseline",
                "",
                "missing baseline name for `--save-baseline`",
                "help: pass `--save-baseline=main`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |save_str| {
                    bench_save_baseline = save_str;
                }
            } else if (selected_subcommand == .bench and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--warmup-ms",
                "",
                "missing duration in ms for `--warmup-ms`",
                "help: pass `--warmup-ms=150`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_wms| {
                    if (parseBoundedU64Flag(raw_wms, 0, std.math.maxInt(u64))) |valid_wms| {
                        bench_warmup_ms = valid_wms;
                    } else {
                        try sink.emit(.{
                            .code = .e0001_unknown_cli_flag,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                arena_alloc,
                                "invalid `--warmup-ms` value `{s}`; expected unsigned milliseconds",
                                .{raw_wms},
                            ),
                        });
                    }
                }
            } else if (selected_subcommand == .bench and blk_bch: {
                if (matchBenchFlag(arg_text)) |bench_flag| {
                    switch (bench_flag) {
                        .quick => is_bench_quick = true,
                        else => break :blk_bch false,
                    }
                    break :blk_bch true;
                }
                break :blk_bch false;
            }) {} else if (selected_subcommand == .upgrade and std.mem.startsWith(u8, arg_text, "--accept-caps=")) {
                has_accept_caps = true;
                const raw_caps = arg_text["--accept-caps=".len..];
                if (raw_caps.len == 0) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing capability list for `--accept-caps`",
                        "help: pass `--accept-caps` or `--accept-caps=net,unsafe_op`",
                    );
                } else {
                    accept_caps_csv = try arena_alloc.dupe(u8, raw_caps);
                }
            } else if (selected_subcommand == .upgrade and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--explain",
                "",
                "missing upgrade rule ID for `--explain`",
                "help: pass `--explain=UR-21-00` (run `corex upgrade --list` to list all rules)",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |rule_str| {
                    upgrade_explain_rule = rule_str;
                }
            } else if (selected_subcommand == .upgrade and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--rule",
                "",
                "missing upgrade rule ID(s) for `--rule`",
                "help: pass `--rule=UR-21-00` or `--rule=UR-21-00,UR-22-04`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |csv_str| {
                    upgrade_rule_csv = csv_str;
                }
            } else if (selected_subcommand == .upgrade and blk_upg: {
                if (matchUpgradeFlag(arg_text)) |upg_flag| {
                    switch (upg_flag) {
                        .accept_caps => has_accept_caps = true,
                        .check => is_check_only = true,
                        .internal_core => is_internal_core = true,
                        .list => is_upgrade_list = true,
                        .explain, .format, .max_errors, .rule => break :blk_upg false,
                    }
                    break :blk_upg true;
                }
                break :blk_upg false;
            }) {} else if (is_compile_sub and std.mem.eql(u8, arg_text, "--dev")) {
                if (has_seen_release) {
                    try emitConflictingOptFlagsDiagnostic(sink);
                }
                has_seen_dev = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--release")) {
                if (has_seen_dev) {
                    try emitConflictingOptFlagsDiagnostic(sink);
                }
                has_seen_release = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--sast-strict")) {
                is_sast_strict = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--diff-backends")) {
                is_diff_backends = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--emit-c")) {
                if (is_emit_llvm or is_emit_obj) {
                    try emitConflictingEmitFlagsDiagnostic(sink);
                }
                is_emit_c = true;
                output_format = .c;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--emit-llvm")) {
                if (is_emit_c or is_emit_obj) {
                    try emitConflictingEmitFlagsDiagnostic(sink);
                }
                is_emit_llvm = true;
                output_format = .llvm;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--emit-obj")) {
                if (is_emit_c or is_emit_llvm) {
                    try emitConflictingEmitFlagsDiagnostic(sink);
                }
                is_emit_obj = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--fuzz")) {
                is_fuzz_enabled = true;
            } else if (is_compile_sub and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--features",
                "-F",
                "missing feature list for `--features` / `-F`",
                "help: pass `--features=tls,json` or `-F tls`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |feat_spec| {
                    try extractCliFeatureTokens(arena_alloc, feat_spec, &features_list);
                }
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--frozen")) {
                is_frozen = true;
                is_locked = true;
                is_offline = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--locked")) {
                is_locked = true;
            } else if (is_compile_sub and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--manifest-path",
                "",
                "missing path for `--manifest-path`",
                "help: pass `--manifest-path=corex.toml`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |manifest_str| {
                    manifest_path = manifest_str;
                }
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--no-default-features")) {
                has_no_default_features = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--offline")) {
                is_offline = true;
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--verify-checksums")) {
                is_verifying_checksums = true;
            } else if (is_compile_or_translate and
                std.mem.eql(u8, arg_text, COMPILE_FLAGS[@backingInt(CompileFlagId.internal_core)].long_flag))
            {
                is_internal_core = true;
            } else if (is_compile_or_translate and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--define",
                "-D",
                "missing macro definition for `--define` / `-D`",
                "help: pass `--define=<name[=val]>` or `-D <name[=val]>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |raw_spec| {
                    if (try extractMacroDefine(arena_alloc, raw_spec)) |macro_def| {
                        try c_defines_list.append(arena_alloc, macro_def);
                    } else {
                        try emitInvalidMacroDefineDiagnostic(sink, raw_spec);
                    }
                }
            } else if (is_compile_or_translate and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--include-dir",
                "-I",
                "missing directory path for `--include-dir` / `-I`",
                "help: pass `--include-dir=<dir>` or `-I <dir>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |dir_str| {
                    try include_dirs_list.append(arena_alloc, dir_str);
                }
            } else if (is_compile_sub and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--lib",
                "-l",
                "missing library name or `.def`/`.lib`/`.a` path for `--lib` / `-l`",
                "help: pass `--lib=<name_or_def>` or `-l <name>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |lib_str| {
                    try extra_libs_list.append(arena_alloc, lib_str);
                }
            } else if (is_compile_sub and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--lib-dir",
                "-L",
                "missing directory path for `--lib-dir` / `-L`",
                "help: pass `--lib-dir=<dir>` or `-L <dir>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |lib_dir_str| {
                    try lib_dirs_list.append(arena_alloc, lib_dir_str);
                }
            } else if (is_compile_sub and std.mem.startsWith(u8, arg_text, "--link=")) {
                const raw_link = arg_text["--link=".len..];
                if (codegen_abi.LinkMode.fromStr(raw_link)) |parsed_link| {
                    link_mode = parsed_link;
                } else {
                    try emitInvalidLinkModeDiagnostic(sink, raw_link);
                }
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--link")) {
                if (arg_idx + 1 >= raw_args.len or isFormatFlagToken(raw_args[arg_idx + 1])) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing linkage mode for `--link`; expected `auto`, `static`, or `dynamic`",
                        "help: pass `--link=auto`, `--link=static`, or `--link=dynamic`",
                    );
                } else {
                    arg_idx += 1;
                    if (codegen_abi.LinkMode.fromStr(raw_args[arg_idx])) |parsed_link| {
                        link_mode = parsed_link;
                    } else {
                        try emitInvalidLinkModeDiagnostic(sink, raw_args[arg_idx]);
                    }
                }
            } else if (is_compile_sub and std.mem.startsWith(u8, arg_text, "--ofmt=")) {
                const raw_fmt = arg_text["--ofmt=".len..];
                if (OutputFormat.parse(raw_fmt)) |parsed_fmt| {
                    output_format = parsed_fmt;
                } else {
                    try emitInvalidOutputFormatDiagnostic(sink, raw_fmt);
                }
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--ofmt")) {
                if (arg_idx + 1 >= raw_args.len or isFormatFlagToken(raw_args[arg_idx + 1])) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing backend format for `--ofmt`; expected `c` or `llvm`",
                        "help: pass `--ofmt=c` or `--ofmt=llvm`",
                    );
                } else {
                    arg_idx += 1;
                    const next_fmt = raw_args[arg_idx];
                    if (OutputFormat.parse(next_fmt)) |parsed_fmt| {
                        output_format = parsed_fmt;
                    } else {
                        try emitInvalidOutputFormatDiagnostic(sink, next_fmt);
                    }
                }
            } else if (is_compile_or_translate and !is_ofmt_spelling and try tryExtractStringFlagValue(
                raw_args,
                &arg_idx,
                "--output",
                "-o",
                "missing file path for `--output` / `-o`",
                "help: pass `--output=<path>` or `-o <path>`",
                sink,
                &extracted_str,
            )) {
                if (extracted_str) |out_str| {
                    output_path = out_str;
                }
            } else if (is_compile_or_translate and std.mem.startsWith(u8, arg_text, "--target=")) {
                const raw_triple = arg_text["--target=".len..];
                target_spec = try codegen_abi.TargetSpec.parseOrEmitInvalidTarget(
                    raw_triple,
                    mem.Span.ZERO,
                    sink,
                );
            } else if (is_compile_or_translate and std.mem.eql(u8, arg_text, "--target")) {
                if (arg_idx + 1 >= raw_args.len or isFormatFlagToken(raw_args[arg_idx + 1])) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing target triple for `--target`",
                        "help: pass `--target=<triple>` (e.g., `--target=wasm32-wasi`)",
                    );
                } else {
                    arg_idx += 1;
                    target_spec = try codegen_abi.TargetSpec.parseOrEmitInvalidTarget(
                        raw_args[arg_idx],
                        mem.Span.ZERO,
                        sink,
                    );
                }
            } else if (is_compile_sub and std.mem.startsWith(u8, arg_text, "--comptime-limit=")) {
                const raw_val = arg_text["--comptime-limit=".len..];
                if (extractPositiveStepLimit(raw_val)) |parsed_steps| {
                    comptime_step_limit = parsed_steps;
                } else {
                    try emitInvalidComptimeLimitDiagnostic(sink, raw_val);
                }
            } else if (is_compile_sub and std.mem.eql(u8, arg_text, "--comptime-limit")) {
                if (arg_idx + 1 >= raw_args.len or isFormatFlagToken(raw_args[arg_idx + 1])) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing step count for `--comptime-limit`; expected positive integer",
                        "help: pass `--comptime-limit=<steps>` (e.g., `--comptime-limit=10000000`)",
                    );
                } else {
                    arg_idx += 1;
                    const next_val = raw_args[arg_idx];
                    if (extractPositiveStepLimit(next_val)) |parsed_steps| {
                        comptime_step_limit = parsed_steps;
                    } else {
                        try emitInvalidComptimeLimitDiagnostic(sink, next_val);
                    }
                }
            } else if (std.mem.startsWith(u8, arg_text, "--color=")) {
                const raw_val = arg_text["--color=".len..];
                if (ColorMode.parse(raw_val)) |parsed_mode| {
                    color_mode = parsed_mode;
                } else {
                    try emitInvalidColorValueDiagnostic(sink, raw_val);
                }
            } else if (std.mem.eql(u8, arg_text, "--color")) {
                if (arg_idx + 1 >= raw_args.len or isFormatFlagToken(raw_args[arg_idx + 1])) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "missing value for `--color`; expected `auto`, `always`, or `never`",
                        "help: pass `--color=auto`, `--color=always`, or `--color=never`",
                    );
                } else {
                    arg_idx += 1;
                    const next_val = raw_args[arg_idx];
                    if (ColorMode.parse(next_val)) |parsed_mode| {
                        color_mode = parsed_mode;
                    } else {
                        try emitInvalidColorValueDiagnostic(sink, next_val);
                    }
                }
            } else {
                try emitUnknownFlagDiagnostic(sink, arg_text, selected_subcommand);
            }
            continue;
        }

        if (selected_subcommand == null) {
            if (SubcommandId.fromName(arg_text)) |sub_id| {
                selected_subcommand = sub_id;
                if (pre_subcommand_format_flag) |pre_fmt_flag| {
                    const pre_fmt_val = pre_subcommand_format_value orelse "";
                    if (sub_id == .doc) {
                        if (doc_engine.DocOutputFormat.parse(pre_fmt_val)) |parsed_doc_fmt| {
                            diag_format = if (parsed_doc_fmt == .json) .json else .pretty;
                            try raw_subcommand_args_list.append(
                                arena_alloc,
                                try std.fmt.allocPrint(arena_alloc, "--format={s}", .{parsed_doc_fmt.asStr()}),
                            );
                        } else {
                            diag_format = .pretty;
                            try emitInvalidCliFormatDiagnostic(
                                sink,
                                pre_fmt_val,
                                "`pretty`, `md`, or `json`",
                                "help: valid `corex doc` formats are `pretty`, `md`, and `json`",
                            );
                        }
                    } else if (sub_id == .bench) {
                        diag_format = .pretty;
                        if (BenchReportFormat.parse(pre_fmt_val)) |parsed_bfmt| {
                            bench_format = parsed_bfmt;
                        } else {
                            try emitInvalidCliFormatDiagnostic(
                                sink,
                                pre_fmt_val,
                                "`table`, `json`, or `csv`",
                                "help: pass `--format=table`, `--format=json`, or `--format=csv`",
                            );
                        }
                    } else if (sub_id == .build or sub_id == .check or sub_id == .@"test" or sub_id == .upgrade) {
                        if (CliDiagFormat.parse(pre_fmt_val)) |parsed_dfmt| {
                            diag_format = parsed_dfmt;
                        } else {
                            diag_format = .pretty;
                            try emitInvalidCliFormatDiagnostic(
                                sink,
                                pre_fmt_val,
                                "`pretty`, `ndjson`, `json`, or `sarif`",
                                "help: pass `--format=pretty`, `--format=ndjson`, `--format=json`, or `--format=sarif`",
                            );
                        }
                    } else {
                        diag_format = .pretty;
                        try emitUnknownFlagDiagnostic(sink, pre_fmt_flag, sub_id);
                    }
                }
            } else if (std.mem.endsWith(u8, arg_text, ".cx")) {
                selected_subcommand = .run;
                is_direct_script_invocation = true;
                try positional_list.append(arena_alloc, arg_text);
                if (pre_subcommand_format_flag) |pre_fmt_flag| {
                    diag_format = .pretty;
                    try emitUnknownFlagDiagnostic(sink, pre_fmt_flag, .run);
                }
            } else {
                diag_format = .pretty;
                try emitUnknownSubcommandDiagnostic(sink, arg_text);
            }
        } else {
            if (selected_subcommand == .doc) {
                if (doc_has_query_arg) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        try std.fmt.allocPrint(
                            arena_alloc,
                            "unexpected extra positional argument `{s}` for `corex doc`",
                            .{arg_text},
                        ),
                        "help: pass a single `<symbol>` or `<module>` path",
                    );
                } else {
                    doc_has_query_arg = true;
                }
                try raw_subcommand_args_list.append(arena_alloc, arg_text);
            } else if (selected_subcommand == .init) {
                if (std.mem.trim(u8, arg_text, " \t\r\n").len == 0) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        "target directory name for `corex init` cannot be empty",
                        "help: pass a valid package directory name or omit `[name]` to initialize `.`",
                    );
                } else if (positional_list.items.len >= 1) {
                    try emitMissingCliArgDiagnostic(
                        sink,
                        try std.fmt.allocPrint(
                            arena_alloc,
                            "unexpected extra positional argument `{s}` for `corex init`",
                            .{arg_text},
                        ),
                        "help: usage: `corex init [name] [--agents]`",
                    );
                } else if (init_scaffold.hasInvalidInitTargetDir(arg_text)) {
                    try sink.emit(.{
                        .code = .e0001_unknown_cli_flag,
                        .severity = .err,
                        .message = try std.fmt.allocPrint(
                            arena_alloc,
                            "invalid target directory `{s}` for `corex init`; parent `..` segments and control characters are forbidden",
                            .{arg_text},
                        ),
                        .notes = &.{"help: pass a clean relative or subdirectory name (or `.` to initialize the current directory)"},
                    });
                }
                try raw_subcommand_args_list.append(arena_alloc, arg_text);
            }
            try positional_list.append(arena_alloc, arg_text);
        }
    }

    if (pre_subcommand_format_flag != null and selected_subcommand == null) {
        const pre_fmt_val = pre_subcommand_format_value orelse "";
        if (CliDiagFormat.parse(pre_fmt_val)) |parsed_dfmt| {
            diag_format = parsed_dfmt;
            if (!has_help_flag and !has_version_flag and !sink.hasErrors()) {
                try emitMissingCliArgDiagnostic(
                    sink,
                    "missing subcommand for `--format`",
                    "help: pass `check`, `build`, `test`, `upgrade`, `doc`, or `bench`",
                );
            }
        } else {
            diag_format = .pretty;
            try emitInvalidCliFormatDiagnostic(
                sink,
                pre_fmt_val,
                "`pretty`, `ndjson`, `json`, or `sarif`",
                "help: pass `--format=pretty`, `--format=ndjson`, `--format=json`, or `--format=sarif`",
            );
        }
    }

    sink.max_errors = diag.resolveEffectiveMaxErrors(max_errors_cli, diag_format);

    if (has_unsafe_fixes_flag) {
        if (!is_fix_mode) {
            try sink.emit(.{
                .code = .e0001_unknown_cli_flag,
                .severity = .err,
                .message = "`--unsafe-fixes` requires `--fix` (or use `--fix-unsafe`)",
                .notes = &.{"help: run `corex check --fix --unsafe-fixes` or `corex check --fix-unsafe`"},
            });
        } else {
            allow_unsafe_fixes = true;
        }
    }

    if (sink.hasErrors()) {
        return .{
            .color_mode = color_mode,
            .diag_format = diag_format,
            .diag_subcommand = selected_subcommand,
            .max_errors_cli = max_errors_cli,
            .action = .invalid,
        };
    }
    if (has_help_flag) {
        return .{
            .color_mode = color_mode,
            .diag_format = diag_format,
            .diag_subcommand = selected_subcommand,
            .action = .{ .show_help = selected_subcommand },
        };
    }
    if (has_version_flag) {
        return .{ .color_mode = color_mode, .action = .show_version };
    }
    if (selected_subcommand) |sub_id| {
        const effective_release = has_seen_release or (sub_id == .bench and !has_seen_dev);
        const split_pos = pre_dash_count orelse
            if (is_direct_script_invocation and positional_list.items.len > 1)
                @as(usize, 1)
            else
                positional_list.items.len;
        const forwarded_run_args = positional_list.items[split_pos..];
        return .{
            .color_mode = color_mode,
            .is_check_only = is_check_only,
            .is_fix_mode = is_fix_mode,
            .comptime_step_limit = comptime_step_limit,
            .is_release_mode = effective_release,
            .is_sast_strict = is_sast_strict,
            .is_diff_backends = is_diff_backends,
            .is_emit_c = is_emit_c,
            .is_emit_llvm = is_emit_llvm,
            .is_emit_obj = is_emit_obj,
            .is_fuzz_enabled = is_fuzz_enabled,
            .is_internal_core = is_internal_core,
            .output_format = output_format,
            .link_mode = link_mode,
            .c_defines = c_defines_list.items,
            .include_dirs = include_dirs_list.items,
            .extra_libs = extra_libs_list.items,
            .lib_dirs = lib_dirs_list.items,
            .output_path = output_path,
            .target_spec = target_spec,
            .features = features_list.items,
            .manifest_path = manifest_path,
            .is_locked = is_locked,
            .is_offline = is_offline,
            .is_frozen = is_frozen,
            .has_no_default_features = has_no_default_features,
            .is_verifying_checksums = is_verifying_checksums,
            .is_check_caps = is_check_caps,
            .is_deny_warnings = is_deny_warnings,
            .is_explain_caps = is_explain_caps,
            .explain_caps_pkg = explain_caps_pkg,
            .explain_caps_cap = explain_caps_cap,
            .allow_unsafe_fixes = allow_unsafe_fixes,
            .cli_lint_filter = cli_lint_filter,
            .is_upgrade_list = is_upgrade_list,
            .upgrade_explain_rule = upgrade_explain_rule,
            .upgrade_rule_csv = upgrade_rule_csv,
            .has_accept_caps = has_accept_caps,
            .accept_caps_csv = accept_caps_csv,
            .is_lsp_stdio = is_lsp_stdio,
            .is_sim_mode = is_sim_mode,
            .sim_seed = sim_seed,
            .is_check_determinism = is_check_determinism,
            .is_sim_strict = is_sim_strict,
            .is_update_snapshots = is_update_snapshots,
            .test_filter = test_filter,
            .test_jobs = test_jobs,
            .sim_seeds = sim_seeds,
            .fuzz_max_len = fuzz_max_len,
            .fuzz_runs = fuzz_runs,
            .fuzz_time_ms = fuzz_time_ms,
            .fuzz_timeout_ms = fuzz_timeout_ms,
            .fuzz_shrink_time_ms = fuzz_shrink_time_ms,
            .bench_baseline = bench_baseline,
            .bench_filter = bench_filter,
            .bench_format = bench_format,
            .bench_measurement_ms = bench_measurement_ms,
            .bench_min_iters = bench_min_iters,
            .bench_sample_count = bench_sample_count,
            .bench_save_baseline = bench_save_baseline,
            .bench_warmup_ms = bench_warmup_ms,
            .is_bench_quick = is_bench_quick,
            .run_args = forwarded_run_args,
            .diag_format = diag_format,
            .diag_subcommand = sub_id,
            .max_errors_cli = max_errors_cli,
            .explain_selector = explain_selector,
            .has_fix_code_filter = has_fix_code_filter,
            .fix_code_bitset = fix_code_bitset,
            .fuzz_input_hex = fuzz_input_hex,
            .raw_subcommand_args = raw_subcommand_args_list.items,
            .action = .{
                .execute_subcommand = .{
                    .subcommand = sub_id,
                    .positional_args = positional_list.items,
                    .pre_dash_arg_count = split_pos,
                    .run_args = forwarded_run_args,
                    .is_check_only = is_check_only,
                    .is_fix_mode = is_fix_mode,
                    .comptime_step_limit = comptime_step_limit,
                    .is_release_mode = effective_release,
                    .is_sast_strict = is_sast_strict,
                    .is_diff_backends = is_diff_backends,
                    .is_emit_c = is_emit_c,
                    .is_emit_llvm = is_emit_llvm,
                    .is_emit_obj = is_emit_obj,
                    .is_fuzz_enabled = is_fuzz_enabled,
                    .is_internal_core = is_internal_core,
                    .output_format = output_format,
                    .link_mode = link_mode,
                    .c_defines = c_defines_list.items,
                    .include_dirs = include_dirs_list.items,
                    .extra_libs = extra_libs_list.items,
                    .lib_dirs = lib_dirs_list.items,
                    .output_path = output_path,
                    .target_spec = target_spec,
                    .features = features_list.items,
                    .manifest_path = manifest_path,
                    .is_locked = is_locked,
                    .is_offline = is_offline,
                    .is_frozen = is_frozen,
                    .has_no_default_features = has_no_default_features,
                    .is_verifying_checksums = is_verifying_checksums,
                    .is_check_caps = is_check_caps,
                    .is_deny_warnings = is_deny_warnings,
                    .is_explain_caps = is_explain_caps,
                    .explain_caps_pkg = explain_caps_pkg,
                    .explain_caps_cap = explain_caps_cap,
                    .allow_unsafe_fixes = allow_unsafe_fixes,
                    .cli_lint_filter = cli_lint_filter,
                    .is_upgrade_list = is_upgrade_list,
                    .upgrade_explain_rule = upgrade_explain_rule,
                    .upgrade_rule_csv = upgrade_rule_csv,
                    .has_accept_caps = has_accept_caps,
                    .accept_caps_csv = accept_caps_csv,
                    .is_lsp_stdio = is_lsp_stdio,
                    .is_sim_mode = is_sim_mode,
                    .sim_seed = sim_seed,
                    .is_check_determinism = is_check_determinism,
                    .is_sim_strict = is_sim_strict,
                    .is_update_snapshots = is_update_snapshots,
                    .test_filter = test_filter,
                    .test_jobs = test_jobs,
                    .sim_seeds = sim_seeds,
                    .fuzz_max_len = fuzz_max_len,
                    .fuzz_runs = fuzz_runs,
                    .fuzz_time_ms = fuzz_time_ms,
                    .fuzz_timeout_ms = fuzz_timeout_ms,
                    .fuzz_shrink_time_ms = fuzz_shrink_time_ms,
                    .bench_baseline = bench_baseline,
                    .bench_filter = bench_filter,
                    .bench_format = bench_format,
                    .bench_measurement_ms = bench_measurement_ms,
                    .bench_min_iters = bench_min_iters,
                    .bench_sample_count = bench_sample_count,
                    .bench_save_baseline = bench_save_baseline,
                    .bench_warmup_ms = bench_warmup_ms,
                    .is_bench_quick = is_bench_quick,
                    .diag_format = diag_format,
                    .max_errors_cli = max_errors_cli,
                    .explain_selector = explain_selector,
                    .has_fix_code_filter = has_fix_code_filter,
                    .fix_code_bitset = fix_code_bitset,
                    .fuzz_input_hex = fuzz_input_hex,
                    .raw_subcommand_args = raw_subcommand_args_list.items,
                },
            },
        };
    }
    return .{ .color_mode = color_mode, .action = .{ .show_help = null } };
}

/// Renders the monochrome Unicode `corex --help` menu dynamically from `SUBCOMMANDS` and `GLOBAL_FLAGS`.
pub fn renderHelp(writer: *std.Io.Writer, style_config: StyleConfig) std.Io.Writer.Error!void {
    // [1] Render rounded header banner card:
    try CardRenderer.init(style_config).renderCard(
        writer,
        "corex " ++ COREX_VERSION,
        &.{
            "Build reliable software effortlessly at systems-level speed",
            "Usage: corex [OPTIONS] <COMMAND> [ARGS]…",
        },
    );
    try writer.writeByte('\n');

    // [2] Render canonical alphabetical `SUBCOMMANDS` section:
    try style_config.writeStyled(writer, .bold, "Commands:");
    try writer.writeByte('\n');
    for (SUBCOMMANDS) |descriptor| {
        try writer.writeAll("  ");
        try style_config.writeStyled(writer, .dim, Glyphs.POINTER_SOLID);
        try writer.writeByte(' ');
        try style_config.writeStyled(writer, .bold, descriptor.name);
        const pad_spaces: usize = if (descriptor.name.len < 13) 13 - descriptor.name.len else 2;
        try writer.splatByteAll(' ', pad_spaces);
        try writer.writeAll(descriptor.summary);
        try writer.writeByte('\n');
    }
    try writer.writeByte('\n');

    // [3] Render canonical `GLOBAL_FLAGS` section:
    try style_config.writeStyled(writer, .bold, "Global Options:");
    try writer.writeByte('\n');
    for (GLOBAL_FLAGS) |flag_desc| {
        try renderOptionLine(
            writer,
            style_config,
            flag_desc.short_flag,
            flag_desc.long_flag,
            flag_desc.value_suffix,
            20,
            flag_desc.summary,
        );
    }
}

/// Renders subcommand-specific `--help` (`corex <subcommand> --help`) including scoped options.
pub fn renderSubcommandHelp(
    writer: *std.Io.Writer,
    style_config: StyleConfig,
    subcommand: SubcommandId,
) std.Io.Writer.Error!void {
    const sub_desc = subcommand.asDescriptor();
    var title_buf: [64]u8 = undefined;
    var title_writer = std.Io.Writer.fixed(&title_buf);
    title_writer.print("corex {s}", .{sub_desc.name}) catch unreachable;

    var usage_buf: [128]u8 = undefined;
    var usage_writer = std.Io.Writer.fixed(&usage_buf);
    if (sub_desc.usage.len > 0) {
        usage_writer.print("Usage: corex {s} [OPTIONS] {s}", .{ sub_desc.name, sub_desc.usage }) catch unreachable;
    } else {
        usage_writer.print("Usage: corex {s} [OPTIONS]", .{sub_desc.name}) catch unreachable;
    }

    try CardRenderer.init(style_config).renderCard(
        writer,
        title_writer.buffered(),
        &.{ sub_desc.summary, usage_writer.buffered() },
    );
    try writer.writeByte('\n');

    if (subcommand == .build) {
        try style_config.writeStyled(writer, .bold, "Build Options:");
        try writer.writeByte('\n');
        for (BUILD_FLAGS) |bld_desc| {
            try renderOptionLine(
                writer,
                style_config,
                null,
                bld_desc.long_flag,
                bld_desc.value_suffix,
                34,
                bld_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .check) {
        try style_config.writeStyled(writer, .bold, "Check Options:");
        try writer.writeByte('\n');
        for (CHECK_FLAGS) |chk_desc| {
            try renderOptionLine(
                writer,
                style_config,
                null,
                chk_desc.long_flag,
                chk_desc.value_suffix,
                34,
                chk_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .@"test") {
        try style_config.writeStyled(writer, .bold, "Test Options:");
        try writer.writeByte('\n');
        for (TEST_FLAGS) |tst_desc| {
            try renderOptionLine(
                writer,
                style_config,
                tst_desc.short_flag,
                tst_desc.long_flag,
                tst_desc.value_suffix,
                34,
                tst_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .bench) {
        try style_config.writeStyled(writer, .bold, "Benchmark Options:");
        try writer.writeByte('\n');
        for (BENCH_FLAGS) |bench_desc| {
            try renderOptionLine(
                writer,
                style_config,
                bench_desc.short_flag,
                bench_desc.long_flag,
                bench_desc.value_suffix,
                34,
                bench_desc.summary,
            );
        }
        try writer.writeByte('\n');
    }

    if (isCompileSubcommand(subcommand)) {
        try style_config.writeStyled(writer, .bold, "Compile Options:");
        try writer.writeByte('\n');
        for (COMPILE_FLAGS) |comp_desc| {
            try renderOptionLine(
                writer,
                style_config,
                comp_desc.short_flag,
                comp_desc.long_flag,
                comp_desc.value_suffix,
                34,
                comp_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .translate_c) {
        try style_config.writeStyled(writer, .bold, "Translate-C Options:");
        try writer.writeByte('\n');
        for (TRANSLATE_C_FLAGS) |tc_desc| {
            try renderOptionLine(
                writer,
                style_config,
                tc_desc.short_flag,
                tc_desc.long_flag,
                tc_desc.value_suffix,
                28,
                tc_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .fmt) {
        try style_config.writeStyled(writer, .bold, "Format Options:");
        try writer.writeByte('\n');
        for (FMT_FLAGS) |fmt_desc| {
            try renderOptionLine(
                writer,
                style_config,
                null,
                fmt_desc.long_flag,
                null,
                22,
                fmt_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .upgrade) {
        try style_config.writeStyled(writer, .bold, "Upgrade Options:");
        try writer.writeByte('\n');
        for (UPGRADE_FLAGS) |upg_desc| {
            try renderOptionLine(
                writer,
                style_config,
                null,
                upg_desc.long_flag,
                upg_desc.value_suffix,
                30,
                upg_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .doc) {
        try style_config.writeStyled(writer, .bold, "Doc Options:");
        try writer.writeByte('\n');
        for (DOC_FLAGS) |doc_desc| {
            try renderOptionLine(
                writer,
                style_config,
                doc_desc.short_flag,
                doc_desc.long_flag,
                doc_desc.value_suffix,
                30,
                doc_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .init) {
        try style_config.writeStyled(writer, .bold, "Init Options:");
        try writer.writeByte('\n');
        for (INIT_FLAGS) |init_desc| {
            try renderOptionLine(
                writer,
                style_config,
                null,
                init_desc.long_flag,
                init_desc.value_suffix,
                22,
                init_desc.summary,
            );
        }
        try writer.writeByte('\n');
    } else if (subcommand == .lsp) {
        try style_config.writeStyled(writer, .bold, "LSP Options:");
        try writer.writeByte('\n');
        for (LSP_FLAGS) |lsp_desc| {
            try renderOptionLine(
                writer,
                style_config,
                null,
                lsp_desc.long_flag,
                null,
                22,
                lsp_desc.summary,
            );
        }
        try writer.writeByte('\n');
    }

    try style_config.writeStyled(writer, .bold, "Global Options:");
    try writer.writeByte('\n');
    for (GLOBAL_FLAGS) |flag_desc| {
        try renderOptionLine(
            writer,
            style_config,
            flag_desc.short_flag,
            flag_desc.long_flag,
            flag_desc.value_suffix,
            20,
            flag_desc.summary,
        );
    }
}

/// Renders the canonical `corex --version` line into `writer`.
pub fn renderVersion(writer: *std.Io.Writer) std.Io.Writer.Error!void {
    try writer.writeAll("corex " ++ COREX_VERSION ++ " (stage0 zig 0.17.0)\n");
}

/// Executes the full Stage 0 CLI lifecycle (`parseArgs` -> dispatch -> diagnostic rendering) and returns the exit code.
pub fn runCli(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    raw_args: []const []const u8,
    stdout_writer: *std.Io.Writer,
    stderr_writer: *std.Io.Writer,
) !u8 {
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    var interner = try mem.StringInterner.init(allocator);
    defer interner.deinit();

    var source_map = vfs.VfsSourceMap.init(allocator, &interner);
    defer source_map.deinit(io);

    const parsed_cmd = try parseArgs(raw_args, &sink);
    const stdout_style: StyleConfig = .{
        .is_color_enabled = style.isColorEnabled(parsed_cmd.color_mode, io, std.Io.File.stdout(), environ_map),
    };
    const stderr_style: StyleConfig = .{
        .is_color_enabled = style.isColorEnabled(parsed_cmd.color_mode, io, std.Io.File.stderr(), environ_map),
    };

    const eff_max_errors = diag.resolveEffectiveMaxErrors(parsed_cmd.max_errors_cli, parsed_cmd.diag_format);
    sink.max_errors = eff_max_errors;
    const outer_diag_renderer = DiagnosticRenderer.init(&source_map, &interner, stderr_style);

    switch (parsed_cmd.action) {
        .invalid => {
            if (parsed_cmd.diag_format.isMachineFormat()) {
                var invalid_collector = MachineOutputCollector.init(
                    allocator,
                    io,
                    parsed_cmd.diag_format,
                    if (parsed_cmd.diag_subcommand) |sub_id| sub_id.asName() else "check",
                    stdout_writer,
                    &source_map,
                    &interner,
                    eff_max_errors,
                    null,
                );
                defer invalid_collector.deinit();
                try invalid_collector.emitOuterSinkIncremental(&sink, &source_map, &interner);
                try invalid_collector.finish(io, true);
            } else {
                try outer_diag_renderer.renderAll(stderr_writer, &sink);
            }
            return 1;
        },
        .show_help => |sub_opt| {
            if (sub_opt) |sub_id| {
                try renderSubcommandHelp(stdout_writer, stdout_style, sub_id);
            } else {
                try renderHelp(stdout_writer, stdout_style);
            }
            return 0;
        },
        .show_version => {
            try renderVersion(stdout_writer);
            return 0;
        },
        .execute_subcommand => |exec_info| {
            // [1] Fast `< 5 ms` dispatch for `corex doc` and `corex init`:
            if (exec_info.subcommand == .doc) {
                return doc_engine.runDocCommand(
                    allocator,
                    io,
                    environ_map,
                    exec_info.raw_subcommand_args,
                    COREX_VERSION,
                    stdout_style,
                    stderr_style,
                    stdout_writer,
                    stderr_writer,
                );
            }
            if (exec_info.subcommand == .init) {
                return init_scaffold.runInitCommand(
                    allocator,
                    io,
                    exec_info.raw_subcommand_args,
                    stdout_style,
                    stderr_style,
                    stdout_writer,
                    stderr_writer,
                );
            }

            // [2] Zero-daemon `< 2 ms` `--explain=<code_or_slug>` card lookup on `build`, `check`, and `test`:
            if (exec_info.explain_selector) |sel_str| {
                if (explain_cards.resolveExplainSelector(sel_str)) |diag_code| {
                    try explain_cards.renderExplainCard(stdout_writer, diag_code, exec_info.diag_format, stdout_style);
                    return 0;
                }
                try explain_cards.emitUnknownExplainSelectorDiagnostic(&sink, sel_str);
                if (exec_info.diag_format.isMachineFormat()) {
                    var exp_err_col = MachineOutputCollector.init(
                        allocator,
                        io,
                        exec_info.diag_format,
                        exec_info.subcommand.asName(),
                        stdout_writer,
                        &source_map,
                        &interner,
                        eff_max_errors,
                        null,
                    );
                    defer exp_err_col.deinit();
                    try exp_err_col.emitOuterSinkIncremental(&sink, &source_map, &interner);
                    try exp_err_col.finish(io, true);
                } else {
                    try outer_diag_renderer.renderAll(stderr_writer, &sink);
                }
                return 1;
            }

            if (exec_info.subcommand == .bench and
                exec_info.positional_args.len == 0 and
                exec_info.manifest_path == null)
            {
                const anc_manifest = try discoverNearestManifestUpward(allocator, io);
                if (anc_manifest) |found_toml| {
                    allocator.free(found_toml);
                } else {
                    const prev_quick = bench_harness.isQuickModeForced();
                    bench_harness.setQuickMode(exec_info.is_bench_quick or prev_quick);
                    defer bench_harness.setQuickMode(prev_quick);
                    try bench_harness.runDefaultPhase0Suite(allocator, io, stdout_writer, stdout_style);
                    return 0;
                }
            }
            if (exec_info.subcommand == .translate_c) {
                return executeTranslateCSubcommand(
                    allocator,
                    io,
                    &source_map,
                    &interner,
                    &sink,
                    exec_info.positional_args,
                    exec_info.target_spec,
                    exec_info.c_defines,
                    exec_info.include_dirs,
                    exec_info.is_internal_core,
                    exec_info.output_path,
                    stdout_style,
                    stderr_style,
                    stdout_writer,
                    stderr_writer,
                );
            }
            if (exec_info.subcommand == .lsp) {
                if (exec_info.positional_args.len > 0) {
                    try sink.emit(.{
                        .code = .e0001_unknown_cli_flag,
                        .severity = .err,
                        .message = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "unexpected positional argument `{s}` for `corex lsp`",
                            .{exec_info.positional_args[0]},
                        ),
                        .notes = &.{"help: run `corex lsp` or `corex lsp --stdio` without positional arguments"},
                    });
                    try outer_diag_renderer.renderAll(stderr_writer, &sink);
                    return 1;
                }
                return lsp_server.runServerStdio(allocator, io, environ_map, .{
                    .is_internal_core = exec_info.is_internal_core,
                });
            }
            if (exec_info.subcommand == .upgrade) {
                const is_upg_explain_or_list = exec_info.is_upgrade_list or exec_info.upgrade_explain_rule != null;
                var upg_collector_inst: ?MachineOutputCollector =
                    if (!is_upg_explain_or_list and exec_info.diag_format.isMachineFormat())
                        MachineOutputCollector.init(
                            allocator,
                            io,
                            exec_info.diag_format,
                            "upgrade",
                            stdout_writer,
                            &source_map,
                            &interner,
                            eff_max_errors,
                            null,
                        )
                    else
                        null;
                defer if (upg_collector_inst) |*col_ptr| col_ptr.deinit();

                const upg_rc = try executeUpgradeSubcommand(
                    allocator,
                    io,
                    environ_map,
                    &source_map,
                    &interner,
                    &sink,
                    exec_info,
                    stdout_style,
                    stderr_style,
                    stdout_writer,
                    stderr_writer,
                    if (upg_collector_inst != null) &upg_collector_inst.? else null,
                    eff_max_errors,
                );
                if (upg_collector_inst) |*col_ptr| {
                    try col_ptr.emitOuterSinkIncremental(&sink, &source_map, &interner);
                    try col_ptr.finish(io, upg_rc != 0);
                } else if (upg_rc != 0 and is_upg_explain_or_list and exec_info.diag_format.isMachineFormat()) {
                    var exp_upg_col = MachineOutputCollector.init(
                        allocator,
                        io,
                        exec_info.diag_format,
                        "upgrade",
                        stdout_writer,
                        &source_map,
                        &interner,
                        eff_max_errors,
                        null,
                    );
                    defer exp_upg_col.deinit();
                    try exp_upg_col.emitOuterSinkIncremental(&sink, &source_map, &interner);
                    try exp_upg_col.finish(io, true);
                }
                return upg_rc;
            }
            if (exec_info.subcommand == .fmt) {
                var fmt_bundle_opt: ?pkg_manifest.WorkspaceManifestBundle = null;
                defer if (fmt_bundle_opt) |*b_ptr| b_ptr.deinit();
                var effective_fmt_cfg = pkg_manifest.FmtConfig{};
                var fmt_root_dir: []const u8 = ".";

                const probe_start_dir: []const u8 = if (exec_info.positional_args.len > 0) blk_probe: {
                    const first_arg = exec_info.positional_args[0];
                    if (std.mem.endsWith(u8, first_arg, ".cx")) {
                        break :blk_probe std.fs.path.dirname(first_arg) orelse ".";
                    }
                    break :blk_probe first_arg;
                } else ".";

                if (try discoverNearestManifestFromDirUpward(allocator, io, probe_start_dir)) |anc_toml_cfg| {
                    defer allocator.free(anc_toml_cfg);
                    if (try loadSourceFileIntoVfs(io, &source_map, anc_toml_cfg, &sink)) |toml_fid| {
                        const fmt_target_cfg = symbol_resolver.CfgEnv.fromTargetSpec(codegen_abi.TargetSpec.host(), false);
                        fmt_bundle_opt = try pkg_manifest.loadWorkspaceManifestBundle(
                            io,
                            allocator,
                            &interner,
                            anc_toml_cfg,
                            toml_fid,
                            &fmt_target_cfg,
                            &sink,
                        );
                        if (sink.hasErrors()) {
                            try DiagnosticRenderer.init(&source_map, &interner, stderr_style).renderAll(
                                stderr_writer,
                                &sink,
                            );
                            return 1;
                        }
                        if (fmt_bundle_opt) |*loaded_b| {
                            effective_fmt_cfg = loaded_b.root_manifest.fmt;
                            fmt_root_dir = loaded_b.workspace_root_dir;
                        }
                    }
                } else {
                    _ = try pkg_manifest.checkStrayToolConfigDotfiles(
                        io,
                        probe_start_dir,
                        .none,
                        &sink,
                    );
                    if (sink.hasErrors()) {
                        try DiagnosticRenderer.init(&source_map, &interner, stderr_style).renderAll(
                            stderr_writer,
                            &sink,
                        );
                        return 1;
                    }
                }

                var expanded_fmt_paths: std.ArrayListUnmanaged([]u8) = .empty;
                defer {
                    for (expanded_fmt_paths.items) |owned_p| allocator.free(owned_p);
                    expanded_fmt_paths.deinit(allocator);
                }
                var expanded_from_dir_flags: std.ArrayListUnmanaged(bool) = .empty;
                defer expanded_from_dir_flags.deinit(allocator);

                if (exec_info.positional_args.len == 0) {
                    if (try discoverNearestManifestUpward(allocator, io)) |anc_toml| {
                        defer allocator.free(anc_toml);
                        _ = try collectDirectoryCxPaths(
                            allocator,
                            io,
                            std.fs.path.dirname(anc_toml) orelse ".",
                            &expanded_fmt_paths,
                        );
                    } else {
                        _ = try collectDirectoryCxPaths(allocator, io, ".", &expanded_fmt_paths);
                    }
                    try expanded_from_dir_flags.appendNTimes(allocator, true, expanded_fmt_paths.items.len);
                    if (expanded_fmt_paths.items.len == 0) {
                        try emitMissingCliArgDiagnostic(
                            &sink,
                            "no `.cx` source files found in current directory to format",
                            "help: pass a `.cx` source file or directory to `corex fmt`",
                        );
                        try DiagnosticRenderer.init(&source_map, &interner, stderr_style).renderAll(
                            stderr_writer,
                            &sink,
                        );
                        return 1;
                    }
                } else {
                    for (exec_info.positional_args) |raw_arg| {
                        const prev_len = expanded_fmt_paths.items.len;
                        if (!(try collectDirectoryCxPaths(allocator, io, raw_arg, &expanded_fmt_paths))) {
                            if (!std.mem.endsWith(u8, raw_arg, ".cx")) {
                                try sink.emit(.{
                                    .code = .e0001_unknown_cli_flag,
                                    .severity = .err,
                                    .message = try std.fmt.allocPrint(
                                        sink.arena.asAllocator(),
                                        "unsupported input `{s}` for `corex fmt`; expected `.cx` file or directory",
                                        .{raw_arg},
                                    ),
                                });
                                continue;
                            }
                            const duped_arg = try allocator.dupe(u8, raw_arg);
                            errdefer allocator.free(duped_arg);
                            try expanded_fmt_paths.append(allocator, duped_arg);
                            try expanded_from_dir_flags.append(allocator, false);
                        } else {
                            try expanded_from_dir_flags.appendNTimes(
                                allocator,
                                true,
                                expanded_fmt_paths.items.len - prev_len,
                            );
                        }
                    }
                    if (sink.hasErrors()) {
                        try DiagnosticRenderer.init(&source_map, &interner, stderr_style).renderAll(
                            stderr_writer,
                            &sink,
                        );
                        return 1;
                    }
                }

                var own_pkg_by_dir: std.StringHashMapUnmanaged(?[]u8) = .empty;
                defer {
                    var pkg_iter = own_pkg_by_dir.iterator();
                    while (pkg_iter.next()) |entry| {
                        allocator.free(entry.key_ptr.*);
                        if (entry.value_ptr.*) |pkg_str| allocator.free(pkg_str);
                    }
                    own_pkg_by_dir.deinit(allocator);
                }

                var has_unformatted_or_error = false;
                var rel_scratch: [1024]u8 = undefined;
                for (expanded_fmt_paths.items, expanded_from_dir_flags.items) |file_arg, is_dir_walk_file| {
                    if (is_dir_walk_file) {
                        const real_file_opt = std.Io.Dir.cwd().realPathFileAlloc(io, file_arg, allocator) catch null;
                        defer if (real_file_opt) |real_f| allocator.free(real_f);
                        const rel_posix = computePosixRelativePath(
                            real_file_opt orelse file_arg,
                            fmt_root_dir,
                            &rel_scratch,
                        );
                        if (effective_fmt_cfg.isFileExcluded(rel_posix)) continue;
                    }

                    const raw_source = std.Io.Dir.cwd().readFileAlloc(
                        io,
                        file_arg,
                        allocator,
                        .limited(vfs.MAX_SOURCE_FILE_BYTES),
                    ) catch {
                        try sink.emit(.{
                            .code = .e0004_source_file_io_error,
                            .severity = .err,
                            .message = try std.fmt.allocPrint(
                                sink.arena.asAllocator(),
                                "failed to open or read source file `{s}`",
                                .{file_arg},
                            ),
                        });
                        continue;
                    };
                    defer allocator.free(raw_source);

                    if (!effective_fmt_cfg.check_generated and lint_filter.isGeneratedSource(raw_source)) {
                        continue;
                    }

                    const file_id = try source_map.setOverlay(file_arg, raw_source, .root);
                    _ = try source_map.getLineIndex(file_id);

                    const dir_key = std.fs.path.dirname(file_arg) orelse ".";
                    const own_pkg_opt: ?[]const u8 = if (own_pkg_by_dir.get(dir_key)) |cached_pkg|
                        cached_pkg
                    else blk_discover: {
                        const discovered = try fmt_engine.discoverNearestOwnPkgSnakeAlloc(allocator, io, file_arg);
                        errdefer if (discovered) |pkg_buf| allocator.free(pkg_buf);
                        const owned_dir_key = try allocator.dupe(u8, dir_key);
                        errdefer allocator.free(owned_dir_key);
                        try own_pkg_by_dir.put(allocator, owned_dir_key, discovered);
                        break :blk_discover discovered;
                    };

                    var fmt_res = try fmt_engine.formatSourceWithOptions(
                        allocator,
                        raw_source,
                        file_id,
                        .{
                            .is_fix_mode = exec_info.is_fix_mode,
                            .own_pkg_name = own_pkg_opt,
                        },
                    );
                    defer fmt_res.deinit(allocator);

                    if (fmt_res.has_syntax_errors) {
                        has_unformatted_or_error = true;
                        var err_msg_buf: [512]u8 = undefined;
                        const err_msg = std.fmt.bufPrint(
                            &err_msg_buf,
                            "syntax errors in {s}",
                            .{file_arg},
                        ) catch file_arg;
                        try stderr_style.writeStatusHeader(
                            stderr_writer,
                            .err,
                            Glyphs.FAILURE,
                            "fmt",
                            err_msg,
                        );
                        try stderr_writer.writeByte('\n');
                        continue;
                    }

                    if (fmt_res.is_changed) {
                        if (exec_info.is_check_only) {
                            has_unformatted_or_error = true;
                            try stderr_style.writeStatusHeader(
                                stderr_writer,
                                .err,
                                Glyphs.FAILURE,
                                "fmt --check",
                                file_arg,
                            );
                            try stderr_writer.writeByte('\n');
                        } else {
                            codegen_abi.writeArtifactAtomic(
                                io,
                                allocator,
                                file_arg,
                                fmt_res.formatted_text,
                            ) catch |write_err| switch (write_err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => {
                                    try sink.emit(.{
                                        .code = .e0004_source_file_io_error,
                                        .severity = .err,
                                        .message = try std.fmt.allocPrint(
                                            sink.arena.asAllocator(),
                                            "failed to write formatted source file `{s}`",
                                            .{file_arg},
                                        ),
                                    });
                                    continue;
                                },
                            };
                        }
                    }
                }
                if (sink.hasErrors()) {
                    try DiagnosticRenderer.init(&source_map, &interner, stderr_style).renderAll(
                        stderr_writer,
                        &sink,
                    );
                    return 1;
                }
                if (has_unformatted_or_error) {
                    return 1;
                }
                try stdout_style.writeStatusHeader(
                    stdout_writer,
                    .success,
                    Glyphs.SUCCESS,
                    exec_info.subcommand.asName(),
                    "CoreX source files formatted canonically",
                );
                try stdout_writer.writeByte('\n');
                return 0;
            }

            var effective_exec_info = exec_info;
            var input_positional = if (exec_info.subcommand == .run)
                exec_info.positional_args[0..exec_info.pre_dash_arg_count]
            else
                exec_info.positional_args;

            // Extract optional space-separated `[pkg] [cap]` selectors after bare `--explain-caps`:
            if (effective_exec_info.subcommand == .check and
                effective_exec_info.is_explain_caps and
                effective_exec_info.explain_caps_pkg == null and
                effective_exec_info.explain_caps_cap == null and
                input_positional.len > 0 and
                isExplainCapsSelectorToken(io, input_positional[0]))
            {
                const sel0 = input_positional[0];
                if (input_positional.len > 1 and isExplainCapsSelectorToken(io, input_positional[1])) {
                    effective_exec_info.explain_caps_pkg = sel0;
                    effective_exec_info.explain_caps_cap = input_positional[1];
                    input_positional = input_positional[2..];
                } else if (pkg_manifest.MANIFEST_CAPABILITY_MAP.has(sel0) or std.mem.eql(u8, sel0, "unsafe")) {
                    effective_exec_info.explain_caps_cap = sel0;
                    input_positional = input_positional[1..];
                } else {
                    effective_exec_info.explain_caps_pkg = sel0;
                    input_positional = input_positional[1..];
                }
            }

            var collector_inst: ?MachineOutputCollector = if (effective_exec_info.diag_format.isMachineFormat())
                MachineOutputCollector.init(
                    allocator,
                    io,
                    effective_exec_info.diag_format,
                    effective_exec_info.subcommand.asName(),
                    stdout_writer,
                    &source_map,
                    &interner,
                    eff_max_errors,
                    effective_exec_info.sim_seed,
                )
            else
                null;
            defer if (collector_inst) |*col_ptr| col_ptr.deinit();
            const collector_opt: ?*MachineOutputCollector = if (collector_inst != null) &collector_inst.? else null;

            if (try rejectForbiddenUpdateSnapshots(&sink, effective_exec_info, environ_map, false)) {
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    &source_map,
                    &interner,
                    outer_diag_renderer,
                    stderr_writer,
                    &sink,
                    eff_max_errors,
                );
                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
            }

            if (try tryExecutePackageOrScriptMode(
                allocator,
                io,
                environ_map,
                &source_map,
                &interner,
                &sink,
                effective_exec_info,
                input_positional,
                stdout_style,
                stderr_style,
                stdout_writer,
                stderr_writer,
                collector_opt,
                eff_max_errors,
            )) |pkg_exit_code| {
                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, pkg_exit_code);
            }

            var expanded_paths: std.ArrayListUnmanaged([]u8) = .empty;
            defer {
                for (expanded_paths.items) |owned_p| allocator.free(owned_p);
                expanded_paths.deinit(allocator);
            }
            if (input_positional.len == 0) {
                if (effective_exec_info.subcommand == .check or
                    effective_exec_info.subcommand == .@"test" or
                    effective_exec_info.subcommand == .bench)
                {
                    _ = try collectDirectoryCxPaths(allocator, io, ".", &expanded_paths);
                }
                if (expanded_paths.items.len == 0) {
                    try emitMissingCliArgDiagnostic(
                        &sink,
                        "no `corex.toml` manifest or `.cx` source files found in current directory",
                        "help: pass a `.cx` source file, `corex.toml` manifest, or directory",
                    );
                    try flushOuterCliSink(
                        allocator,
                        collector_opt,
                        &source_map,
                        &interner,
                        outer_diag_renderer,
                        stderr_writer,
                        &sink,
                        eff_max_errors,
                    );
                    return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                }
            } else {
                for (input_positional) |raw_arg| {
                    const is_dir_allowed = effective_exec_info.subcommand == .check or
                        effective_exec_info.subcommand == .@"test" or
                        effective_exec_info.subcommand == .bench;
                    if (!is_dir_allowed or !(try collectDirectoryCxPaths(allocator, io, raw_arg, &expanded_paths))) {
                        const duped_arg = try allocator.dupe(u8, raw_arg);
                        errdefer allocator.free(duped_arg);
                        try expanded_paths.append(allocator, duped_arg);
                    }
                }
            }

            var cx_file_ids: std.ArrayListUnmanaged(mem.FileId) = .empty;
            defer cx_file_ids.deinit(allocator);
            var cx_file_paths: std.ArrayListUnmanaged([]const u8) = .empty;
            defer cx_file_paths.deinit(allocator);
            var embed_sandbox_root: []const u8 = ".";

            for (expanded_paths.items) |file_arg| {
                if (!std.mem.endsWith(u8, file_arg, ".cx")) {
                    try sink.emit(.{
                        .code = .e0001_unknown_cli_flag,
                        .severity = .err,
                        .message = try std.fmt.allocPrint(
                            sink.arena.asAllocator(),
                            "unsupported input `{s}`; expected a `.cx` source file, `corex.toml` manifest, or directory",
                            .{file_arg},
                        ),
                    });
                    continue;
                }
                const file_id = (try loadSourceFileIntoVfs(io, &source_map, file_arg, &sink)) orelse continue;
                if (cx_file_ids.items.len == 0) {
                    embed_sandbox_root = std.fs.path.dirname(file_arg) orelse ".";
                }
                try cx_file_ids.append(allocator, file_id);
                try cx_file_paths.append(allocator, file_arg);
            }
            if (sink.hasErrors()) {
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    &source_map,
                    &interner,
                    outer_diag_renderer,
                    stderr_writer,
                    &sink,
                    eff_max_errors,
                );
                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
            }
            if (cx_file_ids.items.len == 0) {
                try emitMissingCliArgDiagnostic(
                    &sink,
                    "no `.cx` source files found in specified target",
                    "help: pass a `.cx` source file or a directory containing `.cx` modules",
                );
                try flushOuterCliSink(
                    allocator,
                    collector_opt,
                    &source_map,
                    &interner,
                    outer_diag_renderer,
                    stderr_writer,
                    &sink,
                    eff_max_errors,
                );
                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
            }

            if (isCompileSubcommand(effective_exec_info.subcommand) and cx_file_ids.items.len > 0) {
                const standalone_stem = std.fs.path.stem(cx_file_paths.items[0]);
                if (collector_opt) |col_ptr| {
                    try col_ptr.setMetadata(standalone_stem, embed_sandbox_root, null);
                }
                if (effective_exec_info.subcommand == .check) {
                    _ = try pkg_manifest.checkStrayToolConfigDotfiles(
                        io,
                        embed_sandbox_root,
                        .none,
                        &sink,
                    );
                    if (sink.hasErrors()) {
                        try flushOuterCliSink(
                            allocator,
                            collector_opt,
                            &source_map,
                            &interner,
                            outer_diag_renderer,
                            stderr_writer,
                            &sink,
                            eff_max_errors,
                        );
                        return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                    }
                }
                var db = try query_db.CompilerDb.init(allocator);
                defer db.deinit();
                db.setMaxErrors(eff_max_errors);
                db.setVfsSourceMap(&source_map);
                db.setSastStrict(effective_exec_info.is_sast_strict);
                if (effective_exec_info.is_internal_core) {
                    try db.setInternalCore(true);
                }
                db.setIncludeTests(
                    effective_exec_info.subcommand == .@"test" or effective_exec_info.subcommand == .bench,
                );
                db.setFuzzInstrumented(effective_exec_info.is_fuzz_enabled);
                db.setSimMode(
                    effective_exec_info.subcommand == .@"test" and
                        (effective_exec_info.is_sim_mode or effective_exec_info.sim_seed != null or
                            effective_exec_info.sim_seeds != null or effective_exec_info.is_sim_strict or
                            effective_exec_info.is_check_determinism),
                );
                db.setComptimeStepLimit(effective_exec_info.comptime_step_limit);
                db.setEmbedSandbox(embed_sandbox_root, null);
                db.setEmbedIo(io);
                if (effective_exec_info.target_spec) |explicit_target| {
                    db.setTargetSpec(explicit_target);
                }
                db.setCliLintFilter(effective_exec_info.cli_lint_filter);
                try db.setExplicitLintTargetFiles(cx_file_ids.items);

                const is_all_core_targets = areAllCoreKernelTargetPaths(cx_file_paths.items);
                const stdlib_repo_prefix = try registerWorkspaceCoreModuleWithOptions(
                    allocator,
                    io,
                    &source_map,
                    &db,
                    is_all_core_targets,
                    false,
                );
                defer if (stdlib_repo_prefix) |owned_pfx| allocator.free(owned_pfx);

                try db.setPackageSourceRoot(.root, embed_sandbox_root);
                for (cx_file_ids.items, cx_file_paths.items) |cx_fid, cx_path| {
                    const seed_pkg: vfs.PackageId = if (db.getFilePackageId(cx_fid) == .std_core or
                        (effective_exec_info.is_internal_core and isStdCoreTargetPath(cx_path)))
                        .std_core
                    else
                        .root;
                    _ = try mountSeedFileIntoDb(
                        &source_map,
                        &db,
                        cx_fid,
                        cx_path,
                        .low,
                        seed_pkg,
                        isCoreKernelTargetPath(cx_path),
                    );
                }
                try db.discoverAndMountReachableUseGraph(cx_file_ids.items, .{
                    .io = io,
                    .vfs_map = &source_map,
                    .stdlib_repo_prefix = stdlib_repo_prefix,
                    .default_durability = .low,
                });

                var explicit_lint_files: std.ArrayListUnmanaged(mem.FileId) = .empty;
                defer explicit_lint_files.deinit(allocator);
                if (cx_file_ids.items.len > 0) {
                    try db.collectExplicitModSubtreeFiles(cx_file_ids.items, &explicit_lint_files);
                }
                try db.setExplicitLintTargetFiles(explicit_lint_files.items);
                if (explicit_lint_files.items.len > cx_file_ids.items.len) {
                    try db.discoverAndMountReachableUseGraph(explicit_lint_files.items, .{
                        .io = io,
                        .vfs_map = &source_map,
                        .stdlib_repo_prefix = stdlib_repo_prefix,
                        .default_durability = .low,
                    });
                }

                var check_fix_report: ?check_audit.CheckFixReport =
                    if (effective_exec_info.subcommand == .check and effective_exec_info.is_fix_mode)
                        try check_audit.applyCheckFixesOnDb(allocator, &db, .{
                            .io = io,
                            .vfs = &source_map,
                            .is_writing_to_disk = true,
                            .allow_unsafe_fixes = effective_exec_info.allow_unsafe_fixes,
                            .candidate_files = explicit_lint_files.items,
                            .fix_code_bitset = if (effective_exec_info.has_fix_code_filter)
                                effective_exec_info.fix_code_bitset
                            else
                                null,
                            .collect_applied_audit_diags = collector_opt != null,
                        })
                    else
                        null;
                defer if (check_fix_report) |*fix_rep_mut| fix_rep_mut.deinit(allocator);
                if (collector_opt) |col_ptr| {
                    if (check_fix_report) |fix_rep| {
                        try col_ptr.emitFixedAuditDiags(
                            fix_rep.applied_audit_entries.items,
                            &source_map,
                            &db.interner,
                            fix_rep.applied_fix_count,
                        );
                    }
                }

                const diag_renderer = DiagnosticRenderer.init(&source_map, &interner, stderr_style);
                const mod_diag = try verifyAndRenderModuleDiagnosticsWithWarnings(
                    allocator,
                    &db,
                    cx_file_ids.items,
                    diag_renderer,
                    stderr_writer,
                    effective_exec_info.subcommand == .check,
                    collector_opt,
                    eff_max_errors,
                );
                if (mod_diag.has_errors and
                    !(effective_exec_info.subcommand == .check and
                        (effective_exec_info.is_check_caps or effective_exec_info.is_explain_caps)))
                {
                    return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                }

                switch (effective_exec_info.subcommand) {
                    .check => {
                        var has_caps_escalation = false;
                        if (effective_exec_info.is_check_caps) {
                            var scratch_caps = std.Io.Writer.Allocating.init(allocator);
                            defer scratch_caps.deinit();
                            const caps_writer = if (collector_opt != null) &scratch_caps.writer else stdout_writer;
                            const audit_rep = try check_audit.renderCapabilityAuditTable(
                                allocator,
                                &db,
                                caps_writer,
                                .{
                                    .style_config = stdout_style,
                                    .standalone_files = cx_file_ids.items,
                                    .standalone_label = standalone_stem,
                                    .has_contract_errors = mod_diag.has_errors,
                                },
                            );
                            if (audit_rep.has_escalation) has_caps_escalation = true;
                        }
                        if (effective_exec_info.is_explain_caps) {
                            var explain_sink = DiagnosticSink.initWithLimit(allocator, eff_max_errors);
                            defer explain_sink.deinit();
                            var scratch_exp = std.Io.Writer.Allocating.init(allocator);
                            defer scratch_exp.deinit();
                            const exp_writer = if (collector_opt != null) &scratch_exp.writer else stdout_writer;
                            const exp_rep = try check_audit.renderExplainCapsReport(
                                allocator,
                                &db,
                                exp_writer,
                                &explain_sink,
                                .{
                                    .style_config = stdout_style,
                                    .vfs = &source_map,
                                    .standalone_files = cx_file_ids.items,
                                    .standalone_name = standalone_stem,
                                    .target_pkg_arg = effective_exec_info.explain_caps_pkg,
                                    .target_cap_arg = effective_exec_info.explain_caps_cap,
                                },
                            );
                            if (explain_sink.diagnostics.items.len > 0 or explain_sink.truncated_error_count > 0) {
                                try renderOrCollectSinkCapped(
                                    allocator,
                                    collector_opt,
                                    &source_map,
                                    &db.interner,
                                    diag_renderer,
                                    stderr_writer,
                                    &explain_sink,
                                    null,
                                    eff_max_errors,
                                );
                            }
                            if (exp_rep.has_cli_error or explain_sink.hasErrors()) {
                                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                            }
                        }
                        if (mod_diag.has_errors or has_caps_escalation) {
                            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                        }
                        if (effective_exec_info.is_deny_warnings and mod_diag.warning_count > 0) {
                            if (collector_opt == null) {
                                try check_audit.renderDenyWarningsSummary(
                                    stderr_style,
                                    stderr_writer,
                                    mod_diag.warning_count,
                                );
                            }
                            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                        }
                        if (collector_opt != null) {
                            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 0);
                        }
                        if (check_fix_report) |fix_rep| {
                            if (!effective_exec_info.is_check_caps and !effective_exec_info.is_explain_caps) {
                                try check_audit.renderCheckFixSummary(stdout_style, stdout_writer, fix_rep);
                            }
                            return 0;
                        }
                        if (effective_exec_info.is_check_caps or effective_exec_info.is_explain_caps) {
                            return 0;
                        }
                        try stdout_style.writeStatusHeader(
                            stdout_writer,
                            .success,
                            Glyphs.SUCCESS,
                            "check",
                            standalone_stem,
                        );
                        try stdout_writer.writeByte('\n');
                        return 0;
                    },
                    .build => {
                        const active_target = exec_info.target_spec orelse codegen_abi.TargetSpec.host();
                        const has_main = try fileDeclaresMainEntrypoint(&db, cx_file_ids.items[0]);
                        const artifact_kind: codegen_abi.OutputArtifactKind =
                            if (exec_info.is_emit_c or exec_info.is_emit_llvm)
                                .source_text
                            else if (exec_info.is_emit_obj)
                                .object_file
                            else if (has_main or active_target.isFreestandingWasm())
                                .executable
                            else
                                .object_file;

                        const stem = std.fs.path.stem(cx_file_paths.items[0]);
                        const default_ext: []const u8 = switch (artifact_kind) {
                            .source_text => if (exec_info.output_format == .c) ".c" else ".ll",
                            .executable => active_target.executableExtension(),
                            .object_file => active_target.objectExtension(),
                            .static_library => active_target.defaultStaticLibExtension(),
                            .shared_library => active_target.defaultSharedLibExtension(),
                        };
                        const default_out = try std.fmt.allocPrint(
                            allocator,
                            "build/{s}{s}",
                            .{ stem, default_ext },
                        );
                        defer allocator.free(default_out);
                        if (exec_info.output_path == null) {
                            codegen_abi.ensureIgnoredDirectoryMarker(io, allocator, "build");
                        }
                        const final_out_path = exec_info.output_path orelse default_out;

                        const backend = buildConfiguredBackend(
                            exec_info.output_format,
                            active_target,
                            exec_info.is_release_mode,
                            exec_info.is_fuzz_enabled,
                        );
                        var build_art = db.compileModuleArtifact(cx_file_ids.items[0], backend, .{
                            .module_name = stem,
                            .extra_file_ids = cx_file_ids.items[1..],
                            .vfs_source_map = &source_map,
                            .is_dev_got_enabled = false,
                            .artifact_kind = artifact_kind,
                            .link_mode = exec_info.link_mode,
                            .extra_libs = exec_info.extra_libs,
                            .lib_dirs = exec_info.lib_dirs,
                            .output_path = final_out_path,
                            .io = io,
                            .environ_map = environ_map,
                            .diagnostic_sink = &sink,
                        }) catch |comp_err| switch (comp_err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            else => {
                                try renderCompileFailureDiagnostics(
                                    allocator,
                                    &db,
                                    cx_file_ids.items[0],
                                    cx_file_ids.items,
                                    exec_info.is_release_mode,
                                    &sink,
                                    diag_renderer,
                                    stderr_writer,
                                    collector_opt,
                                    eff_max_errors,
                                );
                                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                            },
                        };
                        defer build_art.deinit(allocator);

                        if (collector_opt) |col_ptr| {
                            try col_ptr.recordArtifact(final_out_path, active_target.asTripleStr());
                            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 0);
                        }
                        try stdout_style.writeStatusHeader(
                            stdout_writer,
                            .success,
                            Glyphs.SUCCESS,
                            "build",
                            final_out_path,
                        );
                        try stdout_writer.writeByte('\n');
                        return 0;
                    },
                    .run => {
                        const host_target = exec_info.target_spec orelse codegen_abi.TargetSpec.host();
                        if (!std.meta.eql(host_target.arch, codegen_abi.TargetSpec.host().arch) or
                            !std.meta.eql(host_target.os, codegen_abi.TargetSpec.host().os))
                        {
                            try sink.emit(.{
                                .code = .e0006_invalid_target_triple,
                                .severity = .err,
                                .message = "cannot execute cross-compiled target directly via `corex run`",
                                .notes = &.{"help: use `corex build --target=<triple>` to emit a cross-target binary"},
                            });
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                &source_map,
                                &interner,
                                diag_renderer,
                                stderr_writer,
                                &sink,
                                eff_max_errors,
                            );
                            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                        }

                        const scratch_dir = try std.fmt.allocPrint(
                            allocator,
                            ".zig-cache/cx_run_{d}",
                            .{next_run_scratch_seq.fetchAdd(1, .monotonic)},
                        );
                        defer allocator.free(scratch_dir);
                        defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};

                        const stem = std.fs.path.stem(cx_file_paths.items[0]);
                        const run_artifact_kind: codegen_abi.OutputArtifactKind =
                            if (exec_info.is_emit_obj) .object_file else .executable;
                        const run_ext = if (exec_info.is_emit_obj)
                            host_target.objectExtension()
                        else
                            host_target.executableExtension();
                        const temp_exe_path = try std.fmt.allocPrint(
                            allocator,
                            "{s}/{s}{s}",
                            .{ scratch_dir, stem, run_ext },
                        );
                        defer allocator.free(temp_exe_path);
                        const final_exe_path = exec_info.output_path orelse temp_exe_path;

                        const backend = buildConfiguredBackend(
                            exec_info.output_format,
                            host_target,
                            exec_info.is_release_mode,
                            exec_info.is_fuzz_enabled,
                        );
                        var run_art = db.compileModuleArtifact(cx_file_ids.items[0], backend, .{
                            .module_name = stem,
                            .extra_file_ids = cx_file_ids.items[1..],
                            .vfs_source_map = &source_map,
                            .is_dev_got_enabled = false,
                            .artifact_kind = run_artifact_kind,
                            .link_mode = exec_info.link_mode,
                            .extra_libs = exec_info.extra_libs,
                            .lib_dirs = exec_info.lib_dirs,
                            .output_path = final_exe_path,
                            .io = io,
                            .environ_map = environ_map,
                            .diagnostic_sink = &sink,
                        }) catch |comp_err| switch (comp_err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            else => {
                                try renderCompileFailureDiagnostics(
                                    allocator,
                                    &db,
                                    cx_file_ids.items[0],
                                    cx_file_ids.items,
                                    exec_info.is_release_mode,
                                    &sink,
                                    diag_renderer,
                                    stderr_writer,
                                    collector_opt,
                                    eff_max_errors,
                                );
                                return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                            },
                        };
                        defer run_art.deinit(allocator);

                        if (exec_info.is_emit_obj) {
                            try stdout_style.writeStatusHeader(
                                stdout_writer,
                                .success,
                                Glyphs.SUCCESS,
                                "run",
                                final_exe_path,
                            );
                            try stdout_writer.writeByte('\n');
                            return 0;
                        }

                        var child_argv: std.ArrayListUnmanaged([]const u8) = .empty;
                        defer child_argv.deinit(allocator);
                        try child_argv.append(allocator, final_exe_path);
                        try child_argv.appendSlice(allocator, exec_info.run_args);

                        const child_res = std.process.run(allocator, io, .{
                            .argv = child_argv.items,
                            .environ_map = environ_map,
                        }) catch {
                            try sink.emit(.{
                                .code = .e0007_codegen_backend_failure,
                                .severity = .err,
                                .message = "failed to spawn compiled CoreX executable",
                            });
                            try flushOuterCliSink(
                                allocator,
                                collector_opt,
                                &source_map,
                                &interner,
                                diag_renderer,
                                stderr_writer,
                                &sink,
                                eff_max_errors,
                            );
                            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 1);
                        };
                        defer allocator.free(child_res.stdout);
                        defer allocator.free(child_res.stderr);

                        if (child_res.stdout.len > 0) try stdout_writer.writeAll(child_res.stdout);
                        if (child_res.stderr.len > 0) try stderr_writer.writeAll(child_res.stderr);
                        return switch (child_res.term) {
                            .exited => |status_code| status_code,
                            else => if (builtin.os.tag == .windows) 101 else 134,
                        };
                    },
                    .@"test", .bench => {
                        const suite_rc = try executeCxTestOrBenchSuite(
                            allocator,
                            io,
                            environ_map,
                            &source_map,
                            &db,
                            &sink,
                            effective_exec_info,
                            cx_file_ids.items,
                            explicit_lint_files.items,
                            standalone_stem,
                            embed_sandbox_root,
                            effective_exec_info.extra_libs,
                            areAllCoreKernelTargetPaths(cx_file_paths.items),
                            diag_renderer,
                            stdout_style,
                            stdout_writer,
                            stderr_writer,
                            collector_opt,
                            eff_max_errors,
                        );
                        return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, suite_rc);
                    },
                    else => {},
                }
            }
            return try finishWithExit(collector_opt, io, &sink, &source_map, &interner, 0);
        },
    }
}

// ---------------------------------------- MAIN -----------------------------------------

comptime {
    @setEvalBranchQuota(10_000);
    std.debug.assert(SUBCOMMANDS.len == 11);
    std.debug.assert(CLI_SUBCOMMANDS.len == SUBCOMMANDS.len);
    std.debug.assert(SUBCOMMAND_NAME_MAP.keys().len == SUBCOMMANDS.len);
    for (SUBCOMMANDS, 0..) |descriptor, i| {
        std.debug.assert(@backingInt(descriptor.id) == i);
        std.debug.assert(SubcommandId.fromName(descriptor.name) == descriptor.id);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, SUBCOMMANDS[i - 1].name, descriptor.name) == .lt);
        }
    }
    for (GLOBAL_FLAGS, 0..) |flag_desc, i| {
        std.debug.assert(@backingInt(flag_desc.id) == i);
    }
    std.debug.assert(BUILD_FLAGS.len == 2);
    for (BUILD_FLAGS, 0..) |bld_desc, i| {
        std.debug.assert(@backingInt(bld_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, BUILD_FLAGS[i - 1].long_flag, bld_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(DOC_FLAGS.len == 7);
    for (DOC_FLAGS, 0..) |doc_desc, i| {
        std.debug.assert(@backingInt(doc_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, DOC_FLAGS[i - 1].long_flag, doc_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(FMT_FLAGS.len == 3);
    for (FMT_FLAGS, 0..) |fmt_desc, i| {
        std.debug.assert(@backingInt(fmt_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, FMT_FLAGS[i - 1].long_flag, fmt_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(INIT_FLAGS.len == 1);
    for (INIT_FLAGS, 0..) |init_desc, i| {
        std.debug.assert(@backingInt(init_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, INIT_FLAGS[i - 1].long_flag, init_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(CHECK_FLAGS.len == 11);
    for (CHECK_FLAGS, 0..) |chk_desc, i| {
        std.debug.assert(@backingInt(chk_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, CHECK_FLAGS[i - 1].long_flag, chk_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(UPGRADE_FLAGS.len == 8);
    for (UPGRADE_FLAGS, 0..) |upg_desc, i| {
        std.debug.assert(@backingInt(upg_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, UPGRADE_FLAGS[i - 1].long_flag, upg_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(LSP_FLAGS.len == 2);
    for (LSP_FLAGS, 0..) |lsp_desc, i| {
        std.debug.assert(@backingInt(lsp_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, LSP_FLAGS[i - 1].long_flag, lsp_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(TEST_FLAGS.len == 16);
    for (TEST_FLAGS, 0..) |tst_desc, i| {
        std.debug.assert(@backingInt(tst_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, TEST_FLAGS[i - 1].long_flag, tst_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(BENCH_FLAGS.len == 9);
    for (BENCH_FLAGS, 0..) |bench_desc, i| {
        std.debug.assert(@backingInt(bench_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, BENCH_FLAGS[i - 1].long_flag, bench_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(TRANSLATE_C_FLAGS.len == 5);
    for (TRANSLATE_C_FLAGS, 0..) |tc_desc, i| {
        std.debug.assert(@backingInt(tc_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, TRANSLATE_C_FLAGS[i - 1].long_flag, tc_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(COMPILE_FLAGS.len == 26);
    for (COMPILE_FLAGS, 0..) |comp_desc, i| {
        std.debug.assert(@backingInt(comp_desc.id) == i);
        if (i > 0) {
            std.debug.assert(std.mem.order(u8, COMPILE_FLAGS[i - 1].long_flag, comp_desc.long_flag) == .lt);
        }
    }
    std.debug.assert(upgrade_rules.UPGRADE_RULE_COUNT == 49);
    std.debug.assert(diag.DIAGNOSTIC_LINT_CATALOG.len == 64);
}

test "test_cli_router_subcommands_flags_and_typo_suggestions" {
    try std.testing.expectEqual(@as(usize, 11), CLI_SUBCOMMANDS.len);
    try std.testing.expectEqual(@as(usize, 2), BUILD_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 11), CHECK_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 7), DOC_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 1), INIT_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 8), UPGRADE_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 2), LSP_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 5), TRANSLATE_C_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 16), TEST_FLAGS.len);
    try std.testing.expectEqual(@as(usize, 26), COMPILE_FLAGS.len);
    try std.testing.expectEqualStrings("build", suggestSubcommand("biuld").?);
    try std.testing.expectEqualStrings("check", suggestSubcommand("chck").?);
    try std.testing.expectEqualStrings("translate-c", suggestSubcommand("translate-x").?);
    try std.testing.expectEqualStrings("--help", suggestGlobalFlag("--hlp").?);
    try std.testing.expectEqualStrings("--version", suggestGlobalFlag("--verison").?);
    try std.testing.expectEqualStrings("--internal-core", suggestFlagForSubcommand("--internal-cor", .build).?);
    try std.testing.expectEqualStrings("--include-dir", suggestFlagForSubcommand("--include-dr", .translate_c).?);

    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();
    const parsed = try parseArgs(&.{ "--color=never", "check", "main.cx" }, &sink);
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expectEqual(ColorMode.never, parsed.color_mode);
    try std.testing.expect(!parsed.is_internal_core);
    try std.testing.expectEqual(SubcommandId.check, parsed.action.execute_subcommand.subcommand);
    try std.testing.expectEqual(@as(usize, 1), parsed.action.execute_subcommand.positional_args.len);

    const parsed_core = try parseArgs(&.{ "check", "--internal-core", "core/lib.cx" }, &sink);
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expect(parsed_core.is_internal_core);
    try std.testing.expect(parsed_core.action.execute_subcommand.is_internal_core);

    // Phase 10 `FMT_FLAGS`, `CHECK_FLAGS`, `UPGRADE_FLAGS`, and `LSP_FLAGS` typo hints & parsing:
    try std.testing.expectEqual(@as(usize, 3), FMT_FLAGS.len);
    try std.testing.expectEqualStrings("--check", suggestFlagForSubcommand("--chck", .fmt).?);
    try std.testing.expectEqualStrings("--fix", suggestFlagForSubcommand("--fx", .fmt).?);
    try std.testing.expectEqualStrings("--internal-core", suggestFlagForSubcommand("--internal-cor", .fmt).?);
    try std.testing.expectEqualStrings("--internal-core", suggestFlagForSubcommand("--internal-cor", .upgrade).?);
    try std.testing.expectEqualStrings("--accept-caps", suggestFlagForSubcommand("--accept-cap", .upgrade).?);
    try std.testing.expectEqualStrings("--explain", suggestFlagForSubcommand("--explan", .upgrade).?);
    try std.testing.expectEqualStrings("--deny-warnings", suggestFlagForSubcommand("--deny-warning", .check).?);
    try std.testing.expectEqualStrings("--explain-caps", suggestFlagForSubcommand("--explain-cap", .check).?);
    try std.testing.expectEqualStrings("--stdio", suggestFlagForSubcommand("--stdi", .lsp).?);

    const parsed_fmt = try parseArgs(&.{ "fmt", "--check", "--fix", "--internal-core" }, &sink);
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expect(parsed_fmt.is_check_only);
    try std.testing.expect(parsed_fmt.is_fix_mode);
    try std.testing.expect(parsed_fmt.is_internal_core);

    const parsed_chk10 = try parseArgs(
        &.{ "check", "--caps", "--deny-warnings", "--fix", "--explain-caps=my-pkg,net" },
        &sink,
    );
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expect(parsed_chk10.is_check_caps);
    try std.testing.expect(parsed_chk10.is_deny_warnings);
    try std.testing.expect(parsed_chk10.is_fix_mode);
    try std.testing.expect(parsed_chk10.is_explain_caps);
    try std.testing.expectEqualStrings("my-pkg", parsed_chk10.explain_caps_pkg.?);
    try std.testing.expectEqualStrings("net", parsed_chk10.explain_caps_cap.?);

    const parsed_upg10 = try parseArgs(
        &.{ "upgrade", "--check", "--rule=UR-21-00", "--accept-caps=net,unsafe_op" },
        &sink,
    );
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expect(parsed_upg10.is_check_only);
    try std.testing.expectEqualStrings("UR-21-00", parsed_upg10.upgrade_rule_csv.?);
    try std.testing.expect(parsed_upg10.has_accept_caps);
    try std.testing.expectEqualStrings("net,unsafe_op", parsed_upg10.accept_caps_csv.?);

    const parsed_lsp10 = try parseArgs(&.{ "lsp", "--stdio", "--internal-core" }, &sink);
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expect(parsed_lsp10.is_lsp_stdio);
    try std.testing.expect(parsed_lsp10.is_internal_core);

    const parsed_pkg = try parseArgs(&.{
        "build",
        "-F",
        "tls,json",
        "--frozen",
        "--no-default-features",
        "--verify-checksums",
        "--manifest-path=corex.toml",
    }, &sink);
    try std.testing.expect(!sink.hasErrors());
    try std.testing.expectEqual(@as(usize, 2), parsed_pkg.features.len);
    try std.testing.expectEqualStrings("tls", parsed_pkg.features[0]);
    try std.testing.expectEqualStrings("json", parsed_pkg.features[1]);
    try std.testing.expect(parsed_pkg.is_frozen);
    try std.testing.expect(parsed_pkg.is_locked);
    try std.testing.expect(parsed_pkg.is_offline);
    try std.testing.expect(parsed_pkg.has_no_default_features);
    try std.testing.expect(parsed_pkg.is_verifying_checksums);
    try std.testing.expectEqualStrings("corex.toml", parsed_pkg.manifest_path.?);

    // Passing `--check` to a non-`fmt` subcommand emits `E0001`:
    var err_sink = DiagnosticSink.init(std.testing.allocator);
    defer err_sink.deinit();
    const invalid_cmd = try parseArgs(&.{ "build", "--check" }, &err_sink);
    try std.testing.expect(err_sink.hasErrors());
    try std.testing.expectEqual(CommandAction.invalid, invalid_cmd.action);
}

test "test_cli_router_package_mode_mount_cxtree_lockfile_and_frozen_check" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    const scratch_dir = ".zig-cache/test_cli_pkg_mode_e2e";
    std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};
    defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};

    const reg_dir = scratch_dir ++ "/reg";
    const home_dir = scratch_dir ++ "/home";
    const proj_dir = scratch_dir ++ "/proj";
    try std.Io.Dir.cwd().createDirPath(io, reg_dir ++ "/co/re");
    try std.Io.Dir.cwd().createDirPath(io, reg_dir ++ "/packages/corex-math-1.2.0/src");
    try std.Io.Dir.cwd().createDirPath(io, home_dir);
    try std.Io.Dir.cwd().createDirPath(io, proj_dir ++ "/src");

    // External dependency with both root `pub struct Vec2` (`src/lib.cx`) and sibling module `src/ops.cx`:
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = reg_dir ++ "/packages/corex-math-1.2.0/src/lib.cx",
        .data = "pub struct Vec2 {\n    pub x: i32,\n    pub y: i32,\n}\n",
    });
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = reg_dir ++ "/packages/corex-math-1.2.0/src/ops.cx",
        .data = "use pkg.Vec2;\npub fn sum_vec(val: Vec2): i32 => val.x + val.y;\n",
    });
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = reg_dir ++ "/co/re/corex-math",
        .data = "{\"name\":\"corex-math\",\"vers\":\"1.2.0\",\"deps\":[],\"features\":{\"default\":[]}}\n",
    });

    const manifest_path = proj_dir ++ "/corex.toml";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = manifest_path,
        .data = "[package]\nname = \"calc-cli\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\ncorex-math = \"^1.0.0\"\n",
    });
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = proj_dir ++ "/src/main.cx",
        .data = "use corex_math.Vec2;\n" ++
            "use corex_math/ops.sum_vec;\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    let pt = Vec2 { x: 19, y: 23 };\n" ++
            "    return sum_vec(pt);\n" ++
            "}\n",
    });

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);
    try env_map.put("COREX_REGISTRY_DIR", reg_dir);

    var out_buf: [4096]u8 = undefined;
    var err_buf: [4096]u8 = undefined;
    var out_writer = std.Io.Writer.fixed(&out_buf);
    var err_writer = std.Io.Writer.fixed(&err_buf);
    const mp_flag = "--manifest-path=" ++ manifest_path;

    // [1] Unlocked `corex check` resolves `corex-math 1.2.0`, mounts `.cxtree`, verifies `use pkg.Vec2`, and writes `corex.lock`:
    const exit_check = try runCli(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "check", mp_flag },
        &out_writer,
        &err_writer,
    );
    if (exit_check != 0) {
        std.debug.print("E2E stderr:\n{s}\n", .{err_writer.buffered()});
    }
    try std.testing.expectEqual(@as(u8, 0), exit_check);

    // [2] Subsequent `--frozen` (`--locked` + `--offline`) check with `COREX_REGISTRY_DIR` removed succeeds purely from CAS + `corex.lock`:
    _ = env_map.swapRemove("COREX_REGISTRY_DIR");
    out_writer = std.Io.Writer.fixed(&out_buf);
    err_writer = std.Io.Writer.fixed(&err_buf);
    const exit_frozen = try runCli(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "check", "--frozen", "--verify-checksums", mp_flag },
        &out_writer,
        &err_writer,
    );
    if (exit_frozen != 0) {
        std.debug.print("Frozen stderr:\n{s}\n", .{err_writer.buffered()});
    }
    try std.testing.expectEqual(@as(u8, 0), exit_frozen);
}

test "test_direct_script_invocation_and_dual_lib_bin_scope" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Direct `corex script.cx arg1` and `corex --offline script.cx` route to `.run` with 11 canonical subcommands:
    try std.testing.expectEqual(@as(usize, 11), SUBCOMMANDS.len);
    {
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        const parsed = try parseArgs(&.{ "hello.cx", "user_arg" }, &sink);
        try std.testing.expect(!sink.hasErrors());
        try std.testing.expect(parsed.action == .execute_subcommand);
        try std.testing.expectEqual(SubcommandId.run, parsed.action.execute_subcommand.subcommand);
        try std.testing.expectEqual(@as(usize, 1), parsed.action.execute_subcommand.pre_dash_arg_count);
        try std.testing.expectEqual(@as(usize, 1), parsed.run_args.len);
        try std.testing.expectEqualStrings("user_arg", parsed.run_args[0]);
    }
    {
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        const parsed_off = try parseArgs(&.{ "--offline", "hello.cx" }, &sink);
        try std.testing.expect(!sink.hasErrors());
        try std.testing.expect(parsed_off.is_offline);
        try std.testing.expectEqual(SubcommandId.run, parsed_off.action.execute_subcommand.subcommand);
    }

    // [2] Dual `[lib]` + `[[bin]]` package registers `lib` as `.root` scope (`use pkg.…` & `use <pkg_name>.…`):
    const tmp_root = ".zig-cache/router_dual_lib_bin_test";
    std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    defer std.Io.Dir.cwd().deleteTree(io, tmp_root) catch {};
    const src_dir = tmp_root ++ "/src";
    const home_dir = tmp_root ++ "/home";
    try std.Io.Dir.cwd().createDirPath(io, src_dir);
    try std.Io.Dir.cwd().createDirPath(io, home_dir);

    const manifest_path = tmp_root ++ "/corex.toml";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = manifest_path,
        .data = "[package]\nname = \"dual-demo\"\nversion = \"0.1.0\"\n" ++
            "[lib]\npath = \"src/lib.cx\"\n" ++
            "[[bin]]\nname = \"dual-cli\"\npath = \"src/main.cx\"\n",
    });
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = src_dir ++ "/lib.cx",
        .data = "pub fn answer(): i32 { return 42; }\n",
    });
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = src_dir ++ "/main.cx",
        .data = "use pkg.answer;\nuse dual_demo.answer as named_answer;\n" ++
            "pub fn main(): i32 { return answer() - named_answer(); }\n",
    });

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);

    var out_buf: [4096]u8 = undefined;
    var err_buf: [4096]u8 = undefined;
    var out_writer = std.Io.Writer.fixed(&out_buf);
    var err_writer = std.Io.Writer.fixed(&err_buf);
    const exit_check = try runCli(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "check", "--manifest-path=" ++ manifest_path },
        &out_writer,
        &err_writer,
    );
    if (exit_check != 0) {
        std.debug.print("Dual lib+bin stderr:\n{s}\n", .{err_writer.buffered()});
    }
    try std.testing.expectEqual(@as(u8, 0), exit_check);
}

test "test_cli_check_fix_preserves_script_prefixes_and_atomic_fmt" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    const scratch_dir = ".zig-cache/router_script_check_fix_test";
    std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};
    defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};

    const home_dir = scratch_dir ++ "/home";
    const scripts_dir = scratch_dir ++ "/scripts";
    try std.Io.Dir.cwd().createDirPath(io, home_dir);
    try std.Io.Dir.cwd().createDirPath(io, scripts_dir);

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);

    var out_buf: [4096]u8 = undefined;
    var err_buf: [4096]u8 = undefined;

    // [1] Mode C shebang-only `.cx` script; `corex check --fix` preserves `#!` and rewrites `Option[u8]` -> `u8?`:
    const mode_c_path = scripts_dir ++ "/mode_c_cli.cx";
    const shebang_line = "#!/usr/bin/env corex\n";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = mode_c_path,
        .data = shebang_line ++
            "pub fn main(): i32 {\n" ++
            "    let opt: Option[u8] = .None;\n" ++
            "    _ = opt;\n" ++
            "    return 0;\n" ++
            "}\n",
    });
    {
        var out_writer = std.Io.Writer.fixed(&out_buf);
        var err_writer = std.Io.Writer.fixed(&err_buf);
        const exit_c = try runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "check", "--fix", mode_c_path },
            &out_writer,
            &err_writer,
        );
        try std.testing.expectEqual(@as(u8, 0), exit_c);
        const disk_c = try std.Io.Dir.cwd().readFileAlloc(io, mode_c_path, allocator, .limited(64 * 1024));
        defer allocator.free(disk_c);
        try std.testing.expect(std.mem.startsWith(u8, disk_c, shebang_line));
        try std.testing.expect(std.mem.indexOf(u8, disk_c, "let opt: u8? = .None;") != null);
    }

    // [2] Mode B `#! + ---` script with `use ./helper;`; `corex check --fix` persists both files while keeping `#! + ---`:
    const mode_b_path = scripts_dir ++ "/mode_b_cli.cx";
    const helper_path = scripts_dir ++ "/helper.cx";
    const fm_header =
        "#!/usr/bin/env corex\n" ++
        "---\n" ++
        "[package]\n" ++
        "name = \"mode-b-cli\"\n" ++
        "version = \"0.1.0\"\n" ++
        "---\n";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = helper_path,
        .data = "pub fn pick_val(opt: Option[i32]): i32 {\n    return opt orelse 7;\n}\n",
    });
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = mode_b_path,
        .data = fm_header ++
            "use ./helper;\n\n" ++
            "pub fn main(): i32 {\n" ++
            "    let top_opt: Option[i32] = .Some(3);\n" ++
            "    return helper.pick_val(top_opt);\n" ++
            "}\n",
    });
    {
        var out_writer = std.Io.Writer.fixed(&out_buf);
        var err_writer = std.Io.Writer.fixed(&err_buf);
        const exit_b = try runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "check", "--fix", mode_b_path },
            &out_writer,
            &err_writer,
        );
        try std.testing.expectEqual(@as(u8, 0), exit_b);
        const disk_b = try std.Io.Dir.cwd().readFileAlloc(io, mode_b_path, allocator, .limited(64 * 1024));
        defer allocator.free(disk_b);
        try std.testing.expect(std.mem.startsWith(u8, disk_b, fm_header));
        try std.testing.expect(std.mem.indexOf(u8, disk_b, "let top_opt: i32? = .Some(3);") != null);

        const disk_helper = try std.Io.Dir.cwd().readFileAlloc(io, helper_path, allocator, .limited(64 * 1024));
        defer allocator.free(disk_helper);
        try std.testing.expect(std.mem.indexOf(u8, disk_helper, "opt: i32?") != null);
    }

    // [3] `corex fmt` writes atomically via `writeArtifactAtomic`:
    const fmt_path = scripts_dir ++ "/unformatted.cx";
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = fmt_path,
        .data = "pub fn   messy(  val:i32 ):i32{return val;}\n",
    });
    {
        var out_writer = std.Io.Writer.fixed(&out_buf);
        var err_writer = std.Io.Writer.fixed(&err_buf);
        const exit_fmt = try runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "fmt", fmt_path },
            &out_writer,
            &err_writer,
        );
        try std.testing.expectEqual(@as(u8, 0), exit_fmt);
        const disk_fmt = try std.Io.Dir.cwd().readFileAlloc(io, fmt_path, allocator, .limited(64 * 1024));
        defer allocator.free(disk_fmt);
        try std.testing.expect(std.mem.indexOf(u8, disk_fmt, "pub fn messy(val: i32): i32") != null);
    }
}
