//! Phase 11.3 (`STD-04` §4) Deterministic Structure-Aware Fuzzing Suite – Tooling & Serde
//!
//! Exercises `2,300` deterministic SplitMix64 structure-aware generation, round-trip equivalence,
//! surgical CST editing, shortlex shrinking, and fail-closed rejection vectors across
//! `stdlib/cx/{cli,serde,test,bench}.cx` over all 4 execution tiers:
//! - `cx.cli`: `320` adversarial `argv` slices (`alloc_seq == 0`), `120` `195 B` stack OSA metric
//!   and `> 64 B` cap vectors, and `156` diagnostic renderer / `TransactionalPatcher` / Myers diffs,
//! - `cx.serde.json`: `256` block-boundary (`0 B`, `63..65 B`, `127..129 B`, `512 B`) documents
//!   asserting `to_string -> from_str` round-trips and Stage-1 SIMD vs SWAR `JsonTape` equality,
//!   plus `304` adversarial JSON mutations and `32` malformed LSP `Content-Length` frames,
//! - `cx.serde.toml`: `204` `corex.toml`/`corex.lock` documents asserting lossless `concat(tokens)`
//!   CST parity, `to_string -> from_str` parity, and `# comment`-preserving `TomlEditor` sequences,
//!   plus `204` corrupted/mutated/v1.0-gated TOML inputs,
//! - `cx.serde.bin`, `cx.test`, & `cx.bench`: `252` binary round-trips + `252` corrupted LEB128 and
//!   `0xFFFF_FFFF` length-bomb streams, `156` `ChoiceCursor` `@derive(Arbitrary)` decodings, `12`
//!   `shrink_shortlex` monotonicity runs, and `32` `@no_alloc` MAD / SanCov SIMD sweeps.
//!
//! Every PRNG stream uses a fixed deterministic SplitMix64 seed so any divergence reproduces 100%.

const std = @import("std");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const TargetSpec = corex.TargetSpec;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `core/**/*.cx`, `stdlib/cx/*.cx`, and `cx.__std04_fuzz_probe`.
const FuzzStdBundle = struct {
    /// Fixed storage for `35` mounted `FileId`s (`14` `core` + `20` `cx` + `1` probe).
    storage: [CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len + 1]FileId = undefined,
    /// Active `FileId` count (`35`).
    count: usize = 0,
    /// `FileId` of `stdlib/cx/__std04_fuzz_probe.cx`.
    probe_fid: FileId = .none,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const FuzzStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core` source file paths (`14` files).
const CORE_MODULE_PATHS = [_][]const u8{
    "core/root.cx",
    "core/primitives.cx",
    "core/mem.cx",
    "core/atomic.cx",
    "core/simd.cx",
    "core/panic.cx",
    "core/runtime.cx",
    "core/sys/mod.cx",
    "core/sys/linux.cx",
    "core/sys/macos.cx",
    "core/sys/windows.cx",
    "core/sys/wasi.cx",
    "core/ffi.cx",
    "core/async.cx",
};

/// Canonical mounted `stdlib/cx/` source file paths (`20` files).
const CX_STDLIB_PATHS = [_][]const u8{
    "stdlib/cx/mod.cx",
    "stdlib/cx/async.cx",
    "stdlib/cx/col.cx",
    "stdlib/cx/crypto.cx",
    "stdlib/cx/env.cx",
    "stdlib/cx/fs.cx",
    "stdlib/cx/http.cx",
    "stdlib/cx/io.cx",
    "stdlib/cx/math.cx",
    "stdlib/cx/mem.cx",
    "stdlib/cx/net.cx",
    "stdlib/cx/path.cx",
    "stdlib/cx/process.cx",
    "stdlib/cx/str.cx",
    "stdlib/cx/sync.cx",
    "stdlib/cx/time.cx",
    "stdlib/cx/bench.cx",
    "stdlib/cx/cli.cx",
    "stdlib/cx/serde.cx",
    "stdlib/cx/test.cx",
};

/// Embedded `.cx` fuzz probe for `cx.cli` DFA, `195 B` stack OSA, diagnostics, and Myers diff.
const FUZZ_CLI_PROBE_SRC =
    \\/# Deterministic CLI Parser, Stack OSA, and Monochrome Renderer Fuzz Probe (`STD-04` §1)
    \\/#
    \\/# Exercises `320` adversarial `argv` slices, `120` stack OSA metric/transposition/overlong vectors,
    \\/# and `156` adversarial multi-span diagnostics, `ByteTextEdit` patches, and Myers unified diffs.
    \\/#
    \\/# Verifies `alloc_seq == 0` on `parse_from_slice`, `write_cli_error`, and `render_diagnostic` across 4 tiers.
    \\
    \\use cx.cli.{
    \\    self,
    \\    ByteTextEdit,
    \\    CliError,
    \\    DiagReportView,
    \\    DiagSeverity,
    \\    LabeledSpanView,
    \\    MAX_TYPO_DIST,
    \\    SourceSpanView,
    \\    TermCaps,
    \\    TransactionalPatcher,
    \\    damerau_levenshtein_osa,
    \\    render_diagnostic,
    \\    render_unified_diff,
    \\    suggest_closest_token,
    \\    write_cli_error,
    \\};
    \\use cx.col.Vec;
    \\use cx.crypto.wyhash;
    \\use cx.io.{SliceWriter, Writer};
    \\use cx.mem.{
    \\    Arena,
    \\    disable_alloc_telemetry,
    \\    enable_alloc_telemetry,
    \\    reset_alloc_telemetry,
    \\    snapshot_alloc_telemetry,
    \\};
    \\use cx.str.{String, is_valid_utf8};
    \\
    \\// ---------------------------------------- TYPES ----------------------------------------
    \\/| Declarative `@cli_command` fuzz target with negatable switches, countable `-v`, and positionals.
    \\@derive(Copy, Equatable, Clone, Debug)
    \\@cli_command(name: "fuzz-cli", version: "1.2.3", about: "Deterministic CLI fuzz target")
    \\struct FuzzCliOpts {
    \\    /| Toggleable ANSI color switch (`-c`, `--[no-]color`).
    \\    @flag(short: .Some('c'), long: "color", help: "Toggle ANSI color", negatable: true)
    \\    color: bool = true,
    \\    /| Output format selector (`-f`, `--format`).
    \\    @arg(short: .Some('f'), long: "format", value_name: "FMT", help: "Output format")
    \\    format: str = "text",
    \\    /| Worker thread count (`-j`, `--jobs`).
    \\    @arg(short: .Some('j'), long: "jobs", value_name: "N", help: "Worker thread count")
    \\    jobs: u16 = 4,
    \\    /| Optional output path (`-o`, `--output`).
    \\    @arg(short: .Some('o'), long: "output", value_name: "PATH", help: "Output artifact")
    \\    output: str? = .None,
    \\    /| Non-negatable quiet flag (`-q`, `--quiet`).
    \\    @flag(short: .Some('q'), long: "quiet", help: "Suppress non-error output")
    \\    quiet: bool = false,
    \\    /| Negatable release optimization flag (`-r`, `--[no-]release`).
    \\    @flag(short: .Some('r'), long: "release", help: "Enable release mode", negatable: true)
    \\    release: bool = false,
    \\    /| Countable verbosity counter (`-v`, `--verbose`).
    \\    @flag(short: .Some('v'), long: "verbose", help: "Increase verbosity")
    \\    verbose: u8 = 0 as u8,
    \\    /| Optional primary positional entry target (`<ENTRY>`).
    \\    @arg(value_name: "ENTRY", help: "Primary target path", positional: true)
    \\    entry: str = "",
    \\    /| Optional secondary positional target (`<EXTRA>`).
    \\    @arg(value_name: "EXTRA", help: "Secondary target path", positional: true)
    \\    extra: str = "",
    \\}
    \\
    \\/| Declarative `@cli_subcommand` router exercising exact dispatch, aliases, and OSA typo suggestions.
    \\@derive(Copy, Equatable, Clone, Debug)
    \\@cli_command(name: "fuzz-sub", version: "1.2.3", about: "Subcommand fuzz router")
    \\enum FuzzCliSub: u8 {
    \\    /| Benchmark subcommand (`bench`, `b`).
    \\    @cli_subcommand(name: "bench", alias: .Some("b"), about: "Run benchmarks")
    \\    Bench = 0,
    \\    /| Build subcommand (`build`).
    \\    @cli_subcommand(name: "build", about: "Build targets")
    \\    Build = 1,
    \\    /| Check subcommand (`check`, `c`).
    \\    @cli_subcommand(name: "check", alias: .Some("c"), about: "Check workspace")
    \\    Check = 2,
    \\    /| Format subcommand (`fmt`, `f`).
    \\    @cli_subcommand(name: "fmt", alias: .Some("f"), about: "Format sources")
    \\    Fmt = 3,
    \\    /| Test subcommand (`test`, `t`).
    \\    @cli_subcommand(name: "test", alias: .Some("t"), about: "Execute tests")
    \\    Test = 4,
    \\}
    \\
    \\// --------------------------------------- CONSTS ----------------------------------------
    \\/| Adversarial static token pool covering clusters, negations, inline `=`, `--`, UTF-8, and typos.
    \\const ADVERSARIAL_TOKENS: [str; 36] = [
    \\                    "-v",               "-vvq",               "-vcr",              "-qj16",
    \\                   "-vo",    "-o=dist/out.bin",             "-fjson",                "-vx",
    \\                    "-j",             "-j=abc",           "-j=99999",            "--color",
    \\            "--no-color",     "--no-color=bad",          "--release",       "--no-release",
    \\            "--no-quiet",           "--jobs=0",       "--jobs=65535",          "--jobs=-1",
    \\    "--output=build/app",          "--output=",           "--=empty",          "---triple",
    \\                    "--",       "-dash-pos.cx",          "--λ-flag",                "-λ",
    \\             "αβγ.cx",                   "",                  "-",           "--ouptut",
    \\              "--relase",          "--verobse",                 "-h",                 "-V",
    \\];
    \\
    \\/| Static diagnostic note array reused across zero-allocation `render_diagnostic` iterations.
    \\const DIAG_NOTES: [str; 1] = ["fuzz note invariant"];
    \\
    \\/| Candidate flag vocabulary for `suggest_closest_token` and OSA fuzzing.
    \\const KNOWN_FLAG_POOL: [str; 7] = [
    \\    "color",
    \\    "format",
    \\    "jobs",
    \\    "output",
    \\    "quiet",
    \\    "release",
    \\    "verbose",
    \\];
    \\
    \\/| Subcommand token pool exercising valid names, aliases, near-miss typos, and unknown flags.
    \\const SUBCMD_TOKENS: [str; 12] = [
    \\        "bench",         "b",     "build",     "check",         "c",       "fmt",      "test",
    \\        "bulid",     "chcek",     "bnech", "--unknown",        "-h",
    \\];
    \\
    \\// -------------------------------------- INTERNALS --------------------------------------
    \\/| Advances a deterministic SplitMix64 state and returns the next 64-bit word.
    \\fn next_rng(state: &mut u64, /) -> u64 {
    \\    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;
    \\    var mixed: u64 = state.*;
    \\    mixed = (mixed ^ (mixed >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;
    \\    mixed = (mixed ^ (mixed >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;
    \\    mixed ^ (mixed >> 31_u64)
    \\}
    \\
    \\/| Folds a 64-bit value into an FNV-1a-style accumulator for 4-tier parity verification.
    \\fn fold_hash(acc: &mut u64, val: u64, /) {
    \\    acc.* = (acc.* ^ val) *% 0x0000_0100_0000_01B3_u64;
    \\}
    \\
    \\/| Folds raw byte contents into `acc` via 64-bit `wyhash`.
    \\fn fold_bytes(acc: &mut u64, bytes: &[u8], /) {
    \\    fold_hash(acc, wyhash.hash(bytes, acc.*));
    \\}
    \\
    \\/| Generates a deterministic ASCII flag-like string of length `target_len` (`0..=96`).
    \\fn make_ascii_token(rng: &mut u64, target_len: usize, /) -> String {
    \\    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789-_";
    \\    var out = String.with_capacity(target_len);
    \\    var idx = 0_usize;
    \\    while idx < target_len {
    \\        let pick = (next_rng(rng) as usize) % alphabet.len();
    \\        out.push_char(alphabet[pick] as char);
    \\        idx += 1_usize;
    \\    }
    \\    own out
    \\}
    \\
    \\/| Exercises `120` deterministic OSA metric, transposition, and `> 64 B` cap-exceeded cases.
    \\fn fuzz_osa_properties(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let candidates: &[str] = &KNOWN_FLAG_POOL;
    \\    var iter = 0_usize;
    \\    while iter < 120_usize {
    \\        let len_a: usize = if iter % 6_usize == 0_usize {
    \\            65_usize + ((next_rng(rng) as usize) % 32_usize)
    \\        } else {
    \\            (next_rng(rng) as usize) % 65_usize
    \\        };
    \\        let len_b: usize = (next_rng(rng) as usize) % 70_usize;
    \\        let len_c: usize = (next_rng(rng) as usize) % 65_usize;
    \\
    \\        let str_a: String = make_ascii_token(rng, len_a);
    \\        let str_b: String = make_ascii_token(rng, len_b);
    \\        let str_c: String = make_ascii_token(rng, len_c);
    \\
    \\        enable_alloc_telemetry();
    \\        reset_alloc_telemetry();
    \\
    \\        let self_d: u8 = damerau_levenshtein_osa(str_a.as_str(), str_a.as_str(), max_dist: 64_u8);
    \\        let d_ab_64: u8 = damerau_levenshtein_osa(str_a.as_str(), str_b.as_str(), max_dist: 64_u8);
    \\        let d_ba_64: u8 = damerau_levenshtein_osa(str_b.as_str(), str_a.as_str(), max_dist: 64_u8);
    \\        let d_ab_def: u8 = damerau_levenshtein_osa(str_a.as_str(), str_b.as_str());
    \\        let d_ba_def: u8 = damerau_levenshtein_osa(str_b.as_str(), str_a.as_str());
    \\        let d_bc_64: u8 = damerau_levenshtein_osa(str_b.as_str(), str_c.as_str(), max_dist: 64_u8);
    \\        let d_ac_64: u8 = damerau_levenshtein_osa(str_a.as_str(), str_c.as_str(), max_dist: 64_u8);
    \\        let closest: str? = suggest_closest_token(
    \\            str_a.as_str(),
    \\            candidates,
    \\            max_dist: MAX_TYPO_DIST,
    \\        );
    \\
    \\        let osa_snap = snapshot_alloc_telemetry();
    \\        disable_alloc_telemetry();
    \\
    \\        if osa_snap.alloc_seq != 0_u64 {
    \\            return 10;
    \\        }
    \\        if len_a <= 64_usize and self_d != 0_u8 {
    \\            return 11;
    \\        } else if len_a > 64_usize and (self_d != 65_u8 or closest is .Some(_)) {
    \\            return 12;
    \\        }
    \\        if d_ab_64 != d_ba_64 or d_ab_def != d_ba_def {
    \\            return 13;
    \\        }
    \\        if len_a <= 64_usize
    \\            and len_b <= 64_usize
    \\            and len_c <= 64_usize
    \\            and (d_ac_64 as u16) > (d_ab_64 as u16) + (d_bc_64 as u16) + 1_u16 {
    \\            return 14;
    \\        }
    \\
    \\        // Verify single-character substitution chain satisfies exact triangle inequality:
    \\        if len_c >= 4_usize and len_c <= 60_usize {
    \\            var mut_mid = Vec[u8].with_capacity(len_c);
    \\            mut_mid.extend_from_slice(str_c.as_bytes());
    \\            let pos1: usize = (next_rng(rng) as usize) % len_c;
    \\            let mid_slice: &mut [u8] = mut_mid.as_mut_slice();
    \\            if pos1 < mid_slice.len() {
    \\                mid_slice[pos1] = if mid_slice[pos1] == b'z' => b'a' else b'z';
    \\            }
    \\            var mut_end = Vec[u8].with_capacity(len_c);
    \\            mut_end.extend_from_slice(mut_mid.as_slice());
    \\            let pos2: usize = (pos1 + 1_usize) % len_c;
    \\            let end_slice: &mut [u8] = mut_end.as_mut_slice();
    \\            if pos2 < end_slice.len() {
    \\                end_slice[pos2] = if end_slice[pos2] == b'q' => b'k' else b'q';
    \\            }
    \\
    \\            let mid_s = String.from_utf8(own mut_mid) catch return 15;
    \\            let end_s = String.from_utf8(own mut_end) catch return 15;
    \\            let step1: u8 = damerau_levenshtein_osa(str_c.as_str(), mid_s.as_str(), max_dist: 64_u8);
    \\            let step2: u8 = damerau_levenshtein_osa(mid_s.as_str(), end_s.as_str(), max_dist: 64_u8);
    \\            let direct: u8 = damerau_levenshtein_osa(str_c.as_str(), end_s.as_str(), max_dist: 64_u8);
    \\            if step1 != 1_u8 or step2 != 1_u8 or direct > (step1 + step2) {
    \\                return 16;
    \\            }
    \\
    \\            // Verify adjacent transposition of two distinct bytes costs exactly `1`:
    \\            var trans_bytes = Vec[u8].with_capacity(6_usize);
    \\            trans_bytes.extend_from_slice(b"output");
    \\            let swap_i: usize = iter % 5_usize;
    \\            let swap_next: usize = swap_i + 1_usize;
    \\            let tb_mut: &mut [u8] = trans_bytes.as_mut_slice();
    \\            if swap_next < tb_mut.len() and tb_mut[swap_i] != tb_mut[swap_next] {
    \\                let tmp_b: u8 = tb_mut[swap_i];
    \\                tb_mut[swap_i] = tb_mut[swap_next];
    \\                tb_mut[swap_next] = tmp_b;
    \\                let trans_s = String.from_utf8(own trans_bytes) catch return 17;
    \\                if damerau_levenshtein_osa(trans_s.as_str(), "output") != 1_u8 {
    \\                    return 18;
    \\                }
    \\                if suggest_closest_token(trans_s.as_str(), candidates) != .Some("output") {
    \\                    return 19;
    \\                }
    \\            }
    \\        }
    \\
    \\        fold_hash(digest, (d_ab_64 as u64) | ((d_ac_64 as u64) << 8_u64));
    \\        iter += 1_usize;
    \\    }
    \\    0
    \\}
    \\
    \\/| Exercises `320` adversarial `argv` slices on `parse_from_slice` with `alloc_seq == 0` checks.
    \\fn fuzz_cli_argv_dfa(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    var err_scratch: [u8; 1_024] = [0_u8; 1_024];
    \\    var overlong_flag = String.with_capacity(74_usize);
    \\    overlong_flag.push_str("--");
    \\    var pad_i = 0_usize;
    \\    while pad_i < 70_usize {
    \\        overlong_flag.push_char('a');
    \\        pad_i += 1_usize;
    \\    }
    \\
    \\    var case_idx = 0_usize;
    \\    while case_idx < 320_usize {
    \\        let arg_len: usize = 1_usize + ((next_rng(rng) as usize) % 9_usize);
    \\        var argv_buf: [str; 10] = ["fuzz-cli"; 10];
    \\        var slot = 1_usize;
    \\        while slot < arg_len and slot < argv_buf.len() {
    \\            let draw: u64 = next_rng(rng);
    \\            if (draw & 15_u64) == 0_u64 {
    \\                argv_buf[slot] = overlong_flag.as_str();
    \\            } else {
    \\                let pool_i = ((draw >> 4_u64) as usize) % ADVERSARIAL_TOKENS.len();
    \\                argv_buf[slot] = ADVERSARIAL_TOKENS[pool_i];
    \\            }
    \\            slot += 1_usize;
    \\        }
    \\        let active_argv: &[str] = argv_buf[0..arg_len];
    \\
    \\        let sub_argv: [str; 2] = [
    \\            "fuzz-sub",
    \\            SUBCMD_TOKENS[(next_rng(rng) as usize) % SUBCMD_TOKENS.len()],
    \\        ];
    \\
    \\        var sw = SliceWriter.new(&mut err_scratch);
    \\        var writer: Writer = sw.as_writer();
    \\        let plain_caps = TermCaps {
    \\            color_enabled: (case_idx & 1_usize) == 0_usize,
    \\            is_tty: false,
    \\            sync_output_2026: false,
    \\            width_cols: 80,
    \\        };
    \\
    \\        enable_alloc_telemetry();
    \\        reset_alloc_telemetry();
    \\
    \\        let opts_res: FuzzCliOpts!CliError = cli.parse_from_slice[FuzzCliOpts](active_argv);
    \\        let sub_res: FuzzCliSub!CliError = cli.parse_from_slice[FuzzCliSub](&sub_argv);
    \\        if opts_res is .Err(cli_err) {
    \\            write_cli_error(&mut writer, &cli_err, caps: plain_caps) catch {};
    \\        }
    \\
    \\        let cli_snap = snapshot_alloc_telemetry();
    \\        disable_alloc_telemetry();
    \\
    \\        if cli_snap.alloc_seq != 0_u64 {
    \\            return 20;
    \\        }
    \\
    \\        match opts_res {
    \\            .Ok(parsed) => {
    \\                fold_hash(digest, 1_u64);
    \\                fold_hash(digest, if parsed.color => 11_u64 else 12_u64);
    \\                fold_hash(digest, parsed.jobs as u64);
    \\                fold_hash(digest, parsed.verbose as u64);
    \\                fold_bytes(digest, parsed.format.as_bytes());
    \\                fold_bytes(digest, parsed.entry.as_bytes());
    \\                fold_bytes(digest, parsed.extra.as_bytes());
    \\                if parsed.output is .Some(out_p) {
    \\                    fold_bytes(digest, out_p.as_bytes());
    \\                }
    \\            },
    \\            .Err(err_val) => {
    \\                if not is_valid_utf8(sw.written()) {
    \\                    return 21;
    \\                }
    \\                fold_bytes(digest, sw.written());
    \\                match err_val {
    \\                    .HelpRequested(card) => fold_hash(digest, card.len() as u64),
    \\                    .VersionRequested(ver) => fold_bytes(digest, ver.as_bytes()),
    \\                    .CompletionsRequested { shell: _, script } => {
    \\                        fold_hash(digest, script.len() as u64);
    \\                    },
    \\                    .MissingRequiredArg { flag_or_pos, help_hint: _ } => {
    \\                        fold_bytes(digest, flag_or_pos.as_bytes());
    \\                    },
    \\                    .MissingFlagValue { flag, value_name: _ } => {
    \\                        fold_bytes(digest, flag.as_bytes());
    \\                    },
    \\                    .UnknownFlag { token, suggestion } => {
    \\                        fold_bytes(digest, token.as_bytes());
    \\                        if token.len() > 66_usize and suggestion is .Some(_) {
    \\                            return 22;
    \\                        }
    \\                    },
    \\                    .UnknownSubcommand { token, suggestion: _ } => {
    \\                        fold_bytes(digest, token.as_bytes());
    \\                    },
    \\                    .UnexpectedPositional { token } => fold_bytes(digest, token.as_bytes()),
    \\                    .InvalidValue { flag, raw, reason: _ } => {
    \\                        fold_bytes(digest, flag.as_bytes());
    \\                        fold_bytes(digest, raw.as_bytes());
    \\                    },
    \\                }
    \\            },
    \\        }
    \\
    \\        match sub_res {
    \\            .Ok(sub_cmd) => fold_hash(digest, (sub_cmd as u8) as u64),
    \\            .Err(_) => fold_hash(digest, 0xEE_u64),
    \\        }
    \\
    \\        case_idx += 1_usize;
    \\    }
    \\    0
    \\}
    \\
    \\/| Exercises `156` adversarial diagnostic spans, `ByteTextEdit` batches, and Myers unified diffs.
    \\fn fuzz_renderer_and_myers_diff(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let sample_sources: [str; 6] = [
    \\        "",
    \\        "fn no_newline() -> i32 { 42 }",
    \\        "let λ_αβ = \"╭─▸ ✓\";\nlet δ_εζ = 99;\nreturn 0;\n",
    \\        "line_one\r\nline_two\r\nline_three\r\nline_four\r\n",
    \\        "pub fn compute(val: u64) -> u64 {\n    let next = val + 1;\n    let out = next * 3;\n    out\n}\n",
    \\        "\n\n   \nlet tail = true;",
    \\    ];
    \\    let severities: [DiagSeverity; 4] = [.Error, .Warning, .Note, .Help];
    \\    let notes_view: &[str] = &DIAG_NOTES;
    \\    var render_buf: [u8; 8_192] = [0_u8; 8_192];
    \\    var stage_arena = Arena.new(slab_bytes: 4_096_usize);
    \\    defer stage_arena.release();
    \\    var apply_arena = Arena.new(slab_bytes: 4_096_usize);
    \\    defer apply_arena.release();
    \\
    \\    var idx = 0_usize;
    \\    while idx < 156_usize {
    \\        stage_arena.reset();
    \\        apply_arena.reset();
    \\        let src_text: str = sample_sources[(next_rng(rng) as usize) % sample_sources.len()];
    \\        let src_len = src_text.len() as u32;
    \\        let span_count: usize = (next_rng(rng) as usize) % 11_usize;
    \\        var span_arr: [LabeledSpanView; 10] = [LabeledSpanView {
    \\            span: SourceSpanView {
    \\                file_path: "fuzz.cx",
    \\                source: src_text,
    \\                start_byte: 0,
    \\                end_byte: 0,
    \\                start_line: 0,
    \\                end_line: 0,
    \\            },
    \\            label: "primary",
    \\            is_primary: true,
    \\        }; 10];
    \\
    \\        var sp_i = 0_usize;
    \\        while sp_i < span_count and sp_i < span_arr.len() {
    \\            let (s_byte, e_byte, s_line, e_line) = match next_rng(rng) % 6_u64 {
    \\                0_u64 => (20_u32, 5_u32, 4_u32, 1_u32),
    \\                1_u64 => (u32.MAX, u32.MAX, u32.MAX, u32.MAX),
    \\                2_u64 => (src_len +| 10_u32, src_len +| 50_u32, 0_u32, 8_u32),
    \\                3_u64 => {
    \\                    let b0: u32 = if src_len > 0_u32 => (next_rng(rng) as u32) % src_len else 0_u32;
    \\                    let b1: u32 = if src_len > 0_u32 => (next_rng(rng) as u32) % (src_len + 1_u32)
    \\                        else 0_u32;
    \\                    let l0: u32 = (next_rng(rng) as u32) % 5_u32;
    \\                    let l1: u32 = l0 + ((next_rng(rng) as u32) % 4_u32);
    \\                    (b0, b1, l0, l1)
    \\                },
    \\                4_u64 => (0_u32, src_len, 0_u32, 3_u32),
    \\                _ => (1_u32, 1_u32, 0_u32, 0_u32),
    \\            };
    \\
    \\            span_arr[sp_i] = LabeledSpanView {
    \\                span: SourceSpanView {
    \\                    file_path: if (sp_i & 3_usize) == 3_usize => "other.cx" else "fuzz.cx",
    \\                    source: src_text,
    \\                    start_byte: s_byte,
    \\                    end_byte: e_byte,
    \\                    start_line: s_line,
    \\                    end_line: e_line,
    \\                },
    \\                label: if (sp_i & 1_usize) == 0_usize => "span label" else "",
    \\                is_primary: sp_i == 0_usize,
    \\            };
    \\            sp_i += 1_usize;
    \\        }
    \\
    \\        let report = DiagReportView {
    \\            severity: severities[idx % severities.len()],
    \\            code: "E0999",
    \\            title: "adversarial span chaos verification",
    \\            spans: span_arr[0..span_count],
    \\            notes: if (idx & 1_usize) == 0_usize => notes_view else &[],
    \\            help: if (idx & 2_usize) == 0_usize => .Some("check span bounds") else .None,
    \\        };
    \\        let caps = TermCaps {
    \\            color_enabled: (idx & 1_usize) != 0_usize,
    \\            is_tty: false,
    \\            sync_output_2026: false,
    \\            width_cols: 80,
    \\        };
    \\
    \\        var diag_sw = SliceWriter.new(&mut render_buf);
    \\        var diag_w: Writer = diag_sw.as_writer();
    \\
    \\        enable_alloc_telemetry();
    \\        reset_alloc_telemetry();
    \\        let diag_res = render_diagnostic(&mut diag_w, &report, caps: caps);
    \\        let diag_snap = snapshot_alloc_telemetry();
    \\        disable_alloc_telemetry();
    \\
    \\        if diag_snap.alloc_seq != 0_u64 {
    \\            return 30;
    \\        }
    \\        if diag_res is .Ok(_) {
    \\            if not is_valid_utf8(diag_sw.written()) {
    \\                return 31;
    \\            }
    \\            fold_bytes(digest, diag_sw.written());
    \\        }
    \\
    \\        // Exercise `TransactionalPatcher` validation + Myers `render_unified_diff`:
    \\        let alt_src: str = sample_sources[
    \\            (idx + 1_usize + ((next_rng(rng) as usize) % 5_usize)) % sample_sources.len(),
    \\        ];
    \\        let edit_mode: usize = idx % 4_usize;
    \\        let edits_buf: [ByteTextEdit; 2] = match edit_mode {
    \\            0_usize => [
    \\                ByteTextEdit { start_byte: 0, end_byte: 0, replacement: "// hdr\n" },
    \\                ByteTextEdit { start_byte: src_len, end_byte: src_len, replacement: "\n// eof\n" },
    \\            ],
    \\            1_usize => [
    \\                ByteTextEdit { start_byte: 4, end_byte: 6, replacement: "x" },
    \\                ByteTextEdit { start_byte: 2, end_byte: 5, replacement: "y" },
    \\            ],
    \\            2_usize => [
    \\                ByteTextEdit { start_byte: 0, end_byte: src_len +| 5_u32, replacement: "z" },
    \\                ByteTextEdit {
    \\                    start_byte: src_len +| 5_u32,
    \\                    end_byte: src_len +| 6_u32,
    \\                    replacement: "",
    \\                },
    \\            ],
    \\            _ => [
    \\                ByteTextEdit { start_byte: 5, end_byte: 5, replacement: "!" },
    \\                ByteTextEdit { start_byte: 5, end_byte: 5, replacement: "" },
    \\            ],
    \\        };
    \\
    \\        var patcher = TransactionalPatcher.new(&mut stage_arena);
    \\        let stage_res = patcher.stage_edits("fuzz.cx", &edits_buf);
    \\        let apply_res = TransactionalPatcher.apply_in_memory(&mut apply_arena, src_text, &edits_buf);
    \\        if edit_mode == 0_usize {
    \\            if not (stage_res is .Ok(_)) {
    \\                return 32;
    \\            }
    \\            if apply_res is .Ok(patched_str) {
    \\                if not is_valid_utf8(patched_str.as_bytes()) {
    \\                    return 33;
    \\                }
    \\                var diff_sw = SliceWriter.new(&mut render_buf);
    \\                var diff_w: Writer = diff_sw.as_writer();
    \\                if patcher.preview_unified_diff(
    \\                    &mut diff_w,
    \\                    "fuzz.cx",
    \\                    src_text,
    \\                    patched_str,
    \\                    context_lines: idx % 4_usize,
    \\                    caps: caps,
    \\                ) is .Ok(_) {
    \\                    if not is_valid_utf8(diff_sw.written()) {
    \\                        return 34;
    \\                    }
    \\                    fold_bytes(digest, diff_sw.written());
    \\                }
    \\            } else {
    \\                return 35;
    \\            }
    \\        } else {
    \\            if (edit_mode == 1_usize or edit_mode == 2_usize) and apply_res is .Ok(_) {
    \\                return 36;
    \\            }
    \\            var cross_sw = SliceWriter.new(&mut render_buf);
    \\            var cross_w: Writer = cross_sw.as_writer();
    \\            if render_unified_diff(
    \\                &mut cross_w,
    \\                "pair.cx",
    \\                src_text,
    \\                alt_src,
    \\                context_lines: (idx + 1_usize) % 4_usize,
    \\                caps: caps,
    \\            ) is .Ok(_) {
    \\                if not is_valid_utf8(cross_sw.written()) {
    \\                    return 37;
    \\                }
    \\                fold_bytes(digest, cross_sw.written());
    \\            }
    \\        }
    \\
    \\        idx += 1_usize;
    \\    }
    \\    0
    \\}
    \\
    \\// ------------------------------------- PUBLIC API --------------------------------------
    \\/| Runs all `596` CLI DFA, stack OSA, diagnostic renderer, and Myers diff fuzz vectors.
    \\pub fn run_fuzz() -> i32 {
    \\    var rng = 0x57D0_4C11_F022_0001_u64;
    \\    var digest = 0xCBF2_9CE4_8422_2325_u64;
    \\
    \\    let osa_rc: i32 = fuzz_osa_properties(&mut rng, &mut digest);
    \\    if osa_rc != 0 {
    \\        return osa_rc;
    \\    }
    \\    let dfa_rc: i32 = fuzz_cli_argv_dfa(&mut rng, &mut digest);
    \\    if dfa_rc != 0 {
    \\        return dfa_rc;
    \\    }
    \\    let ren_rc: i32 = fuzz_renderer_and_myers_diff(&mut rng, &mut digest);
    \\    if ren_rc != 0 {
    \\        return ren_rc;
    \\    }
    \\    if digest == 0_u64 {
    \\        return 39;
    \\    }
    \\    41
    \\}
    \\
;

/// Embedded `.cx` fuzz probe for `cx.serde.json` SIMD-vs-SWAR `JsonTape`, round-trips, and LSP.
const FUZZ_JSON_PROBE_SRC =
    \\/# Deterministic JSON SIMD-vs-SWAR `JsonTape`, Serde Round-Trip, and LSP Fuzz Probe (`STD-04` §2)
    \\/#
    \\/# Exercises `256` block-boundary nested JSON documents (`0 B`, `63..65 B`, `127..129 B`, `512 B`)
    \\/# verifying `@derive(Serialize, Deserialize)` round-trips and SIMD-vs-SWAR `TapeWord` equality,
    \\/# plus `336` adversarial JSON and LSP `Content-Length` mutations asserting fail-closed rejection.
    \\/#
    \\/# Every test vector uses a fixed SplitMix64 stream with zero panics, zero OOB, and bounded memory.
    \\
    \\use cx.col.Vec;
    \\use cx.io.{BufReader, ByteReader, SliceWriter, Writer};
    \\use cx.mem.{Arena, snapshot_alloc_telemetry};
    \\use cx.serde.{self, json};
    \\use cx.str.{String, is_valid_utf8};
    \\
    \\// ---------------------------------------- TYPES ----------------------------------------
    \\/| Externally tagged `@derive(Serialize, Deserialize)` enum for nested JSON round-trips.
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\enum FuzzJsonTag {
    \\    /| Unit variant (`"Idle"`).
    \\    Idle,
    \\    /| Signed 64-bit payload (`{"Count": …}`).
    \\    Count(i64),
    \\    /| Two-element tuple payload (`{"Pair": […, …]}`).
    \\    Pair(i32, bool),
    \\}
    \\
    \\/| Nested `@serde(rename_all: .CamelCase)` item struct with optional `skip_if_none` note.
    \\@derive(Equatable, Debug, Serialize, Deserialize) @serde(rename_all: .CamelCase)
    \\struct FuzzJsonItem {
    \\    /| Unsigned 64-bit identifier (`"itemId"`).
    \\    item_id: u64,
    \\    /| Signed 64-bit offset (`"deltaI64"`).
    \\    delta_i64: i64,
    \\    /| Scientific `f64` value (`"ratioF64"`).
    \\    ratio_f64: f64,
    \\    /| Escaped or UTF-8 string (`"label"`).
    \\    label: String,
    \\    /| Optional note omitted when `.None`.
    \\    @serde(skip_if_none: true, default_if_missing: true)
    \\    note: String? = .None,
    \\}
    \\
    \\/| Root JSON fuzz document exercising 64-bit ints, Eisel–Lemire floats, escapes, and nested arrays.
    \\@derive(Equatable, Debug, Serialize, Deserialize) @serde(deny_unknown_fields: true)
    \\struct FuzzJsonDoc {
    \\    /| Sequence counter (`0..u64.MAX`).
    \\    seq: u64,
    \\    /| Signed 64-bit boundary integer (`i64.MIN..i64.MAX`).
    \\    signed_big: i64,
    \\    /| Scientific floating-point number.
    \\    sci_val: f64,
    \\    /| String exercising escapes and Unicode scalars.
    \\    escaped_txt: String,
    \\    /| Padding field used to hit exact `63/64/65/127/128/129/512 B` block boundaries.
    \\    pad: String,
    \\    /| Tagged enum payload.
    \\    ev: FuzzJsonTag,
    \\    /| Nested array of `CamelCase` items.
    \\    items: Vec[FuzzJsonItem],
    \\}
    \\
    \\/| Open container frame for the independent SWAR Stage-2 reference `TapeWord` builder.
    \\@derive(Copy)
    \\struct SwarScope {
    \\    /| `true` for `{…}`, `false` for `[…]`.
    \\    is_object: bool = false,
    \\    /| Word index of the opening `ObjectStart` / `ArrayStart` entry.
    \\    open_word_idx: usize = 0,
    \\    /| Element or key-value pair count.
    \\    count: u32 = 0,
    \\}
    \\
    \\// --------------------------------------- CONSTS ----------------------------------------
    \\/| Exact block-boundary byte lengths exercised in structured JSON generation (`8` targets).
    \\const BOUNDARY_SIZES: [usize; 8] = [0, 63, 64, 65, 127, 128, 129, 512];
    \\
    \\/| Even bitplane mask for branchless SWAR backslash run parity.
    \\const SWAR_EVEN_BITS: u64 = 0x5555_5555_5555_5555_u64;
    \\
    \\/| MSB lane mask (`0x80` in each byte of `u64`).
    \\const SWAR_HIGHS: u64 = 0x8080_8080_8080_8080_u64;
    \\
    \\/| Low-7-bit lane mask (`0x7F` in each byte of `u64`) preventing cross-lane carry in `swar_eq_byte`.
    \\const SWAR_LO7: u64 = 0x7F7F_7F7F_7F7F_7F7F_u64;
    \\
    \\/| Odd bitplane mask for branchless SWAR backslash run parity.
    \\const SWAR_ODD_BITS: u64 = 0xAAAA_AAAA_AAAA_AAAA_u64;
    \\
    \\/| Broadcast multiplier (`0x01` in each byte of `u64`).
    \\const SWAR_ONES: u64 = 0x0101_0101_0101_0101_u64;
    \\
    \\/| Boundary 64-bit signed integer corpus values.
    \\const I64_CORPUS: [i64; 7] = [
    \\    i64.MIN,
    \\    -9_007_199_254_740_993_i64,
    \\    -1_000_000_007_i64,
    \\    -1_i64,
    \\    0_i64,
    \\    9_007_199_254_740_991_i64,
    \\    i64.MAX,
    \\];
    \\
    \\/| Boundary 64-bit unsigned integer corpus values.
    \\const U64_CORPUS: [u64; 6] = [
    \\    0_u64,
    \\    1_u64,
    \\    65_535_u64,
    \\    4_294_967_296_u64,
    \\    9_223_372_036_854_775_808_u64,
    \\    u64.MAX,
    \\];
    \\
    \\/| Eisel–Lemire scientific and subnormal/extremal `f64` corpus values.
    \\const F64_CORPUS: [f64; 8] = [
    \\    0.0,
    \\    1.0e-308,
    \\    2.2250738585072014e-308,
    \\    1.7976931348623157e308,
    \\    3.141592653589793,
    \\    -6.02214076e23,
    \\    -1.602176634e-19,
    \\    9_007_199_254_740_992.0,
    \\];
    \\
    \\// -------------------------------------- INTERNALS --------------------------------------
    \\// ---------------- PRNG & SWAR Stage-1 Reference ----------------
    \\/| Advances a deterministic SplitMix64 state and returns the next 64-bit word.
    \\fn next_rng(state: &mut u64, /) -> u64 {
    \\    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;
    \\    var mixed: u64 = state.*;
    \\    mixed = (mixed ^ (mixed >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;
    \\    mixed = (mixed ^ (mixed >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;
    \\    mixed ^ (mixed >> 31_u64)
    \\}
    \\
    \\/| Folds a 64-bit word into `acc`.
    \\fn fold_hash(acc: &mut u64, val: u64, /) {
    \\    acc.* = (acc.* ^ val) *% 0x0000_0100_0000_01B3_u64;
    \\}
    \\
    \\/| Safely reads `slice[idx]` (`returns .None` when out of bounds).
    \\fn byte_at(slice: &[u8], idx: usize, /) -> u8? {
    \\    if idx < slice.len() {
    \\        return .Some(slice[idx]);
    \\    }
    \\    .None
    \\}
    \\
    \\/| Packs MSB bits (`0x80` per byte lane) of `word` into an 8-bit mask.
    \\fn swar_pack_msbs(word: u64, /) -> u64 {
    \\    let masked: u64 = (word & SWAR_HIGHS) >> 7_u64;
    \\    let p2: u64 = masked | (masked >> 7_u64);
    \\    let p4: u64 = p2 | (p2 >> 14_u64);
    \\    (p4 | (p4 >> 28_u64)) & 0xFF_u64
    \\}
    \\
    \\/| Returns a borrow-free 8-bit lane equality mask (`bit k == 1` iff byte `k` of `word` equals `target`).
    \\fn swar_eq_byte(word: u64, target: u8, /) -> u64 {
    \\    let diff: u64 = word ^ ((target as u64) *% SWAR_ONES);
    \\    let nonzero_lo7: u64 = (diff & SWAR_LO7) +% SWAR_LO7;
    \\    swar_pack_msbs((~(nonzero_lo7 | diff)) & SWAR_HIGHS)
    \\}
    \\
    \\/| Packs 8 little-endian bytes from `raw[base..]` (padded with `0x20` past EOF) into a `u64`.
    \\fn read_padded_u64_le(raw: &[u8], base: usize, /) -> u64 {
    \\    var word = 0_u64;
    \\    var lane = 0_usize;
    \\    while lane < 8_usize {
    \\        let pos: usize = base + lane;
    \\        let b_val: u8 = if pos < raw.len() => raw[pos] else 0x20_u8;
    \\        word |= (b_val as u64) << ((lane * 8_usize) as u64);
    \\        lane += 1_usize;
    \\    }
    \\    word
    \\}
    \\
    \\/| Computes SWAR Stage-1 structural byte indices across `raw_utf8` with zero SIMD instructions.
    \\fn swar_extract_indices(raw_utf8: &[u8], out_indices: &mut Vec[u32], /) -> bool {
    \\    let total_len: usize = raw_utf8.len();
    \\    if total_len == 0_usize or not is_valid_utf8(raw_utf8) {
    \\        return false;
    \\    }
    \\
    \\    var prev_escaped = 0_u64;
    \\    var prev_in_string = 0_u64;
    \\    var prev_was_scalar = 0_u64;
    \\    var block_off = 0_usize;
    \\
    \\    while block_off < total_len {
    \\        let rem: usize = total_len - block_off;
    \\        var quote_acc = 0_u64;
    \\        var bs_acc = 0_u64;
    \\        var struct_acc = 0_u64;
    \\        var ws_acc = 0_u64;
    \\        var ctrl_acc = 0_u64;
    \\
    \\        var chunk_i = 0_usize;
    \\        while chunk_i < 8_usize {
    \\            let word: u64 = read_padded_u64_le(raw_utf8, block_off + (chunk_i * 8_usize));
    \\            let shift = (chunk_i * 8_usize) as u64;
    \\            let folded: u64 = word | (0x20_u64 *% SWAR_ONES);
    \\            let s8: u64 = swar_eq_byte(folded, b'{')
    \\                | swar_eq_byte(folded, b'}')
    \\                | swar_eq_byte(word, b':')
    \\                | swar_eq_byte(word, b',');
    \\            let w8: u64 = swar_eq_byte(word, b' ')
    \\                | swar_eq_byte(word, b'\t')
    \\                | swar_eq_byte(word, b'\n')
    \\                | swar_eq_byte(word, b'\r');
    \\            let hi3: u64 = word & (0xE0_u64 *% SWAR_ONES);
    \\            let c8: u64 = swar_pack_msbs((hi3 -% SWAR_ONES) & (~hi3) & SWAR_HIGHS);
    \\
    \\            quote_acc |= swar_eq_byte(word, b'"') << shift;
    \\            bs_acc |= swar_eq_byte(word, b'\\') << shift;
    \\            struct_acc |= s8 << shift;
    \\            ws_acc |= w8 << shift;
    \\            ctrl_acc |= c8 << shift;
    \\            chunk_i += 1_usize;
    \\        }
    \\
    \\        let valid_mask: u64 = if rem >= 64_usize => u64.MAX else ((1_u64 << (rem as u64)) - 1_u64);
    \\        let pot: u64 = (bs_acc & valid_mask) & (~prev_escaped);
    \\        let starts: u64 = pot & (~(pot << 1_u64));
    \\        let even_sum: u64 = pot +% (starts & SWAR_EVEN_BITS);
    \\        let odd_sum: u64 = pot +% (starts & SWAR_ODD_BITS);
    \\        let escaped: u64 = prev_escaped
    \\            | ((even_sum ^ pot) & SWAR_ODD_BITS)
    \\            | ((odd_sum ^ pot) & SWAR_EVEN_BITS);
    \\        prev_escaped = if odd_sum < pot => 1_u64 else 0_u64;
    \\
    \\        let unescaped_q: u64 = (quote_acc & valid_mask) & (~escaped);
    \\        var px: u64 = unescaped_q;
    \\        px ^= px << 1_u64;
    \\        px ^= px << 2_u64;
    \\        px ^= px << 4_u64;
    \\        px ^= px << 8_u64;
    \\        px ^= px << 16_u64;
    \\        px ^= px << 32_u64;
    \\        let in_str: u64 = px ^ prev_in_string;
    \\
    \\        if (ctrl_acc & ((in_str & (~unescaped_q)) & valid_mask)) != 0_u64 {
    \\            return false;
    \\        }
    \\
    \\        let op_s: u64 = (struct_acc & (~in_str)) & valid_mask;
    \\        let op_w: u64 = (ws_acc & (~in_str)) & valid_mask;
    \\        let scalar_c: u64 = (~(in_str | unescaped_q | op_s | op_w)) & valid_mask;
    \\        let scalar_st: u64 = scalar_c & (~((scalar_c << 1_u64) | prev_was_scalar));
    \\        prev_was_scalar = (scalar_c >> 63_u64) & 1_u64;
    \\        prev_in_string = 0_u64 -% ((in_str >> 63_u64) & 1_u64);
    \\
    \\        var bits: u64 = unescaped_q | op_s | scalar_st;
    \\        while bits != 0_u64 {
    \\            let bit_idx = bits.trailing_zeros() as usize;
    \\            out_indices.push((block_off + bit_idx) as u32);
    \\            bits &= bits - 1_u64;
    \\        }
    \\        block_off += 64_usize;
    \\    }
    \\    prev_in_string == 0_u64 and not out_indices.is_empty()
    \\}
    \\
    \\/| Decodes 4 hex digits at `raw[pos..pos+4]`.
    \\fn swar_hex4(raw: &[u8], pos: usize, /) -> u32? {
    \\    var acc = 0_u32;
    \\    var k = 0_usize;
    \\    while k < 4_usize {
    \\        let ch: u8 = byte_at(raw, pos + k)?;
    \\        let nib: u32 = if ch >= b'0' and ch <= b'9' => (ch - b'0') as u32
    \\            else if ch >= b'a' and ch <= b'f' => ((ch - b'a') + 10_u8) as u32
    \\            else if ch >= b'A' and ch <= b'F' => ((ch - b'A') + 10_u8) as u32
    \\            else return .None;
    \\        acc = (acc << 4_u32) | nib;
    \\        k += 1_usize;
    \\    }
    \\    .Some(acc)
    \\}
    \\
    \\/| Appends UTF-8 bytes of scalar `cp` into `dst`.
    \\fn swar_push_utf8(dst: &mut Vec[u8], cp: u32, /) {
    \\    if cp < 0x80_u32 {
    \\        dst.push(cp as u8);
    \\    } else if cp < 0x800_u32 {
    \\        dst.push((0xC0_u32 | (cp >> 6_u32)) as u8);
    \\        dst.push((0x80_u32 | (cp & 0x3F_u32)) as u8);
    \\    } else if cp < 0x1_0000_u32 {
    \\        dst.push((0xE0_u32 | (cp >> 12_u32)) as u8);
    \\        dst.push((0x80_u32 | ((cp >> 6_u32) & 0x3F_u32)) as u8);
    \\        dst.push((0x80_u32 | (cp & 0x3F_u32)) as u8);
    \\    } else {
    \\        dst.push((0xF0_u32 | (cp >> 18_u32)) as u8);
    \\        dst.push((0x80_u32 | ((cp >> 12_u32) & 0x3F_u32)) as u8);
    \\        dst.push((0x80_u32 | ((cp >> 6_u32) & 0x3F_u32)) as u8);
    \\        dst.push((0x80_u32 | (cp & 0x3F_u32)) as u8);
    \\    }
    \\}
    \\
    \\/| Appends a string `TapeWord` (`StrBorrowed` or `StrArena`) into `words` and `str_buf`.
    \\fn swar_push_string(
    \\    raw: &[u8],
    \\    open_q: usize,
    \\    close_q: usize,
    \\    words: &mut Vec[json.TapeWord],
    \\    str_buf: &mut Vec[u8],
    \\    /,
    \\) -> bool {
    \\    let start_i: usize = open_q + 1_usize;
    \\    if close_q < start_i or close_q > raw.len() {
    \\        return false;
    \\    }
    \\    var has_bs = false;
    \\    var scan: usize = start_i;
    \\    while scan < close_q {
    \\        if byte_at(raw, scan) == .Some(b'\\') {
    \\            has_bs = true;
    \\            break;
    \\        }
    \\        scan += 1_usize;
    \\    }
    \\    if not has_bs {
    \\        let b_len: usize = close_q - start_i;
    \\        let pay: u64 = ((b_len as u64) << 32_u64) | ((start_i as u64) & 0xFFFF_FFFF_u64);
    \\        words.push(json.TapeWord.pack(.StrBorrowed, pay));
    \\        return true;
    \\    }
    \\
    \\    let arena_off: usize = str_buf.len();
    \\    var pos: usize = start_i;
    \\    while pos < close_q {
    \\        let ch: u8 = byte_at(raw, pos) orelse return false;
    \\        if ch != b'\\' {
    \\            str_buf.push(ch);
    \\            pos += 1_usize;
    \\            continue;
    \\        }
    \\        pos += 1_usize;
    \\        let esc: u8 = byte_at(raw, pos) orelse return false;
    \\        pos += 1_usize;
    \\        match esc {
    \\            b'"' => str_buf.push(b'"'),
    \\            b'\\' => str_buf.push(b'\\'),
    \\            b'/' => str_buf.push(b'/'),
    \\            b'b' => str_buf.push(0x08_u8),
    \\            b'f' => str_buf.push(0x0C_u8),
    \\            b'n' => str_buf.push(b'\n'),
    \\            b'r' => str_buf.push(b'\r'),
    \\            b't' => str_buf.push(b'\t'),
    \\            b'u' => {
    \\                if pos + 4_usize > close_q {
    \\                    return false;
    \\                }
    \\                let cu1: u32 = swar_hex4(raw, pos) orelse return false;
    \\                pos += 4_usize;
    \\                if cu1 >= 0xDC00_u32 and cu1 <= 0xDFFF_u32 {
    \\                    return false;
    \\                }
    \\                if cu1 >= 0xD800_u32 and cu1 <= 0xDBFF_u32 {
    \\                    if pos + 6_usize > close_q
    \\                        or byte_at(raw, pos) != .Some(b'\\')
    \\                        or byte_at(raw, pos + 1_usize) != .Some(b'u') {
    \\                        return false;
    \\                    }
    \\                    let cu2: u32 = swar_hex4(raw, pos + 2_usize) orelse return false;
    \\                    if cu2 < 0xDC00_u32 or cu2 > 0xDFFF_u32 {
    \\                        return false;
    \\                    }
    \\                    pos += 6_usize;
    \\                    let full_cp: u32 = 0x1_0000_u32
    \\                        + (((cu1 - 0xD800_u32) << 10_u32) | (cu2 - 0xDC00_u32));
    \\                    swar_push_utf8(str_buf, full_cp);
    \\                } else {
    \\                    swar_push_utf8(str_buf, cu1);
    \\                }
    \\            },
    \\            _ => return false,
    \\        }
    \\    }
    \\    let out_len: usize = str_buf.len() - arena_off;
    \\    let pay: u64 = ((out_len as u64) << 32_u64) | ((arena_off as u64) & 0xFFFF_FFFF_u64);
    \\    words.push(json.TapeWord.pack(.StrArena, pay));
    \\    true
    \\}
    \\
    \\/| Appends a numeric `TapeWord` pair (`Int64`, `Uint64`, or `Float64`) into `words`.
    \\fn swar_push_number(raw: &[u8], start_off: usize, words: &mut Vec[json.TapeWord], /) -> bool {
    \\    var pos: usize = start_off;
    \\    var is_neg = false;
    \\    if byte_at(raw, pos) == .Some(b'-') {
    \\        is_neg = true;
    \\        pos += 1_usize;
    \\    }
    \\    let d0: u8 = byte_at(raw, pos) orelse return false;
    \\    if d0 < b'0' or d0 > b'9' {
    \\        return false;
    \\    }
    \\    var u_acc = 0_u64;
    \\    var overflow = false;
    \\    if d0 == b'0' {
    \\        pos += 1_usize;
    \\        if byte_at(raw, pos) is .Some(nz) and nz >= b'0' and nz <= b'9' {
    \\            return false;
    \\        }
    \\    } else {
    \\        while pos < raw.len() {
    \\            let db: u8 = byte_at(raw, pos) orelse break;
    \\            if db < b'0' or db > b'9' {
    \\                break;
    \\            }
    \\            let dv = (db - b'0') as u64;
    \\            if not overflow {
    \\                if u_acc > 1_844_674_407_370_955_161_u64
    \\                    or (u_acc == 1_844_674_407_370_955_161_u64 and dv > 5_u64) {
    \\                    overflow = true;
    \\                } else {
    \\                    u_acc = (u_acc * 10_u64) + dv;
    \\                }
    \\            }
    \\            pos += 1_usize;
    \\        }
    \\    }
    \\
    \\    var is_flt = false;
    \\    if byte_at(raw, pos) == .Some(b'.') {
    \\        is_flt = true;
    \\        pos += 1_usize;
    \\        let f0: u8 = byte_at(raw, pos) orelse return false;
    \\        if f0 < b'0' or f0 > b'9' {
    \\            return false;
    \\        }
    \\        while pos < raw.len() {
    \\            let fb: u8 = byte_at(raw, pos) orelse break;
    \\            if fb < b'0' or fb > b'9' {
    \\                break;
    \\            }
    \\            pos += 1_usize;
    \\        }
    \\    }
    \\    if byte_at(raw, pos) is .Some(ech) and (ech == b'e' or ech == b'E') {
    \\        is_flt = true;
    \\        pos += 1_usize;
    \\        if byte_at(raw, pos) is .Some(sch) and (sch == b'+' or sch == b'-') {
    \\            pos += 1_usize;
    \\        }
    \\        let e0: u8 = byte_at(raw, pos) orelse return false;
    \\        if e0 < b'0' or e0 > b'9' {
    \\            return false;
    \\        }
    \\        while pos < raw.len() {
    \\            let eb: u8 = byte_at(raw, pos) orelse break;
    \\            if eb < b'0' or eb > b'9' {
    \\                break;
    \\            }
    \\            pos += 1_usize;
    \\        }
    \\    }
    \\
    \\    let n_len: usize = pos - start_off;
    \\    let span_pay: u64 = ((n_len as u64) << 32_u64) | ((start_off as u64) & 0xFFFF_FFFF_u64);
    \\    if not is_flt and not overflow {
    \\        if not is_neg {
    \\            words.push(json.TapeWord.pack(.Uint64, span_pay));
    \\            words.push(json.TapeWord { raw: u_acc });
    \\            return true;
    \\        }
    \\        if u_acc == 0_u64 {
    \\            words.push(json.TapeWord.pack(.Int64, span_pay));
    \\            words.push(json.TapeWord { raw: 0_u64 });
    \\            return true;
    \\        }
    \\        if u_acc <= 9_223_372_036_854_775_808_u64 {
    \\            words.push(json.TapeWord.pack(.Int64, span_pay));
    \\            words.push(json.TapeWord { raw: 0_u64 -% u_acc });
    \\            return true;
    \\        }
    \\    }
    \\    if start_off > pos or pos > raw.len() {
    \\        return false;
    \\    }
    \\    let flt: f64 = json.parse_f64_eisel_lemire(raw[start_off..pos]) catch return false;
    \\    words.push(json.TapeWord.pack(.Float64, span_pay));
    \\    words.push(json.TapeWord { raw: @bit_cast[u64](flt) });
    \\    true
    \\}
    \\
    \\/| Overwrites `words[idx]` when `idx` is in bounds.
    \\fn set_swar_word(words: &mut Vec[json.TapeWord], idx: usize, val: json.TapeWord, /) {
    \\    let mut_s: &mut [json.TapeWord] = words.as_mut_slice();
    \\    if idx < mut_s.len() {
    \\        mut_s[idx] = val;
    \\    }
    \\}
    \\
    \\/| Builds a complete reference `TapeWord` stream from SWAR Stage-1 indices to verify SIMD parity.
    \\fn build_swar_reference_tape(
    \\    raw_utf8: &[u8],
    \\    words: &mut Vec[json.TapeWord],
    \\    str_buf: &mut Vec[u8],
    \\    /,
    \\) -> bool {
    \\    var indices = Vec[u32].with_capacity((raw_utf8.len() >> 2_usize) + 8_usize);
    \\    if not swar_extract_indices(raw_utf8, &mut indices) {
    \\        return false;
    \\    }
    \\    words.clear();
    \\    str_buf.clear();
    \\    words.push(json.TapeWord.pack(.Root, 0_u64));
    \\
    \\    var scopes: [SwarScope; 64] = [SwarScope { .. }; 64];
    \\    var depth = 0_u32;
    \\    // Parser states (`0=Val`, `1=ObjFirst`, `2=ObjKey`, `3=ObjColon`, `4=ObjComma`, `5=ArrFirst`, `6=ArrComma`, `7=Done`):
    \\    var st = 0_u8;
    \\    let idx_slice: &[u32] = indices.as_slice();
    \\    var cur = 0_usize;
    \\
    \\    while cur < idx_slice.len() {
    \\        let byte_off = idx_slice[cur] as usize;
    \\        cur += 1_usize;
    \\        let tok: u8 = byte_at(raw_utf8, byte_off) orelse return false;
    \\        if st == 7_u8 {
    \\            return false;
    \\        }
    \\        if st == 1_u8 or st == 2_u8 {
    \\            if st == 1_u8 and tok == b'}' {
    \\                depth -= 1_u32;
    \\                let fr: SwarScope = scopes[(depth as usize) & 63_usize];
    \\                words.push(json.TapeWord.pack(.ObjectEnd, fr.open_word_idx as u64));
    \\                let open_pay: u64 = ((fr.count as u64) << 32_u64) | (words.len() as u64);
    \\                set_swar_word(words, fr.open_word_idx, json.TapeWord.pack(.ObjectStart, open_pay));
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\                continue;
    \\            }
    \\            if tok != b'"' or cur >= idx_slice.len() {
    \\                return false;
    \\            }
    \\            let close_q = idx_slice[cur] as usize;
    \\            cur += 1_usize;
    \\            if not swar_push_string(raw_utf8, byte_off, close_q, words, str_buf) {
    \\                return false;
    \\            }
    \\            scopes[((depth - 1_u32) as usize) & 63_usize].count += 1_u32;
    \\            st = 3_u8;
    \\            continue;
    \\        }
    \\        if st == 3_u8 {
    \\            if tok != b':' {
    \\                return false;
    \\            }
    \\            st = 0_u8;
    \\            continue;
    \\        }
    \\        if st == 4_u8 {
    \\            if tok == b',' {
    \\                st = 2_u8;
    \\                continue;
    \\            }
    \\            if tok == b'}' {
    \\                depth -= 1_u32;
    \\                let fr: SwarScope = scopes[(depth as usize) & 63_usize];
    \\                words.push(json.TapeWord.pack(.ObjectEnd, fr.open_word_idx as u64));
    \\                let open_pay: u64 = ((fr.count as u64) << 32_u64) | (words.len() as u64);
    \\                set_swar_word(words, fr.open_word_idx, json.TapeWord.pack(.ObjectStart, open_pay));
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\                continue;
    \\            }
    \\            return false;
    \\        }
    \\        if st == 6_u8 {
    \\            if tok == b',' {
    \\                st = 0_u8;
    \\                continue;
    \\            }
    \\            if tok == b']' {
    \\                depth -= 1_u32;
    \\                let fr: SwarScope = scopes[(depth as usize) & 63_usize];
    \\                words.push(json.TapeWord.pack(.ArrayEnd, fr.open_word_idx as u64));
    \\                let open_pay: u64 = ((fr.count as u64) << 32_u64) | (words.len() as u64);
    \\                set_swar_word(words, fr.open_word_idx, json.TapeWord.pack(.ArrayStart, open_pay));
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\                continue;
    \\            }
    \\            return false;
    \\        }
    \\        if st == 5_u8 and tok == b']' {
    \\            depth -= 1_u32;
    \\            let fr: SwarScope = scopes[(depth as usize) & 63_usize];
    \\            words.push(json.TapeWord.pack(.ArrayEnd, fr.open_word_idx as u64));
    \\            let empty_arr_len = words.len() as u64;
    \\            set_swar_word(
    \\                words,
    \\                fr.open_word_idx,
    \\                json.TapeWord.pack(.ArrayStart, empty_arr_len),
    \\            );
    \\            st = if depth == 0_u32 => 7_u8
    \\                else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                else 6_u8;
    \\            continue;
    \\        }
    \\
    \\        if depth > 0_u32 and not scopes[((depth - 1_u32) as usize) & 63_usize].is_object {
    \\            scopes[((depth - 1_u32) as usize) & 63_usize].count += 1_u32;
    \\        }
    \\
    \\        match tok {
    \\            b'{' => {
    \\                if depth >= 64_u32 {
    \\                    return false;
    \\                }
    \\                scopes[depth as usize] = SwarScope {
    \\                    is_object: true,
    \\                    open_word_idx: words.len(),
    \\                    count: 0,
    \\                };
    \\                words.push(json.TapeWord.pack(.ObjectStart, 0_u64));
    \\                depth += 1_u32;
    \\                st = 1_u8;
    \\            },
    \\            b'[' => {
    \\                if depth >= 64_u32 {
    \\                    return false;
    \\                }
    \\                scopes[depth as usize] = SwarScope {
    \\                    is_object: false,
    \\                    open_word_idx: words.len(),
    \\                    count: 0,
    \\                };
    \\                words.push(json.TapeWord.pack(.ArrayStart, 0_u64));
    \\                depth += 1_u32;
    \\                st = 5_u8;
    \\            },
    \\            b'"' => {
    \\                if cur >= idx_slice.len() {
    \\                    return false;
    \\                }
    \\                let close_q = idx_slice[cur] as usize;
    \\                cur += 1_usize;
    \\                if not swar_push_string(raw_utf8, byte_off, close_q, words, str_buf) {
    \\                    return false;
    \\                }
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\            },
    \\            b't' => {
    \\                words.push(json.TapeWord.pack(.True, 0_u64));
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\            },
    \\            b'f' => {
    \\                words.push(json.TapeWord.pack(.False, 0_u64));
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\            },
    \\            b'n' => {
    \\                words.push(json.TapeWord.pack(.Null, 0_u64));
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\            },
    \\            b'-' | b'0'..=b'9' => {
    \\                if not swar_push_number(raw_utf8, byte_off, words) {
    \\                    return false;
    \\                }
    \\                st = if depth == 0_u32 => 7_u8
    \\                    else if scopes[((depth - 1_u32) as usize) & 63_usize].is_object => 4_u8
    \\                    else 6_u8;
    \\            },
    \\            _ => return false,
    \\        }
    \\    }
    \\
    \\    if depth != 0_u32 or st != 7_u8 {
    \\        return false;
    \\    }
    \\    words.push(json.TapeWord.pack(.Root, 0_u64));
    \\    let total_w: usize = words.len();
    \\    set_swar_word(words, 0_usize, json.TapeWord.pack(.Root, total_w as u64));
    \\    true
    \\}
    \\
    \\// -------- Structured Boundary Round-Trip & Mutator Suite -------
    \\/| Exercises `256` boundary-aligned structured JSON round-trips and SIMD-vs-SWAR `JsonTape` parity.
    \\fn fuzz_structured_json_simd_vs_swar(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let escapes_pool: [str; 6] = [
    \\        "plain_zero_copy",
    \\        "quote\"bs\\slash/nl\ntab\t",
    \\        "ctrl\x08\x0C\r\\end\"",
    \\        "greek_λ_αβγ",
    \\        "\\\\\"boundary\\\\\"",
    \\        "",
    \\    ];
    \\    let raw_surrogate_pool: [str; 4] = [
    \\        "\\uD834\\uDD1E",
    \\        "\\uD800\\uDF48",
    \\        "\\uD835\\uDF06",
    \\        "\\u0041\\u03BB\\uD834\\uDD1E",
    \\    ];
    \\
    \\    var arena = Arena.new(slab_bytes: 8_192_usize);
    \\    defer arena.release();
    \\    var swar_words = Vec[json.TapeWord].with_capacity(128_usize);
    \\    var swar_strs = Vec[u8].with_capacity(128_usize);
    \\    var lsp_wire: [u8; 2_048] = [0_u8; 2_048];
    \\    var lsp_rbuf: [u8; 256] = [0_u8; 256];
    \\
    \\    var b_idx = 0_usize;
    \\    while b_idx < BOUNDARY_SIZES.len() {
    \\        let target_sz: usize = BOUNDARY_SIZES[b_idx];
    \\        var s_i = 0_usize;
    \\        while s_i < 32_usize {
    \\            arena.reset();
    \\
    \\            if (s_i & 1_usize) == 0_usize {
    \\                // [1] Exact `target_sz` raw JSON with `\uXXXX` surrogate pairs & boundary escapes:
    \\                if target_sz == 0_usize and s_i == 0_usize {
    \\                    if json.parse_tape(&mut arena, b"") is .Ok(_) {
    \\                        return 10;
    \\                    }
    \\                    if build_swar_reference_tape(b"", &mut swar_words, &mut swar_strs) {
    \\                        return 11;
    \\                    }
    \\                } else {
    \\                    let sur_esc: str = raw_surrogate_pool[
    \\                        (next_rng(rng) as usize) % raw_surrogate_pool.len(),
    \\                    ];
    \\                    let i_val: i64 = I64_CORPUS[(next_rng(rng) as usize) % I64_CORPUS.len()];
    \\                    let u_val: u64 = U64_CORPUS[(next_rng(rng) as usize) % U64_CORPUS.len()];
    \\                    var raw_doc = String.with_capacity(560_usize);
    \\                    if target_sz > 0_usize and target_sz <= 65_usize {
    \\                        raw_doc.push_str("{\"s\":\"");
    \\                        raw_doc.push_str(sur_esc);
    \\                        raw_doc.push_str("\",\"k\":\"\\\\\\\"\",\"p\":\"");
    \\                        let closing = "\"}";
    \\                        while raw_doc.len() + closing.len() < target_sz {
    \\                            if (raw_doc.len() + closing.len() + 2_usize) <= target_sz
    \\                                and (raw_doc.len() == 62_usize or raw_doc.len() == 63_usize) {
    \\                                raw_doc.push_str("\\\\");
    \\                            } else {
    \\                                raw_doc.push_char('x');
    \\                            }
    \\                        }
    \\                        raw_doc.push_str(closing);
    \\                    } else {
    \\                        raw_doc.push_str(
    \\                            f"{{\"u\":{u_val},\"i\":{i_val},\"e\":1.25e-18,\"s\":\"{sur_esc}\",\"a\":[true,false,null,-0],\"p\":\"",
    \\                        );
    \\                        let closing = "\"}";
    \\                        let goal: usize = if target_sz >= raw_doc.len() + closing.len() => target_sz
    \\                            else 128_usize;
    \\                        while raw_doc.len() + closing.len() < goal {
    \\                            if (raw_doc.len() + closing.len() + 2_usize) <= goal
    \\                                and ((raw_doc.len() & 63_usize) == 63_usize) {
    \\                                raw_doc.push_str("\\\"");
    \\                            } else {
    \\                                raw_doc.push_char('p');
    \\                            }
    \\                        }
    \\                        raw_doc.push_str(closing);
    \\                    }
    \\
    \\                    if target_sz >= 63_usize and raw_doc.len() != target_sz {
    \\                        return 12;
    \\                    }
    \\
    \\                    let simd_tape: json.JsonTape = json.parse_tape(&mut arena, raw_doc.as_bytes())
    \\                        catch return 13;
    \\                    if not build_swar_reference_tape(
    \\                        raw_doc.as_bytes(),
    \\                        &mut swar_words,
    \\                        &mut swar_strs,
    \\                    ) {
    \\                        return 14;
    \\                    }
    \\                    let simd_words: &[json.TapeWord] = simd_tape.words;
    \\                    let swar_slice: &[json.TapeWord] = swar_words.as_slice();
    \\                    if simd_words.len() != swar_slice.len() {
    \\                        return 15;
    \\                    }
    \\                    var w_i = 0_usize;
    \\                    while w_i < simd_words.len() and w_i < swar_slice.len() {
    \\                        if simd_words[w_i].raw != swar_slice[w_i].raw {
    \\                            return 16;
    \\                        }
    \\                        fold_hash(digest, simd_words[w_i].raw);
    \\                        w_i += 1_usize;
    \\                    }
    \\                    if simd_tape.string_buf != swar_strs.as_slice() {
    \\                        return 17;
    \\                    }
    \\                }
    \\            } else {
    \\                // [2] `@derive(Serialize, Deserialize)` round-trip + SIMD-vs-SWAR parity + LSP framing:
    \\                let item_count: usize = (next_rng(rng) as usize) % 3_usize;
    \\                var items = Vec[FuzzJsonItem].with_capacity(item_count);
    \\                var it_i = 0_usize;
    \\                while it_i < item_count {
    \\                    let lbl: str = escapes_pool[(next_rng(rng) as usize) % escapes_pool.len()];
    \\                    items.push(
    \\                        FuzzJsonItem {
    \\                            item_id: U64_CORPUS[(next_rng(rng) as usize) % U64_CORPUS.len()],
    \\                            delta_i64: I64_CORPUS[(next_rng(rng) as usize) % I64_CORPUS.len()],
    \\                            ratio_f64: F64_CORPUS[(next_rng(rng) as usize) % F64_CORPUS.len()],
    \\                            label: String.from_str(lbl),
    \\                            note: if (next_rng(rng) & 1_u64) == 0_u64 => .None
    \\                                else .Some(String.from_str("opt_v")),
    \\                        },
    \\                    );
    \\                    it_i += 1_usize;
    \\                }
    \\                let ev_val: FuzzJsonTag = match next_rng(rng) % 3_u64 {
    \\                    0_u64 => .Idle,
    \\                    1_u64 => .Count(I64_CORPUS[(next_rng(rng) as usize) % I64_CORPUS.len()]),
    \\                    _ => .Pair(-42, (s_i & 2_usize) == 0_usize),
    \\                };
    \\                var pad_buf = String.with_capacity(
    \\                    if target_sz > 64_usize => target_sz else 16_usize,
    \\                );
    \\                let pad_goal: usize = if target_sz > 128_usize => target_sz / 2_usize
    \\                    else target_sz / 4_usize;
    \\                var p_k = 0_usize;
    \\                while p_k < pad_goal {
    \\                    pad_buf.push_char('b');
    \\                    p_k += 1_usize;
    \\                }
    \\                let doc = FuzzJsonDoc {
    \\                    seq: U64_CORPUS[(next_rng(rng) as usize) % U64_CORPUS.len()],
    \\                    signed_big: I64_CORPUS[(next_rng(rng) as usize) % I64_CORPUS.len()],
    \\                    sci_val: F64_CORPUS[(next_rng(rng) as usize) % F64_CORPUS.len()],
    \\                    escaped_txt: String.from_str(
    \\                        escapes_pool[(next_rng(rng) as usize) % escapes_pool.len()],
    \\                    ),
    \\                    pad: own pad_buf,
    \\                    ev: ev_val,
    \\                    items: own items,
    \\                };
    \\
    \\                let encoded: String = json.to_string(&doc) catch return 18;
    \\                let decoded: FuzzJsonDoc = json.from_str[FuzzJsonDoc](&mut arena, encoded.as_str())
    \\                    catch return 19;
    \\                if decoded.seq != doc.seq
    \\                    or decoded.signed_big != doc.signed_big
    \\                    or @bit_cast[u64](decoded.sci_val) != @bit_cast[u64](doc.sci_val)
    \\                    or decoded.escaped_txt != doc.escaped_txt
    \\                    or decoded.pad != doc.pad
    \\                    or decoded.ev != doc.ev
    \\                    or decoded.items != doc.items {
    \\                    return 20;
    \\                }
    \\
    \\                let dto_tape: json.JsonTape = json.parse_tape(&mut arena, encoded.as_bytes())
    \\                    catch return 21;
    \\                if not build_swar_reference_tape(
    \\                    encoded.as_bytes(),
    \\                    &mut swar_words,
    \\                    &mut swar_strs,
    \\                ) {
    \\                    return 22;
    \\                }
    \\                let dto_words: &[json.TapeWord] = dto_tape.words;
    \\                let dto_swar: &[json.TapeWord] = swar_words.as_slice();
    \\                if dto_words.len() != dto_swar.len() {
    \\                    return 23;
    \\                }
    \\                var dw_i = 0_usize;
    \\                while dw_i < dto_words.len() and dw_i < dto_swar.len() {
    \\                    if dto_words[dw_i].raw != dto_swar[dw_i].raw {
    \\                        return 24;
    \\                    }
    \\                    dw_i += 1_usize;
    \\                }
    \\
    \\                if (s_i & 7_usize) == 1_usize {
    \\                    var lsp_sw = SliceWriter.new(&mut lsp_wire);
    \\                    var lsp_w: Writer = lsp_sw.as_writer();
    \\                    json.write_lsp_frame(&mut lsp_w, &doc) catch return 25;
    \\                    var brd = ByteReader.new(lsp_sw.written());
    \\                    var bufr = BufReader.over_slice(brd.as_reader(), &mut lsp_rbuf);
    \\                    let lsp_tape: json.JsonTape = json.read_lsp_frame(&mut arena, &mut bufr)
    \\                        catch return 26;
    \\                    if lsp_tape.words.len() != dto_tape.words.len() {
    \\                        return 27;
    \\                    }
    \\                }
    \\            }
    \\
    \\            s_i += 1_usize;
    \\        }
    \\        b_idx += 1_usize;
    \\    }
    \\    0
    \\}
    \\
    \\/| Exercises `304` adversarial JSON mutations and `32` malformed LSP `Content-Length` frames.
    \\fn fuzz_adversarial_json_and_lsp(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let invalid_fixed: [&[u8]; 20] = [
    \\                          b"",        b"\"\\uD800\"",        b"\"\\uDBFF\"",        b"\"\\uDC00\"",
    \\               b"\"\\uDFFF\"", b"\"\\uD834\\u0041\"", b"\"\\uD834\\uD834\"",        b"\"\\uD834\"",
    \\                   b"\"\\q\"",        b"\"\\u12G4\"",         b"\"unclosed",                 b"01",
    \\                       b"-00",                 b"+1",                 b"1.",                b"1e+",
    \\                     b"1e400",        b"{} trailing",  &[b'"', 0x0A_u8, b'"'], &[
    \\            b'"',
    \\            0x80_u8,
    \\            b'"',
    \\        ],
    \\    ];
    \\
    \\    var arena = Arena.new(slab_bytes: 8_192_usize);
    \\    defer arena.release();
    \\    let baseline_blocks: u64 = snapshot_alloc_telemetry().live_system_blocks;
    \\
    \\    var idx = 0_usize;
    \\    while idx < 304_usize {
    \\        arena.reset();
    \\        var buf = Vec[u8].with_capacity(256_usize);
    \\        let cat: usize = idx % 8_usize;
    \\        match cat {
    \\            0_usize => {
    \\                // Static RFC 8259 / surrogate / invalid-UTF-8 edge corpus:
    \\                buf.extend_from_slice(invalid_fixed[idx % invalid_fixed.len()]);
    \\            },
    \\            1_usize => {
    \\                // Deep `[` or `{"a":` nesting strictly exceeding `MAX_JSON_DEPTH = 64`:
    \\                let depth: usize = 65_usize + ((next_rng(rng) as usize) % 24_usize);
    \\                var d_i = 0_usize;
    \\                while d_i < depth {
    \\                    buf.push(b'[');
    \\                    d_i += 1_usize;
    \\                }
    \\                buf.push(b'0');
    \\                d_i = 0_usize;
    \\                while d_i < depth {
    \\                    buf.push(b']');
    \\                    d_i += 1_usize;
    \\                }
    \\            },
    \\            2_usize => {
    \\                // Unescaped `< 0x20` control byte inside `>= 64 B` SIMD block string interior:
    \\                buf.extend_from_slice(
    \\                    b"{\"pad\":\"01234567890123456789012345678901234567890123456789012345",
    \\                );
    \\                buf.push(((next_rng(rng) as u8) & 0x1F_u8));
    \\                buf.extend_from_slice(b"tail\"}");
    \\            },
    \\            3_usize => {
    \\                // Malformed UTF-8 sequences (overlong 2B/3B, UTF-8 surrogate `0xED 0xA0 0x80`, `0xF5`):
    \\                buf.extend_from_slice(b"{\"k\":\"");
    \\                match next_rng(rng) % 4_u64 {
    \\                    0_u64 => buf.extend_from_slice(&[0xC0_u8, 0xAF_u8]),
    \\                    1_u64 => buf.extend_from_slice(&[0xE0_u8, 0x80_u8, 0x80_u8]),
    \\                    2_u64 => buf.extend_from_slice(&[0xED_u8, 0xA0_u8, 0x80_u8]),
    \\                    _ => buf.extend_from_slice(&[0xF4_u8, 0x90_u8, 0x80_u8, 0x80_u8]),
    \\                }
    \\                buf.extend_from_slice(b"\"}");
    \\            },
    \\            4_usize => {
    \\                // Truncated valid nested JSON at random prefix cut:
    \\                var full_doc = Vec[u8].with_capacity(112_usize);
    \\                full_doc.extend_from_slice(
    \\                    b"{\"seq\":42,\"signed_big\":-9,\"sci_val\":1.5e10,\"escaped_txt\":\"a\\nb\",",
    \\                );
    \\                full_doc.extend_from_slice(b"\"pad\":\"x\",\"ev\":\"Idle\",\"items\":[]}");
    \\                let full_slice: &[u8] = full_doc.as_slice();
    \\                let cut: usize = (next_rng(rng) as usize) % full_slice.len();
    \\                if cut <= full_slice.len() {
    \\                    buf.extend_from_slice(full_slice[0..cut]);
    \\                }
    \\            },
    \\            5_usize => {
    \\                // Lone high surrogate followed by random hex escape inside `> 64 B` payload:
    \\                buf.extend_from_slice(
    \\                    b"{\"long_prefix_crossing_64b_simd_lane_boundary________________\":\"\\uD83D\\u007A\"}",
    \\                );
    \\            },
    \\            6_usize => {
    \\                // Unknown field against `@serde(deny_unknown_fields: true)`:
    \\                buf.extend_from_slice(
    \\                    b"{\"seq\":1,\"signed_big\":0,\"sci_val\":0.0,\"escaped_txt\":\"\",",
    \\                );
    \\                buf.extend_from_slice(b"\"pad\":\"\",\"ev\":\"Idle\",\"items\":[],\"rogue\":1}");
    \\            },
    \\            _ => {
    \\                // Random bit-flipped / Havoc byte buffer:
    \\                let r_len: usize = 1_usize + ((next_rng(rng) as usize) % 96_usize);
    \\                var b_i = 0_usize;
    \\                while b_i < r_len {
    \\                    buf.push((next_rng(rng) & 0xFF_u64) as u8);
    \\                    b_i += 1_usize;
    \\                }
    \\            },
    \\        }
    \\
    \\        let res: FuzzJsonDoc!serde.SerdeError = json.from_slice[FuzzJsonDoc](
    \\            &mut arena,
    \\            buf.as_slice(),
    \\        );
    \\        if cat <= 6_usize and res is .Ok(_) {
    \\            return 30 + (cat as i32);
    \\        }
    \\        if res is .Err(ser_err) {
    \\            fold_hash(digest, (ser_err.kind as u8) as u64);
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\
    \\    // [2] `32` malformed LSP `Content-Length` frame vectors:
    \\    var lsp_rbuf: [u8; 128] = [0_u8; 128];
    \\    var flood_hdr = Vec[u8].with_capacity(8_400_usize);
    \\    var fl_i = 0_usize;
    \\    while fl_i < 8_300_usize {
    \\        flood_hdr.push(b'X');
    \\        fl_i += 1_usize;
    \\    }
    \\
    \\    var lsp_i = 0_usize;
    \\    while lsp_i < 32_usize {
    \\        arena.reset();
    \\        let bad_frame: &[u8] = match lsp_i % 8_usize {
    \\            0_usize => b"Content-Type: utf-8\r\n\r\n{}",
    \\            1_usize => b"Content-Length: 2\n\n{}",
    \\            2_usize => b"Content-Length: -5\r\n\r\n{}",
    \\            3_usize => b"Content-Length: 0x10\r\n\r\n{}",
    \\            4_usize => b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}",
    \\            5_usize => b"Content-Length: 99999999\r\n\r\n{}",
    \\            6_usize => b"Content-Length: 40\r\n\r\n{\"short\":true}",
    \\            _ => if lsp_i == 7_usize => flood_hdr.as_slice() else b"Content-Length: 3\r\n\r\n{bad",
    \\        };
    \\        var brd = ByteReader.new(bad_frame);
    \\        var bufr = BufReader.over_slice(brd.as_reader(), &mut lsp_rbuf);
    \\        let frame_res = json.read_lsp_frame(&mut arena, &mut bufr, max_bytes: 1_024_usize);
    \\        if frame_res is .Ok(_) {
    \\            return 45;
    \\        }
    \\        fold_hash(digest, (lsp_i as u64) ^ 0xA5_u64);
    \\        lsp_i += 1_usize;
    \\    }
    \\
    \\    if snapshot_alloc_telemetry().live_system_blocks > baseline_blocks + 4_u64 {
    \\        return 46;
    \\    }
    \\    0
    \\}
    \\
    \\// ------------------------------------- PUBLIC API --------------------------------------
    \\/| Runs all `592` structured SIMD-vs-SWAR JSON, round-trip, and adversarial LSP/JSON vectors.
    \\pub fn run_fuzz() -> i32 {
    \\    var rng = 0x57D0_4A50_F022_0002_u64;
    \\    var digest = 0xCBF2_9CE4_8422_2325_u64;
    \\
    \\    let ok_rc: i32 = fuzz_structured_json_simd_vs_swar(&mut rng, &mut digest);
    \\    if ok_rc != 0 {
    \\        return ok_rc;
    \\    }
    \\    let adv_rc: i32 = fuzz_adversarial_json_and_lsp(&mut rng, &mut digest);
    \\    if adv_rc != 0 {
    \\        return adv_rc;
    \\    }
    \\    if digest == 0_u64 {
    \\        return 49;
    \\    }
    \\    42
    \\}
    \\
;

/// Embedded `.cx` fuzz probe for lossless `cx.serde.toml` CST, `TomlEditor`, and fail-closed inputs.
const FUZZ_TOML_PROBE_SRC =
    \\/# Deterministic TOML v1.1 Lossless CST, Round-Trip, and Surgical `TomlEditor` Fuzz Probe (`STD-04` §2.3)
    \\/#
    \\/# Exercises `204` structured `corex.toml`/`corex.lock` documents verifying `concat(tokens) == source`,
    \\/# `to_string -> from_str` parity, and randomized `TomlEditor` patch sequences preserving `# comments`,
    \\/# plus `204` corrupted/mutated TOML inputs asserting fail-closed `SerdeError` rejection across 4 tiers.
    \\/#
    \\/# All `#soa` token columns, CST spans, and `ByteTextEdit` invariants are checked deterministically.
    \\
    \\use cx.cli.{ByteTextEdit, TransactionalPatcher};
    \\use cx.col.Vec;
    \\use cx.crypto.wyhash;
    \\use cx.mem.Arena;
    \\use cx.serde.{self, toml};
    \\use cx.str.{String, from_utf8};
    \\
    \\// ---------------------------------------- TYPES ----------------------------------------
    \\/| Dotted-key `meta.*` table (`meta.edition`, `meta.mode`).
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzTomlMeta {
    \\    /| Edition string (`meta.edition`).
    \\    edition: String,
    \\    /| Mode string (`meta.mode`).
    \\    mode: String,
    \\}
    \\
    \\/| TOML v1.1 multiline inline table (`inline_cfg = { … }`).
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzTomlInline {
    \\    /| Profile selector.
    \\    profile: String,
    \\    /| Escaped `\e` / `\xHH` tag.
    \\    tag: String,
    \\}
    \\
    \\/| `[dependencies]` table (`exercising set_key and remove_key`).
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzTomlDeps {
    \\    /| Retained core runtime dependency.
    \\    core_rt: String,
    \\    /| Surgically inserted extra dependency.
    \\    @serde(skip_if_none: true, default_if_missing: true)
    \\    extra_dep: String? = .None,
    \\    /| Optional legacy dependency removed by `TomlEditor.remove_key`.
    \\    @serde(skip_if_none: true, default_if_missing: true)
    \\    legacy_dep: String? = .None,
    \\}
    \\
    \\/| `[package]` section inside `FuzzTomlDoc` exercising `set_key`, `array_push_unique`, & `array_remove`.
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzTomlPkg {
    \\    /| Package name.
    \\    name: String,
    \\    /| SemVer version string (`updated via TomlEditor.set_key`).
    \\    version: String,
    \\    /| Optimization level.
    \\    opt_level: u32 = 2,
    \\    /| Optional description (`inserted surgically via TomlEditor.set_key`).
    \\    @serde(skip_if_none: true, default_if_missing: true)
    \\    summary: String? = .None,
    \\    /| Feature flag array (`modified via array_push_unique and array_remove`).
    \\    default_set: Vec[String],
    \\}
    \\
    \\/| `[[lock_pkg]]` array-of-tables entry inside `FuzzTomlDoc`.
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzTomlLockEntry {
    \\    /| Locked package name.
    \\    pkg_name: String,
    \\    /| Checksum or RFC 3339 timestamp string.
    \\    stamp: String,
    \\    /| Multiline note exercising `"""…"""` and `'''…'''`.
    \\    notes: String,
    \\}
    \\
    \\/| Complete `corex.toml` + `corex.lock` hybrid manifest decoded before and after `TomlEditor` edits.
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzTomlDoc {
    \\    /| Dotted-key `meta.*` table (`meta.edition`, `meta.mode`).
    \\    meta: FuzzTomlMeta,
    \\    /| TOML v1.1 multiline inline table with comments and trailing commas.
    \\    inline_cfg: FuzzTomlInline,
    \\    /| `[package]` section.
    \\    package: FuzzTomlPkg,
    \\    /| `[dependencies]` table (`exercising set_key and remove_key`).
    \\    dependencies: FuzzTomlDeps,
    \\    /| `[[lock_pkg]]` array-of-tables.
    \\    lock_pkg: Vec[FuzzTomlLockEntry],
    \\}
    \\
    \\// -------------------------------------- INTERNALS --------------------------------------
    \\/| Advances a deterministic SplitMix64 state and returns the next 64-bit word.
    \\fn next_rng(state: &mut u64, /) -> u64 {
    \\    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;
    \\    var mixed: u64 = state.*;
    \\    mixed = (mixed ^ (mixed >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;
    \\    mixed = (mixed ^ (mixed >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;
    \\    mixed ^ (mixed >> 31_u64)
    \\}
    \\
    \\/| Folds a 64-bit value into `acc`.
    \\fn fold_hash(acc: &mut u64, val: u64, /) {
    \\    acc.* = (acc.* ^ val) *% 0x0000_0100_0000_01B3_u64;
    \\}
    \\
    \\/| Resolves the exact byte length of token `tok_idx` (handling `len_overflow` in `large_lengths`).
    \\fn resolve_toml_tok_len(buf: &toml.TomlTokenBuffer, tok_idx: usize, raw_len: u16, is_ovf: bool, /) -> usize {
    \\    if not is_ovf {
    \\        return raw_len as usize;
    \\    }
    \\    let ovf_slice: &[(u32, u32)] = buf.large_lengths.as_slice();
    \\    var idx = 0_usize;
    \\    while idx < ovf_slice.len() {
    \\        let (k_idx, full_len) = ovf_slice[idx];
    \\        if (k_idx as usize) == tok_idx {
    \\            return full_len as usize;
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\    raw_len as usize
    \\}
    \\
    \\/| Verifies 100% byte-for-byte `concat(tokens) == source` lossless CST token coverage.
    \\fn is_cst_lossless_equal(cst: &toml.TomlCstArena, expected_src: str, /) -> bool {
    \\    if cst.tokens.source != expected_src {
    \\        return false;
    \\    }
    \\    let src_bytes: &[u8] = expected_src.as_bytes();
    \\    let tok_count: usize = cst.tokens.tokens.len();
    \\    let kinds: &[toml.TomlTokenKind] = cst.tokens.tokens.kind;
    \\    let flags_col: &[toml.TomlTokenFlags] = cst.tokens.tokens.flags;
    \\    let lens: &[u16] = cst.tokens.tokens.byte_len;
    \\    let offsets: &[u32] = cst.tokens.tokens.byte_offset;
    \\
    \\    var reassembled = Vec[u8].with_capacity(src_bytes.len());
    \\    var cursor = 0_usize;
    \\    var idx = 0_usize;
    \\    while idx < tok_count
    \\        and idx < kinds.len()
    \\        and idx < flags_col.len()
    \\        and idx < lens.len()
    \\        and idx < offsets.len() {
    \\        let kind: toml.TomlTokenKind = kinds[idx];
    \\        let off = offsets[idx] as usize;
    \\        if off != cursor {
    \\            return false;
    \\        }
    \\        if kind == .Eof {
    \\            break;
    \\        }
    \\        let flg: toml.TomlTokenFlags = flags_col[idx];
    \\        let t_len: usize = resolve_toml_tok_len(&cst.tokens, idx, lens[idx], flg.len_overflow);
    \\        let end_off: usize = off + t_len;
    \\        if off > end_off or end_off > src_bytes.len() {
    \\            return false;
    \\        }
    \\        reassembled.extend_from_slice(src_bytes[off..end_off]);
    \\        cursor = end_off;
    \\        idx += 1_usize;
    \\    }
    \\    cursor == src_bytes.len() and reassembled.as_slice() == src_bytes
    \\}
    \\
    \\/| Checks whether `vec` contains string `needle`.
    \\fn has_str_elem(vec: &Vec[String], needle: str, /) -> bool {
    \\    let items: &[String] = vec.as_slice();
    \\    var idx = 0_usize;
    \\    while idx < items.len() {
    \\        if items[idx].as_str() == needle {
    \\            return true;
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\    false
    \\}
    \\
    \\/| Exercises `204` lossless CST round-trips, `to_string -> from_str` parity, and `TomlEditor` edits.
    \\fn fuzz_valid_toml_cst_and_editor(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let dt_pool: [str; 4] = [
    \\        "07:32",
    \\        "2026-11-20 11:52Z",
    \\        "2026-12-03T16:41:10Z",
    \\        "2026-05-01",
    \\    ];
    \\    let ml_notes_pool: [str; 4] = [
    \\        "\"\"\"\nalpha line\nbeta line\"\"\"",
    \\        "'''raw literal\\nkept verbatim'''",
    \\        "\"\\e[32mok\\x21\"",
    \\        "'single-line-literal'",
    \\    ];
    \\
    \\    var cst_arena = Arena.new(slab_bytes: 4_096_usize);
    \\    defer cst_arena.release();
    \\    var ed_arena = Arena.new(slab_bytes: 4_096_usize);
    \\    defer ed_arena.release();
    \\    var doc_arena = Arena.new(slab_bytes: 4_096_usize);
    \\    defer doc_arena.release();
    \\
    \\    var doc_i = 0_usize;
    \\    while doc_i < 204_usize {
    \\        cst_arena.reset();
    \\        ed_arena.reset();
    \\        doc_arena.reset();
    \\        let ver_num: u32 = ((next_rng(rng) % 9_u64) as u32) + 1_u32;
    \\        let mode_lbl: str = if (next_rng(rng) & 1_u64) == 0_u64 => "strict" else "fast";
    \\        let use_multiline_arr: bool = (next_rng(rng) & 1_u64) != 0_u64;
    \\        let has_legacy: bool = (doc_i & 1_usize) == 0_usize;
    \\        let dt_lit: str = dt_pool[(next_rng(rng) as usize) % dt_pool.len()];
    \\        let ml_lit: str = ml_notes_pool[(next_rng(rng) as usize) % ml_notes_pool.len()];
    \\
    \\        var src = String.with_capacity(768_usize);
    \\        src.push_str("# Header comment: CoreX manifest lossless CST seed\n");
    \\        src.push_str(
    \\            f"meta.edition = \"2026\" # meta_edition_inline\nmeta.mode = \"{mode_lbl}\"\n",
    \\        );
    \\        src.push_str("inline_cfg = {\n  # v1.1 multiline inline comment\n");
    \\        src.push_str("  profile = \"release\",\n  tag = \"\\e\\x41\",\n}\n\n");
    \\        src.push_str("# Package metadata doc block\n[package]\n");
    \\        src.push_str(f"name = \"pkg_{doc_i}\"\n");
    \\        src.push_str(f"version = \"0.1.{ver_num}\" # keep_version_inline_comment\n");
    \\        src.push_str("opt_level = 2\n");
    \\        if use_multiline_arr {
    \\            src.push_str("default_set = [\n    \"simd\",\n    \"tls\",\n]\n\n");
    \\        } else {
    \\            src.push_str("default_set = [\"simd\", \"tls\"]\n\n");
    \\        }
    \\        src.push_str("# Dependencies doc comment before [dependencies]\n[dependencies]\n");
    \\        src.push_str("core_rt = \"1.0.0\" # keep_core_rt_comment\n");
    \\        if has_legacy {
    \\            src.push_str("legacy_dep = \"0.0.9\" # dropped_with_legacy\n");
    \\        }
    \\        src.push_str("\n# Lockfile array-of-tables doc comment\n[[lock_pkg]]\n");
    \\        src.push_str(f"pkg_name = \"dep_a\"\nstamp = {dt_lit}\nnotes = {ml_lit}\n");
    \\
    \\        // [1] Lossless CST parse & 100% byte-for-byte token stream reconstruction:
    \\        let cst: toml.TomlCstArena = toml.parse_cst(&mut cst_arena, src.as_str(), spec: .V1_1)
    \\            catch return 10;
    \\        if not is_cst_lossless_equal(&cst, src.as_str()) {
    \\            return 11;
    \\        }
    \\        // [2] `@derive(Serialize, Deserialize)` `to_string -> from_str` parity on every 8th iteration:
    \\        if (doc_i & 7_usize) == 0_usize {
    \\            let orig_doc: FuzzTomlDoc = toml.from_str[FuzzTomlDoc](
    \\                &mut doc_arena,
    \\                src.as_str(),
    \\                spec: .V1_1,
    \\            ) catch return 12;
    \\            let emitted: String = toml.to_string(&orig_doc) catch return 13;
    \\            {
    \\                let round_doc: FuzzTomlDoc = toml.from_str[FuzzTomlDoc](
    \\                    &mut ed_arena,
    \\                    emitted.as_str(),
    \\                ) catch return 14;
    \\                if round_doc != orig_doc {
    \\                    return 15;
    \\                }
    \\            }
    \\            let emitted_cst: toml.TomlCstArena = toml.parse_cst(
    \\                &mut ed_arena,
    \\                emitted.as_str(),
    \\            ) catch return 16;
    \\            if not is_cst_lossless_equal(&emitted_cst, emitted.as_str()) {
    \\                return 17;
    \\            }
    \\            ed_arena.reset();
    \\            doc_arena.reset();
    \\        }
    \\
    \\        // [3] Randomized surgical `TomlEditor` sequence (`set_key`, `remove_key`, `array_push_unique`, `array_remove`):
    \\        var editor = toml.TomlEditor.new(&mut ed_arena, &cst);
    \\        let pkg_path: [str; 1] = ["package"];
    \\        let deps_path: [str; 1] = ["dependencies"];
    \\
    \\        let expected_ver: str = if (doc_i & 1_usize) == 0_usize => "2.0.0" else "3.1.4";
    \\        editor.set_key(
    \\            &pkg_path,
    \\            "version",
    \\            if (doc_i & 1_usize) == 0_usize => "\"2.0.0\"" else "\"3.1.4\"",
    \\        );
    \\
    \\        let insert_summary: bool = (next_rng(rng) & 1_u64) == 0_u64;
    \\        if insert_summary {
    \\            editor.set_key(&pkg_path, "summary", "\"surgical summary\"");
    \\        }
    \\        editor.set_key(&deps_path, "extra_dep", "\"1.4.2\"");
    \\        if has_legacy and not editor.remove_key(&deps_path, "legacy_dep") {
    \\            return 18;
    \\        }
    \\
    \\        // Duplicate `array_push_unique` of existing `"simd"` must return `false`:
    \\        if editor.array_push_unique(&pkg_path, "default_set", "\"simd\"") {
    \\            return 19;
    \\        }
    \\        let push_fuzz_feat: bool = (next_rng(rng) & 1_u64) == 0_u64;
    \\        if push_fuzz_feat {
    \\            if not editor.array_push_unique(&pkg_path, "default_set", "\"fuzz\"") {
    \\                return 20;
    \\            }
    \\        } else if not editor.array_remove(&pkg_path, "default_set", "\"tls\"") {
    \\            return 21;
    \\        }
    \\
    \\        let edits_view: &[ByteTextEdit] = editor.finish_edits();
    \\        let patched: str = editor.apply_to_str();
    \\        let via_patcher: str = TransactionalPatcher.apply_in_memory(
    \\            &mut doc_arena,
    \\            src.as_str(),
    \\            edits_view,
    \\        ) catch return 22;
    \\        if patched != via_patcher {
    \\            return 23;
    \\        }
    \\
    \\        // Verify every untouched `# comment` (top, inline, and section-leading doc blocks) survived:
    \\        if not patched.contains("# Header comment: CoreX manifest lossless CST seed\n")
    \\            or not patched.contains("# meta_edition_inline")
    \\            or not patched.contains("# v1.1 multiline inline comment")
    \\            or not patched.contains("# Package metadata doc block\n[package]")
    \\            or not patched.contains("# keep_version_inline_comment")
    \\            or not patched.contains(
    \\                "# Dependencies doc comment before [dependencies]\n[dependencies]",
    \\            )
    \\            or not patched.contains("# keep_core_rt_comment")
    \\            or not patched.contains("# Lockfile array-of-tables doc comment\n[[lock_pkg]]") {
    \\            return 24;
    \\        }
    \\
    \\        // Re-parse patched TOML into typed `FuzzTomlDoc` (plus lossless CST every 4th iteration):
    \\        if (doc_i & 3_usize) == 0_usize {
    \\            let patched_cst: toml.TomlCstArena = toml.parse_cst(
    \\                &mut doc_arena,
    \\                patched,
    \\                spec: .V1_1,
    \\            ) catch return 25;
    \\            if not is_cst_lossless_equal(&patched_cst, patched) {
    \\                return 26;
    \\            }
    \\        }
    \\        let patched_doc: FuzzTomlDoc = toml.from_str[FuzzTomlDoc](
    \\            &mut doc_arena,
    \\            patched,
    \\            spec: .V1_1,
    \\        ) catch return 27;
    \\
    \\        if patched_doc.package.version.as_str() != expected_ver {
    \\            return 28;
    \\        }
    \\        if insert_summary
    \\            and patched_doc.package.summary != .Some(String.from_str("surgical summary")) {
    \\            return 29;
    \\        }
    \\        if patched_doc.dependencies.extra_dep != .Some(String.from_str("1.4.2"))
    \\            or patched_doc.dependencies.legacy_dep is .Some(_) {
    \\            return 30;
    \\        }
    \\        if push_fuzz_feat {
    \\            if not has_str_elem(&patched_doc.package.default_set, "fuzz")
    \\                or not has_str_elem(&patched_doc.package.default_set, "tls") {
    \\                return 31;
    \\            }
    \\        } else if has_str_elem(&patched_doc.package.default_set, "tls") {
    \\            return 32;
    \\        }
    \\
    \\        fold_hash(digest, wyhash.hash(patched.as_bytes(), doc_i as u64));
    \\        doc_i += 1_usize;
    \\    }
    \\    0
    \\}
    \\
    \\/| Exercises `204` corrupted/mutated TOML inputs asserting fail-closed `SerdeError` rejection.
    \\fn fuzz_corrupted_toml_inputs(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let static_bad: [str; 14] = [
    \\                                  "dup = 1\ndup = 2\n",
    \\                                  "a.b = 1\na.b = 2\n",
    \\        "[sec]\nx = 1\n[other]\ny = 2\n[sec]\nz = 3\n",
    \\                        "inl = { a = 1 }\ninl.b = 2\n",
    \\                        "[inl]\na = 1\n[inl]\nb = 2\n",
    \\                                          "k = null\n",
    \\                                "s = \"unterminated\n",
    \\                                 "s = '''unterminated",
    \\                              "s = \"\"\"unterminated",
    \\                                       "s = \"\\q\"\n",
    \\                                   "s = \"\\uD800\"\n",
    \\                                               "= 1\n",
    \\                                  "[unclosed\nx = 1\n",
    \\                                  "arr = [1, 2,, 3]\n",
    \\    ];
    \\    let v11_only: [str; 5] = [
    \\        "esc = \"\\e\"\n",
    \\        "hex = \"\\x41\"\n",
    \\        "tm = 07:32\n",
    \\        "it = { a = 1, }\n",
    \\        "it = {\n  a = 1\n}\n",
    \\    ];
    \\
    \\    var arena = Arena.new(slab_bytes: 8_192_usize);
    \\    defer arena.release();
    \\
    \\    var idx = 0_usize;
    \\    while idx < 204_usize {
    \\        arena.reset();
    \\        let mode: usize = idx % 6_usize;
    \\        match mode {
    \\            0_usize => {
    \\                // Static duplicate-key, reopened-table, inline-extension, & syntax errors:
    \\                let bad_src: str = static_bad[idx % static_bad.len()];
    \\                let res: toml.TomlCstArena!serde.SerdeError = toml.parse_cst(&mut arena, bad_src);
    \\                if res is .Ok(_) {
    \\                    return 40;
    \\                }
    \\                if res is .Err(err) {
    \\                    fold_hash(digest, (err.kind as u8) as u64);
    \\                }
    \\            },
    \\            1_usize => {
    \\                // Illegal control bytes (`0x00..=0x08`, `0x0B..=0x1F`, `0x7F`) inside `# comment`:
    \\                let ctrl_pool: [u8; 8] = [0x00, 0x01, 0x07, 0x08, 0x0B, 0x1B, 0x1F, 0x7F];
    \\                let bad_b: u8 = ctrl_pool[(next_rng(rng) as usize) % ctrl_pool.len()];
    \\                var raw = Vec[u8].with_capacity(24_usize);
    \\                raw.extend_from_slice(b"key = 1 # bad ");
    \\                raw.push(bad_b);
    \\                raw.push(b'\n');
    \\                if from_utf8(raw.as_slice()) is .Ok(bad_comment_str) {
    \\                    if toml.parse_cst(&mut arena, bad_comment_str) is .Ok(_) {
    \\                        return 41;
    \\                    }
    \\                }
    \\                fold_hash(digest, bad_b as u64);
    \\            },
    \\            2_usize => {
    \\                // Nesting depth `65..80` strictly exceeding `MAX_TOML_DEPTH = 64`:
    \\                let depth: usize = 65_usize + ((next_rng(rng) as usize) % 16_usize);
    \\                var deep = String.with_capacity((depth * 2_usize) + 12_usize);
    \\                deep.push_str("deep = ");
    \\                var d_i = 0_usize;
    \\                while d_i < depth {
    \\                    deep.push_char('[');
    \\                    d_i += 1_usize;
    \\                }
    \\                deep.push_char('1');
    \\                d_i = 0_usize;
    \\                while d_i < depth {
    \\                    deep.push_char(']');
    \\                    d_i += 1_usize;
    \\                }
    \\                deep.push_char('\n');
    \\                if toml.parse_cst(&mut arena, deep.as_str()) is .Ok(_) {
    \\                    return 42;
    \\                }
    \\                fold_hash(digest, depth as u64);
    \\            },
    \\            3_usize => {
    \\                // TOML v1.1 constructs must fail closed under `TomlSpec.V1_0`:
    \\                let v11_src: str = v11_only[idx % v11_only.len()];
    \\                if toml.parse_cst(&mut arena, v11_src, spec: .V1_0) is .Ok(_) {
    \\                    return 43;
    \\                }
    \\                fold_hash(digest, 0x10_u64);
    \\            },
    \\            4_usize => {
    \\                // Truncated slices of a multi-section manifest:
    \\                let valid_base = "[package]\nname = \"corex\"\nversion = \"0.1.0\"\n[dependencies]\nio = \"1.0\"\n";
    \\                let base_b: &[u8] = valid_base.as_bytes();
    \\                let cut: usize = 1_usize + ((next_rng(rng) as usize) % (base_b.len() - 1_usize));
    \\                if cut <= base_b.len() and from_utf8(base_b[0..cut]) is .Ok(sub_s) {
    \\                    let sub_res = toml.from_str[FuzzTomlPkg](&mut arena, sub_s);
    \\                    if sub_res is .Err(sub_err) {
    \\                        fold_hash(digest, (sub_err.kind as u8) as u64);
    \\                    }
    \\                }
    \\            },
    \\            _ => {
    \\                // Random mutated ASCII punctuation/token chaos:
    \\                let chars = b"[]{}.,=\"'#\n\t0123abc_\\";
    \\                let r_len: usize = 2_usize + ((next_rng(rng) as usize) % 48_usize);
    \\                var chaos = Vec[u8].with_capacity(r_len);
    \\                var c_i = 0_usize;
    \\                while c_i < r_len {
    \\                    chaos.push(chars[(next_rng(rng) as usize) % chars.len()]);
    \\                    c_i += 1_usize;
    \\                }
    \\                if from_utf8(chaos.as_slice()) is .Ok(chaos_str) {
    \\                    if toml.parse_cst(&mut arena, chaos_str) is .Ok(ok_cst) {
    \\                        if not is_cst_lossless_equal(&ok_cst, chaos_str) {
    \\                            return 44;
    \\                        }
    \\                    }
    \\                }
    \\                fold_hash(digest, r_len as u64);
    \\            },
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\    0
    \\}
    \\
    \\// ------------------------------------- PUBLIC API --------------------------------------
    \\/| Runs all `408` lossless TOML CST, `TomlEditor` surgical patch, and corrupted-input vectors.
    \\pub fn run_fuzz() -> i32 {
    \\    var rng = 0x57D0_4704_F022_0003_u64;
    \\    var digest = 0xCBF2_9CE4_8422_2325_u64;
    \\
    \\    let ok_rc: i32 = fuzz_valid_toml_cst_and_editor(&mut rng, &mut digest);
    \\    if ok_rc != 0 {
    \\        return ok_rc;
    \\    }
    \\    let bad_rc: i32 = fuzz_corrupted_toml_inputs(&mut rng, &mut digest);
    \\    if bad_rc != 0 {
    \\        return bad_rc;
    \\    }
    \\    if digest == 0_u64 {
    \\        return 49;
    \\    }
    \\    43
    \\}
    \\
;

/// Embedded `.cx` fuzz probe for `cx.serde.bin` wire chaos, `@derive(Arbitrary)`, and `shrink_shortlex`.
const FUZZ_BIN_PROBE_SRC =
    \\/# Deterministic Binary Wire Chaos, `@derive(Arbitrary)`, and Shortlex Shrinker Fuzz Probe (`STD-04` §2–§3)
    \\/#
    \\/# Exercises `252` `cx.serde.bin` round-trips + `252` corrupted LEB128 / `0xFFFF_FFFF` length-bomb
    \\/# wire streams, `156` `ChoiceCursor` `@derive(Arbitrary)` decodings, `12` `shrink_shortlex` runs
    \\/# verifying strict shortlex monotonicity & predicate preservation, and `32` MAD/SanCov checks.
    \\/#
    \\/# Verifies zero OOM on untrusted length prefixes, zero memory leaks, and 4-tier parity.
    \\
    \\use cx.bench.{BenchStats, compute_mad_stats};
    \\use cx.col.{SmallVec, Vec};
    \\use cx.crypto.wyhash;
    \\use cx.mem.{
    \\    Arena,
    \\    disable_alloc_telemetry,
    \\    enable_alloc_telemetry,
    \\    reset_alloc_telemetry,
    \\    snapshot_alloc_telemetry,
    \\};
    \\use cx.serde.{SerdeError, bin};
    \\use cx.str.String;
    \\use cx.test.{ChoiceCursor, ChoiceSpan, fuzz};
    \\
    \\// ---------------------------------------- TYPES ----------------------------------------
    \\/| Tagged binary wire action enum exercised across `bin.to_vec` / `bin.to_slice` / `bin.from_slice`.
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\enum FuzzBinAction {
    \\    /| Unit ping variant (`ordinal 0`).
    \\    Ping,
    \\    /| Signed ZigZag 64-bit delta (`ordinal 1`).
    \\    Delta(i64),
    \\    /| Multi-field struct variant (`ordinal 2`).
    \\    Window {
    \\        /| Window sequence tag.
    \\        tag: u32,
    \\        /| Urgent flag.
    \\        urgent: bool,
    \\    },
    \\}
    \\
    \\/| Binary wire packet exercising 64/128-bit ZigZag/LEB128 ints, floats, UTF-8 `String`, and `Vec`.
    \\@derive(Equatable, Debug, Serialize, Deserialize)
    \\struct FuzzBinPacket {
    \\    /| Packet sequence number.
    \\    seq: u64,
    \\    /| Unsigned 128-bit token.
    \\    big_u128: u128,
    \\    /| Signed 64-bit ZigZag value.
    \\    signed_i64: i64,
    \\    /| Signed 128-bit ZigZag value.
    \\    signed_i128: i128,
    \\    /| IEEE-754 double metric.
    \\    metric_f64: f64,
    \\    /| UTF-8 label string.
    \\    label: String,
    \\    /| Optional 16-bit channel code.
    \\    opt_code: u16?,
    \\    /| Nested tagged enum action.
    \\    action: FuzzBinAction,
    \\    /| Dynamic integer payload array.
    \\    weights: Vec[i32],
    \\}
    \\
    \\/| Signed C-like `@derive(Arbitrary)` enum with negative and positive discriminants.
    \\@derive(Copy, Equatable, Debug, Arbitrary)
    \\enum FuzzArbLeaf: i8 {
    \\    /| Negative leaf (`-3`).
    \\    Neg = -3,
    \\    /| Zero default leaf (`0`).
    \\    Zero = 0,
    \\    /| Positive leaf (`7`).
    \\    Pos = 7,
    \\}
    \\
    \\/| Multi-field struct payload inside `FuzzArbNode.Branch`.
    \\@derive(Equatable, Debug, Arbitrary)
    \\struct FuzzArbBranch {
    \\    /| Branch numeric code.
    \\    code: u16,
    \\    /| Owned UTF-8 branch label.
    \\    label: String,
    \\    /| Optional 32-bit branch tag.
    \\    opt_tag: u32?,
    \\}
    \\
    \\/| Nested sum-type `@derive(Arbitrary)` enum with unit, scalar, `String`, and struct variants.
    \\@derive(Equatable, Debug, Arbitrary)
    \\enum FuzzArbNode {
    \\    /| Simplest unit variant (`0x00`).
    \\    Empty,
    \\    /| ZigZag signed integer payload.
    \\    Val(i32),
    \\    /| Owned UTF-8 string payload.
    \\    Text(String),
    \\    /| Multi-field struct payload variant.
    \\    Branch(FuzzArbBranch),
    \\}
    \\
    \\/| Composite `@derive(Arbitrary)` envelope exercised with `ChoiceCursor.fast` and `recording`.
    \\@derive(Equatable, Debug, Arbitrary)
    \\struct FuzzArbEnvelope {
    \\    /| Unsigned 64-bit identifier.
    \\    id: u64,
    \\    /| Signed 32-bit delta.
    \\    delta: i32,
    \\    /| Simplicity-tagged `f64` value.
    \\    ratio: f64,
    \\    /| Boolean switch.
    \\    active: bool,
    \\    /| Optional 16-bit tag.
    \\    maybe_u16: u16?,
    \\    /| Nested signed C-like enum leaf.
    \\    leaf: FuzzArbLeaf,
    \\    /| Inline small byte vector.
    \\    nums: SmallVec[u8, 4],
    \\    /| Owned UTF-8 tag string.
    \\    tag: String,
    \\    /| Nested vector of sum-type `FuzzArbNode` items.
    \\    nodes: Vec[FuzzArbNode],
    \\}
    \\
    \\/| Compact `@derive(Arbitrary)` target for `ChoiceSpan`-guided `shrink_shortlex` runs.
    \\@derive(Copy, Equatable, Debug, Arbitrary)
    \\struct FuzzShrinkTarget {
    \\    /| Unsigned 16-bit threshold field (`>= 1000`).
    \\    code: u16,
    \\    /| Boolean gate flag.
    \\    active: bool,
    \\    /| Signed C-like enum discriminant.
    \\    leaf: FuzzArbLeaf,
    \\}
    \\
    \\// -------------------------------------- INTERNALS --------------------------------------
    \\/| Advances a deterministic SplitMix64 state and returns the next 64-bit word.
    \\fn next_rng(state: &mut u64, /) -> u64 {
    \\    state.* = state.* +% 0x9E37_79B9_7F4A_7C15_u64;
    \\    var mixed: u64 = state.*;
    \\    mixed = (mixed ^ (mixed >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;
    \\    mixed = (mixed ^ (mixed >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;
    \\    mixed ^ (mixed >> 31_u64)
    \\}
    \\
    \\/| Folds a 64-bit value into `acc`.
    \\fn fold_hash(acc: &mut u64, val: u64, /) {
    \\    acc.* = (acc.* ^ val) *% 0x0000_0100_0000_01B3_u64;
    \\}
    \\
    \\/| Returns `true` when `lhs <= rhs` under shortlex order (shorter length first, then bytewise).
    \\fn is_shortlex_le(lhs: &[u8], rhs: &[u8], /) -> bool {
    \\    if lhs.len() != rhs.len() {
    \\        return lhs.len() < rhs.len();
    \\    }
    \\    var idx = 0_usize;
    \\    while idx < lhs.len() and idx < rhs.len() {
    \\        if lhs[idx] != rhs[idx] {
    \\            return lhs[idx] < rhs[idx];
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\    true
    \\}
    \\
    \\/| Returns `true` when `lhs < rhs` strictly under shortlex order.
    \\fn is_shortlex_lt(lhs: &[u8], rhs: &[u8], /) -> bool {
    \\    if lhs.len() != rhs.len() {
    \\        return lhs.len() < rhs.len();
    \\    }
    \\    var idx = 0_usize;
    \\    while idx < lhs.len() and idx < rhs.len() {
    \\        if lhs[idx] != rhs[idx] {
    \\            return lhs[idx] < rhs[idx];
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\    false
    \\}
    \\
    \\/| Checks whether `haystack` contains byte `needle`.
    \\fn has_byte(haystack: &[u8], needle: u8, /) -> bool {
    \\    var idx = 0_usize;
    \\    while idx < haystack.len() {
    \\        if haystack[idx] == needle {
    \\            return true;
    \\        }
    \\        idx += 1_usize;
    \\    }
    \\    false
    \\}
    \\
    \\/| Evaluates synthetic failure predicate `pred_kind` (`0..=3`) for `shrink_shortlex` monotonicity tests.
    \\fn is_shrink_pred_hit(pred_kind: usize, cand: &[u8], /) -> bool {
    \\    match pred_kind {
    \\        0_usize => {
    \\            if cand.len() < 2_usize or (cand[0] as usize) != (cand.len() - 1_usize) {
    \\                return false;
    \\            }
    \\            has_byte(cand[1..cand.len()], b'!')
    \\        },
    \\        1_usize => {
    \\            if cand.len() < 3_usize {
    \\                return false;
    \\            }
    \\            let hdr: usize = ((cand[0] as usize) << 8_usize) | (cand[1] as usize);
    \\            hdr == (cand.len() - 2_usize) and has_byte(cand[2..cand.len()], 0xFE_u8)
    \\        },
    \\        2_usize => {
    \\            var cur = ChoiceCursor.fast(cand);
    \\            if FuzzShrinkTarget.arbitrary(&mut cur) is .Ok(tgt_v) {
    \\                return tgt_v.code >= 1_000_u16 and tgt_v.active;
    \\            }
    \\            false
    \\        },
    \\        _ => {
    \\            var k = 0_usize;
    \\            while k < cand.len() {
    \\                if cand[k] >= 180_u8 {
    \\                    return true;
    \\                }
    \\                k += 1_usize;
    \\            }
    \\            false
    \\        },
    \\    }
    \\}
    \\
    \\/| Compares two `FuzzArbEnvelope` values with bitwise `f64` `NaN` equivalence.
    \\fn is_arb_envelope_identical(lhs: &FuzzArbEnvelope, rhs: &FuzzArbEnvelope, /) -> bool {
    \\    lhs.id == rhs.id
    \\        and lhs.delta == rhs.delta
    \\        and @bit_cast[u64](lhs.ratio) == @bit_cast[u64](rhs.ratio)
    \\        and lhs.active == rhs.active
    \\        and lhs.maybe_u16 == rhs.maybe_u16
    \\        and lhs.leaf == rhs.leaf
    \\        and lhs.nums == rhs.nums
    \\        and lhs.tag == rhs.tag
    \\        and lhs.nodes == rhs.nodes
    \\}
    \\
    \\/| Exercises `252` `cx.serde.bin` round-trips and `252` corrupted/length-bomb wire streams.
    \\fn fuzz_binary_wire_codec(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    var arena = Arena.new(slab_bytes: 8_192_usize);
    \\    defer arena.release();
    \\    var fixed_buf: [u8; 512] = [0_u8; 512];
    \\    var tiny_buf: [u8; 2] = [0_u8; 2];
    \\
    \\    let baseline_blocks: u64 = snapshot_alloc_telemetry().live_system_blocks;
    \\
    \\    var idx = 0_usize;
    \\    while idx < 252_usize {
    \\        arena.reset();
    \\        let w_count: usize = (next_rng(rng) as usize) % 6_usize;
    \\        var weights = Vec[i32].with_capacity(w_count);
    \\        var w_i = 0_usize;
    \\        while w_i < w_count {
    \\            weights.push((next_rng(rng) as i32) ^ -12_345);
    \\            w_i += 1_usize;
    \\        }
    \\        let act: FuzzBinAction = match idx % 3_usize {
    \\            0_usize => .Ping,
    \\            1_usize => .Delta((next_rng(rng) as i64) -% 5_000_000_000_i64),
    \\            _ => .Window {
    \\                tag: next_rng(rng) as u32,
    \\                urgent: (idx & 1_usize) == 0_usize,
    \\            },
    \\        };
    \\        let u128_v: u128 = ((next_rng(rng) as u128) << 64_u128) | (next_rng(rng) as u128);
    \\        let pos_i128 = (u128_v >> 2_u128) as i128;
    \\        let i128_v: i128 = if (idx & 1_usize) == 0_usize => 0_i128 - pos_i128 else pos_i128;
    \\
    \\        let pkt = FuzzBinPacket {
    \\            seq: next_rng(rng),
    \\            big_u128: u128_v,
    \\            signed_i64: (next_rng(rng) as i64),
    \\            signed_i128: i128_v,
    \\            metric_f64: ((next_rng(rng) % 100_000_u64) as f64) * 0.125,
    \\            label: String.from_str("wire_roundtrip_tag"),
    \\            opt_code: if (idx & 1_usize) == 0_usize => .None else .Some(idx as u16),
    \\            action: act,
    \\            weights: own weights,
    \\        };
    \\
    \\        // [1] Valid `to_vec` & `@no_alloc` `to_slice` -> `from_slice` round-trip:
    \\        let wire_vec: Vec[u8] = bin.to_vec(&pkt) catch return 10;
    \\        let wire_slice: &[u8] = bin.to_slice(&mut fixed_buf, &pkt) catch return 11;
    \\        if wire_slice != wire_vec.as_slice() {
    \\            return 12;
    \\        }
    \\        if bin.to_slice(&mut tiny_buf, &pkt) is .Ok(_) {
    \\            return 13;
    \\        }
    \\
    \\        let decoded: FuzzBinPacket = bin.from_slice[FuzzBinPacket](&mut arena, wire_slice)
    \\            catch return 14;
    \\        if decoded.label != pkt.label
    \\            or decoded.seq != pkt.seq
    \\            or decoded.big_u128 != pkt.big_u128
    \\            or decoded.signed_i64 != pkt.signed_i64
    \\            or decoded.signed_i128 != pkt.signed_i128
    \\            or @bit_cast[u64](decoded.metric_f64) != @bit_cast[u64](pkt.metric_f64)
    \\            or decoded.opt_code != pkt.opt_code
    \\            or decoded.action != pkt.action
    \\            or decoded.weights != pkt.weights {
    \\            return 15;
    \\        }
    \\        fold_hash(digest, wyhash.hash(wire_slice, idx as u64));
    \\
    \\        // [2] Paired corrupted binary stream (`252` adversarial wire cases):
    \\        var bad_wire = Vec[u8].with_capacity(wire_slice.len() + 16_usize);
    \\        let corrupt_kind: usize = idx % 7_usize;
    \\        match corrupt_kind {
    \\            0_usize => {
    \\                // Overlong 11-byte LEB128 varint on `seq: u64`:
    \\                bad_wire.extend_from_slice(
    \\                    &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01],
    \\                );
    \\            },
    \\            1_usize => {
    \\                // Non-canonical trailing-zero LEB128 (`[0x81, 0x00]` or `[0x80, 0x00]`):
    \\                bad_wire.extend_from_slice(&[0x80_u8, 0x00_u8]);
    \\                bad_wire.extend_from_slice(wire_slice);
    \\            },
    \\            2_usize => {
    \\                // Truncated prefix cut (`0 .. wire_slice.len() - 1`):
    \\                let cut: usize = (next_rng(rng) as usize) % wire_slice.len();
    \\                if cut <= wire_slice.len() {
    \\                    bad_wire.extend_from_slice(wire_slice[0..cut]);
    \\                }
    \\            },
    \\            3_usize => {
    \\                // Trailing garbage byte (`TrailingCharacters`):
    \\                bad_wire.extend_from_slice(wire_slice);
    \\                bad_wire.push(0xAA_u8);
    \\            },
    \\            4_usize => {
    \\                // Bogus `0xFFFF_FFFF` (`[0xFF, 0xFF, 0xFF, 0xFF, 0x0F]`) length bomb on `Vec[i32]`:
    \\                bad_wire.extend_from_slice(
    \\                    &[0xFF_u8, 0xFF_u8, 0xFF_u8, 0xFF_u8, 0x0F_u8, 1_u8, 2_u8],
    \\                );
    \\                let vec_res: Vec[i32]!SerdeError = bin.from_slice[Vec[i32]](
    \\                    &mut arena,
    \\                    bad_wire.as_slice(),
    \\                );
    \\                if vec_res is .Ok(_) {
    \\                    return 16;
    \\                }
    \\            },
    \\            5_usize => {
    \\                // Bogus `u64.MAX` LEB128 length bomb on `String` + invalid UTF-8 string check:
    \\                if (idx & 1_usize) == 0_usize {
    \\                    bad_wire.extend_from_slice(
    \\                        &[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01, b'a'],
    \\                    );
    \\                } else {
    \\                    bad_wire.extend_from_slice(&[2_u8, 0xC0_u8, 0xAF_u8]);
    \\                }
    \\                let str_res: String!SerdeError = bin.from_slice[String](
    \\                    &mut arena,
    \\                    bad_wire.as_slice(),
    \\                );
    \\                if str_res is .Ok(_) {
    \\                    return 17;
    \\                }
    \\            },
    \\            _ => {
    \\                // Out-of-range enum variant ordinal (`77`) or `max_bytes` overflow:
    \\                bad_wire.push(77_u8);
    \\                if bin.from_slice[FuzzBinAction](&mut arena, bad_wire.as_slice()) is .Ok(_) {
    \\                    return 18;
    \\                }
    \\                if bin.from_slice[FuzzBinPacket](&mut arena, wire_slice, max_bytes: 2_usize) is .Ok(
    \\                    _,
    \\                ) {
    \\                    return 19;
    \\                }
    \\            },
    \\        }
    \\
    \\        if corrupt_kind <= 3_usize {
    \\            let pkt_err: FuzzBinPacket!SerdeError = bin.from_slice[FuzzBinPacket](
    \\                &mut arena,
    \\                bad_wire.as_slice(),
    \\            );
    \\            if pkt_err is .Ok(_) {
    \\                return 20 + (corrupt_kind as i32);
    \\            }
    \\            if pkt_err is .Err(ser_e) {
    \\                fold_hash(digest, (ser_e.kind as u8) as u64);
    \\            }
    \\        }
    \\
    \\        idx += 1_usize;
    \\    }
    \\
    \\    if snapshot_alloc_telemetry().live_system_blocks > baseline_blocks + 4_u64 {
    \\        return 25;
    \\    }
    \\    0
    \\}
    \\
    \\/| Exercises `156` `@derive(Arbitrary)` `ChoiceCursor` decodings + `12` `shrink_shortlex` runs.
    \\fn fuzz_arbitrary_and_shortlex_shrinker(rng: &mut u64, digest: &mut u64, /) -> i32 {
    \\    let baseline_blocks: u64 = snapshot_alloc_telemetry().live_system_blocks;
    \\
    \\    // [1] `156` `ChoiceCursor.fast` vs `ChoiceCursor.recording` `@derive(Arbitrary)` decodings:
    \\    var arb_i = 0_usize;
    \\    while arb_i < 156_usize {
    \\        if arb_i == 0_usize {
    \\            let zeros: [u8; 32] = [0_u8; 32];
    \\            enable_alloc_telemetry();
    \\            reset_alloc_telemetry();
    \\            var z_cur = ChoiceCursor.fast(&zeros);
    \\            let z_env: FuzzArbEnvelope = FuzzArbEnvelope.arbitrary(&mut z_cur) catch {
    \\                disable_alloc_telemetry();
    \\                return 30;
    \\            };
    \\            let z_snap = snapshot_alloc_telemetry();
    \\            disable_alloc_telemetry();
    \\            if z_snap.alloc_seq != 0_u64
    \\                or z_env.id != 0_u64
    \\                or z_env.delta != 0
    \\                or z_env.active
    \\                or z_env.maybe_u16 is .Some(_)
    \\                or not z_env.tag.is_empty()
    \\                or not z_env.nodes.is_empty() {
    \\                return 31;
    \\            }
    \\        } else if arb_i <= 8_usize {
    \\            // Depth-limit exhaustion check (`enter_depth` 32 times -> `DepthLimitExceeded` + 0 leaks):
    \\            let short_seed: [u8; 8] = [1_u8, 2_u8, 3_u8, 4_u8, 5_u8, 6_u8, 7_u8, 8_u8];
    \\            let pre_blocks: u64 = snapshot_alloc_telemetry().live_system_blocks;
    \\            var d_cur = ChoiceCursor.fast(&short_seed);
    \\            var d_step = 0_usize;
    \\            while d_step < 32_usize {
    \\                d_cur.enter_depth() catch return 32;
    \\                d_step += 1_usize;
    \\            }
    \\            if FuzzArbEnvelope.arbitrary(&mut d_cur) is .Ok(_) {
    \\                return 33;
    \\            }
    \\            if snapshot_alloc_telemetry().live_system_blocks != pre_blocks {
    \\                return 34;
    \\            }
    \\        } else {
    \\            let buf_len: usize = if arb_i <= 20_usize => arb_i - 9_usize
    \\                else 8_usize + ((next_rng(rng) as usize) % 72_usize);
    \\            var raw_buf = Vec[u8].with_capacity(buf_len);
    \\            var b_i = 0_usize;
    \\            while b_i < buf_len {
    \\                let byte_v: u8 = if (b_i % 5_usize) == 0_usize => (next_rng(rng) % 3_u64) as u8
    \\                    else (next_rng(rng) & 0xFF_u64) as u8;
    \\                raw_buf.push(byte_v);
    \\                b_i += 1_usize;
    \\            }
    \\
    \\            var c_fast = ChoiceCursor.fast(raw_buf.as_slice());
    \\            var c_rec = ChoiceCursor.recording(raw_buf.as_slice());
    \\            let fast_res = FuzzArbEnvelope.arbitrary(&mut c_fast);
    \\            let rec_res = FuzzArbEnvelope.arbitrary(&mut c_rec);
    \\
    \\            if fast_res is .Ok(v_fast) {
    \\                if rec_res is .Ok(v_rec) {
    \\                    if not is_arb_envelope_identical(&v_fast, &v_rec) {
    \\                        return 35;
    \\                    }
    \\                    let sp_slice: &[ChoiceSpan] = c_rec.spans.as_slice();
    \\                    var sp_i = 0_usize;
    \\                    while sp_i < sp_slice.len() {
    \\                        let sp: ChoiceSpan = sp_slice[sp_i];
    \\                        if sp.start_off > sp.end_off or (sp.end_off as usize) > raw_buf.len() {
    \\                            return 36;
    \\                        }
    \\                        sp_i += 1_usize;
    \\                    }
    \\                    fold_hash(digest, v_fast.id ^ (v_fast.nodes.len() as u64));
    \\                } else {
    \\                    return 37;
    \\                }
    \\            } else if rec_res is .Ok(_) {
    \\                return 38;
    \\            }
    \\        }
    \\        arb_i += 1_usize;
    \\    }
    \\
    \\    // [2] `12` `shrink_shortlex` runs asserting predicate preservation + strict shortlex monotonicity:
    \\    var sh_i = 0_usize;
    \\    while sh_i < 12_usize {
    \\        let pred_kind: usize = sh_i % 4_usize;
    \\        var init_seed = Vec[u8].with_capacity(16_usize);
    \\        var init_spans = Vec[ChoiceSpan].new();
    \\        match pred_kind {
    \\            0_usize => {
    \\                // Coupled 1-byte length header (`cand[0] == cand.len() - 1` and contains `'!'`):
    \\                let extra_n: usize = 3_usize + ((next_rng(rng) as usize) % 6_usize);
    \\                init_seed.push((extra_n + 1_usize) as u8);
    \\                let bang_pos: usize = (next_rng(rng) as usize) % (extra_n + 1_usize);
    \\                var p_i = 0_usize;
    \\                while p_i <= extra_n {
    \\                    if p_i == bang_pos {
    \\                        init_seed.push(b'!');
    \\                    } else {
    \\                        init_seed.push(b'A' +% ((next_rng(rng) % 25_u64) as u8));
    \\                    }
    \\                    p_i += 1_usize;
    \\                }
    \\            },
    \\            1_usize => {
    \\                // Coupled 2-byte big-endian length header (`hdr == cand.len() - 2` and contains `0xFE`):
    \\                let pay_len: usize = 3_usize + ((next_rng(rng) as usize) % 5_usize);
    \\                init_seed.push(0_u8);
    \\                init_seed.push(pay_len as u8);
    \\                init_seed.push(0xFE_u8);
    \\                var q_i = 1_usize;
    \\                while q_i < pay_len {
    \\                    init_seed.push(0x50_u8 +% ((next_rng(rng) & 0x1F_u64) as u8));
    \\                    q_i += 1_usize;
    \\                }
    \\            },
    \\            2_usize => {
    \\                // `ChoiceCursor.recording` `ChoiceSpan`-guided shrinking on `@derive(Arbitrary)` struct:
    \\                init_seed.extend_from_slice(&[0xFF_u8, 0x07_u8, 0x01_u8, 0x02_u8, 0x99_u8, 0x88_u8]);
    \\                var rec_c = ChoiceCursor.recording(init_seed.as_slice());
    \\                let init_ok = FuzzShrinkTarget.arbitrary(&mut rec_c) catch return 44;
    \\                if init_ok.code < 1_000_u16 or not init_ok.active {
    \\                    return 45;
    \\                }
    \\                init_spans.extend_from_slice(rec_c.spans.as_slice());
    \\            },
    \\            _ => {
    \\                // Multi-byte UTF-8 folding + per-byte binary search toward threshold `>= 180`:
    \\                init_seed.extend_from_slice(
    \\                    &[0xCE_u8, 0xBB_u8, 0xFA_u8, b'Z', b'9', 0xE2_u8, 0x9C_u8, 0x93_u8],
    \\                );
    \\            },
    \\        }
    \\
    \\        if not is_shrink_pred_hit(pred_kind, init_seed.as_slice()) {
    \\            return 40;
    \\        }
    \\        let shrunk: Vec[u8] = fuzz.shrink_shortlex(
    \\            init_seed.as_slice(),
    \\            init_spans.as_slice(),
    \\            |cand: &[u8]| -> bool {
    \\                is_shrink_pred_hit(pred_kind, cand)
    \\            },
    \\            budget_ms: 250_u64,
    \\        );
    \\        let sh_s: &[u8] = shrunk.as_slice();
    \\        if not is_shrink_pred_hit(pred_kind, sh_s)
    \\            or not is_shortlex_lt(sh_s, init_seed.as_slice())
    \\            or not is_shortlex_le(sh_s, init_seed.as_slice()) {
    \\            return 41;
    \\        }
    \\        if pred_kind == 0_usize {
    \\            let expected_min: &[u8] = &[1_u8, b'!'];
    \\            if sh_s != expected_min {
    \\                return 42;
    \\            }
    \\        } else if pred_kind == 3_usize and (sh_s.len() != 1_usize or sh_s[0] != 180_u8) {
    \\            return 48;
    \\        }
    \\        fold_hash(digest, wyhash.hash(sh_s, sh_i as u64));
    \\        sh_i += 1_usize;
    \\    }
    \\
    \\    // [3] `32` `@no_alloc` `compute_mad_stats` & `sweep_sancov_counters_simd` chaos checks:
    \\    var samples: [f64; 32] = [0.0; 32];
    \\    var cntrs: [u8; 64] = [0_u8; 64];
    \\    var virgin: [u8; 64] = [0xFF_u8; 64];
    \\    var m_i = 0_usize;
    \\    while m_i < 32_usize {
    \\        var s_k = 0_usize;
    \\        while s_k < samples.len() {
    \\            samples[s_k] = if s_k == 0_usize and (m_i & 3_usize) == 0_usize {
    \\                @bit_cast[f64](0x7FF8_0000_0000_0000_u64)
    \\            } else if s_k == 31_usize {
    \\                1.0e9
    \\            } else {
    \\                100.0 + ((next_rng(rng) % 25_u64) as f64)
    \\            };
    \\            s_k += 1_usize;
    \\        }
    \\        var c_k = 0_usize;
    \\        while c_k < cntrs.len() {
    \\            cntrs[c_k] = (next_rng(rng) & 0xFF_u64) as u8;
    \\            c_k += 1_usize;
    \\        }
    \\
    \\        enable_alloc_telemetry();
    \\        reset_alloc_telemetry();
    \\        let stats: BenchStats = compute_mad_stats(&mut samples);
    \\        let hits: usize = fuzz.sweep_sancov_counters_simd(&mut cntrs, &mut virgin);
    \\        let mad_snap = snapshot_alloc_telemetry();
    \\        disable_alloc_telemetry();
    \\
    \\        if mad_snap.alloc_seq != 0_u64
    \\            or stats.min_ns > stats.median_ns
    \\            or stats.median_ns > stats.p99_ns {
    \\            return 50;
    \\        }
    \\        fold_hash(digest, (hits as u64) ^ (stats.outlier_count as u64));
    \\        m_i += 1_usize;
    \\    }
    \\
    \\    if snapshot_alloc_telemetry().live_system_blocks > baseline_blocks + 4_u64 {
    \\        return 51;
    \\    }
    \\    0
    \\}
    \\
    \\// ------------------------------------- PUBLIC API --------------------------------------
    \\/| Runs all `704` binary wire, `@derive(Arbitrary)`, shortlex shrinker, and MAD/SanCov vectors.
    \\pub fn run_fuzz() -> i32 {
    \\    var rng = 0x57D0_4B14_F022_0004_u64;
    \\    var digest = 0xCBF2_9CE4_8422_2325_u64;
    \\
    \\    let bin_rc: i32 = fuzz_binary_wire_codec(&mut rng, &mut digest);
    \\    if bin_rc != 0 {
    \\        return bin_rc;
    \\    }
    \\    let arb_rc: i32 = fuzz_arbitrary_and_shortlex_shrinker(&mut rng, &mut digest);
    \\    if arb_rc != 0 {
    \\        return arb_rc;
    \\    }
    \\    if digest == 0_u64 {
    \\        return 59;
    \\    }
    \\    44
    \\}
    \\
;

// -------------------------------------- INTERNALS --------------------------------------

// --------------- CompilerDb Mounting & Helpers ----------------

/// Normalizes CRLF line endings in `raw_bytes` to LF.
fn normalizeLfAlloc(allocator: std.mem.Allocator, raw_bytes: []const u8) ![]u8 {
    var out_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    errdefer out_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') {
            out_buf.appendAssumeCapacity(byte_val);
        }
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Mounts `core`, `stdlib/cx`, and `probe_src` (`cx.__std04_fuzz_probe`) into `db`.
fn mountStdAndFuzzProbeIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    base_file_id: u32,
    probe_src: []const u8,
) !FuzzStdBundle {
    var bundle: FuzzStdBundle = .{};
    for (CORE_MODULE_PATHS, 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(2 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        bundle.storage[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const core_root_fid = bundle.storage[0];
    try db.registerRootModule("core", core_root_fid);
    try db.bindExternalModule(core_root_fid, "primitives", bundle.storage[1]);
    try db.bindExternalModule(core_root_fid, "mem", bundle.storage[2]);
    try db.bindExternalModule(core_root_fid, "atomic", bundle.storage[3]);
    try db.bindExternalModule(core_root_fid, "simd", bundle.storage[4]);
    try db.bindExternalModule(core_root_fid, "panic", bundle.storage[5]);
    try db.bindExternalModule(core_root_fid, "runtime", bundle.storage[6]);
    try db.bindExternalModule(core_root_fid, "sys", bundle.storage[7]);
    try db.bindExternalModule(core_root_fid, "ffi", bundle.storage[12]);
    try db.bindExternalModule(core_root_fid, "async", bundle.storage[13]);

    const sys_mod_fid = bundle.storage[7];
    try db.bindExternalModule(sys_mod_fid, "linux", bundle.storage[8]);
    try db.bindExternalModule(sys_mod_fid, "macos", bundle.storage[9]);
    try db.bindExternalModule(sys_mod_fid, "windows", bundle.storage[10]);
    try db.bindExternalModule(sys_mod_fid, "wasi", bundle.storage[11]);
    try db.markCoreKernelSubtree(core_root_fid);

    for (CX_STDLIB_PATHS, 0..) |cx_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            cx_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const slot_idx = CORE_MODULE_PATHS.len + i;
        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(slot_idx)));
        bundle.storage[slot_idx] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.setFilePath(fid, cx_path);

        if (i == 0) {
            const augmented_mod = try std.fmt.allocPrint(
                allocator,
                "{s}\npub mod __std04_fuzz_probe;\n",
                .{norm_bytes},
            );
            defer allocator.free(augmented_mod);
            _ = try db.setInput(fid, augmented_mod, .high);
        } else {
            _ = try db.setInput(fid, norm_bytes, .high);
        }
    }

    const cx_base = CORE_MODULE_PATHS.len;
    const cx_mod_fid = bundle.storage[cx_base];
    try db.registerRootModule("cx", cx_mod_fid);
    try db.registerCxStdlibPreludeRoot(cx_mod_fid);
    try db.bindExternalModule(cx_mod_fid, "async", bundle.storage[cx_base + 1]);
    try db.bindExternalModule(cx_mod_fid, "col", bundle.storage[cx_base + 2]);
    try db.bindExternalModule(cx_mod_fid, "crypto", bundle.storage[cx_base + 3]);
    try db.bindExternalModule(cx_mod_fid, "env", bundle.storage[cx_base + 4]);
    try db.bindExternalModule(cx_mod_fid, "fs", bundle.storage[cx_base + 5]);
    try db.bindExternalModule(cx_mod_fid, "http", bundle.storage[cx_base + 6]);
    try db.bindExternalModule(cx_mod_fid, "io", bundle.storage[cx_base + 7]);
    try db.bindExternalModule(cx_mod_fid, "math", bundle.storage[cx_base + 8]);
    try db.bindExternalModule(cx_mod_fid, "mem", bundle.storage[cx_base + 9]);
    try db.bindExternalModule(cx_mod_fid, "net", bundle.storage[cx_base + 10]);
    try db.bindExternalModule(cx_mod_fid, "path", bundle.storage[cx_base + 11]);
    try db.bindExternalModule(cx_mod_fid, "process", bundle.storage[cx_base + 12]);
    try db.bindExternalModule(cx_mod_fid, "str", bundle.storage[cx_base + 13]);
    try db.bindExternalModule(cx_mod_fid, "sync", bundle.storage[cx_base + 14]);
    try db.bindExternalModule(cx_mod_fid, "time", bundle.storage[cx_base + 15]);
    try db.bindExternalModule(cx_mod_fid, "bench", bundle.storage[cx_base + 16]);
    try db.bindExternalModule(cx_mod_fid, "cli", bundle.storage[cx_base + 17]);
    try db.bindExternalModule(cx_mod_fid, "serde", bundle.storage[cx_base + 18]);
    try db.bindExternalModule(cx_mod_fid, "test", bundle.storage[cx_base + 19]);

    const probe_idx = CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len;
    const probe_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(probe_idx)));
    bundle.storage[probe_idx] = probe_fid;
    bundle.probe_fid = probe_fid;
    bundle.count = probe_idx + 1;
    try db.setFilePackageId(probe_fid, .std_core);
    try db.setFilePath(probe_fid, "stdlib/cx/__std04_fuzz_probe.cx");
    _ = try db.setInput(probe_fid, probe_src, .low);
    try db.bindExternalModule(cx_mod_fid, "__std04_fuzz_probe", probe_fid);
    return bundle;
}

/// Runs `probe_src` across all 4 `diff_oracle` tiers and expects `expected_rc` with zero diagnostics.
fn runFuzzProbeFourTier(
    allocator: std.mem.Allocator,
    io: std.Io,
    label: []const u8,
    probe_src: []const u8,
    expected_rc: i64,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    const bundle = try mountStdAndFuzzProbeIntoDb(allocator, io, &db, 10, probe_src);

    const app_fid = FileId.fromInt(0);
    _ = try db.setInput(
        app_fid,
        "pub fn main() -> i32 {\n    cx.__std04_fuzz_probe.run_fuzz()\n}\n",
        .low,
    );

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    for ([_]FileId{ app_fid, bundle.probe_fid }) |check_fid| {
        for ((try db.parseCst(check_fid)).diagnostics.diagnostics.items) |diag_item| {
            _ = try sink.emit(diag_item);
        }
        _ = try db.resolveSignatures(check_fid);
        if (db.getSignatureDiagnostics(check_fid)) |sig_sink| {
            for (sig_sink.diagnostics.items) |diag_item| {
                _ = try sink.emit(diag_item);
            }
        }
        const tree = try db.extractItemTree(check_fid);
        const def_ids = try db.allocator.alloc(corex.DefId, tree.entries.len);
        defer db.allocator.free(def_ids);
        for (tree.entries, 0..) |entry, i| {
            def_ids[i] = entry.def_id;
        }
        for (def_ids) |def_id| {
            _ = try db.typecheckBody(def_id);
            if (db.getBodyDiagnostics(def_id)) |body_sink| {
                for (body_sink.diagnostics.items) |diag_item| {
                    _ = try sink.emit(diag_item);
                }
            }
            _ = try db.verifySastMir(def_id);
            if (db.getSastDiagnostics(def_id)) |sast_sink| {
                for (sast_sink.diagnostics.items) |diag_item| {
                    _ = try sink.emit(diag_item);
                }
            }
        }
    }
    if (sink.diagnostics.items.len > 0) {
        for (sink.diagnostics.items) |diag_item| {
            std.debug.print(
                "[{s}] {s}: {s}\n",
                .{ label, @tagName(diag_item.code), diag_item.message },
            );
        }
    }
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var vm_sink = DiagnosticSink.init(allocator);
    defer vm_sink.deinit();
    var report = try corex.runFourTierDiffOracleOnDb(
        allocator,
        &db,
        app_fid,
        .{
            .io = io,
            .extra_file_ids = bundle.asSlice(),
            .comptime_step_limit = 2_000_000_000,
            .comptime_mem_limit = 512 * 1024 * 1024,
            .diagnostic_sink = &vm_sink,
        },
    );
    defer report.deinit(allocator);
    if (vm_sink.diagnostics.items.len > 0) {
        for (vm_sink.diagnostics.items) |diag_item| {
            std.debug.print(
                "[{s}:vm] {s}: {s}\n",
                .{ label, @tagName(diag_item.code), diag_item.message },
            );
        }
    }
    if (!report.is_all_matching) {
        std.debug.print("{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(expected_rc, report.outcomes[0].return_scalar_i64);
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------- Fuzz 1: CLI DFA, OSA & Diagnostics -------------

test "test_fuzz_std04_cli_argv_dfa_osa_and_renderer_chaos" {
    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std04_cli_dfa_osa_renderer",
        FUZZ_CLI_PROBE_SRC,
        41,
    );
}

// ----------- Fuzz 2: JSON SIMD vs SWAR & Mutations ------------

test "test_fuzz_std04_json_simd_vs_swar_roundtrip_and_adversarial_mutations" {
    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std04_json_simd_swar_mutations",
        FUZZ_JSON_PROBE_SRC,
        42,
    );
}

// ------------- Fuzz 3: Lossless TOML CST & Editor -------------

test "test_fuzz_std04_toml_cst_lossless_roundtrip_and_surgical_editor" {
    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std04_toml_cst_editor",
        FUZZ_TOML_PROBE_SRC,
        43,
    );
}

// -------- Fuzz 4: Binary Wire & Shortlex Monotonicity ---------

test "test_fuzz_std04_bin_wire_chaos_and_shortlex_shrinker_monotonicity" {
    try runFuzzProbeFourTier(
        std.testing.allocator,
        std.testing.io,
        "fuzz_std04_bin_wire_shortlex",
        FUZZ_BIN_PROBE_SRC,
        44,
    );
}
