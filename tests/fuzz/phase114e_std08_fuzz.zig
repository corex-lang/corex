//! Phase 11.4e (`STD-08`) Deterministic Structure-Aware Fuzzing Suite – Color, ANSI, CLI & Time
//!
//! Exercises `3,100+` deterministic SplitMix64 adversarial and round-trip inputs across all four
//! execution tiers (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, and `LLVM`) covering:
//! - `cx/color.Color.parse_hex`: `512` malformed/boundary/valid `#RGB`/`#RGBA`/`#RRGGBB`/`#RRGGBBAA`
//!   and `0x…` slices plus `Oklab`/`Oklch`/`Hsla` round-trip finiteness (`0` NaNs, `0` panics),
//! - `cx/ansi`: `512` adversarial CSI/OSC/C1/UTF-8/CJK/VS15 streams fed through `visible_width`,
//!   `truncate_in` (`visible_width(trunc) <= max_cols`), `strip_ansi_in`, and `wrap_ansi_streaming`,
//! - `cx/cli` & `cx/str.plural`: `512` mutated `argv` slices (`alloc_seq == 0`) with `-nt`, `-vvv`,
//!   `--opt[=VAL]`, and `plural` morphology invariants (`alloc_seq == 0`),
//! - `cx/time` & `cx/serde/toml`: `864` Neri–Schneider `DateTime` round-trips, `384` mutated `TZif`
//!   v1/v2/v3 binary headers/blobs (corrupted magic, `timecnt`/`typecnt`/`charcnt`/`leapcnt`
//!   overflow counts, truncated sections, 64-bit transitions, malformed `\n…\n` POSIX footers) and
//!   POSIX `$TZ` rules, plus `384` RFC 9557 `[!u-ca=…]` / `[Area/Loc]` / `[Area/-bad]` / `[-00:00]` /
//!   `:60` leap-second / `HH:MM` omitted-second inputs across all 4 `DateTimeFormat` dialects,
//!   `parse_toml_temporal`, and `toml.parse_cst` (`0` panics, `0` OOB).
//!
//! Every PRNG stream uses a fixed deterministic SplitMix64 seed so any divergence reproduces 100%.

const std = @import("std");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const VfsSourceMap = corex.VfsSourceMap;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `STD_CORE_CANONICAL_MODULES` (`55`) plus `stdlib/cx/std08_probe.cx`.
const FuzzStdBundle = struct {
    /// Fixed storage for `55` canonical `core/` + `stdlib/cx/` `FileId`s and `1` `.std_core` probe.
    storage: [corex.query_db.STD_CORE_CANONICAL_MODULES.len + 1]FileId = undefined,
    /// Active `FileId` count (`56`).
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const FuzzStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// `.std_core` bridge forwarding `FuzzStdBundle` adversarial inputs to `pub(pkg)` `cx/time` helpers.
const STD08_PROBE_SRC =
    \\/# `.std_core` Package-Visibility Fuzz Bridge for `cx/time` `TZif` & POSIX `$TZ` Parsers
    \\/#
    \\/# Forwards `FuzzStdBundle` adversarial `TZif` images and `$TZ` rules into `pub(pkg)` `cx/time` helpers.
    \\
    \\use ./time;
    \\
    \\// ------------------------------------- PUBLIC API --------------------------------------
    \\/| Evaluates an RFC 8536 binary `TZif` v1/v2/v3/v4 slice at `unix_secs`.
    \\pub fn probe_tzif(raw_tzif: &[u8], unix_secs: i64, /): i32? =>
    \\    time.resolve_tzif_offset_secs(raw_tzif, unix_secs);
    \\
    \\/| Evaluates a POSIX `$TZ` rule string at `unix_secs`.
    \\pub fn probe_posix_tz(rule_str: str, unix_secs: i64, /): i32? =>
    \\    time.eval_posix_tz_str_offset_secs(rule_str, unix_secs);
    ++ "\n";

/// Embedded `.cx` structure-aware fuzz harness exercising `color`, `ansi`, `cli` v2, `plural`, and `time`.
const FUZZ_STD08_SRC =
    \\/# Deterministic `STD-08` Structure-Aware Fuzz Probe (`color`, `ansi`, `cli` v2, `plural`, `time`)
    \\/#
    \\/# Executes `3,168` SplitMix64-driven round-trip and malformed-input checks across all 4 backends.
    \\/#
    \\/# Asserts zero panics, zero OOB accesses, bounded memory, and `alloc_seq == 0` on zero-alloc hot paths.
    \\
    \\use cx/ansi.{
    \\    ColorChoice,
    \\    strip_ansi_in,
    \\    truncate_in,
    \\    visible_width,
    \\    wrap_ansi_streaming,
    \\};
    \\use cx/cli & .parse_from_slice;
    \\use cx/color.Color;
    \\use cx/io.{SliceWriter, Writer};
    \\use cx/mem.{
    \\    Arena,
    \\    disable_alloc_telemetry,
    \\    enable_alloc_telemetry,
    \\    reset_alloc_telemetry,
    \\    snapshot_alloc_telemetry,
    \\};
    \\use cx/serde/toml;
    \\use cx/std08_probe.{probe_posix_tz, probe_tzif};
    \\use cx/str.{format_into, from_utf8, is_valid_utf8, plural};
    \\use cx/time.{CivilDate, CivilTime, DateTime, UtcOffset, parse_toml_temporal};
    \\
    \\// ---------------------------------------- TYPES ----------------------------------------
    \\/| `@cli_command` v2 fuzz target exercising `short_alias`, `default_missing`, `choices`, and `-vvv`.
    \\@derive(Copy, Equatable)
    \\@cli_command(name: "fuzz-v2", version: "0.1.0", about: "Fuzz {cmd}")
    \\struct FuzzV2Cli {
    \\    /| Optional-value color flag (`--color[=WHEN]`).
    \\    @arg(long: "color", value_name: "WHEN", help: "Color", default_missing: "always", choices: &[
    \\        "auto",
    \\        "always",
    \\        "never",
    \\    ],)
    \\    color: ColorChoice = .Auto,
    \\    /| Multi-char short alias (`-nt`, `--no-trace`).
    \\    @flag(short_alias: "nt", long: "no-trace", help: "No trace")
    \\    no_trace: bool = false,
    \\    /| Counted verbosity (`-v`).
    \\    @flag(short: 'v', long: "verbose", help: "Verbosity")
    \\    verbose: u8 = 0,
    \\    /| Optional positional token.
    \\    @arg(value_name: "TARGET", help: "Target", positional: true)
    \\    target: str = "",
    \\}
    \\
    \\// -------------------------------------- INTERNALS --------------------------------------
    \\/| Advances SplitMix64 PRNG `state` and returns the next 64-bit pseudorandom word.
    \\fn next_rng(state: &mut u64, /): u64 {
    \\    state.* +%= 0x9E37_79B9_7F4A_7C15_u64;
    \\    var mixed: u64 = state.*;
    \\    mixed = (mixed ^ (mixed >> 30_u64)) *% 0xBF58_476D_1CE4_E5B9_u64;
    \\    mixed = (mixed ^ (mixed >> 27_u64)) *% 0x94D0_49BB_1331_11EB_u64;
    \\    return mixed ^ (mixed >> 31_u64);
    \\}
    \\
    \\/| Writes a big-endian `u32` into `buf` at `pos` when in bounds, returning the advanced cursor.
    \\fn write_be32(buf: &mut [u8], pos: usize, val: u32, /): usize {
    \\    if pos + 4_usize <= buf.len() {
    \\        buf[pos] = ((val >> 24_u32) & 0xFF_u32) as% u8;
    \\        buf[pos + 1_usize] = ((val >> 16_u32) & 0xFF_u32) as% u8;
    \\        buf[pos + 2_usize] = ((val >> 8_u32) & 0xFF_u32) as% u8;
    \\        buf[pos + 3_usize] = (val & 0xFF_u32) as% u8;
    \\    }
    \\    return pos + 4_usize;
    \\}
    \\
    \\/| Writes a big-endian `u64` into `buf` at `pos` when in bounds, returning the advanced cursor.
    \\fn write_be64(buf: &mut [u8], pos: usize, val: u64, /): usize {
    \\    let mid: usize = write_be32(buf, pos, ((val >> 32_u64) & 0xFFFF_FFFF_u64) as% u32);
    \\    return write_be32(buf, mid, (val & 0xFFFF_FFFF_u64) as% u32);
    \\}
    \\
    \\/| Writes a 44-byte `TZif` header into `buf` at `off`, returning `off + 44`.
    \\fn write_tzif_hdr(
    \\    buf: &mut [u8],
    \\    off: usize,
    \\    ver: u8,
    \\    leapcnt: u32,
    \\    timecnt: u32,
    \\    typecnt: u32,
    \\    charcnt: u32,
    \\    /,
    \\): usize {
    \\    if off + 44_usize <= buf.len() {
    \\        buf[off] = b'T';
    \\        buf[off + 1_usize] = b'Z';
    \\        buf[off + 2_usize] = b'i';
    \\        buf[off + 3_usize] = b'f';
    \\        buf[off + 4_usize] = ver;
    \\    }
    \\    var cur: usize = off + 20_usize;
    \\    cur = write_be32(buf, cur, 0_u32);
    \\    cur = write_be32(buf, cur, 0_u32);
    \\    cur = write_be32(buf, cur, leapcnt);
    \\    cur = write_be32(buf, cur, timecnt);
    \\    cur = write_be32(buf, cur, typecnt);
    \\    return write_be32(buf, cur, charcnt);
    \\}
    \\
    \\/| Appends `src` bytes onto `dst` starting at `pos`, clamping cleanly to `dst.len()`.
    \\fn append_bytes_clamped(dst: &mut [u8], pos: usize, src: &[u8], /): usize {
    \\    var cur: usize = pos;
    \\    var i = 0_usize;
    \\    while i < src.len() and cur < dst.len() {
    \\        dst[cur] = src[i];
    \\        cur += 1_usize;
    \\        i += 1_usize;
    \\    }
    \\    return cur;
    \\}
    \\
    \\/| Synthesizes a valid `TZif` v3 slim+64-bit image with 2 transitions and a POSIX `TZ` footer.
    \\fn build_valid_tzif_v3(buf: &mut [u8; 320], /): usize {
    \\    var k = 0_usize;
    \\    while k < 320_usize {
    \\        buf[k] = 0_u8;
    \\        k += 1_usize;
    \\    }
    \\    var pos: usize = write_tzif_hdr(&mut buf.*, 0_usize, b'3', 0_u32, 1_u32, 1_u32, 4_u32);
    \\    pos = write_be32(&mut buf.*, pos, 1_000_u32);
    \\    if pos < 320_usize { buf[pos] = 0_u8; }
    \\    pos += 1_usize;
    \\    pos = write_be32(&mut buf.*, pos, 3_600_u32);
    \\    pos += 6_usize;
    \\    pos = write_tzif_hdr(&mut buf.*, pos, b'3', 0_u32, 2_u32, 2_u32, 8_u32);
    \\    pos = write_be64(&mut buf.*, pos, (-86_400_i64) as% u64);
    \\    pos = write_be64(&mut buf.*, pos, 1_700_000_000_u64);
    \\    if pos + 1_usize < 320_usize {
    \\        buf[pos] = 0_u8;
    \\        buf[pos + 1_usize] = 1_u8;
    \\    }
    \\    pos += 2_usize;
    \\    pos = write_be32(&mut buf.*, pos, (-18_000_i32) as% u32);
    \\    if pos + 1_usize < 320_usize {
    \\        buf[pos] = 0_u8;
    \\        buf[pos + 1_usize] = 0_u8;
    \\    }
    \\    pos += 2_usize;
    \\    pos = write_be32(&mut buf.*, pos, (-14_400_i32) as% u32);
    \\    if pos + 1_usize < 320_usize {
    \\        buf[pos] = 1_u8;
    \\        buf[pos + 1_usize] = 4_u8;
    \\    }
    \\    pos += 10_usize;
    \\    return append_bytes_clamped(&mut buf.*, pos, b"\nEST5EDT,M3.2.0,M11.1.0\n");
    \\}
    \\
    \\/| Fuzzes `512` `Color.parse_hex` slices and perceptual `Oklab`/`Oklch`/`Hsla` conversions.
    \\fn is_fuzz_color_ok(rng: &mut u64, /): bool {
    \\    let alphabet: &[u8] = b"#0123456789abcdefABCDEFxXzZ!@\x00\xFF";
    \\    var iter = 0_usize;
    \\    while iter < 512_usize {
    \\        var raw_buf: [u8; 16] = [0_u8; 16];
    \\        let r0 = next_rng(rng);
    \\        let c_rand = Color.rgba(
    \\            (r0 & 0xFF_u64) as% u8,
    \\            ((r0 >> 8_u64) & 0xFF_u64) as% u8,
    \\            ((r0 >> 16_u64) & 0xFF_u64) as% u8,
    \\            ((r0 >> 24_u64) & 0xFF_u64) as% u8,
    \\        );
    \\        let lch = c_rand.to_oklch();
    \\        if not (lch.chroma >= 0.0_f32 and lch.hue >= 0.0_f32 and lch.hue <= 360.0_f32) {
    \\            return false;
    \\        }
    \\        let round_c = lch.to_color();
    \\        _ = round_c.to_hsla().to_color().to_ansi256();
    \\
    \\        let len: usize = ((r0 >> 32_u64) as% usize) % 13_usize;
    \\        var i = 0_usize;
    \\        while i < len {
    \\            let pick = (next_rng(rng) as% usize) % alphabet.len();
    \\            if i < raw_buf.len() and pick < alphabet.len() {
    \\                raw_buf[i] = alphabet[pick];
    \\            }
    \\            i += 1_usize;
    \\        }
    \\        let raw_view: &[u8] = &raw_buf;
    \\        if (raw_view.get_range(0_usize, len) is .Some(sub_b))
    \\            and from_utf8(sub_b) is .Ok(valid_s)
    \\            and Color.parse_hex(valid_s) is .Ok(parsed_c) {
    \\            var hex_out: [u8; 9] = [0_u8; 9];
    \\            let formatted = format_into(&mut hex_out, f"{parsed_c}") catch return false;
    \\            if (Color.parse_hex(formatted) catch return false).to_u24() != parsed_c.to_u24() {
    \\                return false;
    \\            }
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Validates `visible_width`, `truncate_in`, `strip_ansi_in`, and `wrap_ansi_streaming` on one `sample`.
    \\fn is_fuzz_ansi_sample_ok(sample: str, max_cols: usize, /): bool {
    \\    _ = visible_width(sample);
    \\    var arena = Arena.new();
    \\    var strip_arena = Arena.new();
    \\    let trunc: str = truncate_in(&mut arena, sample, max_cols);
    \\    if not is_valid_utf8(trunc.as_bytes()) or visible_width(trunc) > max_cols {
    \\        (own strip_arena).release();
    \\        (own arena).release();
    \\        return false;
    \\    }
    \\    let stripped: str = strip_ansi_in(&mut strip_arena, trunc);
    \\    let stripped_ok: bool = is_valid_utf8(stripped.as_bytes());
    \\    (own strip_arena).release();
    \\    (own arena).release();
    \\    if not stripped_ok {
    \\        return false;
    \\    }
    \\    var wrap_buf: [u8; 384] = [0_u8; 384];
    \\    var wrap_sw = SliceWriter.new(&mut wrap_buf);
    \\    var wrap_w: Writer = wrap_sw.as_writer();
    \\    wrap_ansi_streaming(&mut wrap_w, sample, max_cols + 1_usize, "", "") catch {};
    \\    return true;
    \\}
    \\
    \\/| Synthesizes one adversarial ANSI/UTF-8 sample and verifies layout/stripping invariants.
    \\fn is_fuzz_ansi_iter_ok(rng: &mut u64, chunks: &[str], /): bool {
    \\    var raw_buf: [u8; 192] = [0_u8; 192];
    \\    var pos = 0_usize;
    \\    let segs: usize = ((next_rng(rng) as% usize) % 8_usize) + 1_usize;
    \\    var s_i = 0_usize;
    \\    while s_i < segs {
    \\        let piece_idx: usize = (next_rng(rng) as% usize) % chunks.len();
    \\        let piece: str = chunks.get_copy(piece_idx) orelse "";
    \\        let pb: &[u8] = piece.as_bytes();
    \\        if pos + pb.len() <= raw_buf.len() {
    \\            pos = append_bytes_clamped(&mut raw_buf, pos, pb);
    \\        }
    \\        s_i += 1_usize;
    \\    }
    \\    let raw_view: &[u8] = &raw_buf;
    \\    let sample: str = if raw_view.get_range(0_usize, pos) is .Some(sub_b) => from_utf8(sub_b) catch ""
    \\        else "";
    \\    let max_cols: usize = (next_rng(rng) as% usize) % 14_usize;
    \\    return is_fuzz_ansi_sample_ok(sample, max_cols);
    \\}
    \\
    \\/| Fuzzes `512` adversarial ANSI CSI/OSC/UTF-8/CJK streams across `visible_width`, `truncate_in`, & `wrap`.
    \\fn is_fuzz_ansi_ok(rng: &mut u64, /): bool {
    \\    let chunks: [str; 12] = [
    \\        "\x1b[1;31m",
    \\        "\x1b[38;2;255;128;0m",
    \\        "\x1b[0m",
    \\        "\x1b]8;;https://corex.dev\x1b\\",
    \\        "\x1b]8;;\x1b\\",
    \\        "\x1b]8;;unterminated",
    \\        "你好",
    \\        "e\u{0301}",
    \\        "⚠\u{FE0E}",
    \\        "corex ",
    \\        "\n",
    \\        "\x1b[9999;99m",
    \\    ];
    \\    var iter = 0_usize;
    \\    while iter < 512_usize {
    \\        if not is_fuzz_ansi_iter_ok(rng, &chunks) {
    \\            return false;
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Fuzzes `512` zero-allocation `@cli_command` v2 `argv` vectors and `plural` morphology vectors.
    \\fn is_fuzz_cli_and_plural_ok(rng: &mut u64, /): bool {
    \\    let tokens: [str; 12] = [
    \\        "-nt",
    \\        "-v",
    \\        "-vvv",
    \\        "--color",
    \\        "--color=always",
    \\        "--color=never",
    \\        "--color=invalid",
    \\        "--unknown",
    \\        "--",
    \\        "-42",
    \\        "app.cx",
    \\        "-ntv",
    \\    ];
    \\    let nouns: [str; 8] = ["byte", "entry", "quiz", "buzz", "match", "day", "soliloquy", ""];
    \\    let tok_view: &[str] = &tokens;
    \\    let noun_view: &[str] = &nouns;
    \\    var p_buf: [u8; 64] = [0_u8; 64];
    \\    enable_alloc_telemetry();
    \\    reset_alloc_telemetry();
    \\    var iter = 0_usize;
    \\    while iter < 512_usize {
    \\        let a1: str = tok_view.get_copy((next_rng(rng) as% usize) % tokens.len()) orelse "";
    \\        let a2: str = tok_view.get_copy((next_rng(rng) as% usize) % tokens.len()) orelse "";
    \\        let a3: str = tok_view.get_copy((next_rng(rng) as% usize) % tokens.len()) orelse "";
    \\        let argv: [str; 4] = ["fuzz-v2", a1, a2, a3];
    \\        _ = parse_from_slice[FuzzV2Cli](&argv).ok();
    \\        let count_v: usize = (next_rng(rng) as% usize) % 5_usize;
    \\        let noun_s: str = noun_view.get_copy((next_rng(rng) as% usize) % nouns.len()) orelse "";
    \\        _ = format_into(&mut p_buf, f"{plural(count_v, noun_s)}").ok();
    \\        iter += 1_usize;
    \\    }
    \\    let snap = snapshot_alloc_telemetry();
    \\    disable_alloc_telemetry();
    \\    return snap.alloc_seq == 0_u64;
    \\}
    \\
    \\/| Fuzzes `384` mutated `TZif` v1/v2/v3 binary headers/blobs and mutated POSIX `$TZ` rule strings.
    \\fn is_fuzz_tzif_and_posix_tz_ok(rng: &mut u64, /): bool {
    \\    var base_v3: [u8; 320] = [0_u8; 320];
    \\    let base_len: usize = build_valid_tzif_v3(&mut base_v3);
    \\    let base_view: &[u8] = &base_v3;
    \\    let valid_v3: &[u8] = base_view.get_range(0_usize, base_len) orelse return false;
    \\    if probe_tzif(valid_v3, 1_772_953_200_i64) != .Some(-14_400_i32) { return false; }
    \\    if probe_tzif(valid_v3, 1_793_512_800_i64) != .Some(-18_000_i32) { return false; }
    \\    if probe_posix_tz("CET-1CEST,M3.5.0,M10.5.0/3", 1_774_746_000_i64) != .Some(7_200_i32) {
    \\        return false;
    \\    }
    \\
    \\    let tz_seeds: [str; 10] = [
    \\        "EST5EDT,M3.2.0,M11.1.0",
    \\        "CET-1CEST,M3.5.0/2,M10.5.0/3",
    \\        "AEST-10AEDT,M10.1.0,M4.1.0/3",
    \\        "<+0530>-5:30",
    \\        "TST-2TDT,J60/26,300/-1",
    \\        "STD0DST,J1/0,J365/24:59:59",
    \\        "BAD25:00",
    \\        "<>0",
    \\        "UTC0,M13.1.0,M0.9.9/199",
    \\        "\nEST5EDT\n",
    \\    ];
    \\    let tz_view: &[str] = &tz_seeds;
    \\    let probe_times: [i64; 6] = [
    \\        i64.MIN,
    \\        -2_208_988_800_i64,
    \\        -1_i64,
    \\        1_775_000_000_i64,
    \\        4_102_444_800_i64,
    \\        i64.MAX,
    \\    ];
    \\    let times_view: &[i64] = &probe_times;
    \\
    \\    var iter = 0_usize;
    \\    while iter < 384_usize {
    \\        var blob: [u8; 320] = base_v3;
    \\        let mode: usize = (next_rng(rng) as% usize) % 6_usize;
    \\        match mode {
    \\            0_usize => {
    \\                // Corrupt magic or version byte (`v1` `\0`, `v2`, `v3`, `v4`, or invalid `v9`):
    \\                let off: usize = if (next_rng(rng) & 1_u64) == 0_u64 => 0_usize else 59_usize;
    \\                let slot: usize = off + ((next_rng(rng) as% usize) % 5_usize);
    \\                if slot < blob.len() {
    \\                    blob[slot] ^= ((next_rng(rng) & 0xFF_u64) as% u8) | 1_u8;
    \\                }
    \\            },
    \\            1_usize => {
    \\                // Overflow `isutcnt`/`isstdcnt`/`leapcnt`/`timecnt`/`typecnt`/`charcnt` in header 1 or 2:
    \\                let hdr_base: usize = if (next_rng(rng) & 1_u64) == 0_u64 => 20_usize else 79_usize;
    \\                let field_off: usize = hdr_base + (((next_rng(rng) as% usize) % 6_usize) * 4_usize);
    \\                let huge_v: u32 = if (next_rng(rng) & 1_u64) == 0_u64 => 0xFFFF_FFFF_u32 else 0x3333_3334_u32;
    \\                _ = write_be32(&mut blob, field_off, huge_v);
    \\            },
    \\            2_usize => {
    \\                // Downgrade header 1 to `TZif\0` (`v1`) and mutate 32-bit transition / `ttinfo` bytes:
    \\                blob[4_usize] = 0_u8;
    \\                var flips = 0_usize;
    \\                while flips < 3_usize {
    \\                    let idx: usize = 20_usize + ((next_rng(rng) as% usize) % 40_usize);
    \\                    if idx < blob.len() {
    \\                        blob[idx] ^= (next_rng(rng) & 0xFF_u64) as% u8;
    \\                    }
    \\                    flips += 1_usize;
    \\                }
    \\            },
    \\            3_usize => {
    \\                // Corrupt `\n…\n` POSIX footer delimiters and rule characters:
    \\                var flips = 0_usize;
    \\                while flips < 4_usize {
    \\                    let idx: usize = 120_usize + ((next_rng(rng) as% usize) % 45_usize);
    \\                    if idx < blob.len() {
    \\                        blob[idx] = (next_rng(rng) & 0x7F_u64) as% u8;
    \\                    }
    \\                    flips += 1_usize;
    \\                }
    \\            },
    \\            _ => {
    \\                // Random multi-byte bit flips across the entire `TZif` image:
    \\                var flips = 0_usize;
    \\                while flips < 5_usize {
    \\                    let idx: usize = (next_rng(rng) as% usize) % base_len;
    \\                    if idx < blob.len() {
    \\                        blob[idx] ^= (next_rng(rng) & 0xFF_u64) as% u8;
    \\                    }
    \\                    flips += 1_usize;
    \\                }
    \\            },
    \\        }
    \\
    \\        let cut_len: usize = if mode == 4_usize => (next_rng(rng) as% usize) % (base_len + 1_usize)
    \\            else base_len;
    \\        let blob_view: &[u8] = &blob;
    \\        let q_time: i64 = times_view.get_copy((next_rng(rng) as% usize) % probe_times.len()) orelse 0_i64;
    \\        if (blob_view.get_range(0_usize, cut_len) is .Some(tzif_slice))
    \\            and probe_tzif(tzif_slice, q_time) is .Some(tz_off) {
    \\            if tz_off < -86_399_i32 or tz_off > 86_399_i32 {
    \\                return false;
    \\            }
    \\        }
    \\
    \\        // Mutate POSIX `$TZ` rule string and evaluate at `q_time`:
    \\        let seed_tz: str = tz_view.get_copy((next_rng(rng) as% usize) % tz_seeds.len()) orelse "";
    \\        var tz_buf: [u8; 48] = [0_u8; 48];
    \\        let tz_len: usize = append_bytes_clamped(&mut tz_buf, 0_usize, seed_tz.as_bytes());
    \\        if tz_len > 0_usize and (next_rng(rng) & 1_u64) == 1_u64 {
    \\            let m_idx: usize = (next_rng(rng) as% usize) % tz_len;
    \\            if m_idx < tz_buf.len() {
    \\                tz_buf[m_idx] ^= ((next_rng(rng) & 0x3F_u64) as% u8) | 1_u8;
    \\            }
    \\        }
    \\        let tz_b_view: &[u8] = &tz_buf;
    \\        if (tz_b_view.get_range(0_usize, tz_len) is .Some(mut_tz_b))
    \\            and from_utf8(mut_tz_b) is .Ok(mut_tz_s)
    \\            and probe_posix_tz(mut_tz_s, q_time) is .Some(p_off) {
    \\            if p_off < -86_399_i32 or p_off > 86_399_i32 {
    \\                return false;
    \\            }
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Fuzzes `384` RFC 9557 `[…]` / `[-00:00]` / `:60` / `HH:MM` candidates across all 4 dialects & `toml.parse_cst`.
    \\fn is_fuzz_rfc9557_and_toml_ok(rng: &mut u64, /): bool {
    \\    let stems: [str; 10] = [
    \\        "2026-12-25T20:30:19",
    \\        "2026-12-25 20:30",
    \\        "1998-12-31T23:59:60",
    \\        "1998-12-31T18:59:60",
    \\        "2026-07-01T10:00:60",
    \\        "2026-02-29T12:00:00",
    \\        "+12345-03-01T00:00:00",
    \\        "-0001-12-31T23:59:59.123456789",
    \\        "1979-05-27T07:32",
    \\        "07:32",
    \\    ];
    \\    let offsets: [str; 7] = ["Z", "+01:00", "-05:00", "-00:00", "+00:00", "+24:00", ""];
    \\    let suffixes: [str; 13] = [
    \\        "",
    \\        "[Europe/Zurich]",
    \\        "[!Europe/Zurich]",
    \\        "[Area/Loc]",
    \\        "[Area/-bad]",
    \\        "[-00:00]",
    \\        "[!+01:00]",
    \\        "[+02:00]",
    \\        "[u-ca=iso8601]",
    \\        "[!u-ca=gregorian]",
    \\        "[u-ca=hebrew]",
    \\        "[!u-ca=hebrew]",
    \\        "[!x-crit=1]",
    \\    ];
    \\    let stem_view: &[str] = &stems;
    \\    let off_view: &[str] = &offsets;
    \\    let suf_view: &[str] = &suffixes;
    \\
    \\    var iter = 0_usize;
    \\    while iter < 384_usize {
    \\        let stem_s: str = stem_view.get_copy((next_rng(rng) as% usize) % stems.len()) orelse "";
    \\        let off_s: str = off_view.get_copy((next_rng(rng) as% usize) % offsets.len()) orelse "";
    \\        let suf1_s: str = suf_view.get_copy((next_rng(rng) as% usize) % suffixes.len()) orelse "";
    \\        let suf2_s: str = if (next_rng(rng) & 3_u64) == 0_u64 =>
    \\            (suf_view.get_copy((next_rng(rng) as% usize) % suffixes.len()) orelse "")
    \\            else "";
    \\
    \\        var cand_buf: [u8; 96] = [0_u8; 96];
    \\        var c_len: usize = append_bytes_clamped(&mut cand_buf, 0_usize, stem_s.as_bytes());
    \\        c_len = append_bytes_clamped(&mut cand_buf, c_len, off_s.as_bytes());
    \\        c_len = append_bytes_clamped(&mut cand_buf, c_len, suf1_s.as_bytes());
    \\        c_len = append_bytes_clamped(&mut cand_buf, c_len, suf2_s.as_bytes());
    \\
    \\        if c_len > 0_usize and (next_rng(rng) % 3_u64) == 0_u64 {
    \\            let flip_i: usize = (next_rng(rng) as% usize) % c_len;
    \\            if flip_i < cand_buf.len() {
    \\                cand_buf[flip_i] ^= ((next_rng(rng) & 0x3F_u64) as% u8) | 1_u8;
    \\            }
    \\        }
    \\
    \\        let cand_view: &[u8] = &cand_buf;
    \\        if (cand_view.get_range(0_usize, c_len) is .Some(cand_bytes))
    \\            and from_utf8(cand_bytes) is .Ok(cand_str) {
    \\            let r_9557 = DateTime.parse_rfc3339(cand_str, format: .Rfc9557);
    \\            let r_strict = DateTime.parse_rfc3339(cand_str, format: .Rfc9557Strict);
    \\            let r_v11 = DateTime.parse_rfc3339(cand_str, format: .TomlV1_1);
    \\            let r_v10 = DateTime.parse_rfc3339(cand_str, format: .TomlV1_0);
    \\
    \\            // Strict dialects must be sound subsets of their permissive counterparts:
    \\            if r_strict is .Ok(dt_strict) {
    \\                if r_9557 is .Ok(dt_lax) {
    \\                    if dt_strict.to_unix_timestamp() != dt_lax.to_unix_timestamp() { return false; }
    \\                } else {
    \\                    return false;
    \\                }
    \\            }
    \\            if r_v10 is .Ok(dt_v10) {
    \\                if r_v11 is .Ok(dt_v11) {
    \\                    if dt_v10.to_unix_timestamp() != dt_v11.to_unix_timestamp() { return false; }
    \\                } else {
    \\                    return false;
    \\                }
    \\            }
    \\            _ = parse_toml_temporal(cand_str, allow_omitted_seconds: true).ok();
    \\            _ = parse_toml_temporal(cand_str, allow_omitted_seconds: false).ok();
    \\
    \\            var toml_line_buf: [u8; 112] = [0_u8; 112];
    \\            var t_pos: usize = append_bytes_clamped(&mut toml_line_buf, 0_usize, b"ts = ");
    \\            t_pos = append_bytes_clamped(&mut toml_line_buf, t_pos, cand_str.as_bytes());
    \\            t_pos = append_bytes_clamped(&mut toml_line_buf, t_pos, b"\n");
    \\            let t_view: &[u8] = &toml_line_buf;
    \\            if (t_view.get_range(0_usize, t_pos) is .Some(t_bytes))
    \\                and from_utf8(t_bytes) is .Ok(toml_doc) {
    \\                var arena = Arena.new();
    \\                _ = toml.parse_cst(&mut arena, toml_doc, spec: .V1_1).ok();
    \\                _ = toml.parse_cst(&mut arena, toml_doc, spec: .V1_0).ok();
    \\                (own arena).release();
    \\            }
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Fuzzes `864` Neri–Schneider `DateTime` round-trips, `384` `TZif`/`$TZ` blobs, & `384` RFC 9557/TOML inputs.
    \\fn is_fuzz_time_ok(rng: &mut u64, /): bool {
    \\    if not is_fuzz_tzif_and_posix_tz_ok(rng) { return false; }
    \\    if not is_fuzz_rfc9557_and_toml_ok(rng) { return false; }
    \\    var iter = 0_usize;
    \\    while iter < 864_usize {
    \\        var dt_buf: [u8; 40] = [0_u8; 40];
    \\        var mut_buf: [u8; 48] = [0_u8; 48];
    \\        let raw_r = next_rng(rng);
    \\        let unix_s: i64 = ((raw_r % 350_000_000_000_u64) as% i64) - 90_000_000_000_i64;
    \\        let nanos: u32 = (next_rng(rng) as% u32) % 1_000_000_000_u32;
    \\        let off_mins: i32 = (((next_rng(rng) as% i32) & 0x7FF_i32) - 1_024_i32) % 1_439_i32;
    \\        let off = UtcOffset.from_seconds(off_mins * 60_i32) catch UtcOffset.UTC;
    \\        let utc_dt = DateTime.from_unix_timestamp(unix_s, nanos) catch return false;
    \\        if utc_dt.to_unix_timestamp() != (unix_s, nanos) { return false; }
    \\        if utc_dt.with_offset(off) is .Ok(loc_dt) {
    \\            let iso_s: str = loc_dt.format_rfc3339_into(&mut dt_buf);
    \\            let reparsed = DateTime.parse_rfc3339(iso_s) catch return false;
    \\            if reparsed.to_unix_timestamp() != (unix_s, nanos) { return false; }
    \\
    \\            let k: usize = append_bytes_clamped(&mut mut_buf, 0_usize, iso_s.as_bytes());
    \\            if k > 0_usize {
    \\                let flip_idx: usize = (next_rng(rng) as% usize) % k;
    \\                if flip_idx < mut_buf.len() {
    \\                    mut_buf[flip_idx] ^= ((next_rng(rng) & 0x7F_u64) as% u8) | 1_u8;
    \\                }
    \\                let mut_view: &[u8] = &mut_buf;
    \\                if (mut_view.get_range(0_usize, k) is .Some(mut_b))
    \\                    and from_utf8(mut_b) is .Ok(mut_s) {
    \\                    _ = DateTime.parse_rfc3339(mut_s).ok();
    \\                    _ = CivilDate.parse_iso(mut_s).ok();
    \\                    _ = CivilTime.parse_iso(mut_s).ok();
    \\                    _ = UtcOffset.parse_iso(mut_s).ok();
    \\                }
    \\            }
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\// ---------------------------------------- MAIN -----------------------------------------
    \\pub fn main(): i32 {
    \\    var rng = 0x114E_57D0_8F02_2026_u64;
    \\    if not is_fuzz_color_ok(&mut rng) { return 1; }
    \\    if not is_fuzz_ansi_ok(&mut rng) { return 2; }
    \\    if not is_fuzz_cli_and_plural_ok(&mut rng) { return 3; }
    \\    if not is_fuzz_time_ok(&mut rng) { return 4; }
    \\    return 0;
    \\}
    ++ "\n";

// -------------------------------------- INTERNALS --------------------------------------

/// Normalizes CRLF line endings in `raw_bytes` to LF.
fn normalizeLfAlloc(allocator: std.mem.Allocator, raw_bytes: []const u8) ![]u8 {
    var out_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    errdefer out_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') out_buf.appendAssumeCapacity(byte_val);
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Mounts `STD_CORE_CANONICAL_MODULES` (`55`) plus `stdlib/cx/std08_probe.cx` into `db`.
fn mountStdCoreIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
) !FuzzStdBundle {
    var bundle: FuzzStdBundle = .{};
    const canonical_modules = corex.query_db.STD_CORE_CANONICAL_MODULES;

    for (canonical_modules, 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(1 + @as(u32, @intCast(i)));
        bundle.storage[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        if (i < 14) try db.symbol_table.markCoreKernelFile(fid);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }
    try db.registerRootModule("core", bundle.storage[0]);
    try db.registerRootModule("cx", bundle.storage[14]);
    try db.registerCxStdlibPreludeRoot(bundle.storage[14]);
    bundle.count = canonical_modules.len;

    const probe_fid = FileId.fromInt(1 + @as(u32, @intCast(bundle.count)));
    bundle.storage[bundle.count] = probe_fid;
    bundle.count += 1;
    try db.setFilePackageId(probe_fid, .std_core);
    try db.setFilePath(probe_fid, "stdlib/cx/std08_probe.cx");
    _ = try db.setInput(probe_fid, STD08_PROBE_SRC, .low);

    try db.discoverAndMountReachableUseGraph(bundle.asSlice(), .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (bundle.asSlice()) |fid| {
        _ = try db.parseCst(fid);
        _ = try db.resolveSignatures(fid);
    }
    return bundle;
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_phase114e_std08_structure_aware_4tier_fuzz_color_ansi_cli_and_time" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setComptimeStepLimit(250_000_000);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountStdCoreIntoDb(allocator, io, &db, &vfs_map);
    const app_fid = FileId.fromInt(200);
    try db.setFilePackageId(app_fid, .root);
    try db.setFilePath(app_fid, "src/fuzz_std08.cx");
    _ = try db.setInput(app_fid, FUZZ_STD08_SRC, .low);
    try db.discoverAndMountReachableUseGraph(&.{app_fid}, .{
        .io = null,
        .vfs_map = &vfs_map,
    });

    var opt_sink = DiagnosticSink.init(allocator);
    defer opt_sink.deinit();
    var report = corex.runFourTierDiffOracleOnDb(allocator, &db, app_fid, .{
        .io = io,
        .vfs_source_map = &vfs_map,
        .extra_file_ids = std_bundle.asSlice(),
        .comptime_step_limit = 250_000_000,
        .diagnostic_sink = &opt_sink,
    }) catch |err| {
        for (opt_sink.diagnostics.items) |diag_item| {
            std.debug.print(
                "[phase114e_std08_fuzz] fid={d} {d}..{d} {s}: {s}\n",
                .{
                    diag_item.primary_span.file_id.asInt(),
                    diag_item.primary_span.start_byte,
                    diag_item.primary_span.end_byte,
                    @tagName(diag_item.code),
                    diag_item.message,
                },
            );
        }
        return err;
    };
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("[phase114e_std08_fuzz] 4-tier divergence:\n{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 0), report.outcomes[0].exit_code);
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);
}
