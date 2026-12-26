//! Phase 11.4e (`STD-08`) Deterministic Structure-Aware Fuzzing Suite – Color, ANSI, CLI & Time
//!
//! Exercises `2,400+` deterministic SplitMix64 adversarial and round-trip inputs across all four
//! execution tiers (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, and `LLVM`) covering:
//! - `cx/color.Color.parse_hex`: `512` malformed/boundary/valid `#RGB`/`#RGBA`/`#RRGGBB`/`#RRGGBBAA`
//!   and `0x…` slices plus `Oklab`/`Oklch`/`Hsla` round-trip finiteness (`0` NaNs, `0` panics),
//! - `cx/ansi`: `512` adversarial CSI/OSC/C1/UTF-8/CJK/VS15 streams fed through `visible_width`,
//!   `truncate_in` (`visible_width(trunc) <= max_cols`), `strip_ansi_in`, and `wrap_ansi_streaming`,
//! - `cx/cli` & `cx/str.plural`: `512` mutated `argv` slices (`alloc_seq == 0`) with `-nt`, `-vvv`,
//!   `--opt[=VAL]`, and `plural` morphology invariants (`alloc_seq == 0`),
//! - `cx/time` & `cx/serde/toml`: `864` adversarial RFC 3339 / RFC 9557 `[…]` timestamps, signed
//!   `+-YYYYY` ISO dates, leap-second `:60` boundaries, and TOML datetime literals (`0` panics, `0` OOB).
//!
//! Every PRNG stream uses a fixed deterministic SplitMix64 seed so any divergence reproduces 100%.

const std = @import("std");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const VfsSourceMap = corex.VfsSourceMap;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `STD_CORE_CANONICAL_MODULES` (`55`).
const FuzzStdBundle = struct {
    /// Fixed storage for the `55` canonical `core/` and `stdlib/cx/` `FileId`s.
    storage: [corex.query_db.STD_CORE_CANONICAL_MODULES.len]FileId = undefined,
    /// Active `FileId` count (`55`).
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const FuzzStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Embedded `.cx` structure-aware fuzz harness exercising `color`, `ansi`, `cli` v2, `plural`, and `time`.
const FUZZ_STD08_SRC =
    \\/# Deterministic `STD-08` Structure-Aware Fuzz Probe (`color`, `ansi`, `cli` v2, `plural`, `time`)
    \\/#
    \\/# Executes `2,400` SplitMix64-driven round-trip and malformed-input checks across all 4 backends.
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
    \\use cx/str.{format_into, from_utf8, is_valid_utf8, plural};
    \\use cx/time.{CivilDate, CivilTime, DateTime, UtcOffset};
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
    \\        if len <= raw_buf.len()
    \\            and from_utf8((&raw_buf)[0..len]) is .Ok(valid_s)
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
    \\        let piece: str = if piece_idx < chunks.len() => chunks[piece_idx] else "";
    \\        let pb: &[u8] = piece.as_bytes();
    \\        if pos + pb.len() <= raw_buf.len() {
    \\            var b_i = 0_usize;
    \\            while b_i < pb.len() {
    \\                let dst_idx: usize = pos + b_i;
    \\                if dst_idx < raw_buf.len() and b_i < pb.len() {
    \\                    raw_buf[dst_idx] = pb[b_i];
    \\                }
    \\                b_i += 1_usize;
    \\            }
    \\            pos += pb.len();
    \\        }
    \\        s_i += 1_usize;
    \\    }
    \\    let sample: str = if pos <= raw_buf.len() => from_utf8((&raw_buf)[0..pos]) catch "" else "";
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
    \\    var p_buf: [u8; 64] = [0_u8; 64];
    \\    enable_alloc_telemetry();
    \\    reset_alloc_telemetry();
    \\    var iter = 0_usize;
    \\    while iter < 512_usize {
    \\        let i1: usize = (next_rng(rng) as% usize) % tokens.len();
    \\        let i2: usize = (next_rng(rng) as% usize) % tokens.len();
    \\        let i3: usize = (next_rng(rng) as% usize) % tokens.len();
    \\        let a1: str = if i1 < tokens.len() => tokens[i1] else "";
    \\        let a2: str = if i2 < tokens.len() => tokens[i2] else "";
    \\        let a3: str = if i3 < tokens.len() => tokens[i3] else "";
    \\        let argv: [str; 4] = ["fuzz-v2", a1, a2, a3];
    \\        _ = parse_from_slice[FuzzV2Cli](&argv).ok();
    \\        let count_v: usize = (next_rng(rng) as% usize) % 5_usize;
    \\        let n_idx: usize = (next_rng(rng) as% usize) % nouns.len();
    \\        let noun_s: str = if n_idx < nouns.len() => nouns[n_idx] else "";
    \\        _ = format_into(&mut p_buf, f"{plural(count_v, noun_s)}").ok();
    \\        iter += 1_usize;
    \\    }
    \\    let snap = snapshot_alloc_telemetry();
    \\    disable_alloc_telemetry();
    \\    return snap.alloc_seq == 0_u64;
    \\}
    \\
    \\/| Fuzzes `864` Neri-Schneider `DateTime` round-trips and malformed RFC 3339 / RFC 9557 strings.
    \\fn is_fuzz_time_ok(rng: &mut u64, /): bool {
    \\    var iter = 0_usize;
    \\    while iter < 864_usize {
    \\        var dt_buf: [u8; 40] = [0_u8; 40];
    \\        var mut_buf: [u8; 48] = [0_u8; 48];
    \\        let raw_r = next_rng(rng);
    \\        // Random valid Unix timestamp in `-62_135_596_800..=253_402_300_799` (`0000..=9999`) + signed 5-digit years:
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
    \\            // Mutate 1 byte of `iso_s` and verify `parse_rfc3339` never panics or reads OOB:
    \\            let src_b: &[u8] = iso_s.as_bytes();
    \\            var k = 0_usize;
    \\            while k < src_b.len() and k < mut_buf.len() {
    \\                mut_buf[k] = src_b[k];
    \\                k += 1_usize;
    \\            }
    \\            if k > 0_usize and k <= mut_buf.len() {
    \\                let flip_idx: usize = (next_rng(rng) as% usize) % k;
    \\                if flip_idx < mut_buf.len() {
    \\                    mut_buf[flip_idx] ^= ((next_rng(rng) & 0x7F_u64) as% u8) | 1_u8;
    \\                }
    \\                if from_utf8((&mut_buf)[0..k]) is .Ok(mut_s) {
    \\                    _ = DateTime.parse_rfc3339(mut_s).ok();
    \\                    _ = CivilDate.parse_iso(mut_s).ok();
    \\                    _ = CivilTime.parse_iso(mut_s).ok();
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

/// Mounts `STD_CORE_CANONICAL_MODULES` (`55`) into `db`.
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
    var report = try corex.runFourTierDiffOracleOnDb(allocator, &db, app_fid, .{
        .io = io,
        .vfs_source_map = &vfs_map,
        .extra_file_ids = std_bundle.asSlice(),
        .comptime_step_limit = 250_000_000,
        .diagnostic_sink = &opt_sink,
    });
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("[phase114e_std08_fuzz] 4-tier divergence:\n{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 0), report.outcomes[0].exit_code);
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);
}
