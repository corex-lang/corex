//! Phase 11.4f (`STD-09`) Deterministic Structure-Aware 4-Tier Fuzzing Suite
//!
//! Exercises `3,100+` deterministic SplitMix64 adversarial and algebraic-invariant inputs across all
//! four execution tiers (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c`, and `LLVM`) plus transactional
//! quick-fix patching covering:
//! - `cx/path.CompiledGlob` & `Path.matches_glob`: `768` randomized patterns x multi-depth paths proving
//!   `literal_prefix()` never includes `..`, `CompiledGlob.is_match == Path.matches_glob`, and the
//!   critical `can_descend_dir` monotonicity invariant (whenever `d1/d2/d3/file` matches `G`,
//!   `G.can_descend_dir("d1")`, `G.can_descend_dir("d1/d2")`, and `G.can_descend_dir("d1/d2/d3")` are
//!   ALWAYS `true` – zero false-positive subtree pruning),
//! - `cx/uri`: `640` adversarial `RFC 3986` / `CVE-2025-0938` / IPv6 / `file://` inputs and `PercentEncodeSet`
//!   round-trips (`0` panics, `0` OOB, strict bracket/port/`%00`/`%2F`/`%5C` enforcement),
//! - `cx/encoding`: `640` constant-time `Hex` and 4-variant `Base64` round-trips plus randomized trailing
//!   pad-bit flips verifying `RFC 4648` §3.5 `NonCanonicalPaddingBits` rejection,
//! - `cx/path.Path.join_beneath`: `512` `CWE-22` traversal, root, drive, ADS `:`, NUL, trailing `.`/` `,
//!   and DOS-device (`CON.txt`, `COM1`, UTF-8 `COM¹`..`COM³`) confinement checks,
//! - `cx/diff.diff_slices_in`: `512` randomized small-alphabet token pairs verified by full edit-script
//!   reconstruction across `.Histogram`, `.MyersMinimal`, and `max_myers_d: 0`, plus exact textbook
//!   dynamic-programming `LCS` length parity on `.MyersMinimal`.
//!
//! Every PRNG stream uses a fixed deterministic SplitMix64 seed so any failure reproduces 100%.

const std = @import("std");
const corex = @import("corex");

const CompilerDb = corex.CompilerDb;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const FileId = corex.FileId;
const TargetSpec = corex.TargetSpec;
const TransactionalPatcher = corex.TransactionalPatcher;
const VfsSourceMap = corex.VfsSourceMap;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for all canonical `STD_CORE_CANONICAL_MODULES` (`core/` + `stdlib/cx/`).
const FuzzStdBundle = struct {
    /// Fixed storage for every canonical `core/` and `stdlib/cx/` `FileId`.
    storage: [corex.query_db.STD_CORE_CANONICAL_MODULES.len]FileId = undefined,
    /// Active mounted `FileId` count.
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const FuzzStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Embedded `.cx` structure-aware 4-tier fuzz harness exercising all `STD-09` pure invariants.
const FUZZ_STD09_SRC =
    \\/# Deterministic `STD-09` Structure-Aware 4-Tier Fuzz Harness
    \\/#
    \\/# Executes `3,072` SplitMix64-driven algebraic and adversarial checks across `CompiledGlob`,
    \\/# `Uri`, `Hex`, `Base64`, `Path.join_beneath`, and `diff_slices_in` on all four execution tiers.
    \\
    \\use cx/diff.{DiffAlgorithm, DiffOp, diff_slices_in, unified_diff_in};
    \\use cx/encoding.{Base64, Base64Variant, Hex};
    \\use cx/io.{SliceWriter, Writer};
    \\use cx/mem.Arena;
    \\use cx/path.{Component, CompiledGlob, Path, PathBuf};
    \\use cx/str.{String, from_utf8};
    \\use cx/uri.{PercentEncodeSet, Uri, percent_decode_in, write_percent_encoded};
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
    \\/| Appends `src` bytes onto `dst` starting at `pos`, clamping cleanly to `dst.len()`.
    \\fn append_clamped(dst: &mut [u8], pos: usize, src: &[u8], /): usize {
    \\    var cur: usize = pos;
    \\    var i = 0_usize;
    \\    while i < src.len() and cur < dst.len() {
    \\        if src.get_copy(i) is .Some(src_byte) {
    \\            if dst.get_mut(cur) is .Some(dst_slot) {
    \\                dst_slot.* = src_byte;
    \\            }
    \\        }
    \\        cur += 1_usize;
    \\        i += 1_usize;
    \\    }
    \\    return cur;
    \\}
    \\
    \\/| Verifies `CompiledGlob` compilation, `literal_prefix` safety, and `can_descend_dir` monotonicity.
    \\fn is_fuzz_glob_monotonicity_ok(rng: &mut u64, /): bool {
    \\    let pat_tokens: [str; 16] = [
    \\        "src",
    \\        "mir",
    \\        "*",
    \\        "**",
    \\        "s*",
    \\        "*r",
    \\        "???",
    \\        "[a-m]*",
    \\        "[!x-z]*",
    \\        "[A-_]*",
    \\        "*.cx",
    \\        "*.CX",
    \\        "..",
    \\        ".",
    \\        "foo**bar",
    \\        "a*a*b",
    \\    ];
    \\    let dir_pool: [str; 6] = ["src", "mir", "SRC", "_sub", "ab", "tests"];
    \\    let leaf_pool: [str; 6] = ["main.cx", "SAST.CX", "_mod.cx", "aab", "ab", "readme.md"];
    \\
    \\    var arena = Arena.new();
    \\    defer arena.release();
    \\
    \\    var iter = 0_usize;
    \\    while iter < 768_usize {
    \\        let seg_n: usize = ((next_rng(rng) as% usize) % 4_usize) + 1_usize;
    \\        let ignore_case: bool = (next_rng(rng) & 1_u64) != 0_u64;
    \\        var pat_buf = String.with_capacity(64_usize);
    \\        var k = 0_usize;
    \\        while k < seg_n {
    \\            if k > 0_usize {
    \\                pat_buf.push_char('/');
    \\            }
    \\            let tok_idx: usize = (next_rng(rng) as% usize) % pat_tokens.len();
    \\            pat_buf.push_str(pat_tokens.get_copy(tok_idx) orelse "*");
    \\            k += 1_usize;
    \\        }
    \\        if (next_rng(rng) & 7_u64) == 0_u64 {
    \\            pat_buf.push_char('/');
    \\        }
    \\        let pat_str: str = pat_buf.as_str();
    \\
    \\        match CompiledGlob.compile_in(&mut arena, pat_str, ignore_ascii_case: ignore_case) {
    \\            .Err(_) => {
    \\                if Path("src/main.cx").matches_glob(pat_str, ignore_ascii_case: ignore_case) {
    \\                    return false;
    \\                }
    \\            },
    \\            .Ok(glob_desc) => {
    \\                // Invariant A: `literal_prefix()` must never contain a `..` component:
    \\                var lit_comps = glob_desc.literal_prefix().components();
    \\                while lit_comps.next() is .Some(comp_item) {
    \\                    if comp_item == Component.ParentDir {
    \\                        return false;
    \\                    }
    \\                }
    \\
    \\                // Probe 8 multi-depth candidate paths (`d1/leaf`, `d1/d2/leaf`, `d1/d2/d3/leaf`):
    \\                var probe_i = 0_usize;
    \\                while probe_i < 8_usize {
    \\                    let w0 = next_rng(rng);
    \\                    let seg1: str = dir_pool.get_copy((w0 as% usize) % dir_pool.len()) orelse "src";
    \\                    let seg2: str = dir_pool.get_copy(((w0 >> 8_u64) as% usize) % dir_pool.len()) orelse "mir";
    \\                    let seg3: str = dir_pool.get_copy(((w0 >> 16_u64) as% usize) % dir_pool.len()) orelse "ab";
    \\                    let leaf: str = leaf_pool.get_copy(((w0 >> 24_u64) as% usize) % leaf_pool.len())
    \\                        orelse "main.cx";
    \\                    let depth_pick: usize = ((w0 >> 32_u64) as% usize) % 3_usize;
    \\
    \\                    let dir1 = String.from_str(seg1);
    \\                    let dir12 = String.fmt(f"{seg1}/{seg2}");
    \\                    let dir123 = String.fmt(f"{seg1}/{seg2}/{seg3}");
    \\                    let full_cand: String = if depth_pick == 0_usize => String.fmt(f"{seg1}/{leaf}")
    \\                        else if depth_pick == 1_usize => String.fmt(f"{seg1}/{seg2}/{leaf}")
    \\                        else String.fmt(f"{seg1}/{seg2}/{seg3}/{leaf}");
    \\
    \\                    let cand_path = Path(full_cand.as_str());
    \\                    let matched: bool = glob_desc.is_match(cand_path);
    \\                    if matched != cand_path.matches_glob(pat_str, ignore_ascii_case: ignore_case) {
    \\                        return false;
    \\                    }
    \\
    \\                    // CRITICAL Invariant B (`can_descend_dir` monotonicity):
    \\                    // If `d1[/d2[/d3]]/leaf` matches `glob_desc`, every ancestor directory prefix
    \\                    // MUST return `can_descend_dir == true` (zero false-positive pruning!):
    \\                    if matched {
    \\                        if not glob_desc.can_descend_dir(Path(dir1.as_str())) {
    \\                            return false;
    \\                        }
    \\                        if depth_pick >= 1_usize and not glob_desc.can_descend_dir(Path(dir12.as_str())) {
    \\                            return false;
    \\                        }
    \\                        if depth_pick >= 2_usize and not glob_desc.can_descend_dir(Path(dir123.as_str())) {
    \\                            return false;
    \\                        }
    \\                    }
    \\                    probe_i += 1_usize;
    \\                }
    \\            },
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Fuzzes `640` `Uri.parse`, `write_percent_encoded`, `percent_decode_in`, and `Path.from_file_uri` inputs.
    \\fn is_fuzz_uri_and_percent_ok(rng: &mut u64, /): bool {
    \\    let schemes: [str; 6] = ["https://", "http://", "file:///", "", "1bad://", "://"];
    \\    let hosts: [str; 12] = [
    \\        "corex.dev",
    \\        "user:pw@example.com:8080",
    \\        "[2001:db8::1]:443",
    \\        "[::1]",
    \\        "[v1.fe80::a+en0]:90",
    \\        "[evil.com]",
    \\        "[spoof]@good.com",
    \\        "[1:2:3]",
    \\        "[12345::1]",
    \\        "[..::..]",
    \\        "host:65536",
    \\        "bad]host",
    \\    ];
    \\    let tails: [str; 8] = [
    \\        "/a/b;p=1?k=v#top",
    \\        "/c%3A/Users/main.cx",
    \\        "/tmp/bad%00nul",
    \\        "/tmp/bad%2Fslash",
    \\        "/tmp/bad%5Cbslash",
    \\        "/space here",
    \\        "?only_q=1",
    \\        "#only_frag",
    \\    ];
    \\    let encode_sets: [PercentEncodeSet; 3] = [.Component, .PathPreservingSlashes, .QueryValue];
    \\
    \\    var arena = Arena.new();
    \\    defer arena.release();
    \\
    \\    var iter = 0_usize;
    \\    while iter < 640_usize {
    \\        let w0 = next_rng(rng);
    \\        let sch: str = schemes.get_copy((w0 as% usize) % schemes.len()) orelse "";
    \\        let hst: str = hosts.get_copy(((w0 >> 8_u64) as% usize) % hosts.len()) orelse "";
    \\        let tl: str = tails.get_copy(((w0 >> 16_u64) as% usize) % tails.len()) orelse "";
    \\        let sample = String.fmt(f"{sch}{hst}{tl}");
    \\
    \\        if Uri.parse(sample.as_str()) is .Ok(uri_view) {
    \\            if uri_view.as_str() != sample.as_str() {
    \\                return false;
    \\            }
    \\            if uri_view.host() is .Some(host_slice)
    \\                and (host_slice.contains("[") or host_slice.contains("]")) {
    \\                return false;
    \\            }
    \\            _ = uri_view.scheme();
    \\            _ = uri_view.userinfo();
    \\            _ = uri_view.port();
    \\            _ = uri_view.path_raw();
    \\            _ = uri_view.query_raw();
    \\            _ = uri_view.fragment_raw();
    \\        }
    \\        _ = Path.from_file_uri(sample.as_str()).ok();
    \\
    \\        // Round-trip `write_percent_encoded` -> `percent_decode_in` on arbitrary non-NUL byte slices:
    \\        var raw_bytes: [u8; 24] = [0_u8; 24];
    \\        let raw_len: usize = ((w0 >> 24_u64) as% usize) % 25_usize;
    \\        var has_nul = false;
    \\        var bi = 0_usize;
    \\        while bi < raw_len and bi < raw_bytes.len() {
    \\            let rand_b = (next_rng(rng) & 0xFF_u64) as% u8;
    \\            if rand_b == 0_u8 {
    \\                has_nul = true;
    \\            }
    \\            raw_bytes[bi] = rand_b;
    \\            bi += 1_usize;
    \\        }
    \\        let set_mode: PercentEncodeSet = encode_sets.get_copy(((w0 >> 40_u64) as% usize) % 3_usize)
    \\            orelse .Component;
    \\        let use_plus: bool = ((w0 >> 48_u64) & 1_u64) != 0_u64;
    \\        var pct_stage: [u8; 96] = [0_u8; 96];
    \\        var sw = SliceWriter.new(&mut pct_stage);
    \\        var writer: Writer = sw.as_writer();
    \\        let raw_view: &[u8] = &raw_bytes;
    \\        let input_slice: &[u8] = raw_view.get_range(0_usize, raw_len) orelse b"";
    \\        write_percent_encoded(&mut writer, input_slice, encode_set: set_mode, space_as_plus: use_plus)
    \\            catch return false;
    \\        let enc_str: str = from_utf8(sw.written()) catch return false;
    \\        let dec_res = percent_decode_in(&mut arena, enc_str, plus_as_space: use_plus, reject_nul: true);
    \\        if has_nul {
    \\            if dec_res != .Err(.InvalidPercentEscape) {
    \\                return false;
    \\            }
    \\        } else if (dec_res catch return false) != input_slice {
    \\            return false;
    \\        }
    \\        let dec_allow_nul = percent_decode_in(
    \\            &mut arena,
    \\            enc_str,
    \\            plus_as_space: use_plus,
    \\            reject_nul: false,
    \\        ) catch return false;
    \\        if dec_allow_nul != input_slice {
    \\            return false;
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Maps 6-bit Base64 value `0..=63` to ASCII for `url_safe` pad-bit mutation probing.
    \\fn b64_alphabet_char(val6: u8, url_safe: bool, /): u8 {
    \\    let idx: u8 = val6 & 0x3F_u8;
    \\    if idx < 26_u8 { return b'A' +% idx; }
    \\    if idx < 52_u8 { return b'a' +% (idx -% 26_u8); }
    \\    if idx < 62_u8 { return b'0' +% (idx -% 52_u8); }
    \\    if idx == 62_u8 { return if url_safe => b'-' else b'+'; }
    \\    return if url_safe => b'_' else b'/';
    \\}
    \\
    \\/| Fuzzes `640` `Hex` & 4-variant `Base64` payloads + `RFC 4648` §3.5 pad-bit malleability mutations.
    \\fn is_fuzz_encoding_ok(rng: &mut u64, /): bool {
    \\    let variants: [Base64Variant; 4] = [.Standard, .StandardUnpadded, .UrlSafe, .UrlSafeUnpadded];
    \\    var arena = Arena.new();
    \\    defer arena.release();
    \\
    \\    var iter = 0_usize;
    \\    while iter < 640_usize {
    \\        var payload: [u8; 72] = [0_u8; 72];
    \\        let pay_len: usize = (next_rng(rng) as% usize) % 73_usize;
    \\        var i = 0_usize;
    \\        while i < pay_len and i < payload.len() {
    \\            payload[i] = (next_rng(rng) & 0xFF_u64) as% u8;
    \\            i += 1_usize;
    \\        }
    \\        let payload_view: &[u8] = &payload;
    \\        let src_slice: &[u8] = payload_view.get_range(0_usize, pay_len) orelse b"";
    \\
    \\        // [1] `Hex` round-trip:
    \\        let upper_mode: bool = (next_rng(rng) & 1_u64) != 0_u64;
    \\        let hex_owned: String = Hex.encode(src_slice, upper: upper_mode);
    \\        let hex_arena: str = Hex.encode_in(&mut arena, src_slice, upper: upper_mode);
    \\        if hex_owned.as_str() != hex_arena {
    \\            return false;
    \\        }
    \\        var hex_back: [u8; 72] = [0_u8; 72];
    \\        let hex_n: usize = Hex.decode_into(hex_arena, &mut hex_back) catch return false;
    \\        let hex_back_view: &[u8] = &hex_back;
    \\        if hex_n != pay_len or (hex_back_view.get_range(0_usize, pay_len) orelse b"") != src_slice {
    \\            return false;
    \\        }
    \\
    \\        // [2] `Base64` 4-variant round-trip + §3.5 non-zero trailing pad-bit injection:
    \\        let var_mode: Base64Variant = variants.get_copy(iter % 4_usize) orelse .Standard;
    \\        let b64_owned: String = Base64.encode(src_slice, variant: var_mode);
    \\        let b64_arena: str = Base64.encode_in(&mut arena, src_slice, variant: var_mode);
    \\        if b64_owned.as_str() != b64_arena {
    \\            return false;
    \\        }
    \\        var b64_back: [u8; 80] = [0_u8; 80];
    \\        let b64_n: usize = Base64.decode_into(b64_arena, &mut b64_back, variant: var_mode)
    \\            catch return false;
    \\        let b64_view1: &[u8] = &b64_back;
    \\        if b64_n != pay_len or (b64_view1.get_range(0_usize, pay_len) orelse b"") != src_slice {
    \\            return false;
    \\        }
    \\
    \\        // When `pay_len % 3` is `1` (4 unused pad bits) or `2` (2 unused pad bits), flip >= 1 pad bit:
    \\        let rem3: usize = pay_len % 3_usize;
    \\        if rem3 != 0_usize {
    \\            let url_safe: bool = var_mode is (.UrlSafe | .UrlSafeUnpadded);
    \\            var mut_b64: [u8; 128] = [0_u8; 128];
    \\            let enc_len: usize = append_clamped(&mut mut_b64, 0_usize, b64_arena.as_bytes());
    \\            let padded: bool = var_mode is (.Standard | .UrlSafe);
    \\            let last_b: u8 = src_slice.get_copy(pay_len -% 1_usize) orelse 0_u8;
    \\            if rem3 == 1_usize and enc_len >= 3_usize {
    \\                let dirty_bits: u8 = (((next_rng(rng) as% u8) % 15_u8) +% 1_u8) & 0x0F_u8;
    \\                let v1_dirty: u8 = ((last_b & 0x03_u8) << 4_u8) | dirty_bits;
    \\                let pos1: usize = if padded => enc_len -% 3_usize else enc_len -% 1_usize;
    \\                if pos1 < mut_b64.len() {
    \\                    mut_b64[pos1] = b64_alphabet_char(v1_dirty, url_safe);
    \\                }
    \\            } else if rem3 == 1_usize and enc_len == 2_usize {
    \\                let dirty_bits: u8 = (((next_rng(rng) as% u8) % 15_u8) +% 1_u8) & 0x0F_u8;
    \\                let v1_dirty: u8 = ((last_b & 0x03_u8) << 4_u8) | dirty_bits;
    \\                mut_b64[1] = b64_alphabet_char(v1_dirty, url_safe);
    \\            } else if rem3 == 2_usize and enc_len >= 3_usize {
    \\                let dirty_bits: u8 = (((next_rng(rng) as% u8) % 3_u8) +% 1_u8) & 0x03_u8;
    \\                let v2_dirty: u8 = ((last_b & 0x0F_u8) << 2_u8) | dirty_bits;
    \\                let pos2: usize = if padded => enc_len -% 2_usize else enc_len -% 1_usize;
    \\                if pos2 < mut_b64.len() {
    \\                    mut_b64[pos2] = b64_alphabet_char(v2_dirty, url_safe);
    \\                }
    \\            }
    \\            let mut_view: &[u8] = &mut_b64;
    \\            let mutated_str: str = from_utf8(mut_view.get_range(0_usize, enc_len) orelse b"")
    \\                catch return false;
    \\            if Base64.decode_into(mutated_str, &mut b64_back, variant: var_mode, strict_canonical: true)
    \\                != .Err(.NonCanonicalPaddingBits) {
    \\                return false;
    \\            }
    \\            let perm_n: usize = Base64.decode_into(
    \\                mutated_str,
    \\                &mut b64_back,
    \\                variant: var_mode,
    \\                strict_canonical: false,
    \\            ) catch return false;
    \\            let b64_view2: &[u8] = &b64_back;
    \\            if perm_n != pay_len or (b64_view2.get_range(0_usize, pay_len) orelse b"") != src_slice {
    \\                return false;
    \\            }
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Fuzzes `512` `Path.join_beneath` `CWE-22` traversal, root, drive, ADS, NUL, and DOS-device inputs.
    \\fn is_fuzz_join_beneath_ok(rng: &mut u64, /): bool {
    \\    let seg_choices: [&[u8]; 16] = [
    \\        b"src",
    \\        b"mir",
    \\        b"sast.cx",
    \\        b".",
    \\        b"..",
    \\        b"/etc",
    \\        b"\\win",
    \\        b"C:drive",
    \\        b"\\\\srv\\sh",
    \\        b"CON.txt",
    \\        b"COM1",
    \\        b"COM\xC2\xB9.log",
    \\        b"stream:$DATA",
    \\        b"trail.",
    \\        b"trail ",
    \\        b"nul\x00byte",
    \\    ];
    \\    let jail_base = Path("sandbox/root");
    \\    let norm_jail: PathBuf = jail_base.normalize_lexical();
    \\
    \\    var iter = 0_usize;
    \\    while iter < 512_usize {
    \\        var raw_sub: [u8; 96] = [0_u8; 96];
    \\        var pos = 0_usize;
    \\        let parts: usize = ((next_rng(rng) as% usize) % 5_usize) + 1_usize;
    \\        var k = 0_usize;
    \\        while k < parts {
    \\            if k > 0_usize and pos < raw_sub.len() {
    \\                raw_sub[pos] = if (next_rng(rng) & 3_u64) == 0_u64 => b'\\' else b'/';
    \\                pos += 1_usize;
    \\            }
    \\            let pick: usize = (next_rng(rng) as% usize) % seg_choices.len();
    \\            pos = append_clamped(&mut raw_sub, pos, seg_choices.get_copy(pick) orelse b"a");
    \\            k += 1_usize;
    \\        }
    \\        let raw_sub_view: &[u8] = &raw_sub;
    \\        let untrusted = Path(raw_sub_view.get_range(0_usize, pos) orelse b"");
    \\        if jail_base.join_beneath(untrusted) is .Some(jailed) {
    \\            if not jailed.as_path().is_relative_to(norm_jail.as_path()) {
    \\                return false;
    \\            }
    \\            if jailed.as_path().has_dos_reserved_stem() {
    \\                return false;
    \\            }
    \\            var comps = jailed.as_path().components();
    \\            while comps.next() is .Some(comp_v) {
    \\                if comp_v == Component.ParentDir {
    \\                    return false;
    \\                }
    \\            }
    \\        }
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\/| Computes exact dynamic-programming `LCS` length for bounded slices `old_s` and `new_s` (`<= 24`).
    \\fn exact_dp_lcs_len(old_s: &[u8], new_s: &[u8], /): u32 {
    \\    var dp_prev: [u32; 25] = [0_u32; 25];
    \\    var dp_curr: [u32; 25] = [0_u32; 25];
    \\    let old_n: usize = old_s.len();
    \\    let new_n: usize = new_s.len();
    \\    if new_n >= 25_usize {
    \\        return 0_u32;
    \\    }
    \\    var i = 0_usize;
    \\    while i < old_n {
    \\        dp_curr[0] = 0_u32;
    \\        var j = 0_usize;
    \\        while j < new_n and j < 24_usize {
    \\            let old_b: u8 = old_s.get_copy(i) orelse 0_u8;
    \\            let new_b: u8 = new_s.get_copy(j) orelse 1_u8;
    \\            if old_b == new_b {
    \\                dp_curr[j +% 1_usize] = dp_prev[j] +% 1_u32;
    \\            } else {
    \\                let up_v: u32 = dp_prev[j +% 1_usize];
    \\                let left_v: u32 = dp_curr[j];
    \\                dp_curr[j +% 1_usize] = if up_v >= left_v => up_v else left_v;
    \\            }
    \\            j += 1_usize;
    \\        }
    \\        var copy_j = 0_usize;
    \\        while copy_j <= new_n and copy_j < 25_usize {
    \\            dp_prev[copy_j] = dp_curr[copy_j];
    \\            copy_j += 1_usize;
    \\        }
    \\        i += 1_usize;
    \\    }
    \\    let dp_view: &[u32] = &dp_prev;
    \\    return dp_view.get_copy(new_n) orelse 0_u32;
    \\}
    \\
    \\/| Replays `ops` over `old_s` and `new_s`, verifying exact reconstruction and returning total `.Equal` count.
    \\fn verify_and_sum_diff_equal(ops: &[DiffOp], old_s: &[u8], new_s: &[u8], /): u32? {
    \\    var recon: [u8; 32] = [0_u8; 32];
    \\    var recon_len = 0_usize;
    \\    var old_cur = 0_usize;
    \\    var new_cur = 0_usize;
    \\    var eq_sum = 0_u32;
    \\    var prev_kind = 255_u8;
    \\    for op_item in ops {
    \\        if op_item.len == 0_u32 {
    \\            return .None;
    \\        }
    \\        let kind_tag = op_item.kind as u8;
    \\        if kind_tag == prev_kind {
    \\            return .None;
    \\        }
    \\        prev_kind = kind_tag;
    \\        let run_n = op_item.len as usize;
    \\        match op_item.kind {
    \\            .Equal => {
    \\                if (op_item.old_idx as usize) != old_cur or (op_item.new_idx as usize) != new_cur {
    \\                    return .None;
    \\                }
    \\                if old_cur +% run_n > old_s.len() or new_cur +% run_n > new_s.len() {
    \\                    return .None;
    \\                }
    \\                var k = 0_usize;
    \\                while k < run_n {
    \\                    let ob: u8 = old_s.get_copy(old_cur +% k) orelse return .None;
    \\                    let nb: u8 = new_s.get_copy(new_cur +% k) orelse return .None;
    \\                    if ob != nb or recon_len >= recon.len() {
    \\                        return .None;
    \\                    }
    \\                    recon[recon_len] = ob;
    \\                    recon_len += 1_usize;
    \\                    k += 1_usize;
    \\                }
    \\                old_cur +%= run_n;
    \\                new_cur +%= run_n;
    \\                eq_sum +%= op_item.len;
    \\            },
    \\            .Delete => {
    \\                if (op_item.old_idx as usize) != old_cur or old_cur +% run_n > old_s.len() {
    \\                    return .None;
    \\                }
    \\                old_cur +%= run_n;
    \\            },
    \\            .Insert => {
    \\                if (op_item.new_idx as usize) != new_cur or new_cur +% run_n > new_s.len() {
    \\                    return .None;
    \\                }
    \\                var k = 0_usize;
    \\                while k < run_n {
    \\                    let nb: u8 = new_s.get_copy(new_cur +% k) orelse return .None;
    \\                    if recon_len >= recon.len() {
    \\                        return .None;
    \\                    }
    \\                    recon[recon_len] = nb;
    \\                    recon_len += 1_usize;
    \\                    k += 1_usize;
    \\                }
    \\                new_cur +%= run_n;
    \\            },
    \\        }
    \\    }
    \\    let recon_view: &[u8] = &recon;
    \\    if old_cur != old_s.len()
    \\        or new_cur != new_s.len()
    \\        or (recon_view.get_range(0_usize, recon_len) orelse b"") != new_s {
    \\        return .None;
    \\    }
    \\    return .Some(eq_sum);
    \\}
    \\
    \\/| Fuzzes `512` `diff_slices_in` & `unified_diff_in` token pairs against edit-replay and exact DP-LCS.
    \\fn is_fuzz_diff_ok(rng: &mut u64, /): bool {
    \\    let line_pool: [str; 6] = ["fn a() {", "    x();", "}", "", "fn b() {", "    y();"];
    \\    var iter = 0_usize;
    \\    while iter < 512_usize {
    \\        var arena = Arena.new();
    \\        var old_arr: [u8; 20] = [0_u8; 20];
    \\        var new_arr: [u8; 20] = [0_u8; 20];
    \\        let old_n: usize = (next_rng(rng) as% usize) % 21_usize;
    \\        let new_n: usize = (next_rng(rng) as% usize) % 21_usize;
    \\        var i = 0_usize;
    \\        while i < old_n and i < old_arr.len() {
    \\            old_arr[i] = b'A' +% ((next_rng(rng) as% u8) % 5_u8);
    \\            i += 1_usize;
    \\        }
    \\        var j = 0_usize;
    \\        while j < new_n and j < new_arr.len() {
    \\            new_arr[j] = b'A' +% ((next_rng(rng) as% u8) % 5_u8);
    \\            j += 1_usize;
    \\        }
    \\        let old_view: &[u8] = &old_arr;
    \\        let new_view: &[u8] = &new_arr;
    \\        let old_s: &[u8] = old_view.get_range(0_usize, old_n) orelse b"";
    \\        let new_s: &[u8] = new_view.get_range(0_usize, new_n) orelse b"";
    \\
    \\        let hist_ops = diff_slices_in(&mut arena, old_s, new_s, algorithm: DiffAlgorithm.Histogram);
    \\        if verify_and_sum_diff_equal(hist_ops, old_s, new_s) is .None {
    \\            arena.release();
    \\            return false;
    \\        }
    \\        let zero_d_ops = diff_slices_in(
    \\            &mut arena,
    \\            old_s,
    \\            new_s,
    \\            algorithm: DiffAlgorithm.Histogram,
    \\            max_myers_d: 0_u16,
    \\        );
    \\        if verify_and_sum_diff_equal(zero_d_ops, old_s, new_s) is .None {
    \\            arena.release();
    \\            return false;
    \\        }
    \\        let myers_ops = diff_slices_in(&mut arena, old_s, new_s, algorithm: DiffAlgorithm.MyersMinimal);
    \\        let myers_eq: u32 = verify_and_sum_diff_equal(myers_ops, old_s, new_s) orelse {
    \\            arena.release();
    \\            return false;
    \\        };
    \\        if myers_eq != exact_dp_lcs_len(old_s, new_s) {
    \\            arena.release();
    \\            return false;
    \\        }
    \\
    \\        // Exercise `unified_diff_in` Haggerty slider & unterminated-EOF handling every 4th iteration:
    \\        if (iter & 3_usize) == 0_usize {
    \\            var old_txt = String.with_capacity(64_usize);
    \\            var new_txt = String.with_capacity(64_usize);
    \\            var li = 0_usize;
    \\            while li < (old_n % 6_usize) {
    \\                let old_tok: u8 = old_view.get_copy(li) orelse b'A';
    \\                old_txt.push_str(line_pool.get_copy((old_tok -% b'A') as usize) orelse "");
    \\                if li + 1_usize < (old_n % 6_usize) or (old_n & 1_usize) == 0_usize {
    \\                    old_txt.push_char('\n');
    \\                }
    \\                li += 1_usize;
    \\            }
    \\            var nj = 0_usize;
    \\            while nj < (new_n % 6_usize) {
    \\                let new_tok: u8 = new_view.get_copy(nj) orelse b'A';
    \\                new_txt.push_str(line_pool.get_copy((new_tok -% b'A') as usize) orelse "");
    \\                if nj + 1_usize < (new_n % 6_usize) or (new_n & 1_usize) == 0_usize {
    \\                    new_txt.push_char('\n');
    \\                }
    \\                nj += 1_usize;
    \\            }
    \\            let diff_text: str = unified_diff_in(&mut arena, old_txt.as_str(), new_txt.as_str());
    \\            if old_txt.as_str() == new_txt.as_str() {
    \\                if not diff_text.is_empty() {
    \\                    arena.release();
    \\                    return false;
    \\                }
    \\            } else if not diff_text.contains("@@") {
    \\                arena.release();
    \\                return false;
    \\            }
    \\        }
    \\        arena.release();
    \\        iter += 1_usize;
    \\    }
    \\    return true;
    \\}
    \\
    \\// ---------------------------------------- MAIN -----------------------------------------
    \\pub fn main(): i32 {
    \\    var rng_state = 0x114F_5109_D09F_BEEF_u64;
    \\    if not is_fuzz_glob_monotonicity_ok(&mut rng_state) { return 1; }
    \\    if not is_fuzz_uri_and_percent_ok(&mut rng_state) { return 2; }
    \\    if not is_fuzz_encoding_ok(&mut rng_state) { return 3; }
    \\    if not is_fuzz_join_beneath_ok(&mut rng_state) { return 4; }
    \\    if not is_fuzz_diff_ok(&mut rng_state) { return 5; }
    \\    return 0;
    \\}
    ++ "\n";

// -------------------------------------- INTERNALS --------------------------------------

/// Normalizes CRLF line endings in `raw_bytes` to LF so `CompilerDb` inputs stay OS-agnostic.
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

/// Mounts all canonical `STD_CORE_CANONICAL_MODULES` (`core/` + `stdlib/cx/`) into `db`.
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

/// Advances a deterministic SplitMix64 PRNG state in Zig.
fn nextSplitMix64(state: *u64) u64 {
    state.* +%= 0x9E37_79B9_7F4A_7C15;
    var mixed = state.*;
    mixed = (mixed ^ (mixed >> 30)) *% 0xBF58_476D_1CE4_E5B9;
    mixed = (mixed ^ (mixed >> 27)) *% 0x94D0_49BB_1331_11EB;
    return mixed ^ (mixed >> 31);
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_phase114f_fuzz_std09_four_tier_glob_monotonicity_uri_encoding_join_beneath_and_diff" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    db.setComptimeStepLimit(250_000_000);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountStdCoreIntoDb(allocator, io, &db, &vfs_map);
    const app_fid = FileId.fromInt(200);
    try db.setFilePackageId(app_fid, .root);
    try db.setFilePath(app_fid, "src/fuzz_std09.cx");
    _ = try db.setInput(app_fid, FUZZ_STD09_SRC, .low);
    try db.registerPackageRootFile(.root, app_fid);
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
                "[phase114f_std09_fuzz] fid={d} {d}..{d} {s}: {s}\n",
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
        std.debug.print("[phase114f_std09_fuzz] 4-tier divergence:\n{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 0), report.outcomes[0].exit_code);
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);
}

test "test_phase114f_fuzz_quickfix_e0405_and_e0420_transactional_patch_invariants" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    _ = try mountStdCoreIntoDb(allocator, io, &db, &vfs_map);

    const import_headers = [_][]const u8{
        "use cx/path.{Path, PathBuf};\n",
        "use cx/path & .PathBuf;\n",
        "use cx/path.PathBuf;\n",
    };
    const expected_qualifiers = [_][]const u8{
        "Path(",
        "path.Path(",
        "cx.path.Path(",
    };
    const field_names = [_][]const u8{ "name", "target_path", "artifact_out", "sub_entry" };
    const holder_names = [_][]const u8{ "item", "entry_box", "record_val", "holder_inst" };

    var rng: u64 = 0x5109_F022_CAFE_114F;
    const app_fid = FileId.fromInt(210);
    try db.setFilePackageId(app_fid, .root);
    try db.setFilePath(app_fid, "src/fuzz_patch.cx");

    var iter: usize = 0;
    while (iter < 24) : (iter += 1) {
        const mode_idx = @as(usize, @intCast(nextSplitMix64(&rng) % import_headers.len));
        const fld_name = field_names[@as(usize, @intCast(nextSplitMix64(&rng) % field_names.len))];
        const hld_name = holder_names[@as(usize, @intCast(nextSplitMix64(&rng) % holder_names.len))];
        const pad_spaces = "    "[0..@as(usize, @intCast(nextSplitMix64(&rng) % 4))];

        const broken_src = try std.fmt.allocPrint(
            allocator,
            \\/# Randomized `E0405` + `E0420` Transactional Quick-Fix Fuzz Probe
            \\/#
            \\/# Verifies non-overlapping byte edits converge cleanly to `0` errors and `0` warnings.
            \\
            \\{s}
            \\// ---------------------------------------- TYPES ----------------------------------------
            \\/| Randomized field holder.
            \\pub struct FuzzBox {{
            \\    /| Owned path buffer field.
            \\    pub {s}: PathBuf,
            \\}}
            \\
            \\// -------------------------------------- INTERNALS --------------------------------------
            \\/| Consumes an owned `PathBuf`.
            \\fn sink_buf(target: own PathBuf, /): usize => target.len();
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Triggers both `E0405` (`str / str`) and `E0420` (`{s}.{s}`) in one body.
            \\pub fn run_probe(): usize {{
            \\    let joined ={s} "alpha" / "beta.cx";
            \\    let {s} = FuzzBox {{ {s}: joined }};
            \\    return sink_buf({s}{s}.{s});
            \\}}
        ++ "\n",
            .{
                import_headers[mode_idx],
                fld_name,
                hld_name,
                fld_name,
                pad_spaces,
                hld_name,
                fld_name,
                pad_spaces,
                hld_name,
                fld_name,
            },
        );
        defer allocator.free(broken_src);

        _ = try db.setInput(app_fid, broken_src, .low);
        try db.discoverAndMountReachableUseGraph(&.{app_fid}, .{ .io = null, .vfs_map = &vfs_map });

        const broken_sink = try db.projectFileDiagnostics(app_fid);
        var fixes_list: std.ArrayListUnmanaged(corex.SuggestedFix) = .empty;
        defer fixes_list.deinit(allocator);

        var saw_e0405 = false;
        var saw_e0420 = false;
        for (broken_sink.asSlice()) |diag_item| {
            const is_target_err = diag_item.code == DiagnosticCode.e0405_distinct_type_mixing or
                diag_item.code == DiagnosticCode.e0420_missing_call_site_own;
            if (diag_item.code == DiagnosticCode.e0405_distinct_type_mixing) saw_e0405 = true;
            if (diag_item.code == DiagnosticCode.e0420_missing_call_site_own) saw_e0420 = true;
            if (is_target_err) {
                for (diag_item.suggestions) |sug| {
                    if (sug.applicability == .machine_applicable) {
                        try fixes_list.append(allocator, sug);
                    }
                }
            }
        }
        try std.testing.expect(saw_e0405 and saw_e0420);

        const patched = try TransactionalPatcher.apply(
            allocator,
            broken_src,
            app_fid,
            fixes_list.items,
            &db.interner,
        );
        defer allocator.free(patched.patched_source);
        try std.testing.expectEqual(@as(u32, 2), patched.applied_count);
        try std.testing.expect(std.mem.indexOf(u8, patched.patched_source, expected_qualifiers[mode_idx]) != null);

        const expected_own_expr = try std.fmt.allocPrint(allocator, "own {s}.{s}", .{ hld_name, fld_name });
        defer allocator.free(expected_own_expr);
        try std.testing.expect(std.mem.indexOf(u8, patched.patched_source, expected_own_expr) != null);

        _ = try db.setInput(app_fid, patched.patched_source, .low);
        try db.discoverAndMountReachableUseGraph(&.{app_fid}, .{ .io = null, .vfs_map = &vfs_map });
        const clean_sink = try db.projectFileDiagnostics(app_fid);
        if (clean_sink.countDiagnostics() != 0) {
            for (clean_sink.asSlice()) |unexpected| {
                std.debug.print(
                    "[fuzz_patch iter={d}] unexpected {s}: {s}\npatched:\n{s}\n",
                    .{ iter, @tagName(unexpected.code), unexpected.message, patched.patched_source },
                );
            }
        }
        try std.testing.expectEqual(@as(u32, 0), clean_sink.error_count);
        try std.testing.expectEqual(@as(usize, 0), clean_sink.countDiagnostics());
    }
}
