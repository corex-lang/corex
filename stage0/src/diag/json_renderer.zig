//! Zero-ANSI Streaming NDJSON v1, Batch JSON & OASIS SARIF 2.1.0 Diagnostic Serializer
//!
//! Implements the token-minimal `ADR-28A` (`DR-28` Section 2.1) machine-readable wire protocol for
//! `corex check`, `corex build`, `corex test`, and `corex upgrade`, alongside OASIS `SARIF 2.1.0`
//! CI code-scanning serialization and framed `cx.test` (`\x1ECX_TEST_EVT:…\x1F`) IPC decoding.
//!
//! Emits zero ANSI escape codes and zero duplicated source-line arrays, normalizes all paths to
//! workspace-relative forward-slash POSIX strings, and resolves 4-integer `[sb, eb, ln, col]` spans
//! lazily in $O(\log L)$ time via `VfsSourceMap.getLineIndex`.

const std = @import("std");
const mem = @import("../mem_foundation.zig");
const vfs = @import("../vfs_sourcemap.zig");
const diag = @import("diagnostic.zig");

const FileId = mem.FileId;
const Span = mem.Span;
const StringInterner = mem.StringInterner;
const VfsSourceMap = vfs.VfsSourceMap;
const Diagnostic = diag.Diagnostic;
const DiagnosticCode = diag.DiagnosticCode;
const DiagnosticSink = diag.DiagnosticSink;
const DiagnosticWitness = diag.DiagnosticWitness;
const FixApplicability = diag.FixApplicability;
const LabeledSpan = diag.LabeledSpan;
const SuggestedFix = diag.SuggestedFix;
const TextEdit = diag.TextEdit;
const WitnessHop = diag.WitnessHop;

// ---------------------------------------- TYPES ----------------------------------------

/// Hybrid 4-integer span tuple `[start_byte_0b, end_byte_0b, start_line_1b, start_col_1b_utf8]` (`ADR-28A`).
pub const Span4 = struct {
    /// Zero-based inclusive UTF-8 start byte offset.
    start_byte: u32 = 0,
    /// Zero-based exclusive UTF-8 end byte offset.
    end_byte: u32 = 0,
    /// One-based starting line number (`>= 1`).
    line_1b: u32 = 1,
    /// One-based starting UTF-8 codepoint column (`>= 1`).
    col_1b_utf8: u32 = 1,

    /// Default fallback `Span4` (`[0, 0, 1, 1]`) used when a diagnostic has no mounted source file.
    pub const ZERO: Span4 = .{
        .start_byte = 0,
        .end_byte = 0,
        .line_1b = 1,
        .col_1b_utf8 = 1,
    };

    /// Serializes this `Span4` as a compact JSON 4-integer array `[sb,eb,ln,col]`.
    pub fn writeJson(self: Span4, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        try writer.print("[{d},{d},{d},{d}]", .{
            self.start_byte,
            self.end_byte,
            @max(self.line_1b, 1),
            @max(self.col_1b_utf8, 1),
        });
    }
};

/// Pre-fix source buffer and `LineIndex` override for resolving `"fixed": true` audit diagnostic spans.
pub const SourceOverride = struct {
    /// Target `FileId` overridden during `Span4` resolution.
    file_id: FileId,
    /// Pre-fix UTF-8 source buffer for `file_id`.
    source: []const u8,
    /// Precomputed `LineIndex` over `source`.
    line_index: vfs.LineIndex,
};

/// Resolved start and end coordinates used for OASIS `SARIF 2.1.0` `region` objects.
pub const SarifRegion = struct {
    /// Zero-based inclusive UTF-8 start byte offset.
    byte_offset: u32,
    /// UTF-8 byte length (`end_byte -| start_byte`).
    byte_length: u32,
    /// One-based starting line number.
    start_line: u32,
    /// One-based starting UTF-8 column.
    start_col: u32,
    /// One-based ending line number.
    end_line: u32,
    /// One-based ending UTF-8 column.
    end_col: u32,
};

/// Streaming NDJSON v1 `StreamHeader` (`"k": "hdr"`) and batch JSON envelope header metadata.
pub const StreamHeader = struct {
    /// Canonical subcommand identifier (`"check"`, `"build"`, `"test"`, or `"upgrade"`).
    cmd: []const u8,
    /// Optional workspace or standalone package name.
    pkg: ?[]const u8 = null,
    /// Optional 64-bit simulation or fuzz PRNG seed formatted as `"0x{X:0>16}"`.
    seed: ?u64 = null,
};

/// Streaming NDJSON v1 `ArtifactOrUpgradeEvent` (`"k": "artifact"`) for `corex build`.
pub const ArtifactEvent = struct {
    /// Output binary or library artifact path.
    file: []const u8,
    /// Optional compilation target triple (e.g., `"x86_64-linux-musl"`).
    target: ?[]const u8 = null,
};

/// Streaming NDJSON v1 `ArtifactOrUpgradeEvent` (`"k": "upgraded"`) for `corex upgrade`.
pub const UpgradeEvent = struct {
    /// Upgraded `.cx` source file path.
    file: []const u8,
    /// Applied `UR-*` migration rule identifiers.
    rules: []const []const u8 = &.{},
    /// Number of byte edits applied to `file` (`>= 1`).
    edits_applied: u32,
};

/// Execution mode discriminator for `TestFailureEvent` (`ADR-28A` §2.1).
pub const TestExecMode = enum(u8) {
    /// Standard host unit test execution (`"unit"`).
    unit = 0,
    /// Deterministic virtual-reactor simulation (`"sim"`).
    sim = 1,
    /// Four-tier differential backend oracle (`"diff_backends"`).
    diff_backends = 2,

    /// Parses a wire `"mode"` string into `TestExecMode`, defaulting to `.unit` when unknown.
    pub fn parseOrUnit(raw_mode: []const u8) TestExecMode {
        if (std.mem.eql(u8, raw_mode, "sim")) return .sim;
        if (std.mem.eql(u8, raw_mode, "diff_backends")) return .diff_backends;
        return .unit;
    }

    /// Returns the canonical wire string for this `TestExecMode`.
    pub fn asStr(self: TestExecMode) []const u8 {
        return switch (self) {
            .unit => "unit",
            .sim => "sim",
            .diff_backends => "diff_backends",
        };
    }
};

/// Structured assertion comparison payload attached to `TestFailureEvent.diff`.
pub const TestDiffPayload = struct {
    /// Comparison or assertion operator (`"=="`, `"!="`, `"approx_eq"`, `"matches"`, `"snapshot"`).
    op: []const u8,
    /// Optional left-hand source expression label.
    lhs: ?[]const u8 = null,
    /// Optional right-hand source expression label.
    rhs: ?[]const u8 = null,
    /// Formatted actual runtime value.
    actual: []const u8,
    /// Formatted expected value or pattern.
    expect: []const u8,
};

/// Streaming NDJSON v1 `TestFailureEvent` (`"k": "test_fail"`) for `corex test`.
pub const TestFailureEvent = struct {
    /// Qualified test item name.
    test_name: []const u8,
    /// Active test runner mode (`unit`, `sim`, or `diff_backends`).
    mode: TestExecMode = .unit,
    /// Optional 64-bit simulation seed (`"0x{X:0>16}"`).
    seed: ?u64 = null,
    /// Optional virtual monotonic elapsed time in nanoseconds (`--sim`).
    sim_time_ns: ?u64 = null,
    /// Workspace-relative POSIX source file path.
    file: []const u8,
    /// 4-integer `[start_byte, end_byte, line_1b, col_1b]` failure span.
    span: Span4,
    /// Optional human-readable failure message.
    msg: ?[]const u8 = null,
    /// Optional structured assertion diff payload.
    diff: ?TestDiffPayload = null,
    /// Deterministic CLI replay command string.
    replay: []const u8,
};

/// Streaming NDJSON v1 `FuzzFailureEvent` (`"k": "fuzz_fail"`) for `corex test --fuzz` and property tests.
pub const FuzzFailureEvent = struct {
    /// Qualified fuzz or property test item name.
    test_name: []const u8,
    /// Number of candidate runs executed before failure (`>= 1`).
    runs: u64 = 1,
    /// Minimized byte count or shrink step count (`>= 0`).
    shrunk: u64 = 0,
    /// 64-bit PRNG seed formatted as `"0x{X:0>16}"`.
    seed: u64 = 0,
    /// Workspace-relative POSIX source file path.
    file: []const u8,
    /// 4-integer `[start_byte, end_byte, line_1b, col_1b]` failure span.
    span: Span4,
    /// Lowercase hexadecimal counterexample bytes (`^[0-9a-f]*$`).
    input_hex: []const u8,
    /// Optional valid UTF-8 rendering of `input_hex`.
    input_str: ?[]const u8 = null,
    /// Optional failure reason or assertion message.
    msg: ?[]const u8 = null,
    /// Deterministic CLI replay command (`corex test --fuzz-input <hex> --filter <test>`).
    replay: []const u8,
};

/// Tagged union of non-header, non-summary NDJSON v1 events for batch `--format=json` envelopes.
pub const StreamEvent = union(enum) {
    /// Compiler or linter diagnostic event (`"k": "diag"`).
    diagnostic: Diagnostic,
    /// Compiled output artifact event (`"k": "artifact"`).
    artifact: ArtifactEvent,
    /// Upgraded `.cx` file event (`"k": "upgraded"`).
    upgraded: UpgradeEvent,
    /// Unit, simulation, or differential-oracle test failure event (`"k": "test_fail"`).
    test_fail: TestFailureEvent,
    /// Graybox fuzzing or `@derive(Arbitrary)` property test failure event (`"k": "fuzz_fail"`).
    fuzz_fail: FuzzFailureEvent,
    /// Pre-serialized single-object JSON event slice (without trailing newline).
    raw_json_object: []const u8,
};

/// Streaming NDJSON v1 `StreamSummary` (`"k": "sum"`) and batch JSON `"sum"` footer record.
pub const StreamSummary = struct {
    /// Overall command exit success (`true` when `errors == 0` and `(failed orelse 0) == 0`).
    ok: bool,
    /// Count of unfixed error diagnostics emitted.
    errors: u32 = 0,
    /// Count of unfixed warning diagnostics emitted.
    warnings: u32 = 0,
    /// Count of fixes applied during `--fix`, `--fix-unsafe`, or `upgrade`.
    fixed: u32 = 0,
    /// Optional count of passed test items (`corex test`).
    passed: ?u32 = null,
    /// Optional count of failed test items (`corex test`).
    failed: ?u32 = null,
    /// Count of excess error diagnostics suppressed by `--max-errors`.
    truncated: u32 = 0,
    /// Elapsed wall-clock execution duration in nanoseconds (serialized as `ms` rounded to `0.1 ms`).
    elapsed_ns: u64 = 0,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Stack buffer capacity used when normalizing workspace-relative POSIX file paths.
pub const MAX_NORM_PATH_BYTES: usize = 1024;

/// Maximum byte length accepted for a single framed `cx.test` IPC event (`64 KiB`, `AGENTS.md` §2).
pub const MAX_CX_TEST_IPC_FRAME_BYTES: usize = 65_536;

/// Record-separator prefix framing structured `cx.test` NDJSON events on child `stderr`.
pub const CX_TEST_IPC_PREFIX: []const u8 = "\x1ECX_TEST_EVT:";

/// Unit-separator suffix closing structured `cx.test` NDJSON events on child `stderr`.
pub const CX_TEST_IPC_SUFFIX_BYTE: u8 = 0x1F;

/// OASIS `SARIF 2.1.0` errata-01 canonical JSON Schema URI.
pub const SARIF_2_1_0_SCHEMA_URI: []const u8 =
    "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json";

/// Lowercase hexadecimal digit lookup table for `\u00xx` control-byte escaping.
const LOWER_HEX_DIGITS = "0123456789abcdef";

// -------------------------------------- INTERNALS --------------------------------------

/// Returns `true` when `ch_byte` is a `/` or `\` path separator.
inline fn isPathSlash(ch_byte: u8) bool {
    return ch_byte == '/' or ch_byte == '\\';
}

/// Returns `true` when `path` begins with an ASCII `<Alpha>:` Windows drive prefix.
inline fn hasDriveLetterPrefix(path: []const u8) bool {
    return path.len >= 2 and std.ascii.isAlphabetic(path[0]) and path[1] == ':';
}

/// Returns the exclusive end index of `//server/share` when `norm_path` starts with a UNC authority (`null` otherwise).
fn findUncAuthorityEnd(norm_path: []const u8) ?usize {
    if (norm_path.len < 5 or norm_path[0] != '/' or norm_path[1] != '/' or norm_path[2] == '/') {
        return null;
    }
    const slash1_rel = std.mem.indexOfScalar(u8, norm_path[2..], '/') orelse return null;
    if (slash1_rel == 0) return null;
    const share_start = 2 + slash1_rel + 1;
    if (share_start >= norm_path.len or norm_path[share_start] == '/') return null;
    if (std.mem.indexOfScalar(u8, norm_path[share_start..], '/')) |slash2_rel| {
        return share_start + slash2_rel;
    }
    return norm_path.len;
}

/// Returns the byte length (`1..3`) of the Unicode Standard §3.9 D93b maximal ill-formed UTF-8 subpart at `tail[0]`.
fn utf8MaximalIllFormedSubpartLen(tail: []const u8) usize {
    if (tail.len <= 1) return tail.len;
    const lead_byte = tail[0];
    const second_byte = tail[1];
    switch (lead_byte) {
        0xE0 => return if (second_byte >= 0xA0 and second_byte <= 0xBF) 2 else 1,
        0xE1...0xEC, 0xEE...0xEF => return if (second_byte >= 0x80 and second_byte <= 0xBF) 2 else 1,
        0xED => return if (second_byte >= 0x80 and second_byte <= 0x9F) 2 else 1,
        0xF0 => {
            if (second_byte < 0x90 or second_byte > 0xBF) return 1;
            return if (tail.len >= 3 and tail[2] >= 0x80 and tail[2] <= 0xBF) 3 else 2;
        },
        0xF1...0xF3 => {
            if (second_byte < 0x80 or second_byte > 0xBF) return 1;
            return if (tail.len >= 3 and tail[2] >= 0x80 and tail[2] <= 0xBF) 3 else 2;
        },
        0xF4 => {
            if (second_byte < 0x80 or second_byte > 0x8F) return 1;
            return if (tail.len >= 3 and tail[2] >= 0x80 and tail[2] <= 0xBF) 3 else 2;
        },
        else => return 1,
    }
}

/// Strips Windows `\\?\UNC\` / `\\?\<Drive>:` verbatim prefixes and normalizes `\` to `/` into `scratch_buf`.
fn normalizeVerbatimAndSlashes(raw_input: []const u8, scratch_buf: *[MAX_NORM_PATH_BYTES]u8) []const u8 {
    const trimmed = std.mem.trim(u8, raw_input, " \t\r\n");
    if (trimmed.len == 0) return "";

    var src_tail = trimmed;
    var write_idx: usize = 0;

    if (trimmed.len >= 8 and isPathSlash(trimmed[0]) and isPathSlash(trimmed[1]) and
        trimmed[2] == '?' and isPathSlash(trimmed[3]) and
        std.ascii.eqlIgnoreCase(trimmed[4..7], "UNC") and isPathSlash(trimmed[7]))
    {
        scratch_buf[0] = '/';
        scratch_buf[1] = '/';
        write_idx = 2;
        var rest_start: usize = 8;
        while (rest_start < trimmed.len and isPathSlash(trimmed[rest_start])) : (rest_start += 1) {}
        src_tail = trimmed[rest_start..];
    } else if (trimmed.len >= 6 and isPathSlash(trimmed[0]) and isPathSlash(trimmed[1]) and
        trimmed[2] == '?' and isPathSlash(trimmed[3]) and
        std.ascii.isAlphabetic(trimmed[4]) and trimmed[5] == ':')
    {
        src_tail = trimmed[4..];
    }

    var copy_len = @min(src_tail.len, MAX_NORM_PATH_BYTES - write_idx);
    if (copy_len < src_tail.len and copy_len > 0) {
        var lead_pos = copy_len;
        var stepped: usize = 0;
        while (lead_pos > 0 and stepped < 3 and (src_tail[lead_pos - 1] & 0xC0) == 0x80) : (stepped += 1) {
            lead_pos -= 1;
        }
        if (lead_pos > 0 and src_tail[lead_pos - 1] >= 0x80) {
            const lead_idx = lead_pos - 1;
            const expected_len = std.unicode.utf8ByteSequenceLength(src_tail[lead_idx]) catch 0;
            if (expected_len > 1 and lead_idx + expected_len > copy_len) {
                copy_len = lead_idx;
            }
        }
    }
    for (src_tail[0..copy_len], 0..) |ch_byte, idx| {
        scratch_buf[write_idx + idx] = if (ch_byte == '\\') '/' else ch_byte;
    }
    return scratch_buf[0 .. write_idx + copy_len];
}

/// Returns `true` when `norm_path` begins with `norm_ws` (honoring Windows `<Drive>:` and `//server/share` case rules).
fn hasNormalizedWorkspacePrefix(norm_path: []const u8, norm_ws: []const u8) bool {
    if (norm_ws.len == 0 or norm_path.len < norm_ws.len) return false;
    if (hasDriveLetterPrefix(norm_path) and hasDriveLetterPrefix(norm_ws)) {
        if (std.ascii.toLower(norm_path[0]) != std.ascii.toLower(norm_ws[0])) return false;
        return std.ascii.eqlIgnoreCase(norm_path[1..norm_ws.len], norm_ws[1..]);
    }
    if (findUncAuthorityEnd(norm_ws)) |ws_auth_end| {
        const path_auth_end = findUncAuthorityEnd(norm_path) orelse return false;
        if (path_auth_end != ws_auth_end) return false;
        if (!std.ascii.eqlIgnoreCase(norm_path[0..ws_auth_end], norm_ws[0..ws_auth_end])) return false;
        return std.ascii.eqlIgnoreCase(norm_path[ws_auth_end..norm_ws.len], norm_ws[ws_auth_end..]);
    }
    return std.mem.eql(u8, norm_path[0..norm_ws.len], norm_ws);
}

/// Compares two normalized POSIX paths for equality (case-insensitive only on `<Drive>:` and UNC `//server/share`).
fn areNormalizedPathsEquivalent(path_a: []const u8, path_b: []const u8) bool {
    if (path_a.len != path_b.len) return false;
    return hasNormalizedWorkspacePrefix(path_a, path_b);
}

/// Clamps `span` to `[0 .. source.len]` and resolves its 1-based start line and UTF-8 column via `line_index`.
fn resolveSpan4FromSource(source: []const u8, line_index: *const vfs.LineIndex, span: Span) Span4 {
    const src_len_u32: u32 = @intCast(@min(source.len, std.math.maxInt(u32)));
    const clamped_start: u32 = @min(span.start_byte, src_len_u32);
    const clamped_end: u32 = @max(clamped_start, @min(span.end_byte, src_len_u32));
    const start_loc = line_index.resolveLineCol(source, clamped_start);
    return .{
        .start_byte = clamped_start,
        .end_byte = clamped_end,
        .line_1b = start_loc.line,
        .col_1b_utf8 = start_loc.col_utf8,
    };
}

/// Maps `FixApplicability` to its compact `ADR-28A` `"app"` enum string (`"auto"`, `"unsafe"`, `"placeholder"`).
fn mapApplicabilityWireStr(applicability: FixApplicability) []const u8 {
    return switch (applicability) {
        .machine_applicable => "auto",
        .has_placeholders => "placeholder",
        .maybe_incorrect, .unspecified => "unsafe",
    };
}

/// Writes `"<code_str>"` for non-lint codes or `"<code_str>/<slug>"` for active built-in lint rules.
fn writeBijectiveDiagCodeJson(writer: *std.Io.Writer, code: DiagnosticCode) std.Io.Writer.Error!void {
    try writer.writeByte('"');
    try writer.writeAll(code.asCodeStr());
    if (code.asLintRuleId()) |rule_id| {
        try writer.writeByte('/');
        try writer.writeAll(rule_id.asSlug());
    }
    try writer.writeByte('"');
}

/// Strips leading `"help: "` or `"note: "` prefixes and surrounding whitespace from `raw_note`.
fn stripNoteOrHelpPrefix(raw_note: []const u8) []const u8 {
    const trimmed = std.mem.trim(u8, raw_note, " \t\r\n");
    if (std.mem.startsWith(u8, trimmed, "help: ")) {
        return std.mem.trim(u8, trimmed["help: ".len..], " \t\r\n");
    } else if (std.mem.startsWith(u8, trimmed, "note: ")) {
        return std.mem.trim(u8, trimmed["note: ".len..], " \t\r\n");
    }
    return trimmed;
}

/// Extracts the first actionable `"help"` string from `diag_item.notes` or text-only `diag_item.suggestions`.
fn extractActionableHelpText(diag_item: Diagnostic) ?[]const u8 {
    const has_structured_witness = diag_item.witness != null;
    for (diag_item.notes) |note_text| {
        var candidate = note_text;
        if (has_structured_witness) {
            if (std.mem.indexOf(u8, note_text, "\nhelp: ")) |nl_help_pos| {
                candidate = note_text[nl_help_pos + "\nhelp: ".len ..];
            } else if (std.mem.startsWith(u8, note_text, "call witness: ") or
                std.mem.startsWith(u8, note_text, "shortest capability witness chain: "))
            {
                continue;
            }
        }
        const stripped = stripNoteOrHelpPrefix(candidate);
        if (stripped.len > 0) return stripped;
    }
    for (diag_item.suggestions) |fix_item| {
        if (fix_item.edits.len == 0 and fix_item.message.len > 0) {
            const stripped = stripNoteOrHelpPrefix(fix_item.message);
            if (stripped.len > 0) return stripped;
        }
    }
    return null;
}

/// Returns `true` if `label_item` has empty label text and duplicates `primary_span`.
inline fn isRedundantEmptyPrimaryLabel(label_item: LabeledSpan, primary_span: Span) bool {
    return label_item.label.len == 0 and
        label_item.span.file_id == primary_span.file_id and
        label_item.span.start_byte == primary_span.start_byte and
        label_item.span.end_byte == primary_span.end_byte;
}

/// Formats a 64-bit seed as an uppercase 16-hex-digit JSON string `"0x0123456789ABCDEF"`.
fn writeSeedHexJson(writer: *std.Io.Writer, seed_val: u64) std.Io.Writer.Error!void {
    try writer.print("\"0x{X:0>16}\"", .{seed_val});
}

/// Parses an `"0x…"` hexadecimal `u64` string from a `cx.test` IPC frame (`null` if malformed).
fn parseHexSeedOpt(raw_seed: []const u8) ?u64 {
    const trimmed = std.mem.trim(u8, raw_seed, " \t\r\n");
    const hex_digits = if (std.mem.startsWith(u8, trimmed, "0x") or std.mem.startsWith(u8, trimmed, "0X"))
        trimmed[2..]
    else
        trimmed;
    if (hex_digits.len == 0 or hex_digits.len > 16) return null;
    return std.fmt.parseUnsigned(u64, hex_digits, 16) catch null;
}

/// Writes the shared fields of `StreamSummary` (with or without `"k":"sum"`).
fn writeSummaryFieldsJson(
    writer: *std.Io.Writer,
    summary: StreamSummary,
    include_kind_tag: bool,
) std.Io.Writer.Error!void {
    try writer.writeByte('{');
    if (include_kind_tag) {
        try writer.writeAll("\"k\":\"sum\",");
    }
    const tenths_ms: u64 = (summary.elapsed_ns + 50_000) / 100_000;
    try writer.print(
        "\"ok\":{s},\"errors\":{d},\"warnings\":{d},\"fixed\":{d}",
        .{
            if (summary.ok) "true" else "false",
            summary.errors,
            summary.warnings,
            summary.fixed,
        },
    );
    if (summary.passed) |passed_count| {
        try writer.print(",\"passed\":{d}", .{passed_count});
    }
    if (summary.failed) |failed_count| {
        try writer.print(",\"failed\":{d}", .{failed_count});
    }
    try writer.print(
        ",\"truncated\":{d},\"ms\":{d}.{d}}}",
        .{ summary.truncated, tenths_ms / 10, tenths_ms % 10 },
    );
}

/// Writes a `SARIF 2.1.0` `region` JSON object into `writer`.
fn writeSarifRegionJson(writer: *std.Io.Writer, region: SarifRegion) std.Io.Writer.Error!void {
    try writer.print(
        "{{\"startLine\":{d},\"startColumn\":{d},\"endLine\":{d},\"endColumn\":{d},\"byteOffset\":{d},\"byteLength\":{d}}}",
        .{
            @max(region.start_line, 1),
            @max(region.start_col, 1),
            @max(region.end_line, @max(region.start_line, 1)),
            @max(region.end_col, 1),
            region.byte_offset,
            region.byte_length,
        },
    );
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Writes `raw_text` as an RFC 8259 UTF-8 double-quoted JSON string, escaping control bytes and replacing invalid UTF-8 with `U+FFFD`.
pub fn writeJsonString(writer: *std.Io.Writer, raw_text: []const u8) std.Io.Writer.Error!void {
    try writer.writeByte('"');
    var chunk_start: usize = 0;
    var i: usize = 0;
    while (i < raw_text.len) {
        const byte_val = raw_text[i];
        if (byte_val >= 0x80) {
            if (std.unicode.utf8ByteSequenceLength(byte_val)) |seq_len| {
                if (i + seq_len <= raw_text.len and
                    (std.unicode.utf8Decode(raw_text[i .. i + seq_len]) catch null) != null)
                {
                    i += seq_len;
                    continue;
                }
            } else |_| {}
            if (i > chunk_start) {
                try writer.writeAll(raw_text[chunk_start..i]);
            }
            try writer.writeAll("\xEF\xBF\xBD");
            i += utf8MaximalIllFormedSubpartLen(raw_text[i..]);
            chunk_start = i;
            continue;
        }
        const escape_seq: ?[]const u8 = switch (byte_val) {
            '"' => "\\\"",
            '\\' => "\\\\",
            0x08 => "\\b",
            0x0C => "\\f",
            '\n' => "\\n",
            '\r' => "\\r",
            '\t' => "\\t",
            0x00...0x07, 0x0B, 0x0E...0x1F => null,
            else => {
                i += 1;
                continue;
            },
        };
        if (i > chunk_start) {
            try writer.writeAll(raw_text[chunk_start..i]);
        }
        if (escape_seq) |short_esc| {
            try writer.writeAll(short_esc);
        } else {
            const unicode_esc = [6]u8{
                '\\',
                'u',
                '0',
                '0',
                LOWER_HEX_DIGITS[byte_val >> 4],
                LOWER_HEX_DIGITS[byte_val & 0x0F],
            };
            try writer.writeAll(&unicode_esc);
        }
        i += 1;
        chunk_start = i;
    }
    if (chunk_start < raw_text.len) {
        try writer.writeAll(raw_text[chunk_start..]);
    }
    try writer.writeByte('"');
}

/// Normalizes `raw_path` to a workspace-relative forward-slash POSIX path (`"<cli>"` when empty).
pub fn normalizePosixRelPath(
    raw_path: []const u8,
    workspace_root: ?[]const u8,
    out_buf: *[MAX_NORM_PATH_BYTES]u8,
) []const u8 {
    const norm_raw = normalizeVerbatimAndSlashes(raw_path, out_buf);
    if (norm_raw.len == 0) return "<cli>";

    var start_offset: usize = 0;
    if (workspace_root) |ws_raw| {
        var ws_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        var norm_ws = normalizeVerbatimAndSlashes(ws_raw, &ws_buf);
        while (norm_ws.len > 1 and norm_ws[norm_ws.len - 1] == '/') {
            if (norm_ws.len == 2 and norm_ws[0] == '/') break;
            norm_ws = norm_ws[0 .. norm_ws.len - 1];
        }
        if (norm_ws.len == 1 and norm_ws[0] == '/') {
            if (norm_raw.len >= 1 and norm_raw[0] == '/' and (norm_raw.len == 1 or norm_raw[1] != '/')) {
                start_offset = 1;
                while (start_offset < norm_raw.len and norm_raw[start_offset] == '/') : (start_offset += 1) {}
            }
        } else if (norm_ws.len > 0 and hasNormalizedWorkspacePrefix(norm_raw, norm_ws)) {
            if (norm_raw.len == norm_ws.len) {
                start_offset = norm_raw.len;
            } else if (norm_raw[norm_ws.len] == '/') {
                start_offset = norm_ws.len + 1;
                while (start_offset < norm_raw.len and norm_raw[start_offset] == '/') : (start_offset += 1) {}
            }
        }
    }

    var normalized = norm_raw[start_offset..];
    while (std.mem.startsWith(u8, normalized, "./")) {
        normalized = normalized[2..];
    }
    if (normalized.len == 0) return "<cli>";
    return normalized;
}

/// Resolves `span` lazily into a 4-integer `[start_byte, end_byte, line_1b, col_1b_utf8]` tuple (`[0, 0, 1, 1]` if file absent).
pub fn resolveSpan4(source_map_opt: ?*VfsSourceMap, span: Span) Span4 {
    if (span.file_id.isNone()) return Span4.ZERO;
    const source_map = source_map_opt orelse return Span4.ZERO;
    const source = source_map.getFileSource(span.file_id) orelse return Span4.ZERO;
    const line_index = source_map.getLineIndex(span.file_id) catch return Span4.ZERO;
    return resolveSpan4FromSource(source, line_index, span);
}

/// Resolves synthetic C99 `@caller_location().file` placeholders (`"file_<idx>.cx"`) back to `FileId` in `source_map`.
fn tryResolveSyntheticCallerLocFileId(source_map: *const VfsSourceMap, raw_file: []const u8) ?FileId {
    if (!std.mem.startsWith(u8, raw_file, "file_") or !std.mem.endsWith(u8, raw_file, ".cx")) return null;
    const digits = raw_file["file_".len .. raw_file.len - ".cx".len];
    if (digits.len == 0) return null;
    const parsed_idx = std.fmt.parseUnsigned(u32, digits, 10) catch return null;
    if (parsed_idx >= source_map.entries.items.len) return null;
    return source_map.entries.items[parsed_idx].file_id;
}

/// Resolves a `(file_path, line_1b, col_1b_utf8)` triple from `cx.test` `SourceLoc` into a full `Span4` via `VfsSourceMap`.
pub fn resolveLineColToSpan4(
    source_map_opt: ?*VfsSourceMap,
    workspace_root: ?[]const u8,
    raw_file_path: []const u8,
    line_1b: u32,
    col_1b_utf8: u32,
) Span4 {
    const safe_line = @max(line_1b, 1);
    const safe_col = @max(col_1b_utf8, 1);
    const source_map = source_map_opt orelse return .{
        .start_byte = 0,
        .end_byte = 0,
        .line_1b = safe_line,
        .col_1b_utf8 = safe_col,
    };

    var query_norm_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
    const query_rel = normalizePosixRelPath(raw_file_path, workspace_root, &query_norm_buf);
    if (std.mem.eql(u8, query_rel, "<cli>")) {
        return .{ .start_byte = 0, .end_byte = 0, .line_1b = safe_line, .col_1b_utf8 = safe_col };
    }

    var matched_fid: FileId = .none;
    if (source_map.interner.lookup(raw_file_path)) |exact_sid| {
        if (source_map.path_to_file_id.get(exact_sid)) |direct_fid| {
            matched_fid = direct_fid;
        }
    }
    if (matched_fid.isNone()) {
        if (source_map.interner.lookup(query_rel)) |rel_sid| {
            if (source_map.path_to_file_id.get(rel_sid)) |rel_fid| {
                matched_fid = rel_fid;
            }
        }
    }
    if (matched_fid.isNone()) {
        var entry_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        for (source_map.entries.items) |file_entry| {
            const entry_vpath = source_map.interner.get(file_entry.virtual_path);
            const entry_rel = normalizePosixRelPath(entry_vpath, workspace_root, &entry_buf);
            if (areNormalizedPathsEquivalent(entry_rel, query_rel)) {
                matched_fid = file_entry.file_id;
                break;
            }
        }
    }
    if (matched_fid.isNone()) {
        if (tryResolveSyntheticCallerLocFileId(source_map, query_rel)) |syn_fid| {
            matched_fid = syn_fid;
        }
    }

    if (matched_fid.isNone()) {
        return .{ .start_byte = 0, .end_byte = 0, .line_1b = safe_line, .col_1b_utf8 = safe_col };
    }
    const source = source_map.getFileSource(matched_fid) orelse {
        return .{ .start_byte = 0, .end_byte = 0, .line_1b = safe_line, .col_1b_utf8 = safe_col };
    };
    const line_index = source_map.getLineIndex(matched_fid) catch {
        return .{ .start_byte = 0, .end_byte = 0, .line_1b = safe_line, .col_1b_utf8 = safe_col };
    };
    const total_lines = line_index.countLines();
    if (total_lines == 0) {
        return .{ .start_byte = 0, .end_byte = 0, .line_1b = safe_line, .col_1b_utf8 = safe_col };
    }
    const clamped_line: u32 = if (safe_line > total_lines) @intCast(total_lines) else safe_line;
    const bounds = line_index.getLineBounds(source, clamped_line - 1);
    const line_slice = source[bounds.start..bounds.end];

    var byte_in_line: usize = 0;
    var cur_col: u32 = 1;
    while (byte_in_line < line_slice.len and (safe_line > total_lines or cur_col < safe_col)) : (cur_col += 1) {
        const seq_len = std.unicode.utf8ByteSequenceLength(line_slice[byte_in_line]) catch 1;
        if (byte_in_line + seq_len <= line_slice.len and
            std.unicode.utf8ValidateSlice(line_slice[byte_in_line .. byte_in_line + seq_len]))
        {
            byte_in_line += seq_len;
        } else {
            byte_in_line += 1;
        }
    }
    const start_byte: u32 = bounds.start + @as(u32, @intCast(byte_in_line));
    return .{
        .start_byte = start_byte,
        .end_byte = @max(start_byte, bounds.end),
        .line_1b = clamped_line,
        .col_1b_utf8 = cur_col,
    };
}

/// Streaming NDJSON v1, Batch JSON, and OASIS `SARIF 2.1.0` diagnostic renderer (`ADR-28A`).
pub const JsonDiagRenderer = struct {
    /// Optional `VfsSourceMap` resolving file paths and lazy `LineIndex` line/column coordinates.
    source_map: ?*VfsSourceMap = null,
    /// Optional `StringInterner` resolving `TextEdit.replacement_id` strings inside `SuggestedFix`.
    interner: ?*const StringInterner = null,
    /// Optional workspace root directory stripped from emitted POSIX relative paths.
    workspace_root: ?[]const u8 = null,
    /// Optional pre-fix `(FileId, source, LineIndex)` overrides used when serializing `"fixed": true` audit spans.
    source_overrides: []const SourceOverride = &.{},
    /// Optional $O(1)$ map over `SourceOverride` entries keyed by `FileId.asInt()` when `source_overrides.len > 8`.
    source_override_map: ?*const std.AutoHashMapUnmanaged(u32, SourceOverride) = null,
    /// `true` when `source_overrides` is sorted in ascending `FileId.asInt()` order for $O(\log M)$ binary search.
    are_source_overrides_sorted: bool = false,

    /// Initializes a `JsonDiagRenderer` bound to `source_map`, `interner`, and optional `workspace_root`.
    pub fn init(
        source_map: ?*VfsSourceMap,
        interner: ?*const StringInterner,
        workspace_root: ?[]const u8,
    ) JsonDiagRenderer {
        return .{
            .source_map = source_map,
            .interner = interner,
            .workspace_root = workspace_root,
        };
    }

    /// Sorts `overrides` in ascending `FileId.asInt()` order for $O(\log M)$ lookup via `setSortedSourceOverrides`.
    pub fn sortSourceOverridesByFileId(overrides: []SourceOverride) void {
        std.mem.sort(SourceOverride, overrides, {}, struct {
            /// Orders `SourceOverride` entries monotonically by `FileId`.
            fn lessThan(_: void, lhs: SourceOverride, rhs: SourceOverride) bool {
                return lhs.file_id.asInt() < rhs.file_id.asInt();
            }
        }.lessThan);
    }

    /// Looks up a pre-fix `SourceOverride` for `file_id` in $O(1)$ (`source_override_map`) or $O(\log M)$ (sorted slice).
    fn lookupSourceOverride(self: *const JsonDiagRenderer, file_id: FileId) ?*const SourceOverride {
        if (file_id.isNone()) return null;
        if (self.source_override_map) |override_map| {
            if (override_map.getPtr(file_id.asInt())) |found_ptr| return found_ptr;
        }
        if (self.source_overrides.len == 0) return null;
        if (self.source_overrides.len <= 8 or !self.are_source_overrides_sorted) {
            for (self.source_overrides) |*override_item| {
                if (override_item.file_id == file_id) return override_item;
            }
            return null;
        }
        const target_raw = file_id.asInt();
        var low: usize = 0;
        var high: usize = self.source_overrides.len;
        while (low < high) {
            const mid = low + ((high - low) / 2);
            const mid_raw = self.source_overrides[mid].file_id.asInt();
            if (mid_raw == target_raw) return &self.source_overrides[mid];
            if (mid_raw < target_raw) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        return null;
    }

    /// Resolves `span` via `source_overrides` / `source_override_map` first, falling back to `source_map`.
    fn resolveDiagSpan4(self: JsonDiagRenderer, span: Span) Span4 {
        if (self.lookupSourceOverride(span.file_id)) |override_ptr| {
            return resolveSpan4FromSource(override_ptr.source, &override_ptr.line_index, span);
        }
        return resolveSpan4(self.source_map, span);
    }

    /// Resolves `file_id` to a normalized workspace-relative POSIX path (`"<cli>"` when unmounted).
    pub fn resolveNormalizedFilePath(
        self: JsonDiagRenderer,
        file_id: FileId,
        out_buf: *[MAX_NORM_PATH_BYTES]u8,
    ) []const u8 {
        if (file_id.isNone()) return "<cli>";
        const source_map = self.source_map orelse return "<cli>";
        return normalizePosixRelPath(source_map.getFilePath(file_id), self.workspace_root, out_buf);
    }

    /// Resolves a `Span` into a `SarifRegion` (`startLine`, `startColumn`, `endLine`, `endColumn`, `byteOffset`, `byteLength`).
    pub fn resolveSarifRegion(self: JsonDiagRenderer, span: Span) SarifRegion {
        if (!span.file_id.isNone()) {
            if (self.source_map) |source_map| {
                if (source_map.getFileSource(span.file_id)) |source| {
                    if (source_map.getLineIndex(span.file_id)) |line_index| {
                        const src_len_u32: u32 = @intCast(@min(source.len, std.math.maxInt(u32)));
                        const clamped_start: u32 = @min(span.start_byte, src_len_u32);
                        const clamped_end: u32 = @max(clamped_start, @min(span.end_byte, src_len_u32));
                        const start_loc = line_index.resolveLineCol(source, clamped_start);
                        const end_loc = line_index.resolveLineCol(source, clamped_end);
                        return .{
                            .byte_offset = clamped_start,
                            .byte_length = clamped_end - clamped_start,
                            .start_line = start_loc.line,
                            .start_col = start_loc.col_utf8,
                            .end_line = @max(end_loc.line, start_loc.line),
                            .end_col = if (end_loc.line <= start_loc.line)
                                @max(end_loc.col_utf8, start_loc.col_utf8)
                            else
                                @max(end_loc.col_utf8, 1),
                        };
                    } else |_| {}
                }
            }
        }
        return .{
            .byte_offset = 0,
            .byte_length = 0,
            .start_line = 1,
            .start_col = 1,
            .end_line = 1,
            .end_col = 1,
        };
    }

    /// Writes a streaming NDJSON v1 `StreamHeader` line (`{"v":1,"k":"hdr",…}\n`).
    pub fn writeStreamHeader(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        header: StreamHeader,
    ) std.Io.Writer.Error!void {
        _ = self;
        try writer.writeAll("{\"v\":1,\"k\":\"hdr\",\"cmd\":");
        try writeJsonString(writer, header.cmd);
        if (header.pkg) |pkg_name| {
            if (pkg_name.len > 0) {
                try writer.writeAll(",\"pkg\":");
                try writeJsonString(writer, pkg_name);
            }
        }
        if (header.seed) |seed_val| {
            try writer.writeAll(",\"seed\":");
            try writeSeedHexJson(writer, seed_val);
        }
        try writer.writeAll("}\n");
    }

    /// Serializes a single `DiagnosticEvent` JSON object (without trailing `\n`), returning `false` if skipped (`.note`/`.help`).
    pub fn writeDiagnosticEventObject(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        diag_item: Diagnostic,
    ) std.Io.Writer.Error!bool {
        const sev_str: []const u8 = switch (diag_item.severity) {
            .err => "error",
            .warning => "warn",
            .note, .help => return false,
        };

        var primary_file_id = diag_item.primary_span.file_id;
        var effective_primary_span = diag_item.primary_span;
        if (primary_file_id.isNone()) {
            for (diag_item.labels) |label_item| {
                if (!label_item.span.file_id.isNone()) {
                    primary_file_id = label_item.span.file_id;
                    effective_primary_span = label_item.span;
                    break;
                }
            }
        }

        var primary_path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        const primary_file_str = self.resolveNormalizedFilePath(primary_file_id, &primary_path_buf);
        const primary_span4 = self.resolveDiagSpan4(effective_primary_span);

        // [1] Emit required `"k"`, `"sev"`, `"code"`, `"file"`, `"span"`, and `"msg"` fields:
        try writer.writeAll("{\"k\":\"diag\",\"sev\":\"");
        try writer.writeAll(sev_str);
        try writer.writeAll("\",\"code\":");
        try writeBijectiveDiagCodeJson(writer, diag_item.code);
        try writer.writeAll(",\"file\":");
        try writeJsonString(writer, primary_file_str);
        try writer.writeAll(",\"span\":");
        try primary_span4.writeJson(writer);
        try writer.writeAll(",\"msg\":");
        try writeJsonString(writer, diag_item.message);

        // [2] Emit optional `"labels"` array (skipping empty-text duplicates of `primary_span`):
        var has_emitted_label = false;
        for (diag_item.labels) |label_item| {
            if (isRedundantEmptyPrimaryLabel(label_item, diag_item.primary_span)) continue;
            if (!has_emitted_label) {
                try writer.writeAll(",\"labels\":[");
                has_emitted_label = true;
            } else {
                try writer.writeByte(',');
            }
            const label_span4 = self.resolveDiagSpan4(label_item.span);
            try writer.print("[{d},{d},{d},{d},", .{
                label_span4.start_byte,
                label_span4.end_byte,
                @max(label_span4.line_1b, 1),
                @max(label_span4.col_1b_utf8, 1),
            });
            try writeJsonString(writer, label_item.label);
            if (!label_item.span.file_id.isNone() and label_item.span.file_id != primary_file_id) {
                var cross_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
                const cross_path = self.resolveNormalizedFilePath(label_item.span.file_id, &cross_buf);
                if (!std.mem.eql(u8, cross_path, primary_file_str)) {
                    try writer.writeByte(',');
                    try writeJsonString(writer, cross_path);
                }
            }
            try writer.writeByte(']');
        }
        if (has_emitted_label) {
            try writer.writeByte(']');
        }

        // [3] Emit optional `"help"` string stripped of leading `"help: "` / `"note: "`:
        if (extractActionableHelpText(diag_item)) |help_text| {
            try writer.writeAll(",\"help\":");
            try writeJsonString(writer, help_text);
        }

        // [4] Emit optional `"wit"` tuple `[contract_or_pkg, violating_effect_or_budget, hops[]]`:
        if (diag_item.witness) |witness| {
            try self.writeWitnessTupleField(writer, witness, primary_file_id, primary_file_str);
        }

        // [5] Emit optional `"fixes"` array (skipping empty-edit entries and omitting empty `"msg"`):
        var has_emitted_fix = false;
        for (diag_item.suggestions) |fix_item| {
            if (fix_item.edits.len == 0) continue;
            if (!has_emitted_fix) {
                try writer.writeAll(",\"fixes\":[");
                has_emitted_fix = true;
            } else {
                try writer.writeByte(',');
            }
            try writer.writeAll("{\"app\":\"");
            try writer.writeAll(mapApplicabilityWireStr(fix_item.applicability));
            try writer.writeByte('"');
            if (fix_item.message.len > 0) {
                try writer.writeAll(",\"msg\":");
                try writeJsonString(writer, fix_item.message);
            }
            try writer.writeAll(",\"edits\":[");
            for (fix_item.edits, 0..) |edit_item, edit_idx| {
                if (edit_idx > 0) try writer.writeByte(',');
                const repl_str: []const u8 = if (self.interner) |interner| blk_repl: {
                    if (!edit_item.replacement_id.isNone() and
                        edit_item.replacement_id.asInt() < interner.countStrings())
                    {
                        break :blk_repl interner.get(edit_item.replacement_id);
                    }
                    break :blk_repl "";
                } else "";
                try writer.print(
                    "[{d},{d},",
                    .{ edit_item.start_byte, @max(edit_item.start_byte, edit_item.end_byte) },
                );
                try writeJsonString(writer, repl_str);
                if (!edit_item.file_id.isNone() and edit_item.file_id != primary_file_id) {
                    var edit_path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
                    const edit_cross_path = self.resolveNormalizedFilePath(edit_item.file_id, &edit_path_buf);
                    if (!std.mem.eql(u8, edit_cross_path, primary_file_str)) {
                        try writer.writeByte(',');
                        try writeJsonString(writer, edit_cross_path);
                    }
                }
                try writer.writeByte(']');
            }
            try writer.writeAll("]}");
        }
        if (has_emitted_fix) {
            try writer.writeByte(']');
        }

        // [6] Emit optional `"fixed":true` audit flag when `--fix` / `--fix-unsafe` applied this repair:
        if (diag_item.was_applied_by_fix) {
            try writer.writeAll(",\"fixed\":true");
        }

        try writer.writeByte('}');
        return true;
    }

    /// Writes the `,"wit":[contract_or_pkg,violating_effect_or_budget,hops]` field of a `DiagnosticEvent`.
    fn writeWitnessTupleField(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        witness: DiagnosticWitness,
        primary_file_id: FileId,
        primary_file_str: []const u8,
    ) std.Io.Writer.Error!void {
        try writer.writeAll(",\"wit\":[");
        try writeJsonString(writer, witness.contract_or_pkg);
        try writer.writeByte(',');
        try writeJsonString(writer, witness.violating_effect_or_budget);
        try writer.writeAll(",[");

        for (witness.hops, 0..) |hop_item, hop_idx| {
            if (hop_idx > 0) try writer.writeByte(',');
            const hop_span4 = self.resolveDiagSpan4(hop_item.span);
            try writer.writeByte('[');
            try writeJsonString(writer, hop_item.fn_symbol);
            try writer.print(",{d},{d},{d},{d}", .{
                hop_span4.start_byte,
                hop_span4.end_byte,
                @max(hop_span4.line_1b, 1),
                @max(hop_span4.col_1b_utf8, 1),
            });

            var hop_file_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
            const resolved_cross_file: ?[]const u8 = if (hop_item.cross_file) |explicit_cf| blk_explicit: {
                if (explicit_cf.len == 0) break :blk_explicit null;
                const norm_cf = normalizePosixRelPath(explicit_cf, self.workspace_root, &hop_file_buf);
                if (std.mem.eql(u8, norm_cf, "<cli>") or std.mem.eql(u8, norm_cf, primary_file_str)) {
                    break :blk_explicit null;
                }
                break :blk_explicit norm_cf;
            } else if (!hop_item.span.file_id.isNone() and hop_item.span.file_id != primary_file_id) blk_from_span: {
                const span_cf = self.resolveNormalizedFilePath(hop_item.span.file_id, &hop_file_buf);
                if (std.mem.eql(u8, span_cf, "<cli>") or std.mem.eql(u8, span_cf, primary_file_str)) {
                    break :blk_from_span null;
                }
                break :blk_from_span span_cf;
            } else null;

            const has_reason = if (hop_item.reason) |reason_text| reason_text.len > 0 else false;
            if (has_reason and resolved_cross_file != null) {
                try writer.writeByte(',');
                try writeJsonString(writer, hop_item.reason.?);
                try writer.writeByte(',');
                try writeJsonString(writer, resolved_cross_file.?);
            } else if (has_reason) {
                try writer.writeByte(',');
                try writeJsonString(writer, hop_item.reason.?);
            } else if (resolved_cross_file) |cross_path| {
                try writer.writeByte(',');
                try writeJsonString(writer, cross_path);
            }
            try writer.writeByte(']');
        }
        try writer.writeAll("]]");
    }

    /// Writes a streaming NDJSON v1 `DiagnosticEvent` line (`{"k":"diag",…}\n`), returning `true` when emitted.
    pub fn writeDiagnosticEvent(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        diag_item: Diagnostic,
    ) std.Io.Writer.Error!bool {
        if (!try self.writeDiagnosticEventObject(writer, diag_item)) return false;
        try writer.writeByte('\n');
        return true;
    }

    /// Streams all `.err` and `.warning` diagnostics in `sink` as NDJSON v1 lines, returning the emitted count.
    pub fn writeSinkDiagnostics(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        sink: *const DiagnosticSink,
    ) std.Io.Writer.Error!u32 {
        var emitted_count: u32 = 0;
        for (sink.asSlice()) |diag_item| {
            if (try self.writeDiagnosticEvent(writer, diag_item)) {
                emitted_count += 1;
            }
        }
        return emitted_count;
    }

    /// Serializes an `ArtifactEvent` JSON object (without trailing `\n`).
    pub fn writeArtifactEventObject(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: ArtifactEvent,
    ) std.Io.Writer.Error!void {
        var norm_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        const rel_file = normalizePosixRelPath(event.file, self.workspace_root, &norm_buf);
        try writer.writeAll("{\"k\":\"artifact\",\"file\":");
        try writeJsonString(writer, rel_file);
        if (event.target) |target_str| {
            if (target_str.len > 0) {
                try writer.writeAll(",\"target\":");
                try writeJsonString(writer, target_str);
            }
        }
        try writer.writeByte('}');
    }

    /// Writes a streaming NDJSON v1 `ArtifactEvent` line (`{"k":"artifact",…}\n`).
    pub fn writeArtifactEvent(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: ArtifactEvent,
    ) std.Io.Writer.Error!void {
        try self.writeArtifactEventObject(writer, event);
        try writer.writeByte('\n');
    }

    /// Serializes an `UpgradeEvent` JSON object (without trailing `\n`).
    pub fn writeUpgradeEventObject(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: UpgradeEvent,
    ) std.Io.Writer.Error!void {
        var norm_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        const rel_file = normalizePosixRelPath(event.file, self.workspace_root, &norm_buf);
        try writer.writeAll("{\"k\":\"upgraded\",\"file\":");
        try writeJsonString(writer, rel_file);
        try writer.writeAll(",\"rules\":[");
        for (event.rules, 0..) |rule_id_str, i| {
            if (i > 0) try writer.writeByte(',');
            try writeJsonString(writer, rule_id_str);
        }
        try writer.print("],\"edits_applied\":{d}}}", .{@max(event.edits_applied, 1)});
    }

    /// Writes a streaming NDJSON v1 `UpgradeEvent` line (`{"k":"upgraded",…}\n`).
    pub fn writeUpgradeEvent(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: UpgradeEvent,
    ) std.Io.Writer.Error!void {
        try self.writeUpgradeEventObject(writer, event);
        try writer.writeByte('\n');
    }

    /// Serializes a `TestFailureEvent` JSON object (without trailing `\n`).
    pub fn writeTestFailureEventObject(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: TestFailureEvent,
    ) std.Io.Writer.Error!void {
        var norm_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        const rel_file = normalizePosixRelPath(event.file, self.workspace_root, &norm_buf);
        try writer.writeAll("{\"k\":\"test_fail\",\"test\":");
        try writeJsonString(writer, event.test_name);
        try writer.writeAll(",\"mode\":\"");
        try writer.writeAll(event.mode.asStr());
        try writer.writeByte('"');
        if (event.seed) |seed_val| {
            try writer.writeAll(",\"seed\":");
            try writeSeedHexJson(writer, seed_val);
        }
        if (event.sim_time_ns) |sim_ns| {
            try writer.print(",\"sim_time_ns\":{d}", .{sim_ns});
        }
        try writer.writeAll(",\"file\":");
        try writeJsonString(writer, rel_file);
        try writer.writeAll(",\"span\":");
        try event.span.writeJson(writer);
        if (event.msg) |msg_text| {
            if (msg_text.len > 0) {
                try writer.writeAll(",\"msg\":");
                try writeJsonString(writer, msg_text);
            }
        }
        if (event.diff) |diff_obj| {
            try writer.writeAll(",\"diff\":{\"op\":");
            try writeJsonString(writer, diff_obj.op);
            if (diff_obj.lhs) |lhs_text| {
                if (lhs_text.len > 0) {
                    try writer.writeAll(",\"lhs\":");
                    try writeJsonString(writer, lhs_text);
                }
            }
            if (diff_obj.rhs) |rhs_text| {
                if (rhs_text.len > 0) {
                    try writer.writeAll(",\"rhs\":");
                    try writeJsonString(writer, rhs_text);
                }
            }
            try writer.writeAll(",\"actual\":");
            try writeJsonString(writer, diff_obj.actual);
            try writer.writeAll(",\"expect\":");
            try writeJsonString(writer, diff_obj.expect);
            try writer.writeByte('}');
        }
        try writer.writeAll(",\"replay\":");
        try writeJsonString(writer, event.replay);
        try writer.writeByte('}');
    }

    /// Writes a streaming NDJSON v1 `TestFailureEvent` line (`{"k":"test_fail",…}\n`).
    pub fn writeTestFailureEvent(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: TestFailureEvent,
    ) std.Io.Writer.Error!void {
        try self.writeTestFailureEventObject(writer, event);
        try writer.writeByte('\n');
    }

    /// Serializes a `FuzzFailureEvent` JSON object (without trailing `\n`).
    pub fn writeFuzzFailureEventObject(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: FuzzFailureEvent,
    ) std.Io.Writer.Error!void {
        var norm_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
        const rel_file = normalizePosixRelPath(event.file, self.workspace_root, &norm_buf);
        try writer.writeAll("{\"k\":\"fuzz_fail\",\"test\":");
        try writeJsonString(writer, event.test_name);
        try writer.print(",\"runs\":{d},\"shrunk\":{d},\"seed\":", .{ @max(event.runs, 1), event.shrunk });
        try writeSeedHexJson(writer, event.seed);
        try writer.writeAll(",\"file\":");
        try writeJsonString(writer, rel_file);
        try writer.writeAll(",\"span\":");
        try event.span.writeJson(writer);
        try writer.writeAll(",\"input_hex\":");
        try writeJsonString(writer, event.input_hex);
        if (event.input_str) |utf8_preview| {
            try writer.writeAll(",\"input_str\":");
            try writeJsonString(writer, utf8_preview);
        }
        if (event.msg) |msg_text| {
            if (msg_text.len > 0) {
                try writer.writeAll(",\"msg\":");
                try writeJsonString(writer, msg_text);
            }
        }
        try writer.writeAll(",\"replay\":");
        try writeJsonString(writer, event.replay);
        try writer.writeByte('}');
    }

    /// Writes a streaming NDJSON v1 `FuzzFailureEvent` line (`{"k":"fuzz_fail",…}\n`).
    pub fn writeFuzzFailureEvent(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        event: FuzzFailureEvent,
    ) std.Io.Writer.Error!void {
        try self.writeFuzzFailureEventObject(writer, event);
        try writer.writeByte('\n');
    }

    /// Writes a streaming NDJSON v1 `StreamSummary` line (`{"k":"sum",…}\n`).
    pub fn writeStreamSummary(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        summary: StreamSummary,
    ) std.Io.Writer.Error!void {
        _ = self;
        try writeSummaryFieldsJson(writer, summary, true);
        try writer.writeByte('\n');
    }

    /// Serializes a single-document `--format=json` batch envelope (`{"v":1,"cmd":…,"events":[…],"sum":{…}}\n`).
    pub fn writeBatchJsonEnvelope(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        header: StreamHeader,
        fixed_audit_diags: []const Diagnostic,
        live_diags: []const Diagnostic,
        extra_events: []const StreamEvent,
        summary: StreamSummary,
    ) std.Io.Writer.Error!void {
        try writer.writeAll("{\"v\":1,\"cmd\":");
        try writeJsonString(writer, header.cmd);
        if (header.pkg) |pkg_name| {
            if (pkg_name.len > 0) {
                try writer.writeAll(",\"pkg\":");
                try writeJsonString(writer, pkg_name);
            }
        }
        if (header.seed) |seed_val| {
            try writer.writeAll(",\"seed\":");
            try writeSeedHexJson(writer, seed_val);
        }
        try writer.writeAll(",\"events\":[");

        var has_prev_event = false;
        for (fixed_audit_diags) |fixed_diag| {
            if (fixed_diag.severity != .err and fixed_diag.severity != .warning) continue;
            if (has_prev_event) try writer.writeByte(',');
            _ = try self.writeDiagnosticEventObject(writer, fixed_diag);
            has_prev_event = true;
        }
        for (live_diags) |diag_item| {
            if (diag_item.severity != .err and diag_item.severity != .warning) continue;
            if (has_prev_event) try writer.writeByte(',');
            _ = try self.writeDiagnosticEventObject(writer, diag_item);
            has_prev_event = true;
        }
        for (extra_events) |extra_ev| {
            switch (extra_ev) {
                .diagnostic => |extra_diag| {
                    if (extra_diag.severity != .err and extra_diag.severity != .warning) continue;
                    if (has_prev_event) try writer.writeByte(',');
                    _ = try self.writeDiagnosticEventObject(writer, extra_diag);
                    has_prev_event = true;
                },
                .artifact => |art_ev| {
                    if (has_prev_event) try writer.writeByte(',');
                    try self.writeArtifactEventObject(writer, art_ev);
                    has_prev_event = true;
                },
                .upgraded => |upg_ev| {
                    if (has_prev_event) try writer.writeByte(',');
                    try self.writeUpgradeEventObject(writer, upg_ev);
                    has_prev_event = true;
                },
                .test_fail => |tf_ev| {
                    if (has_prev_event) try writer.writeByte(',');
                    try self.writeTestFailureEventObject(writer, tf_ev);
                    has_prev_event = true;
                },
                .fuzz_fail => |ff_ev| {
                    if (has_prev_event) try writer.writeByte(',');
                    try self.writeFuzzFailureEventObject(writer, ff_ev);
                    has_prev_event = true;
                },
                .raw_json_object => |raw_obj| {
                    if (raw_obj.len == 0) continue;
                    if (has_prev_event) try writer.writeByte(',');
                    try writer.writeAll(raw_obj);
                    has_prev_event = true;
                },
            }
        }

        try writer.writeAll("],\"sum\":");
        try writeSummaryFieldsJson(writer, summary, false);
        try writer.writeAll("}\n");
    }

    /// Serializes `diags` into a valid OASIS `SARIF 2.1.0` JSON document (`--format=sarif`).
    pub fn writeSarifReport(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        diags: []const Diagnostic,
        tool_version: []const u8,
    ) std.Io.Writer.Error!void {
        // [1] Deduplicate referenced `DiagnosticCode` rules in O(1) stack storage:
        var seen_codes: std.StaticBitSet(256) = .empty;
        var code_to_rule_idx: [256]u16 = @splat(0);
        var unique_codes: [256]DiagnosticCode = undefined;
        var unique_count: u16 = 0;

        for (diags) |diag_item| {
            if (diag_item.was_applied_by_fix) continue;
            if (diag_item.severity != .err and diag_item.severity != .warning) continue;
            const code_int = diag_item.code.asInt();
            if (!seen_codes.isSet(code_int)) {
                seen_codes.set(code_int);
                code_to_rule_idx[code_int] = unique_count;
                unique_codes[unique_count] = diag_item.code;
                unique_count += 1;
            }
        }

        // [2] Emit `SARIF 2.1.0` header and `tool.driver.rules` table:
        try writer.writeAll("{\"$schema\":");
        try writeJsonString(writer, SARIF_2_1_0_SCHEMA_URI);
        try writer.writeAll(",\"version\":\"2.1.0\",\"runs\":[{\"tool\":{\"driver\":{\"name\":\"corex\",\"version\":");
        try writeJsonString(writer, if (tool_version.len > 0) tool_version else "0.1.0-dev");
        try writer.writeAll(",\"informationUri\":\"https://corex-lang.org\",\"rules\":[");

        var rule_i: usize = 0;
        while (rule_i < unique_count) : (rule_i += 1) {
            if (rule_i > 0) try writer.writeByte(',');
            const rule_code = unique_codes[rule_i];
            const descriptor = rule_code.asDescriptor();
            try writer.writeAll("{\"id\":");
            try writeBijectiveDiagCodeJson(writer, rule_code);
            try writer.writeAll(",\"shortDescription\":{\"text\":");
            try writeJsonString(writer, descriptor.title);
            try writer.writeAll("},\"fullDescription\":{\"text\":");
            try writeJsonString(writer, descriptor.explanation);
            try writer.writeAll("},\"defaultConfiguration\":{\"level\":\"");
            try writer.writeAll(if (descriptor.default_severity == .err) "error" else "warning");
            try writer.writeAll("\"}}");
        }

        // [3] Emit `results` array with `locations`, `relatedLocations`, `codeFlows`, and `fixes`:
        try writer.writeAll("]}},\"results\":[");
        var result_count: usize = 0;
        for (diags) |diag_item| {
            if (diag_item.was_applied_by_fix) continue;
            const sarif_level: []const u8 = switch (diag_item.severity) {
                .err => "error",
                .warning => "warning",
                .note, .help => continue,
            };
            if (result_count > 0) try writer.writeByte(',');
            result_count += 1;

            try writer.writeAll("{\"ruleId\":");
            try writeBijectiveDiagCodeJson(writer, diag_item.code);
            try writer.print(",\"ruleIndex\":{d},\"level\":\"{s}\",\"message\":{{\"text\":", .{
                code_to_rule_idx[diag_item.code.asInt()],
                sarif_level,
            });
            try writeJsonString(writer, diag_item.message);
            try writer.writeAll("},\"locations\":[");

            var primary_file_id = diag_item.primary_span.file_id;
            var effective_primary_span = diag_item.primary_span;
            if (primary_file_id.isNone()) {
                for (diag_item.labels) |label_item| {
                    if (!label_item.span.file_id.isNone()) {
                        primary_file_id = label_item.span.file_id;
                        effective_primary_span = label_item.span;
                        break;
                    }
                }
            }
            var primary_path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
            const primary_uri = self.resolveNormalizedFilePath(primary_file_id, &primary_path_buf);
            if (!std.mem.eql(u8, primary_uri, "<cli>")) {
                try writer.writeAll("{\"physicalLocation\":{\"artifactLocation\":{\"uri\":");
                try writeJsonString(writer, primary_uri);
                try writer.writeAll("},\"region\":");
                try writeSarifRegionJson(writer, self.resolveSarifRegion(effective_primary_span));
                try writer.writeAll("}}");
            }
            try writer.writeByte(']');

            // Emit secondary labels into `relatedLocations`:
            var related_id: u32 = 0;
            for (diag_item.labels) |label_item| {
                if (isRedundantEmptyPrimaryLabel(label_item, diag_item.primary_span)) continue;
                var label_path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
                const label_fid = if (!label_item.span.file_id.isNone()) label_item.span.file_id else primary_file_id;
                const label_uri = self.resolveNormalizedFilePath(label_fid, &label_path_buf);
                if (std.mem.eql(u8, label_uri, "<cli>")) continue;
                if (related_id == 0) {
                    try writer.writeAll(",\"relatedLocations\":[");
                } else {
                    try writer.writeByte(',');
                }
                related_id += 1;
                try writer.print("{{\"id\":{d},\"message\":{{\"text\":", .{related_id});
                try writeJsonString(
                    writer,
                    if (label_item.label.len > 0) label_item.label else diag_item.message,
                );
                try writer.writeAll("},\"physicalLocation\":{\"artifactLocation\":{\"uri\":");
                try writeJsonString(writer, label_uri);
                try writer.writeAll("},\"region\":");
                try writeSarifRegionJson(writer, self.resolveSarifRegion(label_item.span));
                try writer.writeAll("}}");
            }
            if (related_id > 0) {
                try writer.writeByte(']');
            }

            // Emit structured `DR-17` witness hops into SARIF `codeFlows`:
            if (diag_item.witness) |witness| {
                if (witness.hops.len > 0) {
                    try self.writeSarifCodeFlowsField(writer, witness, primary_file_id, primary_uri);
                }
            }

            // Emit byte-exact `SuggestedFix` edits into SARIF `fixes`:
            try self.writeSarifFixesField(writer, diag_item.suggestions, primary_file_id);

            try writer.writeByte('}');
        }
        try writer.writeAll("]}]}\n");
    }

    /// Writes `,"codeFlows":[…]` for a `DiagnosticWitness` inside a `SARIF 2.1.0` result object.
    fn writeSarifCodeFlowsField(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        witness: DiagnosticWitness,
        primary_file_id: FileId,
        primary_uri: []const u8,
    ) std.Io.Writer.Error!void {
        try writer.writeAll(",\"codeFlows\":[{\"threadFlows\":[{\"locations\":[");
        var emitted_hops: usize = 0;
        for (witness.hops) |hop_item| {
            var hop_path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
            const hop_uri: []const u8 = if (hop_item.cross_file) |explicit_cf|
                normalizePosixRelPath(explicit_cf, self.workspace_root, &hop_path_buf)
            else if (!hop_item.span.file_id.isNone())
                self.resolveNormalizedFilePath(hop_item.span.file_id, &hop_path_buf)
            else
                primary_uri;
            if (emitted_hops > 0) try writer.writeByte(',');
            emitted_hops += 1;
            try writer.writeAll("{\"location\":{\"message\":{\"text\":");
            try writeJsonString(writer, hop_item.fn_symbol);
            try writer.writeByte('}');
            if (!std.mem.eql(u8, hop_uri, "<cli>")) {
                const eff_span = if (!hop_item.span.file_id.isNone())
                    hop_item.span
                else
                    Span.init(
                        primary_file_id,
                        hop_item.span.start_byte,
                        @max(hop_item.span.start_byte, hop_item.span.end_byte),
                    );
                try writer.writeAll(",\"physicalLocation\":{\"artifactLocation\":{\"uri\":");
                try writeJsonString(writer, hop_uri);
                try writer.writeAll("},\"region\":");
                try writeSarifRegionJson(writer, self.resolveSarifRegion(eff_span));
                try writer.writeByte('}');
            }
            try writer.writeAll("}}");
        }
        try writer.writeAll("]}]}]");
    }

    /// Writes optional `,"fixes":[…]` for `suggestions` inside a `SARIF 2.1.0` result object.
    fn writeSarifFixesField(
        self: JsonDiagRenderer,
        writer: *std.Io.Writer,
        suggestions: []const SuggestedFix,
        primary_file_id: FileId,
    ) std.Io.Writer.Error!void {
        var emitted_fixes: usize = 0;
        for (suggestions) |fix_item| {
            if (fix_item.edits.len == 0) continue;
            var valid_edit_count: usize = 0;
            for (fix_item.edits) |edit_item| {
                const edit_fid = if (!edit_item.file_id.isNone()) edit_item.file_id else primary_file_id;
                var check_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
                if (!std.mem.eql(u8, self.resolveNormalizedFilePath(edit_fid, &check_buf), "<cli>")) {
                    valid_edit_count += 1;
                }
            }
            if (valid_edit_count == 0) continue;

            if (emitted_fixes == 0) {
                try writer.writeAll(",\"fixes\":[");
            } else {
                try writer.writeByte(',');
            }
            emitted_fixes += 1;

            try writer.writeAll("{\"description\":{\"text\":");
            try writeJsonString(
                writer,
                if (fix_item.message.len > 0) fix_item.message else "apply CoreX suggested fix",
            );
            try writer.writeAll("},\"artifactChanges\":[");
            var change_idx: usize = 0;
            for (fix_item.edits) |edit_item| {
                const edit_fid = if (!edit_item.file_id.isNone()) edit_item.file_id else primary_file_id;
                var edit_path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
                const edit_uri = self.resolveNormalizedFilePath(edit_fid, &edit_path_buf);
                if (std.mem.eql(u8, edit_uri, "<cli>")) continue;
                if (change_idx > 0) try writer.writeByte(',');
                change_idx += 1;

                const repl_str: []const u8 = if (self.interner) |interner| blk_repl: {
                    if (!edit_item.replacement_id.isNone() and
                        edit_item.replacement_id.asInt() < interner.countStrings())
                    {
                        break :blk_repl interner.get(edit_item.replacement_id);
                    }
                    break :blk_repl "";
                } else "";
                try writer.writeAll("{\"artifactLocation\":{\"uri\":");
                try writeJsonString(writer, edit_uri);
                try writer.writeAll("},\"replacements\":[{\"deletedRegion\":");
                try writeSarifRegionJson(
                    writer,
                    self.resolveSarifRegion(
                        Span.init(
                            edit_fid,
                            edit_item.start_byte,
                            @max(edit_item.start_byte, edit_item.end_byte),
                        ),
                    ),
                );
                try writer.writeAll(",\"insertedContent\":{\"text\":");
                try writeJsonString(writer, repl_str);
                try writer.writeAll("}}]}");
            }
            try writer.writeAll("]}");
        }
        if (emitted_fixes > 0) {
            try writer.writeByte(']');
        }
    }

    /// Scans `stderr_bytes` for `\x1ECX_TEST_EVT:{…}\x1F` frames emitted by `cx.test`, resolving POSIX paths
    /// and 4-integer byte spans via `self.source_map` and appending normalized JSON event objects to `out_json_objects`.
    pub fn extractCxTestIpcEventObjectsAlloc(
        self: JsonDiagRenderer,
        allocator: std.mem.Allocator,
        stderr_bytes: []const u8,
        out_json_objects: *std.ArrayListUnmanaged([]u8),
    ) !void {
        var cursor: usize = 0;
        while (cursor < stderr_bytes.len) {
            const rel_start = std.mem.indexOfPos(u8, stderr_bytes, cursor, CX_TEST_IPC_PREFIX) orelse break;
            var payload_start = rel_start + CX_TEST_IPC_PREFIX.len;
            const payload_end = std.mem.indexOfScalarPos(
                u8,
                stderr_bytes,
                payload_start,
                CX_TEST_IPC_SUFFIX_BYTE,
            ) orelse break;
            cursor = payload_end + 1;
            if (std.mem.lastIndexOf(u8, stderr_bytes[payload_start..payload_end], CX_TEST_IPC_PREFIX)) |nested_rel| {
                payload_start += nested_rel + CX_TEST_IPC_PREFIX.len;
            }

            const raw_json = std.mem.trim(u8, stderr_bytes[payload_start..payload_end], " \t\r\n");
            if (raw_json.len == 0 or raw_json.len > MAX_CX_TEST_IPC_FRAME_BYTES) continue;

            if (try self.normalizeSingleCxTestIpcObjectAlloc(allocator, raw_json)) |normalized_obj| {
                try out_json_objects.append(allocator, normalized_obj);
            }
        }
    }

    /// Parses and normalizes a single `cx.test` IPC JSON object (upgrading `SourceLoc` `[0,0,ln,col]` to full `Span4`).
    fn normalizeSingleCxTestIpcObjectAlloc(
        self: JsonDiagRenderer,
        allocator: std.mem.Allocator,
        raw_json: []const u8,
    ) !?[]u8 {
        var parsed = std.json.parseFromSlice(std.json.Value, allocator, raw_json, .{}) catch return null;
        defer parsed.deinit();
        if (parsed.value != .object) return null;
        const root_obj = parsed.value.object;

        const kind_val = root_obj.get("k") orelse return null;
        if (kind_val != .string) return null;

        const raw_file_in = if (root_obj.get("file")) |fv| (if (fv == .string) fv.string else "<cli>") else "<cli>";
        const raw_file: []const u8 = blk_eff_file: {
            if (self.source_map) |sm| {
                if (sm.interner.lookup(raw_file_in) == null) {
                    if (tryResolveSyntheticCallerLocFileId(sm, raw_file_in)) |syn_fid| {
                        break :blk_eff_file sm.interner.get(sm.entries.items[syn_fid.asInt()].virtual_path);
                    }
                }
            }
            break :blk_eff_file raw_file_in;
        };
        var line_1b: u32 = 1;
        var col_1b: u32 = 1;
        if (root_obj.get("span")) |span_val| {
            if (span_val == .array and span_val.array.items.len == 4) {
                if (span_val.array.items[2] == .integer and span_val.array.items[2].integer >= 1) {
                    line_1b = @intCast(@min(span_val.array.items[2].integer, std.math.maxInt(u32)));
                }
                if (span_val.array.items[3] == .integer and span_val.array.items[3].integer >= 1) {
                    col_1b = @intCast(@min(span_val.array.items[3].integer, std.math.maxInt(u32)));
                }
            }
        }
        const resolved_span = resolveLineColToSpan4(self.source_map, self.workspace_root, raw_file, line_1b, col_1b);

        var allocating_writer: std.Io.Writer.Allocating = .init(allocator);
        errdefer allocating_writer.deinit();

        if (std.mem.eql(u8, kind_val.string, "test_fail")) {
            const test_name = if (root_obj.get("test")) |tv| (if (tv == .string) tv.string else "unknown") else "unknown";
            const mode_str = if (root_obj.get("mode")) |mv| (if (mv == .string) mv.string else "unit") else "unit";
            const seed_opt: ?u64 = if (root_obj.get("seed")) |sv|
                (if (sv == .string) parseHexSeedOpt(sv.string) else null)
            else
                null;
            const sim_ns_opt: ?u64 = if (root_obj.get("sim_time_ns")) |nv|
                (if (nv == .integer and nv.integer >= 0) @as(u64, @intCast(nv.integer)) else null)
            else
                null;
            const msg_opt: ?[]const u8 = if (root_obj.get("msg")) |mv| (if (mv == .string) mv.string else null) else null;
            const replay_str = if (root_obj.get("replay")) |rv|
                (if (rv == .string) rv.string else "corex test")
            else
                "corex test";

            var diff_opt: ?TestDiffPayload = null;
            if (root_obj.get("diff")) |diff_val| {
                if (diff_val == .object) {
                    diff_opt = .{
                        .op = if (diff_val.object.get("op")) |op_val|
                            (if (op_val == .string) op_val.string else "==")
                        else
                            "==",
                        .lhs = if (diff_val.object.get("lhs")) |lhs_val|
                            (if (lhs_val == .string) lhs_val.string else null)
                        else
                            null,
                        .rhs = if (diff_val.object.get("rhs")) |rhs_val|
                            (if (rhs_val == .string) rhs_val.string else null)
                        else
                            null,
                        .actual = if (diff_val.object.get("actual")) |actual_val|
                            (if (actual_val == .string) actual_val.string else "")
                        else
                            "",
                        .expect = if (diff_val.object.get("expect")) |expect_val|
                            (if (expect_val == .string) expect_val.string else "")
                        else
                            "",
                    };
                }
            }

            try self.writeTestFailureEventObject(&allocating_writer.writer, .{
                .test_name = test_name,
                .mode = TestExecMode.parseOrUnit(mode_str),
                .seed = seed_opt,
                .sim_time_ns = sim_ns_opt,
                .file = raw_file,
                .span = resolved_span,
                .msg = msg_opt,
                .diff = diff_opt,
                .replay = replay_str,
            });
            return try allocating_writer.toOwnedSlice();
        } else if (std.mem.eql(u8, kind_val.string, "fuzz_fail")) {
            const test_name = if (root_obj.get("test")) |tv| (if (tv == .string) tv.string else "unknown") else "unknown";
            const runs_val: u64 = if (root_obj.get("runs")) |rv|
                (if (rv == .integer and rv.integer >= 1) @as(u64, @intCast(rv.integer)) else 1)
            else
                1;
            const shrunk_val: u64 = if (root_obj.get("shrunk")) |sv|
                (if (sv == .integer and sv.integer >= 0) @as(u64, @intCast(sv.integer)) else 0)
            else
                0;
            const seed_val: u64 = if (root_obj.get("seed")) |sv|
                (if (sv == .string) (parseHexSeedOpt(sv.string) orelse 0) else 0)
            else
                0;
            const input_hex = if (root_obj.get("input_hex")) |iv| (if (iv == .string) iv.string else "") else "";
            const input_str_opt: ?[]const u8 = if (root_obj.get("input_str")) |isv|
                (if (isv == .string) isv.string else null)
            else
                null;
            const msg_opt: ?[]const u8 = if (root_obj.get("msg")) |mv| (if (mv == .string) mv.string else null) else null;
            const replay_str = if (root_obj.get("replay")) |rv|
                (if (rv == .string) rv.string else "corex test --fuzz")
            else
                "corex test --fuzz";

            try self.writeFuzzFailureEventObject(&allocating_writer.writer, .{
                .test_name = test_name,
                .runs = runs_val,
                .shrunk = shrunk_val,
                .seed = seed_val,
                .file = raw_file,
                .span = resolved_span,
                .input_hex = input_hex,
                .input_str = input_str_opt,
                .msg = msg_opt,
                .replay = replay_str,
            });
            return try allocating_writer.toOwnedSlice();
        }
        return null;
    }
};

// ---------------------------------------- TESTS ----------------------------------------

test "test_json_renderer_rfc8259_escaping_and_posix_path_normalization" {
    var esc_buf: [256]u8 = undefined;
    var esc_writer = std.Io.Writer.fixed(&esc_buf);
    try writeJsonString(&esc_writer, "quote\"slash\\nl\ntab\tbel\x07esc\x1b");
    try std.testing.expectEqualStrings(
        "\"quote\\\"slash\\\\nl\\ntab\\tbel\\u0007esc\\u001b\"",
        esc_writer.buffered(),
    );

    var path_buf: [MAX_NORM_PATH_BYTES]u8 = undefined;
    try std.testing.expectEqualStrings("<cli>", normalizePosixRelPath("", null, &path_buf));
    try std.testing.expectEqualStrings(
        "src/net/frame.cx",
        normalizePosixRelPath("D:\\GitHub\\corex\\src\\net\\frame.cx", "d:/GitHub/corex/", &path_buf),
    );
    try std.testing.expectEqualStrings(
        "src/net/frame.cx",
        normalizePosixRelPath("./src\\net\\frame.cx", null, &path_buf),
    );
    try std.testing.expectEqualStrings(
        "D:/GitHub/corex_ext/src/main.cx",
        normalizePosixRelPath("D:\\GitHub\\corex_ext\\src\\main.cx", "D:\\GitHub\\corex", &path_buf),
    );
}

test "test_json_renderer_ndjson_batch_sarif_and_cx_test_ipc_roundtrip" {
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();
    var source_map = VfsSourceMap.init(std.testing.allocator, &interner);
    defer source_map.deinit(std.testing.io);

    const frame_src = "pub fn count_frames() {\n    var count = 1_u32;\n    _ = count;\n}\n";
    const fid = try source_map.setOverlay("D:\\workspace\\src\\net\\frame.cx", frame_src, .root);
    const let_id = try interner.intern("let");

    const json_rend = JsonDiagRenderer.init(&source_map, &interner, "d:/workspace");

    // [1] Verify streaming NDJSON `hdr`, `diag` (with `wit`, `fixes`, `fixed`), and `sum`:
    var nd_buf: [4096]u8 = undefined;
    var nd_writer = std.Io.Writer.fixed(&nd_buf);

    try json_rend.writeStreamHeader(&nd_writer, .{
        .cmd = "check",
        .pkg = "telemetry-gateway",
        .seed = 0x9E37_79B9_7F4A_7C15,
    });

    const hops = [_]WitnessHop{
        .{ .fn_symbol = "on_timer_irq", .span = Span.init(fid, 28, 37) },
        .{ .fn_symbol = "select_bucket", .span = Span.init(fid, 51, 60), .reason = "bounds", .cross_file = "src\\sched.cx" },
    };
    const fixes = [_]SuggestedFix{
        .{
            .message = "",
            .applicability = .machine_applicable,
            .edits = &.{.{
                .file_id = fid,
                .start_byte = 28,
                .end_byte = 31,
                .replacement_id = let_id,
            }},
        },
    };
    _ = try json_rend.writeDiagnosticEvent(&nd_writer, .{
        .code = .w0405_unused_mut_binding,
        .severity = .warning,
        .primary_span = Span.init(fid, 28, 31),
        .message = "`var count` is never mutated",
        .labels = &.{.{ .span = Span.init(fid, 28, 31), .label = "", .style = .primary }},
        .suggestions = &fixes,
        .witness = .{
            .contract_or_pkg = "@no_panic",
            .violating_effect_or_budget = "may_panic",
            .hops = &hops,
        },
        .was_applied_by_fix = true,
    });
    try json_rend.writeStreamSummary(&nd_writer, .{
        .ok = true,
        .errors = 0,
        .warnings = 0,
        .fixed = 1,
        .truncated = 0,
        .elapsed_ns = 3_200_000,
    });

    var line_iter = std.mem.splitScalar(u8, std.mem.trimEnd(u8, nd_writer.buffered(), "\n"), '\n');
    var line_idx: usize = 0;
    while (line_iter.next()) |json_line| : (line_idx += 1) {
        var parsed_line = try std.json.parseFromSlice(std.json.Value, std.testing.allocator, json_line, .{});
        defer parsed_line.deinit();
        try std.testing.expect(parsed_line.value == .object);
        if (line_idx == 1) {
            try std.testing.expect(parsed_line.value.object.get("labels") == null);
            try std.testing.expectEqualStrings(
                "W0405/unused-mut-binding",
                parsed_line.value.object.get("code").?.string,
            );
            try std.testing.expectEqualStrings(
                "src/net/frame.cx",
                parsed_line.value.object.get("file").?.string,
            );
            try std.testing.expect(parsed_line.value.object.get("fixed").?.bool);
        }
    }
    try std.testing.expectEqual(@as(usize, 3), line_idx);

    // [2] Verify batch `--format=json` omits `"k"` inside `"sum"`:
    var batch_buf: [4096]u8 = undefined;
    var batch_writer = std.Io.Writer.fixed(&batch_buf);
    try json_rend.writeBatchJsonEnvelope(
        &batch_writer,
        .{ .cmd = "build", .pkg = "telemetry-gateway" },
        &.{},
        &.{},
        &.{.{ .artifact = .{ .file = "D:\\workspace\\build\\dev\\app", .target = "x86_64-linux-musl" } }},
        .{ .ok = true, .elapsed_ns = 42_800_000 },
    );
    var parsed_batch = try std.json.parseFromSlice(std.json.Value, std.testing.allocator, batch_writer.buffered(), .{});
    defer parsed_batch.deinit();
    try std.testing.expect(parsed_batch.value.object.get("sum").?.object.get("k") == null);

    // [3] Verify OASIS `SARIF 2.1.0` document validity:
    var sarif_buf: [8192]u8 = undefined;
    var sarif_writer = std.Io.Writer.fixed(&sarif_buf);
    try json_rend.writeSarifReport(&sarif_writer, &.{.{
        .code = .e0305_exclusivity_violation,
        .severity = .err,
        .primary_span = Span.init(fid, 28, 37),
        .message = "overlapping borrows",
        .suggestions = &fixes,
        .witness = .{
            .contract_or_pkg = "@no_panic",
            .violating_effect_or_budget = "may_panic",
            .hops = &hops,
        },
    }}, "0.1.0-dev");
    var parsed_sarif = try std.json.parseFromSlice(std.json.Value, std.testing.allocator, sarif_writer.buffered(), .{});
    defer parsed_sarif.deinit();
    try std.testing.expectEqualStrings("2.1.0", parsed_sarif.value.object.get("version").?.string);

    // [4] Verify `cx.test` framed `stderr` IPC extraction and `Span4` upgrade:
    const child_stderr =
        "some progress log\n" ++
        "\x1ECX_TEST_EVT:{\"k\":\"test_fail\",\"test\":\"net.frame.sim\",\"mode\":\"sim\"," ++
        "\"seed\":\"0x9E3779B97F4A7C15\",\"sim_time_ns\":4200,\"file\":\"D:\\\\workspace\\\\src\\\\net\\\\frame.cx\"," ++
        "\"span\":[0,0,2,5],\"diff\":{\"op\":\"==\",\"actual\":\"1\",\"expect\":\"2\"}," ++
        "\"replay\":\"corex test --sim\"}\x1F\n";
    var ipc_objs: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (ipc_objs.items) |obj_slice| std.testing.allocator.free(obj_slice);
        ipc_objs.deinit(std.testing.allocator);
    }
    try json_rend.extractCxTestIpcEventObjectsAlloc(std.testing.allocator, child_stderr, &ipc_objs);
    try std.testing.expectEqual(@as(usize, 1), ipc_objs.items.len);
    var parsed_ipc = try std.json.parseFromSlice(std.json.Value, std.testing.allocator, ipc_objs.items[0], .{});
    defer parsed_ipc.deinit();
    try std.testing.expectEqualStrings("src/net/frame.cx", parsed_ipc.value.object.get("file").?.string);
    try std.testing.expectEqual(@as(i64, 28), parsed_ipc.value.object.get("span").?.array.items[0].integer);
}
