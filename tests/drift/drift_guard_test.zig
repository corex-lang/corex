//! Repository-Wide Drift Guards (`tests/drift/drift_guard_test.zig`)
//!
//! Enforces zero colored emojis across the entire repository, 100% parity between `router.zig`
//! tables and `corex --help`, `DIAGNOSTIC_CATALOG` subsystem prefix integrity, Phase 1–11.4f IR/VM/
//! SAST/ABI/Async/Pkg/DocAst struct layouts, `DR-08`/`DR-11`/`DR-16`–`DR-33`/`STD-08`–`STD-09` seams, enum
//! contiguity, and diagnostic coverage, plus `<= 150` column line length and 90-char dividers in `.zig`/`.cx`.
//!
//! Prevents code/documentation drift and stylistic regressions automatically during `zig build test`.

const std = @import("std");
const corex = @import("corex");

const style = corex.style;
const router = corex.router;
const diagnostic = corex.diagnostic;
const lexer = corex.lexer;
const syntax = corex.syntax_arenas;
const TokenKind = corex.TokenKind;
const CstNodeKind = syntax.CstNodeKind;
const AstTag = syntax.AstTag;
const TokenSet128 = corex.TokenSet128;
const DiagnosticCode = corex.DiagnosticCode;
const StyleConfig = corex.StyleConfig;

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical 90-character top-level section dividers required by `.agents/skills/docs/SKILL.md` Section 3.
const CANONICAL_TOP_DIVIDERS = [_]struct {
    /// Center-padded section label (`" TYPES "`, `" CONSTS "`, etc.).
    label: []const u8,
    /// Exact 90-character canonical divider line.
    expected: []const u8,
}{
    .{
        .label = " TYPES ",
        .expected = "// ---------------------------------------- TYPES ----------------------------------------",
    },
    .{
        .label = " CONSTS ",
        .expected = "// --------------------------------------- CONSTS ----------------------------------------",
    },
    .{
        .label = " INTERNALS ",
        .expected = "// -------------------------------------- INTERNALS --------------------------------------",
    },
    .{
        .label = " PUBLIC API ",
        .expected = "// ------------------------------------- PUBLIC API --------------------------------------",
    },
    .{
        .label = " MAIN ",
        .expected = "// ---------------------------------------- MAIN -----------------------------------------",
    },
    .{
        .label = " TESTS ",
        .expected = "// ---------------------------------------- TESTS ----------------------------------------",
    },
};

/// Canonical 49-rule external code table (`UR-21-00`–`UR-26-03`) ordered by `UpgradeRuleId` (`0..48`).
const EXPECTED_UPGRADE_RULE_CODES = [49][]const u8{
    "UR-21-00",
    "UR-21-01",
    "UR-21-02",
    "UR-21-03",
    "UR-21-04",
    "UR-21-05",
    "UR-21-06",
    "UR-21-07",
    "UR-22-00",
    "UR-22-01",
    "UR-22-02",
    "UR-22-03",
    "UR-22-04",
    "UR-22-05",
    "UR-22-06",
    "UR-23-00",
    "UR-23-01",
    "UR-23-02",
    "UR-23-03",
    "UR-23-04",
    "UR-23-05",
    "UR-23-06",
    "UR-24-00",
    "UR-24-01",
    "UR-24-02",
    "UR-24-03",
    "UR-24-04",
    "UR-24-05",
    "UR-24-06",
    "UR-29-00",
    "UR-29-01",
    "UR-29-02",
    "UR-30-00",
    "UR-30-01",
    "UR-30-02",
    "UR-30-03",
    "UR-30-04",
    "UR-30-05",
    "UR-31-02",
    "UR-32-00",
    "UR-32-01",
    "UR-32-02",
    "UR-32-03",
    "UR-32-04",
    "UR-32-05",
    "UR-26-00",
    "UR-26-01",
    "UR-26-02",
    "UR-26-03",
};

// -------------------------------------- INTERNALS --------------------------------------

/// Asserts that `file_path` contains zero banned colored emojis (`style.hasBannedEmoji == false`).
fn checkFileZeroBannedEmojis(allocator: std.mem.Allocator, io: std.Io, file_path: []const u8) !void {
    const content = try std.Io.Dir.cwd().readFileAlloc(io, file_path, allocator, .limited(16 * 1024 * 1024));
    defer allocator.free(content);

    if (style.hasBannedEmoji(content)) {
        std.debug.print("Drift Guard 1 violation: banned colored emoji in `{s}`\n", .{file_path});
        return error.BannedColoredEmojiFound;
    }
}

/// Recursively walks `dir_path` and asserts zero banned colored emojis in every file.
fn walkDirectoryZeroBannedEmojis(allocator: std.mem.Allocator, io: std.Io, dir_path: []const u8) !void {
    var opened_dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer opened_dir.close(io);

    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    while (try walker.next(io)) |entry| {
        if (entry.kind != .file) continue;
        const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dir_path, entry.path });
        defer allocator.free(full_path);
        try checkFileZeroBannedEmojis(allocator, io, full_path);
    }
}

/// Asserts that every line in `zig_path` is `<= 150` columns and top-level dividers are 90 characters wide.
fn checkZigFileFormattingAndDividers(
    allocator: std.mem.Allocator,
    io: std.Io,
    zig_path: []const u8,
) !void {
    const content = try std.Io.Dir.cwd().readFileAlloc(io, zig_path, allocator, .limited(16 * 1024 * 1024));
    defer allocator.free(content);

    var line_iter = std.mem.splitScalar(u8, content, '\n');
    const is_zig_file = std.mem.endsWith(u8, zig_path, ".zig");
    var line_num: usize = 1;
    var prev_top_divider_idx: ?usize = null;
    while (line_iter.next()) |raw_line| : (line_num += 1) {
        const line = if (raw_line.len > 0 and raw_line[raw_line.len - 1] == '\r')
            raw_line[0 .. raw_line.len - 1]
        else
            raw_line;

        if (line.len > 150) {
            std.debug.print(
                "Drift Guard 4 violation: `{s}:{d}` has {d} bytes (> 150)\n",
                .{ zig_path, line_num, line.len },
            );
            return error.LineTooLong;
        }

        for (CANONICAL_TOP_DIVIDERS, 0..) |divider_spec, i| {
            if (std.mem.startsWith(u8, line, "// ---") and std.mem.indexOf(u8, line, divider_spec.label) != null) {
                try std.testing.expectEqual(@as(usize, 90), line.len);
                try std.testing.expectEqualStrings(divider_spec.expected, line);
                if (prev_top_divider_idx) |prev_idx| {
                    try std.testing.expect(prev_idx < i);
                }
                prev_top_divider_idx = i;
            }
        }

        const trimmed = std.mem.trimStart(u8, line, " ");
        if (is_zig_file and std.mem.startsWith(u8, trimmed, "test \"") and
            !std.mem.startsWith(u8, trimmed, "test \"test_"))
        {
            std.debug.print(
                "Drift Guard 4 Zig test prefix violation: `{s}:{d}` must start with `test \"test_` (`{s}`)\n",
                .{ zig_path, line_num, trimmed },
            );
            return error.MissingZigTestPrefix;
        }
        if (std.mem.startsWith(u8, trimmed, "// ---") and std.mem.endsWith(u8, trimmed, "---")) {
            const cp_len = std.unicode.utf8CountCodepoints(trimmed) catch unreachable;
            if ((trimmed.len != 90 or cp_len != 90) and (trimmed.len != 65 or cp_len != 65)) {
                std.debug.print(
                    "Drift Guard 4 divider width violation: `{s}:{d}` has {d}B/{d}cp (expected 90 or 65)\n",
                    .{ zig_path, line_num, trimmed.len, cp_len },
                );
            }
            try std.testing.expect(
                (trimmed.len == 90 and cp_len == 90) or (trimmed.len == 65 and cp_len == 65),
            );
            const after_prefix = trimmed[3..];
            var left_dashes: usize = 0;
            while (left_dashes < after_prefix.len and after_prefix[left_dashes] == '-') : (left_dashes += 1) {}
            var right_dashes: usize = 0;
            while (right_dashes < after_prefix.len and
                after_prefix[after_prefix.len - 1 - right_dashes] == '-') : (right_dashes += 1)
            {}
            try std.testing.expect(left_dashes == right_dashes or left_dashes + 1 == right_dashes);
        }
    }
}

/// Recursively walks `dir_path` and checks all `.zig` files for `< 150` columns and 90-char dividers.
fn walkZigDirectoryFormatting(allocator: std.mem.Allocator, io: std.Io, dir_path: []const u8) !void {
    var opened_dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer opened_dir.close(io);

    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".zig")) continue;
        const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dir_path, entry.path });
        defer allocator.free(full_path);
        try checkZigFileFormattingAndDividers(allocator, io, full_path);
    }
}

/// Asserts that `EnumType` has strictly contiguous integer backing tags `0 .. N - 1`.
fn expectContiguousEnum(comptime EnumType: type) !void {
    @setEvalBranchQuota(20_000);
    const enum_info = @typeInfo(EnumType).@"enum";
    const TagInt = enum_info.tag_type;
    const enum_values = std.enums.values(EnumType);
    try std.testing.expectEqual(enum_info.field_names.len, enum_values.len);
    inline for (enum_values, 0..) |enum_val, i| {
        const expected_tag: TagInt = @intCast(i);
        try std.testing.expectEqual(expected_tag, @backingInt(enum_val));
        try std.testing.expectEqual(enum_val, @as(EnumType, @fromBackingInt(@intCast(expected_tag))));
        try std.testing.expectEqualStrings(enum_info.field_names[i], @tagName(enum_val));
    }
}

/// Scans all `.zig` files under `dir_path` and marks `has_found[i] = true` whenever `identifiers[i]` appears.
fn markReferencedIdentifiersInDir(
    allocator: std.mem.Allocator,
    io: std.Io,
    dir_path: []const u8,
    identifiers: []const []const u8,
    has_found: []bool,
) !void {
    var opened_dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer opened_dir.close(io);

    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".zig")) continue;
        if (std.mem.endsWith(u8, entry.path, "diagnostic.zig")) continue;
        const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dir_path, entry.path });
        defer allocator.free(full_path);
        const content = try std.Io.Dir.cwd().readFileAlloc(
            io,
            full_path,
            allocator,
            .limited(16 * 1024 * 1024),
        );
        defer allocator.free(content);

        for (identifiers, 0..) |ident_name, i| {
            if (!has_found[i] and std.mem.indexOf(u8, content, ident_name) != null) {
                has_found[i] = true;
            }
        }
    }
}

/// Counts non-comment, non-blank source lines in `zig_path` (excluding blank lines and `//` comment lines).
fn countNonCommentNonBlankLines(
    allocator: std.mem.Allocator,
    io: std.Io,
    zig_path: []const u8,
) !usize {
    const content = try std.Io.Dir.cwd().readFileAlloc(io, zig_path, allocator, .limited(4 * 1024 * 1024));
    defer allocator.free(content);

    var code_line_count: usize = 0;
    var line_iter = std.mem.splitScalar(u8, content, '\n');
    while (line_iter.next()) |raw_line| {
        const trimmed = std.mem.trim(u8, raw_line, " \t\r");
        if (trimmed.len == 0 or std.mem.startsWith(u8, trimmed, "//")) continue;
        code_line_count += 1;
    }
    return code_line_count;
}

/// Verifies `< 150` col lines, 90/65-char dividers, and `corex fmt` idempotency (`!is_changed`) on `cx_path`.
fn checkCxFileFormattingAndDividers(
    allocator: std.mem.Allocator,
    io: std.Io,
    cx_path: []const u8,
) !void {
    const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
        io,
        cx_path,
        allocator,
        .limited(4 * 1024 * 1024),
    );
    defer allocator.free(raw_bytes);

    var norm_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    defer norm_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') norm_buf.appendAssumeCapacity(byte_val);
    }

    try checkZigFileFormattingAndDividers(allocator, io, cx_path);

    var fmt_res = try corex.formatSourceWithOptions(
        allocator,
        norm_buf.items,
        corex.FileId.fromInt(0),
        .{},
    );
    defer fmt_res.deinit(allocator);
    try std.testing.expect(!fmt_res.has_syntax_errors);
    if (fmt_res.is_changed) {
        std.debug.print("Drift Guard Phase 7: `{s}` is not formatted canonically\n", .{cx_path});
    }
    try std.testing.expect(!fmt_res.is_changed);
}

/// Walks `dir_path` recursively and verifies every `.cx` file (`>= min_expected_count`) passes `checkCxFileFormattingAndDividers`.
fn walkCxDirectoryFormatting(
    allocator: std.mem.Allocator,
    io: std.Io,
    dir_path: []const u8,
    min_expected_count: usize,
) !void {
    var opened_dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer opened_dir.close(io);

    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    var found_cx_count: usize = 0;
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".cx")) continue;
        const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dir_path, entry.path });
        defer allocator.free(full_path);
        try checkCxFileFormattingAndDividers(allocator, io, full_path);
        found_cx_count += 1;
    }
    try std.testing.expect(found_cx_count >= min_expected_count);
}

/// Recursively walks `dir_path` and asserts zero retired `mod.cx`, `index.cx`, or `root.cx` hub files exist.
fn walkDirectoryZeroRetiredHubFiles(
    allocator: std.mem.Allocator,
    io: std.Io,
    dir_path: []const u8,
) !void {
    var opened_dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer opened_dir.close(io);

    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    while (try walker.next(io)) |entry| {
        if (entry.kind != .file) continue;
        const base = entry.basename;
        if (std.mem.eql(u8, base, "mod.cx") or
            std.mem.eql(u8, base, "index.cx") or
            std.mem.eql(u8, base, "root.cx"))
        {
            std.debug.print(
                "Drift Guard Phase 11.4a violation: retired hub file `{s}/{s}`\n",
                .{ dir_path, entry.path },
            );
            return error.RetiredHubModuleFileFound;
        }
    }
}

/// Asserts that `file_path` contains zero retired `/| =>` docstring return sigils (`Phase 11.4h`).
fn checkFileZeroRetiredDocReturnSigil(
    allocator: std.mem.Allocator,
    io: std.Io,
    file_path: []const u8,
) !void {
    const content = try std.Io.Dir.cwd().readFileAlloc(
        io,
        file_path,
        allocator,
        .limited(16 * 1024 * 1024),
    );
    defer allocator.free(content);

    if (std.mem.indexOf(u8, content, "/| =>") != null) {
        std.debug.print(
            "Drift Guard Phase 11.4h violation: retired `/| =>` return sigil in `{s}`\n",
            .{file_path},
        );
        return error.RetiredDocReturnSigilFound;
    }
}

/// Recursively walks `.cx` files under `dir_path` and asserts zero retired `/| =>` return sigils exist.
fn walkCxDirectoryZeroRetiredDocReturnSigil(
    allocator: std.mem.Allocator,
    io: std.Io,
    dir_path: []const u8,
) !void {
    var opened_dir = try std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true });
    defer opened_dir.close(io);

    var walker = try opened_dir.walk(allocator);
    defer walker.deinit();

    var inspected_count: usize = 0;
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".cx")) continue;
        const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ dir_path, entry.path });
        defer allocator.free(full_path);
        try checkFileZeroRetiredDocReturnSigil(allocator, io, full_path);
        inspected_count += 1;
    }
    try std.testing.expect(inspected_count > 0);
}

/// Tracks whether `test_drift_guard_phase111c` already verified `Phase 11.4d` Gate 4 exemplars in its warm 58-module `CompilerDb`.
var has_verified_phase114d_gate4_in_shared_db: bool = false;

/// Splits a Markdown table row on unescaped `|` delimiters (preserving `\|` inside inline code spans).
fn splitMarkdownTableRowUnescapedPipes(row_line: []const u8, out_cols: *[8][]const u8) usize {
    const trimmed_row = std.mem.trim(u8, row_line, " \t");
    if (trimmed_row.len < 2 or trimmed_row[0] != '|') return 0;
    var col_count: usize = 0;
    var cell_start: usize = 1;
    var idx: usize = 1;
    while (idx < trimmed_row.len) : (idx += 1) {
        if (trimmed_row[idx] == '|' and trimmed_row[idx - 1] != '\\') {
            if (col_count < out_cols.len) {
                out_cols[col_count] = std.mem.trim(u8, trimmed_row[cell_start..idx], " \t");
                col_count += 1;
            }
            cell_start = idx + 1;
        }
    }
    return col_count;
}

/// Verifies bidirectional exact set equality (and zero duplicates) between `` `…` `` spans in `clause_text` and `expected_items`.
fn expectExactBacktickSetParity(
    allocator: std.mem.Allocator,
    clause_label: []const u8,
    clause_text: []const u8,
    expected_items: []const []const u8,
) !void {
    var parsed_set: std.StringHashMapUnmanaged(void) = .empty;
    defer parsed_set.deinit(allocator);
    var expected_set: std.StringHashMapUnmanaged(void) = .empty;
    defer expected_set.deinit(allocator);

    for (expected_items) |exp_item| {
        try expected_set.put(allocator, exp_item, {});
    }

    var cursor: usize = 0;
    while (std.mem.indexOfScalarPos(u8, clause_text, cursor, '`')) |open_tick| {
        const close_tick = std.mem.indexOfScalarPos(u8, clause_text, open_tick + 1, '`') orelse
            return error.UnclosedBacktickInLlmGuideClause;
        const tok_slice = clause_text[open_tick + 1 .. close_tick];
        if (parsed_set.contains(tok_slice)) {
            std.debug.print(
                "Phase 11.4d Gate 3 duplicate `{s}` in `{s}` clause\n",
                .{ tok_slice, clause_label },
            );
            return error.DuplicateItemInLlmGuideClause;
        }
        if (!expected_set.contains(tok_slice)) {
            std.debug.print(
                "Phase 11.4d Gate 3 unexpected `{s}` in `{s}` clause\n",
                .{ tok_slice, clause_label },
            );
            return error.UnexpectedItemInLlmGuideClause;
        }
        try parsed_set.put(allocator, tok_slice, {});
        cursor = close_tick + 1;
    }

    for (expected_items) |exp_item| {
        if (!parsed_set.contains(exp_item)) {
            std.debug.print(
                "Phase 11.4d Gate 3 missing canonical `{s}` in `{s}` clause\n",
                .{ exp_item, clause_label },
            );
            return error.MissingCanonicalItemInLlmGuideClause;
        }
    }
    try std.testing.expectEqual(expected_set.count(), parsed_set.count());
}

/// Validates every flag, value, and positional argument of an extracted `corex doc …` invocation against `DOC_FLAGS`.
fn validateGuideDocSubcommandArgs(raw_sub_args: []const []const u8) !void {
    var positional_count: usize = 0;
    var arg_i: usize = 0;
    while (arg_i < raw_sub_args.len) : (arg_i += 1) {
        const tok = raw_sub_args[arg_i];
        if (!std.mem.startsWith(u8, tok, "-")) {
            positional_count += 1;
            continue;
        }
        const eq_opt = std.mem.indexOfScalar(u8, tok, '=');
        const flag_name = if (eq_opt) |eq_i| tok[0..eq_i] else tok;
        var matched_desc: ?corex.doc_engine.DocFlagDescriptor = null;
        for (corex.DOC_FLAGS) |doc_flag| {
            if (std.mem.eql(u8, flag_name, doc_flag.long_flag) or
                (doc_flag.short_flag != null and std.mem.eql(u8, flag_name, doc_flag.short_flag.?)))
            {
                matched_desc = doc_flag;
                break;
            }
        }
        const desc = matched_desc orelse return error.UnknownDocFlagInLlmGuide;
        if (desc.value_suffix != null) {
            const flag_val: []const u8 = if (eq_opt) |eq_i| blk_eq: {
                try std.testing.expect(eq_i + 1 < tok.len);
                break :blk_eq tok[eq_i + 1 ..];
            } else blk_next: {
                try std.testing.expect(arg_i + 1 < raw_sub_args.len);
                arg_i += 1;
                try std.testing.expect(raw_sub_args[arg_i].len > 0);
                break :blk_next raw_sub_args[arg_i];
            };
            if (desc.id == .format) {
                try std.testing.expect(corex.doc_engine.DocOutputFormat.parse(flag_val) != null);
            }
        } else {
            try std.testing.expect(eq_opt == null);
        }
    }
    try std.testing.expect(positional_count <= 1);
}

/// Validates every flag, value, and positional argument of an extracted `corex init …` invocation against `INIT_FLAGS`.
fn validateGuideInitSubcommandArgs(raw_sub_args: []const []const u8) !void {
    var positional_count: usize = 0;
    var arg_i: usize = 0;
    while (arg_i < raw_sub_args.len) : (arg_i += 1) {
        const tok = raw_sub_args[arg_i];
        if (!std.mem.startsWith(u8, tok, "-")) {
            positional_count += 1;
            continue;
        }
        const eq_opt = std.mem.indexOfScalar(u8, tok, '=');
        const flag_name = if (eq_opt) |eq_i| tok[0..eq_i] else tok;
        var matched_desc: ?corex.init_scaffold.InitFlagDescriptor = null;
        for (corex.INIT_FLAGS) |init_flag| {
            if (std.mem.eql(u8, flag_name, init_flag.long_flag)) {
                matched_desc = init_flag;
                break;
            }
        }
        const desc = matched_desc orelse return error.UnknownInitFlagInLlmGuide;
        if (desc.value_suffix != null) {
            if (eq_opt) |eq_i| {
                try std.testing.expect(eq_i + 1 < tok.len);
            } else {
                try std.testing.expect(arg_i + 1 < raw_sub_args.len);
                arg_i += 1;
                try std.testing.expect(raw_sub_args[arg_i].len > 0);
            }
        } else {
            try std.testing.expect(eq_opt == null);
        }
    }
    try std.testing.expect(positional_count <= 1);
}

/// Asserts that `opt_text` contains none of the internal research/tracker prefixes (`DR-`, `SW-`, `ADR-`, `RDG-`, `STD-`).
fn expectZeroScaffoldingTagsInCardField(
    code_str: []const u8,
    field_name: []const u8,
    opt_text: ?[]const u8,
) !void {
    const text = opt_text orelse return;
    for ([_][]const u8{ "DR-", "SW-", "ADR-", "RDG-", "STD-" }) |tag_prefix| {
        if (std.mem.indexOf(u8, text, tag_prefix) != null) {
            std.debug.print(
                "Explain card `{s}` field `{s}` leaked internal tag `{s}`\n",
                .{ code_str, field_name, tag_prefix },
            );
            return error.LeakedScaffoldingTagInExplainCard;
        }
    }
}

/// Formats and `--sast-strict` compiles every ```cx block in `docs/llm_guide.md` and `CANONICAL_MAIN_CX_TEMPLATE` in `db`.
fn verifyPhase114dGate4ExemplarsInDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *corex.CompilerDb,
    vfs_map: *corex.VfsSourceMap,
    mount_seed_fids: []const corex.FileId,
) !void {
    const prev_internal = db.is_internal_core;
    try db.setInternalCore(false);
    defer db.setInternalCore(prev_internal) catch {};

    const raw_guide = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "docs/llm_guide.md",
        allocator,
        .limited(256 * 1024),
    );
    defer allocator.free(raw_guide);

    var lf_guide: std.ArrayListUnmanaged(u8) = .empty;
    defer lf_guide.deinit(allocator);
    try lf_guide.ensureTotalCapacity(allocator, raw_guide.len);
    for (raw_guide) |byte_val| {
        if (byte_val != '\r') lf_guide.appendAssumeCapacity(byte_val);
    }
    const guide_text = lf_guide.items;

    var cx_blocks: std.ArrayListUnmanaged([]const u8) = .empty;
    defer cx_blocks.deinit(allocator);
    var fence_scan: usize = 0;
    while (std.mem.indexOfPos(u8, guide_text, fence_scan, "```cx\n")) |open_fence| {
        const code_start = open_fence + "```cx\n".len;
        const close_fence = std.mem.indexOfPos(u8, guide_text, code_start, "\n```") orelse
            return error.UnclosedCxFenceInLlmGuide;
        try cx_blocks.append(allocator, guide_text[code_start .. close_fence + 1]);
        fence_scan = close_fence + "\n```".len;
    }
    try std.testing.expect(cx_blocks.items.len >= 1);
    try cx_blocks.append(allocator, corex.CANONICAL_MAIN_CX_TEMPLATE);

    db.setSastStrict(true);

    for (cx_blocks.items, 0..) |cx_snippet, block_idx| {
        var line_it = std.mem.splitScalar(u8, cx_snippet, '\n');
        while (line_it.next()) |code_line| {
            const cols = try std.unicode.utf8CountCodepoints(code_line);
            try std.testing.expect(cols <= 100);
        }

        const snippet_fid = corex.FileId.fromInt(@intCast(900 + block_idx));
        var fmt_res = try corex.fmt_engine.formatSource(allocator, cx_snippet, snippet_fid);
        defer fmt_res.deinit(allocator);
        try std.testing.expect(!fmt_res.has_syntax_errors);
        try std.testing.expect(!fmt_res.is_changed);

        try db.setPackageSourceRoot(.root, "docs");
        try db.setFilePackageId(snippet_fid, .root);
        try db.setFilePath(snippet_fid, "docs/llm_guide_exemplar.cx");
        _ = try db.setInput(snippet_fid, cx_snippet, .low);

        var roots_buf: [4]corex.FileId = undefined;
        var roots_len: usize = 0;
        for (mount_seed_fids) |seed_fid| {
            if (roots_len + 1 < roots_buf.len) {
                roots_buf[roots_len] = seed_fid;
                roots_len += 1;
            }
        }
        roots_buf[roots_len] = snippet_fid;
        roots_len += 1;

        try db.discoverAndMountReachableUseGraph(roots_buf[0..roots_len], .{
            .io = io,
            .vfs_map = vfs_map,
            .default_durability = .low,
        });
        try db.setExplicitLintTargetFiles(&.{snippet_fid});
        _ = try db.parseCst(snippet_fid);
        _ = try db.resolveSignatures(snippet_fid);
        const proj_sink = try db.projectFileDiagnostics(snippet_fid);
        if (proj_sink.diagnostics.items.len > 0) {
            for (proj_sink.diagnostics.items) |diag_item| {
                std.debug.print(
                    "Phase 11.4d Gate 4 exemplar #{d} diagnostic [{s}]: {s}\n",
                    .{ block_idx, diag_item.code.asCodeStr(), diag_item.message },
                );
            }
        }
        try std.testing.expectEqual(@as(usize, 0), proj_sink.diagnostics.items.len);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_drift_guard_zero_colored_emojis_across_repository" {
    for ([_][]const u8{ "stage0", "core", "stdlib", "tests", "bench", "tools", "docs", "scripts", ".agents" }) |dir_name| {
        try walkDirectoryZeroBannedEmojis(std.testing.allocator, std.testing.io, dir_name);
    }
    for ([_][]const u8{ "PLAN.md", "CHANGELOG.md", "README.md", "build.zig" }) |file_name| {
        try checkFileZeroBannedEmojis(std.testing.allocator, std.testing.io, file_name);
    }
}

test "test_drift_guard_cli_subcommands_and_flags_documented_in_help" {
    var help_buf: [8192]u8 = undefined;
    var help_writer = std.Io.Writer.fixed(&help_buf);
    try router.renderHelp(&help_writer, StyleConfig.MONOCHROME);
    const help_output = help_writer.buffered();

    for (router.SUBCOMMANDS) |sub_desc| {
        try std.testing.expect(std.mem.indexOf(u8, help_output, sub_desc.name) != null);
        try std.testing.expect(std.mem.indexOf(u8, help_output, sub_desc.summary) != null);
    }
    for (router.GLOBAL_FLAGS) |flag_desc| {
        try std.testing.expect(std.mem.indexOf(u8, help_output, flag_desc.long_flag) != null);
        try std.testing.expect(std.mem.indexOf(u8, help_output, flag_desc.summary) != null);
        if (flag_desc.short_flag) |short_str| {
            try std.testing.expect(std.mem.indexOf(u8, help_output, short_str) != null);
        }
    }
}

test "test_drift_guard_diagnostic_catalog_uniqueness_and_subsystem_prefixes" {
    const catalog = diagnostic.DIAGNOSTIC_CATALOG;
    try std.testing.expect(catalog.len > 0);

    for (catalog, 0..) |entry, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(entry.code)));
        try std.testing.expectEqual(@as(usize, 5), entry.code_str.len);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);

        try std.testing.expectEqual(
            @as(u8, if (entry.default_severity == .err) 'E' else 'W'),
            entry.code_str[0],
        );
        try std.testing.expectEqual(@as(u8, '0'), entry.code_str[1]);
        try std.testing.expect(entry.code_str[2] >= '0' and entry.code_str[2] <= '5');
        try std.testing.expect(std.ascii.isDigit(entry.code_str[3]));
        try std.testing.expect(std.ascii.isDigit(entry.code_str[4]));

        var j: usize = i + 1;
        while (j < catalog.len) : (j += 1) {
            try std.testing.expect(!std.mem.eql(u8, entry.code_str, catalog[j].code_str));
        }
    }
}

test "test_drift_guard_zig_files_column_150_and_section_dividers" {
    for ([_][]const u8{ "stage0", "tests", "tools", "bench" }) |dir_name| {
        try walkZigDirectoryFormatting(std.testing.allocator, std.testing.io, dir_name);
    }
    try checkZigFileFormattingAndDividers(std.testing.allocator, std.testing.io, "build.zig");
    try checkZigFileFormattingAndDividers(std.testing.allocator, std.testing.io, "stage0/src/corex_llvm.h");
    try checkZigFileFormattingAndDividers(std.testing.allocator, std.testing.io, "stage0/src/corex_llvm.cpp");
}

test "test_drift_guard_phase1_token_kind_contiguity_and_keyword_table" {
    @setEvalBranchQuota(20_000);
    const token_enum_info = @typeInfo(TokenKind).@"enum";
    const token_values = std.enums.values(TokenKind);
    try std.testing.expectEqual(@as(usize, 123), token_enum_info.field_names.len);
    try std.testing.expectEqual(@as(usize, 123), token_values.len);
    try std.testing.expectEqual(@as(u8, 121), @backingInt(TokenKind.invalid_token));
    try std.testing.expectEqual(@as(u8, 122), @backingInt(TokenKind.eof));

    inline for (token_values, 0..) |tok_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(tok_val));
        try std.testing.expectEqual(tok_val, @as(TokenKind, @fromBackingInt(@intCast(@as(u8, @intCast(i))))));
        try std.testing.expectEqualStrings(token_enum_info.field_names[i], @tagName(tok_val));
    }

    const keys = lexer.KEYWORD_OR_PRIM_MAP.keys();
    const values = lexer.KEYWORD_OR_PRIM_MAP.values();
    try std.testing.expectEqual(@as(usize, 69), keys.len);

    var has_seen_keyword: [49]bool = @splat(false);
    var prim_count: usize = 0;
    for (values) |kind_val| {
        const backing = @backingInt(kind_val);
        if (backing < 49) {
            try std.testing.expect(!has_seen_keyword[backing]);
            has_seen_keyword[backing] = true;
        } else {
            try std.testing.expectEqual(TokenKind.prim_type, kind_val);
            prim_count += 1;
        }
    }
    for (has_seen_keyword) |has_seen| {
        try std.testing.expect(has_seen);
    }
    try std.testing.expectEqual(@as(usize, 20), prim_count);
    try std.testing.expectEqual(TokenKind.prim_type, lexer.KEYWORD_OR_PRIM_MAP.get("opaque").?);
}

test "test_drift_guard_phase2_cst_node_kind_ast_tag_and_parser_diagnostics" {
    @setEvalBranchQuota(20_000);
    // [1] Verify `CstNodeKind` enum contiguity (`0..160`, `161` variants):
    const cst_enum_info = @typeInfo(CstNodeKind).@"enum";
    const cst_values = std.enums.values(CstNodeKind);
    try std.testing.expectEqual(@as(usize, 161), cst_enum_info.field_names.len);
    try std.testing.expectEqual(@as(usize, 161), cst_values.len);
    inline for (cst_values, 0..) |cst_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(cst_val));
        try std.testing.expectEqual(cst_val, @as(CstNodeKind, @fromBackingInt(@intCast(@as(u8, @intCast(i))))));
        try std.testing.expectEqualStrings(cst_enum_info.field_names[i], @tagName(cst_val));
    }

    // [2] Verify `AstTag` enum contiguity (`0..100`, `101` variants):
    const ast_enum_info = @typeInfo(AstTag).@"enum";
    const ast_values = std.enums.values(AstTag);
    try std.testing.expectEqual(@as(usize, 101), ast_enum_info.field_names.len);
    try std.testing.expectEqual(@as(usize, 101), ast_values.len);
    inline for (ast_values, 0..) |ast_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(ast_val));
        try std.testing.expectEqual(ast_val, @as(AstTag, @fromBackingInt(@intCast(@as(u8, @intCast(i))))));
        try std.testing.expectEqualStrings(ast_enum_info.field_names[i], @tagName(ast_val));
    }

    // [3] Verify `TokenSet128` covers all 123 `TokenKind`s (`@backingInt(tok) < 128`, `5` spare bits `123..127`):
    const token_values = std.enums.values(TokenKind);
    try std.testing.expectEqual(@as(usize, 123), token_values.len);
    try std.testing.expectEqual(@as(usize, 5), 128 - token_values.len);
    var full_set = TokenSet128.EMPTY;
    for (token_values) |tok_val| {
        try std.testing.expect(@backingInt(tok_val) < 128);
        full_set = full_set.unionWith(TokenSet128.initOne(tok_val));
        try std.testing.expect(full_set.contains(tok_val));
    }

    // [4] Verify parser diagnostic codes (`E0201`, `E0202`, `E0203`, `W0201`) in `DIAGNOSTIC_CATALOG`:
    try std.testing.expectEqualStrings(
        "E0201",
        DiagnosticCode.e0201_unexpected_token.asCodeStr(),
    );
    try std.testing.expectEqualStrings(
        "E0202",
        DiagnosticCode.e0202_unclosed_delimiter.asCodeStr(),
    );
    try std.testing.expectEqualStrings(
        "E0203",
        DiagnosticCode.e0203_parse_depth_exceeded.asCodeStr(),
    );
    try std.testing.expectEqualStrings(
        "W0201",
        DiagnosticCode.w0201_non_canonical_identifier_case.asCodeStr(),
    );
}

test "test_drift_guard_phase3_query_db_fmt_engine_and_cli_flags" {
    // [1] Verify `QueryStage` 18-stage enum contiguity (`0..17`) and `query_db` layout parity:
    const stage_values = std.enums.values(corex.QueryStage);
    try std.testing.expectEqual(@as(usize, 20), stage_values.len);
    inline for (stage_values, 0..) |stage_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(stage_val));
    }
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.Revision));
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.Durability));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.Fingerprint128));
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.DefId));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.QueryKey));
    try std.testing.expectEqual(@as(usize, 40), @sizeOf(corex.MemoHeader));

    // [2] Verify `DocOp`, `GroupMode`, and 8-byte `DocInst` layout parity (`DR-14` Section 1.2 & `DR-22` §3.4):
    const doc_op_values = std.enums.values(corex.DocOp);
    try std.testing.expectEqual(@as(usize, 14), doc_op_values.len);
    try std.testing.expectEqual(@as(u8, 13), @backingInt(corex.DocOp.multiline_string));
    inline for (doc_op_values, 0..) |op_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(op_val));
    }
    const group_mode_values = std.enums.values(corex.GroupMode);
    try std.testing.expectEqual(@as(usize, 3), group_mode_values.len);
    inline for (group_mode_values, 0..) |mode_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(mode_val));
    }
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.DocInst));

    // [3] Verify `FMT_FLAGS` (`--check`, `--fix`, `--internal-core`) and `UPGRADE_FLAGS` parity in `stage0/src/cli/router.zig`:
    try std.testing.expectEqual(@as(usize, 3), router.FMT_FLAGS.len);
    try std.testing.expectEqualStrings("--check", router.FMT_FLAGS[0].long_flag);
    try std.testing.expectEqualStrings("--fix", router.FMT_FLAGS[1].long_flag);
    try std.testing.expectEqualStrings("--internal-core", router.FMT_FLAGS[2].long_flag);
    for (router.FMT_FLAGS, 0..) |fmt_flag, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(fmt_flag.id)));
        try std.testing.expect(fmt_flag.summary.len > 0);
    }

    try std.testing.expectEqual(@as(usize, 8), router.UPGRADE_FLAGS.len);
    try std.testing.expectEqualStrings("--accept-caps", router.UPGRADE_FLAGS[0].long_flag);
    try std.testing.expectEqualStrings("--check", router.UPGRADE_FLAGS[1].long_flag);
    try std.testing.expectEqualStrings("--explain", router.UPGRADE_FLAGS[2].long_flag);
    try std.testing.expectEqualStrings("--format", router.UPGRADE_FLAGS[3].long_flag);
    try std.testing.expectEqualStrings("--internal-core", router.UPGRADE_FLAGS[4].long_flag);
    try std.testing.expectEqualStrings("--list", router.UPGRADE_FLAGS[5].long_flag);
    try std.testing.expectEqualStrings("--max-errors", router.UPGRADE_FLAGS[6].long_flag);
    try std.testing.expectEqualStrings("--rule", router.UPGRADE_FLAGS[7].long_flag);
    for (router.UPGRADE_FLAGS, 0..) |upg_flag, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(upg_flag.id)));
        try std.testing.expect(upg_flag.summary.len > 0);
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.UPGRADE_FLAGS[i - 1].long_flag, upg_flag.long_flag),
            );
        }
    }
}

test "test_drift_guard_phase4_type_node_layout_type_groups_and_diagnostics" {
    // [1] Verify 14-byte SoA `TypeNode` column layout and `TypeTag` enum contiguity (`DR-04` Section 2.1):
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.TypeTag));
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.TypeFlags));
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.ParamMode));
    try std.testing.expectEqual(
        @as(usize, 14),
        @sizeOf(corex.TypeTag) + @sizeOf(corex.TypeFlags) + 3 * @sizeOf(u32),
    );

    const type_tag_values = std.enums.values(corex.TypeTag);
    inline for (type_tag_values, 0..) |tag_val, i| {
        try std.testing.expectEqual(@as(u8, @intCast(i)), @backingInt(tag_val));
    }

    // [2] Verify Constrained Type Groups in `TypeGroupMask` (`32..44`, slot `37` retired by `ADR-22D`):
    var grp_slot: u32 = 32;
    while (grp_slot <= 44) : (grp_slot += 1) {
        const grp_id = corex.TypeId.fromInt(grp_slot);
        if (grp_slot == 37) {
            try std.testing.expectEqual(corex.TypeId._retired_group_numeric, grp_id);
            try std.testing.expect(!grp_id.isBuiltinGroup());
            try std.testing.expectEqual(@as(u32, 0), corex.TypeGroupMask.forBuiltinGroup(grp_id));
        } else {
            try std.testing.expect(grp_id.isBuiltinGroup());
            try std.testing.expect(corex.TypeGroupMask.forBuiltinGroup(grp_id) != 0);
        }
    }

    // [3] Verify Phase 4 diagnostic codes (`E0400`–`E0415`, `W0401`, `W0402`, `E0502`):
    try std.testing.expectEqualStrings("E0400", DiagnosticCode.e0400_ambiguous_overload.asCodeStr());
    try std.testing.expectEqualStrings("E0401", DiagnosticCode.e0401_type_mismatch.asCodeStr());
    try std.testing.expectEqualStrings("E0402", DiagnosticCode.e0402_unsatisfied_trait_bound.asCodeStr());
    try std.testing.expectEqualStrings("E0403", DiagnosticCode.e0403_unresolved_symbol.asCodeStr());
    try std.testing.expectEqualStrings("E0404", DiagnosticCode.e0404_bind_once_group_conflict.asCodeStr());
    try std.testing.expectEqualStrings("E0405", DiagnosticCode.e0405_distinct_type_mixing.asCodeStr());
    try std.testing.expectEqualStrings("E0406", DiagnosticCode.e0406_range_refinement_violation.asCodeStr());
    try std.testing.expectEqualStrings("E0407", DiagnosticCode.e0407_invalid_contextual_variant.asCodeStr());
    try std.testing.expectEqualStrings("E0408", DiagnosticCode.e0408_duplicate_definition.asCodeStr());
    try std.testing.expectEqualStrings("E0409", DiagnosticCode.e0409_private_symbol_access.asCodeStr());
    try std.testing.expectEqualStrings("E0410", DiagnosticCode.e0410_try_outside_fallible_fn.asCodeStr());
    try std.testing.expectEqualStrings("E0411", DiagnosticCode.e0411_missing_from_error_conversion.asCodeStr());
    try std.testing.expectEqualStrings("E0412", DiagnosticCode.e0412_let_else_not_diverging.asCodeStr());
    try std.testing.expectEqualStrings("E0413", DiagnosticCode.e0413_unhandled_must_use_or_result.asCodeStr());
    try std.testing.expectEqualStrings("E0414", DiagnosticCode.e0414_bare_wildcard_result_discard.asCodeStr());
    try std.testing.expectEqualStrings("E0415", DiagnosticCode.e0415_non_exhaustive_match.asCodeStr());
    try std.testing.expectEqualStrings("W0401", DiagnosticCode.w0401_unreachable_pattern_arm.asCodeStr());
    try std.testing.expectEqualStrings("W0402", DiagnosticCode.w0402_unused_binding.asCodeStr());
    try std.testing.expectEqualStrings("E0502", DiagnosticCode.e0502_integer_constant_overflow.asCodeStr());
}

test "test_drift_guard_phase5_hir_mir_vm_opt_layouts_cli_flags_and_diagnostics" {
    // [1] Verify exact byte sizes of all canonical Phase 5 structs and handles:
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.HirTag));
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.HirFlags));
    try std.testing.expectEqual(
        @as(usize, 18),
        @sizeOf(corex.HirTag) +
            @sizeOf(corex.HirFlags) +
            @sizeOf(corex.TypeId) +
            @sizeOf(corex.TokenIndex) +
            @sizeOf(corex.HirNode.Data),
    );
    try std.testing.expectEqual(@as(usize, 20), @sizeOf(corex.HirNode));
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.BitSpec));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.LocalDecl));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.MirPlace));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.MirProjection));
    try std.testing.expectEqual(
        @as(usize, 16),
        @sizeOf(corex.MirOp) +
            @sizeOf(corex.InstFlags) +
            @sizeOf(u16) +
            @sizeOf(corex.TypeId) +
            @sizeOf(corex.MirInst.Operands),
    );
    try std.testing.expectEqual(@as(usize, 12), @sizeOf(corex.MirTerminator));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.MirBasicBlock));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.MirOutgoingEdge));
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.ComptimeAllocId));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.SymbolicPtr));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.RegSlot));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.ProvenanceEntry));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.LayoutShapeKey));

    // [2] Verify contiguity (`0..N-1`) of all Phase 5 IR and intrinsic enums:
    try expectContiguousEnum(corex.HirTag);
    try expectContiguousEnum(corex.MirOp);
    try expectContiguousEnum(corex.BinOpKind);
    try expectContiguousEnum(corex.UnaryOpKind);
    try expectContiguousEnum(corex.TerminatorKind);
    try expectContiguousEnum(corex.IntrinsicKind);

    // [3] Verify `router.COMPILE_FLAGS` alphabetical sorting, summaries, subcommand help, and `parseArgs`:
    try std.testing.expectEqual(@as(usize, 26), router.COMPILE_FLAGS.len);
    const expected_compile_flags = [_][]const u8{
        "--comptime-limit",
        "--define",
        "--dev",
        "--diff-backends",
        "--emit-c",
        "--emit-llvm",
        "--emit-obj",
        "--features",
        "--frozen",
        "--fuzz",
        "--include-dir",
        "--internal-core",
        "--lib",
        "--lib-dir",
        "--link",
        "--locked",
        "--manifest-path",
        "--max-errors",
        "--no-default-features",
        "--offline",
        "--ofmt",
        "--output",
        "--release",
        "--sast-strict",
        "--target",
        "--verify-checksums",
    };
    try std.testing.expectEqualStrings("-F", router.COMPILE_FLAGS[7].short_flag.?);
    for (router.COMPILE_FLAGS, 0..) |comp_flag, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(comp_flag.id)));
        try std.testing.expectEqualStrings(expected_compile_flags[i], comp_flag.long_flag);
        try std.testing.expect(comp_flag.summary.len > 0);
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.COMPILE_FLAGS[i - 1].long_flag, comp_flag.long_flag),
            );
        }
    }

    const expected_test_flags = [_][]const u8{
        "--check-determinism",
        "--explain",
        "--filter",
        "--format",
        "--fuzz-input",
        "--fuzz-max-len",
        "--fuzz-runs",
        "--fuzz-shrink-time",
        "--fuzz-time",
        "--fuzz-timeout",
        "--jobs",
        "--seed",
        "--sim",
        "--sim-seeds",
        "--sim-strict",
        "--update-snapshots",
    };
    const expected_bench_flags = [_][]const u8{
        "--baseline",
        "--filter",
        "--format",
        "--measurement-ms",
        "--min-iters",
        "--quick",
        "--sample-count",
        "--save-baseline",
        "--warmup-ms",
    };
    const compile_subcommands = [_]router.SubcommandId{ .bench, .build, .run, .check, .test_cmd };
    for (compile_subcommands) |sub_id| {
        var sub_help_buf: [16384]u8 = undefined;
        var sub_help_writer = std.Io.Writer.fixed(&sub_help_buf);
        try router.renderSubcommandHelp(&sub_help_writer, StyleConfig.MONOCHROME, sub_id);
        const sub_help_out = sub_help_writer.buffered();
        for (router.COMPILE_FLAGS) |comp_flag| {
            try std.testing.expect(std.mem.indexOf(u8, sub_help_out, comp_flag.long_flag) != null);
            if (comp_flag.short_flag) |short_s| {
                try std.testing.expect(std.mem.indexOf(u8, sub_help_out, short_s) != null);
            }
            try std.testing.expect(std.mem.indexOf(u8, sub_help_out, comp_flag.summary) != null);
        }

        if (sub_id == .@"test") {
            try std.testing.expectEqual(expected_test_flags.len, router.TEST_FLAGS.len);
            for (router.TEST_FLAGS, 0..) |tst_flag, i| {
                try std.testing.expectEqual(i, @as(usize, @backingInt(tst_flag.id)));
                try std.testing.expectEqualStrings(expected_test_flags[i], tst_flag.long_flag);
                try std.testing.expect(std.mem.indexOf(u8, sub_help_out, tst_flag.long_flag) != null);
                if (tst_flag.short_flag) |short_s| {
                    try std.testing.expect(std.mem.indexOf(u8, sub_help_out, short_s) != null);
                }
                try std.testing.expect(std.mem.indexOf(u8, sub_help_out, tst_flag.summary) != null);
                if (i > 0) {
                    try std.testing.expectEqual(
                        std.math.Order.lt,
                        std.mem.order(u8, router.TEST_FLAGS[i - 1].long_flag, tst_flag.long_flag),
                    );
                }
            }
            // Guard against duplicate `--fuzz` between `TEST_FLAGS` and `COMPILE_FLAGS`:
            const first_fuzz_idx = std.mem.indexOf(u8, sub_help_out, "--fuzz ").?;
            try std.testing.expect(std.mem.indexOfPos(u8, sub_help_out, first_fuzz_idx + 7, "--fuzz ") == null);
        } else if (sub_id == .bench) {
            try std.testing.expectEqual(expected_bench_flags.len, router.BENCH_FLAGS.len);
            for (router.BENCH_FLAGS, 0..) |bench_flag, i| {
                try std.testing.expectEqual(i, @as(usize, @backingInt(bench_flag.id)));
                try std.testing.expectEqualStrings(expected_bench_flags[i], bench_flag.long_flag);
                try std.testing.expect(std.mem.indexOf(u8, sub_help_out, bench_flag.long_flag) != null);
                if (bench_flag.short_flag) |short_s| {
                    try std.testing.expect(std.mem.indexOf(u8, sub_help_out, short_s) != null);
                }
                try std.testing.expect(std.mem.indexOf(u8, sub_help_out, bench_flag.summary) != null);
                if (i > 0) {
                    try std.testing.expectEqual(
                        std.math.Order.lt,
                        std.mem.order(u8, router.BENCH_FLAGS[i - 1].long_flag, bench_flag.long_flag),
                    );
                }
            }
        }

        const sub_name = sub_id.asDescriptor().name;
        var dev_sink = corex.DiagnosticSink.init(std.testing.allocator);
        defer dev_sink.deinit();
        const parsed_dev = try router.parseArgs(
            &.{ sub_name, "--dev", "--comptime-limit=250000" },
            &dev_sink,
        );
        try std.testing.expect(!dev_sink.hasErrors());
        try std.testing.expect(!parsed_dev.is_release_mode);
        try std.testing.expectEqual(@as(u64, 250_000), parsed_dev.comptime_step_limit);

        var rel_sink = corex.DiagnosticSink.init(std.testing.allocator);
        defer rel_sink.deinit();
        const parsed_rel = try router.parseArgs(
            &.{ sub_name, "--release", "--comptime-limit=500000" },
            &rel_sink,
        );
        try std.testing.expect(!rel_sink.hasErrors());
        try std.testing.expect(parsed_rel.is_release_mode);
        try std.testing.expectEqual(@as(u64, 500_000), parsed_rel.comptime_step_limit);
    }

    // [4] Verify all 11 Phase 5 diagnostic codes (`E0501`–`E0510`, `W0501`) and test suite coverage:
    const phase5_specs = [_]struct {
        /// Canonical Phase 5 `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0501_comptime_step_limit_exceeded, .expected_str = "E0501" },
        .{ .code = .e0502_integer_constant_overflow, .expected_str = "E0502" },
        .{ .code = .e0503_forbidden_comptime_operation, .expected_str = "E0503" },
        .{ .code = .e0504_comptime_out_of_bounds, .expected_str = "E0504" },
        .{ .code = .e0505_comptime_uninitialized_read, .expected_str = "E0505" },
        .{ .code = .e0506_comptime_invalid_pointer, .expected_str = "E0506" },
        .{ .code = .e0507_comptime_arithmetic_trap, .expected_str = "E0507" },
        .{ .code = .e0508_comptime_resource_limit_exceeded, .expected_str = "E0508" },
        .{ .code = .e0509_comptime_evaluation_cycle, .expected_str = "E0509" },
        .{ .code = .e0510_compile_assertion_failed, .expected_str = "E0510" },
        .{ .code = .w0501_inlining_budget_exceeded, .expected_str = "W0501" },
    };

    var tag_identifiers: [phase5_specs.len][]const u8 = undefined;
    var has_test_reference: [phase5_specs.len]bool = @splat(false);
    for (phase5_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/snapshots",
        &tag_identifiers,
        &has_test_reference,
    );
    for (has_test_reference, 0..) |has_ref, i| {
        if (!has_ref) {
            std.debug.print(
                "Phase 5 diagnostic `{s}` is not referenced in `tests/unit/` or `tests/snapshots/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_ref);
    }
}

test "test_drift_guard_phase6_sast_layouts_seams_cli_and_diagnostics" {
    // [1] Verify exact Phase 6 SAST, summary, MovePath, and Pentagon byte-layout invariants:
    try std.testing.expectEqual(@as(usize, 40), @sizeOf(corex.FnRegionSummary));
    try std.testing.expectEqual(@as(usize, 34), corex.FnRegionSummary.OBSERVABLE_SUMMARY_BYTES);
    try std.testing.expectEqual(@as(usize, 2), @sizeOf(corex.EffectCapabilityMask));
    try std.testing.expectEqual(@as(usize, 2), @sizeOf(corex.FnContractScratchMask));
    try std.testing.expectEqual(@as(usize, 12), @sizeOf(corex.WitnessCallEdge));
    try std.testing.expectEqual(@as(usize, 20), @sizeOf(corex.MovePathNode));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.Intv));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.PentagonSubRow));
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.type_system.TypeFlags));

    // [2] Verify contiguity (`0..N-1`) of Phase 6 ownership, witness, and capability-scope enums:
    try expectContiguousEnum(corex.OwnershipTier);
    try expectContiguousEnum(corex.WitnessEdgeKind);
    try expectContiguousEnum(corex.mir_sast.CapEnforcementScope);

    // [3] Verify `--sast-strict` CLI flag parsing and `DR-20` seams (`trace_sink` & `is_secret`):
    var strict_sink = corex.DiagnosticSink.init(std.testing.allocator);
    defer strict_sink.deinit();
    const parsed_strict = try router.parseArgs(&.{ "check", "--sast-strict" }, &strict_sink);
    try std.testing.expect(!strict_sink.hasErrors());
    try std.testing.expect(parsed_strict.is_sast_strict);

    var default_sink = corex.DiagnosticSink.init(std.testing.allocator);
    defer default_sink.deinit();
    const parsed_default = try router.parseArgs(&.{"check"}, &default_sink);
    try std.testing.expect(!default_sink.hasErrors());
    try std.testing.expect(!parsed_default.is_sast_strict);

    const trace_sink_layout = corex.ContextFieldLayout.fromFieldName("trace_sink");
    try std.testing.expect(trace_sink_layout != null);
    try std.testing.expectEqual(corex.ContextFieldKind.trace_sink, trace_sink_layout.?.kind);

    try std.testing.expect(!(corex.type_system.TypeFlags{}).is_secret);
    try std.testing.expect((corex.type_system.TypeFlags{ .is_secret = true }).is_secret);

    // [4] Verify all 23 Phase 6 diagnostic codes (`E03xx` & `W03xx`) and test suite coverage:
    const phase6_specs = [_]struct {
        /// Canonical Phase 6 `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0301_use_after_free, .expected_str = "E0301" },
        .{ .code = .e0302_use_after_move, .expected_str = "E0302" },
        .{ .code = .e0303_uninitialized_memory_read, .expected_str = "E0303" },
        .{ .code = .e0304_resource_or_memory_leak, .expected_str = "E0304" },
        .{ .code = .e0305_exclusivity_violation, .expected_str = "E0305" },
        .{ .code = .e0306_region_escape_violation, .expected_str = "E0306" },
        .{ .code = .e0307_static_buffer_overflow, .expected_str = "E0307" },
        .{ .code = .e0313_double_free_or_close, .expected_str = "E0313" },
        .{ .code = .e0315_wire_layout_contract_violation, .expected_str = "E0315" },
        .{ .code = .e0316_max_stack_budget_exceeded, .expected_str = "E0316" },
        .{ .code = .e0320_no_alloc_contract_violation, .expected_str = "E0320" },
        .{ .code = .e0321_no_panic_contract_violation, .expected_str = "E0321" },
        .{ .code = .e0322_no_block_contract_violation, .expected_str = "E0322" },
        .{ .code = .e0323_trait_impl_effect_escalation, .expected_str = "E0323" },
        .{ .code = .e0324_package_capability_violation, .expected_str = "E0324" },
        .{ .code = .e0325_comptime_sandbox_violation, .expected_str = "E0325" },
        .{ .code = .e0326_embed_path_escape, .expected_str = "E0326" },
        .{ .code = .e0327_forbidden_sandbox_bypass_attribute, .expected_str = "E0327" },
        .{ .code = .e0328_scratch_arena_ping_pong_conflict, .expected_str = "E0328" },
        .{ .code = .w0308_unused_region_allocation, .expected_str = "W0308" },
        .{ .code = .w0314_unproven_bounds_access, .expected_str = "W0314" },
        .{ .code = .w0329_vacated_projection_panic_abort, .expected_str = "W0329" },
        .{ .code = .w0330_ambient_dead_capability_in_dep, .expected_str = "W0330" },
    };

    var tag_identifiers: [phase6_specs.len][]const u8 = undefined;
    var has_test_reference: [phase6_specs.len]bool = @splat(false);
    for (phase6_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/snapshots",
        &tag_identifiers,
        &has_test_reference,
    );
    for (has_test_reference, 0..) |has_ref, i| {
        if (!has_ref) {
            std.debug.print(
                "Phase 6 diagnostic `{s}` is not referenced in `tests/unit/` or `tests/snapshots/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_ref);
    }

    // [5] Verify canonical intrinsic (`91`), built-in attribute, and 12-bit `DR-17` capability lookup tables:
    try expectContiguousEnum(corex.type_system.IntrinsicKind);
    try std.testing.expectEqual(
        @as(usize, 91),
        @typeInfo(corex.type_system.IntrinsicKind).@"enum".field_names.len,
    );
    try std.testing.expectEqual(
        @as(usize, 91),
        corex.type_system.INTRINSIC_NAME_MAP.keys().len,
    );
    inline for (std.enums.values(corex.type_system.IntrinsicKind)) |intrinsic_val| {
        try std.testing.expectEqual(
            intrinsic_val,
            corex.type_system.INTRINSIC_NAME_MAP.get(@tagName(intrinsic_val)).?,
        );
    }

    const required_phase6_attrs = [_][]const u8{
        "ifunc",
        "linear",
        "local",
        "max_stack",
        "no_alloc",
        "no_block",
        "no_panic",
        "secret",
        "std_cap_boundary",
        "zero_pad",
    };
    for (required_phase6_attrs) |attr_name| {
        try std.testing.expect(corex.type_system.BUILTIN_ATTRIBUTE_MAP.has(attr_name));
    }

    const canonical_caps = [_]struct {
        /// Canonical lowercase `DR-17` §2.1 capability name.
        snake_name: []const u8,
        /// Canonical `PascalCase` `DR-17` §2.1 capability name.
        pascal_name: []const u8,
        /// Expected distinct single-bit position (`0..11`).
        expected_bit: u16,
    }{
        .{ .snake_name = "fs", .pascal_name = "Fs", .expected_bit = 1 << 0 },
        .{ .snake_name = "net", .pascal_name = "Net", .expected_bit = 1 << 1 },
        .{ .snake_name = "env", .pascal_name = "Env", .expected_bit = 1 << 2 },
        .{ .snake_name = "process", .pascal_name = "Process", .expected_bit = 1 << 3 },
        .{ .snake_name = "ffi", .pascal_name = "Ffi", .expected_bit = 1 << 4 },
        .{ .snake_name = "unsafe_op", .pascal_name = "UnsafeOp", .expected_bit = 1 << 5 },
        .{ .snake_name = "alloc", .pascal_name = "Alloc", .expected_bit = 1 << 6 },
        .{ .snake_name = "may_panic", .pascal_name = "MayPanic", .expected_bit = 1 << 7 },
        .{ .snake_name = "clock", .pascal_name = "Clock", .expected_bit = 1 << 8 },
        .{ .snake_name = "entropy", .pascal_name = "Entropy", .expected_bit = 1 << 9 },
        .{ .snake_name = "blocking_sync", .pascal_name = "BlockingSync", .expected_bit = 1 << 10 },
        .{ .snake_name = "indirect_opaque", .pascal_name = "IndirectOpaque", .expected_bit = 1 << 11 },
    };
    var combined_cap_bits: u16 = 0;
    for (canonical_caps) |cap_spec| {
        try std.testing.expectEqual(
            cap_spec.expected_bit,
            corex.symbol_resolver.CAPABILITY_NAME_MAP.get(cap_spec.snake_name).?,
        );
        try std.testing.expectEqual(
            cap_spec.expected_bit,
            corex.symbol_resolver.CAPABILITY_NAME_MAP.get(cap_spec.pascal_name).?,
        );
        combined_cap_bits |= cap_spec.expected_bit;
    }
    try std.testing.expectEqual(@as(u16, 0x0FFF), combined_cap_bits);
}

test "test_drift_guard_phase7_abi_codegen_seam_layouts_and_core" {
    // [1] Verify exact Phase 7 ABI, layout, Pentagon range, loop-contract, and dev-seam byte sizes:
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.TargetSpec));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.NicheSpec));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.ResolvedTypeLayout));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.AbiParamRecipe));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.ProvenValueRange));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.mir.LoopContractMeta));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.MirBasicBlock));
    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.CxDevSeamHeader));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.CxGotSlotMeta));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.CxTypeLayoutRecord));
    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.CxReloadControlBlock));

    // [2] Verify Apple Silicon (`aarch64-macos`) `128B` (`2^7`) `@cache_aligned` layout invariant (`D-10A`).
    try std.testing.expectEqual(
        @as(u8, 7),
        corex.TargetSpec.AARCH64_MACOS.asTargetLayout().cache_line_align_log2,
    );
    try std.testing.expectEqual(
        @as(u8, 6),
        corex.TargetSpec.X86_64_LINUX.asTargetLayout().cache_line_align_log2,
    );

    // [3] Verify `stage0/src/codegen_dev_seam.zig` stays strictly `< 200` lines (`Prune-04`).
    const seam_bytes = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "stage0/src/codegen_dev_seam.zig",
        std.testing.allocator,
        .limited(1024 * 1024),
    );
    defer std.testing.allocator.free(seam_bytes);
    var seam_line_count: usize = 1;
    for (seam_bytes) |byte_val| {
        if (byte_val == '\n') seam_line_count += 1;
    }
    if (seam_bytes.len > 0 and seam_bytes[seam_bytes.len - 1] == '\n') {
        seam_line_count -= 1;
    }
    try std.testing.expect(seam_line_count < 200);

    // [4] Verify all `core/**/*.cx` and `stdlib/cx/**/*.cx` files obey `< 150` cols, 90/65-char dividers, and `corex fmt --check`:
    try walkCxDirectoryFormatting(std.testing.allocator, std.testing.io, "core", 14);
    try walkCxDirectoryFormatting(std.testing.allocator, std.testing.io, "stdlib/cx", 44);

    // [5] Verify Phase 7 diagnostics (`E0006`, `E0007`, `E0008`) and test-suite references:
    const phase7_specs = [_]struct {
        /// Canonical Phase 7 `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0006_invalid_target_triple, .expected_str = "E0006" },
        .{ .code = .e0007_codegen_backend_failure, .expected_str = "E0007" },
        .{ .code = .e0008_linker_invocation_failed, .expected_str = "E0008" },
    };

    var tag_identifiers: [phase7_specs.len][]const u8 = undefined;
    var has_test_reference: [phase7_specs.len]bool = @splat(false);
    for (phase7_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    for (has_test_reference, 0..) |has_ref, i| {
        if (!has_ref) {
            std.debug.print(
                "Phase 7 diagnostic `{s}` is not referenced in `tests/unit/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_ref);
    }
}

test "test_drift_guard_phase7_5_dr21_surface_syntax_and_diagnostics" {
    // [1] Verify retired tokens and canonical `123`-variant `TokenKind` ordinals (`DR-21`, `DR-22`, `DR-24`, `DR-26`, `DR-29`–`DR-32`):
    try std.testing.expect(!@hasField(TokenKind, "coloncolon"));
    try std.testing.expect(!@hasDecl(TokenKind, "colon_colon"));
    try std.testing.expect(!@hasField(TokenKind, "kw_ref"));
    try std.testing.expect(!@hasField(TokenKind, "ampamp"));
    try std.testing.expect(!@hasDecl(TokenKind, "amp_amp"));
    try std.testing.expectEqual(@as(u8, 15), @backingInt(TokenKind.kw_subscript));
    try std.testing.expectEqual(@as(u8, 26), @backingInt(TokenKind.kw_with));
    try std.testing.expectEqual(@as(u8, 27), @backingInt(TokenKind.kw_context));
    try std.testing.expectEqual(@as(u8, 39), @backingInt(TokenKind.kw_orelse));
    try std.testing.expectEqual(@as(u8, 40), @backingInt(TokenKind.kw_unreachable));
    try std.testing.expectEqual(@as(u8, 41), @backingInt(TokenKind.kw_yield));
    try std.testing.expectEqual(@as(u8, 57), @backingInt(TokenKind.byte_lit));
    try std.testing.expectEqual(@as(u8, 58), @backingInt(TokenKind.byte_string_lit));
    try std.testing.expectEqual(@as(u8, 59), @backingInt(TokenKind.fmt_string_lit));
    try std.testing.expectEqual(@as(u8, 72), @backingInt(TokenKind.dotdotdot));
    try std.testing.expectEqual(@as(u8, 77), @backingInt(TokenKind.colon_eq));
    try std.testing.expectEqual(@as(u8, 78), @backingInt(TokenKind.dollar));

    // [2] Verify `--internal-core` CLI flag parsing and subcommand `--help` parity across `check`, `fmt`, and `upgrade`:
    var internal_sink = corex.DiagnosticSink.init(std.testing.allocator);
    defer internal_sink.deinit();
    const parsed_internal = try router.parseArgs(&.{ "check", "--internal-core" }, &internal_sink);
    try std.testing.expect(!internal_sink.hasErrors());
    try std.testing.expect(parsed_internal.is_internal_core);

    const parsed_fmt_internal = try router.parseArgs(&.{ "fmt", "--internal-core" }, &internal_sink);
    try std.testing.expect(!internal_sink.hasErrors());
    try std.testing.expect(parsed_fmt_internal.is_internal_core);

    const parsed_upg_internal = try router.parseArgs(&.{ "upgrade", "--internal-core" }, &internal_sink);
    try std.testing.expect(!internal_sink.hasErrors());
    try std.testing.expect(parsed_upg_internal.is_internal_core);

    var fmt_help_buf: [2048]u8 = undefined;
    var fmt_help_writer = std.Io.Writer.fixed(&fmt_help_buf);
    try router.renderSubcommandHelp(&fmt_help_writer, corex.StyleConfig.MONOCHROME, .fmt);
    try std.testing.expect(std.mem.indexOf(u8, fmt_help_writer.buffered(), "--internal-core") != null);

    var upg_help_buf: [2048]u8 = undefined;
    var upg_help_writer = std.Io.Writer.fixed(&upg_help_buf);
    try router.renderSubcommandHelp(&upg_help_writer, corex.StyleConfig.MONOCHROME, .upgrade);
    try std.testing.expect(std.mem.indexOf(u8, upg_help_writer.buffered(), "--internal-core") != null);

    var default_sink = corex.DiagnosticSink.init(std.testing.allocator);
    defer default_sink.deinit();
    const parsed_default = try router.parseArgs(&.{"check"}, &default_sink);
    try std.testing.expect(!default_sink.hasErrors());
    try std.testing.expect(!parsed_default.is_internal_core);

    // [3] Verify 10-slot `ContextFieldKind` contiguity (`0..9`) and `ContextFieldLayout` lookup (`SE-08`, `DR-08`):
    try expectContiguousEnum(corex.ContextFieldKind);
    try std.testing.expectEqual(@as(usize, 10), std.enums.values(corex.ContextFieldKind).len);
    const expected_ctx_slots = [_]struct {
        /// Canonical `Context` field identifier.
        name: []const u8,
        /// Expected `ContextFieldKind` slot discriminant (`0..9`).
        kind: corex.ContextFieldKind,
    }{
        .{ .name = "allocator", .kind = .allocator },
        .{ .name = "scratch", .kind = .scratch },
        .{ .name = "rng_seed", .kind = .rng_seed },
        .{ .name = "trace_sink", .kind = .trace_sink },
        .{ .name = "temp_allocator", .kind = .temp_allocator },
        .{ .name = "logger", .kind = .logger },
        .{ .name = "diagnostics", .kind = .diagnostics },
        .{ .name = "cancel_token", .kind = .cancel_token },
        .{ .name = "reactor", .kind = .reactor },
        .{ .name = "reactor_ctx", .kind = .reactor_ctx },
    };
    for (expected_ctx_slots, 0..) |slot_spec, i| {
        const resolved = corex.ContextFieldLayout.fromFieldName(slot_spec.name);
        try std.testing.expect(resolved != null);
        try std.testing.expectEqual(slot_spec.kind, resolved.?.kind);
        try std.testing.expectEqual(@as(u8, @intCast(i)), resolved.?.slot_ordinal);
    }

    // [4] Verify all 8 `DR-21` `DiagnosticCode` tags (`251` total catalog entries) and test coverage:
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    const dr21_specs = [_]struct {
        /// Canonical Phase 7.5 `DR-21` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0112_retired_path_separator, .expected_str = "E0112" },
        .{ .code = .e0214_invalid_condition_binding, .expected_str = "E0214" },
        .{ .code = .e0215_invalid_walrus_position, .expected_str = "E0215" },
        .{ .code = .e0216_retired_if_while_let, .expected_str = "E0216" },
        .{ .code = .e0218_direct_core_import_forbidden, .expected_str = "E0218" },
        .{ .code = .e0416_invalid_dollar_length_expr, .expected_str = "E0416" },
        .{ .code = .e0418_irrefutable_is_binding, .expected_str = "E0418" },
        .{ .code = .e0419_invalid_call_arguments, .expected_str = "E0419" },
    };

    var tag_identifiers: [dr21_specs.len][]const u8 = undefined;
    var has_test_reference: [dr21_specs.len]bool = @splat(false);
    for (dr21_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/snapshots",
        &tag_identifiers,
        &has_test_reference,
    );
    for (has_test_reference, 0..) |has_ref, i| {
        if (!has_ref) {
            std.debug.print(
                "Phase 7.5 diagnostic `{s}` is not referenced in `tests/unit/` or `tests/snapshots/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_ref);
    }
}

test "test_drift_guard_phase7_6_dr22_surface_syntax_upgrade_rules_and_diagnostics" {
    // [1] Verify `UPGRADE_RULE_CATALOG` (`UR-21-00`–`UR-26-03`) contiguous parity:
    try expectContiguousEnum(corex.UpgradeRuleId);
    const upgrade_catalog = corex.upgrade_rules.UPGRADE_RULE_CATALOG;
    try std.testing.expectEqual(@as(usize, 49), upgrade_catalog.len);

    for (upgrade_catalog, 0..) |rule_desc, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(rule_desc.id)));
        try std.testing.expectEqualStrings(EXPECTED_UPGRADE_RULE_CODES[i], rule_desc.rule_code);
        try std.testing.expect(rule_desc.summary.len > 0);
        try std.testing.expectEqual(
            rule_desc.id,
            corex.upgrade_rules.lookupUpgradeRule(rule_desc.rule_code).?,
        );
        var j: usize = i + 1;
        while (j < upgrade_catalog.len) : (j += 1) {
            try std.testing.expect(!std.mem.eql(u8, rule_desc.rule_code, upgrade_catalog[j].rule_code));
        }
    }

    // [2] Verify `DR-22` built-in attributes (`builder`, `builder_item`, `cfg`, `constructor`) & `FmtSpec`:
    const required_dr22_attrs = [_][]const u8{
        "builder",
        "builder_item",
        "cfg",
        "constructor",
    };
    for (required_dr22_attrs) |attr_name| {
        try std.testing.expect(corex.type_system.BUILTIN_ATTRIBUTE_MAP.has(attr_name));
    }
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.FmtSpec));
    try std.testing.expectEqual(@as(u32, 22), corex.TypeId.opaque_ty.toU32());
    try std.testing.expectEqual(@as(u32, 45), corex.TypeId.source_loc_ty.toU32());
    try std.testing.expectEqual(@as(u32, 46), corex.TypeId.fmt_spec_ty.toU32());
    try std.testing.expectEqual(@as(u32, 47), corex.TypeId.fmt_args_ty.toU32());
    try std.testing.expectEqual(@as(u32, 48), corex.TypeId.bencher_ty.toU32());
    try std.testing.expectEqual(@as(u32, 49), corex.TypeId.task_group_base_ty.toU32());
    try std.testing.expectEqual(@as(u32, 50), corex.TypeId.task_handle_base_ty.toU32());

    // [3] Verify all 33 `DR-22` `DiagnosticCode` tags (`E0113`–`E0117`, `E0219`–`E0228`, `E0420`–`E0437`):
    const dr22_specs = [_]struct {
        /// Canonical Phase 7.6 `DR-22` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0113_retired_logical_and, .expected_str = "E0113" },
        .{ .code = .e0114_invalid_brace_escape, .expected_str = "E0114" },
        .{ .code = .e0115_multiline_string_opening, .expected_str = "E0115" },
        .{ .code = .e0116_multiline_string_indent, .expected_str = "E0116" },
        .{ .code = .e0117_non_ascii_byte_literal, .expected_str = "E0117" },
        .{ .code = .e0219_retired_logical_or, .expected_str = "E0219" },
        .{ .code = .e0220_retired_bang_prefix, .expected_str = "E0220" },
        .{ .code = .e0221_retired_mutability_or_param_mode, .expected_str = "E0221" },
        .{ .code = .e0222_chained_result_type, .expected_str = "E0222" },
        .{ .code = .e0223_retired_attribute_colon, .expected_str = "E0223" },
        .{ .code = .e0224_retired_semicolon_member_sep, .expected_str = "E0224" },
        .{ .code = .e0225_retired_noalloc_attribute, .expected_str = "E0225" },
        .{ .code = .e0226_retired_const_raw_ptr, .expected_str = "E0226" },
        .{ .code = .e0227_retired_prefix_deref, .expected_str = "E0227" },
        .{ .code = .e0228_invalid_param_zone_separator, .expected_str = "E0228" },
        .{ .code = .e0420_missing_call_site_own, .expected_str = "E0420" },
        .{ .code = .e0421_non_copy_value_parameter, .expected_str = "E0421" },
        .{ .code = .e0422_out_param_contract_violation, .expected_str = "E0422" },
        .{ .code = .e0423_invalid_bitfield_or_enum_cast, .expected_str = "E0423" },
        .{ .code = .e0424_retired_slice_field_access, .expected_str = "E0424" },
        .{ .code = .e0425_invalid_opaque_type_usage, .expected_str = "E0425" },
        .{ .code = .e0426_non_trailing_generic_default, .expected_str = "E0426" },
        .{ .code = .e0427_invalid_error_composition, .expected_str = "E0427" },
        .{ .code = .e0428_named_arg_for_positional_only, .expected_str = "E0428" },
        .{ .code = .e0429_positional_arg_for_keyword_only, .expected_str = "E0429" },
        .{ .code = .e0430_non_default_after_default_param, .expected_str = "E0430" },
        .{ .code = .e0431_invalid_format_specifier, .expected_str = "E0431" },
        .{ .code = .e0432_missing_struct_field_initializer, .expected_str = "E0432" },
        .{ .code = .e0433_inaccessible_field_or_visibility, .expected_str = "E0433" },
        .{ .code = .e0434_invalid_parallel_assign_target, .expected_str = "E0434" },
        .{ .code = .e0435_invalid_cfg_predicate, .expected_str = "E0435" },
        .{ .code = .e0436_builder_item_outside_scope, .expected_str = "E0436" },
        .{ .code = .e0437_invalid_labeled_match_continue, .expected_str = "E0437" },
    };
    try std.testing.expectEqual(@as(usize, 33), dr22_specs.len);

    var tag_identifiers: [dr22_specs.len][]const u8 = undefined;
    var has_src_reference: [dr22_specs.len]bool = @splat(false);
    var has_test_reference: [dr22_specs.len]bool = @splat(false);
    for (dr22_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "stage0/src",
        &tag_identifiers,
        &has_src_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/snapshots",
        &tag_identifiers,
        &has_test_reference,
    );
    for (0..dr22_specs.len) |i| {
        if (!has_src_reference[i]) {
            std.debug.print(
                "Phase 7.6 diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_src_reference[i]);
        if (!has_test_reference[i]) {
            std.debug.print(
                "Phase 7.6 diagnostic `{s}` is not referenced in `tests/unit/` or `tests/snapshots/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_test_reference[i]);
    }
}

test "test_drift_guard_phase8_cross_compile_ffi_async_seams_and_diagnostics" {
    // [1] Verify 11 alphabetical `router.CLI_SUBCOMMANDS` (`bench` through `upgrade`) & `TRANSLATE_C_FLAGS`:
    const expected_subcommands = [_][]const u8{
        "bench",
        "build",
        "check",
        "doc",
        "fmt",
        "init",
        "lsp",
        "run",
        "test",
        "translate-c",
        "upgrade",
    };
    try std.testing.expectEqual(@as(usize, 11), router.CLI_SUBCOMMANDS.len);
    for (router.CLI_SUBCOMMANDS, 0..) |sub_desc, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(sub_desc.id)));
        try std.testing.expectEqualStrings(expected_subcommands[i], sub_desc.name);
        try std.testing.expect(sub_desc.summary.len > 0);
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.CLI_SUBCOMMANDS[i - 1].name, sub_desc.name),
            );
        }
    }

    try std.testing.expectEqual(@as(usize, 5), router.TRANSLATE_C_FLAGS.len);
    var tc_help_buf: [2048]u8 = undefined;
    var tc_help_writer = std.Io.Writer.fixed(&tc_help_buf);
    try router.renderSubcommandHelp(&tc_help_writer, StyleConfig.MONOCHROME, .translate_c);
    const tc_help_text = tc_help_writer.buffered();
    for (router.TRANSLATE_C_FLAGS, 0..) |tc_flag, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(tc_flag.id)));
        try std.testing.expect(std.mem.indexOf(u8, tc_help_text, tc_flag.long_flag) != null);
        try std.testing.expect(std.mem.indexOf(u8, tc_help_text, tc_flag.summary) != null);
        if (tc_flag.short_flag) |short_s| {
            try std.testing.expect(std.mem.indexOf(u8, tc_help_text, short_s) != null);
        }
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.TRANSLATE_C_FLAGS[i - 1].long_flag, tc_flag.long_flag),
            );
        }
    }

    const required_phase8_attrs = [_][]const u8{
        "borrowed",
        "byte_len",
        "consumes",
        "escapes",
        "free_with",
        "link_lib",
        "may_be_null",
        "non_null",
        "not_send",
        "not_sync",
        "null_terminated",
        "out_param",
        "owned_by_caller",
        "slice_len",
        "thread_local",
        "trusted",
        "wasm_export",
        "wasm_import",
    };
    for (required_phase8_attrs) |attr_name| {
        try std.testing.expect(corex.type_system.BUILTIN_ATTRIBUTE_MAP.has(attr_name));
    }

    // [2] Verify 11 canonical `TargetSpec` entries (`@sizeOf == 4`) with 11 distinct `archOsTag()` values:
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.TargetSpec));
    try std.testing.expectEqual(@as(usize, 11), corex.TargetSpec.ALL_CANONICAL_TARGETS.len);
    for (corex.TargetSpec.ALL_CANONICAL_TARGETS, 0..) |lhs_spec, i| {
        try std.testing.expect(corex.TargetSpec.isValidTriple(lhs_spec.arch, lhs_spec.os, lhs_spec.abi));
        var j: usize = i + 1;
        while (j < corex.TargetSpec.ALL_CANONICAL_TARGETS.len) : (j += 1) {
            const rhs_spec = corex.TargetSpec.ALL_CANONICAL_TARGETS[j];
            try std.testing.expect(lhs_spec.archOsTag() != rhs_spec.archOsTag());
        }
    }

    // [3] Verify `stage0/src/sim_seam.zig` `< 250` LOC cap and binary-exact proactor & coroutine struct sizes:
    const sim_seam_bytes = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "stage0/src/sim_seam.zig",
        std.testing.allocator,
        .limited(1024 * 1024),
    );
    defer std.testing.allocator.free(sim_seam_bytes);
    var sim_line_count: usize = 1;
    for (sim_seam_bytes) |byte_val| {
        if (byte_val == '\n') sim_line_count += 1;
    }
    if (sim_seam_bytes.len > 0 and sim_seam_bytes[sim_seam_bytes.len - 1] == '\n') {
        sim_line_count -= 1;
    }
    try std.testing.expect(sim_line_count < 250);

    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.InFlightOpSlot));
    try std.testing.expectEqual(@as(usize, 64), @alignOf(corex.InFlightOpSlot));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.ReactorCqe));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.SuspendPointMeta));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.CoroFrameLayout));
    try std.testing.expectEqual(@as(usize, 8 * @sizeOf(usize)), @sizeOf(corex.sim_seam.ReactorVTable));

    const core_async_bytes = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "core/async.cx",
        std.testing.allocator,
        .limited(1024 * 1024),
    );
    defer std.testing.allocator.free(core_async_bytes);
    for ([_][]const u8{
        "pub monotonic_ns: (extern \"C\" fn(",
        "pub wall_epoch_ns: (extern \"C\" fn(",
        "pub fill_rng: (extern \"C\" fn(",
        "pub submit_io: (extern \"C\" fn(",
        "pub cancel_io: (extern \"C\" fn(",
        "pub poll_or_park: (extern \"C\" fn(",
        "pub yield_task: (extern \"C\" fn(",
        "pub buggify_gate: (extern \"C\" fn(",
    }) |vtable_field_decl| {
        try std.testing.expect(std.mem.indexOf(u8, core_async_bytes, vtable_field_decl) != null);
    }

    // [4] Verify all 8 Phase 8 `DiagnosticCode` tags (`E0009`, `E0308`–`E0312`, `E0317`, `E0438`)
    //     in `DIAGNOSTIC_CATALOG`, `stage0/src/`, and `tests/unit/`:
    const phase8_specs = [_]struct {
        /// Canonical Phase 8 `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0009_c_header_translation_failed, .expected_str = "E0009" },
        .{ .code = .e0308_unterminated_cstr_ffi, .expected_str = "E0308" },
        .{ .code = .e0309_concurrent_exclusivity_or_escape, .expected_str = "E0309" },
        .{ .code = .e0310_mismatched_ffi_deallocator, .expected_str = "E0310" },
        .{ .code = .e0311_unchecked_nullable_ffi_ptr, .expected_str = "E0311" },
        .{ .code = .e0312_unproven_ffi_slice_len, .expected_str = "E0312" },
        .{ .code = .e0317_async_inline_frame_exceeded, .expected_str = "E0317" },
        .{ .code = .e0438_await_outside_async_context, .expected_str = "E0438" },
    };
    try std.testing.expectEqual(@as(usize, 8), phase8_specs.len);

    var tag_identifiers: [phase8_specs.len][]const u8 = undefined;
    var has_src_reference: [phase8_specs.len]bool = @splat(false);
    var has_test_reference: [phase8_specs.len]bool = @splat(false);
    for (phase8_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "stage0/src",
        &tag_identifiers,
        &has_src_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    for (0..phase8_specs.len) |i| {
        if (!has_src_reference[i]) {
            std.debug.print(
                "Phase 8 diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_src_reference[i]);
        if (!has_test_reference[i]) {
            std.debug.print(
                "Phase 8 diagnostic `{s}` is not referenced in `tests/unit/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_test_reference[i]);
    }
}

test "test_drift_guard_phase9_pkg_seams_diagnostics_and_cli" {
    // [1] Verify `TokenKind` stays locked at `123` (`0..122`) and `router.SUBCOMMANDS.len` is `11`:
    try expectContiguousEnum(TokenKind);
    try std.testing.expectEqual(@as(usize, 123), std.enums.values(TokenKind).len);
    const frozen_subcommands = [_][]const u8{
        "bench",
        "build",
        "check",
        "doc",
        "fmt",
        "init",
        "lsp",
        "run",
        "test",
        "translate-c",
        "upgrade",
    };
    try std.testing.expectEqual(@as(usize, 11), router.SUBCOMMANDS.len);
    for (router.SUBCOMMANDS, 0..) |sub_desc, i| {
        try std.testing.expectEqualStrings(frozen_subcommands[i], sub_desc.name);
    }
    try expectContiguousEnum(router.CompileFlagId);
    try std.testing.expectEqual(@as(usize, 26), router.COMPILE_FLAGS.len);
    try std.testing.expectEqual(
        std.math.Order.lt,
        std.mem.order(u8, "--offline", "--ofmt"),
    );
    var pkg_cli_sink = corex.DiagnosticSink.init(std.testing.allocator);
    defer pkg_cli_sink.deinit();
    const parsed_pkg_cli = try router.parseArgs(
        &.{
            "check",
            "-F",
            "tls,simd",
            "--no-default-features",
            "--frozen",
            "--locked",
            "--offline",
            "--verify-checksums",
            "--manifest-path=ws/corex.toml",
        },
        &pkg_cli_sink,
    );
    try std.testing.expect(!pkg_cli_sink.hasErrors());
    try std.testing.expect(parsed_pkg_cli.has_no_default_features);
    try std.testing.expect(parsed_pkg_cli.is_frozen);
    try std.testing.expect(parsed_pkg_cli.is_locked);
    try std.testing.expect(parsed_pkg_cli.is_offline);
    try std.testing.expect(parsed_pkg_cli.is_verifying_checksums);
    try std.testing.expectEqualStrings("ws/corex.toml", parsed_pkg_cli.manifest_path.?);
    try std.testing.expectEqual(@as(usize, 2), parsed_pkg_cli.features.len);

    var script_cli_sink = corex.DiagnosticSink.init(std.testing.allocator);
    defer script_cli_sink.deinit();
    const parsed_script_cli = try router.parseArgs(&.{"tool.cx"}, &script_cli_sink);
    try std.testing.expect(!script_cli_sink.hasErrors());
    try std.testing.expectEqual(router.SubcommandId.run, parsed_script_cli.action.execute_subcommand.subcommand);

    // [2] Verify `pkg_conflict_seam.zig` (`<= 35` non-comment/non-blank LOC) and exact binary seam layouts:
    const conflict_seam_loc = try countNonCommentNonBlankLines(
        std.testing.allocator,
        std.testing.io,
        "stage0/src/pkg_conflict_seam.zig",
    );
    try std.testing.expect(conflict_seam_loc <= 35);
    try expectContiguousEnum(corex.IncompatKind);
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(corex.IncompatKind));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.IncompatTerm));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(corex.IncompatTerm));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.IncompatNode));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(corex.IncompatNode));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.TomlSpanAnchor));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(corex.TomlSpanAnchor));

    // [3] Verify `pkg_cxi_seam.zig` (`<= 35` non-comment/non-blank LOC) and exact `.cxi` binary record layouts:
    const cxi_seam_loc = try countNonCommentNonBlankLines(
        std.testing.allocator,
        std.testing.io,
        "stage0/src/pkg_cxi_seam.zig",
    );
    try std.testing.expect(cxi_seam_loc <= 35);
    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.CxiHeader));
    try std.testing.expectEqual(@as(usize, 8), @alignOf(corex.CxiHeader));
    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.CxiFnRecord));
    try std.testing.expectEqual(@as(usize, 8), @alignOf(corex.CxiFnRecord));
    try std.testing.expectEqual(@as(usize, 40), @sizeOf(corex.CxiTypeRecord));
    try std.testing.expectEqual(@as(usize, 8), @alignOf(corex.CxiTypeRecord));

    // [4] Verify `TomlToken`, `TomlCstNode`, `CxTreeHeader`, `CxTreeEntry`, and `SeriesKey` layouts:
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.pkg_manifest.TomlToken));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.pkg_manifest.TomlCstNode));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.vfs_sourcemap.CxTreeHeader));
    try std.testing.expectEqual(@as(usize, 8), @alignOf(corex.vfs_sourcemap.CxTreeHeader));
    try std.testing.expectEqual(@as(usize, 48), @sizeOf(corex.vfs_sourcemap.CxTreeEntry));
    try std.testing.expectEqual(@as(usize, 8), @alignOf(corex.vfs_sourcemap.CxTreeEntry));
    try std.testing.expectEqual(@as(usize, 12), @sizeOf(corex.SeriesKey));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(corex.SeriesKey));

    // [5] Verify all 7 new Phase 9 `DiagnosticCode` tags (`E0010`–`E0016`) + reused `DR-17` codes (`E0324`–`E0327`,
    //     `E0435`, `W0330`) in `DIAGNOSTIC_CATALOG`, `stage0/src/`, and `tests/unit/`:
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    try std.testing.expectEqual(
        DiagnosticCode.e0435_invalid_cfg_predicate,
        DiagnosticCode.e0435_unknown_cfg_feature,
    );
    const phase9_specs = [_]struct {
        /// Canonical Phase 9 or reused `DR-17`/`DR-22` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0010_unsatisfiable_dependency_graph, .expected_str = "E0010" },
        .{ .code = .e0011_native_links_collision, .expected_str = "E0011" },
        .{ .code = .e0012_cross_major_cxi_type_mismatch, .expected_str = "E0012" },
        .{ .code = .e0013_invalid_manifest_or_pkg_name, .expected_str = "E0013" },
        .{ .code = .e0014_lockfile_drift_or_corrupt, .expected_str = "E0014" },
        .{ .code = .e0015_cache_integrity_mismatch, .expected_str = "E0015" },
        .{ .code = .e0016_offline_or_fetch_failed, .expected_str = "E0016" },
        .{ .code = .e0324_package_capability_violation, .expected_str = "E0324" },
        .{ .code = .e0325_comptime_sandbox_violation, .expected_str = "E0325" },
        .{ .code = .e0326_embed_path_escape, .expected_str = "E0326" },
        .{ .code = .e0327_forbidden_sandbox_bypass_attribute, .expected_str = "E0327" },
        .{ .code = .e0435_invalid_cfg_predicate, .expected_str = "E0435" },
        .{ .code = .w0330_ambient_dead_capability_in_dep, .expected_str = "W0330" },
    };
    try std.testing.expectEqual(@as(usize, 13), phase9_specs.len);

    var tag_identifiers: [phase9_specs.len][]const u8 = undefined;
    var has_src_reference: [phase9_specs.len]bool = @splat(false);
    var has_test_reference: [phase9_specs.len]bool = @splat(false);
    for (phase9_specs, 0..) |spec, i| {
        const entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, entry.code_str);
        try std.testing.expect(entry.title.len > 0);
        try std.testing.expect(entry.explanation.len > 0);
        tag_identifiers[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "stage0/src",
        &tag_identifiers,
        &has_src_reference,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &tag_identifiers,
        &has_test_reference,
    );
    for (0..phase9_specs.len) |i| {
        if (!has_src_reference[i]) {
            std.debug.print(
                "Phase 9 diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_src_reference[i]);
        if (!has_test_reference[i]) {
            std.debug.print(
                "Phase 9 diagnostic `{s}` is not referenced in `tests/unit/`\n",
                .{tag_identifiers[i]},
            );
        }
        try std.testing.expect(has_test_reference[i]);
    }
}

test "test_drift_guard_phase10_tooling_lsp_check_and_upgrade" {
    // [1] Verify `DIAGNOSTIC_CATALOG` (`251` contiguous entries) and `W0202` / `W0403` coverage:
    try expectContiguousEnum(DiagnosticCode);
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    try std.testing.expectEqual(@as(usize, 251), std.enums.values(DiagnosticCode).len);

    const phase10_diag_specs = [_]struct {
        /// Canonical Phase 10 `DiagnosticCode` tag exercised by `check` and `upgrade`.
        code: DiagnosticCode,
        /// Expected 5-character CLI diagnostic code string.
        expected_str: []const u8,
    }{
        .{ .code = .w0202_non_idiomatic_construct, .expected_str = "W0202" },
        .{ .code = .w0403_deprecated_symbol, .expected_str = "W0403" },
    };
    var diag_tag_names: [phase10_diag_specs.len][]const u8 = undefined;
    var has_src_ref: [phase10_diag_specs.len]bool = @splat(false);
    var has_test_ref: [phase10_diag_specs.len]bool = @splat(false);
    for (phase10_diag_specs, 0..) |spec, i| {
        const cat_entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqual(spec.code, cat_entry.code);
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, cat_entry.code_str);
        try std.testing.expectEqual(corex.Severity.warning, cat_entry.default_severity);
        try std.testing.expect(cat_entry.title.len > 0);
        try std.testing.expect(cat_entry.explanation.len > 0);
        diag_tag_names[i] = @tagName(spec.code);
    }
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "stage0/src",
        &diag_tag_names,
        &has_src_ref,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &diag_tag_names,
        &has_test_ref,
    );
    for (0..phase10_diag_specs.len) |i| {
        try std.testing.expect(has_src_ref[i]);
        try std.testing.expect(has_test_ref[i]);
    }

    // [2] Verify `SUBCOMMANDS` (`11`), `TokenKind` (`123`), and `COMPILE_FLAGS` (`26`):
    try expectContiguousEnum(router.SubcommandId);
    try std.testing.expectEqual(@as(usize, 11), router.SUBCOMMANDS.len);
    try expectContiguousEnum(TokenKind);
    try std.testing.expectEqual(@as(usize, 123), std.enums.values(TokenKind).len);
    try expectContiguousEnum(router.CompileFlagId);
    try std.testing.expectEqual(@as(usize, 26), router.COMPILE_FLAGS.len);

    // [3] Verify `CHECK_FLAGS` (`11` sorted entries), `UPGRADE_FLAGS` (`8`), and `LSP_FLAGS` (`2`) + `--help` parity:
    try expectContiguousEnum(router.CheckFlagId);
    const expected_check_flags = [_][]const u8{
        "--caps",
        "--deny-warnings",
        "--disable",
        "--explain",
        "--explain-caps",
        "--fix",
        "--fix-code",
        "--fix-unsafe",
        "--format",
        "--only",
        "--unsafe-fixes",
    };
    try std.testing.expectEqual(@as(usize, 11), router.CHECK_FLAGS.len);
    var sub_help_buf: [8192]u8 = undefined;
    var check_help_writer = std.Io.Writer.fixed(&sub_help_buf);
    try router.renderSubcommandHelp(&check_help_writer, StyleConfig.MONOCHROME, .check);
    const check_help_text = check_help_writer.buffered();
    for (router.CHECK_FLAGS, 0..) |chk_desc, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(chk_desc.id)));
        try std.testing.expectEqualStrings(expected_check_flags[i], chk_desc.long_flag);
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.CHECK_FLAGS[i - 1].long_flag, chk_desc.long_flag),
            );
        }
        try std.testing.expect(std.mem.indexOf(u8, check_help_text, chk_desc.long_flag) != null);
        try std.testing.expect(std.mem.indexOf(u8, check_help_text, chk_desc.summary) != null);
    }

    try expectContiguousEnum(router.UpgradeFlagId);
    const expected_upgrade_flags = [_][]const u8{
        "--accept-caps",
        "--check",
        "--explain",
        "--format",
        "--internal-core",
        "--list",
        "--max-errors",
        "--rule",
    };
    try std.testing.expectEqual(@as(usize, 8), router.UPGRADE_FLAGS.len);
    var upgrade_help_writer = std.Io.Writer.fixed(&sub_help_buf);
    try router.renderSubcommandHelp(&upgrade_help_writer, StyleConfig.MONOCHROME, .upgrade);
    const upgrade_help_text = upgrade_help_writer.buffered();
    for (router.UPGRADE_FLAGS, 0..) |upg_desc, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(upg_desc.id)));
        try std.testing.expectEqualStrings(expected_upgrade_flags[i], upg_desc.long_flag);
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.UPGRADE_FLAGS[i - 1].long_flag, upg_desc.long_flag),
            );
        }
        try std.testing.expect(std.mem.indexOf(u8, upgrade_help_text, upg_desc.long_flag) != null);
        try std.testing.expect(std.mem.indexOf(u8, upgrade_help_text, upg_desc.summary) != null);
    }

    try expectContiguousEnum(router.LspFlagId);
    const expected_lsp_flags = [_][]const u8{
        "--internal-core",
        "--stdio",
    };
    try std.testing.expectEqual(@as(usize, 2), router.LSP_FLAGS.len);
    var lsp_help_writer = std.Io.Writer.fixed(&sub_help_buf);
    try router.renderSubcommandHelp(&lsp_help_writer, StyleConfig.MONOCHROME, .lsp);
    const lsp_help_text = lsp_help_writer.buffered();
    for (router.LSP_FLAGS, 0..) |lsp_desc, i| {
        try std.testing.expectEqual(i, @as(usize, @backingInt(lsp_desc.id)));
        try std.testing.expectEqualStrings(expected_lsp_flags[i], lsp_desc.long_flag);
        if (i > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, router.LSP_FLAGS[i - 1].long_flag, lsp_desc.long_flag),
            );
        }
        try std.testing.expect(std.mem.indexOf(u8, lsp_help_text, lsp_desc.long_flag) != null);
        try std.testing.expect(std.mem.indexOf(u8, lsp_help_text, lsp_desc.summary) != null);
    }

    // [4] Verify `UPGRADE_RULE_CATALOG` (`49` contiguous rules `UR-21-00`–`UR-26-03`):
    try expectContiguousEnum(corex.UpgradeRuleId);
    try std.testing.expectEqual(@as(usize, 49), corex.UPGRADE_RULE_COUNT);
    try std.testing.expectEqual(@as(usize, 49), corex.UPGRADE_RULE_CATALOG.len);
    for (corex.UPGRADE_RULE_CATALOG, 0..) |rule_desc, i| {
        try std.testing.expectEqual(i, @as(usize, rule_desc.id.asInt()));
        try std.testing.expectEqualStrings(EXPECTED_UPGRADE_RULE_CODES[i], rule_desc.rule_code);
        try std.testing.expectEqual(rule_desc.id, corex.lookupUpgradeRule(rule_desc.rule_code).?);
        try std.testing.expect(rule_desc.summary.len > 0);
    }

    // [5] Verify bounded VFS overlay and LSP untrusted-input resource caps (`AGENTS.md` §2):
    try std.testing.expectEqual(@as(usize, 256), corex.MAX_OPEN_OVERLAYS);
    try std.testing.expectEqual(@as(usize, 64 * 1024 * 1024), corex.MAX_OPEN_OVERLAY_BYTES);
    try std.testing.expectEqual(@as(usize, 8 * 1024), corex.lsp_server.MAX_LSP_HEADER_BYTES);
    try std.testing.expectEqual(@as(usize, 16 * 1024 * 1024), corex.lsp_server.MAX_LSP_CONTENT_LENGTH);
    try std.testing.expectEqual(@as(usize, 64), corex.lsp_server.MAX_LSP_JSON_DEPTH);
    try std.testing.expectEqual(@as(usize, 4096), corex.lsp_server.MAX_LSP_URI_BYTES);
    try std.testing.expectEqual(@as(usize, 512), corex.lsp_server.MAX_CLIENT_URI_MAP_ENTRIES);
    try std.testing.expectEqual(@as(usize, 1024 * 1024), corex.lsp_server.MAX_CLIENT_URI_MAP_BYTES);
    try std.testing.expectEqual(@as(usize, 64), corex.lsp_server.MAX_SEMANTIC_TOKEN_CACHE_ENTRIES);
    try std.testing.expectEqual(@as(usize, 8 * 1024 * 1024), corex.lsp_server.MAX_SEMANTIC_TOKEN_CACHE_BYTES);
}

test "test_drift_guard_phase106_dr23_diagnostics_tokens_and_upgrade_rules" {
    // [1] Verify `TokenKind` is locked at `123` variants (`5` spare bits in `TokenSet128`, `DR-26` & `DR-29`–`DR-32`):
    try expectContiguousEnum(TokenKind);
    const token_count = std.enums.values(TokenKind).len;
    try std.testing.expectEqual(@as(usize, 123), token_count);
    try std.testing.expectEqual(@as(usize, 5), 128 - token_count);
    try std.testing.expect(!@hasField(TokenKind, "kw_elif"));
    try std.testing.expect(!@hasField(TokenKind, "kw_elsif"));
    try std.testing.expect(!@hasField(TokenKind, "kw_elseif"));

    // [2] Verify all 10 `DR-23` `DiagnosticCode` tags (`251` total catalog entries) and `.err` severity:
    try expectContiguousEnum(DiagnosticCode);
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    const dr23_diag_specs = [_]struct {
        /// Canonical Phase 10.6 `DR-23` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI diagnostic code string.
        expected_str: []const u8,
    }{
        .{ .code = .e0118_block_doc_comment_forbidden, .expected_str = "E0118" },
        .{ .code = .e0229_misplaced_module_doc_comment, .expected_str = "E0229" },
        .{ .code = .e0230_unattached_doc_comment, .expected_str = "E0230" },
        .{ .code = .e0231_visibility_on_impl_block, .expected_str = "E0231" },
        .{ .code = .e0232_inline_method_in_type_decl, .expected_str = "E0232" },
        .{ .code = .e0233_invalid_elif_keyword, .expected_str = "E0233" },
        .{ .code = .e0234_non_binding_wildcard_let_var, .expected_str = "E0234" },
        .{ .code = .e0235_all_wildcard_destructuring_assign, .expected_str = "E0235" },
        .{ .code = .e0236_missing_colon_before_type, .expected_str = "E0236" },
        .{ .code = .e0439_pointless_unit_or_used_discard, .expected_str = "E0439" },
    };
    try std.testing.expectEqual(@as(usize, 10), dr23_diag_specs.len);

    var diag_tag_names: [dr23_diag_specs.len][]const u8 = undefined;
    var has_src_ref: [dr23_diag_specs.len]bool = @splat(false);
    var has_test_ref: [dr23_diag_specs.len]bool = @splat(false);
    for (dr23_diag_specs, 0..) |spec, i| {
        const cat_entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqual(spec.code, cat_entry.code);
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, cat_entry.code_str);
        try std.testing.expectEqual(corex.Severity.err, cat_entry.default_severity);
        try std.testing.expect(cat_entry.title.len > 0);
        try std.testing.expect(cat_entry.explanation.len > 0);
        diag_tag_names[i] = @tagName(spec.code);
    }
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "stage0/src",
        &diag_tag_names,
        &has_src_ref,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &diag_tag_names,
        &has_test_ref,
    );
    for (0..dr23_diag_specs.len) |i| {
        if (!has_src_ref[i]) {
            std.debug.print(
                "Phase 10.6 diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_src_ref[i]);
        if (!has_test_ref[i]) {
            std.debug.print(
                "Phase 10.6 diagnostic `{s}` is not referenced in `tests/unit/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_test_ref[i]);
    }

    // [3] Verify all 7 `DR-23` `UpgradeRuleId` entries (`UR-23-00`–`UR-23-06`) under `.dr23_phase106`:
    try expectContiguousEnum(corex.UpgradeRuleId);
    try std.testing.expectEqual(@as(usize, 49), corex.UPGRADE_RULE_COUNT);
    const dr23_rule_specs = [_]struct {
        /// Canonical `DR-23` `UpgradeRuleId` tag (`15..21`).
        id: corex.UpgradeRuleId,
        /// Expected `"UR-23-XX"` rule code string.
        rule_code: []const u8,
    }{
        .{ .id = .ur_23_00_block_doc_comments_to_line_docs, .rule_code = "UR-23-00" },
        .{ .id = .ur_23_01_doc_comment_placement_and_attachment, .rule_code = "UR-23-01" },
        .{ .id = .ur_23_02_elif_to_else_if, .rule_code = "UR-23-02" },
        .{ .id = .ur_23_03_impl_visibility_and_inline_type_methods, .rule_code = "UR-23-03" },
        .{ .id = .ur_23_04_canonical_wildcard_discard_stmt, .rule_code = "UR-23-04" },
        .{ .id = .ur_23_05_foreign_scalar_type_names, .rule_code = "UR-23-05" },
        .{ .id = .ur_23_06_missing_colon_before_type, .rule_code = "UR-23-06" },
    };
    for (dr23_rule_specs) |rule_spec| {
        const desc = corex.UPGRADE_RULE_CATALOG[rule_spec.id.asInt()];
        try std.testing.expectEqual(rule_spec.id, desc.id);
        try std.testing.expectEqualStrings(rule_spec.rule_code, desc.rule_code);
        try std.testing.expectEqual(corex.upgrade_rules.UpgradeWave.dr23_phase106, desc.wave);
        try std.testing.expectEqual(rule_spec.id, corex.lookupUpgradeRule(rule_spec.rule_code).?);
        try std.testing.expect(desc.summary.len > 0);
    }

    // [4] Verify `ADR-23D` O(1) foreign-scalar suggestion lookup tables (`DR-23` §2.1 & §3.1):
    const foreign_scalar_pairs = [_]struct {
        /// Foreign-language scalar spelling rejected as a built-in primitive.
        foreign_name: []const u8,
        /// Canonical CoreX lowercase `PRIM_TYPE` replacement.
        canonical_prim: []const u8,
    }{
        .{ .foreign_name = "U32", .canonical_prim = "u32" },
        .{ .foreign_name = "UInt32", .canonical_prim = "u32" },
        .{ .foreign_name = "Bool", .canonical_prim = "bool" },
        .{ .foreign_name = "Float64", .canonical_prim = "f64" },
        .{ .foreign_name = "USize", .canonical_prim = "usize" },
        .{ .foreign_name = "Void", .canonical_prim = "unit" },
        .{ .foreign_name = "Opaque", .canonical_prim = "opaque" },
    };
    for (foreign_scalar_pairs) |pair| {
        try std.testing.expectEqualStrings(
            pair.canonical_prim,
            corex.symbol_resolver.lookupUnambiguousForeignScalar(pair.foreign_name).?,
        );
        try std.testing.expectEqualStrings(
            pair.canonical_prim,
            corex.symbol_resolver.lookupForeignScalarHint(pair.foreign_name).?,
        );
    }
    try std.testing.expect(corex.symbol_resolver.lookupUnambiguousForeignScalar("PacketHeader") == null);
}

test "test_drift_guard_phase111b_dr24_diagnostics_tokens_and_upgrade_rules" {
    // [1] Verify `TokenKind.fmt_string_lit == 59` (`123` variants `< 128`), `TriviaKind` (`9` variants, `0` block comments),
    //     and `AstTag.fmt_string_lit`:
    try expectContiguousEnum(TokenKind);
    try std.testing.expectEqual(@as(usize, 123), std.enums.values(TokenKind).len);
    try std.testing.expectEqual(@as(u8, 59), @backingInt(TokenKind.fmt_string_lit));
    try std.testing.expectEqual(@as(u8, 122), @backingInt(TokenKind.eof));
    try std.testing.expect(!@hasField(TokenKind, "kw_then"));

    try expectContiguousEnum(corex.syntax_arenas.TriviaKind);
    try std.testing.expectEqual(@as(usize, 9), std.enums.values(corex.syntax_arenas.TriviaKind).len);
    try std.testing.expect(!@hasField(corex.syntax_arenas.TriviaKind, "block_comment"));
    try std.testing.expect(@hasField(AstTag, "fmt_string_lit"));

    // [2] Verify all 8 new `DR-24` `DiagnosticCode` tags (`251` total catalog entries) and `stage0/src` + `tests/unit` coverage:
    try expectContiguousEnum(DiagnosticCode);
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    const dr24_diag_specs = [_]struct {
        /// Canonical Phase 11.1b `DR-24` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI diagnostic code string.
        expected_str: []const u8,
        /// Expected default diagnostic severity.
        expected_sev: corex.Severity,
    }{
        .{ .code = .e0237_inline_if_missing_else, .expected_str = "E0237", .expected_sev = .err },
        .{ .code = .e0238_mixed_if_arrow_and_block, .expected_str = "E0238", .expected_sev = .err },
        .{ .code = .e0239_retired_layout_or_link_attribute, .expected_str = "E0239", .expected_sev = .err },
        .{ .code = .e0440_invalid_repr_or_inline_attribute, .expected_str = "E0440", .expected_sev = .err },
        .{ .code = .e0441_unaligned_packed_field_borrow, .expected_str = "E0441", .expected_sev = .err },
        .{ .code = .w0119_useless_format_string, .expected_str = "W0119", .expected_sev = .warning },
        .{ .code = .w0120_uninterpolated_fmt_placeholder, .expected_str = "W0120", .expected_sev = .warning },
        .{ .code = .w0333_redundant_private_contract, .expected_str = "W0333", .expected_sev = .warning },
    };

    var diag_tag_names: [dr24_diag_specs.len][]const u8 = undefined;
    var has_src_ref: [dr24_diag_specs.len]bool = @splat(false);
    var has_test_ref: [dr24_diag_specs.len]bool = @splat(false);
    for (dr24_diag_specs, 0..) |spec, i| {
        const cat_entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqual(spec.code, cat_entry.code);
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, cat_entry.code_str);
        try std.testing.expectEqual(spec.expected_sev, cat_entry.default_severity);
        try std.testing.expect(cat_entry.title.len > 0);
        try std.testing.expect(cat_entry.explanation.len > 0);
        diag_tag_names[i] = @tagName(spec.code);
    }
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "stage0/src",
        &diag_tag_names,
        &has_src_ref,
    );
    try markReferencedIdentifiersInDir(
        std.testing.allocator,
        std.testing.io,
        "tests/unit",
        &diag_tag_names,
        &has_test_ref,
    );
    for (0..dr24_diag_specs.len) |i| {
        if (!has_src_ref[i]) {
            std.debug.print(
                "Phase 11.1b diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_src_ref[i]);
        if (!has_test_ref[i]) {
            std.debug.print(
                "Phase 11.1b diagnostic `{s}` is not referenced in `tests/unit/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_test_ref[i]);
    }

    // [3] Verify all 7 `DR-24` `UpgradeRuleId` entries (`UR-24-00`–`UR-24-06`, indices `22..28`) under `.dr24_phase111b`:
    try expectContiguousEnum(corex.UpgradeRuleId);
    try std.testing.expectEqual(@as(usize, 49), corex.UPGRADE_RULE_COUNT);
    const dr24_rule_codes = [_][]const u8{
        "UR-24-00",
        "UR-24-01",
        "UR-24-02",
        "UR-24-03",
        "UR-24-04",
        "UR-24-05",
        "UR-24-06",
    };
    for (dr24_rule_codes, 0..) |expected_code, offset| {
        const rule_idx = 22 + offset;
        const desc = corex.UPGRADE_RULE_CATALOG[rule_idx];
        try std.testing.expectEqual(@as(usize, rule_idx), @as(usize, desc.id.asInt()));
        try std.testing.expectEqualStrings(expected_code, desc.rule_code);
        try std.testing.expectEqual(corex.upgrade_rules.UpgradeWave.dr24_phase111b, desc.wave);
        try std.testing.expectEqual(desc.id, corex.lookupUpgradeRule(expected_code).?);
        try std.testing.expect(desc.summary.len > 0);
    }
}

test "test_drift_guard_phase111c_dr25_lint_catalog_manifest_firewall_and_grammar" {
    // [1] Verify 64-rule dense `DIAGNOSTIC_LINT_CATALOG` bijection, category/applicability counts, and bitmask parity:
    const RuleId = diagnostic.RuleId;
    const rule_values = std.enums.values(RuleId);
    try std.testing.expectEqual(@as(usize, 64), RuleId.COUNT);
    try std.testing.expectEqual(@as(usize, 64), rule_values.len);
    try std.testing.expectEqual(@as(usize, 64), diagnostic.DIAGNOSTIC_LINT_CATALOG.len);
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(RuleId));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.lint_filter.RuleMask64));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(corex.lint_filter.EffectiveFileRules));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.lint_filter.RawLintCandidate));

    for (rule_values) |rule_val| {
        try std.testing.expect(rule_val.asInt() < 64);
        try std.testing.expectEqual(@as(u64, 0), rule_val.bit() & RuleId.RESERVED_MASK);
    }

    var cat_correctness: usize = 0;
    var cat_suspicious: usize = 0;
    var cat_clarity: usize = 0;
    var cat_style: usize = 0;
    var cat_perf: usize = 0;
    var fix_machine: usize = 0;
    var fix_unsafe: usize = 0;
    var fix_diag_only: usize = 0;
    var union_rules_mask: u64 = 0;

    for (diagnostic.DIAGNOSTIC_LINT_CATALOG, 0..) |meta, idx| {
        try std.testing.expect(meta.rule_id.asInt() < 64);
        if (idx > 0) {
            try std.testing.expect(meta.rule_id.asInt() > diagnostic.DIAGNOSTIC_LINT_CATALOG[idx - 1].rule_id.asInt());
        }
        try std.testing.expect(meta.slug.len > 0);
        try std.testing.expectEqual(meta.diag_code, meta.rule_id.asMeta().diag_code);
        try std.testing.expectEqual(meta.rule_id, meta.diag_code.asLintRuleId().?);
        try std.testing.expectEqual(@as(u64, 0), union_rules_mask & meta.rule_id.bit());
        union_rules_mask |= meta.rule_id.bit();
        switch (diagnostic.lookupLintRuleBySelector(meta.slug)) {
            .rule => |by_slug| try std.testing.expectEqual(meta.rule_id, by_slug),
            else => return error.TestUnexpectedResult,
        }
        switch (diagnostic.lookupLintRuleBySelector(meta.diag_code.asCodeStr())) {
            .rule => |by_code| try std.testing.expectEqual(meta.rule_id, by_code),
            else => return error.TestUnexpectedResult,
        }
        switch (meta.category) {
            .correctness => cat_correctness += 1,
            .suspicious => cat_suspicious += 1,
            .clarity => cat_clarity += 1,
            .style => cat_style += 1,
            .perf => cat_perf += 1,
        }
        switch (meta.default_applicability) {
            .machine_applicable => fix_machine += 1,
            .maybe_incorrect => fix_unsafe += 1,
            .unspecified, .has_placeholders => fix_diag_only += 1,
        }
    }
    try std.testing.expectEqual(@as(u64, 0xFFFF_FFFF_FFFF_FFFF), diagnostic.ALL_RULES_MASK);
    try std.testing.expectEqual(@as(u64, 0), RuleId.RESERVED_MASK);
    try std.testing.expectEqual(@as(u64, 64), @popCount(diagnostic.ALL_RULES_MASK));
    try std.testing.expectEqual(union_rules_mask, diagnostic.ALL_RULES_MASK);
    try std.testing.expectEqual(@as(u64, 0), diagnostic.ALL_RULES_MASK & RuleId.RESERVED_MASK);
    try std.testing.expectEqual(@as(usize, 8), cat_correctness);
    try std.testing.expectEqual(@as(usize, 15), cat_suspicious);
    try std.testing.expectEqual(@as(usize, 15), cat_clarity);
    try std.testing.expectEqual(@as(usize, 21), cat_style);
    try std.testing.expectEqual(@as(usize, 5), cat_perf);
    try std.testing.expectEqual(@as(usize, 40), fix_machine);
    try std.testing.expectEqual(@as(usize, 7), fix_unsafe);
    try std.testing.expectEqual(@as(usize, 17), fix_diag_only);

    // [2] Verify `FORBIDDEN_STRAY_TOOL_DOTFILES` (`10` sorted CoreX dotfiles; never `.rustfmt.toml`, Ruling 2.3):
    const stray_list = corex.pkg_manifest.FORBIDDEN_STRAY_TOOL_DOTFILES;
    try std.testing.expectEqual(@as(usize, 10), stray_list.len);
    for (stray_list, 0..) |dotfile_name, idx| {
        try std.testing.expect(!std.mem.eql(u8, dotfile_name, ".rustfmt.toml"));
        if (idx > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, stray_list[idx - 1], dotfile_name),
            );
        }
    }

    // [3] Verify `E0017`–`E0020`, `E0240`, and `W0001`–`W0004` catalog codes:
    try std.testing.expectEqualStrings("E0017", DiagnosticCode.e0017_stray_tool_config_dotfile.asCodeStr());
    try std.testing.expectEqualStrings("E0018", DiagnosticCode.e0018_forbidden_tool_config_key.asCodeStr());
    try std.testing.expectEqualStrings("E0019", DiagnosticCode.e0019_invalid_lint_rule_or_glob.asCodeStr());
    try std.testing.expectEqualStrings("E0020", DiagnosticCode.e0020_tool_setting_out_of_range.asCodeStr());
    try std.testing.expectEqualStrings("E0240", DiagnosticCode.e0240_invalid_suppression_selector.asCodeStr());
    try std.testing.expectEqualStrings("W0001", DiagnosticCode.w0001_deprecated_cli_option.asCodeStr());
    try std.testing.expectEqualStrings("W0002", DiagnosticCode.w0002_unused_suppression.asCodeStr());
    try std.testing.expectEqualStrings("W0003", DiagnosticCode.w0003_missing_suppression_reason.asCodeStr());
    try std.testing.expectEqualStrings("W0004", DiagnosticCode.w0004_prefer_expect_over_allow.asCodeStr());

    // [4] Read-only parity check against sibling `../vscode-ext-corex/syntaxes/corex.tmLanguage.json` when present:
    if (std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "../vscode-ext-corex/syntaxes/corex.tmLanguage.json",
        std.testing.allocator,
        .limited(4 * 1024 * 1024),
    )) |tml_bytes| {
        defer std.testing.allocator.free(tml_bytes);
        try std.testing.expect(std.mem.indexOf(u8, tml_bytes, "file-expect") != null);
        try std.testing.expect(std.mem.indexOf(u8, tml_bytes, "file-allow") != null);
        try std.testing.expect(std.mem.indexOf(u8, tml_bytes, "(expect|allow)") != null);
        try std.testing.expectEqual(@as(usize, 64), diagnostic.DIAGNOSTIC_LINT_CATALOG.len);
        for (diagnostic.DIAGNOSTIC_LINT_CATALOG) |meta| {
            if (std.mem.indexOf(u8, tml_bytes, meta.slug) == null) {
                std.debug.print("Missing lint slug `{s}` in `corex.tmLanguage.json`\n", .{meta.slug});
            }
            try std.testing.expect(std.mem.indexOf(u8, tml_bytes, meta.slug) != null);
        }
        const required_tml_tokens = [_][]const u8{
            "doc-structured-entries",
            "punctuation.separator.conjunction.import.corex",
            "punctuation.accessor.relative.import.corex",
            "invalid.illegal.retired-as-dot-import.corex",
        };
        for (required_tml_tokens) |req_tok| {
            try std.testing.expect(std.mem.indexOf(u8, tml_bytes, req_tok) != null);
        }
    } else |_| {}
}

test "test_drift_guard_phase111c_core_stdlib_and_comparisons_zero_warnings" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    const FileId = corex.FileId;
    const CompilerDb = corex.CompilerDb;
    const canonical_modules = corex.query_db.STD_CORE_CANONICAL_MODULES;
    try std.testing.expectEqual(@as(usize, 58), canonical_modules.len);
    try std.testing.expectEqualStrings("core/lib.cx", canonical_modules[0]);
    try std.testing.expectEqualStrings("stdlib/cx/lib.cx", canonical_modules[14]);

    // [1] Verify all 58 `STD_CORE_CANONICAL_MODULES` (`14` `core/` + `44` `stdlib/cx/`) emit 0 diagnostics under `--sast-strict`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        try db.setInternalCore(true);
        db.setSastStrict(true);

        var vfs_map = corex.VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);

        var all_fids: [canonical_modules.len]FileId = undefined;
        for (canonical_modules, 0..) |mod_path, idx| {
            const fid = try vfs_map.resolveOrCreatePath(io, mod_path, .std_core);
            _ = vfs_map.getLineIndex(fid) catch {};
            const raw_bytes = vfs_map.getFileSource(fid) orelse return error.MissingStdCoreSource;
            all_fids[idx] = fid;
            try db.setFilePackageId(fid, .std_core);
            if (std.mem.startsWith(u8, mod_path, "core/")) {
                try db.symbol_table.markCoreKernelFile(fid);
            }
            try db.setFilePath(fid, mod_path);
            _ = try db.setInput(fid, raw_bytes, .low);
        }

        const core_root_fid = all_fids[0];
        const cx_root_fid = all_fids[14];
        try db.registerRootModule("core", core_root_fid);
        try db.registerRootModule("cx", cx_root_fid);
        try db.registerCxStdlibPreludeRoot(cx_root_fid);
        try db.discoverAndMountReachableUseGraph(&all_fids, .{
            .io = io,
            .vfs_map = &vfs_map,
            .default_durability = .low,
        });
        try db.setExplicitLintTargetFiles(&all_fids);

        for (all_fids) |fid| {
            _ = try db.parseCst(fid);
        }
        for (all_fids) |fid| {
            _ = try db.resolveSignatures(fid);
        }
        for (all_fids, 0..) |fid, idx| {
            const path_label = canonical_modules[idx];
            const proj_sink = try db.projectFileDiagnostics(fid);
            if (proj_sink.diagnostics.items.len > 0) {
                for (proj_sink.diagnostics.items) |diag_item| {
                    std.debug.print(
                        "Canonical std_core zero-warning drift in `{s}` [{s}]: {s}\n",
                        .{ path_label, diag_item.code.asCodeStr(), diag_item.message },
                    );
                }
            }
            try std.testing.expectEqual(@as(usize, 0), proj_sink.diagnostics.items.len);
        }

        // [2] Verify Phase 11.3 (`STD-04`) attribute, derive, intrinsic, and `--format=csv` table parity:
        try std.testing.expect(corex.type_system.BUILTIN_ATTRIBUTE_MAP.has("bench"));
        try std.testing.expect(corex.type_system.BUILTIN_ATTRIBUTE_MAP.has("no_fuzz_instrument"));
        try std.testing.expect(corex.type_system.BUILTIN_ATTRIBUTE_MAP.has("test"));
        try std.testing.expect(corex.type_system.INTRINSIC_NAME_MAP.has("black_box"));
        try std.testing.expect(corex.type_system.INTRINSIC_NAME_MAP.has("default_init"));
        try std.testing.expect(corex.type_system.INTRINSIC_NAME_MAP.has("tls_alloc_state"));
        try std.testing.expect(corex.type_system.INTRINSIC_NAME_MAP.has("type_info_id"));
        try std.testing.expectEqual(@as(usize, 2), @sizeOf(corex.symbol_resolver.DeriveMask));
        const std04_derives = corex.symbol_resolver.DeriveMask{
            .has_arbitrary = true,
            .has_deserialize = true,
            .has_serialize = true,
        };
        try std.testing.expect(std04_derives.has_arbitrary and std04_derives.has_deserialize and std04_derives.has_serialize);

        var bench_csv_sink = corex.DiagnosticSink.init(allocator);
        defer bench_csv_sink.deinit();
        const parsed_bench_csv = try router.parseArgs(&.{ "bench", "--format=csv" }, &bench_csv_sink);
        try std.testing.expect(!bench_csv_sink.hasErrors());
        try std.testing.expectEqual(router.BenchReportFormat.csv, parsed_bench_csv.action.execute_subcommand.bench_format);

        // [3] Verify every ```cx showcase in `docs/COMPARISONS.md` formats idempotently and `/#` modules pass `CompilerDb`:
        const raw_comparisons_md = try std.Io.Dir.cwd().readFileAlloc(
            io,
            "docs/COMPARISONS.md",
            allocator,
            .limited(2 * 1024 * 1024),
        );
        defer allocator.free(raw_comparisons_md);
        var lf_buf = try std.ArrayList(u8).initCapacity(allocator, raw_comparisons_md.len);
        defer lf_buf.deinit(allocator);
        for (raw_comparisons_md) |ch| {
            if (ch != '\r') lf_buf.appendAssumeCapacity(ch);
        }
        const comparisons_md = lf_buf.items;
        try std.testing.expect(std.mem.indexOf(u8, comparisons_md, "Compiler-Integrated Linter") != null);

        var showcase_count: usize = 0;
        var checked_module_showcases: usize = 0;
        var scan_pos: usize = 0;
        while (std.mem.indexOfPos(u8, comparisons_md, scan_pos, "```cx\n")) |fence_open| {
            const block_start = fence_open + "```cx\n".len;
            const fence_close = std.mem.indexOfPos(u8, comparisons_md, block_start, "\n```") orelse
                return error.UnclosedCxCodeFenceInComparisons;
            scan_pos = fence_close + "\n```".len;
            showcase_count += 1;

            const raw_snippet = comparisons_md[block_start .. fence_close + 1];
            const snippet_fid = FileId.fromInt(@intCast(500 + showcase_count));

            var fm_arena = corex.BumpArena.init(allocator);
            defer fm_arena.deinit();
            const extracted_opt = try corex.pkg_manifest.extractScriptFrontmatter(
                &fm_arena,
                snippet_fid,
                raw_snippet,
                null,
            );
            const body_slice = if (extracted_opt) |ext|
                raw_snippet[ext.prefix_end_byte..]
            else
                raw_snippet;

            var fmt_res = try corex.fmt_engine.formatSource(allocator, body_slice, snippet_fid);
            defer fmt_res.deinit(allocator);
            if (fmt_res.has_syntax_errors or fmt_res.is_changed) {
                std.debug.print(
                    "Showcase #{d} in `docs/COMPARISONS.md` failed check (err={}, changed={}):\n{s}\n",
                    .{ showcase_count, fmt_res.has_syntax_errors, fmt_res.is_changed, fmt_res.formatted_text },
                );
            }
            try std.testing.expect(!fmt_res.has_syntax_errors);
            try std.testing.expect(!fmt_res.is_changed);

            if (std.mem.startsWith(u8, body_slice, "/#")) {
                checked_module_showcases += 1;
                try db.setPackageSourceRoot(.root, "docs");
                try db.setFilePackageId(snippet_fid, .root);
                try db.setFilePath(snippet_fid, "docs/showcase_check.cx");
                _ = try db.setInput(snippet_fid, body_slice, .low);
                try db.discoverAndMountReachableUseGraph(&.{snippet_fid}, .{
                    .io = io,
                    .vfs_map = &vfs_map,
                    .default_durability = .low,
                });
                var lint_and_snippet: [all_fids.len + 1]FileId = undefined;
                @memcpy(lint_and_snippet[0..all_fids.len], &all_fids);
                lint_and_snippet[all_fids.len] = snippet_fid;
                try db.setExplicitLintTargetFiles(&lint_and_snippet);
                _ = try db.parseCst(snippet_fid);
                _ = try db.resolveSignatures(snippet_fid);
                const sc_sink = try db.projectFileDiagnostics(snippet_fid);
                if (sc_sink.diagnostics.items.len > 0) {
                    for (sc_sink.diagnostics.items) |diag_item| {
                        std.debug.print(
                            "Showcase #{d} semantic/lint failure [{s}]: {s}\n",
                            .{ showcase_count, diag_item.code.asCodeStr(), diag_item.message },
                        );
                    }
                }
                try std.testing.expectEqual(@as(usize, 0), sc_sink.diagnostics.items.len);
            }
        }
        try std.testing.expect(showcase_count >= 13);
        try std.testing.expect(checked_module_showcases >= 4);

        try verifyPhase114dGate4ExemplarsInDb(allocator, io, &db, &vfs_map, &.{});
        has_verified_phase114d_gate4_in_shared_db = true;
    }
}

test "test_drift_guard_phase114a_dr26_dr29_dr30_dr31_dr32_surface_and_topology_lock" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Assert retired `TokenKind`, `CstNodeKind`, and `AstTag` fields no longer exist (`Zero-Legacy Firewall`):
    try std.testing.expect(!@hasField(TokenKind, "kw_mod"));
    try std.testing.expect(!@hasField(TokenKind, "arrow"));
    try std.testing.expect(!@hasField(TokenKind, "hash_soa"));
    try std.testing.expect(!@hasField(TokenKind, "pipe_gt"));

    try std.testing.expect(!@hasField(CstNodeKind, "mod_introducer"));
    try std.testing.expect(@hasField(CstNodeKind, "mod_item"));
    try std.testing.expect(@hasField(CstNodeKind, "compile_assert_item"));
    try std.testing.expect(@hasField(CstNodeKind, "with_resource_binding"));
    try std.testing.expect(!@hasField(CstNodeKind, "let_else_branch"));

    try std.testing.expect(@hasField(AstTag, "mod_decl"));
    try std.testing.expect(!@hasField(AstTag, "at_pat"));
    try std.testing.expect(@hasField(AstTag, "bind_sub_pat"));
    try std.testing.expect(@hasField(AstTag, "file_cfg_decl"));

    // [2] Verify all 31 new `Phase 11.4a` `DiagnosticCode` entries and references in `stage0/src` & `tests/`:
    try expectContiguousEnum(DiagnosticCode);
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    const phase114a_diag_specs = [_]struct {
        /// Canonical `Phase 11.4a` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI diagnostic code string.
        expected_str: []const u8,
        /// Expected default diagnostic severity.
        expected_sev: corex.Severity,
    }{
        .{ .code = .e0023_invalid_or_missing_module_file, .expected_str = "E0023", .expected_sev = .err },
        .{ .code = .e0024_module_root_escape_or_reexport_cycle, .expected_str = "E0024", .expected_sev = .err },
        .{ .code = .e0025_private_or_jailed_module_import, .expected_str = "E0025", .expected_sev = .err },
        .{ .code = .e0241_retired_eq_fn_body, .expected_str = "E0241", .expected_sev = .err },
        .{ .code = .e0242_arrow_fn_with_block, .expected_str = "E0242", .expected_sev = .err },
        .{ .code = .e0243_braced_stmt_trailing_call_or_index, .expected_str = "E0243", .expected_sev = .err },
        .{ .code = .e0244_retired_arrow_return_type, .expected_str = "E0244", .expected_sev = .err },
        .{ .code = .e0245_malformed_closure_body_delimiter, .expected_str = "E0245", .expected_sev = .err },
        .{ .code = .e0246_unparenthesized_postfix_callable_type, .expected_str = "E0246", .expected_sev = .err },
        .{ .code = .e0250_retired_mod_declaration, .expected_str = "E0250", .expected_sev = .err },
        .{ .code = .e0251_glob_import_forbidden, .expected_str = "E0251", .expected_sev = .err },
        .{ .code = .e0252_invalid_use_placement_or_alias, .expected_str = "E0252", .expected_sev = .err },
        .{ .code = .e0253_retired_use_tree_self_item, .expected_str = "E0253", .expected_sev = .err },
        .{ .code = .e0254_retired_dot_or_super_module_path, .expected_str = "E0254", .expected_sev = .err },
        .{ .code = .e0257_retired_soa_syntax, .expected_str = "E0257", .expected_sev = .err },
        .{ .code = .e0260_invalid_or_retired_control_label, .expected_str = "E0260", .expected_sev = .err },
        .{ .code = .e0261_retired_at_pattern_binding, .expected_str = "E0261", .expected_sev = .err },
        .{ .code = .e0262_retired_if_match_guard, .expected_str = "E0262", .expected_sev = .err },
        .{ .code = .e0263_retired_let_else_stmt, .expected_str = "E0263", .expected_sev = .err },
        .{ .code = .e0264_retired_pipeline_operator, .expected_str = "E0264", .expected_sev = .err },
        .{ .code = .e0442_invalid_multi_target_impl, .expected_str = "E0442", .expected_sev = .err },
        .{ .code = .e0443_duplicate_impl_target, .expected_str = "E0443", .expected_sev = .err },
        .{ .code = .e0456_invalid_control_label_target, .expected_str = "E0456", .expected_sev = .err },
        .{ .code = .e0457_refutable_let_or_mutating_guard, .expected_str = "E0457", .expected_sev = .err },
        .{ .code = .e0458_invalid_range_or_rest_pattern, .expected_str = "E0458", .expected_sev = .err },
        .{ .code = .e0459_invalid_error_capture_or_for_own, .expected_str = "E0459", .expected_sev = .err },
        .{ .code = .w0211_unit_expression_body, .expected_str = "W0211", .expected_sev = .warning },
        .{ .code = .w0216_noncanonical_import_locality, .expected_str = "W0216", .expected_sev = .warning },
        .{ .code = .w0217_intra_package_barrel_import, .expected_str = "W0217", .expected_sev = .warning },
        .{ .code = .w0220_exclusive_char_range_pattern, .expected_str = "W0220", .expected_sev = .warning },
        .{ .code = .w0221_multiline_or_pattern_guard, .expected_str = "W0221", .expected_sev = .warning },
    };
    try std.testing.expectEqual(@as(usize, 31), phase114a_diag_specs.len);

    var diag_tag_names: [phase114a_diag_specs.len][]const u8 = undefined;
    var has_src_ref: [phase114a_diag_specs.len]bool = @splat(false);
    var has_test_ref: [phase114a_diag_specs.len]bool = @splat(false);
    for (phase114a_diag_specs, 0..) |spec, i| {
        const cat_entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqual(spec.code, cat_entry.code);
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, cat_entry.code_str);
        try std.testing.expectEqual(spec.expected_sev, cat_entry.default_severity);
        try std.testing.expect(cat_entry.title.len > 0);
        try std.testing.expect(cat_entry.explanation.len > 0);
        diag_tag_names[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(allocator, io, "stage0/src", &diag_tag_names, &has_src_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/unit", &diag_tag_names, &has_test_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/compile_fail", &diag_tag_names, &has_test_ref);
    for (0..phase114a_diag_specs.len) |i| {
        if (!has_src_ref[i]) {
            std.debug.print(
                "Phase 11.4a diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_src_ref[i]);
        if (!has_test_ref[i]) {
            std.debug.print(
                "Phase 11.4a diagnostic `{s}` is not referenced in `tests/unit/` or `tests/compile_fail/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_test_ref[i]);
    }

    // [3] Verify all 20 new `Phase 11.4a` `UpgradeRuleId` entries (`indices 29..48`, `UPGRADE_RULE_COUNT == 49`):
    try expectContiguousEnum(corex.UpgradeRuleId);
    try std.testing.expectEqual(@as(usize, 49), corex.UPGRADE_RULE_COUNT);
    const UpgradeWave = corex.upgrade_rules.UpgradeWave;
    const phase114a_rule_specs = [_]struct {
        /// Canonical `Phase 11.4a` `UpgradeRuleId` tag (`29..48`).
        id: corex.UpgradeRuleId,
        /// Expected zero-based catalog index (`29..48`).
        expected_idx: u8,
        /// Expected `"UR-XX-YY"` rule code string.
        rule_code: []const u8,
        /// Expected `UpgradeWave` specification tag.
        wave: UpgradeWave,
    }{
        .{ .id = .ur_29_00_colon_return_types, .expected_idx = 29, .rule_code = "UR-29-00", .wave = .dr29_phase114a },
        .{ .id = .ur_29_01_typed_closure_fat_arrow, .expected_idx = 30, .rule_code = "UR-29-01", .wave = .dr29_phase114a },
        .{ .id = .ur_29_02_return_docstring_fat_arrow, .expected_idx = 31, .rule_code = "UR-29-02", .wave = .dr29_phase114a },
        .{ .id = .ur_30_00_relocate_mod_and_root_files, .expected_idx = 32, .rule_code = "UR-30-00", .wave = .dr30_phase114a },
        .{ .id = .ur_30_01_remove_mod_declarations, .expected_idx = 33, .rule_code = "UR-30-01", .wave = .dr30_phase114a },
        .{ .id = .ur_30_02_dual_axis_slash_module_paths, .expected_idx = 34, .rule_code = "UR-30-02", .wave = .dr30_phase114a },
        .{ .id = .ur_30_03_use_self_alias_and_flat_trees, .expected_idx = 35, .rule_code = "UR-30-03", .wave = .dr30_phase114a },
        .{ .id = .ur_30_04_expand_glob_imports, .expected_idx = 36, .rule_code = "UR-30-04", .wave = .dr30_phase114a },
        .{ .id = .ur_30_05_canonical_import_locality_and_barrels, .expected_idx = 37, .rule_code = "UR-30-05", .wave = .dr30_phase114a },
        .{ .id = .ur_31_02_hash_soa_to_at_soa, .expected_idx = 38, .rule_code = "UR-31-02", .wave = .dr31_phase114a },
        .{ .id = .ur_32_00_symmetric_caret_control_labels, .expected_idx = 39, .rule_code = "UR-32-00", .wave = .dr32_phase114a },
        .{ .id = .ur_32_01_subpattern_walrus_and_slice_rest, .expected_idx = 40, .rule_code = "UR-32-01", .wave = .dr32_phase114a },
        .{ .id = .ur_32_02_match_arm_where_guards, .expected_idx = 41, .rule_code = "UR-32-02", .wave = .dr32_phase114a },
        .{ .id = .ur_32_03_retire_let_else_guards, .expected_idx = 42, .rule_code = "UR-32-03", .wave = .dr32_phase114a },
        .{ .id = .ur_32_04_braceless_defer_with_and_for_own, .expected_idx = 43, .rule_code = "UR-32-04", .wave = .dr32_phase114a },
        .{ .id = .ur_32_05_unroll_pipeline_operator, .expected_idx = 44, .rule_code = "UR-32-05", .wave = .dr32_phase114a },
        .{ .id = .ur_26_00_fat_arrow_fn_bodies, .expected_idx = 45, .rule_code = "UR-26-00", .wave = .dr26_phase114a },
        .{ .id = .ur_26_01_merge_multi_target_impls, .expected_idx = 46, .rule_code = "UR-26-01", .wave = .dr26_phase114a },
        .{ .id = .ur_26_02_compound_overflow_assignments, .expected_idx = 47, .rule_code = "UR-26-02", .wave = .dr26_phase114a },
        .{ .id = .ur_26_03_cfg_inequality_and_linear_rest, .expected_idx = 48, .rule_code = "UR-26-03", .wave = .dr26_phase114a },
    };
    try std.testing.expectEqual(@as(usize, 20), phase114a_rule_specs.len);

    for (phase114a_rule_specs) |rule_spec| {
        try std.testing.expectEqual(rule_spec.expected_idx, rule_spec.id.asInt());
        const desc = corex.UPGRADE_RULE_CATALOG[rule_spec.expected_idx];
        try std.testing.expectEqual(rule_spec.id, desc.id);
        try std.testing.expectEqualStrings(rule_spec.rule_code, desc.rule_code);
        try std.testing.expectEqual(rule_spec.wave, desc.wave);
        try std.testing.expectEqual(rule_spec.id, corex.lookupUpgradeRule(rule_spec.rule_code).?);
        try std.testing.expect(desc.summary.len > 0);
    }

    // [4] Walk `core/` and `stdlib/cx/` asserting zero retired `mod.cx`, `index.cx`, or `root.cx` hub files exist:
    try walkDirectoryZeroRetiredHubFiles(allocator, io, "core");
    try walkDirectoryZeroRetiredHubFiles(allocator, io, "stdlib/cx");
}

test "test_drift_guard_phase114b_dr31_dr26_modal_casts_bounds_layout_and_reflection" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Assert `Phase 11.4b` AST/CST lock (`refined_type` retired; `reified_type`, `bit_field_subwidth_type`, & `tuple_struct_field` active):
    try std.testing.expect(!@hasField(AstTag, "refined_type"));
    try std.testing.expect(@hasField(AstTag, "reified_type"));
    try std.testing.expect(@hasField(AstTag, "bit_field_subwidth_type"));
    try std.testing.expect(@hasField(AstTag, "assoc_type_arg"));
    try std.testing.expect(@hasField(CstNodeKind, "tuple_struct_field"));
    try std.testing.expect(@hasField(CstNodeKind, "reified_type"));
    try std.testing.expect(@hasField(CstNodeKind, "bit_field_subwidth_type"));
    try std.testing.expectEqual(@as(usize, 49), corex.UPGRADE_RULE_COUNT);

    // [2] Verify all 21 new `Phase 11.4b` `DiagnosticCode` entries (`251` total) and references in `stage0/src/` & `tests/`:
    try expectContiguousEnum(DiagnosticCode);
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    const phase114b_diag_specs = [_]struct {
        /// Canonical `Phase 11.4b` `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI diagnostic code string.
        expected_str: []const u8,
        /// Expected default diagnostic severity.
        expected_sev: corex.Severity,
    }{
        .{ .code = .e0255_invalid_modal_cast_syntax, .expected_str = "E0255", .expected_sev = .err },
        .{ .code = .e0256_retired_bound_or_where_syntax, .expected_str = "E0256", .expected_sev = .err },
        .{ .code = .e0258_retired_distinct_or_tilde_syntax, .expected_str = "E0258", .expected_sev = .err },
        .{ .code = .e0259_retired_subscript_or_extern_static, .expected_str = "E0259", .expected_sev = .err },
        .{ .code = .e0444_reified_type_in_item_signature, .expected_str = "E0444", .expected_sev = .err },
        .{ .code = .e0445_runtime_fmt_string_to_str, .expected_str = "E0445", .expected_sev = .err },
        .{ .code = .e0446_invalid_match_ref_enum_binding, .expected_str = "E0446", .expected_sev = .err },
        .{ .code = .e0447_errdefer_in_infallible_fn, .expected_str = "E0447", .expected_sev = .err },
        .{ .code = .e0448_invalid_memory_order, .expected_str = "E0448", .expected_sev = .err },
        .{ .code = .e0449_invalid_contextual_null, .expected_str = "E0449", .expected_sev = .err },
        .{ .code = .e0450_invalid_simd_unaligned_store, .expected_str = "E0450", .expected_sev = .err },
        .{ .code = .e0451_invalid_modal_cast, .expected_str = "E0451", .expected_sev = .err },
        .{ .code = .e0452_invalid_ptr_or_bit_cast, .expected_str = "E0452", .expected_sev = .err },
        .{ .code = .e0453_invalid_bit_field_spec, .expected_str = "E0453", .expected_sev = .err },
        .{ .code = .e0454_invalid_dyn_existential, .expected_str = "E0454", .expected_sev = .err },
        .{ .code = .e0455_invalid_extern_global_access, .expected_str = "E0455", .expected_sev = .err },
        .{ .code = .e0523_invalid_comptime_reflection, .expected_str = "E0523", .expected_sev = .err },
        .{ .code = .w0212_redundant_attr_some, .expected_str = "W0212", .expected_sev = .warning },
        .{ .code = .w0218_redundant_modal_cast, .expected_str = "W0218", .expected_sev = .warning },
        .{ .code = .w0336_unreachable_errdefer, .expected_str = "W0336", .expected_sev = .warning },
        .{ .code = .w0422_redundant_bit_field_subwidth, .expected_str = "W0422", .expected_sev = .warning },
    };
    try std.testing.expectEqual(@as(usize, 21), phase114b_diag_specs.len);

    var diag_tag_names: [phase114b_diag_specs.len][]const u8 = undefined;
    var has_src_ref: [phase114b_diag_specs.len]bool = @splat(false);
    var has_test_ref: [phase114b_diag_specs.len]bool = @splat(false);
    for (phase114b_diag_specs, 0..) |spec, i| {
        const cat_entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqual(spec.code, cat_entry.code);
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, cat_entry.code_str);
        try std.testing.expectEqual(spec.expected_sev, cat_entry.default_severity);
        try std.testing.expect(cat_entry.title.len > 0);
        try std.testing.expect(cat_entry.explanation.len > 0);
        diag_tag_names[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(allocator, io, "stage0/src", &diag_tag_names, &has_src_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/unit", &diag_tag_names, &has_test_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/compile_fail", &diag_tag_names, &has_test_ref);
    for (0..phase114b_diag_specs.len) |i| {
        if (!has_src_ref[i]) {
            std.debug.print(
                "Phase 11.4b diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_src_ref[i]);
        if (!has_test_ref[i]) {
            std.debug.print(
                "Phase 11.4b diagnostic `{s}` is not referenced in `tests/unit/` or `tests/compile_fail/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_test_ref[i]);
    }
}

test "test_drift_guard_phase114c_dr27_dr29_dr33_doc_ast_layouts_and_diagnostics" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Verify `TokenKind` stays locked at `123` (`5` spare bits in `TokenSet128`, `DR-27` & `DR-33`)
    //     and `DocAst` SoA binary layouts (`DocBlock == 32 B`, `DocLineSpan == 12 B`, `DocEntry == 24 B`, `DocLinkSpan == 16 B`):
    try expectContiguousEnum(TokenKind);
    try std.testing.expectEqual(@as(usize, 123), std.enums.values(TokenKind).len);
    try expectContiguousEnum(corex.doc_ast.DocEntryKind);
    try std.testing.expectEqual(@as(usize, 6), std.enums.values(corex.doc_ast.DocEntryKind).len);
    try expectContiguousEnum(corex.doc_ast.ForeignRecoveryKind);
    try std.testing.expectEqual(@as(usize, 8), std.enums.values(corex.doc_ast.ForeignRecoveryKind).len);

    try std.testing.expectEqual(@as(usize, 4), @sizeOf(corex.doc_ast.DocBlockId));
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(corex.doc_ast.DocBlock));
    try std.testing.expectEqual(@as(usize, 12), @sizeOf(corex.doc_ast.DocLineSpan));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(corex.doc_ast.DocEntry));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.doc_ast.DocLinkSpan));

    // [2] Verify all 10 `Phase 11.4c` (`DR-27`) `DiagnosticCode` entries (`251` total post-`Phase 11.4h`, `RuleId 47..56`)
    //     and references across `stage0/src/` & `tests/`:
    try expectContiguousEnum(DiagnosticCode);
    try std.testing.expectEqual(@as(usize, 251), diagnostic.DIAGNOSTIC_CATALOG.len);
    const phase114c_diag_specs = [_]struct {
        /// Canonical `Phase 11.4c` (`DR-27`) `DiagnosticCode` tag.
        code: DiagnosticCode,
        /// Expected 5-character CLI diagnostic code string.
        expected_str: []const u8,
        /// Expected dense `RuleId` bit index (`47..56`).
        expected_rule_bit: u8,
    }{
        .{ .code = .w0213_duplicate_doc_entry, .expected_str = "W0213", .expected_rule_bit = 47 },
        .{ .code = .w0214_redundant_doc_type, .expected_str = "W0214", .expected_rule_bit = 48 },
        .{ .code = .w0215_non_canonical_doc_order, .expected_str = "W0215", .expected_rule_bit = 49 },
        .{ .code = .w0415_unknown_doc_param, .expected_str = "W0415", .expected_rule_bit = 50 },
        .{ .code = .w0416_partial_doc_params, .expected_str = "W0416", .expected_rule_bit = 51 },
        .{ .code = .w0417_invalid_doc_marker, .expected_str = "W0417", .expected_rule_bit = 52 },
        .{ .code = .w0418_unknown_doc_error_variant, .expected_str = "W0418", .expected_rule_bit = 53 },
        .{ .code = .w0419_unsorted_doc_error_variants, .expected_str = "W0419", .expected_rule_bit = 54 },
        .{ .code = .w0420_missing_unsafe_doc, .expected_str = "W0420", .expected_rule_bit = 55 },
        .{ .code = .w0421_broken_doc_link, .expected_str = "W0421", .expected_rule_bit = 56 },
    };
    try std.testing.expectEqual(@as(usize, 10), phase114c_diag_specs.len);

    var diag_tag_names: [phase114c_diag_specs.len][]const u8 = undefined;
    var has_src_ref: [phase114c_diag_specs.len]bool = @splat(false);
    var has_test_ref: [phase114c_diag_specs.len]bool = @splat(false);
    for (phase114c_diag_specs, 0..) |spec, i| {
        const cat_entry = diagnostic.DIAGNOSTIC_CATALOG[@backingInt(spec.code)];
        try std.testing.expectEqual(spec.code, cat_entry.code);
        try std.testing.expectEqualStrings(spec.expected_str, spec.code.asCodeStr());
        try std.testing.expectEqualStrings(spec.expected_str, cat_entry.code_str);
        try std.testing.expectEqual(corex.Severity.warning, cat_entry.default_severity);
        try std.testing.expectEqual(spec.expected_rule_bit, spec.code.asLintRuleId().?.asInt());
        try std.testing.expect(cat_entry.title.len > 0);
        try std.testing.expect(cat_entry.explanation.len > 0);
        diag_tag_names[i] = @tagName(spec.code);
    }

    try markReferencedIdentifiersInDir(allocator, io, "stage0/src", &diag_tag_names, &has_src_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/unit", &diag_tag_names, &has_test_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/compile_fail", &diag_tag_names, &has_test_ref);
    for (0..phase114c_diag_specs.len) |i| {
        if (!has_src_ref[i]) {
            std.debug.print(
                "Phase 11.4c diagnostic `{s}` is not referenced in `stage0/src/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_src_ref[i]);
        if (!has_test_ref[i]) {
            std.debug.print(
                "Phase 11.4c diagnostic `{s}` is not referenced in `tests/unit/` or `tests/compile_fail/`\n",
                .{diag_tag_names[i]},
            );
        }
        try std.testing.expect(has_test_ref[i]);
    }
}

test "test_drift_guard_phase114d_dr28_llm_guide_cxd_layouts_and_cli_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Gate 1 (`DR-28` §3.1): Raw-DEFLATE `.rodata` (`<= 4096 B`), byte-exact inflation, & BPE budget (`1800..=2500`):
    try std.testing.expect(corex.EMBEDDED_LLM_GUIDE_DEFLATE.len > 0);
    try std.testing.expect(corex.EMBEDDED_LLM_GUIDE_DEFLATE.len <= 4096);

    var inflated_buf = std.Io.Writer.Allocating.init(allocator);
    defer inflated_buf.deinit();
    try corex.doc_engine.writeEmbeddedLlmGuide(&inflated_buf.writer);

    const raw_guide = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "docs/llm_guide.md",
        allocator,
        .limited(256 * 1024),
    );
    defer allocator.free(raw_guide);

    var lf_guide: std.ArrayListUnmanaged(u8) = .empty;
    defer lf_guide.deinit(allocator);
    try lf_guide.ensureTotalCapacity(allocator, raw_guide.len);
    for (raw_guide) |byte_val| {
        if (byte_val != '\r') lf_guide.appendAssumeCapacity(byte_val);
    }
    const guide_text = lf_guide.items;
    try std.testing.expectEqualStrings(guide_text, inflated_buf.written());

    const guide_bpe_tokens = corex.doc_engine.estimateCalibratedBpeTokens(guide_text);
    try std.testing.expect(guide_bpe_tokens >= 1800 and guide_bpe_tokens <= 2500);

    // [2] Gate 2 (`DR-28` §3.1): Typography & Zero-Scaffolding (`0` `\t`, `0` `\r`, `0` `U+2014`, `0` `...`, `0` emojis, `0` tags):
    try std.testing.expect(std.mem.indexOfScalar(u8, guide_text, '\t') == null);
    try std.testing.expect(std.mem.indexOfScalar(u8, guide_text, '\r') == null);
    try std.testing.expect(std.mem.indexOfScalar(u8, inflated_buf.written(), '\r') == null);
    try std.testing.expect(std.mem.indexOf(u8, guide_text, "\xE2\x80\x94") == null);
    try std.testing.expect(std.mem.indexOf(u8, guide_text, "...") == null);
    try std.testing.expect(!style.hasBannedEmoji(guide_text));
    for ([_][]const u8{ "DR-", "SW-", "ADR-", "RDG-", "STD-" }) |tag_prefix| {
        var tag_pos: usize = 0;
        while (std.mem.indexOfPos(u8, guide_text, tag_pos, tag_prefix)) |found_idx| {
            const after_idx = found_idx + tag_prefix.len;
            try std.testing.expect(after_idx >= guide_text.len or !std.ascii.isDigit(guide_text[after_idx]));
            tag_pos = after_idx;
        }
    }

    // [3] Gate 3 (`DR-28` §3.1): Bidirectional Compiler Table & Negative-Transfer Contrast Table Parity:
    const sec1_idx = std.mem.indexOf(u8, guide_text, "## 1. Agent CLI Workflow").?;
    const sec2_idx = std.mem.indexOf(u8, guide_text, "## 2. Negative-Transfer Contrast Table").?;
    const sec3_idx = std.mem.indexOf(u8, guide_text, "## 3. Lexical, MVS & `/|` Rules").?;
    const sec4_idx = std.mem.indexOf(u8, guide_text, "## 4. Canonical CoreX v1.0 Exemplars").?;
    try std.testing.expect(sec1_idx < sec2_idx and sec2_idx < sec3_idx and sec3_idx < sec4_idx);

    const sec2_text = guide_text[sec2_idx..sec3_idx];
    const sec3_text = guide_text[sec3_idx..sec4_idx];

    const retired_always_patterns = [_][]const u8{
        "use a.{B}",
        "as a.{B, C}",
        "{self,",
        "->",
        "/| ->",
        "/\\| ->",
        "/| =>",
        "/\\| =>",
        "let mut",
        "Vec<",
        "distinct",
        "#soa",
    };
    var contrast_row_count: usize = 0;
    var sec2_lines = std.mem.splitScalar(u8, sec2_text, '\n');
    while (sec2_lines.next()) |row_line| {
        if (std.mem.startsWith(u8, row_line, "| ") and
            !std.mem.startsWith(u8, row_line, "| Domain |") and
            !std.mem.startsWith(u8, row_line, "| :-"))
        {
            var row_cols: [8][]const u8 = undefined;
            const col_count = splitMarkdownTableRowUnescapedPipes(row_line, &row_cols);
            try std.testing.expectEqual(@as(usize, 3), col_count);
            try std.testing.expect(row_cols[0].len > 0 and row_cols[1].len > 0 and row_cols[2].len > 0);
            for (retired_always_patterns) |retired_pat| {
                if (std.mem.indexOf(u8, row_cols[2], retired_pat) != null) {
                    std.debug.print(
                        "Phase 11.4d Gate 3 retired syntax `{s}` in Column 3 (`ALWAYS Write`): `{s}`\n",
                        .{ retired_pat, row_cols[2] },
                    );
                    return error.RetiredSyntaxInAlwaysWriteColumn;
                }
            }
            contrast_row_count += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 13), contrast_row_count);
    try std.testing.expect(std.mem.indexOf(u8, sec2_text, "use cx/fs.File") != null);
    try std.testing.expect(std.mem.indexOf(u8, sec2_text, "& .") != null);
    try std.testing.expect(std.mem.indexOf(u8, sec2_text, "{ return x; }") != null);

    // Bidirectional exact set equality across `Scalars`, `Groups`, `MemoryOrder`, and `/|` sigils:
    const scalars_hdr = "Scalars:";
    const groups_hdr = ". Groups:";
    const mem_order_hdr = ". `MemoryOrder`:";
    const sigils_hdr = "`/|` sigils:";
    const links_hdr = " (links:";

    const scalars_start = (std.mem.indexOf(u8, sec3_text, scalars_hdr) orelse
        return error.MissingScalarsClause) + scalars_hdr.len;
    const groups_marker = std.mem.indexOfPos(u8, sec3_text, scalars_start, groups_hdr) orelse
        return error.MissingGroupsClause;
    const groups_start = groups_marker + groups_hdr.len;
    const mem_order_marker = std.mem.indexOfPos(u8, sec3_text, groups_start, mem_order_hdr) orelse
        return error.MissingMemoryOrderClause;
    const mem_order_start = mem_order_marker + mem_order_hdr.len;
    const mem_order_end = std.mem.indexOfPos(u8, sec3_text, mem_order_start, ".\n") orelse
        return error.MissingMemoryOrderClauseEnd;
    const sigils_start = (std.mem.indexOfPos(u8, sec3_text, mem_order_end, sigils_hdr) orelse
        return error.MissingDocSigilsClause) + sigils_hdr.len;
    const sigils_end = std.mem.indexOfPos(u8, sec3_text, sigils_start, links_hdr) orelse
        return error.MissingDocSigilsClauseEnd;

    var canonical_prims: [20][]const u8 = undefined;
    var prim_len: usize = 0;
    for (lexer.KEYWORD_OR_PRIM_MAP.keys(), lexer.KEYWORD_OR_PRIM_MAP.values()) |kw_key, kw_kind| {
        if (kw_kind == .prim_type) {
            try std.testing.expect(prim_len < canonical_prims.len);
            canonical_prims[prim_len] = kw_key;
            prim_len += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 20), prim_len);
    try expectExactBacktickSetParity(
        allocator,
        "Scalars",
        sec3_text[scalars_start..groups_marker],
        canonical_prims[0..prim_len],
    );

    var canonical_groups: [13][]const u8 = undefined;
    var group_len: usize = 0;
    for (corex.symbol_resolver.BUILTIN_TYPES_AND_GROUPS) |builtin_entry| {
        if (builtin_entry.is_group) {
            try std.testing.expect(builtin_entry.type_id.isBuiltinGroup());
            try std.testing.expect(group_len < canonical_groups.len);
            canonical_groups[group_len] = builtin_entry.name;
            group_len += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 13), group_len);
    try expectExactBacktickSetParity(
        allocator,
        "Groups",
        sec3_text[groups_start..mem_order_marker],
        canonical_groups[0..group_len],
    );

    const canonical_mem_orders = [_][]const u8{ "Relaxed", "Acquire", "Release", "AcqRel", "SeqCst" };
    try expectExactBacktickSetParity(
        allocator,
        "MemoryOrder",
        sec3_text[mem_order_start..mem_order_end],
        &canonical_mem_orders,
    );

    try std.testing.expectEqual(
        @as(usize, 6),
        std.enums.values(corex.doc_ast.DocEntryKind).len,
    );
    const canonical_doc_sigils = [_][]const u8{ ": param:", "=", "! Variant:", "?", "unsafe:" };
    try expectExactBacktickSetParity(
        allocator,
        "/| sigils",
        sec3_text[sigils_start..sigils_end],
        &canonical_doc_sigils,
    );

    // [4] Gate 4 (`DR-28` §3.1): `corex fmt` Idempotency (`<= 100` cols) + `CompilerDb` `--sast-strict` Zero-Warning Check:
    var saw_stdlib_test_cx = false;
    for (corex.query_db.STD_CORE_CANONICAL_MODULES) |mod_path| {
        if (std.mem.eql(u8, mod_path, "stdlib/cx/test.cx")) {
            saw_stdlib_test_cx = true;
            break;
        }
    }
    try std.testing.expect(saw_stdlib_test_cx);

    var cx_blocks: std.ArrayListUnmanaged([]const u8) = .empty;
    defer cx_blocks.deinit(allocator);
    {
        var fence_scan: usize = 0;
        while (std.mem.indexOfPos(u8, guide_text, fence_scan, "```cx\n")) |open_fence| {
            const code_start = open_fence + "```cx\n".len;
            const close_fence = std.mem.indexOfPos(u8, guide_text, code_start, "\n```") orelse
                return error.UnclosedCxFenceInLlmGuide;
            try cx_blocks.append(allocator, guide_text[code_start .. close_fence + 1]);
            fence_scan = close_fence + "\n```".len;
        }
        try std.testing.expect(cx_blocks.items.len >= 1);
        try cx_blocks.append(allocator, corex.CANONICAL_MAIN_CX_TEMPLATE);

        for (cx_blocks.items, 0..) |cx_snippet, block_idx| {
            var line_it = std.mem.splitScalar(u8, cx_snippet, '\n');
            while (line_it.next()) |code_line| {
                const cols = try std.unicode.utf8CountCodepoints(code_line);
                try std.testing.expect(cols <= 100);
            }
            const snippet_fid = corex.FileId.fromInt(@intCast(900 + block_idx));
            var fmt_res = try corex.fmt_engine.formatSource(allocator, cx_snippet, snippet_fid);
            defer fmt_res.deinit(allocator);
            try std.testing.expect(!fmt_res.has_syntax_errors);
            try std.testing.expect(!fmt_res.is_changed);
        }
    }

    if (!has_verified_phase114d_gate4_in_shared_db) {
        try checkCxFileFormattingAndDividers(allocator, io, "stdlib/cx/test.cx");
        var db = try corex.CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = corex.VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);

        const core_fid = try vfs_map.resolveOrCreatePath(io, "core/lib.cx", .std_core);
        _ = vfs_map.getLineIndex(core_fid) catch {};
        const core_src = vfs_map.getFileSource(core_fid) orelse return error.MissingStdCoreSource;
        try db.setFilePackageId(core_fid, .std_core);
        try db.symbol_table.markCoreKernelFile(core_fid);
        try db.setFilePath(core_fid, "core/lib.cx");
        _ = try db.setInput(core_fid, core_src, .high);

        const cx_fid = try vfs_map.resolveOrCreatePath(io, "stdlib/cx/lib.cx", .std_core);
        _ = vfs_map.getLineIndex(cx_fid) catch {};
        const cx_src = vfs_map.getFileSource(cx_fid) orelse return error.MissingStdCoreSource;
        try db.setFilePackageId(cx_fid, .std_core);
        try db.setFilePath(cx_fid, "stdlib/cx/lib.cx");
        _ = try db.setInput(cx_fid, cx_src, .high);

        try db.registerRootModule("core", core_fid);
        try db.registerRootModule("cx", cx_fid);
        try db.registerCxStdlibPreludeRoot(cx_fid);

        try verifyPhase114dGate4ExemplarsInDb(allocator, io, &db, &vfs_map, &.{ core_fid, cx_fid });
    }

    // [5] Gate 5 (`DR-28` §3.1): CLI Flag Parity, `.cxd` Layouts, `E0021`/`E0022`, & 251-Code `--explain` Completeness:
    var dry_run_cmd_count: usize = 0;
    {
        var cursor: usize = 0;
        while (std.mem.indexOfScalarPos(u8, guide_text[0..sec4_idx], cursor, '`')) |open_tick| {
            const close_tick = std.mem.indexOfScalarPos(u8, guide_text[0..sec4_idx], open_tick + 1, '`') orelse break;
            const span_text = guide_text[open_tick + 1 .. close_tick];
            cursor = close_tick + 1;
            if (!std.mem.startsWith(u8, span_text, "corex ")) continue;

            var argv_buf: [16][]const u8 = undefined;
            var arg_count: usize = 0;
            var tok_it = std.mem.tokenizeScalar(u8, span_text["corex ".len..], ' ');
            while (tok_it.next()) |arg_tok| {
                try std.testing.expect(arg_count < argv_buf.len);
                argv_buf[arg_count] = arg_tok;
                arg_count += 1;
            }
            try std.testing.expect(arg_count >= 1);

            var cli_sink = corex.DiagnosticSink.init(allocator);
            defer cli_sink.deinit();
            const parsed = try router.parseArgs(argv_buf[0..arg_count], &cli_sink);
            try std.testing.expect(!cli_sink.hasErrors());
            try std.testing.expect(parsed.action == .execute_subcommand);
            switch (parsed.action.execute_subcommand.subcommand) {
                .doc => try validateGuideDocSubcommandArgs(parsed.raw_subcommand_args),
                .init => try validateGuideInitSubcommandArgs(parsed.raw_subcommand_args),
                else => {},
            }
            dry_run_cmd_count += 1;
        }
    }
    try std.testing.expect(dry_run_cmd_count >= 14);

    try expectContiguousEnum(router.BuildFlagId);
    try std.testing.expectEqual(@as(usize, 2), router.BUILD_FLAGS.len);
    try std.testing.expectEqualStrings("--explain", router.BUILD_FLAGS[0].long_flag);
    try std.testing.expectEqualStrings("--format", router.BUILD_FLAGS[1].long_flag);

    try expectContiguousEnum(corex.doc_engine.DocFlagId);
    try std.testing.expectEqual(@as(usize, 7), corex.DOC_FLAGS.len);
    var doc_help_buf: [4096]u8 = undefined;
    var doc_help_writer = std.Io.Writer.fixed(&doc_help_buf);
    try router.renderSubcommandHelp(&doc_help_writer, StyleConfig.MONOCHROME, .doc);
    for (corex.DOC_FLAGS, 0..) |doc_flag, idx| {
        try std.testing.expectEqual(idx, @as(usize, @backingInt(doc_flag.id)));
        try std.testing.expect(std.mem.indexOf(u8, doc_help_writer.buffered(), doc_flag.long_flag) != null);
        if (idx > 0) {
            try std.testing.expectEqual(
                std.math.Order.lt,
                std.mem.order(u8, corex.DOC_FLAGS[idx - 1].long_flag, doc_flag.long_flag),
            );
        }
    }

    try expectContiguousEnum(corex.init_scaffold.InitFlagId);
    try std.testing.expectEqual(@as(usize, 1), corex.INIT_FLAGS.len);
    try std.testing.expectEqualStrings("--agents", corex.INIT_FLAGS[0].long_flag);
    var init_help_buf: [4096]u8 = undefined;
    var init_help_writer = std.Io.Writer.fixed(&init_help_buf);
    try router.renderSubcommandHelp(&init_help_writer, StyleConfig.MONOCHROME, .init);
    try std.testing.expect(std.mem.indexOf(u8, init_help_writer.buffered(), "--agents") != null);

    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.CxdHeader));
    try std.testing.expectEqual(@as(usize, 64), @sizeOf(corex.CxdSymbolRecord));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.CxdSymbolMeta));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.CxdChildIndex));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(corex.CxdDocEntry));
    try std.testing.expectEqual(@as(usize, 40), @sizeOf(corex.CxdErrorVariant));

    const phase114d_diag_tags = [_][]const u8{
        @tagName(DiagnosticCode.e0021_unknown_doc_symbol),
        @tagName(DiagnosticCode.e0022_invalid_cli_output_format),
    };
    var has_src_ref: [2]bool = @splat(false);
    var has_test_ref: [2]bool = @splat(false);
    try markReferencedIdentifiersInDir(allocator, io, "stage0/src", &phase114d_diag_tags, &has_src_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/unit", &phase114d_diag_tags, &has_test_ref);
    for (0..2) |idx| {
        try std.testing.expect(has_src_ref[idx]);
        try std.testing.expect(has_test_ref[idx]);
    }

    try std.testing.expectEqual(@as(usize, 251), corex.EXPLAIN_CARDS.len);
    for (diagnostic.DIAGNOSTIC_CATALOG, 0..) |descriptor, card_idx| {
        const spec = corex.explain_cards.EXPLAIN_CARDS[card_idx];
        try std.testing.expectEqual(descriptor.code, spec.code);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "custom_title", spec.custom_title);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "custom_contract", spec.custom_contract);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "bad_note", spec.bad_note);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "good_note", spec.good_note);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "bad_cx", spec.bad_cx);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "good_cx", spec.good_cx);

        const card = corex.explain_cards.lookupExplainCard(descriptor.code_str).?;
        try std.testing.expectEqual(descriptor.code, card.code);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "title", card.title);
        try expectZeroScaffoldingTagsInCardField(descriptor.code_str, "contract", card.contract);
        if (descriptor.code.asLintRuleId()) |rule_id| {
            try std.testing.expectEqual(
                descriptor.code,
                corex.explain_cards.lookupExplainCard(rule_id.asSlug()).?.code,
            );
        }

        const card_bpe = corex.doc_engine.estimateCalibratedBpeTokens(card.title) +
            corex.doc_engine.estimateCalibratedBpeTokens(card.contract) +
            corex.doc_engine.estimateCalibratedBpeTokens(card.bad_cx) +
            corex.doc_engine.estimateCalibratedBpeTokens(card.good_cx) + 24;
        try std.testing.expect(card_bpe <= 250);

        var pretty_buf: [8192]u8 = undefined;
        var pretty_writer = std.Io.Writer.fixed(&pretty_buf);
        try corex.explain_cards.renderExplainCard(
            &pretty_writer,
            descriptor.code,
            .pretty,
            StyleConfig.MONOCHROME,
        );
        try std.testing.expect(std.mem.startsWith(u8, pretty_writer.buffered(), "╭─ "));
        try std.testing.expect(!style.hasBannedEmoji(pretty_writer.buffered()));

        var json_buf: [8192]u8 = undefined;
        var json_writer = std.Io.Writer.fixed(&json_buf);
        try corex.explain_cards.renderExplainCard(
            &json_writer,
            descriptor.code,
            .json,
            StyleConfig.MONOCHROME,
        );
        var parsed_json = try std.json.parseFromSlice(
            std.json.Value,
            allocator,
            json_writer.buffered(),
            .{},
        );
        defer parsed_json.deinit();
        try std.testing.expectEqual(@as(i64, 1), parsed_json.value.object.get("v").?.integer);
    }
}

test "test_drift_fuzz_suite_bijection" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const runner_full_bytes = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "tests/test_runner.zig",
        allocator,
        .limited(1024 * 1024),
    );
    defer allocator.free(runner_full_bytes);

    const runner_fast_bytes = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "tests/test_runner_fast.zig",
        allocator,
        .limited(1024 * 1024),
    );
    defer allocator.free(runner_fast_bytes);

    const build_zig_bytes = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "build.zig",
        allocator,
        .limited(2 * 1024 * 1024),
    );
    defer allocator.free(build_zig_bytes);

    var fuzz_dir = try std.Io.Dir.cwd().openDir(io, "tests/fuzz", .{ .iterate = true });
    defer fuzz_dir.close(io);

    var fuzz_count: usize = 0;
    var iter = fuzz_dir.iterate();
    while (try iter.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.name, ".zig")) continue;
        fuzz_count += 1;

        var needle_buf: [256]u8 = undefined;
        const import_needle = try std.fmt.bufPrint(&needle_buf, "\"fuzz/{s}\"", .{entry.name});
        if (std.mem.indexOf(u8, runner_full_bytes, import_needle) == null) {
            std.debug.print(
                "Fuzz suite `tests/fuzz/{s}` is missing from `tests/test_runner.zig`\n",
                .{entry.name},
            );
        }
        try std.testing.expect(std.mem.indexOf(u8, runner_full_bytes, import_needle) != null);
        try std.testing.expect(std.mem.indexOf(u8, runner_fast_bytes, import_needle) == null);
        try std.testing.expect(std.mem.indexOf(u8, runner_fast_bytes, entry.name) == null);
    }

    try std.testing.expectEqual(@as(usize, 19), fuzz_count);

    var runner_fuzz_imports: usize = 0;
    var scan_pos: usize = 0;
    while (std.mem.indexOfPos(u8, runner_full_bytes, scan_pos, "@import(\"fuzz/")) |hit_idx| {
        runner_fuzz_imports += 1;
        scan_pos = hit_idx + "@import(\"fuzz/".len;
    }
    try std.testing.expectEqual(fuzz_count, runner_fuzz_imports);
    try std.testing.expect(std.mem.indexOf(u8, runner_fast_bytes, "@import(\"fuzz/") == null);

    var step_desc_buf: [64]u8 = undefined;
    const step_needle = try std.fmt.bufPrint(&step_desc_buf, "skipping {d} heavy fuzzers", .{fuzz_count});
    try std.testing.expect(std.mem.indexOf(u8, build_zig_bytes, step_needle) != null);

    var gate_hdr_buf: [64]u8 = undefined;
    const gate_needle = try std.fmt.bufPrint(&gate_hdr_buf, "{d}-fuzzer gate", .{fuzz_count});
    try std.testing.expect(std.mem.indexOf(u8, build_zig_bytes, gate_needle) != null);

    var fast_hdr_buf: [64]u8 = undefined;
    const fast_needle = try std.fmt.bufPrint(
        &fast_hdr_buf,
        "deferring the {d} multi-million-iteration",
        .{fuzz_count},
    );
    try std.testing.expect(std.mem.indexOf(u8, runner_fast_bytes, fast_needle) != null);
}

test "test_drift_guard_phase114h_dr34_frozen_budgets_attr_specs_and_zero_retired_syntax" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Frozen CoreX v1.0 compiler budgets (`123` tokens, `64` lint rules, `251` diagnostics/cards, `49` upgrade rules):
    try std.testing.expectEqual(@as(usize, 123), @typeInfo(corex.TokenKind).@"enum".field_names.len);
    try std.testing.expectEqual(@as(usize, 64), corex.lint_filter.RuleId.COUNT);
    try std.testing.expectEqual(@as(u8, 13), corex.lint_filter.RuleId.non_idiomatic_syntax.asInt());
    try std.testing.expectEqual(@as(usize, 251), corex.diagnostic.DIAGNOSTIC_CATALOG.len);
    try std.testing.expectEqual(@as(usize, 251), corex.explain_cards.EXPLAIN_CARDS.len);
    try std.testing.expectEqual(@as(usize, 49), corex.upgrade_rules.UPGRADE_RULE_CATALOG.len);
    for (corex.upgrade_rules.UPGRADE_RULE_CATALOG, 0..) |rule_desc, idx| {
        try std.testing.expectEqualStrings(EXPECTED_UPGRADE_RULE_CODES[idx], rule_desc.rule_code);
        try std.testing.expect(!std.mem.startsWith(u8, rule_desc.rule_code, "UR-34-"));
    }

    // [2] 100% parity across `BUILTIN_ATTRIBUTE_MAP` and `BUILTIN_ATTRIBUTE_SPECS_MAP` (incl. every parameterized attr):
    const builtin_attr_keys = corex.type_system.BUILTIN_ATTRIBUTE_MAP.keys();
    try std.testing.expectEqual(@as(usize, 63), builtin_attr_keys.len);
    try std.testing.expectEqual(
        builtin_attr_keys.len,
        corex.lsp_server.BUILTIN_ATTRIBUTE_SPECS_MAP.keys().len,
    );

    var marker_count: usize = 0;
    var parameterized_count: usize = 0;
    var retired_count: usize = 0;
    for (builtin_attr_keys) |attr_name| {
        const attr_spec = corex.lsp_server.BUILTIN_ATTRIBUTE_SPECS_MAP.get(attr_name) orelse {
            std.debug.print("Missing BUILTIN_ATTRIBUTE_SPECS_MAP entry for `@{s}`\n", .{attr_name});
            return error.MissingBuiltinAttrSpec;
        };
        try std.testing.expectEqualStrings(attr_name, attr_spec.name);
        try std.testing.expect(attr_spec.signature.len > 0);
        try std.testing.expect(std.mem.indexOf(u8, attr_spec.signature, ": ") == null);
        try std.testing.expect(attr_spec.summary.len > 0);
        switch (attr_spec.category) {
            .marker => {
                marker_count += 1;
                try std.testing.expectEqual(@as(usize, 0), attr_spec.keys.len);
                try std.testing.expectEqual(@as(usize, 0), attr_spec.atoms.len);
            },
            .parameterized => {
                parameterized_count += 1;
                try std.testing.expect(attr_spec.keys.len > 0 or attr_spec.atoms.len > 0);
                for (attr_spec.keys) |key_spec| {
                    try std.testing.expect(key_spec.name.len > 0);
                    try std.testing.expect(key_spec.type_display.len > 0);
                    try std.testing.expect(key_spec.summary.len > 0);
                    for (key_spec.value_atoms) |val_atom| {
                        try std.testing.expect(val_atom.label.len > 0);
                        try std.testing.expect(val_atom.signature.len > 0);
                        try std.testing.expect(val_atom.summary.len > 0);
                    }
                }
                for (attr_spec.atoms) |pos_atom| {
                    try std.testing.expect(pos_atom.label.len > 0);
                    try std.testing.expect(pos_atom.signature.len > 0);
                    try std.testing.expect(pos_atom.summary.len > 0);
                }
            },
            .retired => {
                retired_count += 1;
            },
        }
    }
    try std.testing.expectEqual(@as(usize, 34), marker_count);
    try std.testing.expectEqual(@as(usize, 22), parameterized_count);
    try std.testing.expectEqual(@as(usize, 7), retired_count);

    // [3] Verify all `DR-34` diagnostic codes are referenced across both `stage0/src` and `tests/unit`:
    const phase114h_diag_tags = [_][]const u8{
        @tagName(DiagnosticCode.e0223_retired_attribute_colon),
        @tagName(DiagnosticCode.e0265_invalid_call_or_attr_kw_arg),
        @tagName(DiagnosticCode.e0266_eq_in_struct_literal_or_pattern),
        @tagName(DiagnosticCode.e0267_multidim_array_comma_len),
        @tagName(DiagnosticCode.e0444_reified_or_hole_in_item_signature),
        @tagName(DiagnosticCode.e0458_invalid_range_rest_or_repeat_pattern),
        @tagName(DiagnosticCode.e0460_unconstrained_inferred_array_or_type_hole),
    };
    var has_src_ref: [phase114h_diag_tags.len]bool = @splat(false);
    var has_test_ref: [phase114h_diag_tags.len]bool = @splat(false);
    try markReferencedIdentifiersInDir(allocator, io, "stage0/src", &phase114h_diag_tags, &has_src_ref);
    try markReferencedIdentifiersInDir(allocator, io, "tests/unit", &phase114h_diag_tags, &has_test_ref);
    for (0..phase114h_diag_tags.len) |idx| {
        try std.testing.expect(has_src_ref[idx]);
        try std.testing.expect(has_test_ref[idx]);
    }

    // [4] Zero retired `/| =>` return sigils across `core/**/*.cx`, `stdlib/cx/**/*.cx`, `docs/llm_guide.md`, & `docs/COMPARISONS.md`:
    try walkCxDirectoryZeroRetiredDocReturnSigil(allocator, io, "core");
    try walkCxDirectoryZeroRetiredDocReturnSigil(allocator, io, "stdlib/cx");
    try checkFileZeroRetiredDocReturnSigil(allocator, io, "docs/llm_guide.md");
    try checkFileZeroRetiredDocReturnSigil(allocator, io, "docs/COMPARISONS.md");

    // [5] Exact set equality between `INTRINSIC_NAME_MAP` (excluding `"cfg"`) and `meta.intrinsic.corex` in `corex.tmLanguage.json`:
    const tm_opt_bytes: ?[]u8 = std.Io.Dir.cwd().readFileAlloc(
        io,
        "../vscode-ext-corex/syntaxes/corex.tmLanguage.json",
        allocator,
        .limited(8 * 1024 * 1024),
    ) catch |read_err| switch (read_err) {
        error.FileNotFound => null,
        else => return read_err,
    };
    if (tm_opt_bytes) |tm_bytes| {
        defer allocator.free(tm_bytes);
        const rule_anchor = "\"name\": \"meta.intrinsic.corex\"";
        const rule_pos = std.mem.indexOf(u8, tm_bytes, rule_anchor) orelse
            return error.MissingMetaIntrinsicRuleInTmLanguage;
        const match_prefix = "\"match\": \"(@)(";
        const prefix_pos = std.mem.indexOfPos(u8, tm_bytes, rule_pos, match_prefix) orelse
            return error.MissingMetaIntrinsicAlternation;
        const alt_start = prefix_pos + match_prefix.len;
        const alt_end = std.mem.indexOfPos(u8, tm_bytes, alt_start, ")\\\\b\"") orelse
            return error.UnterminatedMetaIntrinsicAlternation;

        var tm_intrinsic_set: std.StringHashMapUnmanaged(void) = .empty;
        defer tm_intrinsic_set.deinit(allocator);
        var alt_iter = std.mem.splitScalar(u8, tm_bytes[alt_start..alt_end], '|');
        while (alt_iter.next()) |tm_intr_name| {
            try std.testing.expect(tm_intr_name.len > 0);
            try std.testing.expect(!std.mem.eql(u8, tm_intr_name, "cfg"));
            if (tm_intrinsic_set.contains(tm_intr_name)) {
                std.debug.print("Duplicate @intrinsic in corex.tmLanguage.json: `@{s}`\n", .{tm_intr_name});
                return error.DuplicateTmLanguageIntrinsic;
            }
            if (corex.type_system.INTRINSIC_NAME_MAP.get(tm_intr_name) == null) {
                std.debug.print("Unknown @intrinsic in corex.tmLanguage.json: `@{s}`\n", .{tm_intr_name});
                return error.UnknownTmLanguageIntrinsic;
            }
            try tm_intrinsic_set.put(allocator, tm_intr_name, {});
        }

        var expected_callable_count: usize = 0;
        for (corex.type_system.INTRINSIC_NAME_MAP.keys()) |compiler_intr| {
            if (std.mem.eql(u8, compiler_intr, "cfg")) continue;
            expected_callable_count += 1;
            if (!tm_intrinsic_set.contains(compiler_intr)) {
                std.debug.print("Missing @intrinsic in corex.tmLanguage.json: `@{s}`\n", .{compiler_intr});
                return error.MissingTmLanguageIntrinsic;
            }
        }
        try std.testing.expectEqual(expected_callable_count, tm_intrinsic_set.count());
    }
}
