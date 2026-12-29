//! Phase 11.4g Language Server Protocol (`corex lsp`) & IDE Polish Verification Suite
//!
//! Exercises all five Phase 11.4g `corex.lsp_server.LspSession` JSON-RPC deliverables:
//! - `SEM_TOK_METHOD` (`11`) styling on custom method-backed operators (`/`, `/=`, `|`, `|=`, and custom
//!   `subscript` `[` and `]`, both at AST expression scope and inside `f"…"` interpolation holes) versus
//!   primitive CPU operators (`+`, `-`, bitwise `|` as `SEM_TOK_OPERATOR` `18`, and primitive slice `[i]`),
//! - Full `@attr(key: …)` IntelliSense: `textDocument/hover` (type, default value, `/|` docstring),
//!   `textDocument/definition` (`F12`), `textDocument/references`, `textDocument/completion` (`Ctrl+Space`
//!   suggesting unsupplied keys with `: `), and `textDocument/prepareRename` + `textDocument/rename` (`F2`),
//! - `W0401` `DiagnosticTag.Unnecessary` (`"tags":[1]`) + `"unusedRanges"` editor fading on unreachable
//!   statements after `: never`, `return`, `break`, and `continue` (including UTF-16 multi-byte string and
//!   comment line column accuracy),
//! - `FnRegionSummary` hover footers on `PathBuf.push`, `Vec.push`, and `String.push_str` showing finite
//!   stack budgets and `0` spurious `may block` or `unbounded (recursive)` flags,
//! - Incremental ranged `textDocument/didChange` break-and-restore resilience across `with`, `mod Name { … }`,
//!   `@compile_assert`, and `@attr(key: …)` with zero `-32603` internal errors.
//!
//! All workspace fixtures execute inside isolated `.zig-cache/tmp/phase114g_lsp_*` directories.

const std = @import("std");
const corex = @import("corex");

const lsp_server = corex.lsp_server;

// ---------------------------------------- TYPES ----------------------------------------

/// Zero-based `(line, character)` LSP coordinate pair (in either UTF-8 bytes or UTF-16 code units).
const LineChar = struct {
    /// Zero-based line index.
    line: u32,
    /// Zero-based column offset within `line`.
    character: u32,
};

/// Decoded absolute semantic token record reconstructed from delta-encoded `semanticTokens/full` `"data"`.
const DecodedSemanticToken = struct {
    /// Zero-based line index.
    line: u32,
    /// Zero-based start column.
    start_char: u32,
    /// Token length in active position-encoding units.
    length: u32,
    /// Legend token-type index (`11 = SEM_TOK_METHOD`, `18 = SEM_TOK_OPERATOR`).
    tok_type: u32,
    /// Bitmask of semantic token modifiers.
    tok_mods: u32,
};

/// Captured exit status and outbound JSON-RPC frame payloads from an `LspSession` stream turn.
const LspTranscriptOutcome = struct {
    /// Process exit status returned by `LspSession.feedStream`.
    exit_code: u8,
    /// Owned raw wire bytes written by the server.
    raw_wire: []u8,
    /// Owned array of slices into `raw_wire` representing each outbound JSON frame body.
    frames: [][]const u8,

    /// Releases `frames` and `raw_wire` buffers.
    fn deinit(self: *LspTranscriptOutcome, allocator: std.mem.Allocator) void {
        allocator.free(self.frames);
        allocator.free(self.raw_wire);
        self.* = undefined;
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Semantic token legend index for `namespace` (`entity.name.namespace.corex`).
const SEM_TOK_NAMESPACE: u32 = 0;

/// Semantic token legend index for `method` (`entity.name.function.member.corex` func-cyan).
const SEM_TOK_METHOD: u32 = 11;

/// Semantic token legend index for `keyword` (`keyword.control.corex` / contextual `mod`).
const SEM_TOK_KEYWORD: u32 = 13;

/// Semantic token legend index for `operator` (`keyword.operator.corex` operator-red).
const SEM_TOK_OPERATOR: u32 = 18;

/// Monotonic sequence counter guaranteeing collision-free temporary directories across test runs.
var next_workspace_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// ------------- JSON-RPC Wire & Transcript Helpers -------------

/// Escapes `raw_text` as a JSON string literal (`"…"`) into `writer`.
fn writeEscapedJsonString(writer: *std.Io.Writer, raw_text: []const u8) !void {
    try writer.writeByte('"');
    for (raw_text) |byte_val| {
        switch (byte_val) {
            '"' => try writer.writeAll("\\\""),
            '\\' => try writer.writeAll("\\\\"),
            '\n' => try writer.writeAll("\\n"),
            '\r' => try writer.writeAll("\\r"),
            '\t' => try writer.writeAll("\\t"),
            else => {
                if (byte_val < 0x20) {
                    try writer.print("\\u{x:0>4}", .{byte_val});
                } else {
                    try writer.writeByte(byte_val);
                }
            },
        }
    }
    try writer.writeByte('"');
}

/// Appends a `Content-Length` framed JSON-RPC message onto `inbound_buf`.
fn appendLspFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    json_body: []const u8,
) !void {
    const header_str = try std.fmt.allocPrint(
        allocator,
        "Content-Length: {d}\r\n\r\n",
        .{json_body.len},
    );
    defer allocator.free(header_str);
    try inbound_buf.appendSlice(allocator, header_str);
    try inbound_buf.appendSlice(allocator, json_body);
}

/// Appends a `textDocument/didOpen` notification frame for `(uri_str, version_num, source_text)`.
fn appendDidOpenFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    uri_str: []const u8,
    version_num: i64,
    source_text: []const u8,
) !void {
    var msg_alloc = std.Io.Writer.Allocating.init(allocator);
    defer msg_alloc.deinit();
    try msg_alloc.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":");
    try writeEscapedJsonString(&msg_alloc.writer, uri_str);
    try msg_alloc.writer.print(",\"languageId\":\"corex\",\"version\":{d},\"text\":", .{version_num});
    try writeEscapedJsonString(&msg_alloc.writer, source_text);
    try msg_alloc.writer.writeAll("}}}");
    try appendLspFrame(allocator, inbound_buf, msg_alloc.written());
}

/// Appends a single-range `textDocument/didChange` notification frame onto `inbound_buf`.
fn appendRangedDidChangeFrame(
    allocator: std.mem.Allocator,
    inbound_buf: *std.ArrayListUnmanaged(u8),
    uri_str: []const u8,
    version_num: i64,
    range_start: LineChar,
    range_end: LineChar,
    replacement_text: []const u8,
) !void {
    var msg_alloc = std.Io.Writer.Allocating.init(allocator);
    defer msg_alloc.deinit();
    try msg_alloc.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
    try writeEscapedJsonString(&msg_alloc.writer, uri_str);
    try msg_alloc.writer.print(
        ",\"version\":{d}}},\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
            "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":",
        .{ version_num, range_start.line, range_start.character, range_end.line, range_end.character },
    );
    try writeEscapedJsonString(&msg_alloc.writer, replacement_text);
    try msg_alloc.writer.writeAll("}]}}");
    try appendLspFrame(allocator, inbound_buf, msg_alloc.written());
}

/// Parses the decimal `Content-Length` header value from a raw LSP header block.
fn extractFrameContentLength(header_bytes: []const u8) ?usize {
    var line_iter = std.mem.splitSequence(u8, header_bytes, "\r\n");
    while (line_iter.next()) |header_line| {
        const prefix = "Content-Length:";
        if (header_line.len >= prefix.len and
            std.ascii.eqlIgnoreCase(header_line[0..prefix.len], prefix))
        {
            return std.fmt.parseUnsigned(
                usize,
                std.mem.trim(u8, header_line[prefix.len..], " \t"),
                10,
            ) catch null;
        }
    }
    return null;
}

/// Splits raw `Content-Length` wire bytes into an owned `LspTranscriptOutcome`.
fn buildTranscriptOutcome(
    allocator: std.mem.Allocator,
    exit_status: u8,
    written_wire: []const u8,
) !LspTranscriptOutcome {
    const raw_copy = try allocator.dupe(u8, written_wire);
    errdefer allocator.free(raw_copy);

    var frame_list: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer frame_list.deinit(allocator);

    var cursor: usize = 0;
    while (cursor < raw_copy.len) {
        const sep_pos = std.mem.indexOfPos(u8, raw_copy, cursor, "\r\n\r\n") orelse break;
        const body_len = extractFrameContentLength(raw_copy[cursor..sep_pos]) orelse break;
        const body_start = sep_pos + 4;
        if (body_start + body_len > raw_copy.len) break;
        try frame_list.append(allocator, raw_copy[body_start .. body_start + body_len]);
        cursor = body_start + body_len;
    }

    return .{
        .exit_code = exit_status,
        .raw_wire = raw_copy,
        .frames = try frame_list.toOwnedSlice(allocator),
    };
}

/// Feeds `inbound_bytes` into an existing `LspSession`, asserting zero `-32603` internal errors.
fn executeSessionTranscript(
    allocator: std.mem.Allocator,
    session: *lsp_server.LspSession,
    inbound_bytes: []const u8,
) !LspTranscriptOutcome {
    var fixed_reader = std.Io.Reader.fixed(inbound_bytes);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

    var outcome = try buildTranscriptOutcome(
        allocator,
        try session.feedStream(&fixed_reader, &out_alloc.writer),
        out_alloc.written(),
    );
    errdefer outcome.deinit(allocator);
    for (outcome.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    return outcome;
}

/// Finds the first outbound JSON frame containing `id_fragment`, or `null` if absent.
fn findFrameByIdFragment(frames: []const []const u8, id_fragment: []const u8) ?[]const u8 {
    for (frames) |frame_json| {
        if (std.mem.indexOf(u8, frame_json, id_fragment) != null) return frame_json;
    }
    return null;
}

/// Finds the most recent `textDocument/publishDiagnostics` frame targeting `target_uri`, or `null` if absent.
fn findLastPublishDiagnosticsForUri(frames: []const []const u8, target_uri: []const u8) ?[]const u8 {
    var i: usize = frames.len;
    while (i > 0) {
        i -= 1;
        const frame_json = frames[i];
        if (std.mem.indexOf(u8, frame_json, "\"method\":\"textDocument/publishDiagnostics\"") != null and
            std.mem.indexOf(u8, frame_json, target_uri) != null)
        {
            return frame_json;
        }
    }
    return null;
}

/// Extracts the string value following `"resultId":"` inside `frame_json`.
fn extractResultIdSlice(frame_json: []const u8) ?[]const u8 {
    const marker = "\"resultId\":\"";
    const marker_pos = std.mem.indexOf(u8, frame_json, marker) orelse return null;
    const val_start = marker_pos + marker.len;
    const val_end = std.mem.indexOfScalarPos(u8, frame_json, val_start, '"') orelse return null;
    return frame_json[val_start..val_end];
}

/// Extracts a flat `u32` array following `field_marker` (e.g., `"\"data\":["`) in `frame_json`.
fn extractJsonU32Array(
    allocator: std.mem.Allocator,
    frame_json: []const u8,
    field_marker: []const u8,
) ![]u32 {
    const start_pos = (std.mem.indexOf(u8, frame_json, field_marker) orelse return error.MissingField) +
        field_marker.len;
    const end_pos = std.mem.indexOfScalarPos(u8, frame_json, start_pos, ']') orelse return error.UnterminatedArray;
    const body_slice = std.mem.trim(u8, frame_json[start_pos..end_pos], " \t\r\n");
    if (body_slice.len == 0) return allocator.alloc(u32, 0);

    var values: std.ArrayListUnmanaged(u32) = .empty;
    errdefer values.deinit(allocator);
    var item_iter = std.mem.splitScalar(u8, body_slice, ',');
    while (item_iter.next()) |num_str| {
        try values.append(
            allocator,
            try std.fmt.parseUnsigned(u32, std.mem.trim(u8, num_str, " \t\r\n"), 10),
        );
    }
    return values.toOwnedSlice(allocator);
}

// ------------- Position & Semantic Token Helpers --------------

/// Converts a UTF-8 byte offset inside `text` to a zero-based UTF-8 `(line, character)` coordinate.
fn byteOffsetToUtf8LineChar(text: []const u8, byte_offset: usize) LineChar {
    var line_idx: u32 = 0;
    var col_idx: u32 = 0;
    var i: usize = 0;
    while (i < byte_offset and i < text.len) : (i += 1) {
        if (text[i] == '\n') {
            line_idx += 1;
            col_idx = 0;
        } else if (text[i] != '\r') {
            col_idx += 1;
        }
    }
    return .{ .line = line_idx, .character = col_idx };
}

/// Converts a UTF-8 byte offset inside `text` to a zero-based UTF-16 `(line, character)` coordinate.
fn byteOffsetToUtf16LineChar(text: []const u8, byte_offset: usize) LineChar {
    var line_idx: u32 = 0;
    var utf16_col: u32 = 0;
    var i: usize = 0;
    const limit = @min(byte_offset, text.len);
    while (i < limit) {
        const byte_val = text[i];
        if (byte_val == '\n') {
            line_idx += 1;
            utf16_col = 0;
            i += 1;
        } else if (byte_val == '\r') {
            i += 1;
        } else if (byte_val < 0x80) {
            utf16_col += 1;
            i += 1;
        } else if ((byte_val & 0xE0) == 0xC0) {
            utf16_col += 1;
            i = @min(i + 2, limit);
        } else if ((byte_val & 0xF0) == 0xE0) {
            utf16_col += 1;
            i = @min(i + 3, limit);
        } else {
            utf16_col += 2;
            i = @min(i + 4, limit);
        }
    }
    return .{ .line = line_idx, .character = utf16_col };
}

/// Locates `needle` + `inner_offset` inside `haystack` as a zero-based UTF-8 `(line, character)` coordinate.
fn locateUtf8Offset(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
    return byteOffsetToUtf8LineChar(haystack, std.mem.indexOf(u8, haystack, needle).? + inner_offset);
}

/// Locates `needle` + `inner_offset` inside `haystack` as a zero-based UTF-16 `(line, character)` coordinate.
fn locateUtf16Offset(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
    return byteOffsetToUtf16LineChar(haystack, std.mem.indexOf(u8, haystack, needle).? + inner_offset);
}

/// Decodes a flat 5-tuple `semanticTokens/full` `"data"` array into absolute `DecodedSemanticToken` items.
fn decodeSemanticTokensAlloc(
    allocator: std.mem.Allocator,
    raw_data: []const u32,
) ![]DecodedSemanticToken {
    try std.testing.expectEqual(@as(usize, 0), raw_data.len % 5);
    const tok_count = raw_data.len / 5;
    var decoded = try allocator.alloc(DecodedSemanticToken, tok_count);
    errdefer allocator.free(decoded);

    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var i: usize = 0;
    while (i < tok_count) : (i += 1) {
        const base = i * 5;
        const delta_line = raw_data[base];
        const delta_col = raw_data[base + 1];
        if (delta_line > 0) {
            cur_line += delta_line;
            cur_col = delta_col;
        } else {
            cur_col += delta_col;
        }
        decoded[i] = .{
            .line = cur_line,
            .start_char = cur_col,
            .length = raw_data[base + 2],
            .tok_type = raw_data[base + 3],
            .tok_mods = raw_data[base + 4],
        };
    }
    return decoded;
}

/// Finds the decoded semantic token starting at exact `target_pos` with `expected_len`, or `null` if unstyled.
fn findSemanticTokenAt(
    tokens: []const DecodedSemanticToken,
    target_pos: LineChar,
    expected_len: u32,
) ?DecodedSemanticToken {
    for (tokens) |tok_item| {
        if (tok_item.line == target_pos.line and
            tok_item.start_char == target_pos.character and
            tok_item.length == expected_len)
        {
            return tok_item;
        }
    }
    return null;
}

/// Counts non-overlapping occurrences of `needle` inside `haystack`.
fn countOccurrences(haystack: []const u8, needle: []const u8) usize {
    var count: usize = 0;
    var cursor: usize = 0;
    while (std.mem.indexOfPos(u8, haystack, cursor, needle)) |hit_pos| {
        count += 1;
        cursor = hit_pos + needle.len;
    }
    return count;
}

// ----------------- Workspace Fixture Helpers ------------------

/// Creates an isolated `.zig-cache/tmp/phase114g_lsp_<label>_<seq>` directory and returns its relative path.
fn createTempWorkspaceDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const rel_dir = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/tmp/phase114g_lsp_{s}_{d}",
        .{ label, next_workspace_seq.fetchAdd(1, .monotonic) },
    );
    errdefer allocator.free(rel_dir);
    std.Io.Dir.cwd().deleteTree(io, rel_dir) catch {};
    try std.Io.Dir.cwd().createDirPath(io, rel_dir);
    return rel_dir;
}

/// Writes `file_bytes` to `<workspace_dir>/<rel_path>`, creating parent directories automatically.
fn writeWorkspaceFile(
    allocator: std.mem.Allocator,
    io: std.Io,
    workspace_dir: []const u8,
    rel_path: []const u8,
    file_bytes: []const u8,
) !void {
    const full_path = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ workspace_dir, rel_path });
    defer allocator.free(full_path);
    if (std.fs.path.dirname(full_path)) |parent_dir| {
        try std.Io.Dir.cwd().createDirPath(io, parent_dir);
    }
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = full_path,
        .data = file_bytes,
    });
}

/// Resolves an existing disk path to a normalized canonical `file://` URI suitable for LSP requests.
fn resolvePathToFileUri(allocator: std.mem.Allocator, io: std.Io, disk_path: []const u8) ![]u8 {
    const real_os_path = try std.Io.Dir.cwd().realPathFileAlloc(io, disk_path, allocator);
    defer allocator.free(real_os_path);

    var norm_buf = try allocator.alloc(u8, real_os_path.len);
    defer allocator.free(norm_buf);
    for (real_os_path, 0..) |ch_byte, i| {
        norm_buf[i] = if (ch_byte == '\\') '/' else ch_byte;
    }
    if (norm_buf.len >= 2 and std.ascii.isAlphabetic(norm_buf[0]) and norm_buf[1] == ':') {
        norm_buf[0] = std.ascii.toLower(norm_buf[0]);
        return std.fmt.allocPrint(allocator, "file:///{s}", .{norm_buf});
    } else if (norm_buf.len > 0 and norm_buf[0] == '/') {
        return std.fmt.allocPrint(allocator, "file://{s}", .{norm_buf});
    }
    return std.fmt.allocPrint(allocator, "file:///{s}", .{norm_buf});
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_lsp_phase114g_custom_method_operators_and_stdlib_sast_hover_footers" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "ops_and_hover");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-ops\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const ops_cx =
        "/# Custom Method-Backed Operators vs. Primitive CPU Operators & Hover Footers Fixture\n" ++
        "/#\n" ++
        "/# Verifies `SEM_TOK_METHOD` on `/`, `/=`, `|`, `|=`, and custom `subscript` `[` `]`, plus\n" ++
        "/# `FnRegionSummary` hover footers on `PathBuf.push`, `Vec.push`, and `String.push_str`.\n\n" ++
        "use cx/ansi.{S, Style};\n" ++
        "use cx/col.Vec;\n" ++
        "use cx/path.Path;\n" ++
        "use cx/str.String;\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Fixed vector exposing custom `subscript` `[` and `]`.\n" ++
        "pub struct SlotPair {\n" ++
        "    /| Backing two-element array.\n" ++
        "    items: [u32; 2],\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "impl SlotPair {\n" ++
        "    /| Custom indexed element access styled as `SEM_TOK_METHOD` on `[` and `]`.\n" ++
        "    pub subscript(idx: usize, /): u32 {\n" ++
        "        & => self.items[idx],\n" ++
        "        &mut => &mut self.items[idx],\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Exercises custom `/`, `/=`, `|`, `|=`, `subscript` `[]`, and primitive `+`, `-`, `|`, `arr[i]`.\n" ++
        "pub fn probe_operator_tokens(): u32 {\n" ++
        "    var mut_path = Path(\"alpha\") / \"beta\";\n" ++
        "    mut_path /= \"gamma.cx\";\n" ++
        "    var acc_style = S.BOLD | S.RED;\n" ++
        "    acc_style |= S.UNDERLINE;\n" ++
        "    let custom_pair = SlotPair { items: [10_u32, 20_u32] };\n" ++
        "    let picked_custom = custom_pair[1_usize];\n" ++
        "    let hole_msg = String.fmt(f\"{(Path(\"dir\") / \"leaf.cx\").as_str()} {custom_pair[0_usize]}\");\n" ++
        "    let raw_arr = [3_u32, 4_u32];\n" ++
        "    let prim_bitor = ((picked_custom + raw_arr[0_usize]) - 1_u32) | 8_u32;\n" ++
        "    let style_bonus = if acc_style == Style.PLAIN => 0_u32 else 1_u32;\n" ++
        "    return prim_bitor +% style_bonus +% (mut_path.len() as% u32) +% (hole_msg.len() as% u32);\n" ++
        "}\n\n" ++
        "/| Exercises `PathBuf.push`, `Vec.push`, and `String.push_str` hover contract footers.\n" ++
        "pub fn exercise_stdlib_push_hovers(): usize {\n" ++
        "    var pbuf = Path(\"root\").to_path_buf();\n" ++
        "    pbuf.push(\"child.cx\");\n" ++
        "    var nums = Vec[u32].new();\n" ++
        "    nums.push(7_u32);\n" ++
        "    var text = String.from_str(\"hi\");\n" ++
        "    text.push_str(\"-there\");\n" ++
        "    return pbuf.len() +% nums.len() +% text.len();\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", ops_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const pbuf_push_pos = locateUtf8Offset(ops_cx, "pbuf.push(\"child.cx\")", "pbuf.".len + 2);
    const vec_push_pos = locateUtf8Offset(ops_cx, "nums.push(7_u32)", "nums.".len + 2);
    const str_push_pos = locateUtf8Offset(ops_cx, "text.push_str(\"-there\")", "text.".len + 3);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, lib_uri, 1, ops_cx);

    const reqs = [_][]u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, pbuf_push_pos.line, pbuf_push_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, vec_push_pos.line, vec_push_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, str_push_pos.line, str_push_pos.character },
        ),
    };
    defer for (reqs) |req_buf| allocator.free(req_buf);
    for (reqs) |req_buf| {
        try appendLspFrame(allocator, &inbound, req_buf);
    }

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);

    const lib_pub_diag = findLastPublishDiagnosticsForUri(out.frames, lib_uri).?;
    if (std.mem.indexOf(u8, lib_pub_diag, "\"diagnostics\":[]") == null) {
        std.debug.print("unexpected ops_cx diagnostics:\n{s}\n", .{lib_pub_diag});
    }
    try std.testing.expect(std.mem.indexOf(u8, lib_pub_diag, "\"diagnostics\":[]") != null);

    const sem_frame = findFrameByIdFragment(out.frames, "\"id\":10").?;
    const raw_data = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
    defer allocator.free(raw_data);
    const tokens = try decodeSemanticTokensAlloc(allocator, raw_data);
    defer allocator.free(tokens);

    // [1] Custom method-backed operators MUST emit `SEM_TOK_METHOD` (`11`):
    const custom_slash_pos = locateUtf8Offset(ops_cx, "Path(\"alpha\") / \"beta\"", "Path(\"alpha\") ".len);
    const custom_slash_eq_pos = locateUtf8Offset(ops_cx, "mut_path /= \"gamma.cx\"", "mut_path ".len);
    const custom_pipe_pos = locateUtf8Offset(ops_cx, "S.BOLD | S.RED", "S.BOLD ".len);
    const custom_pipe_eq_pos = locateUtf8Offset(ops_cx, "acc_style |= S.UNDERLINE", "acc_style ".len);
    const custom_lbrack_pos = locateUtf8Offset(ops_cx, "custom_pair[1_usize]", "custom_pair".len);
    const custom_rbrack_pos = locateUtf8Offset(ops_cx, "custom_pair[1_usize]", "custom_pair[1_usize".len);
    const hole_slash_pos = locateUtf8Offset(ops_cx, "Path(\"dir\") / \"leaf.cx\"", "Path(\"dir\") ".len);
    const hole_lbrack_pos = locateUtf8Offset(ops_cx, "custom_pair[0_usize]", "custom_pair".len);
    const hole_rbrack_pos = locateUtf8Offset(ops_cx, "custom_pair[0_usize]", "custom_pair[0_usize".len);

    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, custom_slash_pos, 1).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, custom_slash_eq_pos, 2).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, custom_pipe_pos, 1).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, custom_pipe_eq_pos, 2).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, custom_lbrack_pos, 1).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, custom_rbrack_pos, 1).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, hole_slash_pos, 1).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, hole_lbrack_pos, 1).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_METHOD, findSemanticTokenAt(tokens, hole_rbrack_pos, 1).?.tok_type);

    // [2] Primitive CPU operators MUST NOT emit `SEM_TOK_METHOD` (bitwise `|` emits `SEM_TOK_OPERATOR`, `+`/`-`/`[i]` un-overridden):
    const prim_bitor_pos = locateUtf8Offset(ops_cx, ") | 8_u32", ") ".len);
    try std.testing.expectEqual(SEM_TOK_OPERATOR, findSemanticTokenAt(tokens, prim_bitor_pos, 1).?.tok_type);

    const prim_plus_pos = locateUtf8Offset(ops_cx, "picked_custom + raw_arr", "picked_custom ".len);
    const prim_minus_pos = locateUtf8Offset(ops_cx, ") - 1_u32", ") ".len);
    const prim_lbrack_pos = locateUtf8Offset(ops_cx, "raw_arr[0_usize]", "raw_arr".len);
    const prim_rbrack_pos = locateUtf8Offset(ops_cx, "raw_arr[0_usize]", "raw_arr[0_usize".len);

    for ([_]LineChar{ prim_plus_pos, prim_minus_pos, prim_lbrack_pos, prim_rbrack_pos }) |prim_pos| {
        if (findSemanticTokenAt(tokens, prim_pos, 1)) |tok_hit| {
            try std.testing.expect(tok_hit.tok_type != SEM_TOK_METHOD);
        }
    }

    // [3] Verify `FnRegionSummary` hover footers on `PathBuf.push`, `Vec.push`, & `String.push_str`:
    for ([_][]const u8{ "\"id\":11", "\"id\":12", "\"id\":13" }) |hover_id| {
        const hover_frame = findFrameByIdFragment(out.frames, hover_id).?;
        try std.testing.expect(std.mem.indexOf(u8, hover_frame, "**stack:**") != null);
        try std.testing.expect(std.mem.indexOf(u8, hover_frame, "B max") != null);
        try std.testing.expect(std.mem.indexOf(u8, hover_frame, "may block") == null);
        try std.testing.expect(std.mem.indexOf(u8, hover_frame, "unbounded (recursive)") == null);
    }
}

test "test_lsp_phase114g_attribute_schema_key_hover_def_refs_completion_and_rename" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "attr_keys");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-attr\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const attr_cx =
        "/# `@attribute_schema` Argument-Key IntelliSense Verification Fixture\n" ++
        "/#\n" ++
        "/# Exercises hover, `F12` definition, references, completion, and `F2` rename on `@endpoint(key: …)`.\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Declarative HTTP endpoint schema.\n" ++
        "@attribute_schema(targets: [.Fn])\n" ++
        "pub struct EndpointAttr {\n" ++
        "    /| Canonical route path mounted on the router.\n" ++
        "    pub route_path: str = \"/health\",\n" ++
        "    /| Maximum request retries permitted per client.\n" ++
        "    pub max_retries: u32 = 3_u32,\n" ++
        "    /| Enables strict authentication checks.\n" ++
        "    pub auth_required: bool = true,\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| First annotated handler specifying `route_path` and `max_retries`.\n" ++
        "@endpoint(route_path: \"/v1/items\", max_retries: 5_u32)\n" ++
        "pub fn list_items(): u32 => 1_u32;\n\n" ++
        "/| Second annotated handler leaving trailing completion slot after `route_path`.\n" ++
        "@endpoint(route_path: \"/v1/ping\", )\n" ++
        "pub fn ping_health(): u32 => 2_u32;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", attr_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const field_decl_pos = locateUtf8Offset(attr_cx, "pub route_path: str", "pub ".len + 2);
    const key_site_1_pos = locateUtf8Offset(attr_cx, "route_path: \"/v1/items\"", 3);
    const retries_key_pos = locateUtf8Offset(attr_cx, "max_retries: 5_u32", 4);
    const comp_slot_pos = locateUtf8Offset(attr_cx, "route_path: \"/v1/ping\", )", "route_path: \"/v1/ping\", ".len);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, lib_uri, 1, attr_cx);

    const reqs = [_][]u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, key_site_1_pos.line, key_site_1_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":21,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, retries_key_pos.line, retries_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":22,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, key_site_1_pos.line, key_site_1_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":23,\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ lib_uri, key_site_1_pos.line, key_site_1_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":24,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, comp_slot_pos.line, comp_slot_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":25,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, key_site_1_pos.line, key_site_1_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":26,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"mount_route\"}}}}",
            .{ lib_uri, key_site_1_pos.line, key_site_1_pos.character },
        ),
    };
    defer for (reqs) |req_buf| allocator.free(req_buf);
    for (reqs) |req_buf| {
        try appendLspFrame(allocator, &inbound, req_buf);
    }

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);

    // Verify Hover displays field type, default value, and `/|` docstring:
    const hover_route = findFrameByIdFragment(out.frames, "\"id\":20").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_route, "EndpointAttr") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_route, "route_path: str") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_route, "\\\"/health\\\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_route, "Canonical route path mounted on the router.") != null);

    const hover_retries = findFrameByIdFragment(out.frames, "\"id\":21").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_retries, "max_retries: u32 = 3_u32") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_retries, "Maximum request retries permitted per client.") != null);

    // Verify `F12` `textDocument/definition` jumps to `pub route_path: str` on `EndpointAttr`:
    const def_frame = findFrameByIdFragment(out.frames, "\"id\":22").?;
    var expected_def_line_buf: [64]u8 = undefined;
    const expected_def_line = try std.fmt.bufPrint(
        &expected_def_line_buf,
        "\"start\":{{\"line\":{d},\"character\":",
        .{field_decl_pos.line},
    );
    try std.testing.expect(std.mem.indexOf(u8, def_frame, lib_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, def_frame, expected_def_line) != null);

    // Verify `textDocument/references` includes schema field declaration + both `@endpoint(route_path: …)` sites (`3` total):
    const refs_frame = findFrameByIdFragment(out.frames, "\"id\":23").?;
    try std.testing.expectEqual(@as(usize, 3), countOccurrences(refs_frame, "\"uri\":"));

    // Verify `Ctrl+Space` `textDocument/completion` suggests remaining keys (`max_retries: `, `auth_required: `) and omits `route_path`:
    const comp_frame = findFrameByIdFragment(out.frames, "\"id\":24").?;
    try std.testing.expect(std.mem.indexOf(u8, comp_frame, "\"insertText\":\"max_retries: \"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_frame, "\"insertText\":\"auth_required: \"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_frame, "\"insertText\":\"route_path: \"") == null);

    // Verify `F2` `prepareRename` + `rename` updates schema field + both `@endpoint(route_path: …)` sites (`3` edits):
    const prep_frame = findFrameByIdFragment(out.frames, "\"id\":25").?;
    try std.testing.expect(std.mem.indexOf(u8, prep_frame, "\"placeholder\":\"route_path\"") != null);

    const rename_frame = findFrameByIdFragment(out.frames, "\"id\":26").?;
    try std.testing.expectEqual(@as(usize, 3), countOccurrences(rename_frame, "\"newText\":\"mount_route\""));
}

test "test_lsp_phase114g_w0401_unnecessary_tag_and_unused_ranges_utf16" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "w0401_utf16");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-fade\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    // Includes 2-byte `λ` (`1` UTF-16 unit), 3-byte `─` (`1` UTF-16 unit), and 4-byte Gothic `𐍈` (`2` UTF-16 units)
    // on both string-literal and comment dead lines so UTF-16 `unusedRanges` column math is verified end-to-end:
    const fade_cx =
        "/# `W0401` Unreachable Fading (UTF-16) Verification Fixture\n" ++
        "/#\n" ++
        "/# Verifies `tags:[1]` and UTF-16 `unusedRanges` across `: never`, `return`, `break`, and `continue`.\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n" ++
        "/| Diverging `: never` helper without `cx/` stdlib imports.\n" ++
        "fn abort_forever(): never {\n" ++
        "    loop {}\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| Dead statements after `: never`, `return`, `break`, and `continue` with multi-byte UTF-8.\n" ++
        "pub fn dead_tails_probe(mode: u32, /): usize {\n" ++
        "    if mode == 1_u32 {\n" ++
        "        return 10_usize;\n" ++
        "        let utf8_dead: str = \"λ─𐍈\";\n" ++
        "        return utf8_dead.len();\n" ++
        "    }\n" ++
        "    var idx: usize = 0_usize;\n" ++
        "    while idx < 3_usize {\n" ++
        "        idx += 1_usize;\n" ++
        "        if mode == 2_u32 {\n" ++
        "            continue;\n" ++
        "            idx += 50_usize;\n" ++
        "        }\n" ++
        "        if mode == 3_u32 {\n" ++
        "            break;\n" ++
        "            idx += 60_usize;\n" ++
        "        }\n" ++
        "    }\n" ++
        "    abort_forever();\n" ++
        "    let after_never_txt: str = \"𐍈-tail\";\n" ++
        "    // Multi-byte UTF-8 comment λ─𐍈 inside dead tail:\n" ++
        "    return after_never_txt.len();\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", fade_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-16\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, lib_uri, 1, fade_cx);
    {
        const diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        );
        defer allocator.free(diag_req);
        try appendLspFrame(allocator, &inbound, diag_req);
    }

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);

    const pull_diag = findFrameByIdFragment(out.frames, "\"id\":30").?;
    try std.testing.expect(std.mem.indexOf(u8, pull_diag, "W0401") != null);
    try std.testing.expect(std.mem.indexOf(u8, pull_diag, "\"tags\":[1]") != null);

    const unused_marker_pos = std.mem.indexOf(u8, pull_diag, "\"unusedRanges\":[").?;
    const unused_tail = pull_diag[unused_marker_pos..];

    const expected_dead_lines = [_][]const u8{
        "let utf8_dead: str = \"λ─𐍈\";",
        "idx += 50_usize;",
        "idx += 60_usize;",
        "let after_never_txt: str = \"𐍈-tail\";",
        "// Multi-byte UTF-8 comment λ─𐍈 inside dead tail:",
        "return after_never_txt.len();",
    };
    for (expected_dead_lines) |dead_line| {
        const start_lc = locateUtf16Offset(fade_cx, dead_line, 0);
        const end_lc = locateUtf16Offset(fade_cx, dead_line, dead_line.len);
        var range_buf: [128]u8 = undefined;
        const range_json = try std.fmt.bufPrint(
            &range_buf,
            "{{\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}}",
            .{ start_lc.line, start_lc.character, end_lc.line, end_lc.character },
        );
        if (std.mem.indexOf(u8, unused_tail, range_json) == null) {
            std.debug.print("missing UTF-16 unusedRange `{s}` for `{s}` in:\n{s}\n", .{ range_json, dead_line, unused_tail });
        }
        try std.testing.expect(std.mem.indexOf(u8, unused_tail, range_json) != null);
    }
}

test "test_lsp_phase114g_incremental_did_change_resilience_across_with_mod_compile_assert_and_attr" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "did_change_114g");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-inc\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const base_cx =
        "/# Incremental `didChange` Break-and-Restore Fixture for Phase 11.4g Syntax\n" ++
        "/#\n" ++
        "/# Exercises `with`, `mod Name { … }`, `@compile_assert`, and `@attr(key: …)` under ranged edits.\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Schema used to test incremental `@tag_cfg(weight: …)` edits.\n" ++
        "@attribute_schema(targets: [.Fn])\n" ++
        "pub struct TagCfgAttr {\n" ++
        "    /| Positive weight value.\n" ++
        "    pub weight: u32 = 1_u32,\n" ++
        "}\n\n" ++
        "/| Local RAII guard with `drop` avoiding full stdlib mount during `didChange` loop.\n" ++
        "pub struct LocalGuard {\n" ++
        "    /| Stored payload.\n" ++
        "    pub val: u32,\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "impl LocalGuard {\n" ++
        "    /| Constructs a `LocalGuard`.\n" ++
        "    pub fn new(val: u32, /): LocalGuard => LocalGuard { val };\n" ++
        "}\n\n" ++
        "impl AutoDrop for LocalGuard {\n" ++
        "    /| Releases `self` at `with` scope exit.\n" ++
        "    pub fn drop(&mut self) {\n" ++
        "        self.val = 0_u32;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Inline sub-module edited incrementally (`SW-047`).\n" ++
        "pub mod SubMod {\n" ++
        "    /| Exported factor inside `SubMod`.\n" ++
        "    pub const FACTOR: u32 = 4_u32;\n" ++
        "}\n\n" ++
        "@compile_assert(@size_of[u32]() == 4_usize, \"u32 size invariant\");\n\n" ++
        "/| Scoped `with` + `@tag_cfg(weight: …)` function.\n" ++
        "@tag_cfg(weight: 10_u32)\n" ++
        "pub fn compute_scoped(): u32 {\n" ++
        "    with guard := LocalGuard.new(SubMod.FACTOR) {\n" ++
        "        return guard.val;\n" ++
        "    }\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", base_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Open clean v1 baseline and confirm `0` diagnostics:
    var turn_open: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_open.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_open, init_req);
    }
    try appendLspFrame(allocator, &turn_open, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &turn_open, lib_uri, 1, base_cx);
    {
        const sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        );
        defer allocator.free(sem_req);
        try appendLspFrame(allocator, &turn_open, sem_req);
    }

    var out_open = try executeSessionTranscript(allocator, &session, turn_open.items);
    defer out_open.deinit(allocator);
    const open_pub_diag = findLastPublishDiagnosticsForUri(out_open.frames, lib_uri).?;
    if (std.mem.indexOf(u8, open_pub_diag, "\"diagnostics\":[]") == null) {
        std.debug.print("unexpected base_cx diagnostics:\n{s}\n", .{open_pub_diag});
    }
    try std.testing.expect(std.mem.indexOf(u8, open_pub_diag, "\"diagnostics\":[]") != null);
    var prev_res_id = try allocator.dupe(u8, extractResultIdSlice(findFrameByIdFragment(out_open.frames, "\"id\":2").?).?);
    defer allocator.free(prev_res_id);

    // [2] Execute 4 ranged break-and-restore cycles across `with`, `mod SubMod`, `@compile_assert`, and `@tag_cfg(weight:)`:
    const BreakRestoreSpec = struct {
        needle: []const u8,
        broken_replacement: []const u8,
        probe_needle: []const u8,
    };
    const cycles = [_]BreakRestoreSpec{
        .{
            .needle = "LocalGuard.new(SubMod.FACTOR)",
            .broken_replacement = "123_u32",
            .probe_needle = "compute_scoped",
        },
        .{
            .needle = "pub const FACTOR: u32 = 4_u32;",
            .broken_replacement = "pub const FACTOR: u32 = \"bad\";",
            .probe_needle = "SubMod",
        },
        .{
            .needle = "@size_of[u32]() == 4_usize",
            .broken_replacement = "@size_of[u32]() == 99_usize",
            .probe_needle = "u32 size invariant",
        },
        .{
            .needle = "weight: 10_u32",
            .broken_replacement = "unknown_key: 10_u32",
            .probe_needle = "TagCfgAttr",
        },
    };

    var doc_ver: i64 = 2;
    for (cycles, 0..) |cycle, cycle_idx| {
        const start_pos = locateUtf8Offset(base_cx, cycle.needle, 0);
        const end_pos = locateUtf8Offset(base_cx, cycle.needle, cycle.needle.len);
        const broken_end_pos = LineChar{
            .line = start_pos.line,
            .character = start_pos.character + @as(u32, @intCast(cycle.broken_replacement.len)),
        };
        const probe_pos = locateUtf8Offset(base_cx, cycle.probe_needle, 1);

        var break_turn: std.ArrayListUnmanaged(u8) = .empty;
        defer break_turn.deinit(allocator);
        try appendRangedDidChangeFrame(
            allocator,
            &break_turn,
            lib_uri,
            doc_ver,
            start_pos,
            end_pos,
            cycle.broken_replacement,
        );
        doc_ver += 1;

        const base_id = 100 + @as(u32, @intCast(cycle_idx * 10));
        const break_reqs = [_][]u8{
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/semanticTokens/full/delta\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
                .{ base_id, lib_uri, prev_res_id },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ base_id + 1, lib_uri, probe_pos.line, probe_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ base_id + 2, lib_uri, probe_pos.line, probe_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ base_id + 3, lib_uri, probe_pos.line, probe_pos.character },
            ),
        };
        defer for (break_reqs) |req_buf| allocator.free(req_buf);
        for (break_reqs) |req_buf| {
            try appendLspFrame(allocator, &break_turn, req_buf);
        }

        var out_break = try executeSessionTranscript(allocator, &session, break_turn.items);
        defer out_break.deinit(allocator);
        const broken_pub = findLastPublishDiagnosticsForUri(out_break.frames, lib_uri).?;
        try std.testing.expect(std.mem.indexOf(u8, broken_pub, "\"diagnostics\":[]") == null);

        var delta_id_buf: [24]u8 = undefined;
        const delta_frame = findFrameByIdFragment(
            out_break.frames,
            try std.fmt.bufPrint(&delta_id_buf, "\"id\":{d}", .{base_id}),
        ).?;
        if (extractResultIdSlice(delta_frame)) |next_id| {
            allocator.free(prev_res_id);
            prev_res_id = try allocator.dupe(u8, next_id);
        }

        var restore_turn: std.ArrayListUnmanaged(u8) = .empty;
        defer restore_turn.deinit(allocator);
        try appendRangedDidChangeFrame(
            allocator,
            &restore_turn,
            lib_uri,
            doc_ver,
            start_pos,
            broken_end_pos,
            cycle.needle,
        );
        doc_ver += 1;
        {
            const sem_full_req = try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/semanticTokens/full\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
                .{ base_id + 5, lib_uri },
            );
            defer allocator.free(sem_full_req);
            try appendLspFrame(allocator, &restore_turn, sem_full_req);
        }

        var out_restore = try executeSessionTranscript(allocator, &session, restore_turn.items);
        defer out_restore.deinit(allocator);
        const restored_pub = findLastPublishDiagnosticsForUri(out_restore.frames, lib_uri).?;
        try std.testing.expect(std.mem.indexOf(u8, restored_pub, "\"diagnostics\":[]") != null);

        var full_id_buf: [24]u8 = undefined;
        const full_frame = findFrameByIdFragment(
            out_restore.frames,
            try std.fmt.bufPrint(&full_id_buf, "\"id\":{d}", .{base_id + 5}),
        ).?;
        if (extractResultIdSlice(full_frame)) |next_id| {
            allocator.free(prev_res_id);
            prev_res_id = try allocator.dupe(u8, next_id);
        }
    }
}

test "test_lsp_phase114g_inline_mod_lexical_scopes_with_guard_and_spaced_dual_use_tokens" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "inline_mod_scopes");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-inline-mod\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const sub_cx =
        "/# Exported Submodule for Spaced Dual-Binding `use ./sub & .Item;` Verification\n" ++
        "/#\n" ++
        "/# Supplies `Item` imported simultaneously alongside the `sub` module namespace.\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Simple exported payload item.\n" ++
        "pub struct Item {\n" ++
        "    /| Stored count.\n" ++
        "    pub count: u32,\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/sub.cx", sub_cx);

    const mod_cx =
        "/# Nested Inline `mod` Lexical Scopes, `with` Guard Navigation & Dual `use` Tokens Fixture\n" ++
        "/#\n" ++
        "/# Exercises `[BUG-D1]` lexical resolution inside `Outer` and `Inner` plus quiet `/` and `&`.\n\n" ++
        "use ./sub & .Item;\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| RAII guard used inside `with guard := …` navigation tests.\n" ++
        "pub struct LocalGuard {\n" ++
        "    /| Payload value.\n" ++
        "    pub val: u32,\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "impl LocalGuard {\n" ++
        "    /| Creates a `LocalGuard`.\n" ++
        "    pub fn new(val: u32, /): LocalGuard => LocalGuard { val };\n" ++
        "}\n\n" ++
        "impl AutoDrop for LocalGuard {\n" ++
        "    /| Zeroes `self.val` on scope exit.\n" ++
        "    pub fn drop(&mut self) {\n" ++
        "        self.val = 0_u32;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Outer inline sub-module (`SW-047`).\n" ++
        "pub mod Outer {\n" ++
        "    /| Private `@attribute_schema` visible inside `Outer` and nested `Inner`.\n" ++
        "    @attribute_schema(targets: [.Fn])\n" ++
        "    struct InOuterAttr {\n" ++
        "        /| Per-invocation quota inside `Outer`.\n" ++
        "        pub quota: u32 = 5_u32,\n" ++
        "    }\n\n" ++
        "    /| Private helper visible to `Outer` and `Inner`.\n" ++
        "    fn outer_secret_fn(): u32 => 10_u32;\n\n" ++
        "    /| Nested private inline sub-module (`SW-047`).\n" ++
        "    mod Inner {\n" ++
        "        /| Private box type visible only inside `Inner`.\n" ++
        "        struct InnerPrivBox {\n" ++
        "            /| Boxed tag.\n" ++
        "            tag: u32,\n" ++
        "        }\n\n" ++
        "        /| Private mode enum tested via `inner_pick(.` completion.\n" ++
        "        enum InnerMode {\n" ++
        "            /| Fast branch.\n" ++
        "            Fast,\n" ++
        "            /| Safe branch.\n" ++
        "            Safe,\n" ++
        "        }\n\n" ++
        "        /| Private helper inside `Inner`.\n" ++
        "        fn inner_pick(mode: InnerMode, /): u32 => match mode {\n" ++
        "            .Fast => 1_u32,\n" ++
        "            .Safe => 2_u32,\n" ++
        "        };\n\n" ++
        "        /| Exercises `@in_outer(quota: …)`, `with guard := …`, and `Inner` lexical completions.\n" ++
        "        @in_outer(quota: 9_u32)\n" ++
        "        pub(super) fn run_inner(seed: Item, /): u32 {\n" ++
        "            let boxed = InnerPrivBox { tag: seed.count +% (sub.Item { count: 2_u32 }).count };\n" ++
        "            with guard := LocalGuard.new(boxed.tag) {\n" ++
        "                return guard.val +% outer_secret_fn() +% inner_pick(.Fast);\n" ++
        "            }\n" ++
        "        }\n" ++
        "    }\n\n" ++
        "    /| Public entrypoint inside `Outer` calling `Inner.run_inner`.\n" ++
        "    pub fn probe_outer(item: Item, /): u32 {\n" ++
        "        return outer_secret_fn() +% Inner.run_inner(item);\n" ++
        "    }\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", mod_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    const outer_decl_pos = locateUtf8Offset(mod_cx, "pub mod Outer", "pub mod ".len + 1);
    const guard_decl_pos = locateUtf8Offset(mod_cx, "with guard := LocalGuard", "with ".len);
    const guard_use_pos = locateUtf8Offset(mod_cx, "return guard.val", "return ".len + 2);
    const in_mod_attr_key_pos = locateUtf8Offset(mod_cx, "@in_outer(quota: 9_u32)", "@in_outer(".len + 2);
    const outer_comp_pos = locateUtf8Offset(mod_cx, "return outer_secret_fn() +% Inner", "return ".len);
    const inner_comp_pos = locateUtf8Offset(mod_cx, "return guard.val +%", "return ".len);
    const inner_call_dot_pos = locateUtf8Offset(mod_cx, "inner_pick(.Fast)", "inner_pick(.".len);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, lib_uri, 1, mod_cx);

    const reqs = [_][]u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"textDocument/documentSymbol\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, outer_decl_pos.line, outer_decl_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":43,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, guard_use_pos.line, guard_use_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":44,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, guard_use_pos.line, guard_use_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":45,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, in_mod_attr_key_pos.line, in_mod_attr_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":46,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, outer_comp_pos.line, outer_comp_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":47,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, inner_comp_pos.line, inner_comp_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":48,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ lib_uri, inner_call_dot_pos.line, inner_call_dot_pos.character },
        ),
    };
    defer for (reqs) |req_buf| allocator.free(req_buf);
    for (reqs) |req_buf| {
        try appendLspFrame(allocator, &inbound, req_buf);
    }

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);

    const pub_diag = findLastPublishDiagnosticsForUri(out.frames, lib_uri).?;
    if (std.mem.indexOf(u8, pub_diag, "\"diagnostics\":[]") == null) {
        std.debug.print("unexpected inline mod diagnostics:\n{s}\n", .{pub_diag});
    }
    try std.testing.expect(std.mem.indexOf(u8, pub_diag, "\"diagnostics\":[]") != null);

    // [1] `documentSymbol`: `Outer` & nested `Inner` carry `SymbolKind.Module` (`"kind":2`, omitting empty `detail`):
    const doc_sym_frame = findFrameByIdFragment(out.frames, "\"id\":40").?;
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_frame, "\"name\":\"Outer\",\"kind\":2") != null);
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_frame, "\"name\":\"Inner\",\"kind\":2") != null);
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_frame, "\"name\":\"InnerPrivBox\"") != null);

    // [2] `semanticTokens/full`: `SEM_TOK_KEYWORD` on `mod`, `SEM_TOK_NAMESPACE` on `Outer`/`Inner`,
    //     and quiet punctuation (`null`) on `/` and `&` in `use ./sub & .Item;`:
    const sem_frame = findFrameByIdFragment(out.frames, "\"id\":41").?;
    const raw_data = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
    defer allocator.free(raw_data);
    const tokens = try decodeSemanticTokensAlloc(allocator, raw_data);
    defer allocator.free(tokens);

    const outer_mod_kw_pos = locateUtf8Offset(mod_cx, "pub mod Outer", "pub ".len);
    const outer_name_pos = locateUtf8Offset(mod_cx, "pub mod Outer", "pub mod ".len);
    const inner_mod_kw_pos = locateUtf8Offset(mod_cx, "mod Inner", 0);
    const inner_name_pos = locateUtf8Offset(mod_cx, "mod Inner", "mod ".len);
    try std.testing.expectEqual(SEM_TOK_KEYWORD, findSemanticTokenAt(tokens, outer_mod_kw_pos, 3).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_NAMESPACE, findSemanticTokenAt(tokens, outer_name_pos, 5).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_KEYWORD, findSemanticTokenAt(tokens, inner_mod_kw_pos, 3).?.tok_type);
    try std.testing.expectEqual(SEM_TOK_NAMESPACE, findSemanticTokenAt(tokens, inner_name_pos, 5).?.tok_type);

    const use_slash_pos = locateUtf8Offset(mod_cx, "use ./sub & .Item;", "use .".len);
    const use_amp_pos = locateUtf8Offset(mod_cx, "use ./sub & .Item;", "use ./sub ".len);
    const use_sub_pos = locateUtf8Offset(mod_cx, "use ./sub & .Item;", "use ./".len);
    try std.testing.expect(findSemanticTokenAt(tokens, use_slash_pos, 1) == null);
    try std.testing.expect(findSemanticTokenAt(tokens, use_amp_pos, 1) == null);
    try std.testing.expectEqual(SEM_TOK_NAMESPACE, findSemanticTokenAt(tokens, use_sub_pos, 3).?.tok_type);

    // [3] Hover on `Outer`, hover/definition on `with guard := …`, and in-mod `@in_outer(quota: …)` hover:
    const hover_outer = findFrameByIdFragment(out.frames, "\"id\":42").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_outer, "Outer") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_outer, "Outer inline sub-module") != null);

    const hover_guard = findFrameByIdFragment(out.frames, "\"id\":43").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_guard, "guard") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_guard, "LocalGuard") != null);

    const def_guard = findFrameByIdFragment(out.frames, "\"id\":44").?;
    var guard_def_buf: [80]u8 = undefined;
    const expected_guard_def = try std.fmt.bufPrint(
        &guard_def_buf,
        "\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ guard_decl_pos.line, guard_decl_pos.character },
    );
    try std.testing.expect(std.mem.indexOf(u8, def_guard, expected_guard_def) != null);

    const hover_in_mod_attr = findFrameByIdFragment(out.frames, "\"id\":45").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_in_mod_attr, "InOuterAttr") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_in_mod_attr, "quota: u32 = 5_u32") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_in_mod_attr, "Per-invocation quota inside `Outer`.") != null);

    // [4] `Ctrl+Space` `textDocument/completion` inside `Outer` vs. `Inner` (`[BUG-D1]`):
    const comp_outer = findFrameByIdFragment(out.frames, "\"id\":46").?;
    try std.testing.expect(std.mem.indexOf(u8, comp_outer, "\"label\":\"outer_secret_fn\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_outer, "\"label\":\"InOuterAttr\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_outer, "\"label\":\"Inner\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_outer, "\"label\":\"inner_pick\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, comp_outer, "\"label\":\"InnerPrivBox\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, comp_outer, "\"label\":\"boxed\"") == null);

    const comp_inner = findFrameByIdFragment(out.frames, "\"id\":47").?;
    try std.testing.expect(std.mem.indexOf(u8, comp_inner, "\"label\":\"inner_pick\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_inner, "\"label\":\"InnerPrivBox\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_inner, "\"label\":\"InnerMode\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_inner, "\"label\":\"outer_secret_fn\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_inner, "\"label\":\"InOuterAttr\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_inner, "\"label\":\"guard\"") != null);

    const comp_inner_call_dot = findFrameByIdFragment(out.frames, "\"id\":48").?;
    try std.testing.expect(std.mem.indexOf(u8, comp_inner_call_dot, "\"label\":\"Fast\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_inner_call_dot, "\"label\":\"Safe\"") != null);
}

test "test_lsp_phase114g_max_unused_ranges_cap_on_large_dead_tail" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "unused_cap_1024");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-cap\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    var src_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer src_buf.deinit(allocator);
    try src_buf.appendSlice(
        allocator,
        "/# `MAX_UNUSED_RANGES = 1024` Bounded Dead-Tail Fixture (`[BUG-D2]`)\n" ++
            "/#\n" ++
            "/# Precedes `1,300` unreachable lines with an early `return` to test `unusedRanges` capping.\n\n" ++
            "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
            "/| Function with an early `return` followed by `1,300` unreachable lines.\n" ++
            "pub fn huge_dead_tail(): u32 {\n" ++
            "    var acc: u32 = 1_u32;\n" ++
            "    return acc;\n",
    );
    var line_i: usize = 0;
    while (line_i < 1300) : (line_i += 1) {
        try src_buf.appendSlice(allocator, "    acc +%= 1_u32;\n");
    }
    try src_buf.appendSlice(allocator, "}\n");
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", src_buf.items);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const lib_disk = try std.fmt.allocPrint(allocator, "{s}/src/lib.cx", .{ws_dir});
    defer allocator.free(lib_disk);
    const lib_uri = try resolvePathToFileUri(allocator, io, lib_disk);
    defer allocator.free(lib_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, lib_uri, 1, src_buf.items);
    {
        const diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":50,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{lib_uri},
        );
        defer allocator.free(diag_req);
        try appendLspFrame(allocator, &inbound, diag_req);
    }

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);

    try std.testing.expectEqual(@as(usize, 1024), lsp_server.MAX_UNUSED_RANGES);

    for ([_][]const u8{
        findLastPublishDiagnosticsForUri(out.frames, lib_uri).?,
        findFrameByIdFragment(out.frames, "\"id\":50").?,
    }) |diag_frame| {
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "W0401") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"tags\":[1]") != null);
        const unused_pos = std.mem.indexOf(u8, diag_frame, "\"unusedRanges\":[").?;
        const unused_slice = diag_frame[unused_pos..];
        try std.testing.expectEqual(
            lsp_server.MAX_UNUSED_RANGES,
            countOccurrences(unused_slice, "{\"start\":{"),
        );
    }
}

test "test_lsp_phase114g_cross_module_bidirectional_attr_key_rename_and_references" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "cross_file_attr_rename");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114g-cross-attr\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const schema_cx =
        "/# Cross-Module `@attribute_schema` Declaration Fixture\n" ++
        "/#\n" ++
        "/# Exports `WorkerJobAttr` (`field_key`) imported selectively by `src/handlers.cx`.\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Worker job routing schema.\n" ++
        "@attribute_schema(targets: [.Fn])\n" ++
        "pub struct WorkerJobAttr {\n" ++
        "    /| Logical queue routing key.\n" ++
        "    pub field_key: str = \"default\",\n" ++
        "    /| Retry ceiling.\n" ++
        "    pub retries: u32 = 2_u32,\n" ++
        "}\n";
    const handlers_cx =
        "/# Cross-Module `@worker_job(field_key: …)` Consumer Fixture\n" ++
        "/#\n" ++
        "/# Exercises bidirectional `F2` rename and cross-file `references` across `schema.cx` and `handlers.cx`.\n\n" ++
        "use ./schema.worker_job;\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| First worker handler.\n" ++
        "@worker_job(field_key: \"alpha\", retries: 4_u32)\n" ++
        "pub fn first_job(): u32 => 1_u32;\n\n" ++
        "/| Second worker handler.\n" ++
        "@worker_job(field_key: \"beta\")\n" ++
        "pub fn second_job(): u32 => 2_u32;\n";

    try writeWorkspaceFile(allocator, io, ws_dir, "src/schema.cx", schema_cx);
    try writeWorkspaceFile(allocator, io, ws_dir, "src/handlers.cx", handlers_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const schema_disk = try std.fmt.allocPrint(allocator, "{s}/src/schema.cx", .{ws_dir});
    defer allocator.free(schema_disk);
    const schema_uri = try resolvePathToFileUri(allocator, io, schema_disk);
    defer allocator.free(schema_uri);
    const handlers_disk = try std.fmt.allocPrint(allocator, "{s}/src/handlers.cx", .{ws_dir});
    defer allocator.free(handlers_disk);
    const handlers_uri = try resolvePathToFileUri(allocator, io, handlers_disk);
    defer allocator.free(handlers_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    const decl_key_pos = locateUtf8Offset(schema_cx, "pub field_key: str", "pub ".len + 2);
    const use_key_pos = locateUtf8Offset(handlers_cx, "field_key: \"alpha\"", 3);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, schema_uri, 1, schema_cx);
    try appendDidOpenFrame(allocator, &inbound, handlers_uri, 1, handlers_cx);

    const reqs = [_][]u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":60,\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ schema_uri, decl_key_pos.line, decl_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":61,\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ handlers_uri, use_key_pos.line, use_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":62,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ schema_uri, decl_key_pos.line, decl_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":63,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"queue_key\"}}}}",
            .{ schema_uri, decl_key_pos.line, decl_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":64,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ handlers_uri, use_key_pos.line, use_key_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":65,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"topic_key\"}}}}",
            .{ handlers_uri, use_key_pos.line, use_key_pos.character },
        ),
    };
    defer for (reqs) |req_buf| allocator.free(req_buf);
    for (reqs) |req_buf| {
        try appendLspFrame(allocator, &inbound, req_buf);
    }

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);

    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out.frames, schema_uri).?, "\"diagnostics\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out.frames, handlers_uri).?, "\"diagnostics\":[]") != null,
    );

    // Cross-file `references` from both `schema.cx` declaration and `handlers.cx` `@worker_job(field_key: …)` site:
    for ([_][]const u8{ "\"id\":60", "\"id\":61" }) |ref_id| {
        const ref_frame = findFrameByIdFragment(out.frames, ref_id).?;
        try std.testing.expectEqual(@as(usize, 3), countOccurrences(ref_frame, "\"uri\":"));
        try std.testing.expectEqual(@as(usize, 1), countOccurrences(ref_frame, schema_uri));
        try std.testing.expectEqual(@as(usize, 2), countOccurrences(ref_frame, handlers_uri));
    }

    // Direction 1 (`schema.cx` `pub field_key:` -> `@worker_job(field_key: …)` in `handlers.cx`):
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":62").?, "\"placeholder\":\"field_key\"") != null,
    );
    const rename_from_schema = findFrameByIdFragment(out.frames, "\"id\":63").?;
    try std.testing.expect(std.mem.indexOf(u8, rename_from_schema, schema_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, rename_from_schema, handlers_uri) != null);
    try std.testing.expectEqual(@as(usize, 3), countOccurrences(rename_from_schema, "\"newText\":\"queue_key\""));

    // Direction 2 (`handlers.cx` `@worker_job(field_key: …)` -> `pub field_key:` in `schema.cx`):
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":64").?, "\"placeholder\":\"field_key\"") != null,
    );
    const rename_from_handler = findFrameByIdFragment(out.frames, "\"id\":65").?;
    try std.testing.expect(std.mem.indexOf(u8, rename_from_handler, schema_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, rename_from_handler, handlers_uri) != null);
    try std.testing.expectEqual(@as(usize, 3), countOccurrences(rename_from_handler, "\"newText\":\"topic_key\""));
}
