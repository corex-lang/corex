//! Phase 10 Language Server Protocol (`LSP 3.17`) End-to-End Verification Suite
//!
//! Exercises `corex.lsp_server.runServerStream`, `corex.VfsSourceMap`, and `corex.CompilerDb` across
//! the complete LSP 3.17 lifecycle, UTF-16 vs. UTF-8 astral position negotiation, `didChange` batch
//! coalescing, `$/cancelRequest` pre-draining, push/pull diagnostics, semantic token deltas, `DR-17`
//! contract/capability hovers, cross-file navigation, inlay hints, hygienic renames, and formatting.
//!
//! All multi-file workspace fixtures execute inside isolated `.zig-cache/tmp/phase10_lsp_*` directories
//! under `std.testing.allocator` with zero memory leaks and zero host-state side effects.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const lsp_server = corex.lsp_server;
const LspServerOptions = lsp_server.LspServerOptions;

// ---------------------------------------- TYPES ----------------------------------------

/// Parsed `SemanticTokensEdit` record decoded from a `semanticTokens/full/delta` JSON response.
const DecodedSemanticEdit = struct {
    /// Zero-based start offset in the previous `u32` token data array.
    start: usize,
    /// Number of `u32` elements deleted starting at `start`.
    delete_count: usize,
    /// Owned slice of replacement `u32` elements inserted at `start`.
    replacement: []u32,

    /// Releases the owned `replacement` slice.
    fn deinit(self: *DecodedSemanticEdit, allocator: std.mem.Allocator) void {
        allocator.free(self.replacement);
        self.* = undefined;
    }
};

/// Captured exit status and outbound JSON-RPC frame payloads from a `runServerStream` session.
const LspTranscriptOutcome = struct {
    /// Process exit status returned by `lsp_server.runServerStream`.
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

/// Monotonic sequence counter guaranteeing collision-free temporary directories across test threads.
var next_workspace_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// ------------------- JSON-RPC Wire Helpers --------------------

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

/// Feeds `inbound_bytes` into an existing `LspSession` and extracts all outbound JSON bodies.
fn executeSessionTranscript(
    allocator: std.mem.Allocator,
    session: *lsp_server.LspSession,
    inbound_bytes: []const u8,
) !LspTranscriptOutcome {
    var fixed_reader = std.Io.Reader.fixed(inbound_bytes);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

    const exit_status = try session.feedStream(&fixed_reader, &out_alloc.writer);
    return buildTranscriptOutcome(allocator, exit_status, out_alloc.written());
}

/// Executes `lsp_server.runServerStream` over `inbound_bytes` and extracts all outbound JSON bodies.
fn executeLspTranscript(
    allocator: std.mem.Allocator,
    io: std.Io,
    inbound_bytes: []const u8,
    log_writer: ?*std.Io.Writer,
    options: LspServerOptions,
) !LspTranscriptOutcome {
    var fixed_reader = std.Io.Reader.fixed(inbound_bytes);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

    const exit_status = try lsp_server.runServerStream(
        allocator,
        io,
        null,
        &fixed_reader,
        &out_alloc.writer,
        log_writer,
        options,
    );
    return buildTranscriptOutcome(allocator, exit_status, out_alloc.written());
}

/// Finds the first outbound JSON frame containing `id_fragment`, or `null` if absent.
fn findFrameByIdFragment(frames: []const []const u8, id_fragment: []const u8) ?[]const u8 {
    for (frames) |frame_json| {
        if (std.mem.indexOf(u8, frame_json, id_fragment) != null) return frame_json;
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

/// Extracts the first `SemanticTokensEdit` (`start`, `deleteCount`, `data`) from a delta response frame.
fn extractFirstSemanticDeltaEdit(
    allocator: std.mem.Allocator,
    delta_json: []const u8,
) !DecodedSemanticEdit {
    const edits_pos = std.mem.indexOf(u8, delta_json, "\"edits\":[{") orelse return error.MissingEdits;
    const sub_slice = delta_json[edits_pos..];

    const start_marker = "\"start\":";
    const start_val_off = (std.mem.indexOf(u8, sub_slice, start_marker) orelse return error.MissingStart) +
        start_marker.len;
    const start_comma = std.mem.indexOfScalarPos(u8, sub_slice, start_val_off, ',') orelse return error.MalformedEdit;

    const del_marker = "\"deleteCount\":";
    const del_val_off = (std.mem.indexOf(u8, sub_slice, del_marker) orelse return error.MissingDeleteCount) +
        del_marker.len;
    const del_comma = std.mem.indexOfScalarPos(u8, sub_slice, del_val_off, ',') orelse return error.MalformedEdit;

    return .{
        .start = try std.fmt.parseUnsigned(usize, sub_slice[start_val_off..start_comma], 10),
        .delete_count = try std.fmt.parseUnsigned(usize, sub_slice[del_val_off..del_comma], 10),
        .replacement = try extractJsonU32Array(allocator, sub_slice[del_comma..], "\"data\":["),
    };
}

// ----------------- Workspace Fixture Helpers ------------------

/// Creates an isolated `.zig-cache/tmp/phase10_lsp_<label>_<seq>` directory and returns its relative path.
fn createTempWorkspaceDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const rel_dir = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/tmp/phase10_lsp_{s}_{d}",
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
    var i: usize = 0;
    while (i < real_os_path.len) : (i += 1) {
        norm_buf[i] = if (real_os_path[i] == '\\') '/' else real_os_path[i];
    }
    if (norm_buf.len >= 2 and std.ascii.isAlphabetic(norm_buf[0]) and norm_buf[1] == ':') {
        norm_buf[0] = std.ascii.toLower(norm_buf[0]);
        return std.fmt.allocPrint(allocator, "file:///{s}", .{norm_buf});
    } else if (norm_buf.len > 0 and norm_buf[0] == '/') {
        return std.fmt.allocPrint(allocator, "file://{s}", .{norm_buf});
    }
    return std.fmt.allocPrint(allocator, "file:///{s}", .{norm_buf});
}

// ---------------------------------------- MAIN -----------------------------------------

// ----------------- LSP 3.17 End-to-End Tests ------------------

test "test_lsp_lifecycle_utf16_vs_utf8_encoding_and_surrogate_positions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Sending `exit` without a preceding `shutdown` must return non-zero exit code `1`:
    {
        var ungraceful_in: std.ArrayListUnmanaged(u8) = .empty;
        defer ungraceful_in.deinit(allocator);
        try appendLspFrame(
            allocator,
            &ungraceful_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}",
        );
        var ungraceful_out = try executeLspTranscript(allocator, io, ungraceful_in.items, null, .{});
        defer ungraceful_out.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 1), ungraceful_out.exit_code);
    }

    // [2] Verify pre-init `-32002`, default `utf-16` vs negotiated `utf-8`, and post-shutdown `-32600`;
    // `"𐍈"` (`U+10348`) + `"𝐀"` (`U+1D400`) on line 2 = 8 UTF-8 bytes vs 4 UTF-16 code units (`+4` delta):
    for ([_]bool{ false, true }) |is_utf8_mode| {
        var inbound: std.ArrayListUnmanaged(u8) = .empty;
        defer inbound.deinit(allocator);

        // Pre-init notification is ignored silently; pre-init request `#10` must return `-32002`:
        try appendLspFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}",
        );
        try appendLspFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/hover\",\"params\":{}}",
        );

        // `initialize` (`#1`); omit `positionEncodings` for default `utf-16`, or negotiate `utf-8`:
        const init_json = if (is_utf8_mode)
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
                "\"general\":{\"positionEncodings\":[\"utf-8\",\"utf-16\"]},\"textDocument\":{\"diagnostic\":{}}}}}"
        else
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
                "\"textDocument\":{\"diagnostic\":{}}}}}";
        try appendLspFrame(allocator, &inbound, init_json);
        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
        try appendLspFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"method\":\"$/setTrace\",\"params\":{\"value\":\"messages\"}}",
        );

        // Duplicate `initialize` (`#11`) must be rejected with `-32600` (`InvalidRequest`):
        try appendLspFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}",
        );

        const astral_uri = "file:///D%3A/virt/astral_probe.cx";
        const astral_src =
            "pub fn id_fn(val_in: i32): i32 { return val_in; }\n" ++
            "pub fn astral_probe(): i32 {\n" ++
            "    let glyph_pair = \"𐍈𝐀\"; let target_num: i32 = 100; let out_v = id_fn(target_num);\n" ++
            "    _ = glyph_pair;\n" ++
            "    return out_v;\n" ++
            "}\n";
        try appendDidOpenFrame(allocator, &inbound, astral_uri, 1, astral_src);

        // Hover on `id_fn` call (`72..77` in UTF-8 vs `68..73` in UTF-16 on line 2):
        const hover_col: u32 = if (is_utf8_mode) 74 else 70;
        const hover_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":2,\"character\":{d}}}}}}}",
            .{ astral_uri, hover_col },
        );
        defer allocator.free(hover_req);
        try appendLspFrame(allocator, &inbound, hover_req);

        // `didChange` replacing `100` (`55..58` in UTF-8 vs `51..54` in UTF-16 on line 2) with `"\\uD800\\uDF48"` (`"𐍈"` -> `E0401`):
        const lit_start_col: u32 = if (is_utf8_mode) 55 else 51;
        const change_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":2,\"character\":{d}}}," ++
                "\"end\":{{\"line\":2,\"character\":{d}}}}},\"text\":\"\\\"\\uD800\\uDF48\\\"\"}}]}}}}",
            .{ astral_uri, lit_start_col, lit_start_col + 3 },
        );
        defer allocator.free(change_req);
        try appendLspFrame(allocator, &inbound, change_req);

        // Pull `textDocument/diagnostic` (`#3`) to verify `E0401` column span after `"𐍈𝐀"`:
        try appendLspFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\",\"params\":" ++
                "{\"textDocument\":{\"uri\":\"file:///D%3A/virt/astral_probe.cx\"}}}",
        );

        // `shutdown` (`#4`), post-shutdown request (`#5` -> `-32600`), and `exit` (`0`):
        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"shutdown\",\"params\":null}");
        try appendLspFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{}}",
        );
        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var trace_buf = std.Io.Writer.Allocating.init(allocator);
        defer trace_buf.deinit();
        var outcome = try executeLspTranscript(allocator, io, inbound.items, &trace_buf.writer, .{});
        defer outcome.deinit(allocator);

        try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, trace_buf.written(), "[corex-lsp] ->") != null);

        try std.testing.expect(
            std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":10").?, "-32002") != null,
        );

        const expected_enc = if (is_utf8_mode) "\"positionEncoding\":\"utf-8\"" else "\"positionEncoding\":\"utf-16\"";
        try std.testing.expect(
            std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":1,").?, expected_enc) != null,
        );

        try std.testing.expect(
            std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":11").?, "-32600") != null,
        );

        const hover_resp = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
        const expected_hover_range = if (is_utf8_mode)
            "\"range\":{\"start\":{\"line\":2,\"character\":72},\"end\":{\"line\":2,\"character\":77}}"
        else
            "\"range\":{\"start\":{\"line\":2,\"character\":68},\"end\":{\"line\":2,\"character\":73}}";
        try std.testing.expect(
            std.mem.indexOf(u8, hover_resp, "pub fn id_fn(val_in: i32): i32") != null,
        );
        try std.testing.expect(std.mem.indexOf(u8, hover_resp, expected_hover_range) != null);

        const diag_resp = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
        // `"𐍈"` literal (`"\"𐍈\""`) spans 6 UTF-8 bytes (`55..61`) vs 4 UTF-16 code units (`51..55`):
        const expected_diag_range = if (is_utf8_mode)
            "\"range\":{\"start\":{\"line\":2,\"character\":55},\"end\":{\"line\":2,\"character\":61}}"
        else
            "\"range\":{\"start\":{\"line\":2,\"character\":51},\"end\":{\"line\":2,\"character\":55}}";
        try std.testing.expect(std.mem.indexOf(u8, diag_resp, "\"code\":\"E0401\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_resp, expected_diag_range) != null);

        try std.testing.expect(
            std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":4").?, "\"result\":null") != null,
        );
        try std.testing.expect(
            std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "-32600") != null,
        );
    }
}

test "test_lsp_did_change_coalescing_cancellation_and_diagnostics" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const diag_uri = "file:///D%3A/virt/coalesce_diag.cx";
    const initial_cx =
        "@linear\n" ++
        "pub struct LeaseHandle {\n" ++
        "    pub id_num: i32,\n" ++
        "}\n" ++
        "pub fn consume_lease(lease: own LeaseHandle): i32 {\n" ++
        "    let LeaseHandle { id_num } = lease;\n" ++
        "    return id_num;\n" ++
        "}\n" ++
        "@deprecated(since: \"0.1.0\", reason: \"use modern_inc\", upgrade: \"modern_inc($0)\")\n" ++
        "pub fn legacy_inc(val: i32): i32 {\n" ++
        "    return val + 1;\n" ++
        "}\n" ++
        "pub fn modern_inc(val: i32): i32 {\n" ++
        "    return val + 2;\n" ++
        "}\n" ++
        "pub fn trigger_all(lease: own LeaseHandle): i32 {\n" ++
        "    let unused_local = 10;\n" ++
        "    let first_use = consume_lease(own lease);\n" ++
        "    let second_use = consume_lease(own lease);\n" ++
        "    return legacy_inc(first_use + second_use);\n" ++
        "}\n";

    // [1] Push diagnostics mode; verify 3 consecutive `didChange` frames coalesce into 1 `version: 4` push
    //     and pipelined `$/cancelRequest` pre-drain returns `-32800` for both int and string IDs:
    {
        var push_in: std.ArrayListUnmanaged(u8) = .empty;
        defer push_in.deinit(allocator);

        // Omit `capabilities.textDocument.diagnostic` so push `publishDiagnostics` is active:
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
                "\"general\":{\"positionEncodings\":[\"utf-8\"]}}}}",
        );
        try appendDidOpenFrame(allocator, &push_in, diag_uri, 1, initial_cx);

        // Three consecutive buffered `didChange` notifications (`v2` -> `v3` -> `v4`) on `unused_local` literal:
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{" ++
                "\"textDocument\":{\"uri\":\"file:///D%3A/virt/coalesce_diag.cx\",\"version\":2}," ++
                "\"contentChanges\":[{\"range\":{\"start\":{\"line\":16,\"character\":23}," ++
                "\"end\":{\"line\":16,\"character\":25}},\"text\":\"20\"}]}}",
        );
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{" ++
                "\"textDocument\":{\"uri\":\"file:///D%3A/virt/coalesce_diag.cx\",\"version\":3}," ++
                "\"contentChanges\":[{\"range\":{\"start\":{\"line\":16,\"character\":23}," ++
                "\"end\":{\"line\":16,\"character\":25}},\"text\":\"30\"}]}}",
        );
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{" ++
                "\"textDocument\":{\"uri\":\"file:///D%3A/virt/coalesce_diag.cx\",\"version\":4}," ++
                "\"contentChanges\":[{\"range\":{\"start\":{\"line\":16,\"character\":23}," ++
                "\"end\":{\"line\":16,\"character\":25}},\"text\":\"45\"}]}}",
        );

        // Pipelined requests `#51` and `"cancel-str-id"` immediately followed by `$/cancelRequest`:
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"id\":51,\"method\":\"workspace/symbol\",\"params\":{\"query\":\"lease\"}}",
        );
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"id\":\"cancel-str-id\",\"method\":\"textDocument/documentSymbol\"," ++
                "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/coalesce_diag.cx\"}}}",
        );
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":51}}",
        );
        try appendLspFrame(
            allocator,
            &push_in,
            "{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":\"cancel-str-id\"}}",
        );
        try appendLspFrame(allocator, &push_in, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
        try appendLspFrame(allocator, &push_in, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var push_out = try executeLspTranscript(allocator, io, push_in.items, null, .{});
        defer push_out.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), push_out.exit_code);

        var has_push_v1 = false;
        var has_push_v2_or_v3 = false;
        var push_v4_frame: ?[]const u8 = null;
        for (push_out.frames) |frame_json| {
            if (std.mem.indexOf(u8, frame_json, "\"method\":\"textDocument/publishDiagnostics\"") == null) continue;
            if (std.mem.indexOf(u8, frame_json, "\"version\":1") != null) has_push_v1 = true;
            if (std.mem.indexOf(u8, frame_json, "\"version\":2") != null or
                std.mem.indexOf(u8, frame_json, "\"version\":3") != null)
            {
                has_push_v2_or_v3 = true;
            }
            if (std.mem.indexOf(u8, frame_json, "\"version\":4") != null) push_v4_frame = frame_json;
        }
        try std.testing.expect(has_push_v1);
        try std.testing.expect(!has_push_v2_or_v3);
        try std.testing.expect(push_v4_frame != null);

        // Verify `W0402` (`tags:[1]`), `W0403` (`tags:[2]`), and `E0313` `relatedInformation` in push payload:
        try std.testing.expect(std.mem.indexOf(u8, push_v4_frame.?, "\"code\":\"W0402/unused-binding\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, push_v4_frame.?, "\"tags\":[1]") != null);
        try std.testing.expect(std.mem.indexOf(u8, push_v4_frame.?, "\"code\":\"W0403/deprecated-use\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, push_v4_frame.?, "\"tags\":[2]") != null);
        try std.testing.expect(std.mem.indexOf(u8, push_v4_frame.?, "\"code\":\"E0313\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, push_v4_frame.?, "\"relatedInformation\":[{") != null);

        try std.testing.expect(
            std.mem.indexOf(u8, findFrameByIdFragment(push_out.frames, "\"id\":51").?, "-32800") != null,
        );
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                findFrameByIdFragment(push_out.frames, "\"id\":\"cancel-str-id\"").?,
                "-32800",
            ) != null,
        );
    }

    // [2] Pull `textDocument/diagnostic` mode; verify `full` report + `previousResultId` `"unchanged"` caching:
    {
        var pull_in: std.ArrayListUnmanaged(u8) = .empty;
        defer pull_in.deinit(allocator);

        try appendLspFrame(
            allocator,
            &pull_in,
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
                "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
        );
        try appendDidOpenFrame(allocator, &pull_in, diag_uri, 1, initial_cx);
        try appendLspFrame(
            allocator,
            &pull_in,
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{" ++
                "\"textDocument\":{\"uri\":\"file:///D%3A/virt/coalesce_diag.cx\"}}}",
        );
        try appendLspFrame(allocator, &pull_in, "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
        try appendLspFrame(allocator, &pull_in, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var first_pull_out = try executeLspTranscript(allocator, io, pull_in.items, null, .{});
        defer first_pull_out.deinit(allocator);

        for (first_pull_out.frames) |frame_json| {
            try std.testing.expect(
                std.mem.indexOf(u8, frame_json, "\"method\":\"textDocument/publishDiagnostics\"") == null,
            );
        }

        const full_diag = findFrameByIdFragment(first_pull_out.frames, "\"id\":2").?;
        try std.testing.expect(std.mem.indexOf(u8, full_diag, "\"kind\":\"full\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, full_diag, "\"code\":\"W0402/unused-binding\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, full_diag, "\"tags\":[1]") != null);
        try std.testing.expect(std.mem.indexOf(u8, full_diag, "\"code\":\"W0403/deprecated-use\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, full_diag, "\"tags\":[2]") != null);
        try std.testing.expect(std.mem.indexOf(u8, full_diag, "\"relatedInformation\":[{") != null);

        const cached_res_id = extractResultIdSlice(full_diag).?;
        try std.testing.expectEqual(@as(usize, 32), cached_res_id.len);

        // Re-query with `previousResultId` in a fresh multi-step session to assert `"kind":"unchanged"`:
        var unchanged_in: std.ArrayListUnmanaged(u8) = .empty;
        defer unchanged_in.deinit(allocator);
        try appendLspFrame(
            allocator,
            &unchanged_in,
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
                "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
        );
        try appendDidOpenFrame(allocator, &unchanged_in, diag_uri, 1, initial_cx);
        const re_pull_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
            .{ diag_uri, cached_res_id },
        );
        defer allocator.free(re_pull_req);
        try appendLspFrame(allocator, &unchanged_in, re_pull_req);
        try appendLspFrame(
            allocator,
            &unchanged_in,
            "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}",
        );
        try appendLspFrame(allocator, &unchanged_in, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var unchanged_out = try executeLspTranscript(allocator, io, unchanged_in.items, null, .{});
        defer unchanged_out.deinit(allocator);
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                findFrameByIdFragment(unchanged_out.frames, "\"id\":2").?,
                "\"kind\":\"unchanged\"",
            ) != null,
        );
    }
}

test "test_lsp_semantic_tokens_delta_hover_and_dr17_contracts" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const sem_uri = "file:///D%3A/virt/sem_contracts.cx";
    const contracts_cx =
        "pub const HEADER_SEED: i32 = 7; // trailing comment on previous constant\n" ++
        "/| Clamps telemetry sample within real-time bounds.\n" ++
        "@no_alloc\n" ++
        "@no_panic\n" ++
        "@max_stack(256)\n" ++
        "pub fn clamp_sample(sample: i32, ceiling: i32): i32 {\n" ++
        "    if sample > ceiling {\n" ++
        "        return ceiling;\n" ++
        "    }\n" ++
        "    return sample;\n" ++
        "}\n" ++
        "/| Reads raw MMIO status word.\n" ++
        "pub fn read_mmio_word(reg_addr: *i32): i32 {\n" ++
        "    return unsafe { reg_addr.* };\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, sem_uri, 1, contracts_cx);

    // `semanticTokens/full` (`#2`) -> `resultId` `"0000000000000001"`, then `full/delta` (`#3`) unchanged:
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full/delta\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"}," ++
            "\"previousResultId\":\"0000000000000001\"}}",
    );

    // `semanticTokens/range` (`#4`) restricted to lines `5..10`:
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/semanticTokens/range\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"}," ++
            "\"range\":{\"start\":{\"line\":5,\"character\":0},\"end\":{\"line\":10,\"character\":2}}}}",
    );

    // Mutate `7` -> `4096` on line 0 (`version: 2`), then query `full/delta` (`#5` against `"0000000000000002"`) and `full` (`#6`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\",\"version\":2}," ++
            "\"contentChanges\":[{\"range\":{\"start\":{\"line\":0,\"character\":29}," ++
            "\"end\":{\"line\":0,\"character\":30}},\"text\":\"4096\"}]}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/semanticTokens/full/delta\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"}," ++
            "\"previousResultId\":\"0000000000000002\"}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"}}}",
    );

    // Hover on `@no_alloc @no_panic @max_stack(256)` `clamp_sample` (`#7`, line 5, col 8) and `read_mmio_word` (`#8`, line 12, col 8):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"},\"position\":{\"line\":5,\"character\":8}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/sem_contracts.cx\"},\"position\":{\"line\":12,\"character\":8}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // [1] Verify 5-int full stream, empty unchanged delta, and viewport range clipping:
    const full_v1_data = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":2").?,
        "\"data\":[",
    );
    defer allocator.free(full_v1_data);
    try std.testing.expect(full_v1_data.len >= 25);
    try std.testing.expectEqual(@as(usize, 0), full_v1_data.len % 5);

    // Verify `/|` outer doc comment marker on line 1 (`character == 0`) emits `length == 2` (`comment` + `documentation`):
    var v1_line: u32 = 0;
    var v1_col: u32 = 0;
    var saw_slash_pipe_len2 = false;
    var v1_idx: usize = 0;
    while (v1_idx + 5 <= full_v1_data.len) : (v1_idx += 5) {
        if (full_v1_data[v1_idx] > 0) {
            v1_line += full_v1_data[v1_idx];
            v1_col = full_v1_data[v1_idx + 1];
        } else {
            v1_col += full_v1_data[v1_idx + 1];
        }
        if (v1_line == 1 and v1_col == 0) {
            try std.testing.expectEqual(@as(u32, 2), full_v1_data[v1_idx + 2]);
            try std.testing.expectEqual(@as(u32, 15), full_v1_data[v1_idx + 3]);
            try std.testing.expect((full_v1_data[v1_idx + 4] & (1 << 8)) != 0);
            saw_slash_pipe_len2 = true;
        }
    }
    try std.testing.expect(saw_slash_pipe_len2);

    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":3").?, "\"edits\":[]") != null,
    );

    const range_data = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":4").?,
        "\"data\":[",
    );
    defer allocator.free(range_data);
    try std.testing.expect(range_data.len > 0 and range_data.len < full_v1_data.len);
    try std.testing.expectEqual(@as(usize, 0), range_data.len % 5);

    // [2] Apply `semanticTokens/full/delta` edit to `full_v1_data` and assert exact equality with `full_v2_data`:
    var sem_edit = try extractFirstSemanticDeltaEdit(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":5").?,
    );
    defer sem_edit.deinit(allocator);

    const full_v2_data = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":6").?,
        "\"data\":[",
    );
    defer allocator.free(full_v2_data);

    var patched_tokens: std.ArrayListUnmanaged(u32) = .empty;
    defer patched_tokens.deinit(allocator);
    try patched_tokens.appendSlice(allocator, full_v1_data[0..sem_edit.start]);
    try patched_tokens.appendSlice(allocator, sem_edit.replacement);
    try patched_tokens.appendSlice(allocator, full_v1_data[sem_edit.start + sem_edit.delete_count ..]);
    try std.testing.expectEqualSlices(u32, full_v2_data, patched_tokens.items);

    // [3] Verify `DR-17` contract verification, stack budget, pure vs `[unsafe_op]` capabilities, and `/|` docs:
    const clamp_hover = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
    try std.testing.expect(
        std.mem.indexOf(u8, clamp_hover, "pub fn clamp_sample(sample: i32, ceiling: i32): i32") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, clamp_hover, "✓") == null);
    try std.testing.expect(std.mem.indexOf(u8, clamp_hover, "⚠") == null);
    try std.testing.expect(std.mem.indexOf(u8, clamp_hover, "(verified)") == null);
    try std.testing.expect(std.mem.indexOf(u8, clamp_hover, "**caps:**") == null);
    try std.testing.expect(std.mem.indexOf(u8, clamp_hover, "**stack:**") != null);
    try std.testing.expect(std.mem.indexOf(u8, clamp_hover, "(budget: 256 B)") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, clamp_hover, "Clamps telemetry sample within real-time bounds.") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, clamp_hover, "trailing comment on previous constant") == null,
    );

    const mmio_hover = findFrameByIdFragment(outcome.frames, "\"id\":8").?;
    try std.testing.expect(
        std.mem.indexOf(u8, mmio_hover, "pub fn read_mmio_word(reg_addr: *i32): i32") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, mmio_hover, "**caps:** `[unsafe_op]`") != null);
    try std.testing.expect(std.mem.indexOf(u8, mmio_hover, "Reads raw MMIO status word.") != null);
}

test "test_lsp_navigation_visibility_references_symbols_and_inlay_hints" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "nav_refs");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-nav-refs\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const geom_cx =
        "pub struct Vec2 {\n" ++
        "    pub x_coord: i32,\n" ++
        "    pub y_coord: i32,\n" ++
        "    secret_tag: i32 = 0,\n" ++
        "}\n" ++
        "impl Vec2 {\n" ++
        "    pub fn length_sq(&self): i32 {\n" ++
        "        return self.x_coord * self.x_coord + self.y_coord * self.y_coord + self.secret_tag;\n" ++
        "    }\n" ++
        "}\n" ++
        "fn internal_bias(raw_v: i32): i32 {\n" ++
        "    return raw_v + 1;\n" ++
        "}\n" ++
        "@no_alloc\n" ++
        "pub fn make_vec2(px: i32, py: i32): Vec2 {\n" ++
        "    return Vec2 { x_coord: internal_bias(px), y_coord: py };\n" ++
        "}\n" ++
        "pub fn shift_vec2(target: &mut Vec2, delta_x: i32) {\n" ++
        "    target.x_coord = target.x_coord + delta_x;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/geom.cx", geom_cx);

    const peer_cx =
        "fn internal_bias(other_v: i32): i32 {\n" ++
        "    return other_v - 1;\n" ++
        "}\n" ++
        "pub fn peer_metric(): i32 {\n" ++
        "    return internal_bias(9);\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/peer.cx", peer_cx);

    const main_cx =
        "/# Demo Entrypoint\n" ++
        "use ./peer;\n" ++
        "use ./geom.{Vec2, make_vec2, shift_vec2};\n" ++
        "pub fn run_demo(): i32 {\n" ++
        "    var origin = make_vec2(3, 4);\n" ++
        "    shift_vec2(&mut origin, 5);\n" ++
        "    let norm_val = origin.length_sq();\n" ++
        "    return norm_val + peer.peer_metric();\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const ws_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);

    const geom_path = try std.fmt.allocPrint(allocator, "{s}/src/geom.cx", .{ws_dir});
    defer allocator.free(geom_path);
    const geom_uri = try resolvePathToFileUri(allocator, io, geom_path);
    defer allocator.free(geom_uri);

    const peer_path = try std.fmt.allocPrint(allocator, "{s}/src/peer.cx", .{ws_dir});
    defer allocator.free(peer_path);
    const peer_uri = try resolvePathToFileUri(allocator, io, peer_path);
    defer allocator.free(peer_uri);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    const init_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
            "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
            "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
        .{ws_uri},
    );
    defer allocator.free(init_req);
    try appendLspFrame(allocator, &inbound, init_req);
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_cx);
    try appendDidOpenFrame(allocator, &inbound, geom_uri, 1, geom_cx);

    // `#2` Cross-file `definition` on `make_vec2` call in `src/main.cx` (line 4, col 20 -> `src/geom.cx` line 14):
    const def_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/definition\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":4,\"character\":20}}}}}}",
        .{main_uri},
    );
    defer allocator.free(def_req);
    try appendLspFrame(allocator, &inbound, def_req);

    // `#3` Cross-file `typeDefinition` on `origin` in `src/main.cx` (line 4, col 9 -> `pub struct Vec2` in `src/geom.cx`):
    const typedef_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/typeDefinition\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":4,\"character\":9}}}}}}",
        .{main_uri},
    );
    defer allocator.free(typedef_req);
    try appendLspFrame(allocator, &inbound, typedef_req);

    // `#4` Public `references` on `make_vec2` in `src/geom.cx` (line 14, col 9 -> hits in both `geom.cx` & `main.cx`):
    const pub_refs_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/references\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":14,\"character\":9}}," ++
            "\"context\":{{\"includeDeclaration\":true}}}}}}",
        .{geom_uri},
    );
    defer allocator.free(pub_refs_req);
    try appendLspFrame(allocator, &inbound, pub_refs_req);

    // `#5` Private `Visibility`-pruned `references` on `internal_bias` in `src/geom.cx` (line 10, col 5 -> excludes `peer.cx`):
    const priv_refs_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/references\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":10,\"character\":5}}," ++
            "\"context\":{{\"includeDeclaration\":true}}}}}}",
        .{geom_uri},
    );
    defer allocator.free(priv_refs_req);
    try appendLspFrame(allocator, &inbound, priv_refs_req);

    // `#6` Intra-file `documentHighlight` on `origin` in `src/main.cx` (line 4, col 9 -> Write `3` & Read `2`):
    const hl_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/documentHighlight\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":4,\"character\":9}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hl_req);
    try appendLspFrame(allocator, &inbound, hl_req);

    // `#7` Hierarchical `documentSymbol` on `src/geom.cx` & `#8` `workspace/symbol` (`"make_vec"`):
    const doc_sym_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/documentSymbol\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{geom_uri},
    );
    defer allocator.free(doc_sym_req);
    try appendLspFrame(allocator, &inbound, doc_sym_req);
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"workspace/symbol\",\"params\":{\"query\":\"make_vec\"}}",
    );

    // `#9` `signatureHelp` inside `shift_vec2(&mut origin, 5)` at arg 1 (line 5, col 28) & `#10` `inlayHint` on `main.cx`:
    const sig_help_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/signatureHelp\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":5,\"character\":28}}}}}}",
        .{main_uri},
    );
    defer allocator.free(sig_help_req);
    try appendLspFrame(allocator, &inbound, sig_help_req);

    const inlay_main_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/inlayHint\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":9,\"character\":0}}}}}}}}",
        .{main_uri},
    );
    defer allocator.free(inlay_main_req);
    try appendLspFrame(allocator, &inbound, inlay_main_req);

    // `#11` Lexical scope `completion` at start of line 7 in `main.cx`, then `didChange` (`origin.`) + `#12` dot `completion`:
    const scope_comp_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/completion\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":7,\"character\":4}}}}}}",
        .{main_uri},
    );
    defer allocator.free(scope_comp_req);
    try appendLspFrame(allocator, &inbound, scope_comp_req);

    const dot_change_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
            "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":7,\"character\":0}}," ++
            "\"end\":{{\"line\":7,\"character\":0}}}},\"text\":\"    let dot_probe = origin.\\n\"}}]}}}}",
        .{main_uri},
    );
    defer allocator.free(dot_change_req);
    try appendLspFrame(allocator, &inbound, dot_change_req);

    const dot_comp_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/completion\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":7,\"character\":27}}}}}}",
        .{main_uri},
    );
    defer allocator.free(dot_comp_req);
    try appendLspFrame(allocator, &inbound, dot_comp_req);

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    const def_resp = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, def_resp, geom_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, def_resp, "\"line\":14") != null);

    const typedef_resp = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, typedef_resp, geom_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, typedef_resp, "\"line\":0") != null);

    const pub_refs_resp = findFrameByIdFragment(outcome.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, pub_refs_resp, geom_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, pub_refs_resp, main_uri) != null);

    const priv_refs_resp = findFrameByIdFragment(outcome.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, priv_refs_resp, geom_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, priv_refs_resp, peer_uri) == null);

    const hl_resp = findFrameByIdFragment(outcome.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, hl_resp, "\"kind\":3") != null);
    try std.testing.expect(std.mem.indexOf(u8, hl_resp, "\"kind\":2") != null);

    const doc_sym_resp = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_resp, "\"name\":\"Vec2\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_resp, "\"children\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, doc_sym_resp, "\"name\":\"x_coord\"") != null);

    try std.testing.expect(
        std.mem.indexOf(
            u8,
            findFrameByIdFragment(outcome.frames, "\"id\":8").?,
            "\"name\":\"make_vec2\"",
        ) != null,
    );

    const sig_resp = findFrameByIdFragment(outcome.frames, "\"id\":9").?;
    try std.testing.expect(
        std.mem.indexOf(u8, sig_resp, "pub fn shift_vec2(target: &mut Vec2, delta_x: i32)") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, sig_resp, "\"activeParameter\":1") != null);

    const inlay_resp = findFrameByIdFragment(outcome.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, inlay_resp, "\": Vec2\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, inlay_resp, "\": i32\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, inlay_resp, "\"px:\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, inlay_resp, "\"target:\"") != null);

    const scope_comp_resp = findFrameByIdFragment(outcome.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, scope_comp_resp, "\"label\":\"origin\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, scope_comp_resp, "\"label\":\"make_vec2\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, scope_comp_resp, "\"label\":\"cx\"") != null);

    const dot_comp_resp = findFrameByIdFragment(outcome.frames, "\"id\":12").?;
    try std.testing.expect(std.mem.indexOf(u8, dot_comp_resp, "\"label\":\"x_coord\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, dot_comp_resp, "\"label\":\"length_sq\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, dot_comp_resp, "\"label\":\"secret_tag\"") == null);
}

test "test_lsp_hygienic_rename_code_action_and_range_formatting" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "rename_fmt");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-rename-fmt\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const math_ops_cx =
        "pub const SCALE_FACTOR: i32 = 4;\n" ++
        "pub struct PairBox {\n" ++
        "    pub left_v: i32,\n" ++
        "    pub right_v: i32,\n" ++
        "}\n" ++
        "pub fn compute_delta(base_v: i32, step_v: i32): i32 {\n" ++
        "    let inner_local = step_v * SCALE_FACTOR;\n" ++
        "    return base_v + inner_local;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/math_ops.cx", math_ops_cx);

    const main_cx =
        "/# Math Consumer Entrypoint\n" ++
        "use cx/mem.as_bytes;\n" ++
        "use ./math_ops.{PairBox, SCALE_FACTOR, compute_delta};\n" ++
        "@deprecated(since: \"0.2.0\", reason: \"use modern_double\", upgrade: \"modern_double($0)\")\n" ++
        "pub fn legacy_double(input_v: i32): i32 {\n" ++
        "    return input_v * 2;\n" ++
        "}\n" ++
        "pub fn modern_double(input_v: i32): i32 {\n" ++
        "    return input_v + input_v;\n" ++
        "}\n" ++
        "pub fn check_flag(flag: bool): bool {\n" ++
        "    if flag { return true; } else { return false; }\n" ++
        "}\n" ++
        "pub fn entry_calc(): i32 {\n" ++
        "    let shadow_guard = 1;\n" ++
        "    let delta = compute_delta(10, 20);\n" ++
        "    let dep_val = legacy_double(delta);\n" ++
        "    let boxed = PairBox { left_v: dep_val, right_v: SCALE_FACTOR };\n" ++
        "    return boxed.left_v + boxed.right_v + shadow_guard + (as_bytes(&shadow_guard).len() as i32);\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const ws_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);

    const math_path = try std.fmt.allocPrint(allocator, "{s}/src/math_ops.cx", .{ws_dir});
    defer allocator.free(math_path);
    const math_uri = try resolvePathToFileUri(allocator, io, math_path);
    defer allocator.free(math_uri);

    const messy_uri = "file:///D%3A/virt/messy_fmt.cx";
    const messy_cx =
        "pub fn keep_messy( a_in:i32,b_in:i32 ):i32{return a_in+b_in;}\n\n" ++
        "pub fn format_target( c_in:i32,d_in:i32 ):i32{return c_in*d_in;}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    const init_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
            "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
            "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
        .{ws_uri},
    );
    defer allocator.free(init_req);
    try appendLspFrame(allocator, &inbound, init_req);
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_cx);
    try appendDidOpenFrame(allocator, &inbound, math_uri, 1, math_ops_cx);
    try appendDidOpenFrame(allocator, &inbound, messy_uri, 1, messy_cx);

    // `#2` `prepareRename` & `#3` cross-file `rename` on `compute_delta` in `src/main.cx` (line 15, col 20 -> `compute_offset`):
    const prep_ok_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":15,\"character\":20}}}}}}",
        .{main_uri},
    );
    defer allocator.free(prep_ok_req);
    try appendLspFrame(allocator, &inbound, prep_ok_req);

    const rename_ok_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/rename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":15,\"character\":20}}," ++
            "\"newName\":\"compute_offset\"}}}}",
        .{main_uri},
    );
    defer allocator.free(rename_ok_req);
    try appendLspFrame(allocator, &inbound, rename_ok_req);

    // `#4` Keyword (`"return"`) & `#5` `DR-03` casing (`"ComputeDelta"`) rejections (`-32602`):
    const kw_rej_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/rename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":15,\"character\":20}}," ++
            "\"newName\":\"return\"}}}}",
        .{main_uri},
    );
    defer allocator.free(kw_rej_req);
    try appendLspFrame(allocator, &inbound, kw_rej_req);

    const case_rej_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/rename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":15,\"character\":20}}," ++
            "\"newName\":\"ComputeDelta\"}}}}",
        .{main_uri},
    );
    defer allocator.free(case_rej_req);
    try appendLspFrame(allocator, &inbound, case_rej_req);

    // `#6` Cross-file shadowing collision (`compute_delta` -> `"shadow_guard"` bound in `entry_calc` -> `-32803`):
    const shadow_rej_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/rename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":15,\"character\":20}}," ++
            "\"newName\":\"shadow_guard\"}}}}",
        .{main_uri},
    );
    defer allocator.free(shadow_rej_req);
    try appendLspFrame(allocator, &inbound, shadow_rej_req);

    // `#7` `prepareRename` (`null`) & `#8` `rename` (`-32803`) on `.std_core` symbol `size_of_type` (line 18, col 60):
    const std_prep_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":18,\"character\":60}}}}}}",
        .{main_uri},
    );
    defer allocator.free(std_prep_req);
    try appendLspFrame(allocator, &inbound, std_prep_req);

    const std_ren_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/rename\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":18,\"character\":60}}," ++
            "\"newName\":\"custom_size_of\"}}}}",
        .{main_uri},
    );
    defer allocator.free(std_ren_req);
    try appendLspFrame(allocator, &inbound, std_ren_req);

    // `#9` `codeAction` over `check_flag` (`W0202`) and `entry_calc` (`W0403` `@deprecated` upgrade):
    const code_act_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"range\":{{\"start\":{{\"line\":10,\"character\":0}},\"end\":{{\"line\":19,\"character\":0}}}}," ++
            "\"context\":{{\"diagnostics\":[]}}}}}}",
        .{main_uri},
    );
    defer allocator.free(code_act_req);
    try appendLspFrame(allocator, &inbound, code_act_req);

    // `#10` `rangeFormatting` (line 2 only) & `#11` whole-document `formatting` on `messy_fmt.cx`:
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/rangeFormatting\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/messy_fmt.cx\"}," ++
            "\"range\":{\"start\":{\"line\":2,\"character\":0},\"end\":{\"line\":2,\"character\":60}}," ++
            "\"options\":{\"tabSize\":4,\"insertSpaces\":true}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/formatting\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/messy_fmt.cx\"}," ++
            "\"options\":{\"tabSize\":4,\"insertSpaces\":true}}}",
    );

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    try std.testing.expect(
        std.mem.indexOf(
            u8,
            findFrameByIdFragment(outcome.frames, "\"id\":2").?,
            "\"placeholder\":\"compute_delta\"",
        ) != null,
    );

    const rename_ok_resp = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, rename_ok_resp, math_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, rename_ok_resp, main_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, rename_ok_resp, "\"newText\":\"compute_offset\"") != null);

    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":4").?, "-32602") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "-32602") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":6").?, "-32803") != null,
    );

    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":7").?, "\"result\":null") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":8").?, "-32803") != null,
    );

    const code_act_resp = findFrameByIdFragment(outcome.frames, "\"id\":9").?;
    try std.testing.expect(std.mem.indexOf(u8, code_act_resp, "\"kind\":\"quickfix\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, code_act_resp, "\"code\":\"W0407/needless-bool-branch\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, code_act_resp, "return flag;") != null);
    try std.testing.expect(std.mem.indexOf(u8, code_act_resp, "\"code\":\"W0403/deprecated-use\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, code_act_resp, "modern_double(delta)") != null);

    const range_fmt_resp = findFrameByIdFragment(outcome.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, range_fmt_resp, "\"start\":{\"line\":2,\"character\":21}") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, range_fmt_resp, "c_in: i32, d_in: i32): i32 {\\n    return c_in * d_in;\\n") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, range_fmt_resp, "keep_messy") == null);

    const full_fmt_resp = findFrameByIdFragment(outcome.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, full_fmt_resp, "pub fn keep_messy(a_in: i32, b_in: i32): i32") != null);
    try std.testing.expect(std.mem.indexOf(u8, full_fmt_resp, "pub fn format_target(c_in: i32, d_in: i32): i32") != null);
}

test "test_lsp_windows_case_uri_watched_eviction_multifile_fix_and_internal_core_fmt" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1a] Percent-encoded drive authority (`file://D%3A/…`) and UNC trailing `/` (`file://server/share/`):
    {
        const pct_drive = try lsp_server.decodeFileUriToNormalizedPath(allocator, "file://D%3A/src/main.cx");
        defer allocator.free(pct_drive);
        try std.testing.expectEqualStrings("d:/src/main.cx", pct_drive);

        const unc_share = try lsp_server.decodeFileUriToNormalizedPath(allocator, "file://server/share/");
        defer allocator.free(unc_share);
        try std.testing.expectEqualStrings("//server/share", unc_share);
    }

    const ws_dir = try createTempWorkspaceDir(allocator, io, "hardening");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"hardening_pkg\"\nversion = \"0.1.0\"\n",
    );
    const initial_main_disk = "pub use ./helper;\npub fn entry_val(): i32 {\n    return helper.base_num();\n}\n";
    const initial_helper_disk = "pub fn base_num(): i32 {\n    return 10;\n}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "SrcMixed/main.cx", initial_main_disk);
    try writeWorkspaceFile(allocator, io, ws_dir, "SrcMixed/helper.cx", initial_helper_disk);
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "core/lib.cx",
        "   pub fn   core_helper ( ): i32 { return 5; }\n",
    );

    const watched_total: usize = corex.MAX_OPEN_OVERLAYS + 8;
    var watched_uris: std.ArrayListUnmanaged([]u8) = .empty;
    defer {
        for (watched_uris.items) |owned_uri| allocator.free(owned_uri);
        watched_uris.deinit(allocator);
    }
    var i: usize = 0;
    while (i < watched_total) : (i += 1) {
        const rel_watched = try std.fmt.allocPrint(allocator, "watched/unopened_{d}.cx", .{i});
        defer allocator.free(rel_watched);
        try writeWorkspaceFile(
            allocator,
            io,
            ws_dir,
            rel_watched,
            "pub fn watched_item(): i32 {\n    return 1;\n}\n",
        );
        const full_watched = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ ws_dir, rel_watched });
        defer allocator.free(full_watched);
        try watched_uris.append(allocator, try resolvePathToFileUri(allocator, io, full_watched));
    }

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);

    const main_disk_path = try std.fmt.allocPrint(allocator, "{s}/SrcMixed/main.cx", .{ws_dir});
    defer allocator.free(main_disk_path);
    const helper_disk_path = try std.fmt.allocPrint(allocator, "{s}/SrcMixed/helper.cx", .{ws_dir});
    defer allocator.free(helper_disk_path);
    const core_disk_path = try std.fmt.allocPrint(allocator, "{s}/core/lib.cx", .{ws_dir});
    defer allocator.free(core_disk_path);

    const helper_uri = try resolvePathToFileUri(allocator, io, helper_disk_path);
    defer allocator.free(helper_uri);
    const core_uri = try resolvePathToFileUri(allocator, io, core_disk_path);
    defer allocator.free(core_uri);

    const real_main_os = try std.Io.Dir.cwd().realPathFileAlloc(io, main_disk_path, allocator);
    defer allocator.free(real_main_os);

    const alt_main_uri = if (builtin.os.tag == .windows and
        real_main_os.len >= 3 and
        std.ascii.isAlphabetic(real_main_os[0]) and
        real_main_os[1] == ':')
    blk: {
        const lower_tail = try allocator.alloc(u8, real_main_os.len - 2);
        defer allocator.free(lower_tail);
        for (real_main_os[2..], 0..) |ch_byte, idx| {
            lower_tail[idx] = if (ch_byte == '\\') '/' else std.ascii.toLower(ch_byte);
        }
        break :blk try std.fmt.allocPrint(
            allocator,
            "file://{c}%3A{s}",
            .{ std.ascii.toUpper(real_main_os[0]), lower_tail },
        );
    } else blk: {
        const real_ws_os = try std.Io.Dir.cwd().realPathFileAlloc(io, ws_dir, allocator);
        defer allocator.free(real_ws_os);
        break :blk try std.fmt.allocPrint(
            allocator,
            "file://localhost{s}/SrcMixed/../SrcMixed/main.cx",
            .{real_ws_os},
        );
    };
    defer allocator.free(alt_main_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // Pre-mount `SrcMixed/main.cx` and `SrcMixed/helper.cx` with their canonical OS paths before `didOpen`:
    const mounted_main_fid = try session.vfs.resolveOrCreatePath(io, main_disk_path, .root);
    _ = try session.db.setInput(mounted_main_fid, initial_main_disk, .medium);
    try session.db.setFilePath(mounted_main_fid, session.vfs.getFilePath(mounted_main_fid));
    try session.recordMountedFile(mounted_main_fid);

    const mounted_helper_fid = try session.vfs.resolveOrCreatePath(io, helper_disk_path, .root);
    _ = try session.db.setInput(mounted_helper_fid, initial_helper_disk, .medium);
    try session.db.setFilePath(mounted_helper_fid, session.vfs.getFilePath(mounted_helper_fid));
    try session.recordMountedFile(mounted_helper_fid);

    // Mount read-only `/cx/std/ro_core.cx` (`.std_core`) and `/cx/ext@1.0.0/src/lib.cx` (`PackageId >= 2`):
    const ro_core_src = "   pub fn   ro_core_fn ( ): i32 { return 1; }\n";
    const ro_core_fid = try session.vfs.setEditorOverlay(io, "/cx/std/ro_core.cx", ro_core_src, .std_core, false);
    _ = try session.db.setInput(ro_core_fid, ro_core_src, .high);
    try session.db.setFilePackageId(ro_core_fid, .std_core);
    try session.db.setFilePath(ro_core_fid, "/cx/std/ro_core.cx");
    try session.recordMountedFile(ro_core_fid);

    const ext_pkg = corex.PackageId.fromInt(2);
    const ext_dep_src = "pub fn ext_dep_fn(): i32 {\n    return 2;\n}\n";
    const ext_dep_fid = try session.vfs.setEditorOverlay(io, "/cx/ext@1.0.0/src/lib.cx", ext_dep_src, ext_pkg, false);
    _ = try session.db.setInput(ext_dep_fid, ext_dep_src, .high);
    try session.db.setFilePackageId(ext_dep_fid, ext_pkg);
    try session.db.setFilePath(ext_dep_fid, "/cx/ext@1.0.0/src/lib.cx");
    try session.recordMountedFile(ext_dep_fid);

    // Phase A: `initialize` + case-mismatched `didOpen` + multi-turn ranged `didChange` + `> 256` watched files + fmt:
    var phase_a_in: std.ArrayListUnmanaged(u8) = .empty;
    defer phase_a_in.deinit(allocator);

    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, toml_uri[0 .. toml_uri.len - "/corex.toml".len]);
        try init_buf.writer.writeAll(
            ",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]}," ++
                "\"textDocument\":{\"diagnostic\":{}}}}}",
        );
        try appendLspFrame(allocator, &phase_a_in, init_buf.written());
    }
    try appendLspFrame(allocator, &phase_a_in, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");

    try appendDidOpenFrame(
        allocator,
        &phase_a_in,
        alt_main_uri,
        1,
        "pub use ./helper;\npub fn entry_val(): i32 {\n    let delta_v = 1;\n    return helper.base_num() + delta_v;\n}\n",
    );
    try appendDidOpenFrame(allocator, &phase_a_in, helper_uri, 1, initial_helper_disk);

    // Ranged `didChange` #1 on `alt_main_uri` inserting a newline so `LineIndex` shifts line offsets:
    {
        var chg1_buf = std.Io.Writer.Allocating.init(allocator);
        defer chg1_buf.deinit();
        try chg1_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&chg1_buf.writer, alt_main_uri);
        try chg1_buf.writer.writeAll(
            ",\"version\":2},\"contentChanges\":[{\"range\":{\"start\":{\"line\":2,\"character\":18}," ++
                "\"end\":{\"line\":2,\"character\":19}},\"text\":\"100;\\n    let extra_v = 22\"}]}}",
        );
        try appendLspFrame(allocator, &phase_a_in, chg1_buf.written());
    }

    // Separate `didChange` #1 and #2 with a pull diagnostic request (`id: 2`) to exercise fast-path `getLineIndex`:
    {
        var diag1_buf = std.Io.Writer.Allocating.init(allocator);
        defer diag1_buf.deinit();
        try diag1_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&diag1_buf.writer, alt_main_uri);
        try diag1_buf.writer.writeAll("}}}");
        try appendLspFrame(allocator, &phase_a_in, diag1_buf.written());
    }

    // Ranged `didChange` #2 on shifted line 4 (`character: 31..38` `"delta_v"` -> `"delta_v + extra_v"`):
    {
        var chg2_buf = std.Io.Writer.Allocating.init(allocator);
        defer chg2_buf.deinit();
        try chg2_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&chg2_buf.writer, alt_main_uri);
        try chg2_buf.writer.writeAll(
            ",\"version\":3},\"contentChanges\":[{\"range\":{\"start\":{\"line\":4,\"character\":31}," ++
                "\"end\":{\"line\":4,\"character\":38}},\"text\":\"delta_v + extra_v\"}]}}",
        );
        try appendLspFrame(allocator, &phase_a_in, chg2_buf.written());
    }

    {
        var diag2_buf = std.Io.Writer.Allocating.init(allocator);
        defer diag2_buf.deinit();
        try diag2_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&diag2_buf.writer, alt_main_uri);
        try diag2_buf.writer.writeAll("}}}");
        try appendLspFrame(allocator, &phase_a_in, diag2_buf.written());
    }

    // [2] Send `> 256` (`264`) `workspace/didChangeWatchedFiles` events on unopened disk files:
    {
        var watched_buf = std.Io.Writer.Allocating.init(allocator);
        defer watched_buf.deinit();
        try watched_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWatchedFiles\",\"params\":{\"changes\":[",
        );
        for (watched_uris.items, 0..) |w_uri, w_idx| {
            if (w_idx > 0) try watched_buf.writer.writeByte(',');
            try watched_buf.writer.writeAll("{\"uri\":");
            try writeEscapedJsonString(&watched_buf.writer, w_uri);
            try watched_buf.writer.writeAll(",\"type\":2}");
        }
        try watched_buf.writer.writeAll("]}}");
        try appendLspFrame(allocator, &phase_a_in, watched_buf.written());
    }

    // [4] `--internal-core` formatting on workspace `core/lib.cx` (`id: 4`) vs read-only `/cx/std/ro_core.cx` (`id: 5`):
    {
        var fmt_core_buf = std.Io.Writer.Allocating.init(allocator);
        defer fmt_core_buf.deinit();
        try fmt_core_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/formatting\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&fmt_core_buf.writer, core_uri);
        try fmt_core_buf.writer.writeAll("},\"options\":{\"tabSize\":4,\"insertSpaces\":true}}}");
        try appendLspFrame(allocator, &phase_a_in, fmt_core_buf.written());
    }
    try appendLspFrame(
        allocator,
        &phase_a_in,
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/formatting\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///cx/std/ro_core.cx\"}," ++
            "\"options\":{\"tabSize\":4,\"insertSpaces\":true}}}",
    );

    var out_a = try executeSessionTranscript(allocator, &session, phase_a_in.items);
    defer out_a.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_a.exit_code);

    // Verify [1]: `alt_main_uri` reused `mounted_main_fid` and spliced ranged edits with zero `LineIndex` drift:
    const expected_unsaved_main =
        "pub use ./helper;\n" ++
        "pub fn entry_val(): i32 {\n" ++
        "    let delta_v = 100;\n" ++
        "    let extra_v = 22;\n" ++
        "    return helper.base_num() + delta_v + extra_v;\n" ++
        "}\n";
    const alt_decoded = try lsp_server.decodeFileUriToNormalizedPath(allocator, alt_main_uri);
    defer allocator.free(alt_decoded);
    try std.testing.expectEqual(
        mounted_main_fid,
        try session.vfs.setEditorOverlay(io, alt_decoded, expected_unsaved_main, .root, true),
    );
    const alt_str_id = session.vfs.interner.lookup(alt_decoded).?;
    try std.testing.expectEqual(mounted_main_fid, session.vfs.path_to_file_id.get(alt_str_id).?);
    try std.testing.expectEqualStrings(expected_unsaved_main, session.vfs.getFileSource(mounted_main_fid).?);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_a.frames, "\"id\":3").?, "\"items\":[]") != null,
    );

    // Verify [2]: `> 256` unopened watched-file updates did NOT evict open tabs from `OverlayCache`:
    try std.testing.expect(session.isFileOpen(mounted_main_fid));
    try std.testing.expect(session.vfs.overlay_cache.file_to_slot.contains(mounted_main_fid));
    try std.testing.expect(session.vfs.overlay_cache.file_to_slot.contains(mounted_helper_fid));
    try std.testing.expect(session.vfs.getFileEntry(mounted_main_fid).?.is_open_in_editor);
    try std.testing.expectEqualStrings(expected_unsaved_main, session.vfs.getFileSource(mounted_main_fid).?);
    try std.testing.expect(session.vfs.overlay_cache.entry_count <= corex.MAX_OPEN_OVERLAYS);

    // Verify [4]: `--internal-core` formats `core/lib.cx` while `/cx/std/ro_core.cx` returns `"result":[]`:
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            findFrameByIdFragment(out_a.frames, "\"id\":4").?,
            "pub fn core_helper(): i32",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_a.frames, "\"id\":5").?, "\"result\":[]") != null,
    );

    // [3] Attach a multi-file workspace `SuggestedFix` + a half-readonly `SuggestedFix` onto `mounted_main_fid`:
    _ = try session.db.parseCst(mounted_main_fid);
    if (session.db.parsed_artifacts.getPtr(mounted_main_fid.asInt())) |main_parsed| {
        const sink_alloc = main_parsed.diagnostics.arena.asAllocator();
        const main_repl = try session.db.interner.intern("pub use ./helper;");
        const helper_repl = try session.db.interner.intern("pub fn base_num(): i32");

        const multi_edits = try sink_alloc.alloc(corex.diagnostic.TextEdit, 2);
        multi_edits[0] = .{
            .file_id = mounted_main_fid,
            .start_byte = 0,
            .end_byte = 17,
            .replacement_id = main_repl,
        };
        multi_edits[1] = .{
            .file_id = mounted_helper_fid,
            .start_byte = 0,
            .end_byte = 22,
            .replacement_id = helper_repl,
        };

        const blocked_edits = try sink_alloc.alloc(corex.diagnostic.TextEdit, 2);
        blocked_edits[0] = multi_edits[0];
        blocked_edits[1] = .{
            .file_id = ext_dep_fid,
            .start_byte = 0,
            .end_byte = 6,
            .replacement_id = main_repl,
        };

        const fixes = try sink_alloc.alloc(corex.diagnostic.SuggestedFix, 2);
        fixes[0] = .{
            .message = "Synchronize main and helper module header",
            .applicability = .machine_applicable,
            .priority = .type_migration,
            .edits = multi_edits,
        };
        fixes[1] = .{
            .message = "Blocked half-readonly fix",
            .applicability = .machine_applicable,
            .priority = .type_migration,
            .edits = blocked_edits,
        };

        const synthetic_diag: corex.diagnostic.Diagnostic = .{
            .code = .w0202_non_idiomatic_construct,
            .severity = .warning,
            .primary_span = corex.Span.init(mounted_main_fid, 0, 17),
            .message = "synthetic multi-file quickfix probe",
            .suggestions = fixes,
        };
        try main_parsed.diagnostics.emit(synthetic_diag);
        if (session.db.projected_file_diagnostics.getPtr(mounted_main_fid.asInt())) |proj_sink| {
            try proj_sink.emit(synthetic_diag);
        }
    }

    // Phase B: `codeAction` (`id: 6`) + pipelined `> 120`-byte `$/cancelRequest` (`BLAKE3` slot) + `shutdown`/`exit`:
    const long_req_id = "req_cancel_blake3_" ++ @as([142]u8, @splat('x'));
    try std.testing.expectEqual(@as(usize, 160), long_req_id.len);

    var phase_b_in: std.ArrayListUnmanaged(u8) = .empty;
    defer phase_b_in.deinit(allocator);

    {
        var ca_buf = std.Io.Writer.Allocating.init(allocator);
        defer ca_buf.deinit();
        try ca_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/codeAction\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&ca_buf.writer, alt_main_uri);
        try ca_buf.writer.writeAll(
            "},\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":17}}}}",
        );
        try appendLspFrame(allocator, &phase_b_in, ca_buf.written());
    }

    // [5] Pipelined `160`-byte string request ID + `$/cancelRequest`:
    {
        var hover_cancel_buf = std.Io.Writer.Allocating.init(allocator);
        defer hover_cancel_buf.deinit();
        try hover_cancel_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":");
        try writeEscapedJsonString(&hover_cancel_buf.writer, long_req_id);
        try hover_cancel_buf.writer.writeAll(",\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&hover_cancel_buf.writer, alt_main_uri);
        try hover_cancel_buf.writer.writeAll("},\"position\":{\"line\":1,\"character\":8}}}");
        try appendLspFrame(allocator, &phase_b_in, hover_cancel_buf.written());
    }
    {
        var cancel_notif_buf = std.Io.Writer.Allocating.init(allocator);
        defer cancel_notif_buf.deinit();
        try cancel_notif_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":");
        try writeEscapedJsonString(&cancel_notif_buf.writer, long_req_id);
        try cancel_notif_buf.writer.writeAll("}}");
        try appendLspFrame(allocator, &phase_b_in, cancel_notif_buf.written());
    }
    try appendLspFrame(allocator, &phase_b_in, "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &phase_b_in, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_b = try executeSessionTranscript(allocator, &session, phase_b_in.items);
    defer out_b.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_b.exit_code);

    const ca_resp = findFrameByIdFragment(out_b.frames, "\"id\":6").?;
    try std.testing.expect(
        std.mem.indexOf(u8, ca_resp, "Synchronize main and helper module header") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, ca_resp, alt_main_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, ca_resp, helper_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, ca_resp, "\"newText\":\"pub fn base_num(): i32\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ca_resp, "Blocked half-readonly fix") == null);
    try std.testing.expect(std.mem.indexOf(u8, ca_resp, "/cx/ext@1.0.0") == null);

    const cancel_resp = findFrameByIdFragment(out_b.frames, long_req_id).?;
    try std.testing.expect(std.mem.indexOf(u8, cancel_resp, "-32800") != null);
}

test "test_lsp_windows_large_mounted_disk_file_remains_writable_and_replaceable" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "win_mmap_save");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    var large_buf = std.Io.Writer.Allocating.init(allocator);
    defer large_buf.deinit();
    try large_buf.writer.writeAll("/# Large Workspace Module\n/#\n/# Exercises >= 16 KiB disk mounts inside LspSession.\n\n");
    var idx: usize = 0;
    while (large_buf.written().len < 20 * 1024) : (idx += 1) {
        try large_buf.writer.print("/| Helper {d}.\npub fn helper_{d}(): i32 => {d};\n", .{ idx, idx, idx });
    }
    try writeWorkspaceFile(allocator, io, ws_dir, "large_mod.cx", large_buf.written());

    const full_large_path = try std.fmt.allocPrint(allocator, "{s}/large_mod.cx", .{ws_dir});
    defer allocator.free(full_large_path);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    const fid = try session.vfs.resolveOrCreatePath(io, full_large_path, .root);
    try std.testing.expectEqual(large_buf.written().len, session.vfs.getFileSource(fid).?.len);

    // Verify in-place truncating editor saves succeed while `LspSession` holds `fid` mounted on Windows:
    const updated_src = "/# Updated Module\n/#\n/# Saved in-place by editor.\n\npub fn saved_ok(): i32 => 42;\n";
    const truncated_file = try std.Io.Dir.cwd().createFile(io, full_large_path, .{ .truncate = true });
    defer truncated_file.close(io);
    try truncated_file.writeStreamingAll(io, updated_src);
}

test "test_lsp_std_core_tab_switch_epoch_stability_hovers_semantic_tokens_and_spans" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "lsp_ux_perf");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const core_src =
        "/# Core Slice Utilities\n\n" ++
        "/| UTF-8 byte buffer wrapper.\n" ++
        "pub struct ByteBuf {\n" ++
        "    pub ptr: *opaque,\n" ++
        "    pub len: usize,\n" ++
        "}\n" ++
        "impl ByteBuf {\n" ++
        "    /| Returns current byte length.\n" ++
        "    @no_alloc @no_panic\n" ++
        "    pub fn byte_len(&self): usize {\n" ++
        "        let mask = 27_usize;\n" ++
        "        _ = mask;\n" ++
        "        return self.len;\n" ++
        "    }\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "core/lib.cx", core_src);

    const broken_src =
        "pub fn broken_fn(flag: bool): usize {\n" ++
        "    let total_bytes: usize = 16;\n" ++
        "    let bad_lit = MissingStruct { size: total_bytes };\n" ++
        "    _ = bad_lit;\n" ++
        "    let bad_intr = @nonexistent_intrinsic_call(total_bytes);\n" ++
        "    _ = bad_intr;\n" ++
        "    return !flag;\n" ++
        "}\n" ++
        "@secret type BadSecretAlias = u64;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/broken.cx", broken_src);

    const core_path = try std.fmt.allocPrint(allocator, "{s}/core/lib.cx", .{ws_dir});
    defer allocator.free(core_path);
    const core_uri = try resolvePathToFileUri(allocator, io, core_path);
    defer allocator.free(core_uri);

    const broken_path = try std.fmt.allocPrint(allocator, "{s}/src/broken.cx", .{ws_dir});
    defer allocator.free(broken_path);
    const broken_uri = try resolvePathToFileUri(allocator, io, broken_path);
    defer allocator.free(broken_uri);

    const ws_uri = core_uri[0 .. core_uri.len - "/core/lib.cx".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initialize in push-diagnostics mode (`textDocument.diagnostic` omitted, matching `vscode-ext-corex`):
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":",
        );
        try writeEscapedJsonString(&init_buf.writer, ws_uri);
        try init_buf.writer.writeAll(",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]}}}}");
        try appendLspFrame(allocator, &turn_1, init_buf.written());
    }
    try appendDidOpenFrame(allocator, &turn_1, core_uri, 1, core_src);
    // Pipelined `semanticTokens/full` (`#2`) + hovers on `&self` (`#3`), `27_usize` (`#4`), and `opaque` (`#5`):
    {
        var req_buf = std.Io.Writer.Allocating.init(allocator);
        defer req_buf.deinit();
        try req_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&req_buf.writer, core_uri);
        try req_buf.writer.writeAll("}}}");
        try appendLspFrame(allocator, &turn_1, req_buf.written());
    }
    // Hover on `&self` (`&` at line 10, col 20):
    {
        var req_buf = std.Io.Writer.Allocating.init(allocator);
        defer req_buf.deinit();
        try req_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&req_buf.writer, core_uri);
        try req_buf.writer.writeAll("},\"position\":{\"line\":10,\"character\":20}}}");
        try appendLspFrame(allocator, &turn_1, req_buf.written());
    }
    // Hover on numeric literal `27_usize` (line 11, col 20) -> must return `null`:
    {
        var req_buf = std.Io.Writer.Allocating.init(allocator);
        defer req_buf.deinit();
        try req_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&req_buf.writer, core_uri);
        try req_buf.writer.writeAll("},\"position\":{\"line\":11,\"character\":20}}}");
        try appendLspFrame(allocator, &turn_1, req_buf.written());
    }
    // Hover on primitive `opaque` (line 4, col 15) -> concise built-in summary, zero `type opaque = opaque`:
    {
        var req_buf = std.Io.Writer.Allocating.init(allocator);
        defer req_buf.deinit();
        try req_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&req_buf.writer, core_uri);
        try req_buf.writer.writeAll("},\"position\":{\"line\":4,\"character\":15}}}");
        try appendLspFrame(allocator, &turn_1, req_buf.written());
    }
    // Go-to-definition on `&self` in signature (line 10, col 21) -> jumps to `pub struct ByteBuf` (line 3):
    {
        var req_buf = std.Io.Writer.Allocating.init(allocator);
        defer req_buf.deinit();
        try req_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/definition\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&req_buf.writer, core_uri);
        try req_buf.writer.writeAll("},\"position\":{\"line\":10,\"character\":21}}}");
        try appendLspFrame(allocator, &turn_1, req_buf.written());
    }

    const epoch_before_open = session.db.stdlib_privilege_epoch;
    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);

    // `stdlib_privilege_epoch` must NOT bump when opening `.std_core` files in the editor:
    try std.testing.expectEqual(epoch_before_open, session.db.stdlib_privilege_epoch);

    // Interactive responses (`#2`..`#6`) arrive BEFORE deferred `publishDiagnostics` notification:
    var sem_frame_idx: usize = 0;
    var diag_frame_idx: usize = 0;
    for (out_1.frames, 0..) |frame_str, f_idx| {
        if (std.mem.indexOf(u8, frame_str, "\"id\":2") != null) sem_frame_idx = f_idx;
        if (std.mem.indexOf(u8, frame_str, "publishDiagnostics") != null) diag_frame_idx = f_idx;
    }
    try std.testing.expect(sem_frame_idx > 0 and diag_frame_idx > sem_frame_idx);

    // Check `/#` marker (`length == 2` at `0:0`) and `let mask` semantic token on line 11 (`character == 12`, `length == 4`):
    const sem_data = try extractJsonU32Array(allocator, out_1.frames[sem_frame_idx], "\"data\":[");
    defer allocator.free(sem_data);
    try std.testing.expectEqual(@as(u32, 0), sem_data[0]);
    try std.testing.expectEqual(@as(u32, 0), sem_data[1]);
    try std.testing.expectEqual(@as(u32, 2), sem_data[2]);
    try std.testing.expectEqual(@as(u32, 15), sem_data[3]);
    try std.testing.expect((sem_data[4] & (1 << 8)) != 0);
    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var saw_mask_local = false;
    var t_idx: usize = 0;
    while (t_idx + 5 <= sem_data.len) : (t_idx += 5) {
        if (sem_data[t_idx] > 0) {
            cur_line += sem_data[t_idx];
            cur_col = sem_data[t_idx + 1];
        } else {
            cur_col += sem_data[t_idx + 1];
        }
        if (cur_line == 11 and cur_col == 12 and sem_data[t_idx + 2] == 4) {
            saw_mask_local = true;
            try std.testing.expectEqual(@as(u32, 0), sem_data[t_idx + 4] & ((1 << 2) | (1 << 9)));
        }
    }
    try std.testing.expect(saw_mask_local);

    // Check `&self`, `27_usize`, and `opaque` hovers + `&self` definition jump:
    const self_hover = findFrameByIdFragment(out_1.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, self_hover, "self: &ByteBuf") != null);
    try std.testing.expect(std.mem.indexOf(u8, self_hover, "UTF-8 byte buffer wrapper.") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":4").?, "\"result\":null") != null,
    );
    const opaque_hover = findFrameByIdFragment(out_1.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, opaque_hover, "type opaque = opaque") == null);
    try std.testing.expect(std.mem.indexOf(u8, opaque_hover, "Unsized type-erased pointee") != null);
    const self_def = findFrameByIdFragment(out_1.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, self_def, "\"line\":3,") != null);

    // [2] Tab close + re-open on `core/lib.cx` preserves `stdlib_privilege_epoch` & `SemanticTokensCache` delta `"edits":[]`:
    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);
    {
        var close_buf = std.Io.Writer.Allocating.init(allocator);
        defer close_buf.deinit();
        try close_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&close_buf.writer, core_uri);
        try close_buf.writer.writeAll("}}}");
        try appendLspFrame(allocator, &turn_2, close_buf.written());
    }
    try appendDidOpenFrame(allocator, &turn_2, core_uri, 2, core_src);
    {
        var delta_buf = std.Io.Writer.Allocating.init(allocator);
        defer delta_buf.deinit();
        try delta_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{\"textDocument\":{\"uri\":",
        );
        try writeEscapedJsonString(&delta_buf.writer, core_uri);
        try delta_buf.writer.writeAll("},\"previousResultId\":\"0000000000000001\"}}");
        try appendLspFrame(allocator, &turn_2, delta_buf.written());
    }
    try appendDidOpenFrame(allocator, &turn_2, broken_uri, 1, broken_src);
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_2.exit_code);
    try std.testing.expectEqual(epoch_before_open, session.db.stdlib_privilege_epoch);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_2.frames, "\"id\":7").?, "\"edits\":[]") != null,
    );

    // [3] Verify `broken.cx` diagnostics: stripped `help:`, zero `W0402` cascade, and full `@ident` span (`19..46`):
    var broken_diag_frame: ?[]const u8 = null;
    for (out_2.frames) |frame_str| {
        if (std.mem.indexOf(u8, frame_str, "publishDiagnostics") != null and
            std.mem.indexOf(u8, frame_str, "broken.cx") != null)
        {
            broken_diag_frame = frame_str;
        }
    }
    try std.testing.expect(broken_diag_frame != null);
    try std.testing.expect(std.mem.indexOf(u8, broken_diag_frame.?, "• help:") == null);
    try std.testing.expect(std.mem.indexOf(u8, broken_diag_frame.?, "help:") != null);
    try std.testing.expect(std.mem.indexOf(u8, broken_diag_frame.?, "W0402") == null);
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            broken_diag_frame.?,
            "\"start\":{\"line\":4,\"character\":19},\"end\":{\"line\":4,\"character\":46}",
        ) != null,
    );
}

test "test_lsp_dr24_doc_markers_fmt_string_holes_rename_and_attr_completion" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const dr24_uri = "file:///D%3A/virt/dr24_fmt_lsp.cx";
    const dr24_src =
        "/# Module Doc Header (`dr24_fmt_lsp`)\n" ++
        "/#   - Preserves indented list item\n" ++
        "\n" ++
        "/| Cache-aligned coordinate pair.\n" ++
        "@repr(C, align: .CacheLine, zero_pad: true)\n" ++
        "pub struct Pair {\n" ++
        "    pub x_val: i32,\n" ++
        "    pub y_val: i32,\n" ++
        "}\n" ++
        "pub fn format_pair(pt: Pair, x: i32): str {\n" ++
        "    let scaled = pt.x_val * x;\n" ++
        "    _ = scaled;\n" ++
        "    return f\"pair({x=}, {pt.x_val:04})\";\n" ++
        "}\n" ++
        "pub fn complete_in_hole(pt: Pair): str {\n" ++
        "    return f\"val={pt.}\";\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, dr24_uri, 1, dr24_src);

    // `#2` `semanticTokens/full` (`/#` & `/|` length == 2 + `f"…"` hole token splitting):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"}}}",
    );
    // `#3` Hover on `@repr` (`line 4, character 2`) & `#4` hover on `x` inside `{x=}` (`line 12, character 19`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":4,\"character\":2}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":12,\"character\":19}}}",
    );
    // `#5` `definition` on `x_val` inside `{pt.x_val:04}` (`line 12, character 29` -> `line 6, character 8`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/definition\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":12,\"character\":29}}}",
    );
    // `#6` `references` on `x` inside `{x=}` (`line 12, character 19` -> param `line 9`, use `line 10`, hole `line 12`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/references\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"}," ++
            "\"position\":{\"line\":12,\"character\":19},\"context\":{\"includeDeclaration\":true}}}",
    );
    // `#7` `prepareRename` & `#8` `rename` on `{x=}` -> `y` (replaces `19..20`, leaving `=}` intact -> `{y=}`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/prepareRename\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":12,\"character\":19}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/rename\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"}," ++
            "\"position\":{\"line\":12,\"character\":19},\"newName\":\"y\"}}",
    );
    // `#9` Dot-completion inside `f"val={pt.}"` (`line 15, character 21`), `#10` outside `{…}` (`line 15, character 15`),
    // and `#11` `@` attribute completion (`line 4, character 1`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/completion\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":15,\"character\":21}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/completion\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":15,\"character\":15}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/completion\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_fmt_lsp.cx\"},\"position\":{\"line\":4,\"character\":1}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    const sem_tokens = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":2").?,
        "\"data\":[",
    );
    defer allocator.free(sem_tokens);
    // Line 0 `/#` (`0,0,2,15,256`), Line 1 `/#` (`1,0,2,15,256`), Line 3 `/|` (`2,0,2,15,256`):
    try std.testing.expectEqualSlices(u32, &[_]u32{ 0, 0, 2, 15, 256, 1, 0, 2, 15, 256, 2, 0, 2, 15, 256 }, sem_tokens[0..15]);

    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":3").?, ".CacheLine") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":4").?, "x: i32") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "\"line\":6,\"character\":8") != null,
    );

    const refs_frame = findFrameByIdFragment(outcome.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, refs_frame, "\"line\":9,") != null);
    try std.testing.expect(std.mem.indexOf(u8, refs_frame, "\"line\":10,") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, refs_frame, "\"start\":{\"line\":12,\"character\":19},\"end\":{\"line\":12,\"character\":20}") != null,
    );

    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":7").?, "\"placeholder\":\"x\"") != null,
    );
    const rename_frame = findFrameByIdFragment(outcome.frames, "\"id\":8").?;
    try std.testing.expect(std.mem.indexOf(u8, rename_frame, "\"newText\":\"y\"") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, rename_frame, "\"start\":{\"line\":12,\"character\":19},\"end\":{\"line\":12,\"character\":20}") != null,
    );

    const hole_comp = findFrameByIdFragment(outcome.frames, "\"id\":9").?;
    try std.testing.expect(std.mem.indexOf(u8, hole_comp, "\"label\":\"x_val\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, hole_comp, "\"label\":\"y_val\"") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":10").?, "\"items\":[]") != null,
    );

    const attr_comp = findFrameByIdFragment(outcome.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"repr\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"link\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"inline\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"align\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"cache_aligned\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"link_name\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"link_section\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"packed\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"repr_c\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, attr_comp, "\"label\":\"zero_pad\"") == null);
}

test "test_lsp_nested_fmt_string_holes_cursor_guard_semantic_monotonicity_and_struct_field_refs" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Direct `isCursorInsideFmtStringHole` boundary assertions across nested `f"…"` and struct-literal holes:
    const nested_lex = "f\"outer {f\"inner {pt.}\"}\"";
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(nested_lex, 4));
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(nested_lex, 8));
    try std.testing.expect(lsp_server.isCursorInsideFmtStringHole(nested_lex, 9));
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(nested_lex, 13));
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(nested_lex, 17));
    try std.testing.expect(lsp_server.isCursorInsideFmtStringHole(nested_lex, 18));
    try std.testing.expect(lsp_server.isCursorInsideFmtStringHole(nested_lex, 21));
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(nested_lex, 22));
    try std.testing.expect(lsp_server.isCursorInsideFmtStringHole(nested_lex, 23));
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(nested_lex, 24));

    const plain_in_hole_lex = "f\"a {call(\"plain.\")}\"";
    try std.testing.expect(lsp_server.isCursorInsideFmtStringHole(plain_in_hole_lex, 6));
    try std.testing.expect(!lsp_server.isCursorInsideFmtStringHole(plain_in_hole_lex, 14));

    const struct_hole_lex = "f\"{Point { x: 1 }.}\"";
    try std.testing.expect(lsp_server.isCursorInsideFmtStringHole(struct_hole_lex, 18));

    // [2] End-to-end LSP verification for nested `f"outer {f"inner {val}"}"` & `f"{Point { x: 1, y: 2 }.x}"`:
    const nested_uri = "file:///D%3A/virt/dr24_nested_fmt.cx";
    const nested_src =
        "pub struct Point {\n" ++
        "    pub x: i32,\n" ++
        "    pub y: i32,\n" ++
        "}\n" ++
        "pub fn format_nested(pt: Point, val: i32): str {\n" ++
        "    _ = pt;\n" ++
        "    let field_msg = f\"{Point { x: 1, y: 2 }.x}\";\n" ++
        "    _ = field_msg;\n" ++
        "    return f\"outer {f\"inner {val}\"}\";\n" ++
        "}\n" ++
        "pub fn complete_nested(pt: Point): str {\n" ++
        "    return f\"outer {f\"inner {pt.}\"}\";\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, nested_uri, 1, nested_src);

    // `#2` `semanticTokens/full`:
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"}}}",
    );
    // `#3` Hover on `val` inside `f"outer {f"inner {val}"}"` (`line 8, character 30`) & `#4` hover on `"inner"` (`line 8, character 24`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"},\"position\":{\"line\":8,\"character\":30}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"},\"position\":{\"line\":8,\"character\":24}}}",
    );
    // `#5` `definition` on `.struct_field_init` label `x` in `f"{Point { x: 1, y: 2 }.x}"` (`line 6, character 31` -> `line 1, character 8`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/definition\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"},\"position\":{\"line\":6,\"character\":31}}}",
    );
    // `#6` `rename` on `Point.x` from `x: 1` inside hole (`line 6, character 31` -> `x_coord`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/rename\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"}," ++
            "\"position\":{\"line\":6,\"character\":31},\"newName\":\"x_coord\"}}",
    );
    // `#7` `rename` on `val` inside nested hole (`line 8, character 30` -> `inner_val`, zero duplicate edits):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/rename\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"}," ++
            "\"position\":{\"line\":8,\"character\":30},\"newName\":\"inner_val\"}}",
    );
    // `#8` Completion inside nested `{pt.}` (`line 11, character 32`) vs `#9` inside `"inner"` text (`line 11, character 24`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/completion\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"},\"position\":{\"line\":11,\"character\":32}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/completion\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/dr24_nested_fmt.cx\"},\"position\":{\"line\":11,\"character\":24}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // Assert strictly monotonic, non-overlapping semantic token spans across the entire file & `val` token on line 8 (`29..32`):
    const sem_tokens = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":2").?,
        "\"data\":[",
    );
    defer allocator.free(sem_tokens);
    var abs_line: u32 = 0;
    var abs_col: u32 = 0;
    var prev_line_end: u32 = 0;
    var has_prev_tok = false;
    var saw_nested_val_tok = false;
    var tok_cursor: usize = 0;
    while (tok_cursor + 5 <= sem_tokens.len) : (tok_cursor += 5) {
        const delta_line = sem_tokens[tok_cursor];
        const delta_col = sem_tokens[tok_cursor + 1];
        const tok_len = sem_tokens[tok_cursor + 2];
        if (delta_line > 0) {
            abs_line += delta_line;
            abs_col = delta_col;
        } else {
            if (has_prev_tok) {
                try std.testing.expect(abs_col + delta_col >= prev_line_end);
            }
            abs_col += delta_col;
        }
        prev_line_end = abs_col + tok_len;
        has_prev_tok = true;
        if (abs_line == 8 and abs_col == 29 and tok_len == 3) {
            saw_nested_val_tok = true;
        }
    }
    try std.testing.expect(saw_nested_val_tok);

    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":3").?, "val: i32") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":4").?, "\"result\":null") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "\"line\":1,\"character\":8") != null,
    );

    const field_rename = findFrameByIdFragment(outcome.frames, "\"id\":6").?;
    try std.testing.expect(
        std.mem.indexOf(u8, field_rename, "\"start\":{\"line\":1,\"character\":8},\"end\":{\"line\":1,\"character\":9}") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, field_rename, "\"start\":{\"line\":6,\"character\":31},\"end\":{\"line\":6,\"character\":32}") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, field_rename, "\"start\":{\"line\":6,\"character\":44},\"end\":{\"line\":6,\"character\":45}") != null,
    );

    const nested_val_rename = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
    const needle_edit = "\"start\":{\"line\":8,\"character\":29},\"end\":{\"line\":8,\"character\":32}";
    const first_occ = std.mem.indexOf(u8, nested_val_rename, needle_edit);
    try std.testing.expect(first_occ != null);
    try std.testing.expect(std.mem.indexOfPos(u8, nested_val_rename, first_occ.? + needle_edit.len, needle_edit) == null);

    const nested_comp = findFrameByIdFragment(outcome.frames, "\"id\":8").?;
    try std.testing.expect(std.mem.indexOf(u8, nested_comp, "\"label\":\"x\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, nested_comp, "\"label\":\"y\"") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":9").?, "\"items\":[]") != null,
    );
}

test "test_lsp_document_symbol_multi_impl_hierarchy_and_early_cutoff_shift" {
    const allocator = std.testing.allocator;
    var threaded: std.Io.Threaded = .init(allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    const initial_src =
        "pub struct Buffer {\n" ++
        "    pub ptr: usize,\n" ++
        "    pub cap: usize,\n" ++
        "}\n" ++
        "impl Buffer {\n" ++
        "    pub fn len(self: &Buffer): usize { return self.cap; }\n" ++
        "}\n" ++
        "impl Buffer {\n" ++
        "    pub fn clear(self: &mut Buffer) { self.cap = 0; }\n" ++
        "}\n" ++
        "pub trait Nested {\n" ++
        "    fn helper(seed: i32): i32 { return seed + 1; }\n" ++
        "}\n" ++
        "pub fn scale_step(val: f64): f64 {\n" ++
        "    let t_val: f64 = 3.0 - val;\n" ++
        "    return val * t_val;\n" ++
        "}\n" ++
        "pub fn run_calc(x: f64): f64 {\n" ++
        "    return scale_step(x);\n" ++
        "}\n";

    // Prepend 3 comment lines to exercise Early Cutoff shifted declaration spans:
    const shifted_src =
        "// Header line 1.\n" ++
        "// Header line 2.\n" ++
        "// Header line 3.\n" ++
        initial_src;

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":null,\"capabilities\":{}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    const open_body = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{" ++
            "\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\",\"languageId\":\"corex\",\"version\":1,\"text\":\"{f}\"}}}}}}",
        .{std.zig.fmtString(initial_src)},
    );
    defer allocator.free(open_body);
    try appendLspFrame(allocator, &inbound, open_body);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/documentSymbol\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"}}}",
    );

    const change_body = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\",\"version\":2}}," ++
            "\"contentChanges\":[{{\"text\":\"{f}\"}}]}}}}",
        .{std.zig.fmtString(shifted_src)},
    );
    defer allocator.free(change_body);
    try appendLspFrame(allocator, &inbound, change_body);

    // Query post-shift documentSymbol (3), semanticTokens (4), hover on `t_val` usage line 18 col 17 (5),
    // definition on `t_val` usage (6), prepareRename on `t_val` usage (7), and definition on `scale_step` call line 21 col 11 (8):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/documentSymbol\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"},\"position\":{\"line\":18,\"character\":17}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/definition\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"},\"position\":{\"line\":18,\"character\":17}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/prepareRename\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"},\"position\":{\"line\":18,\"character\":17}}}",
    );
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/definition\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///D%3A/virt/multi_impl_sym.cx\"},\"position\":{\"line\":21,\"character\":11}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // Assert exact bucket partitioning in `documentSymbol` (`ptr` & `cap` under `Buffer`, `len` under impl #1, `clear` under impl #2):
    const doc_sym_initial = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
    const buf_pos = std.mem.indexOf(u8, doc_sym_initial, "\"kind\":23").?;
    const impl1_pos = std.mem.indexOfPos(u8, doc_sym_initial, buf_pos + 1, "\"kind\":5").?;
    const impl2_pos = std.mem.indexOfPos(u8, doc_sym_initial, impl1_pos + 1, "\"kind\":5").?;
    const nested_pos = std.mem.indexOfPos(u8, doc_sym_initial, impl2_pos + 1, "\"name\":\"Nested\"").?;
    const ptr_pos = std.mem.indexOf(u8, doc_sym_initial, "\"name\":\"ptr\"").?;
    const len_pos = std.mem.indexOf(u8, doc_sym_initial, "\"name\":\"len\"").?;
    const clear_pos = std.mem.indexOf(u8, doc_sym_initial, "\"name\":\"clear\"").?;
    const helper_pos = std.mem.indexOf(u8, doc_sym_initial, "\"name\":\"helper\"").?;
    try std.testing.expect(ptr_pos < buf_pos or (ptr_pos > buf_pos and ptr_pos < impl1_pos));
    try std.testing.expect(ptr_pos < impl1_pos);
    try std.testing.expect(len_pos > impl1_pos and len_pos < impl2_pos);
    try std.testing.expect(clear_pos > impl2_pos and clear_pos < nested_pos);
    try std.testing.expect(helper_pos > nested_pos);
    // Ensure `len` appears exactly once (not duplicated under `struct Buffer` or `impl` #2):
    try std.testing.expect(std.mem.indexOfPos(u8, doc_sym_initial, len_pos + 1, "\"name\":\"len\"") == null);

    // Assert post-Early-Cutoff shifted coordinates (+3 lines):
    const doc_sym_shifted = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(
        std.mem.indexOf(u8, doc_sym_shifted, "\"name\":\"scale_step\",\"kind\":12,\"range\":{\"start\":{\"line\":16,") != null,
    );
    const sem_shifted = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":4").?,
        "\"data\":[",
    );
    defer allocator.free(sem_shifted);
    try std.testing.expect(sem_shifted.len >= 50);

    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "t_val: f64") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":6").?, "\"line\":17,\"character\":8") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":7").?, "\"placeholder\":\"t_val\"") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":8").?, "\"line\":16,\"character\":7") != null,
    );
}

test "test_lsp_stdlib_cx_signature_syntax_error_and_recovery_no_cycle" {
    const allocator = std.testing.allocator;
    var threaded: std.Io.Threaded = .init(allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();

    const ws_dir = try createTempWorkspaceDir(allocator, io, "stdlib_sig_cycle");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const core_root_src =
        "pub fn identity_f64(val: f64): f64 {\n" ++
        "    return val;\n" ++
        "}\n";
    const cx_lib_src =
        "pub use ./math;\n";
    const math_src =
        "fn helper_step(r1: f64, hfx: f64): f64 {\n" ++
        "    let t_val: f64 = 3.0 - r1 * hfx;\n" ++
        "    return r1 * t_val;\n" ++
        "}\n" ++
        "pub fn ln_f64(x: f64, /): f64 {\n" ++
        "    return helper_step(x, 0.5);\n" ++
        "}\n";

    try writeWorkspaceFile(allocator, io, ws_dir, "core/lib.cx", core_root_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/lib.cx", cx_lib_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/math.cx", math_src);

    const root_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(root_uri);
    const math_disk_path = try std.fmt.allocPrint(allocator, "{s}/stdlib/cx/math.cx", .{ws_dir});
    defer allocator.free(math_disk_path);
    const math_uri = try resolvePathToFileUri(allocator, io, math_disk_path);
    defer allocator.free(math_uri);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    const init_body = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
            "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-16\"]}}}}}}}}",
        .{root_uri},
    );
    defer allocator.free(init_body);
    try appendLspFrame(allocator, &inbound, init_body);
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, math_uri, 1, math_src);

    const frames_to_send = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{math_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":4,\"character\":15}}," ++
                "\"end\":{{\"line\":4,\"character\":20}}}},\"text\":\"\"}}]}}}}",
            .{math_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"0000000000000001\"}}}}",
            .{math_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":2,\"character\":17}}}}}}",
            .{math_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":3}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":4,\"character\":15}}," ++
                "\"end\":{{\"line\":4,\"character\":15}}}},\"text\":\": f64\"}}]}}}}",
            .{math_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":2,\"character\":17}}}}}}",
            .{math_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":2,\"character\":17}}}}}}",
            .{math_uri},
        ),
    };
    defer for (frames_to_send) |owned_f| allocator.free(owned_f);
    for (frames_to_send) |frame_str| {
        try appendLspFrame(allocator, &inbound, frame_str);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{ .is_internal_core = true });
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // Verify ZERO `-32603` internal compiler errors across all responses:
    for (outcome.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }
    // Verify v2 `publishDiagnostics` emitted a syntax error for `fn ln_f64(x, /)` and v3 cleared diagnostics back to `[]`:
    var saw_v2_diag_err = false;
    var saw_v3_diag_clean = false;
    for (outcome.frames) |frame| {
        if (std.mem.indexOf(u8, frame, "\"version\":2,\"diagnostics\":[{") != null) saw_v2_diag_err = true;
        if (std.mem.indexOf(u8, frame, "\"version\":3,\"diagnostics\":[]") != null) saw_v3_diag_clean = true;
    }
    try std.testing.expect(saw_v2_diag_err);
    try std.testing.expect(saw_v3_diag_clean);

    // Verify `semanticTokens/full/delta`, `hover`, and `definition` all succeeded during and after the broken signature edit:
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":3").?, "\"result\":{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":4").?, "t_val: f64") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "t_val: f64") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":6").?, "\"line\":1,\"character\":8") != null,
    );
}

test "test_lsp_dr25_manifest_config_w0xxx_slug_codelens_expect_hover_and_live_reload" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "dr25_lsp_ws");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const toml_v1 =
        "[package]\n" ++
        "name = \"lsp-dr25\"\n" ++
        "version = \"0.1.0\"\n" ++
        "edition = \"2026\"\n\n" ++
        "[lsp]\n" ++
        "inlay-hints-types = false\n" ++
        "inlay-hints-parameter-names = \"none\"\n" ++
        "code-lens-test-bench = true\n" ++
        "max-completion-items = 20\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "corex.toml", toml_v1);

    const main_cx =
        "@expect(unused-binding, reason: \"verified hover target\")\n" ++
        "pub fn compute_sum(lhs_v: i32, rhs_v: i32): i32 {\n" ++
        "    let kept_unused = 42;\n" ++
        "    return lhs_v + rhs_v;\n" ++
        "}\n" ++
        "pub fn call_demo(): i32 {\n" ++
        "    let live_unused = 99;\n" ++
        "    let inferred_loc = compute_sum(10, 20);\n" ++
        "    return inferred_loc + 1;\n" ++
        "}\n" ++
        "test \"adds numbers\" {\n" ++
        "    let _res = call_demo();\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const ws_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    const init_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
            "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
        .{ws_uri},
    );
    defer allocator.free(init_req);
    try appendLspFrame(allocator, &inbound, init_req);
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_cx);

    // `#2` `hover` on `@expect` (`line 0, character 2`) and `#3` `hover` on `unused-binding` (`line 0, character 10`):
    const hover_expect_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":0,\"character\":2}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_expect_req);
    try appendLspFrame(allocator, &inbound, hover_expect_req);

    const hover_slug_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":0,\"character\":10}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_slug_req);
    try appendLspFrame(allocator, &inbound, hover_slug_req);

    // `#4` `codeLens` on `src/main.cx`, `#5` `inlayHint` (disabled via `[lsp]`), `#6` `completion` capped at `20`:
    const lens_req_1 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/codeLens\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(lens_req_1);
    try appendLspFrame(allocator, &inbound, lens_req_1);

    const inlay_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/inlayHint\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":12,\"character\":0}}}}}}}}",
        .{main_uri},
    );
    defer allocator.free(inlay_req);
    try appendLspFrame(allocator, &inbound, inlay_req);

    const comp_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/completion\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":7,\"character\":4}}}}}}",
        .{main_uri},
    );
    defer allocator.free(comp_req);
    try appendLspFrame(allocator, &inbound, comp_req);

    // `#7` `codeAction` on `live_unused` (`line 6`) offering secondary `Suppress` Quick Fix (`isPreferred: false`):
    const ca_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"range\":{{\"start\":{{\"line\":6,\"character\":0}},\"end\":{{\"line\":6,\"character\":25}}}}," ++
            "\"context\":{{\"diagnostics\":[]}}}}}}",
        .{main_uri},
    );
    defer allocator.free(ca_req);
    try appendLspFrame(allocator, &inbound, ca_req);

    // Live `didOpen` on `corex.toml` with invalid `[fmt]` key (`E0018`), then valid `[lint].disable` + `code-lens = false`:
    const invalid_toml = toml_v1 ++ "\n[fmt]\nindent-width = 2\n";
    try appendDidOpenFrame(allocator, &inbound, toml_uri, 1, invalid_toml);
    // Force push flush via `codeLens` `#8`:
    const lens_req_2 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/codeLens\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(lens_req_2);
    try appendLspFrame(allocator, &inbound, lens_req_2);

    const valid_reload_toml =
        "[package]\n" ++
        "name = \"lsp-dr25\"\n" ++
        "version = \"0.1.0\"\n" ++
        "edition = \"2026\"\n\n" ++
        "[lint]\n" ++
        "disable = [\"unused-binding\"]\n\n" ++
        "[lsp]\n" ++
        "code-lens-test-bench = false\n";
    const toml_change = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
            "\"contentChanges\":[{{\"text\":",
        .{toml_uri},
    );
    defer allocator.free(toml_change);
    var change_json: std.Io.Writer.Allocating = .init(allocator);
    defer change_json.deinit();
    try change_json.writer.writeAll(toml_change);
    try std.json.Stringify.encodeJsonString(valid_reload_toml, .{}, &change_json.writer);
    try change_json.writer.writeAll("}]}}");
    try appendLspFrame(allocator, &inbound, change_json.written());

    const lens_req_3 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/codeLens\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(lens_req_3);
    try appendLspFrame(allocator, &inbound, lens_req_3);

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":1").?, "\"codeLensProvider\"") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":2").?, "@expect(rule") != null,
    );
    const slug_hover_frame = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, slug_hover_frame, "`W0402`") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover_frame, "`unused-binding`") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover_frame, "<sub>") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover_frame, "autofix (`--fix-unsafe`)</sub>") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":4").?, "▸ Run test") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":5").?, "\"result\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":6").?, "\"isIncomplete\":true") != null,
    );
    const ca_frame = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
    try std.testing.expect(std.mem.indexOf(u8, ca_frame, "Suppress `unused-binding` with `@expect`") != null);
    try std.testing.expect(std.mem.indexOf(u8, ca_frame, "\"isPreferred\":false") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":9").?, "\"result\":[]") != null,
    );

    // Verify `E0018` was published on `corex.toml` v1 and cleared (`"diagnostics":[]`) after fixing `corex.toml` v2:
    var saw_toml_e0018 = false;
    var saw_main_cleared = false;
    for (outcome.frames) |frame| {
        if (std.mem.indexOf(u8, frame, toml_uri) != null and std.mem.indexOf(u8, frame, "E0018") != null) {
            saw_toml_e0018 = true;
        }
        if (std.mem.indexOf(u8, frame, main_uri) != null and
            std.mem.indexOf(u8, frame, "\"diagnostics\":[]") != null)
        {
            saw_main_cleared = true;
        }
    }
    try std.testing.expect(saw_toml_e0018);
    try std.testing.expect(saw_main_cleared);
}

test "test_lsp_dr25_suppress_quickfix_roundtrip_single_and_multiline_zero_errors" {
    const LocalHelper = struct {
        fn lineCharToByteOffset(src: []const u8, line_target: usize, char_target: usize) usize {
            var cur_line: usize = 0;
            var idx: usize = 0;
            while (idx < src.len and cur_line < line_target) : (idx += 1) {
                if (src[idx] == '\n') cur_line += 1;
            }
            return @min(src.len, idx + char_target);
        }

        fn extractSuppressTextEdit(
            alloc: std.mem.Allocator,
            frame_json: []const u8,
            uri: []const u8,
        ) !struct { start_line: usize, start_char: usize, end_line: usize, end_char: usize, new_text: []u8 } {
            var parsed = try std.json.parseFromSlice(std.json.Value, alloc, frame_json, .{});
            defer parsed.deinit();
            const actions = parsed.value.object.get("result").?.array.items;
            for (actions) |act_val| {
                const act_obj = act_val.object;
                const title_str = act_obj.get("title").?.string;
                if (!std.mem.startsWith(u8, title_str, "Suppress `")) continue;
                const edit_obj = act_obj.get("edit").?.object.get("changes").?.object.get(uri).?.array.items[0].object;
                const range_obj = edit_obj.get("range").?.object;
                const start_obj = range_obj.get("start").?.object;
                const end_obj = range_obj.get("end").?.object;
                return .{
                    .start_line = @intCast(start_obj.get("line").?.integer),
                    .start_char = @intCast(start_obj.get("character").?.integer),
                    .end_line = @intCast(end_obj.get("line").?.integer),
                    .end_char = @intCast(end_obj.get("character").?.integer),
                    .new_text = try alloc.dupe(u8, edit_obj.get("newText").?.string),
                };
            }
            return error.MissingSuppressAction;
        }
    };

    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "dr25_lsp_sup_rt");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const toml_src =
        "[package]\n" ++
        "name = \"lsp-sup-rt\"\n" ++
        "version = \"0.1.0\"\n" ++
        "edition = \"2026\"\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "corex.toml", toml_src);

    // Line 1 has single-line `W0402`; line 4 (interior of multiline `r"…"`) has raw U+202E (`W0102`):
    const main_cx =
        "pub fn demo_suppress(): str {\n" ++
        "    let unused_single = 42;\n" ++
        "    let raw_multi = r\"\n" ++
        "        clean header\n" ++
        "        bidir \u{202E} payload\n" ++
        "        \";\n" ++
        "    return raw_multi;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const ws_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);

    // [1] Request `textDocument/codeAction` for both single-line (`line 1`) and multiline-interior (`line 4`):
    var inbound_1: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound_1.deinit(allocator);
    const init_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
            "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
        .{ws_uri},
    );
    defer allocator.free(init_req);
    try appendLspFrame(allocator, &inbound_1, init_req);
    try appendDidOpenFrame(allocator, &inbound_1, main_uri, 1, main_cx);

    const ca_single_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"range\":{{\"start\":{{\"line\":1,\"character\":8}},\"end\":{{\"line\":1,\"character\":21}}}}," ++
            "\"context\":{{\"diagnostics\":[]}}}}}}",
        .{main_uri},
    );
    defer allocator.free(ca_single_req);
    try appendLspFrame(allocator, &inbound_1, ca_single_req);

    const ca_multi_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"range\":{{\"start\":{{\"line\":4,\"character\":14}},\"end\":{{\"line\":4,\"character\":17}}}}," ++
            "\"context\":{{\"diagnostics\":[]}}}}}}",
        .{main_uri},
    );
    defer allocator.free(ca_multi_req);
    try appendLspFrame(allocator, &inbound_1, ca_multi_req);
    try appendLspFrame(allocator, &inbound_1, "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound_1, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_1 = try executeLspTranscript(allocator, io, inbound_1.items, null, .{});
    defer out_1.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_1.exit_code);

    const single_edit = try LocalHelper.extractSuppressTextEdit(
        allocator,
        findFrameByIdFragment(out_1.frames, "\"id\":2").?,
        main_uri,
    );
    defer allocator.free(single_edit.new_text);
    const multi_edit = try LocalHelper.extractSuppressTextEdit(
        allocator,
        findFrameByIdFragment(out_1.frames, "\"id\":3").?,
        main_uri,
    );
    defer allocator.free(multi_edit.new_text);

    try std.testing.expectEqualStrings(
        " // corex check: expect(unused-binding) -- explain suppression",
        single_edit.new_text,
    );
    try std.testing.expectEqualStrings(
        "    @expect(unicode-trojan-control, reason: \"explain suppression\")\n",
        multi_edit.new_text,
    );

    // Apply `multi_edit` (line 2) then `single_edit` (line 1) in reverse byte order:
    const m_start = LocalHelper.lineCharToByteOffset(main_cx, multi_edit.start_line, multi_edit.start_char);
    const m_end = LocalHelper.lineCharToByteOffset(main_cx, multi_edit.end_line, multi_edit.end_char);
    const s_start = LocalHelper.lineCharToByteOffset(main_cx, single_edit.start_line, single_edit.start_char);
    const s_end = LocalHelper.lineCharToByteOffset(main_cx, single_edit.end_line, single_edit.end_char);
    try std.testing.expect(s_end <= m_start);

    var patched_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer patched_buf.deinit(allocator);
    try patched_buf.appendSlice(allocator, main_cx[0..s_start]);
    try patched_buf.appendSlice(allocator, single_edit.new_text);
    try patched_buf.appendSlice(allocator, main_cx[s_end..m_start]);
    try patched_buf.appendSlice(allocator, multi_edit.new_text);
    try patched_buf.appendSlice(allocator, main_cx[m_end..]);

    // [2] Round-trip patched document via `didOpen` + `codeLens` flush and verify `0` `E0240` errors & `0` warnings:
    var inbound_2: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound_2.deinit(allocator);
    try appendLspFrame(allocator, &inbound_2, init_req);
    try appendDidOpenFrame(allocator, &inbound_2, main_uri, 1, patched_buf.items);
    const lens_flush = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/codeLens\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(lens_flush);
    try appendLspFrame(allocator, &inbound_2, lens_flush);
    try appendLspFrame(allocator, &inbound_2, "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound_2, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_2 = try executeLspTranscript(allocator, io, inbound_2.items, null, .{});
    defer out_2.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_2.exit_code);

    var saw_empty_diags = false;
    for (out_2.frames) |frame| {
        if (std.mem.indexOf(u8, frame, main_uri) != null and
            std.mem.indexOf(u8, frame, "publishDiagnostics") != null)
        {
            try std.testing.expect(std.mem.indexOf(u8, frame, "E0240") == null);
            try std.testing.expect(std.mem.indexOf(u8, frame, "\"diagnostics\":[]") != null);
            saw_empty_diags = true;
        }
    }
    try std.testing.expect(saw_empty_diags);
}

test "test_lsp_dr25_end_to_end_tags_is_preferred_stdlib_nav_rename_and_sub_2ms_median" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const PosHelper = struct {
        const LineChar = struct {
            line: u32,
            character: u32,
        };

        /// Converts a UTF-8 byte offset inside `text` to a zero-based `(line, character)` pair.
        fn byteOffsetToLineChar(text: []const u8, target_byte: usize) LineChar {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }
    };

    // [1] & [2] `"code":"W0xxx/slug"`, `Severity.Warning = 2` (never `1`), `DiagnosticTag.Unnecessary` (`1`) /
    // `Deprecated` (`2`), and `codeAction` `isPreferred: true` (`MachineApplicable`) vs `false` (`MaybeIncorrect`):
    {
        const ws_dir = try createTempWorkspaceDir(allocator, io, "dr25_tags_fixes");
        defer {
            std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
            allocator.free(ws_dir);
        }

        try writeWorkspaceFile(
            allocator,
            io,
            ws_dir,
            "corex.toml",
            "[package]\nname = \"lsp-dr25-tags\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        );

        const helper_cx = "pub fn active_op(val_in: u32): u32 {\n    return val_in + 1_u32;\n}\n" ++
            "pub fn unused_op(): u32 {\n    return 7_u32;\n}\n";
        try writeWorkspaceFile(allocator, io, ws_dir, "src/helper.cx", helper_cx);

        const main_cx =
            "use ./helper.{active_op, unused_op};\n" ++
            "@deprecated(since: \"0.2.0\", reason: \"use active_op\", upgrade: \"active_op($0)\")\n" ++
            "pub fn legacy_op(val_in: u32): u32 {\n" ++
            "    return active_op(val_in);\n" ++
            "}\n" ++
            "@expect(single-char-ident, reason: \"stale selector probe\")\n" ++
            "pub fn verify_lint_surface(seed_val: u32): str {\n" ++
            "    let unused_slot = 0xdead_beef_u32;\n" ++
            "    let _call_res = legacy_op(seed_val);\n" ++
            "    return \"\u{0421}ache\";\n" ++
            "}\n";
        try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

        const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
        defer allocator.free(toml_path);
        const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
        defer allocator.free(toml_uri);
        const ws_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

        const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
        defer allocator.free(main_path);
        const main_uri = try resolvePathToFileUri(allocator, io, main_path);
        defer allocator.free(main_uri);

        var inbound: std.ArrayListUnmanaged(u8) = .empty;
        defer inbound.deinit(allocator);

        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
        try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_cx);

        const pull_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{main_uri},
        );
        defer allocator.free(pull_req);
        try appendLspFrame(allocator, &inbound, pull_req);

        const action_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
                "\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":12,\"character\":0}}}}," ++
                "\"context\":{{\"diagnostics\":[]}}}}}}",
            .{main_uri},
        );
        defer allocator.free(action_req);
        try appendLspFrame(allocator, &inbound, action_req);
        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"shutdown\",\"params\":null}");
        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
        defer outcome.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

        const diag_frame = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":1") == null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":2,\"code\":\"W0002/unused-suppression\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":2,\"code\":\"W0404/unused-import\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":2,\"code\":\"W0402/unused-binding\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":2,\"code\":\"W0123/non-upper-hex-literal\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":2,\"code\":\"W0403/deprecated-use\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"severity\":2,\"code\":\"W0104/ambiguous-unicode-text\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"tags\":[1]") != null);
        try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"tags\":[2]") != null);

        const act_frame = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
        try std.testing.expect(
            std.mem.indexOf(u8, act_frame, "\"kind\":\"quickfix\",\"isPreferred\":true,\"diagnostics\":[{") != null,
        );
        try std.testing.expect(std.mem.indexOf(u8, act_frame, "0xDEAD_BEEF") != null);
        try std.testing.expect(std.mem.indexOf(u8, act_frame, "active_op(seed_val)") != null);
        try std.testing.expect(
            std.mem.indexOf(u8, act_frame, "(unsafe fix)\",\"kind\":\"quickfix\",\"isPreferred\":false") != null,
        );
        try std.testing.expect(std.mem.indexOf(u8, act_frame, "_unused_slot") != null);
    }

    // [3] & [4] Live `stdlib/cx/str.cx` (`is_internal_core = true`) navigation (`hover`, `definition`, `references`,
    // `prepareRename` + `rename` `F2` on `is_valid_utf8` and `@expect(…)`) + ranged `didChange` break/restore:
    {
        const root_uri = try resolvePathToFileUri(allocator, io, "core/lib.cx");
        defer allocator.free(root_uri);
        const repo_ws_uri = root_uri[0 .. root_uri.len - "/core/lib.cx".len];

        const str_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/str.cx");
        defer allocator.free(str_uri);
        const str_bytes = try std.Io.Dir.cwd().readFileAlloc(io, "stdlib/cx/str.cx", allocator, .limited(4 * 1024 * 1024));
        defer allocator.free(str_bytes);

        const expect_off = std.mem.indexOf(u8, str_bytes, "unused-pkg-visibility").?;
        const decl_marker = "pub fn is_valid_utf8(";
        const decl_off = std.mem.indexOf(u8, str_bytes, decl_marker).? + "pub fn ".len;
        const call_marker = "if not is_valid_utf8(written)";
        const call_off = std.mem.indexOf(u8, str_bytes, call_marker).? + "if not ".len;
        const break_stmt_ret = "    return (ActiveStrOps {}).is_valid_utf8_fast(bytes);";
        const break_stmt_legacy = "    (ActiveStrOps {}).is_valid_utf8_fast(bytes)";
        const has_ret_break = std.mem.indexOfPos(u8, str_bytes, decl_off, break_stmt_ret) != null;
        const break_stmt = if (has_ret_break) break_stmt_ret else break_stmt_legacy;
        const break_off = std.mem.indexOfPos(u8, str_bytes, decl_off, break_stmt).?;

        const expect_pos = PosHelper.byteOffsetToLineChar(str_bytes, expect_off);
        const decl_pos = PosHelper.byteOffsetToLineChar(str_bytes, decl_off);
        const call_pos = PosHelper.byteOffsetToLineChar(str_bytes, call_off);
        const break_start = PosHelper.byteOffsetToLineChar(str_bytes, break_off);
        const break_end = PosHelper.byteOffsetToLineChar(str_bytes, break_off + break_stmt.len);

        var inbound: std.ArrayListUnmanaged(u8) = .empty;
        defer inbound.deinit(allocator);

        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{repo_ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
        try appendDidOpenFrame(allocator, &inbound, str_uri, 1, str_bytes);

        const pull_clean_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{str_uri},
        );
        defer allocator.free(pull_clean_req);
        try appendLspFrame(allocator, &inbound, pull_clean_req);

        const hover_expect_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ str_uri, expect_pos.line, expect_pos.character },
        );
        defer allocator.free(hover_expect_req);
        try appendLspFrame(allocator, &inbound, hover_expect_req);

        const hover_fn_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ str_uri, call_pos.line, call_pos.character + 3 },
        );
        defer allocator.free(hover_fn_req);
        try appendLspFrame(allocator, &inbound, hover_fn_req);

        const def_fn_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ str_uri, call_pos.line, call_pos.character + 3 },
        );
        defer allocator.free(def_fn_req);
        try appendLspFrame(allocator, &inbound, def_fn_req);

        const refs_fn_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ str_uri, decl_pos.line, decl_pos.character + 3 },
        );
        defer allocator.free(refs_fn_req);
        try appendLspFrame(allocator, &inbound, refs_fn_req);

        const prep_ren_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ str_uri, decl_pos.line, decl_pos.character + 3 },
        );
        defer allocator.free(prep_ren_req);
        try appendLspFrame(allocator, &inbound, prep_ren_req);

        const ren_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"is_utf8_well_formed\"}}}}",
            .{ str_uri, decl_pos.line, decl_pos.character + 3 },
        );
        defer allocator.free(ren_req);
        try appendLspFrame(allocator, &inbound, ren_req);

        const sem_full_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{str_uri},
        );
        defer allocator.free(sem_full_req);
        try appendLspFrame(allocator, &inbound, sem_full_req);

        // Ranged incremental `didChange` (`v2`) breaking `is_valid_utf8` body, probing LSP under broken syntax/types,
        // then ranged `didChange` (`v3`) restoring exact clean text:
        const broken_stmt = "    let broken_probe: bool = 123_u32 + ;";
        const did_break_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{ str_uri, break_start.line, break_start.character, break_end.line, break_end.character, broken_stmt },
        );
        defer allocator.free(did_break_req);
        try appendLspFrame(allocator, &inbound, did_break_req);

        const broken_hover_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ str_uri, call_pos.line, call_pos.character + 3 },
        );
        defer allocator.free(broken_hover_req);
        try appendLspFrame(allocator, &inbound, broken_hover_req);

        const broken_sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{str_uri},
        );
        defer allocator.free(broken_sem_req);
        try appendLspFrame(allocator, &inbound, broken_sem_req);

        const did_restore_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":3}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":0}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{ str_uri, break_start.line, break_start.line, broken_stmt.len, break_stmt },
        );
        defer allocator.free(did_restore_req);
        try appendLspFrame(allocator, &inbound, did_restore_req);

        const pull_restored_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/diagnostic\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{str_uri},
        );
        defer allocator.free(pull_restored_req);
        try appendLspFrame(allocator, &inbound, pull_restored_req);

        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"shutdown\",\"params\":null}");
        try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{ .is_internal_core = true });
        defer outcome.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

        // Zero `-32603` internal errors across the entire broken + restored session:
        for (outcome.frames) |frame| {
            try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        }

        const clean_pull = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
        try std.testing.expect(std.mem.indexOf(u8, clean_pull, "\"items\":[]") != null);

        const hover_expect_resp = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
        try std.testing.expect(std.mem.indexOf(u8, hover_expect_resp, "\"result\":") != null);

        const hover_fn_resp = findFrameByIdFragment(outcome.frames, "\"id\":4").?;
        try std.testing.expect(std.mem.indexOf(u8, hover_fn_resp, "is_valid_utf8") != null);
        try std.testing.expect(std.mem.indexOf(u8, hover_fn_resp, "UTF-8") != null);

        const def_line_str = try std.fmt.allocPrint(allocator, "\"line\":{d}", .{decl_pos.line});
        defer allocator.free(def_line_str);
        const call_line_str = try std.fmt.allocPrint(allocator, "\"line\":{d}", .{call_pos.line});
        defer allocator.free(call_line_str);

        const def_fn_resp = findFrameByIdFragment(outcome.frames, "\"id\":5").?;
        try std.testing.expect(std.mem.indexOf(u8, def_fn_resp, def_line_str) != null);

        const refs_fn_resp = findFrameByIdFragment(outcome.frames, "\"id\":6").?;
        try std.testing.expect(std.mem.indexOf(u8, refs_fn_resp, def_line_str) != null);
        try std.testing.expect(std.mem.indexOf(u8, refs_fn_resp, call_line_str) != null);

        const prep_ren_resp = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
        try std.testing.expect(std.mem.indexOf(u8, prep_ren_resp, "\"placeholder\":\"is_valid_utf8\"") != null);

        const ren_resp = findFrameByIdFragment(outcome.frames, "\"id\":8").?;
        try std.testing.expect(std.mem.indexOf(u8, ren_resp, "\"newText\":\"is_utf8_well_formed\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, ren_resp, def_line_str) != null);
        try std.testing.expect(std.mem.indexOf(u8, ren_resp, call_line_str) != null);

        const restored_pull = findFrameByIdFragment(outcome.frames, "\"id\":12").?;
        try std.testing.expect(std.mem.indexOf(u8, restored_pull, "\"items\":[]") != null);
    }

    // [5] `< 2 ms` (`< 2,000,000 ns` median over 31 iterations) incremental `[lint].disable` & single-keystroke
    // `setInputWithEdit` + `projectFileDiagnostics` re-projection latency (using `smp_allocator` to avoid
    // global `std.testing.allocator` debug stack-trace mutex contention across parallel test threads):
    {
        var db = try corex.CompilerDb.init(std.heap.smp_allocator);
        defer db.deinit();

        const fid = corex.FileId.fromInt(990);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "D:/ws/src/hot_loop.cx");
        const clean_src =
            "pub fn helper_add(lhs: u32, rhs: u32): u32 {\n" ++
            "    return lhs + rhs;\n" ++
            "}\n\n" ++
            "pub fn hot_mask(word_in: u32): u32 {\n" ++
            "    let mask_val = 0xDEAD_BEEF_u32;\n" ++
            "    return helper_add(word_in, mask_val);\n" ++
            "}\n";
        const dirty_src =
            "pub fn helper_add(lhs: u32, rhs: u32): u32 {\n" ++
            "    return lhs + rhs;\n" ++
            "}\n\n" ++
            "pub fn hot_mask(word_in: u32): u32 {\n" ++
            "    let mask_val = 0xDEAD_BEEf_u32;\n" ++
            "    return helper_add(word_in, mask_val);\n" ++
            "}\n";
        const edit_off: u32 = @intCast(std.mem.indexOf(u8, clean_src, "F_u32").?);

        _ = try db.setInput(fid, dirty_src, .low);
        try db.setPackageLintSemanticSettings(.root, .{}, null);
        try db.setPackageLintFilterConfig(.root, "D:/ws", .{}, null);
        const seed_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(usize, 1), seed_sink.countDiagnostics());

        const disabled_mask = corex.RuleId.non_upper_hex_literal.bit();

        // Warmup (`4` rounds) + `31` timed rounds for `corex.toml` `[lint].disable` re-projection:
        const tc_stage_idx = @backingInt(corex.query_db.QueryStage.typecheck_body);
        const typecheck_before = db.telemetry.stage_executions[tc_stage_idx];
        var toml_samples: [31]u64 = undefined;
        var round_i: usize = 0;
        while (round_i < 4 + toml_samples.len) : (round_i += 1) {
            const is_disabled = (round_i % 2) == 0;
            const t_start = std.Io.Clock.Timestamp.now(io, .awake);
            try db.setPackageLintFilterConfig(
                .root,
                "D:/ws",
                if (is_disabled) .{ .disable_mask = disabled_mask } else .{},
                null,
            );
            const sink = try db.projectFileDiagnostics(fid);
            const elapsed_ns: u64 = @intCast(@max(0, t_start.untilNow(io).raw.nanoseconds));
            try std.testing.expectEqual(@as(usize, if (is_disabled) 0 else 1), sink.countDiagnostics());
            if (round_i >= 4) toml_samples[round_i - 4] = elapsed_ns;
        }
        // Early-Cutoff firewall invariant: `0` upstream `typecheck_body` executions across all 35 toggles:
        try std.testing.expectEqual(typecheck_before, db.telemetry.stage_executions[tc_stage_idx]);
        std.mem.sort(u64, &toml_samples, {}, std.sort.asc(u64));
        const max_toml_median_ns: u64 = if (builtin.mode == .debug) 10_000_000 else 2_000_000;
        try std.testing.expect(toml_samples[toml_samples.len / 2] < max_toml_median_ns);

        // Reset filter to all-enabled, then time `31` single-keystroke `setInputWithEdit` + `projectFileDiagnostics`:
        try db.setPackageLintFilterConfig(.root, "D:/ws", .{}, null);
        _ = try db.setInput(fid, clean_src, .low);
        _ = try db.projectFileDiagnostics(fid);

        var edit_samples: [31]u64 = undefined;
        var key_i: usize = 0;
        while (key_i < 4 + edit_samples.len) : (key_i += 1) {
            const is_lower = (key_i % 2) == 0;
            const next_src = if (is_lower) dirty_src else clean_src;
            const t_start = std.Io.Clock.Timestamp.now(io, .awake);
            _ = try db.setInputWithEdit(
                fid,
                next_src,
                .low,
                .{ .start_byte = edit_off, .old_end_byte = edit_off + 1, .new_end_byte = edit_off + 1 },
            );
            const sink = try db.projectFileDiagnostics(fid);
            const elapsed_ns: u64 = @intCast(@max(0, t_start.untilNow(io).raw.nanoseconds));
            try std.testing.expectEqual(@as(usize, if (is_lower) 1 else 0), sink.countDiagnostics());
            if (key_i >= 4) edit_samples[key_i - 4] = elapsed_ns;
        }
        std.mem.sort(u64, &edit_samples, {}, std.sort.asc(u64));
        const max_edit_median_ns: u64 = if (builtin.mode == .debug) 15_000_000 else 2_000_000;
        try std.testing.expect(edit_samples[edit_samples.len / 2] < max_edit_median_ns);
    }
}

test "test_lsp_dogfood_regressions_default_param_shrink_operator_hover_and_derive_tokens" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "dogfood_regressions");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"dogfood-regressions\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const sibling_cx =
        "pub(pkg) fn mix_seed(word: u64): u64 {\n" ++
        "    return word ^ 0x9E37_79B9_7F4A_7C15_u64;\n" ++
        "}\n";
    const root_v1_cx =
        "use ./helper;\n\n" ++
        "@repr(C) @derive(Copy, Equatable, Clone, Debug)\n" ++
        "pub struct AllocatorHandle {\n" ++
        "    pub raw_tagged_ptr: usize,\n" ++
        "}\n\n" ++
        "pub fn padded_with_defaults(\n" ++
        "    alpha: u64 = 10_u64 + 20_u64,\n" ++
        "    beta: u64 = 30_u64 + 40_u64,\n" ++
        "): u64 {\n" ++
        "    let combined = alpha + beta;\n" ++
        "    let extra_a = combined ^ 0x1111_u64;\n" ++
        "    let extra_b = extra_a +% 0x2222_u64;\n" ++
        "    return helper.mix_seed(extra_b);\n" ++
        "}\n";
    // Shrinking live edit removing lines so AST node count shrinks well below archived pre-edit default AST nodes:
    const root_v2_shrunk_cx =
        "use ./helper;\n\n" ++
        "@repr(C) @derive(Copy, Equatable, Clone, Debug)\n" ++
        "pub struct AllocatorHandle {\n" ++
        "    pub raw_tagged_ptr: usize,\n" ++
        "}\n\n" ++
        "pub fn padded_with_defaults(word: u64 = 1_u64): u64 {\n" ++
        "    let mixed = word ^ 0x55_u64;\n" ++
        "    return helper.mix_seed(mixed +% 1_u64);\n" ++
        "}\n";

    try writeWorkspaceFile(allocator, io, ws_dir, "src/helper.cx", sibling_cx);
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", root_v1_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const root_path = try std.fs.path.join(allocator, &.{ ws_dir, "src", "lib.cx" });
    defer allocator.free(root_path);
    const root_uri = try resolvePathToFileUri(allocator, io, root_path);
    defer allocator.free(root_uri);

    const PosHelper = struct {
        fn locate(haystack: []const u8, needle: []const u8) struct { line: u32, col: u32 } {
            const byte_idx = std.mem.indexOf(u8, haystack, needle).?;
            var ln: u32 = 0;
            var col: u32 = 0;
            var scan_i: usize = 0;
            while (scan_i < byte_idx) : (scan_i += 1) {
                if (haystack[scan_i] == '\n') {
                    ln += 1;
                    col = 0;
                } else {
                    col += 1;
                }
            }
            return .{ .line = ln, .col = col };
        }
    };
    const xor_pos = PosHelper.locate(root_v2_shrunk_cx, "^ 0x55_u64");
    const wrap_add_pos = PosHelper.locate(root_v2_shrunk_cx, "+% 1_u64");
    const word_pos = PosHelper.locate(root_v2_shrunk_cx, "word ^");
    const struct_pos = PosHelper.locate(root_v2_shrunk_cx, "AllocatorHandle");

    var stream_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer stream_buf.deinit(allocator);

    const init_json = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"{s}\"," ++
            "\"capabilities\":{{\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
        .{ws_uri},
    );
    defer allocator.free(init_json);
    try appendLspFrame(allocator, &stream_buf, init_json);
    try appendLspFrame(allocator, &stream_buf, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &stream_buf, root_uri, 1, root_v1_cx);

    const pull_v1 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{root_uri},
    );
    defer allocator.free(pull_v1);
    try appendLspFrame(allocator, &stream_buf, pull_v1);

    // Send shrinking `didChange` (`ISS-002` reproducer) + pull diagnostics + operator/identifier hovers (`ISS-003`) + semantic tokens (`ISS-004`):
    var change_json: std.Io.Writer.Allocating = .init(allocator);
    defer change_json.deinit();
    try change_json.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
    try writeEscapedJsonString(&change_json.writer, root_uri);
    try change_json.writer.writeAll(",\"version\":2},\"contentChanges\":[{\"text\":");
    try writeEscapedJsonString(&change_json.writer, root_v2_shrunk_cx);
    try change_json.writer.writeAll("}]}}");
    try appendLspFrame(allocator, &stream_buf, change_json.written());

    const pull_v2 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\",\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{root_uri},
    );
    defer allocator.free(pull_v2);
    try appendLspFrame(allocator, &stream_buf, pull_v2);

    const hover_xor = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ root_uri, xor_pos.line, xor_pos.col },
    );
    defer allocator.free(hover_xor);
    try appendLspFrame(allocator, &stream_buf, hover_xor);

    const hover_wrap_add = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ root_uri, wrap_add_pos.line, wrap_add_pos.col },
    );
    defer allocator.free(hover_wrap_add);
    try appendLspFrame(allocator, &stream_buf, hover_wrap_add);

    const hover_word = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}," ++
            "\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ root_uri, word_pos.line, word_pos.col },
    );
    defer allocator.free(hover_word);
    try appendLspFrame(allocator, &stream_buf, hover_word);

    const sem_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{root_uri},
    );
    defer allocator.free(sem_req);
    try appendLspFrame(allocator, &stream_buf, sem_req);

    try appendLspFrame(allocator, &stream_buf, "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &stream_buf, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, stream_buf.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // [1] Shrinking default-param edit (`ISS-002`) completes cleanly with 0 diagnostics:
    const diag_v2_frame = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_v2_frame, "\"items\":[]") != null);

    // [2] Operator tokens `^` and `+%` return `null` hover (`ISS-003`), while `word` still shows `u64`:
    const xor_hover_frame = findFrameByIdFragment(outcome.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, xor_hover_frame, "\"result\":null") != null);

    const wrap_hover_frame = findFrameByIdFragment(outcome.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, wrap_hover_frame, "\"result\":null") != null);

    const word_hover_frame = findFrameByIdFragment(outcome.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, word_hover_frame, "word: u64") != null);

    // [3] `@derive(…)` `pub struct AllocatorHandle` highlights as `SEM_TOK_STRUCT` (`2`), never `SEM_TOK_METHOD` (`11`) (`ISS-004`):
    const sem_frame = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
    const sem_data = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
    defer allocator.free(sem_data);
    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var found_struct_tok_type: ?u32 = null;
    var idx: usize = 0;
    while (idx + 4 < sem_data.len) : (idx += 5) {
        const d_line = sem_data[idx];
        const d_col = sem_data[idx + 1];
        if (d_line > 0) {
            cur_line += d_line;
            cur_col = d_col;
        } else {
            cur_col += d_col;
        }
        if (cur_line == struct_pos.line and cur_col == struct_pos.col) {
            found_struct_tok_type = sem_data[idx + 3];
            break;
        }
    }
    try std.testing.expectEqual(@as(?u32, 2), found_struct_tok_type);

    // [4] `SiblingUsageCache` (`ISS-005`) skips redundant sibling `typecheck_body` sweeps on body-only edits:
    {
        var db = try corex.CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = corex.VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const fid_root = corex.FileId.fromInt(1100);
        const fid_inner = corex.FileId.fromInt(1101);
        const fid_col = corex.FileId.fromInt(1102);
        try db.setFilePackageId(fid_root, .root);
        try db.setFilePackageId(fid_inner, .root);
        try db.setFilePackageId(fid_col, .root);
        try db.package_root_files.put(db.allocator, .root, fid_root);
        try db.setFilePath(fid_root, "D:/ws/src/lib.cx");
        try db.setFilePath(fid_inner, "D:/ws/src/inner.cx");
        try db.setFilePath(fid_col, "D:/ws/src/inner/col.cx");

        const root_src =
            "pub use ./inner;\n\n" ++
            "pub fn entry_hash(val: u64): u64 {\n" ++
            "    return inner.col.wy_step(val);\n" ++
            "}\n";
        const inner_src = "pub(pkg) use ./inner/col;\n";
        const col_clean =
            "pub(pkg) fn wy_step(seed: u64): u64 {\n" ++
            "    return if seed > 0_u64 and seed < 100_u64 => seed ^ 1_u64 else seed;\n" ++
            "}\n";
        const col_typo =
            "pub(pkg) fn wy_step(seed: u64): u64 {\n" ++
            "    return if seed > 0_u64 an seed < 100_u64 => seed ^ 1_u64 else seed;\n" ++
            "}\n";

        _ = try db.setInput(fid_root, root_src, .low);
        _ = try db.setInput(fid_inner, inner_src, .low);
        _ = try db.setInput(fid_col, col_clean, .low);
        try db.discoverAndMountReachableUseGraph(
            &.{ fid_root, fid_inner, fid_col },
            .{ .vfs_map = &vfs_map },
        );
        try db.setPackageLintSemanticSettings(.root, .{}, null);
        try db.setPackageLintFilterConfig(.root, "D:/ws", .{}, null);

        const initial_sink = try db.projectFileDiagnostics(fid_col);
        try std.testing.expectEqual(@as(usize, 0), initial_sink.countDiagnostics());

        // Body-only typo edit (`and` -> `an`) and recovery (`an` -> `and`) only typecheck `col.cx` (`+1` each), never siblings:
        const tc_idx = @backingInt(corex.query_db.QueryStage.typecheck_body);
        const tc_before = db.telemetry.stage_executions[tc_idx];
        _ = try db.setInput(fid_col, col_typo, .low);
        const typo_sink = try db.projectFileDiagnostics(fid_col);
        try std.testing.expect(typo_sink.hasErrors());
        try std.testing.expectEqual(tc_before + 1, db.telemetry.stage_executions[tc_idx]);

        _ = try db.setInput(fid_col, col_clean, .low);
        const recovered_sink = try db.projectFileDiagnostics(fid_col);
        try std.testing.expectEqual(@as(usize, 0), recovered_sink.countDiagnostics());
        try std.testing.expectEqual(tc_before + 2, db.telemetry.stage_executions[tc_idx]);
    }
}

test "test_lsp_phase11_std02_modules_hover_def_refs_rename_and_incremental_didchange" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const PosHelper = struct {
        const LineChar = struct {
            line: u32,
            character: u32,
        };

        /// Converts a UTF-8 byte offset inside `text` to a zero-based `(line, character)` pair.
        fn byteOffsetToLineChar(text: []const u8, target_byte: usize) LineChar {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }

        /// Locates `needle` + `inner_offset` inside `haystack` as a zero-based `(line, character)` pair.
        fn locateOffset(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
            const found_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteOffsetToLineChar(haystack, found_idx + inner_offset);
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

        /// Validates non-empty, strictly monotonic non-overlapping semantic tokens + `/#` & `/|` 2-byte markers.
        fn verifyModuleSemanticTokens(sem_tokens: []const u32, source_text: []const u8) !void {
            try std.testing.expect(sem_tokens.len >= 20);
            try std.testing.expectEqual(@as(usize, 0), sem_tokens.len % 5);

            var line_starts: std.ArrayListUnmanaged(usize) = .empty;
            defer line_starts.deinit(std.testing.allocator);
            try line_starts.append(std.testing.allocator, 0);
            for (source_text, 0..) |byte_val, byte_i| {
                if (byte_val == '\n') {
                    try line_starts.append(std.testing.allocator, byte_i + 1);
                }
            }

            var abs_line: u32 = 0;
            var abs_col: u32 = 0;
            var prev_line_end: u32 = 0;
            var has_prev_tok = false;
            var saw_mod_doc_marker = false;
            var saw_item_doc_marker = false;
            var tok_cursor: usize = 0;
            while (tok_cursor + 5 <= sem_tokens.len) : (tok_cursor += 5) {
                const delta_line = sem_tokens[tok_cursor];
                const delta_col = sem_tokens[tok_cursor + 1];
                const tok_len = sem_tokens[tok_cursor + 2];
                const tok_type = sem_tokens[tok_cursor + 3];
                const tok_mods = sem_tokens[tok_cursor + 4];
                try std.testing.expect(tok_len > 0);

                if (delta_line > 0) {
                    abs_line += delta_line;
                    abs_col = delta_col;
                } else {
                    if (has_prev_tok) {
                        try std.testing.expect(abs_col + delta_col >= prev_line_end);
                    }
                    abs_col += delta_col;
                }
                prev_line_end = abs_col + tok_len;
                has_prev_tok = true;

                if (tok_len == 2 and tok_type == 15 and (tok_mods & (1 << 8)) != 0 and
                    abs_line < line_starts.items.len)
                {
                    const start_byte = line_starts.items[abs_line] + abs_col;
                    if (start_byte + 2 <= source_text.len) {
                        const marker_slice = source_text[start_byte .. start_byte + 2];
                        if (std.mem.eql(u8, marker_slice, "/#")) saw_mod_doc_marker = true;
                        if (std.mem.eql(u8, marker_slice, "/|")) saw_item_doc_marker = true;
                    }
                }
            }
            try std.testing.expect(saw_mod_doc_marker);
            try std.testing.expect(saw_item_doc_marker);
        }
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "phase11_std02");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase11-std02\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    const ws_root_cx =
        "/# Workspace Root\n" ++
        "/#\n" ++
        "/# Mounts the `STD-02` verification module `app`.\n\n" ++
        "/| End-to-end `STD-02` application probe module.\n" ++
        "pub use ./app;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", ws_root_cx);

    const app_cx =
        "/# Phase 11.2a STD-02 Workspace Integration Fixture\n" ++
        "/#\n" ++
        "/# Exercises `cx/io`, `cx/path`, `cx/fs`, `cx/time`, `cx/env`, and `cx/process` under `corex lsp`.\n\n" ++
        "use cx/env;\n" ++
        "use cx/fs.{Dir, File};\n" ++
        "use cx/io.{BufReader, BufWriter, IoError, OutBuf, SliceWriter};\n" ++
        "use cx/path.{Path, PathBuf};\n" ++
        "use cx/process.{Command, Stdio};\n" ++
        "use cx/time.{Duration, Instant};\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Execution mode for staged workspace synchronization.\n" ++
        "@derive(Copy, Equatable, Clone, Debug)\n" ++
        "pub enum SyncMode {\n" ++
        "    /| Validates paths and environment without spawning external tools.\n" ++
        "    DryRun,\n" ++
        "    /| Executes full filesystem and child-process synchronization.\n" ++
        "    LiveRun,\n" ++
        "}\n\n" ++
        "/| Configuration bundle for `run_std02_pipeline`.\n" ++
        "@derive(Copy, Clone, Debug)\n" ++
        "pub struct SyncConfig {\n" ++
        "    /| Active execution mode.\n" ++
        "    pub mode: SyncMode,\n" ++
        "    /| Maximum retry attempts on transient I/O failure.\n" ++
        "    pub retry_limit: u32,\n" ++
        "}\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n" ++
        "/| Converts `budget_ms` into a non-zero `Duration` window.\n" ++
        "fn compute_budget(budget_ms: u64, /): Duration {\n" ++
        "    return Duration.from_millis(if budget_ms == 0_u64 => 1_u64 else budget_ms);\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| Returns the default dry-run configuration.\n" ++
        "@no_alloc @no_panic\n" ++
        "pub fn default_sync_config(): SyncConfig {\n" ++
        "    return SyncConfig { mode: .DryRun, retry_limit: 2_u32 };\n" ++
        "}\n\n" ++
        "/| Returns the default timeout window.\n" ++
        "@no_alloc @no_panic\n" ++
        "pub fn default_budget(): Duration {\n" ++
        "    return compute_budget(50_u64);\n" ++
        "}\n\n" ++
        "/| Runs an end-to-end `STD-02` probe across streams, paths, files, clocks, env, and processes.\n" ++
        "pub fn run_std02_pipeline(cfg: SyncConfig, root_dir: Path, timeout_ms: u64, /): usize!IoError {\n" ++
        "    let started = Instant.now();\n" ++
        "    let deadline_win = compute_budget(timeout_ms);\n" ++
        "    var target_buf = PathBuf.from(root_dir);\n" ++
        "    if env.get_var(\"COREX_STAGE_SUBDIR\") is .Ok(sub_name) {\n" ++
        "        target_buf.push(sub_name.as_str());\n" ++
        "    }\n\n" ++
        "    var raw_scratch: [u8; 64];\n" ++
        "    var out_cursor = OutBuf.over_uninit(&out raw_scratch);\n" ++
        "    _ = out_cursor.append(b\"cx\");\n\n" ++
        "    var sink_storage: [u8; 128] = [0_u8; 128];\n" ++
        "    var slice_sink = SliceWriter.new(&mut sink_storage);\n" ++
        "    var writer_buf: [u8; 64];\n" ++
        "    var buf_writer = BufWriter.over_uninit(slice_sink.as_writer(), &out writer_buf);\n" ++
        "    buf_writer.write_all(out_cursor.filled()) catch |write_err| {\n" ++
        "        buf_writer.discard();\n" ++
        "        return .Err(write_err);\n" ++
        "    };\n" ++
        "    buf_writer.close()?;\n" ++
        "    let stage_bytes = slice_sink.written().len();\n\n" ++
        "    if cfg.mode == .DryRun {\n" ++
        "        return .Ok(stage_bytes +| (started.elapsed().saturating_add(deadline_win).as_millis() as% usize));\n" ++
        "    }\n\n" ++
        "    let root_handle: Dir = root_dir.open_dir()?;\n" ++
        "    root_handle.close();\n\n" ++
        "    var file_handle: File = target_buf.open()?;\n" ++
        "    var read_backing: [u8; 64] = [0_u8; 64];\n" ++
        "    var buf_reader = BufReader.over_slice(file_handle.as_reader(), &mut read_backing);\n" ++
        "    let peeked_len = (buf_reader.peek(1_usize) catch |read_err| {\n" ++
        "        file_handle.close();\n" ++
        "        return .Err(read_err);\n" ++
        "    }).len();\n" ++
        "    file_handle.close();\n\n" ++
        "    if cfg.retry_limit > 0_u32 {\n" ++
        "        _ = Command.new(\"corex-worker\").stdout(Stdio.piped()).stderr(Stdio.null()).status()?;\n" ++
        "    }\n\n" ++
        "    return .Ok(stage_bytes +| peeked_len +| (deadline_win.as_nanos() as% usize));\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/app.cx", app_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const app_path = try std.fmt.allocPrint(allocator, "{s}/src/app.cx", .{ws_dir});
    defer allocator.free(app_path);
    const app_uri = try resolvePathToFileUri(allocator, io, app_path);
    defer allocator.free(app_uri);

    const std02_paths = [_][]const u8{
        "stdlib/cx/io.cx",
        "stdlib/cx/path.cx",
        "stdlib/cx/fs.cx",
        "stdlib/cx/time.cx",
        "stdlib/cx/env.cx",
        "stdlib/cx/process.cx",
    };
    var std02_uris: [std02_paths.len][]u8 = undefined;
    var std02_sources: [std02_paths.len][]u8 = undefined;
    var loaded_std02: usize = 0;
    defer {
        var rel_i: usize = 0;
        while (rel_i < loaded_std02) : (rel_i += 1) {
            allocator.free(std02_uris[rel_i]);
            allocator.free(std02_sources[rel_i]);
        }
    }
    for (std02_paths, 0..) |mod_rel_path, mod_i| {
        std02_uris[mod_i] = try resolvePathToFileUri(allocator, io, mod_rel_path);
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(io, mod_rel_path, allocator, .limited(4 * 1024 * 1024));
        defer allocator.free(raw_bytes);
        var lf_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer lf_buf.deinit(allocator);
        try lf_buf.ensureTotalCapacity(allocator, raw_bytes.len);
        for (raw_bytes) |ch_byte| {
            if (ch_byte != '\r') lf_buf.appendAssumeCapacity(ch_byte);
        }
        std02_sources[mod_i] = try lf_buf.toOwnedSlice(allocator);
        loaded_std02 += 1;
    }

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initialize workspace (`core` + all 16 `stdlib/cx/*.cx` files + `src/app.cx`), `didOpen` all 6 `STD-02`
    // modules + `src/app.cx`, verify `semanticTokens/full` on all 7 files, and verify clean `0`-diagnostic `app.cx`:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_1, init_req);
    }
    try appendLspFrame(allocator, &turn_1, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    for (std02_uris, std02_sources) |mod_uri, mod_src| {
        try appendDidOpenFrame(allocator, &turn_1, mod_uri, 1, mod_src);
    }
    try appendDidOpenFrame(allocator, &turn_1, app_uri, 1, app_cx);

    // Request `semanticTokens/full` (`#10..#15` for the 6 `STD-02` modules, `#16` for `src/app.cx`) + `#17` pull diags:
    for (std02_uris, 0..) |mod_uri, mod_i| {
        const sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{ 10 + mod_i, mod_uri },
        );
        defer allocator.free(sem_req);
        try appendLspFrame(allocator, &turn_1, sem_req);
    }
    {
        const app_sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":16,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(app_sem_req);
        try appendLspFrame(allocator, &turn_1, app_sem_req);

        const app_diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":17,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(app_diag_req);
        try appendLspFrame(allocator, &turn_1, app_diag_req);
    }

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    for (out_1.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }

    // Confirm all `58` canonical `core/` and `stdlib/cx/` modules are mounted inside `session`:
    for (corex.query_db.STD_CORE_CANONICAL_MODULES) |std_rel_path| {
        const std_fid = try session.vfs.resolveOrCreatePath(io, std_rel_path, .std_core);
        try std.testing.expect(session.mounted_file_set.contains(std_fid.asInt()));
    }

    // Verify `semanticTokens/full` across all 6 `STD-02` modules + `src/app.cx` and clean `src/app.cx` diagnostics:
    for (std02_sources, 0..) |mod_src, mod_i| {
        var id_frag_buf: [24]u8 = undefined;
        const id_frag = try std.fmt.bufPrint(&id_frag_buf, "\"id\":{d}", .{10 + mod_i});
        const sem_frame = findFrameByIdFragment(out_1.frames, id_frag).?;
        const sem_tokens = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
        defer allocator.free(sem_tokens);
        try PosHelper.verifyModuleSemanticTokens(sem_tokens, mod_src);
    }
    const app_sem_v1_frame = findFrameByIdFragment(out_1.frames, "\"id\":16").?;
    const app_v1_res_id = try allocator.dupe(u8, extractResultIdSlice(app_sem_v1_frame).?);
    defer allocator.free(app_v1_res_id);
    {
        const app_sem_tokens = try extractJsonU32Array(allocator, app_sem_v1_frame, "\"data\":[");
        defer allocator.free(app_sem_tokens);
        try PosHelper.verifyModuleSemanticTokens(app_sem_tokens, app_cx);
    }
    const app_diag_v1 = findFrameByIdFragment(out_1.frames, "\"id\":17").?;
    try std.testing.expect(std.mem.indexOf(u8, app_diag_v1, "\"items\":[]") != null);

    // [2] Verify `hover`, cross-module `definition` into `stdlib/cx/{io,path,fs,time,env,process}.cx`,
    // `references`, and `prepareRename` + `rename` (`F2`) across local, param, field, variant, and fn:
    const over_uninit_pos = PosHelper.locateOffset(app_cx, "OutBuf.over_uninit(", "OutBuf.".len + 2);
    const buf_writer_ty_pos = PosHelper.locateOffset(app_cx, "BufWriter.over_uninit(", 2);
    const path_buf_ty_pos = PosHelper.locateOffset(app_cx, "PathBuf.from(", 2);
    const file_open_pos = PosHelper.locateOffset(app_cx, "target_buf.open()", "target_buf.".len + 1);
    const instant_now_pos = PosHelper.locateOffset(app_cx, "Instant.now()", "Instant.".len + 1);
    const env_get_var_pos = PosHelper.locateOffset(app_cx, "env.get_var(", "env.".len + 2);
    const command_new_pos = PosHelper.locateOffset(app_cx, "Command.new(", "Command.".len + 1);

    const local_ren_pos = PosHelper.locateOffset(app_cx, "let stage_bytes = ", "let ".len + 2);
    const param_ren_pos = PosHelper.locateOffset(app_cx, "fn compute_budget(budget_ms: u64", "fn compute_budget(".len + 2);
    const field_ren_pos = PosHelper.locateOffset(app_cx, "pub retry_limit: u32", "pub ".len + 2);
    const variant_ren_pos = PosHelper.locateOffset(app_cx, "    DryRun,\n", "    ".len + 2);
    const fn_ren_pos = PosHelper.locateOffset(app_cx, "fn compute_budget(", "fn ".len + 2);

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);

    const hover_positions = [_]PosHelper.LineChar{
        over_uninit_pos,
        buf_writer_ty_pos,
        path_buf_ty_pos,
        file_open_pos,
        instant_now_pos,
        env_get_var_pos,
        command_new_pos,
    };
    for (hover_positions, 0..) |h_pos, h_i| {
        const req_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 20 + h_i, app_uri, h_pos.line, h_pos.character },
        );
        defer allocator.free(req_json);
        try appendLspFrame(allocator, &turn_2, req_json);
    }

    const def_positions = [_]PosHelper.LineChar{
        over_uninit_pos,
        path_buf_ty_pos,
        file_open_pos,
        instant_now_pos,
        env_get_var_pos,
        command_new_pos,
    };
    for (def_positions, 0..) |d_pos, d_i| {
        const req_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 30 + d_i, app_uri, d_pos.line, d_pos.character },
        );
        defer allocator.free(req_json);
        try appendLspFrame(allocator, &turn_2, req_json);
    }

    const rename_specs = [_]struct {
        pos: PosHelper.LineChar,
        placeholder: []const u8,
        new_name: []const u8,
    }{
        .{ .pos = local_ren_pos, .placeholder = "stage_bytes", .new_name = "staged_len" },
        .{ .pos = param_ren_pos, .placeholder = "budget_ms", .new_name = "limit_ms" },
        .{ .pos = field_ren_pos, .placeholder = "retry_limit", .new_name = "max_retries" },
        .{ .pos = variant_ren_pos, .placeholder = "DryRun", .new_name = "PreviewOnly" },
        .{ .pos = fn_ren_pos, .placeholder = "compute_budget", .new_name = "derive_budget" },
    };
    for (rename_specs, 0..) |r_spec, r_i| {
        const refs_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ 40 + r_i, app_uri, r_spec.pos.line, r_spec.pos.character },
        );
        defer allocator.free(refs_json);
        try appendLspFrame(allocator, &turn_2, refs_json);

        const prep_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 50 + r_i, app_uri, r_spec.pos.line, r_spec.pos.character },
        );
        defer allocator.free(prep_json);
        try appendLspFrame(allocator, &turn_2, prep_json);

        const ren_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"{s}\"}}}}",
            .{ 60 + r_i, app_uri, r_spec.pos.line, r_spec.pos.character, r_spec.new_name },
        );
        defer allocator.free(ren_json);
        try appendLspFrame(allocator, &turn_2, ren_json);
    }

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    for (out_2.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        try std.testing.expect(std.mem.indexOf(u8, frame, "\"error\":") == null);
    }

    // Assert `hover` signatures, `/|` docstrings, and `DR-17` capability/contract footers:
    const h_over_uninit = findFrameByIdFragment(out_2.frames, "\"id\":20").?;
    try std.testing.expect(std.mem.indexOf(u8, h_over_uninit, "fn over_uninit") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_over_uninit, "memset") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_over_uninit, "✓") == null);
    try std.testing.expect(std.mem.indexOf(u8, h_over_uninit, "**stack:**") != null);

    const h_buf_writer = findFrameByIdFragment(out_2.frames, "\"id\":21").?;
    try std.testing.expect(std.mem.indexOf(u8, h_buf_writer, "@linear pub struct BufWriter") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_buf_writer, "buffered writer") != null);

    const h_path_buf = findFrameByIdFragment(out_2.frames, "\"id\":22").?;
    try std.testing.expect(std.mem.indexOf(u8, h_path_buf, "pub struct PathBuf") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_path_buf, "SSO") != null);

    const h_file_open = findFrameByIdFragment(out_2.frames, "\"id\":23").?;
    try std.testing.expect(std.mem.indexOf(u8, h_file_open, "fn open") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_file_open, "read-only mode") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_file_open, "**caps:**") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_file_open, "fs") != null);

    const h_instant_now = findFrameByIdFragment(out_2.frames, "\"id\":24").?;
    try std.testing.expect(std.mem.indexOf(u8, h_instant_now, "fn now(): Instant") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_instant_now, "monotonic clock") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_instant_now, "✓") == null);
    try std.testing.expect(std.mem.indexOf(u8, h_instant_now, "clock") != null);

    const h_env_get_var = findFrameByIdFragment(out_2.frames, "\"id\":25").?;
    try std.testing.expect(std.mem.indexOf(u8, h_env_get_var, "fn get_var") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_env_get_var, "environment variable") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_env_get_var, "env") != null);

    const h_cmd_new = findFrameByIdFragment(out_2.frames, "\"id\":26").?;
    try std.testing.expect(std.mem.indexOf(u8, h_cmd_new, "fn new") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_cmd_new, "InvalidScriptExtension") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_cmd_new, "**stack:**") != null);

    // Assert `definition` jumps from `src/app.cx` directly into all 6 `stdlib/cx/{io,path,fs,time,env,process}.cx` URIs:
    for (std02_uris, 0..) |expected_uri, d_i| {
        var id_buf: [24]u8 = undefined;
        const id_frag = try std.fmt.bufPrint(&id_buf, "\"id\":{d}", .{30 + d_i});
        const def_frame = findFrameByIdFragment(out_2.frames, id_frag).?;
        try std.testing.expect(std.mem.indexOf(u8, def_frame, expected_uri) != null);
    }

    // Assert `references`, `prepareRename`, and `rename` across all 5 symbol kinds (`4` on `budget_ms` including `/|` doc):
    for (rename_specs, 0..) |r_spec, r_i| {
        const expected_hit_count: usize = if (std.mem.eql(u8, r_spec.placeholder, "budget_ms")) 4 else 3;
        var ref_id_buf: [24]u8 = undefined;
        const ref_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&ref_id_buf, "\"id\":{d}", .{40 + r_i}),
        ).?;
        try std.testing.expectEqual(expected_hit_count, PosHelper.countOccurrences(ref_frame, app_uri));

        var prep_id_buf: [24]u8 = undefined;
        const prep_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&prep_id_buf, "\"id\":{d}", .{50 + r_i}),
        ).?;
        var ph_buf: [64]u8 = undefined;
        const ph_needle = try std.fmt.bufPrint(&ph_buf, "\"placeholder\":\"{s}\"", .{r_spec.placeholder});
        try std.testing.expect(std.mem.indexOf(u8, prep_frame, ph_needle) != null);

        var ren_id_buf: [24]u8 = undefined;
        const ren_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&ren_id_buf, "\"id\":{d}", .{60 + r_i}),
        ).?;
        var new_text_buf: [64]u8 = undefined;
        const new_text_needle = try std.fmt.bufPrint(&new_text_buf, "\"newText\":\"{s}\"", .{r_spec.new_name});
        try std.testing.expectEqual(expected_hit_count, PosHelper.countOccurrences(ren_frame, new_text_needle));
    }

    // [3] Incremental ranged `textDocument/didChange` break-and-restore resilience (mid-signature & mid-body):
    const sig_del_needle = ": u64";
    const sig_del_byte = std.mem.indexOf(u8, app_cx, "fn compute_budget(budget_ms: u64").? +
        "fn compute_budget(budget_ms".len;
    const sig_del_start = PosHelper.byteOffsetToLineChar(app_cx, sig_del_byte);
    const sig_del_end = PosHelper.byteOffsetToLineChar(app_cx, sig_del_byte + sig_del_needle.len);

    const body_del_needle = "slice_sink.written().len()";
    const body_del_byte = std.mem.indexOf(u8, app_cx, body_del_needle).?;
    const body_del_start = PosHelper.byteOffsetToLineChar(app_cx, body_del_byte);
    const body_del_end = PosHelper.byteOffsetToLineChar(app_cx, body_del_byte + body_del_needle.len);

    var turn_3: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_3.deinit(allocator);

    // `v2`: Ranged deletion mid-signature (`fn compute_budget(budget_ms, /)`) + live queries:
    const break_sig_frames = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{ app_uri, sig_del_start.line, sig_del_start.character, sig_del_end.line, sig_del_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":70,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":71,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
            .{ app_uri, app_v1_res_id },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":72,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, file_open_pos.line, file_open_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":73,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, file_open_pos.line, file_open_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":74,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, local_ren_pos.line, local_ren_pos.character },
        ),
        // `v3`: Restore mid-signature `: u64` -> `0` diagnostics:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":3}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{
                app_uri,
                sig_del_start.line,
                sig_del_start.character,
                sig_del_start.line,
                sig_del_start.character,
                sig_del_needle,
            },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":75,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":76,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
    };
    defer for (break_sig_frames) |owned_f| allocator.free(owned_f);
    for (break_sig_frames) |f_json| try appendLspFrame(allocator, &turn_3, f_json);

    var out_3 = try executeSessionTranscript(allocator, &session, turn_3.items);
    defer out_3.deinit(allocator);
    for (out_3.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":70").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":71").?, "\"result\":{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":72").?, "fn open") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":73").?, std02_uris[2]) != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":74").?, "\"placeholder\":\"stage_bytes\"") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":75").?, "\"items\":[]") != null);

    const app_v3_res_id = try allocator.dupe(
        u8,
        extractResultIdSlice(findFrameByIdFragment(out_3.frames, "\"id\":76").?).?,
    );
    defer allocator.free(app_v3_res_id);

    // `v4`: Ranged deletion mid-body (`let stage_bytes: usize = ;`) + live queries + `v5` restore + shutdown:
    var turn_4: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_4.deinit(allocator);
    const break_body_frames = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":4}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{ app_uri, body_del_start.line, body_del_start.character, body_del_end.line, body_del_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":80,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":81,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
            .{ app_uri, app_v3_res_id },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":82,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, instant_now_pos.line, instant_now_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":83,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, command_new_pos.line, command_new_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":84,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, fn_ren_pos.line, fn_ren_pos.character },
        ),
        // `v5`: Restore mid-body `slice_sink.written().len()` -> `0` diagnostics:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":5}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{
                app_uri,
                body_del_start.line,
                body_del_start.character,
                body_del_start.line,
                body_del_start.character,
                body_del_needle,
            },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":85,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
    };
    defer for (break_body_frames) |owned_f| allocator.free(owned_f);
    for (break_body_frames) |f_json| try appendLspFrame(allocator, &turn_4, f_json);
    try appendLspFrame(allocator, &turn_4, "{\"jsonrpc\":\"2.0\",\"id\":86,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_4, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_4 = try executeSessionTranscript(allocator, &session, turn_4.items);
    defer out_4.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_4.exit_code);
    for (out_4.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":80").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":81").?, "\"result\":{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":82").?, "fn now(): Instant") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":83").?, std02_uris[5]) != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":84").?, "\"placeholder\":\"compute_budget\"") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":85").?, "\"items\":[]") != null);
}

test "test_lsp_iss007_to_iss009_module_namespaces_literal_prefixes_and_lint_slugs" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "lsp_iss007_009");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const core_sys_win_src =
        "pub struct Win32FindDataW {\n" ++
        "    pub file_attr: u32,\n" ++
        "}\n";
    const core_sys_src = "pub use ./sys/windows;\n";
    const core_root_src = "pub use ./sys;\n";
    const std_str_src =
        "pub struct String {\n" ++
        "    pub len_bytes: usize,\n" ++
        "    pub cap_bytes: usize,\n" ++
        "}\n";
    const std_lib_initial_src = "pub use ./str;\n";

    try writeWorkspaceFile(allocator, io, ws_dir, "core/sys/windows.cx", core_sys_win_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "core/sys.cx", core_sys_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "core/lib.cx", core_root_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/str.cx", std_str_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/lib.cx", std_lib_initial_src);

    const core_root_path = try std.fmt.allocPrint(allocator, "{s}/core/lib.cx", .{ws_dir});
    defer allocator.free(core_root_path);
    const core_root_uri = try resolvePathToFileUri(allocator, io, core_root_path);
    defer allocator.free(core_root_uri);
    const ws_uri = core_root_uri[0 .. core_root_uri.len - "/core/lib.cx".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initialize session BEFORE `stdlib/cx/async.cx` and `stdlib/cx/fs.cx` exist on disk:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll(
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":",
        );
        try writeEscapedJsonString(&init_buf.writer, ws_uri);
        try init_buf.writer.writeAll(
            ",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
        );
        try appendLspFrame(allocator, &turn_1, init_buf.written());
    }
    try appendDidOpenFrame(allocator, &turn_1, core_root_uri, 1, core_root_src);

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);

    // [2] Create `stdlib/cx/async.cx`, update unopened `stdlib/cx/lib.cx`, and open new `stdlib/cx/fs.cx`:
    const std_async_src =
        "pub struct TaskScope {\n" ++
        "    pub id: u32,\n" ++
        "}\n";
    const std_fs_sub_src =
        "pub fn inner_flag(): u32 {\n" ++
        "    return 1_u32;\n" ++
        "}\n";
    const std_fs_src =
        "/# Virtual FS Test Module\n" ++
        "/#\n" ++
        "/# Verifies module namespaces, literal prefixes, and lint selector tokens.\n" ++
        "\n" ++
        "use core/sys;\n" ++
        "use ./async.TaskScope;\n" ++
        "use ./fs/sub_dir;\n" ++
        "use ./str.String;\n" ++
        "\n" ++
        "@expect(unused-pkg-visibility, W0203, reason: \"test slug\")\n" ++
        "pub(pkg) fn inspect_fs(s: &String, scope: TaskScope, info: sys.windows.Win32FindDataW): str {\n" ++
        "    let raw_m = r#\"\n" ++
        "        alpha \"q\"\n" ++
        "        \"#;\n" ++
        "    let byte_m = b\"\n" ++
        "        beta\n" ++
        "        \";\n" ++
        "    let fmt_v = f\"len={s.len_bytes}+{info.file_attr}\";\n" ++
        "    _ = (scope, raw_m, byte_m, fmt_v, sub_dir.inner_flag());\n" ++
        "    return \"ok\";\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/async.cx", std_async_src);
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/fs/sub_dir.cx", std_fs_sub_src);
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "stdlib/cx/lib.cx",
        "pub use ./async;\npub use ./fs;\npub use ./str;\n",
    );
    try writeWorkspaceFile(allocator, io, ws_dir, "stdlib/cx/fs.cx", std_fs_src);

    const fs_path = try std.fmt.allocPrint(allocator, "{s}/stdlib/cx/fs.cx", .{ws_dir});
    defer allocator.free(fs_path);
    const fs_uri = try resolvePathToFileUri(allocator, io, fs_path);
    defer allocator.free(fs_uri);

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);
    try appendDidOpenFrame(allocator, &turn_2, fs_uri, 1, std_fs_src);

    const query_frames = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{fs_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{fs_uri},
        ),
        // Hover on `str` in `use ./str.String;` (line 7, col 7):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":7,\"character\":7}}}}}}",
            .{fs_uri},
        ),
        // Hover on `async` in `use ./async.TaskScope;` (line 5, col 7):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":5,\"character\":7}}}}}}",
            .{fs_uri},
        ),
        // Hover on `unused-pkg-visibility` in `@expect(…)` (line 9, col 16):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":9,\"character\":16}}}}}}",
            .{fs_uri},
        ),
        // Hover on `W0203` in `@expect(…)` (line 9, col 32):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":9,\"character\":32}}}}}}",
            .{fs_uri},
        ),
    };
    defer for (query_frames) |owned_q| allocator.free(owned_q);
    for (query_frames) |q_json| try appendLspFrame(allocator, &turn_2, q_json);
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_2.exit_code);

    // [3] Zero diagnostics on newly created `stdlib/cx/fs.cx` without restarting `LspSession`:
    const diag_frame_2 = findFrameByIdFragment(out_2.frames, "\"id\":2").?;
    if (std.mem.indexOf(u8, diag_frame_2, "\"items\":[]") == null) {
        std.debug.print("\n[ISS-007 diag]: {s}\n", .{diag_frame_2});
    }
    try std.testing.expect(
        std.mem.indexOf(u8, diag_frame_2, "\"items\":[]") != null,
    );

    // [4] Verify semantic tokens for modules (`0`), unified lint slugs (`9` + `attribute`), & literal prefixes (`18`):
    const sem_data = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(out_2.frames, "\"id\":3").?,
        "\"data\":[",
    );
    defer allocator.free(sem_data);

    const ExpectedTok = struct { line: u32, col: u32, len: u32, tok_type: u32, req_mod: u32 = 0 };
    const expected_tokens = [_]ExpectedTok{
        .{ .line = 4, .col = 4, .len = 4, .tok_type = 0 }, // `core` in `use core/sys;`
        .{ .line = 4, .col = 9, .len = 3, .tok_type = 0 }, // leaf `sys` in `use core/sys;`
        .{ .line = 5, .col = 6, .len = 5, .tok_type = 0 }, // `async` module in `use ./async.TaskScope;`
        .{ .line = 6, .col = 6, .len = 2, .tok_type = 0 }, // `fs` dir segment in `use ./fs/sub_dir;`
        .{ .line = 6, .col = 9, .len = 7, .tok_type = 0 }, // `sub_dir` in `use ./fs/sub_dir;`
        .{ .line = 7, .col = 6, .len = 3, .tok_type = 0 }, // `str` module in `use ./str.String;`
        .{ .line = 9, .col = 8, .len = 21, .tok_type = 9, .req_mod = 1 << 13 }, // `unused-pkg-visibility`
        .{ .line = 9, .col = 31, .len = 5, .tok_type = 9, .req_mod = 1 << 13 }, // `W0203`
        .{ .line = 10, .col = 59, .len = 3, .tok_type = 0 }, // `sys` in `sys.windows.Win32FindDataW`
        .{ .line = 10, .col = 63, .len = 7, .tok_type = 0 }, // `windows` in `sys.windows.Win32FindDataW`
        .{ .line = 10, .col = 88, .len = 3, .tok_type = 1 }, // primitive `str` return type
        .{ .line = 18, .col = 38, .len = 7, .tok_type = 0 }, // `sub_dir` in `sub_dir.inner_flag()`
    };
    var matched_mask: u32 = 0;
    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var t_idx: usize = 0;
    while (t_idx + 5 <= sem_data.len) : (t_idx += 5) {
        if (sem_data[t_idx] > 0) {
            cur_line += sem_data[t_idx];
            cur_col = sem_data[t_idx + 1];
        } else {
            cur_col += sem_data[t_idx + 1];
        }
        const tok_len = sem_data[t_idx + 2];
        const tok_type = sem_data[t_idx + 3];
        const tok_mods = sem_data[t_idx + 4];
        for (expected_tokens, 0..) |exp_item, exp_i| {
            if (cur_line == exp_item.line and cur_col == exp_item.col) {
                try std.testing.expectEqual(exp_item.len, tok_len);
                try std.testing.expectEqual(exp_item.tok_type, tok_type);
                try std.testing.expect((tok_mods & exp_item.req_mod) == exp_item.req_mod);
                matched_mask |= (@as(u32, 1) << @intCast(exp_i));
            }
        }
    }
    try std.testing.expectEqual((@as(u32, 1) << expected_tokens.len) - 1, matched_mask);

    // [5] Hover on `str` / `async` in `use` resolves modules with `use …` headers; lint selectors use theme CSS variable:
    const str_hover = findFrameByIdFragment(out_2.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, str_hover, "use ./str") != null);
    try std.testing.expect(std.mem.indexOf(u8, str_hover, "mod ") == null);
    const async_hover = findFrameByIdFragment(out_2.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, async_hover, "use ./async") != null);
    try std.testing.expect(std.mem.indexOf(u8, async_hover, "mod ") == null);

    const slug_hover = findFrameByIdFragment(out_2.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, slug_hover, "`W0406`") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover, "`unused-pkg-visibility`") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover, "<sub>") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover, "autofix (`--fix`)</sub>") != null);
    try std.testing.expect(std.mem.indexOf(u8, slug_hover, "```corex") == null);

    const code_hover = findFrameByIdFragment(out_2.frames, "\"id\":7").?;
    try std.testing.expect(std.mem.indexOf(u8, code_hover, "`W0203`") != null);
    try std.testing.expect(std.mem.indexOf(u8, code_hover, "`single-char-ident`") != null);
}

test "test_lsp_live_lockfile_upgrade_and_dep_prune_via_watched_files" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const base_dir = try createTempWorkspaceDir(allocator, io, "lsp_lock_upgrade");
    defer {
        std.Io.Dir.cwd().deleteTree(io, base_dir) catch {};
        allocator.free(base_dir);
    }

    const corex_home = try std.fmt.allocPrint(allocator, "{s}/corex_home", .{base_dir});
    defer allocator.free(corex_home);
    const ws_dir = try std.fmt.allocPrint(allocator, "{s}/app_ws", .{base_dir});
    defer allocator.free(ws_dir);

    // Seed immutable `.cxtree` packages `net-util@1.0.0` and `net-util@1.1.0` in `PkgCache`:
    var cache = try corex.pkg_cache.PkgCache.init(
        allocator,
        corex_home,
        corex.pkg_cache.DEFAULT_MAX_LRU_ENTRIES,
        corex.pkg_cache.DEFAULT_MAX_LRU_BYTES,
    );
    defer cache.deinit();
    try cache.ensureLayoutDirs(io);

    const publishTreeHelper = struct {
        /// Publishes a single-file `src/lib.cx` `.cxtree` package and returns its hex digest.
        fn run(
            alloc: std.mem.Allocator,
            io_ctx: std.Io,
            pkg_c: *corex.pkg_cache.PkgCache,
            root_src: []const u8,
        ) ![64]u8 {
            var blob_b3: [32]u8 = undefined;
            std.crypto.hash.Blake3.hash(root_src, &blob_b3, .{});
            try pkg_c.publishBlob(io_ctx, root_src, blob_b3, null, corex.Span.init(.none, 0, 0));
            const entries = [_]corex.pkg_cache.CxTreeInputEntry{
                .{
                    .rel_path = "src/lib.cx",
                    .file_mode = 0x01,
                    .file_size = root_src.len,
                    .file_blake3 = blob_b3,
                },
            };
            const built = try corex.pkg_cache.buildCxTreeBytes(
                alloc,
                "net-util",
                &entries,
                null,
                corex.Span.init(.none, 0, 0),
            );
            defer alloc.free(built.bytes);
            try pkg_c.publishCxTree(
                io_ctx,
                built.bytes,
                built.tree_blake3,
                null,
                corex.Span.init(.none, 0, 0),
            );
            return std.fmt.bytesToHex(built.tree_blake3, .lower);
        }
    }.run;

    const tree_1_0_hex = try publishTreeHelper(
        allocator,
        io,
        &cache,
        "pub fn v1_only(): i32 => 1_i32;\n",
    );
    const tree_1_1_hex = try publishTreeHelper(
        allocator,
        io,
        &cache,
        "pub fn v1_only(): i32 => 1_i32;\npub fn v2_added(): i32 => 42_i32;\n",
    );

    const app_toml_with_dep =
        "[package]\nname = \"lock-app\"\nversion = \"0.1.0\"\n" ++
        "[dependencies]\nnet-util = \"^1.0.0\"\n";
    const main_cx_src =
        "use net_util;\n" ++
        "pub fn run_check(): i32 =>\n" ++
        "    net_util.v2_added();\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "corex.toml", app_toml_with_dep);
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx_src);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const lock_path = try std.fmt.allocPrint(allocator, "{s}/corex.lock", .{ws_dir});
    defer allocator.free(lock_path);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);

    var manifest_b3_hex: [64]u8 = undefined;
    {
        var interner = try corex.StringInterner.init(allocator);
        defer interner.deinit();
        var vfs = corex.VfsSourceMap.init(allocator, &interner);
        defer vfs.deinit(io);
        var sink = corex.DiagnosticSink.init(allocator);
        defer sink.deinit();
        const cfg_env = corex.symbol_resolver.CfgEnv.fromTargetSpec(corex.codegen_abi.TargetSpec.host(), true);
        const tfid = try vfs.resolveOrCreatePath(io, toml_path, .root);
        var bundle = try corex.pkg_manifest.loadWorkspaceManifestBundle(
            io,
            allocator,
            &interner,
            toml_path,
            tfid,
            &cfg_env,
            &sink,
        );
        defer bundle.deinit();
        manifest_b3_hex = std.fmt.bytesToHex(bundle.root_manifest_blake3, .lower);
    }

    const zero_hex: [64]u8 = @splat('0');
    const lock_v1_0 = try std.fmt.allocPrint(
        allocator,
        "version = 1\nroot_manifest_blake3 = \"b3:{s}\"\n\n" ++
            "[[package]]\nname = \"net-util\"\nversion = \"1.0.0\"\n" ++
            "source = \"registry+https://index.corex-lang.org/\"\n" ++
            "checksum = \"b3:{s}\"\ntree_hash = \"b3:{s}\"\n" ++
            "max_caps = []\ncxi_blake3 = \"b3:{s}\"\nfeatures = []\ndependencies = []\n",
        .{ &manifest_b3_hex, &tree_1_0_hex, &tree_1_0_hex, &zero_hex },
    );
    defer allocator.free(lock_v1_0);
    try writeWorkspaceFile(allocator, io, ws_dir, "corex.lock", lock_v1_0);

    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const lock_uri = try resolvePathToFileUri(allocator, io, lock_path);
    defer allocator.free(lock_uri);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);
    const ws_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("COREX_HOME", corex_home);

    var session = try lsp_server.LspSession.init(allocator, io, &env_map, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initial `net-util@1.0.0` lacks `v2_added` -> open `src/main.cx` reports `E0403`:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, ws_uri);
        try init_buf.writer.writeAll(
            ",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]}," ++
                "\"textDocument\":{\"diagnostic\":{}}}}}",
        );
        try appendLspFrame(allocator, &turn_1, init_buf.written());
    }
    try appendDidOpenFrame(allocator, &turn_1, main_uri, 1, main_cx_src);
    const diag_req_1 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_1);
    try appendLspFrame(allocator, &turn_1, diag_req_1);

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    const diag_1 = findFrameByIdFragment(out_1.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_1, "E0403") != null);

    // [2] Upgrade ONLY `corex.lock` to `net-util@1.1.0` (`corex.toml` BLAKE3 unchanged!) and notify `didChangeWatchedFiles`:
    const lock_v1_1 = try std.fmt.allocPrint(
        allocator,
        "version = 1\nroot_manifest_blake3 = \"b3:{s}\"\n\n" ++
            "[[package]]\nname = \"net-util\"\nversion = \"1.1.0\"\n" ++
            "source = \"registry+https://index.corex-lang.org/\"\n" ++
            "checksum = \"b3:{s}\"\ntree_hash = \"b3:{s}\"\n" ++
            "max_caps = []\ncxi_blake3 = \"b3:{s}\"\nfeatures = []\ndependencies = []\n",
        .{ &manifest_b3_hex, &tree_1_1_hex, &tree_1_1_hex, &zero_hex },
    );
    defer allocator.free(lock_v1_1);
    try writeWorkspaceFile(allocator, io, ws_dir, "corex.lock", lock_v1_1);

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);
    const watch_lock_ev = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWatchedFiles\"," ++
            "\"params\":{{\"changes\":[{{\"uri\":\"{s}\",\"type\":2}}]}}}}",
        .{lock_uri},
    );
    defer allocator.free(watch_lock_ev);
    const diag_req_2 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_2);
    const hover_req_2 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":2,\"character\":15}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_req_2);
    try appendLspFrame(allocator, &turn_2, watch_lock_ev);
    try appendLspFrame(allocator, &turn_2, diag_req_2);
    try appendLspFrame(allocator, &turn_2, hover_req_2);

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    const diag_2 = findFrameByIdFragment(out_2.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_2, "\"items\":[]") != null);
    const hover_2 = findFrameByIdFragment(out_2.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_2, "v2_added") != null);

    // [3] Remove `net-util` from `corex.toml` (`corex remove`) -> stale binding is pruned and `E0403` returns live:
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lock-app\"\nversion = \"0.1.0\"\n",
    );
    std.Io.Dir.cwd().deleteFile(io, lock_path) catch {};

    var turn_3: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_3.deinit(allocator);
    const watch_remove_ev = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWatchedFiles\",\"params\":{{\"changes\":[" ++
            "{{\"uri\":\"{s}\",\"type\":2}},{{\"uri\":\"{s}\",\"type\":3}}]}}}}",
        .{ toml_uri, lock_uri },
    );
    defer allocator.free(watch_remove_ev);
    const diag_req_3 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_3);
    try appendLspFrame(allocator, &turn_3, watch_remove_ev);
    try appendLspFrame(allocator, &turn_3, diag_req_3);
    try appendLspFrame(allocator, &turn_3, "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_3, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_3 = try executeSessionTranscript(allocator, &session, turn_3.items);
    defer out_3.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_3.exit_code);
    const diag_3 = findFrameByIdFragment(out_3.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_3, "E0403") != null);
}

test "test_lsp_early_cutoff_unused_span_generic_hovers_cfg_sig_and_self_tokens" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "dogfood_regressions");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const src_v1 =
        "const XYZ = \"\n" ++
        "    Hello, world!\n" ++
        "    \";\n\n" ++
        "pub enum TestErr {\n" ++
        "    Bad,\n" ++
        "}\n\n" ++
        "pub struct BoxedVal {\n" ++
        "    pub val: i32,\n" ++
        "}\n\n" ++
        "impl BoxedVal {\n" ++
        "    pub fn take(own self): i32 {\n" ++
        "        return self.val;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "pub fn create[P: str | i32](path: P, /): P {\n" ++
        "    return path;\n" ++
        "}\n\n" ++
        "@cfg(target.os == \"wasi\")\n" ++
        "fn os_unlink_beneath(dir_bits: isize, rel_bytes: &[u8], /): unit!TestErr {\n" ++
        "    return .Ok(());\n" ++
        "}\n\n" ++
        "pub fn main() {}\n";

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"dogfood-regressions\"\nversion = \"0.1.0\"\n",
    );
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", src_v1);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);
    const root_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, root_uri);
        try init_buf.writer.writeAll(",\"capabilities\":{\"textDocument\":{\"diagnostic\":{}}}}}");
        try appendLspFrame(allocator, &turn_1, init_buf.written());
    }
    try appendLspFrame(
        allocator,
        &turn_1,
        "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}",
    );
    try appendDidOpenFrame(allocator, &turn_1, main_uri, 1, src_v1);
    const diag_req_1 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_1);
    try appendLspFrame(allocator, &turn_1, diag_req_1);

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    const diag_1 = findFrameByIdFragment(out_1.frames, "\"id\":2").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            diag_1,
            "\"range\":{\"start\":{\"line\":0,\"character\":6},\"end\":{\"line\":0,\"character\":9}}",
        ) != null,
    );

    // [1] Insert `\n\n` at `(0, 0)` (pressing Enter twice above `const XYZ`) -> `W0402` stays on `XYZ` (`2:6..2:9`):
    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);
    const enter_twice_msg = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}},\"contentChanges\":[{{" ++
            "\"range\":{{\"start\":{{\"line\":0,\"character\":0}}," ++
            "\"end\":{{\"line\":0,\"character\":0}}}},\"text\":\"\\n\\n\"}}]}}}}",
        .{main_uri},
    );
    defer allocator.free(enter_twice_msg);
    const diag_req_2 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_2);

    // Hover `create` (line 20, col 8), left `P` (line 20, col 14), right `P` in `(path: P, /)` (line 20, col 34),
    // and `@cfg`-inactive `os_unlink_beneath` (line 25, col 5):
    const hover_create = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":20,\"character\":8}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_create);
    const hover_left_p = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":20,\"character\":14}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_left_p);
    const hover_right_p = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":20,\"character\":34}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_right_p);
    const def_right_p = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/definition\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":20,\"character\":34}}}}}}",
        .{main_uri},
    );
    defer allocator.free(def_right_p);
    const hover_cfg_fn = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":25,\"character\":5}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_cfg_fn);
    const sem_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(sem_req);

    try appendLspFrame(allocator, &turn_2, enter_twice_msg);
    try appendLspFrame(allocator, &turn_2, diag_req_2);
    try appendLspFrame(allocator, &turn_2, hover_create);
    try appendLspFrame(allocator, &turn_2, hover_left_p);
    try appendLspFrame(allocator, &turn_2, hover_right_p);
    try appendLspFrame(allocator, &turn_2, def_right_p);
    try appendLspFrame(allocator, &turn_2, hover_cfg_fn);
    try appendLspFrame(allocator, &turn_2, sem_req);
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_2.exit_code);

    const diag_2 = findFrameByIdFragment(out_2.frames, "\"id\":3").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            diag_2,
            "\"range\":{\"start\":{\"line\":2,\"character\":6},\"end\":{\"line\":2,\"character\":9}}",
        ) != null,
    );

    // [2] Verify generic signature & `type P: str | i32` hover + go-to-definition on right `P`:
    const h_create = findFrameByIdFragment(out_2.frames, "\"id\":4").?;
    try std.testing.expect(
        std.mem.indexOf(u8, h_create, "pub fn create[P: str | i32](path: P, /): P") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, h_create, "✓") == null);
    try std.testing.expect(std.mem.indexOf(u8, h_create, "---\\n\\n<sub>**stack:** 0 B own") != null);

    const h_left_p = findFrameByIdFragment(out_2.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, h_left_p, "type P: str | i32") != null);

    const h_right_p = findFrameByIdFragment(out_2.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, h_right_p, "type P: str | i32") != null);

    const d_right_p = findFrameByIdFragment(out_2.frames, "\"id\":7").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            d_right_p,
            "\"range\":{\"start\":{\"line\":20,\"character\":14},\"end\":{\"line\":20,\"character\":15}}",
        ) != null,
    );

    // [3] Verify `@cfg`-inactive function hover omits `<error>` via CST fallback:
    const h_cfg = findFrameByIdFragment(out_2.frames, "\"id\":8").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            h_cfg,
            "fn os_unlink_beneath(dir_bits: isize, rel_bytes: &[u8], /): unit!TestErr",
        ) != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, h_cfg, "<error>") == null);

    // [4] Verify `self` in `(own self)` (line 15) and `self.val` (line 16) carries `SEM_TOK_PARAMETER` (`6`) + `SEM_MOD_DEFAULT_LIB` (`1 << 9`):
    const sem_frame = findFrameByIdFragment(out_2.frames, "\"id\":9").?;
    const sem_data = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
    defer allocator.free(sem_data);
    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var self_default_lib_hits: usize = 0;
    var i: usize = 0;
    while (i + 5 <= sem_data.len) : (i += 5) {
        if (sem_data[i] > 0) {
            cur_line += sem_data[i];
            cur_col = sem_data[i + 1];
        } else {
            cur_col += sem_data[i + 1];
        }
        if ((cur_line == 15 or cur_line == 16) and sem_data[i + 2] == 4 and sem_data[i + 3] == 6) {
            try std.testing.expect((sem_data[i + 4] & (@as(u32, 1) << 9)) != 0);
            self_default_lib_hits += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 2), self_default_lib_hits);
}

test "test_lsp_multiline_wide_hover_sig_disjoint_fmt_hunks_and_viewport_sem_range" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "wide_sig_and_surgical_fmt");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const messy_src =
        "pub fn top_dirty(a:i32,b:i32):i32 {\n" ++
        "    return a + b;\n" ++
        "}\n\n" ++
        "pub fn keep_clean_one(): i32 {\n" ++
        "    return 10;\n" ++
        "}\n\n" ++
        "pub fn keep_clean_two(): i32 {\n" ++
        "    return 20;\n" ++
        "}\n\n" ++
        "fn try_reactor_fs_submit(\n" ++
        "    kind: u8,\n" ++
        "    flags: u8,\n" ++
        "    fd_or_handle: i32,\n" ++
        "    offset_or_ns: u64,\n" ++
        "    buf_ptr: *mut u8,\n" ++
        "    buf_len: usize,\n" ++
        "    slot_index: u32,\n" ++
        "    /,\n" ++
        "): i64? {\n" ++
        "    _ = kind;\n" ++
        "    _ = flags;\n" ++
        "    _ = fd_or_handle;\n" ++
        "    _ = offset_or_ns;\n" ++
        "    _ = buf_ptr;\n" ++
        "    _ = buf_len;\n" ++
        "    _ = slot_index;\n" ++
        "    return .None;\n" ++
        "}\n\n" ++
        "pub fn bottom_dirty(c:i32,d:i32):i32 {\n" ++
        "    return c + d;\n" ++
        "}\n\n" ++
        "pub fn main() {}\n";

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"wide-sig-surgical-fmt\"\nversion = \"0.1.0\"\n",
    );
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", messy_src);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);
    const root_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, root_uri);
        try init_buf.writer.writeAll(",\"capabilities\":{}}}");
        try appendLspFrame(allocator, &inbound, init_buf.written());
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, messy_src);

    // [1] Hover on `try_reactor_fs_submit` (line 12, col 5) wraps wide `> 80`-col signature across lines:
    const hover_wide = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":12,\"character\":5}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_wide);

    // [2] `textDocument/formatting` emits 2 surgical hunks (`top_dirty` and `bottom_dirty`), never touching `keep_clean_*`:
    const fmt_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/formatting\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"options\":{{\"tabSize\":4,\"insertSpaces\":true}}}}}}",
        .{main_uri},
    );
    defer allocator.free(fmt_req);

    // [3] `textDocument/semanticTokens/range` for lines 4..6 (`keep_clean_one`) returns non-empty viewport tokens:
    const sem_range_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/semanticTokens/range\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"range\":{{\"start\":{{\"line\":4,\"character\":0}}," ++
            "\"end\":{{\"line\":6,\"character\":1}}}}}}}}",
        .{main_uri},
    );
    defer allocator.free(sem_range_req);

    try appendLspFrame(allocator, &inbound, hover_wide);
    try appendLspFrame(allocator, &inbound, fmt_req);
    try appendLspFrame(allocator, &inbound, sem_range_req);
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);

    const h_wide = findFrameByIdFragment(out.frames, "\"id\":2").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            h_wide,
            "fn try_reactor_fs_submit(\\n    kind: u8,\\n    flags: u8,\\n    fd_or_handle: i32," ++
                "\\n    offset_or_ns: u64,\\n    buf_ptr: *mut u8,\\n    buf_len: usize," ++
                "\\n    slot_index: u32,\\n    /,\\n): i64?",
        ) != null,
    );

    const fmt_frame = findFrameByIdFragment(out.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, fmt_frame, "pub fn top_dirty(a: i32, b: i32): i32") != null);
    try std.testing.expect(std.mem.indexOf(u8, fmt_frame, "pub fn bottom_dirty(c: i32, d: i32): i32") != null);
    try std.testing.expect(std.mem.indexOf(u8, fmt_frame, "keep_clean_one") == null);
    try std.testing.expect(std.mem.indexOf(u8, fmt_frame, "try_reactor_fs_submit") == null);

    const sem_range_frame = findFrameByIdFragment(out.frames, "\"id\":4").?;
    const range_data = try extractJsonU32Array(allocator, sem_range_frame, "\"data\":[");
    defer allocator.free(range_data);
    try std.testing.expect(range_data.len >= 20);
}

test "test_lsp_post_impl_test_body_hover_tokens_test_keyword_and_cfg_predicate_hover" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "post_impl_test_and_cfg_lsp");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    const src_cx =
        "pub struct CapBox {\n" ++
        "    pub count: u32,\n" ++
        "}\n\n" ++
        "impl CapBox {\n" ++
        "    pub fn new(): CapBox {\n" ++
        "        return CapBox { count: 0_u32 };\n" ++
        "    }\n\n" ++
        "    pub fn step(&mut self, tag: str, /): u32!i32 {\n" ++
        "        _ = tag;\n" ++
        "        self.count += 1_u32;\n" ++
        "        return .Ok(self.count);\n" ++
        "    }\n\n" ++
        "    pub fn as_box(&self): &CapBox {\n" ++
        "        return self;\n" ++
        "    }\n\n" ++
        "    pub fn join_val(&self, bonus: u32, /): u32 {\n" ++
        "        return self.count + bonus;\n" ++
        "    }\n\n" ++
        "    pub fn close(&mut self) {\n" ++
        "        self.count = 0_u32;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "@cfg(target.os == \"windows\" or target.os == \"linux\" or target.os == \"macos\")\n" ++
        "test \"post-impl chained method and f-string resolution\" {\n" ++
        "    var cap_dir = CapBox.new();\n" ++
        "    _ = cap_dir.step(\"nested/item.txt\") catch |ue| {\n" ++
        "        cap_dir.close();\n" ++
        "        let msg = f\"step failed: {ue}\";\n" ++
        "        _ = msg;\n" ++
        "        0_u32\n" ++
        "    };\n" ++
        "    let total = cap_dir.as_box().join_val(4_u32);\n" ++
        "    _ = total;\n" ++
        "    cap_dir.close();\n" ++
        "}\n\n" ++
        "pub fn main() {}\n";

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"post-impl-test-cfg\"\nversion = \"0.1.0\"\n",
    );
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", src_cx);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);
    const root_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, root_uri);
        try init_buf.writer.writeAll(
            ",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]}}}}",
        );
        try appendLspFrame(allocator, &inbound, init_buf.written());
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, src_cx);

    // Line 28: `@cfg(target.os == "windows" or target.os == "linux" or target.os == "macos")`
    // Line 29: `test "post-impl chained method and f-string resolution" {`
    // Line 31: `    _ = cap_dir.step("nested/item.txt") catch |ue| {`
    // Line 33: `        let msg = f"step failed: {ue}";`
    // Line 37: `    let total = cap_dir.as_box().join_val(4_u32);`:
    const hover_cfg_target = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":28,\"character\":7}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_cfg_target);
    const hover_cfg_os = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":28,\"character\":13}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_cfg_os);
    const hover_step = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":31,\"character\":17}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_step);
    const hover_ue_hole = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":33,\"character\":34}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_ue_hole);
    const hover_join_val = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":37,\"character\":35}}}}}}",
        .{main_uri},
    );
    defer allocator.free(hover_join_val);
    const sem_full_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(sem_full_req);

    try appendLspFrame(allocator, &inbound, hover_cfg_target);
    try appendLspFrame(allocator, &inbound, hover_cfg_os);
    try appendLspFrame(allocator, &inbound, hover_step);
    try appendLspFrame(allocator, &inbound, hover_ue_hole);
    try appendLspFrame(allocator, &inbound, hover_join_val);
    try appendLspFrame(allocator, &inbound, sem_full_req);
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);

    // [1] `@cfg(target.os …)` hover cards resolve `@cfg(target.<key>)` and `target.os: str` with active values:
    const h_target = findFrameByIdFragment(out.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, h_target, "@cfg(target.<key>)") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_target, "mod ") == null);
    try std.testing.expect(std.mem.indexOf(u8, h_target, "**active:**") != null);

    const h_os = findFrameByIdFragment(out.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, h_os, "target.os: str") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_os, "**active:**") != null);

    // [2] Post-`impl` `test "…"` body hovers resolve chained methods (`step`, `join_val`) and `{ue}` hole:
    const h_step = findFrameByIdFragment(out.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, h_step, "pub fn step(&mut self, tag: str, /): u32!i32") != null);

    const h_ue = findFrameByIdFragment(out.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, h_ue, "ue: i32") != null);

    const h_join = findFrameByIdFragment(out.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, h_join, "pub fn join_val(&self, bonus: u32, /): u32") != null);

    // [3] Verify semantic token types for `target` (`0` namespace), `os` (`8` property), `test` (`13` keyword),
    // `.step` / `.as_box` / `.join_val` (`11` method), and `{ue}` inside `f"…"` (`18` `{`, `7` `ue`, `18` `}`):
    const sem_frame = findFrameByIdFragment(out.frames, "\"id\":7").?;
    const sem_data = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
    defer allocator.free(sem_data);

    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var saw_cfg_target_ns = false;
    var saw_cfg_os_prop = false;
    var saw_test_kw = false;
    var saw_step_method = false;
    var saw_join_method = false;
    var saw_ue_var_in_fstr = false;

    var i: usize = 0;
    while (i + 4 < sem_data.len) : (i += 5) {
        const d_line = sem_data[i];
        const d_start = sem_data[i + 1];
        const tok_len = sem_data[i + 2];
        const tok_type = sem_data[i + 3];
        if (d_line > 0) {
            cur_line += d_line;
            cur_col = d_start;
        } else {
            cur_col += d_start;
        }
        if (cur_line == 28 and cur_col == 5 and tok_len == 6 and tok_type == 0) saw_cfg_target_ns = true;
        if (cur_line == 28 and cur_col == 12 and tok_len == 2 and tok_type == 8) saw_cfg_os_prop = true;
        if (cur_line == 29 and cur_col == 0 and tok_len == 4 and tok_type == 13) saw_test_kw = true;
        if (cur_line == 31 and cur_col == 16 and tok_len == 4 and tok_type == 11) saw_step_method = true;
        if (cur_line == 37 and cur_col == 33 and tok_len == 8 and tok_type == 11) saw_join_method = true;
        if (cur_line == 33 and cur_col == 34 and tok_len == 2 and tok_type == 7) saw_ue_var_in_fstr = true;
    }

    try std.testing.expect(saw_cfg_target_ns);
    try std.testing.expect(saw_cfg_os_prop);
    try std.testing.expect(saw_test_kw);
    try std.testing.expect(saw_step_method);
    try std.testing.expect(saw_join_method);
    try std.testing.expect(saw_ue_var_in_fstr);
}

test "test_lsp_hover_renders_unicode_and_hex_character_escapes_and_retired_attributes" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const base_dir = try createTempWorkspaceDir(allocator, io, "lsp_escape_hover");
    defer {
        std.Io.Dir.cwd().deleteTree(io, base_dir) catch {};
        allocator.free(base_dir);
    }

    const main_src =
        \\@align(16)
        \\pub struct AlignedBox {
        \\    pub val: u32,
        \\}
        \\
        \\pub fn sample_escapes(n: u32, /): str {
        \\    let plain = "greek \u{03BB} sp \u{2004} esc \x1B plain \n";
        \\    let msg = f"arrow \u{2192} {n}";
        \\    _ = msg;
        \\    plain
        \\}
        \\
    ;
    try writeWorkspaceFile(
        allocator,
        io,
        base_dir,
        "corex.toml",
        "[package]\nname = \"esc_hover\"\nversion = \"0.1.0\"\n",
    );
    try writeWorkspaceFile(allocator, io, base_dir, "src/main.cx", main_src);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{base_dir});
    defer allocator.free(toml_path);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{base_dir});
    defer allocator.free(main_path);
    const toml_uri = try resolvePathToFileUri(allocator, io, toml_path);
    defer allocator.free(toml_uri);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);
    const root_uri = toml_uri[0 .. toml_uri.len - "/corex.toml".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, root_uri);
        try init_buf.writer.writeAll(
            ",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]}}}}",
        );
        try appendLspFrame(allocator, &inbound, init_buf.written());
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_src);

    const queries = [_]struct { id: u32, line: u32, col: u32 }{
        .{ .id = 2, .line = 0, .col = 2 }, // `@align` retired attribute
        .{ .id = 3, .line = 6, .col = 25 }, // `\u{03BB}`
        .{ .id = 4, .line = 6, .col = 38 }, // `\u{2004}`
        .{ .id = 5, .line = 6, .col = 50 }, // `\x1B`
        .{ .id = 6, .line = 6, .col = 60 }, // `\n` skipped -> null hover
        .{ .id = 7, .line = 7, .col = 25 }, // `\u{2192}` inside `f"…"`
    };
    for (queries) |query_item| {
        const req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ query_item.id, main_uri, query_item.line, query_item.col },
        );
        defer allocator.free(req);
        try appendLspFrame(allocator, &inbound, req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);

    const align_hover = findFrameByIdFragment(out.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, align_hover, "✗ Retired standalone `@align") != null);

    const lambda_hover = findFrameByIdFragment(out.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, lambda_hover, "**sans:**") != null);
    try std.testing.expect(std.mem.indexOf(u8, lambda_hover, "GREEK SMALL LETTER LAMDA") != null);
    try std.testing.expect(std.mem.indexOf(u8, lambda_hover, "`CE BB`") != null);

    const space_hover = findFrameByIdFragment(out.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, space_hover, "<code>|\u{2004}|</code>") != null);
    try std.testing.expect(std.mem.indexOf(u8, space_hover, "THREE-PER-EM SPACE") != null);

    const esc_hover = findFrameByIdFragment(out.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, esc_hover, "`␛`") != null);
    try std.testing.expect(std.mem.indexOf(u8, esc_hover, "ESCAPE") != null);

    const nl_hover = findFrameByIdFragment(out.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, nl_hover, "\"result\":null") != null);

    const fmt_arrow_hover = findFrameByIdFragment(out.frames, "\"id\":7").?;
    try std.testing.expect(std.mem.indexOf(u8, fmt_arrow_hover, "RIGHTWARDS ARROW") != null);
}

test "test_lsp_std_core_test_diagnostics_catch_binder_hover_and_numeric_unit_tokens" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const base_dir = try tmp.dir.realPathFileAlloc(io, ".", allocator);
    defer allocator.free(base_dir);

    try writeWorkspaceFile(allocator, io, base_dir, "core/lib.cx", "/# Minimal Core Root\n");
    try writeWorkspaceFile(allocator, io, base_dir, "stdlib/cx/lib.cx", "/# Minimal Stdlib Root\npub use ./probe;\n");

    const broken_std_src =
        \\/# Stdlib Probe Module
        \\
        \\/| Error returned by `ProbeWatcher.new`.
        \\@derive(Copy, Debug)
        \\pub enum ProbeErr {
        \\    /| Operation denied.
        \\    Denied
        \\}
        \\
        \\/| Handle returned by `ProbeWatcher.new`.
        \\pub struct ProbeWatcher {
        \\    /| Descriptor value.
        \\    pub fd: i32
        \\}
        \\
        \\impl ProbeWatcher {
        \\    /| Creates a watcher or returns `ProbeErr`.
        \\    pub fn new(): ProbeWatcher!ProbeErr {
        \\        return .Ok(ProbeWatcher { fd: 7_i32 });
        \\    }
        \\}
        \\
        \\test "stdlib test diagnostics, catch binder hover, and numeric unit tokens" {
        \\    some_var = 1;
        \\    let bad_fmt = f"{unknown_var} {2xx}";
        \\    _ = bad_fmt;
        \\    let watcher = ProbeWatcher.new() catch |we| {
        \\        let msg = f"failed: {we:?}";
        \\        _ = msg;
        \\        return;
        \\    };
        \\    _ = watcher;
        \\    let mapper = |item_val: i32|: i32 { return item_val + 1_i32; };
        \\    _ = mapper(3_i32);
        \\    let items = [10_i32, 20_i32];
        \\    for elem, idx_pos in items {
        \\        _ = elem;
        \\        _ = idx_pos;
        \\    }
        \\    let byte_zero = 0_u8;
        \\    let big_len = 20_000_usize;
        \\    let ratio = 1.5_f64;
        \\    let mask = 0xFF_u32;
        \\    let hex_digits = 0x10_f32;
        \\    _ = byte_zero;
        \\    _ = big_len;
        \\    _ = ratio;
        \\    _ = mask;
        \\    _ = hex_digits;
        \\}
        \\
    ;
    try writeWorkspaceFile(allocator, io, base_dir, "stdlib/cx/probe.cx", broken_std_src);

    const core_root_path = try std.fmt.allocPrint(allocator, "{s}/core/lib.cx", .{base_dir});
    defer allocator.free(core_root_path);
    const probe_path = try std.fmt.allocPrint(allocator, "{s}/stdlib/cx/probe.cx", .{base_dir});
    defer allocator.free(probe_path);
    const core_root_uri = try resolvePathToFileUri(allocator, io, core_root_path);
    defer allocator.free(core_root_uri);
    const probe_uri = try resolvePathToFileUri(allocator, io, probe_path);
    defer allocator.free(probe_uri);
    const root_uri = core_root_uri[0 .. core_root_uri.len - "/core/lib.cx".len];

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        var init_buf = std.Io.Writer.Allocating.init(allocator);
        defer init_buf.deinit();
        try init_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
        try writeEscapedJsonString(&init_buf.writer, root_uri);
        try init_buf.writer.writeAll(
            ",\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\"]}}}}",
        );
        try appendLspFrame(allocator, &inbound, init_buf.written());
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, probe_uri, 1, broken_std_src);

    // [1] Pull diagnostics on broken `.std_core` `test` body (`E0403` + `E0103` `malformed numeric literal`):
    {
        const diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{probe_uri},
        );
        defer allocator.free(diag_req);
        try appendLspFrame(allocator, &inbound, diag_req);
    }

    // [2] Hover on `catch |we|` (`line 26, col 45`), `{we:?}` (`line 27, col 29`), closure `|item_val|` (`line 32, col 19`),
    // and `for elem, idx_pos` (`line 35, col 15`):
    const hover_reqs = [_]struct { id: u32, line: u32, col: u32 }{
        .{ .id = 3, .line = 26, .col = 45 },
        .{ .id = 4, .line = 27, .col = 29 },
        .{ .id = 5, .line = 32, .col = 19 },
        .{ .id = 6, .line = 35, .col = 15 },
    };
    for (hover_reqs) |hr| {
        const req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ hr.id, probe_uri, hr.line, hr.col },
        );
        defer allocator.free(req);
        try appendLspFrame(allocator, &inbound, req);
    }

    // [3] Go-to-definition from `{we:?}` -> `catch |we|`, and rename on `|we|` -> `watch_err`:
    {
        const def_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":27,\"character\":29}}}}}}",
            .{probe_uri},
        );
        defer allocator.free(def_req);
        try appendLspFrame(allocator, &inbound, def_req);

        const ren_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":26,\"character\":45}}," ++
                "\"newName\":\"watch_err\"}}}}",
            .{probe_uri},
        );
        defer allocator.free(ren_req);
        try appendLspFrame(allocator, &inbound, ren_req);
    }

    // [4] Semantic tokens on `0_u8`, `20_000_usize`, `1.5_f64`, `0xFF_u32`, `0x10_f32`, and `{2xx}`:
    {
        const sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{probe_uri},
        );
        defer allocator.free(sem_req);
        try appendLspFrame(allocator, &inbound, sem_req);
    }

    // [5] Incremental `didChange` restoring clean `.std_core` `test` body -> `0` diagnostics:
    const clean_std_src =
        \\/# Stdlib Probe Module
        \\
        \\/| Error returned by `ProbeWatcher.new`.
        \\@derive(Copy, Debug)
        \\pub enum ProbeErr {
        \\    /| Operation denied.
        \\    Denied
        \\}
        \\
        \\/| Handle returned by `ProbeWatcher.new`.
        \\pub struct ProbeWatcher {
        \\    /| Descriptor value.
        \\    pub fd: i32
        \\}
        \\
        \\impl ProbeWatcher {
        \\    /| Creates a watcher or returns `ProbeErr`.
        \\    pub fn new(): ProbeWatcher!ProbeErr {
        \\        return .Ok(ProbeWatcher { fd: 7_i32 });
        \\    }
        \\}
        \\
        \\test "stdlib test diagnostics, catch binder hover, and numeric unit tokens" {
        \\    let watcher = ProbeWatcher.new() catch |we| {
        \\        let msg = f"failed: {we:?}";
        \\        _ = msg;
        \\        return;
        \\    };
        \\    _ = watcher;
        \\    let byte_zero = 0_u8;
        \\    _ = byte_zero;
        \\}
        \\
    ;
    {
        var chg_buf = std.Io.Writer.Allocating.init(allocator);
        defer chg_buf.deinit();
        try chg_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&chg_buf.writer, probe_uri);
        try chg_buf.writer.writeAll(",\"version\":2},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&chg_buf.writer, clean_std_src);
        try chg_buf.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &inbound, chg_buf.written());

        const diag_clean_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/diagnostic\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{probe_uri},
        );
        defer allocator.free(diag_clean_req);
        try appendLspFrame(allocator, &inbound, diag_clean_req);
    }

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);

    const diag_frame = findFrameByIdFragment(out.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"code\":\"E0403\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"code\":\"E0103\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "malformed numeric literal") != null);

    const catch_binder_hover = findFrameByIdFragment(out.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, catch_binder_hover, "let we: ProbeErr") != null);

    const fmt_use_hover = findFrameByIdFragment(out.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, fmt_use_hover, "let we: ProbeErr") != null);

    const closure_param_hover = findFrameByIdFragment(out.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, closure_param_hover, "item_val: i32") != null);

    const for_idx_hover = findFrameByIdFragment(out.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, for_idx_hover, "let idx_pos: usize") != null);

    const def_frame = findFrameByIdFragment(out.frames, "\"id\":7").?;
    try std.testing.expect(
        std.mem.indexOf(u8, def_frame, "\"start\":{\"line\":26,\"character\":44},\"end\":{\"line\":26,\"character\":46}") != null,
    );

    const ren_frame = findFrameByIdFragment(out.frames, "\"id\":8").?;
    try std.testing.expect(std.mem.indexOf(u8, ren_frame, "\"line\":26,\"character\":44") != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_frame, "\"line\":27,\"character\":29") != null);

    const sem_frame = findFrameByIdFragment(out.frames, "\"id\":9").?;
    const sem_data = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
    defer allocator.free(sem_data);

    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var found_2xx_num = false;
    var found_0_u8 = false;
    var found_20_000_usize = false;
    var found_1_5_f64 = false;
    var found_0xff_u32 = false;
    var found_0x10_f32 = false;

    var i: usize = 0;
    while (i + 4 < sem_data.len) : (i += 5) {
        const d_line = sem_data[i];
        const d_start = sem_data[i + 1];
        const tok_len = sem_data[i + 2];
        const tok_type = sem_data[i + 3];
        if (d_line > 0) {
            cur_line += d_line;
            cur_col = d_start;
        } else {
            cur_col += d_start;
        }
        if (tok_type == 17) {
            if (cur_line == 24 and cur_col == 35 and tok_len == 3) found_2xx_num = true;
            if (cur_line == 39 and cur_col == 20 and tok_len == 4) found_0_u8 = true;
            if (cur_line == 40 and cur_col == 18 and tok_len == 12) found_20_000_usize = true;
            if (cur_line == 41 and cur_col == 16 and tok_len == 7) found_1_5_f64 = true;
            if (cur_line == 42 and cur_col == 15 and tok_len == 8) found_0xff_u32 = true;
            if (cur_line == 43 and cur_col == 21 and tok_len == 8) found_0x10_f32 = true;
        }
    }
    try std.testing.expect(found_2xx_num);
    try std.testing.expect(found_0_u8);
    try std.testing.expect(found_20_000_usize);
    try std.testing.expect(found_1_5_f64);
    try std.testing.expect(found_0xff_u32);
    try std.testing.expect(found_0x10_f32);

    const clean_diag_frame = findFrameByIdFragment(out.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, clean_diag_frame, "\"items\":[]") != null);
}

test "test_lsp_phase11_std03_modules_hover_def_refs_rename_and_incremental_didchange" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const PosHelper = struct {
        const LineChar = struct {
            line: u32,
            character: u32,
        };

        /// Converts a UTF-8 byte offset inside `text` to a zero-based `(line, character)` pair.
        fn byteOffsetToLineChar(text: []const u8, target_byte: usize) LineChar {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }

        /// Locates `needle` + `inner_offset` inside `haystack` as a zero-based `(line, character)` pair.
        fn locateOffset(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
            const found_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteOffsetToLineChar(haystack, found_idx + inner_offset);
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

        /// Validates non-empty, strictly monotonic non-overlapping semantic tokens + `/#` & `/|` 2-byte markers.
        fn verifyModuleSemanticTokens(sem_tokens: []const u32, source_text: []const u8) !void {
            try std.testing.expect(sem_tokens.len >= 20);
            try std.testing.expectEqual(@as(usize, 0), sem_tokens.len % 5);

            var line_starts: std.ArrayListUnmanaged(usize) = .empty;
            defer line_starts.deinit(std.testing.allocator);
            try line_starts.append(std.testing.allocator, 0);
            for (source_text, 0..) |byte_val, byte_i| {
                if (byte_val == '\n') {
                    try line_starts.append(std.testing.allocator, byte_i + 1);
                }
            }

            var abs_line: u32 = 0;
            var abs_col: u32 = 0;
            var prev_line_end: u32 = 0;
            var has_prev_tok = false;
            var saw_mod_doc_marker = false;
            var saw_item_doc_marker = false;
            var tok_cursor: usize = 0;
            while (tok_cursor + 5 <= sem_tokens.len) : (tok_cursor += 5) {
                const delta_line = sem_tokens[tok_cursor];
                const delta_col = sem_tokens[tok_cursor + 1];
                const tok_len = sem_tokens[tok_cursor + 2];
                const tok_type = sem_tokens[tok_cursor + 3];
                const tok_mods = sem_tokens[tok_cursor + 4];
                try std.testing.expect(tok_len > 0);

                if (delta_line > 0) {
                    abs_line += delta_line;
                    abs_col = delta_col;
                } else {
                    if (has_prev_tok) {
                        try std.testing.expect(abs_col + delta_col >= prev_line_end);
                    }
                    abs_col += delta_col;
                }
                prev_line_end = abs_col + tok_len;
                has_prev_tok = true;

                if (tok_len == 2 and tok_type == 15 and (tok_mods & (1 << 8)) != 0 and
                    abs_line < line_starts.items.len)
                {
                    const start_byte = line_starts.items[abs_line] + abs_col;
                    if (start_byte + 2 <= source_text.len) {
                        const marker_slice = source_text[start_byte .. start_byte + 2];
                        if (std.mem.eql(u8, marker_slice, "/#")) saw_mod_doc_marker = true;
                        if (std.mem.eql(u8, marker_slice, "/|")) saw_item_doc_marker = true;
                    }
                }
            }
            try std.testing.expect(saw_mod_doc_marker);
            try std.testing.expect(saw_item_doc_marker);
        }
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "phase11_std03");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase11-std03\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    const ws_root_cx =
        "/# Workspace Root\n" ++
        "/#\n" ++
        "/# Mounts the `STD-03` verification module `app`.\n\n" ++
        "/| End-to-end `STD-03` application probe module.\n" ++
        "pub use ./app;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", ws_root_cx);

    const app_cx =
        "/# Phase 11.2b STD-03 Workspace Integration Fixture\n" ++
        "/#\n" ++
        "/# Exercises `cx/crypto`, `cx/sync`, `cx/async`, `cx/net`, and `cx/http` under `corex lsp`.\n\n" ++
        "use cx/async;\n" ++
        "use cx/crypto/blake3;\n" ++
        "use cx/http.Client;\n" ++
        "use cx/net.{AddrParseError, CertBundle, Ipv4Addr};\n" ++
        "use cx/sync.Mutex;\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Transport execution mode for verified package fetches.\n" ++
        "@derive(Copy, Equatable, Clone, Debug)\n" ++
        "pub enum ProbeMode {\n" ++
        "    /| Exercises local digest, futex, and root-bundle invariants without dialing sockets.\n" ++
        "    Hermetic,\n" ++
        "    /| Exercises full loopback networking.\n" ++
        "    Loopback,\n" ++
        "}\n\n" ++
        "/| Execution policy for verified HTTP/TLS probes.\n" ++
        "@derive(Copy, Clone, Debug)\n" ++
        "pub struct ProbePolicy {\n" ++
        "    /| Selected execution mode.\n" ++
        "    pub mode: ProbeMode,\n" ++
        "    /| Retry budget on transient failure.\n" ++
        "    pub max_attempts: u32,\n" ++
        "}\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n" ++
        "/| Normalizes zero port hints to standard HTTPS port 443.\n" ++
        "fn clamp_port(raw_port: u16, /): u16 {\n" ++
        "    return if raw_port == 0_u16 => 443_u16 else raw_port;\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| Returns the default offline probe policy.\n" ++
        "@no_alloc @no_panic @no_block\n" ++
        "pub fn default_probe_policy(): ProbePolicy {\n" ++
        "    return ProbePolicy { mode: .Hermetic, max_attempts: 3_u32 };\n" ++
        "}\n\n" ++
        "/| Returns the default loopback HTTPS port.\n" ++
        "@no_alloc @no_panic @no_block\n" ++
        "pub fn default_https_port(): u16 {\n" ++
        "    return clamp_port(8443_u16);\n" ++
        "}\n\n" ++
        "/| Runs an end-to-end `STD-03` probe across crypto, sync, async, net, and http types.\n" ++
        "pub fn run_std03_probe(\n" ++
        "    policy: ProbePolicy,\n" ++
        "    endpoint: str,\n" ++
        "    payload: &[u8],\n" ++
        "    port_hint: u16,\n" ++
        "    /,\n" ++
        "): usize!AddrParseError {\n" ++
        "    let host_ip: Ipv4Addr = Ipv4Addr.parse(endpoint)?;\n" ++
        "    let port_num: u16 = clamp_port(port_hint);\n" ++
        "    let workers: u32 = async.bounded_worker_count();\n" ++
        "    let gate = Mutex.new();\n" ++
        "    gate.lock();\n" ++
        "    gate.unlock();\n\n" ++
        "    let digest_len: usize = blake3.hash(payload).len();\n" ++
        "    if policy.max_attempts > 0_u32 {\n" ++
        "        Client.with_roots(CertBundle.new()).close();\n" ++
        "    }\n" ++
        "    if policy.mode == .Hermetic {\n" ++
        "        return .Ok(digest_len +| (workers as usize) +| (port_num as usize));\n" ++
        "    }\n" ++
        "    return .Ok(digest_len +| (host_ip.to_be_u32() as usize));\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/app.cx", app_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const app_path = try std.fmt.allocPrint(allocator, "{s}/src/app.cx", .{ws_dir});
    defer allocator.free(app_path);
    const app_uri = try resolvePathToFileUri(allocator, io, app_path);
    defer allocator.free(app_uri);

    const blake3_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/crypto/blake3.cx");
    defer allocator.free(blake3_uri);

    const std03_paths = [_][]const u8{
        "stdlib/cx/crypto.cx",
        "stdlib/cx/sync.cx",
        "stdlib/cx/async.cx",
        "stdlib/cx/net.cx",
        "stdlib/cx/http.cx",
    };
    var std03_uris: [std03_paths.len][]u8 = undefined;
    var std03_sources: [std03_paths.len][]u8 = undefined;
    var loaded_std03: usize = 0;
    defer {
        var rel_i: usize = 0;
        while (rel_i < loaded_std03) : (rel_i += 1) {
            allocator.free(std03_uris[rel_i]);
            allocator.free(std03_sources[rel_i]);
        }
    }
    for (std03_paths, 0..) |mod_rel_path, mod_i| {
        std03_uris[mod_i] = try resolvePathToFileUri(allocator, io, mod_rel_path);
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_rel_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        var lf_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer lf_buf.deinit(allocator);
        try lf_buf.ensureTotalCapacity(allocator, raw_bytes.len);
        for (raw_bytes) |ch_byte| {
            if (ch_byte != '\r') lf_buf.appendAssumeCapacity(ch_byte);
        }
        std03_sources[mod_i] = try lf_buf.toOwnedSlice(allocator);
        loaded_std03 += 1;
    }

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initialize workspace (`core` + all 16 `stdlib/cx/*.cx` files + `src/app.cx`), `didOpen` all 5 `STD-03`
    // modules + `src/app.cx`, verify `semanticTokens/full` on all 6 files, and verify clean `0`-diagnostic `app.cx`:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_1, init_req);
    }
    try appendLspFrame(allocator, &turn_1, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    for (std03_uris, std03_sources) |mod_uri, mod_src| {
        try appendDidOpenFrame(allocator, &turn_1, mod_uri, 1, mod_src);
    }
    try appendDidOpenFrame(allocator, &turn_1, app_uri, 1, app_cx);

    // Request `semanticTokens/full` (`#10..#14` for the 5 `STD-03` modules, `#15` for `src/app.cx`) + `#16` pull diags:
    for (std03_uris, 0..) |mod_uri, mod_i| {
        const sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{ 10 + mod_i, mod_uri },
        );
        defer allocator.free(sem_req);
        try appendLspFrame(allocator, &turn_1, sem_req);
    }
    {
        const app_sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(app_sem_req);
        try appendLspFrame(allocator, &turn_1, app_sem_req);

        const app_diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":16,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(app_diag_req);
        try appendLspFrame(allocator, &turn_1, app_diag_req);
    }

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    for (out_1.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }

    // Verify `semanticTokens/full` across all 5 `STD-03` modules + `src/app.cx` and clean `src/app.cx` diagnostics:
    for (std03_sources, 0..) |mod_src, mod_i| {
        var id_frag_buf: [24]u8 = undefined;
        const id_frag = try std.fmt.bufPrint(&id_frag_buf, "\"id\":{d}", .{10 + mod_i});
        const sem_frame = findFrameByIdFragment(out_1.frames, id_frag).?;
        const sem_tokens = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
        defer allocator.free(sem_tokens);
        try PosHelper.verifyModuleSemanticTokens(sem_tokens, mod_src);
    }
    const app_sem_v1_frame = findFrameByIdFragment(out_1.frames, "\"id\":15").?;
    const app_v1_res_id = try allocator.dupe(u8, extractResultIdSlice(app_sem_v1_frame).?);
    defer allocator.free(app_v1_res_id);
    {
        const app_sem_tokens = try extractJsonU32Array(allocator, app_sem_v1_frame, "\"data\":[");
        defer allocator.free(app_sem_tokens);
        try PosHelper.verifyModuleSemanticTokens(app_sem_tokens, app_cx);
    }
    const app_diag_v1 = findFrameByIdFragment(out_1.frames, "\"id\":16").?;
    try std.testing.expect(std.mem.indexOf(u8, app_diag_v1, "\"items\":[]") != null);

    // [2] Verify `hover`, cross-module `definition` into `stdlib/cx/{crypto,sync,async,net,http}.cx`,
    // `references`, and `prepareRename` + `rename` (`F2`) across local, param, field, variant, and fn:
    const blake3_hash_pos = PosHelper.locateOffset(app_cx, "blake3.hash(", "blake3.".len + 1);
    const mutex_new_pos = PosHelper.locateOffset(app_cx, "Mutex.new()", "Mutex.".len + 1);
    const bounded_workers_pos = PosHelper.locateOffset(app_cx, "async.bounded_worker_count()", "async.".len + 3);
    const ipv4_parse_pos = PosHelper.locateOffset(app_cx, "Ipv4Addr.parse(", "Ipv4Addr.".len + 2);
    const client_with_roots_pos = PosHelper.locateOffset(app_cx, "Client.with_roots(", "Client.".len + 2);
    const client_ty_pos = PosHelper.locateOffset(app_cx, "Client.with_roots(", 2);

    const local_ren_pos = PosHelper.locateOffset(app_cx, "let digest_len: usize", "let ".len + 2);
    const param_ren_pos = PosHelper.locateOffset(app_cx, "fn clamp_port(raw_port: u16", "fn clamp_port(".len + 2);
    const field_ren_pos = PosHelper.locateOffset(app_cx, "pub max_attempts: u32", "pub ".len + 2);
    const variant_ren_pos = PosHelper.locateOffset(app_cx, "    Hermetic,\n", "    ".len + 2);
    const fn_ren_pos = PosHelper.locateOffset(app_cx, "fn clamp_port(", "fn ".len + 2);

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);

    const hover_positions = [_]PosHelper.LineChar{
        blake3_hash_pos,
        mutex_new_pos,
        bounded_workers_pos,
        ipv4_parse_pos,
        client_with_roots_pos,
        client_ty_pos,
    };
    for (hover_positions, 0..) |h_pos, h_i| {
        const req_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 20 + h_i, app_uri, h_pos.line, h_pos.character },
        );
        defer allocator.free(req_json);
        try appendLspFrame(allocator, &turn_2, req_json);
    }

    const def_positions = [_]PosHelper.LineChar{
        blake3_hash_pos,
        mutex_new_pos,
        bounded_workers_pos,
        ipv4_parse_pos,
        client_with_roots_pos,
    };
    for (def_positions, 0..) |d_pos, d_i| {
        const req_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 30 + d_i, app_uri, d_pos.line, d_pos.character },
        );
        defer allocator.free(req_json);
        try appendLspFrame(allocator, &turn_2, req_json);
    }

    const rename_specs = [_]struct {
        pos: PosHelper.LineChar,
        placeholder: []const u8,
        new_name: []const u8,
    }{
        .{ .pos = local_ren_pos, .placeholder = "digest_len", .new_name = "hash_bytes_len" },
        .{ .pos = param_ren_pos, .placeholder = "raw_port", .new_name = "hint_port" },
        .{ .pos = field_ren_pos, .placeholder = "max_attempts", .new_name = "retry_cap" },
        .{ .pos = variant_ren_pos, .placeholder = "Hermetic", .new_name = "OfflineOnly" },
        .{ .pos = fn_ren_pos, .placeholder = "clamp_port", .new_name = "normalize_port" },
    };
    for (rename_specs, 0..) |r_spec, r_i| {
        const refs_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ 40 + r_i, app_uri, r_spec.pos.line, r_spec.pos.character },
        );
        defer allocator.free(refs_json);
        try appendLspFrame(allocator, &turn_2, refs_json);

        const prep_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 50 + r_i, app_uri, r_spec.pos.line, r_spec.pos.character },
        );
        defer allocator.free(prep_json);
        try appendLspFrame(allocator, &turn_2, prep_json);

        const ren_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"{s}\"}}}}",
            .{ 60 + r_i, app_uri, r_spec.pos.line, r_spec.pos.character, r_spec.new_name },
        );
        defer allocator.free(ren_json);
        try appendLspFrame(allocator, &turn_2, ren_json);
    }

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    for (out_2.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
        try std.testing.expect(std.mem.indexOf(u8, frame, "\"error\":") == null);
    }

    // Assert `hover` signatures, `/|` docstrings, and `DR-17` capability/contract footers:
    const h_blake3 = findFrameByIdFragment(out_2.frames, "\"id\":20").?;
    try std.testing.expect(std.mem.indexOf(u8, h_blake3, "fn hash") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_blake3, "BLAKE3 digest") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_blake3, "**stack:**") != null);

    const h_mutex = findFrameByIdFragment(out_2.frames, "\"id\":21").?;
    try std.testing.expect(std.mem.indexOf(u8, h_mutex, "fn new(): Mutex") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_mutex, "unlocked 4-byte") != null);

    const h_workers = findFrameByIdFragment(out_2.frames, "\"id\":22").?;
    try std.testing.expect(std.mem.indexOf(u8, h_workers, "fn bounded_worker_count(): u32") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_workers, "worker thread count") != null);

    const h_ipv4 = findFrameByIdFragment(out_2.frames, "\"id\":23").?;
    try std.testing.expect(std.mem.indexOf(u8, h_ipv4, "fn parse") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_ipv4, "LeadingZeroOctet") != null);

    const h_with_roots = findFrameByIdFragment(out_2.frames, "\"id\":24").?;
    try std.testing.expect(std.mem.indexOf(u8, h_with_roots, "fn with_roots") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_with_roots, "CertBundle") != null);

    const h_client_ty = findFrameByIdFragment(out_2.frames, "\"id\":25").?;
    try std.testing.expect(std.mem.indexOf(u8, h_client_ty, "@linear pub struct Client") != null);

    // Assert `definition` jumps from `src/app.cx` directly into `stdlib/cx/crypto/blake3.cx` and `stdlib/cx/{sync,async,net,http}.cx`:
    const expected_std03_def_uris = [_][]const u8{
        blake3_uri,
        std03_uris[1],
        std03_uris[2],
        std03_uris[3],
        std03_uris[4],
    };
    for (expected_std03_def_uris, 0..) |expected_uri, d_i| {
        var id_buf: [24]u8 = undefined;
        const id_frag = try std.fmt.bufPrint(&id_buf, "\"id\":{d}", .{30 + d_i});
        const def_frame = findFrameByIdFragment(out_2.frames, id_frag).?;
        try std.testing.expect(std.mem.indexOf(u8, def_frame, expected_uri) != null);
    }

    // Assert `references`, `prepareRename`, and `rename` across all 5 symbol kinds (`4` on `budget_ms` including `/|` doc):
    for (rename_specs, 0..) |r_spec, r_i| {
        const expected_hit_count: usize = if (std.mem.eql(u8, r_spec.placeholder, "budget_ms")) 4 else 3;
        var ref_id_buf: [24]u8 = undefined;
        const ref_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&ref_id_buf, "\"id\":{d}", .{40 + r_i}),
        ).?;
        try std.testing.expectEqual(expected_hit_count, PosHelper.countOccurrences(ref_frame, app_uri));

        var prep_id_buf: [24]u8 = undefined;
        const prep_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&prep_id_buf, "\"id\":{d}", .{50 + r_i}),
        ).?;
        var ph_buf: [64]u8 = undefined;
        const ph_needle = try std.fmt.bufPrint(&ph_buf, "\"placeholder\":\"{s}\"", .{r_spec.placeholder});
        try std.testing.expect(std.mem.indexOf(u8, prep_frame, ph_needle) != null);

        var ren_id_buf: [24]u8 = undefined;
        const ren_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&ren_id_buf, "\"id\":{d}", .{60 + r_i}),
        ).?;
        var new_text_buf: [64]u8 = undefined;
        const new_text_needle = try std.fmt.bufPrint(&new_text_buf, "\"newText\":\"{s}\"", .{r_spec.new_name});
        try std.testing.expectEqual(expected_hit_count, PosHelper.countOccurrences(ren_frame, new_text_needle));
    }

    // [3] Incremental ranged `textDocument/didChange` break-and-restore resilience (mid-signature & mid-body):
    const sig_del_needle = ": u16";
    const sig_del_byte = std.mem.indexOf(u8, app_cx, "fn clamp_port(raw_port: u16").? +
        "fn clamp_port(raw_port".len;
    const sig_del_start = PosHelper.byteOffsetToLineChar(app_cx, sig_del_byte);
    const sig_del_end = PosHelper.byteOffsetToLineChar(app_cx, sig_del_byte + sig_del_needle.len);

    const body_del_needle = "blake3.hash(payload).len()";
    const body_del_byte = std.mem.indexOf(u8, app_cx, body_del_needle).?;
    const body_del_start = PosHelper.byteOffsetToLineChar(app_cx, body_del_byte);
    const body_del_end = PosHelper.byteOffsetToLineChar(app_cx, body_del_byte + body_del_needle.len);

    var turn_3: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_3.deinit(allocator);

    // `v2`: Ranged deletion mid-signature (`fn clamp_port(raw_port, /)`) + live queries + `v3` restore:
    const break_sig_frames = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{ app_uri, sig_del_start.line, sig_del_start.character, sig_del_end.line, sig_del_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":70,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":71,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
            .{ app_uri, app_v1_res_id },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":72,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, ipv4_parse_pos.line, ipv4_parse_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":73,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, ipv4_parse_pos.line, ipv4_parse_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":74,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, local_ren_pos.line, local_ren_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":3}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{
                app_uri,
                sig_del_start.line,
                sig_del_start.character,
                sig_del_start.line,
                sig_del_start.character,
                sig_del_needle,
            },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":75,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":76,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
    };
    defer for (break_sig_frames) |owned_f| allocator.free(owned_f);
    for (break_sig_frames) |f_json| try appendLspFrame(allocator, &turn_3, f_json);

    var out_3 = try executeSessionTranscript(allocator, &session, turn_3.items);
    defer out_3.deinit(allocator);
    for (out_3.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":70").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":71").?, "\"result\":{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":72").?, "fn parse") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":73").?, std03_uris[3]) != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":74").?, "\"placeholder\":\"digest_len\"") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_3.frames, "\"id\":75").?, "\"items\":[]") != null);

    const app_v3_res_id = try allocator.dupe(
        u8,
        extractResultIdSlice(findFrameByIdFragment(out_3.frames, "\"id\":76").?).?,
    );
    defer allocator.free(app_v3_res_id);

    // `v4`: Ranged deletion mid-body (`let digest_len: usize = ;`) + live queries + `v5` restore + shutdown:
    var turn_4: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_4.deinit(allocator);
    const break_body_frames = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":4}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{ app_uri, body_del_start.line, body_del_start.character, body_del_end.line, body_del_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":80,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":81,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
            .{ app_uri, app_v3_res_id },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":82,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, bounded_workers_pos.line, bounded_workers_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":83,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, client_with_roots_pos.line, client_with_roots_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":84,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ app_uri, fn_ren_pos.line, fn_ren_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":5}}," ++
                "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{
                app_uri,
                body_del_start.line,
                body_del_start.character,
                body_del_start.line,
                body_del_start.character,
                body_del_needle,
            },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":85,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
    };
    defer for (break_body_frames) |owned_f| allocator.free(owned_f);
    for (break_body_frames) |f_json| try appendLspFrame(allocator, &turn_4, f_json);
    try appendLspFrame(allocator, &turn_4, "{\"jsonrpc\":\"2.0\",\"id\":86,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_4, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_4 = try executeSessionTranscript(allocator, &session, turn_4.items);
    defer out_4.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_4.exit_code);
    for (out_4.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":80").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":81").?, "\"result\":{") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":82").?, "fn bounded_worker_count(): u32") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":83").?, std03_uris[4]) != null);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":84").?, "\"placeholder\":\"clamp_port\"") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":85").?, "\"items\":[]") != null);
}

test "test_lsp_phase114a_hover_no_mod_intermediate_use_segments_xor_vs_caret_and_shadowed_label_rename" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Lexical `.` / `..` collapse and Windows drive normalization in `decodeFileUriToNormalizedPath`:
    {
        const collapsed_win = try lsp_server.decodeFileUriToNormalizedPath(
            allocator,
            "file:///C:/workspace/project/build/stage0/bin/../../../stdlib/cx/./col.cx",
        );
        defer allocator.free(collapsed_win);
        try std.testing.expectEqualStrings("c:/workspace/project/stdlib/cx/col.cx", collapsed_win);

        const collapsed_unc = try lsp_server.decodeFileUriToNormalizedPath(
            allocator,
            "file://server/share/sub/../pkg/./lib.cx",
        );
        defer allocator.free(collapsed_unc);
        try std.testing.expectEqualStrings("//server/share/pkg/lib.cx", collapsed_unc);

        const collapsed_cxtree = try lsp_server.decodeFileUriToNormalizedPath(
            allocator,
            "file:///cx/http@1.2.0/src/sub/../lib.cx",
        );
        defer allocator.free(collapsed_cxtree);
        try std.testing.expectEqualStrings("/cx/http@1.2.0/src/lib.cx", collapsed_cxtree);
    }

    const PosUtil = struct {
        /// Zero-based `(line, character)` coordinate pair for UTF-8 LSP test queries.
        const Coord = struct {
            /// Zero-based line index.
            line: u32,
            /// Zero-based UTF-8 byte column offset.
            character: u32,
        };

        /// Converts `target_byte` in `text` to a zero-based `Coord`.
        fn byteToCoord(text: []const u8, target_byte: usize) Coord {
            var line_num: u32 = 0;
            var col_num: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_num += 1;
                    col_num = 0;
                } else if (text[idx] != '\r') {
                    col_num += 1;
                }
            }
            return .{ .line = line_num, .character = col_num };
        }

        /// Locates `needle` + `inner_off` inside `haystack` as a zero-based `Coord`.
        fn findCoord(haystack: []const u8, needle: []const u8, inner_off: usize) Coord {
            const hit = std.mem.indexOf(u8, haystack, needle).?;
            return byteToCoord(haystack, hit + inner_off);
        }

        /// Counts non-overlapping occurrences of `needle` inside `haystack`.
        fn countSubstr(haystack: []const u8, needle: []const u8) usize {
            var total: usize = 0;
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, haystack, pos, needle)) |hit| {
                total += 1;
                pos = hit + needle.len;
            }
            return total;
        }
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "phase114a_nav_tokens");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"phase114a-nav\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/lib.cx",
        "/# Root Library Facade\n/#\n/# Exposes `probe` and `sub`.\n\npub use ./probe;\npub use ./sub;\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/sub.cx",
        "/# Intermediate Submodule Facade\n/#\n/# Owns intermediate `pkg/sub` documentation.\n\npub use ./sub/leaf;\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/sub/leaf.cx",
        "/# Leaf Module\n/#\n/# Defines `leaf_magic`.\n\n/| Returns constant 9.\npub fn leaf_magic(): u32 => 9_u32;\n",
    );

    const inactive_xor_cx =
        "/# Inactive OS File Exercising Binary XOR vs Caret Label Tokens\n" ++
        "@cfg(target.os == \"nonexistent_os\");\n\n" ++
        "pub fn xor_and_label(lhs: u32, /): u32 {\n" ++
        "    let x = lhs ^ unresolved_rhs;\n" ++
        "    return ^find for item in [1_u32, 2_u32] {\n" ++
        "        if item == x { break ^find item; }\n" ++
        "    } orelse 0_u32;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/inactive_xor.cx", inactive_xor_cx);

    const probe_cx =
        "/# Phase 11.4a Hover, Intermediate Segment, and Shadowed Label Fixture\n\n" ++
        "use cx/crypto/blake3;\n" ++
        "use pkg/sub/leaf.leaf_magic;\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n\n" ++
        "/| Runs digest, `@cfg` check, XOR, and shadowed `^outer` loop probe.\n" ++
        "@cfg(cfg.debug)\n" ++
        "pub fn run_probe(data: &[u8], xs: &[u32], ys: &[u32], /): u32 {\n" ++
        "    let digest_first = blake3.hash(data)[0] as u32;\n" ++
        "    var acc: u32 = digest_first ^ leaf_magic();\n" ++
        "    ^outer for x_val in xs {\n" ++
        "        ^outer for y_val in ys {\n" ++
        "            if y_val == 0_u32 {\n" ++
        "                break ^outer;\n" ++
        "            }\n" ++
        "            acc +%= y_val;\n" ++
        "        }\n" ++
        "        if x_val == 99_u32 {\n" ++
        "            continue ^outer;\n" ++
        "        }\n" ++
        "        if x_val == 77_u32 {\n" ++
        "            break ^outer;\n" ++
        "        }\n" ++
        "    }\n" ++
        "    return acc;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/probe.cx", probe_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const probe_path = try std.fmt.allocPrint(allocator, "{s}/src/probe.cx", .{ws_dir});
    defer allocator.free(probe_path);
    const probe_uri = try resolvePathToFileUri(allocator, io, probe_path);
    defer allocator.free(probe_uri);
    const inactive_path = try std.fmt.allocPrint(allocator, "{s}/src/inactive_xor.cx", .{ws_dir});
    defer allocator.free(inactive_path);
    const inactive_uri = try resolvePathToFileUri(allocator, io, inactive_path);
    defer allocator.free(inactive_uri);
    const sub_path = try std.fmt.allocPrint(allocator, "{s}/src/sub.cx", .{ws_dir});
    defer allocator.free(sub_path);
    const sub_uri = try resolvePathToFileUri(allocator, io, sub_path);
    defer allocator.free(sub_uri);
    const leaf_path = try std.fmt.allocPrint(allocator, "{s}/src/sub/leaf.cx", .{ws_dir});
    defer allocator.free(leaf_path);
    const leaf_uri = try resolvePathToFileUri(allocator, io, leaf_path);
    defer allocator.free(leaf_uri);

    const cx_lib_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/lib.cx");
    defer allocator.free(cx_lib_uri);
    const cx_crypto_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/crypto.cx");
    defer allocator.free(cx_crypto_uri);
    const cx_blake3_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/crypto/blake3.cx");
    defer allocator.free(cx_blake3_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, probe_uri, 1, probe_cx);
    try appendDidOpenFrame(allocator, &inbound, inactive_uri, 1, inactive_xor_cx);

    const cx_seg_pos = PosUtil.findCoord(probe_cx, "use cx/crypto/blake3;", "use ".len + 1);
    const crypto_seg_pos = PosUtil.findCoord(probe_cx, "use cx/crypto/blake3;", "use cx/".len + 2);
    const blake3_seg_pos = PosUtil.findCoord(probe_cx, "use cx/crypto/blake3;", "use cx/crypto/".len + 2);
    const sub_seg_pos = PosUtil.findCoord(probe_cx, "use pkg/sub/leaf.leaf_magic;", "use pkg/".len + 1);
    const leaf_seg_pos = PosUtil.findCoord(probe_cx, "use pkg/sub/leaf.leaf_magic;", "use pkg/sub/".len + 1);
    const cfg_ns_pos = PosUtil.findCoord(probe_cx, "@cfg(cfg.debug)", "@cfg(".len + 1);
    const blake3_expr_pos = PosUtil.findCoord(probe_cx, "blake3.hash(data)", 2);
    const outer_decl_pos = PosUtil.findCoord(probe_cx, "^outer for x_val", 2);
    const inner_decl_pos = PosUtil.findCoord(probe_cx, "^outer for y_val", 2);

    const req_list = [_][]const u8{
        // Hovers (`id: 10..16`):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, cx_seg_pos.line, cx_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, crypto_seg_pos.line, crypto_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, blake3_seg_pos.line, blake3_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, sub_seg_pos.line, sub_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, cfg_ns_pos.line, cfg_ns_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, blake3_expr_pos.line, blake3_expr_pos.character },
        ),
        // Definitions on intermediate & leaf `/` segments (`id: 20..24`):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, cx_seg_pos.line, cx_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":21,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, crypto_seg_pos.line, crypto_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":22,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, blake3_seg_pos.line, blake3_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":23,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, sub_seg_pos.line, sub_seg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":24,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ probe_uri, leaf_seg_pos.line, leaf_seg_pos.character },
        ),
        // Semantic tokens on `inactive_xor.cx` (`id: 30`):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{inactive_uri},
        ),
        // Shadowed `^outer` rename isolation (`id: 40` outer rename, `id: 41` inner rename):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"top_loop\"}}}}",
            .{ probe_uri, outer_decl_pos.line, outer_decl_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"inner_loop\"}}}}",
            .{ probe_uri, inner_decl_pos.line, inner_decl_pos.character },
        ),
    };
    defer for (req_list) |owned_req| allocator.free(owned_req);
    for (req_list) |req_str| try appendLspFrame(allocator, &inbound, req_str);
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);
    for (out.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }

    // [2] Verify hover cards contain `use …` / `@cfg(…)`, prefix `/#` docstrings, and ZERO retired `mod ` headers:
    const h_cx = findFrameByIdFragment(out.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, h_cx, "use cx\\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_cx, "mod ") == null);

    const h_crypto = findFrameByIdFragment(out.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, h_crypto, "use cx/crypto\\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_crypto, "mod ") == null);

    const h_blake3 = findFrameByIdFragment(out.frames, "\"id\":12").?;
    try std.testing.expect(std.mem.indexOf(u8, h_blake3, "use cx/crypto/blake3\\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_blake3, "mod ") == null);

    const h_sub = findFrameByIdFragment(out.frames, "\"id\":13").?;
    try std.testing.expect(std.mem.indexOf(u8, h_sub, "use pkg/sub\\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_sub, "Owns intermediate `pkg/sub` documentation.") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_sub, "Defines `leaf_magic`.") == null);
    try std.testing.expect(std.mem.indexOf(u8, h_sub, "mod ") == null);

    const h_cfg = findFrameByIdFragment(out.frames, "\"id\":14").?;
    try std.testing.expect(std.mem.indexOf(u8, h_cfg, "@cfg(cfg.<key>)") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_cfg, "mod ") == null);

    const h_b3_expr = findFrameByIdFragment(out.frames, "\"id\":15").?;
    try std.testing.expect(std.mem.indexOf(u8, h_b3_expr, "use blake3") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_b3_expr, "mod ") == null);

    // [3] Verify intermediate `/` segment `definition` jumps to each prefix `.cx` module file:
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":20").?, cx_lib_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":21").?, cx_crypto_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":22").?, cx_blake3_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":23").?, sub_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out.frames, "\"id\":24").?, leaf_uri) != null);

    // [4] Verify binary XOR `lhs ^ unresolved_rhs` NEVER emits `SEM_TOK_MACRO` (`12`), while `^find` DOES emit `18` + `12`:
    const sem_xor = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(out.frames, "\"id\":30").?,
        "\"data\":[",
    );
    defer allocator.free(sem_xor);
    const xor_rhs_coord = PosUtil.findCoord(inactive_xor_cx, "unresolved_rhs", 0);
    const caret_lbl_coord = PosUtil.findCoord(inactive_xor_cx, "^find for", 0);
    var saw_rhs_non_macro = false;
    var saw_caret_op = false;
    var saw_find_macro = false;
    {
        var cur_ln: u32 = 0;
        var cur_col: u32 = 0;
        var ti: usize = 0;
        while (ti + 5 <= sem_xor.len) : (ti += 5) {
            if (sem_xor[ti] > 0) {
                cur_ln += sem_xor[ti];
                cur_col = sem_xor[ti + 1];
            } else {
                cur_col += sem_xor[ti + 1];
            }
            const t_type = sem_xor[ti + 3];
            if (cur_ln == xor_rhs_coord.line) {
                try std.testing.expect(t_type != 12); // Zero `SEM_TOK_MACRO` anywhere on the XOR line.
                if (cur_col == xor_rhs_coord.character) {
                    try std.testing.expectEqual(@as(u32, 7), t_type); // `SEM_TOK_VARIABLE`
                    saw_rhs_non_macro = true;
                }
            }
            if (cur_ln == caret_lbl_coord.line and cur_col == caret_lbl_coord.character) {
                try std.testing.expectEqual(@as(u32, 18), t_type); // `SEM_TOK_OPERATOR` on byte-adjacent `^`.
                saw_caret_op = true;
            }
            if (cur_ln == caret_lbl_coord.line and cur_col == caret_lbl_coord.character + 1) {
                try std.testing.expectEqual(@as(u32, 12), t_type); // `SEM_TOK_MACRO` on `find`.
                saw_find_macro = true;
            }
        }
    }
    try std.testing.expect(saw_rhs_non_macro);
    try std.testing.expect(saw_caret_op);
    try std.testing.expect(saw_find_macro);

    // [5] Verify shadowed `^outer` rename isolation (outer has 3 spans; inner has 2 spans):
    const ren_outer = findFrameByIdFragment(out.frames, "\"id\":40").?;
    try std.testing.expectEqual(@as(usize, 3), PosUtil.countSubstr(ren_outer, "\"newText\":\"top_loop\""));
    const ren_inner = findFrameByIdFragment(out.frames, "\"id\":41").?;
    try std.testing.expectEqual(@as(usize, 2), PosUtil.countSubstr(ren_inner, "\"newText\":\"inner_loop\""));
}

test "test_lsp_phase114a_typehole_comments_merged_imports_e0403_code_action_will_rename_and_didchange" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const PosUtil = struct {
        /// Zero-based `(line, character)` coordinate pair for UTF-8 LSP test queries.
        const Coord = struct {
            /// Zero-based line index.
            line: u32,
            /// Zero-based UTF-8 byte column offset.
            character: u32,
        };

        /// Converts `target_byte` in `text` to a zero-based `Coord`.
        fn byteToCoord(text: []const u8, target_byte: usize) Coord {
            var line_num: u32 = 0;
            var col_num: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_num += 1;
                    col_num = 0;
                } else if (text[idx] != '\r') {
                    col_num += 1;
                }
            }
            return .{ .line = line_num, .character = col_num };
        }

        /// Locates the byte offset immediately after `needle` inside `haystack` as a zero-based `Coord`.
        fn findAfter(haystack: []const u8, needle: []const u8) Coord {
            const hit = std.mem.indexOf(u8, haystack, needle).?;
            return byteToCoord(haystack, hit + needle.len);
        }
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "phase114a_refactor_didchange");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"demo-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/lib.cx",
        "/# Demo Package Root\n\n" ++
            "pub use ./alpha;\npub use ./consumer;\npub use ./http/facade;\n" ++
            "pub use ./mir/ir;\npub use ./mir/sast/pass1;\npub use ./mir/sast/pass2;\n" ++
            "pub use ./syntax/lexer;\npub use ./syntax/parser;\n",
    );
    const alpha_cx_v1 =
        "/# Alpha Export Module\n\n" ++
        "/| Exported alpha item.\n" ++
        "@derive(Copy)\n" ++
        "pub struct AlphaItem { pub tag: u32 }\n\n" ++
        "/| Exported beta item.\n" ++
        "@derive(Copy)\n" ++
        "pub struct BetaItem { pub code: u32 }\n\n" ++
        "/| Exported helper function for `E0403` auto-import Quick Fix.\n" ++
        "pub fn zebra_helper(): u32 => 42_u32;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/alpha.cx", alpha_cx_v1);

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/mir/ir.cx",
        "/# MIR Instruction Definitions\n\n/| Single instruction.\n@derive(Copy)\npub struct Inst { pub op: u32 }\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/mir/sast/pass1.cx",
        "/# SAST Pass 1\n\n/| Loan record.\n@derive(Copy)\npub struct Loan { pub id: u32 }\n",
    );
    const pass2_cx =
        "/# SAST Pass 2\n\n" ++
        "use ../ir.Inst;\n" ++
        "use ./pass1.Loan;\n\n" ++
        "/| Verifies loan and instruction.\n" ++
        "pub fn verify_pass2(inst: Inst, loan: Loan, /): u32 => inst.op +| loan.id;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/mir/sast/pass2.cx", pass2_cx);

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/syntax/lexer.cx",
        "/# Lexer Module\n\n/| Returns token seed.\npub fn next_seed(): u32 => 5_u32;\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/http/codec.cx",
        "/# HTTP Wire Codec\n\n/| Encodes frame tag.\npub fn encode_tag(): u32 => 11_u32;\n",
    );
    const facade_cx =
        "/# HTTP Public Facade\n\n" ++
        "pub use ./codec.encode_tag;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/http/facade.cx", facade_cx);

    const parser_cx =
        "/# Syntax Parser Module\n\n" ++
        "use pkg/http/codec.encode_tag;\n" ++
        "use pkg/mir/sast/pass2.verify_pass2;\n" ++
        "use ./lexer;\n\n" ++
        "/| Runs parser driver.\n" ++
        "pub fn run_parser(): u32 => lexer.next_seed() +| encode_tag();\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/syntax/parser.cx", parser_cx);

    const consumer_cx_v1 =
        "/# Consumer Fixture for Completions, Merged Imports, and `didChange`\n\n" ++
        "use cx/fs & .File;\n\n" ++
        "use ./alpha.BetaItem;\n\n" ++
        "// Line comment with triggers : / @ . ^ Alpha\n" ++
        "/| Evaluates `:=` pattern sub-binding and `^find` search loop.\n" ++
        "pub fn eval_consumer(items: &[u32], opt: u32?, _alias_f: &fs.File?, _sym_f: &File?, /): u32 {\n" ++
        "    let base_b = BetaItem { code: 3_u32 };\n" ++
        "    let found = ^find for entry in items {\n" ++
        "        if entry > base_b.code {\n" ++
        "            break ^find entry;\n" ++
        "        }\n" ++
        "    } orelse 0_u32;\n" ++
        "    return match opt {\n" ++
        "        whole := .Some(val) where val > 0_u32 => if whole is .Some(inner) => inner +| found else found,\n" ++
        "        _ => found,\n" ++
        "    };\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/consumer.cx", consumer_cx_v1);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const alpha_path = try std.fmt.allocPrint(allocator, "{s}/src/alpha.cx", .{ws_dir});
    defer allocator.free(alpha_path);
    const alpha_uri = try resolvePathToFileUri(allocator, io, alpha_path);
    defer allocator.free(alpha_uri);
    const consumer_path = try std.fmt.allocPrint(allocator, "{s}/src/consumer.cx", .{ws_dir});
    defer allocator.free(consumer_path);
    const consumer_uri = try resolvePathToFileUri(allocator, io, consumer_path);
    defer allocator.free(consumer_uri);
    const pass2_path = try std.fmt.allocPrint(allocator, "{s}/src/mir/sast/pass2.cx", .{ws_dir});
    defer allocator.free(pass2_path);
    const pass2_uri = try resolvePathToFileUri(allocator, io, pass2_path);
    defer allocator.free(pass2_uri);
    const parser_path = try std.fmt.allocPrint(allocator, "{s}/src/syntax/parser.cx", .{ws_dir});
    defer allocator.free(parser_path);
    const parser_uri = try resolvePathToFileUri(allocator, io, parser_path);
    defer allocator.free(parser_uri);
    const facade_path = try std.fmt.allocPrint(allocator, "{s}/src/http/facade.cx", .{ws_dir});
    defer allocator.free(facade_path);
    const facade_uri = try resolvePathToFileUri(allocator, io, facade_path);
    defer allocator.free(facade_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initialize (`willRename` advertises both `file` & `folder`), `didOpen`, and verify clean baseline diagnostics:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_1, init_req);
    }
    try appendLspFrame(allocator, &turn_1, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &turn_1, alpha_uri, 1, alpha_cx_v1);
    try appendDidOpenFrame(allocator, &turn_1, consumer_uri, 1, consumer_cx_v1);
    try appendDidOpenFrame(allocator, &turn_1, pass2_uri, 1, pass2_cx);
    try appendDidOpenFrame(allocator, &turn_1, parser_uri, 1, parser_cx);
    try appendDidOpenFrame(allocator, &turn_1, facade_uri, 1, facade_cx);
    {
        const diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        );
        defer allocator.free(diag_req);
        try appendLspFrame(allocator, &turn_1, diag_req);
    }

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    const init_frame = findFrameByIdFragment(out_1.frames, "\"id\":1").?;
    try std.testing.expect(std.mem.indexOf(u8, init_frame, "\"matches\":\"file\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, init_frame, "\"matches\":\"folder\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":2").?, "\"items\":[]") != null);

    // [2] Verify `:` `TypeHole` completions (`[T: `, `struct Box[K: Equatable, V: `, `test "…"(x: `, `: &mut `,
    // `: own `, `: &mut @soa [`), comment trivia suppression (`//`, `/|`, `/#`), merged `ImportMap` edits, and `E0403` `codeAction`:
    const comp_scratch_cx =
        "/# Module doc comment completion probe /# use cx/\n" ++
        "/| Item doc comment completion probe : @attr\n" ++
        "use cx/fs & .File;\n\n" ++
        "use ./alpha.BetaItem;\n\n" ++
        "// Line comment completion probe : Alpha\n" ++
        "fn probe_zebra() {\n" ++
        "    let z_val = zebra_helper();\n" ++
        "}\n" ++
        "struct Pair[K: Equatable, V: ] { pub val: u32 }\n" ++
        "fn sort_items[T: ](buf: &mut , owned: own , soa_v: &mut @soa [) {\n" ++
        "    let a = Alpha\n" ++
        "    let d = DirEnt\n" ++
        "}\n" ++
        "test \"param prop\"(seed: ) {}\n";

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);
    {
        var full_change = std.Io.Writer.Allocating.init(allocator);
        defer full_change.deinit();
        try full_change.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&full_change.writer, consumer_uri);
        try full_change.writer.writeAll(",\"version\":2},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&full_change.writer, comp_scratch_cx);
        try full_change.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_2, full_change.written());
    }

    const pos_mod_doc = PosUtil.findAfter(comp_scratch_cx, "/# Module doc comment completion probe /# use cx/");
    const pos_item_doc = PosUtil.findAfter(comp_scratch_cx, "/| Item doc comment completion probe : @attr");
    const pos_line_cmt = PosUtil.findAfter(comp_scratch_cx, "// Line comment completion probe : Alpha");
    const pos_struct_bound = PosUtil.findAfter(comp_scratch_cx, "struct Pair[K: Equatable, V: ");
    const pos_fn_bound = PosUtil.findAfter(comp_scratch_cx, "fn sort_items[T: ");
    const pos_amp_mut = PosUtil.findAfter(comp_scratch_cx, "(buf: &mut ");
    const pos_own_ty = PosUtil.findAfter(comp_scratch_cx, "owned: own ");
    const pos_soa_ty = PosUtil.findAfter(comp_scratch_cx, "soa_v: &mut @soa [");
    const pos_test_param = PosUtil.findAfter(comp_scratch_cx, "test \"param prop\"(seed: ");
    const pos_alpha_imp = PosUtil.findAfter(comp_scratch_cx, "let a = Alpha");
    const pos_dirent_imp = PosUtil.findAfter(comp_scratch_cx, "let d = DirEnt");
    const pos_zebra_start = PosUtil.findAfter(comp_scratch_cx, "let z_val = ");
    const pos_zebra_end = PosUtil.findAfter(comp_scratch_cx, "let z_val = zebra_helper");

    const comp_coords = [_]PosUtil.Coord{
        pos_mod_doc, // `id 10` -> empty (`/#`).
        pos_item_doc, // `id 11` -> empty (`/|`).
        pos_line_cmt, // `id 12` -> empty (`//`).
        pos_struct_bound, // `id 13` -> `TypeHole` (`Equatable`, `BetaItem`, no `zebra_helper`).
        pos_fn_bound, // `id 14` -> `TypeHole`.
        pos_amp_mut, // `id 15` -> `TypeHole` (`: &mut `).
        pos_own_ty, // `id 16` -> `TypeHole` (`: own `).
        pos_soa_ty, // `id 17` -> `TypeHole` (`: &mut @soa [`).
        pos_test_param, // `id 18` -> `TypeHole` (`test "…"(seed: `).
        pos_alpha_imp, // `id 19` -> merged `{AlphaItem, BetaItem}`.
        pos_dirent_imp, // `id 20` -> merged `{DirEntry, File}` preserving `as fs`.
    };
    for (comp_coords, 0..) |coord, idx| {
        const req_str = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 10 + idx, consumer_uri, coord.line, coord.character },
        );
        defer allocator.free(req_str);
        try appendLspFrame(allocator, &turn_2, req_str);
    }
    {
        const ca_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":25,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"context\":{{\"diagnostics\":[]}}}}}}",
            .{ consumer_uri, pos_zebra_start.line, pos_zebra_start.character, pos_zebra_end.line, pos_zebra_end.character },
        );
        defer allocator.free(ca_req);
        try appendLspFrame(allocator, &turn_2, ca_req);
    }

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    for (out_2.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }

    // Comment trivia completions (`id 10..12`) are completely suppressed:
    for ([_][]const u8{ "\"id\":10", "\"id\":11", "\"id\":12" }) |cmt_id| {
        try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_2.frames, cmt_id).?, "\"items\":[]") != null);
    }
    // All 6 `:` `TypeHole` contexts (`id 13..18`) offer types (`BetaItem`, `u32`) and exclude value functions (`zebra_helper`):
    for ([_][]const u8{ "\"id\":13", "\"id\":14", "\"id\":15", "\"id\":16", "\"id\":17", "\"id\":18" }) |th_id| {
        const th_frame = findFrameByIdFragment(out_2.frames, th_id).?;
        try std.testing.expect(std.mem.indexOf(u8, th_frame, "\"label\":\"BetaItem\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, th_frame, "\"label\":\"u32\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, th_frame, "\"label\":\"zebra_helper\"") == null);
    }
    // `ImportMap` completion merges `AlphaItem` into `{AlphaItem, BetaItem}` and `DirEntry` into `{DirEntry, File}`:
    const alpha_comp = findFrameByIdFragment(out_2.frames, "\"id\":19").?;
    try std.testing.expect(std.mem.indexOf(u8, alpha_comp, "\"newText\":\"{AlphaItem, BetaItem}\"") != null);
    const dirent_comp = findFrameByIdFragment(out_2.frames, "\"id\":20").?;
    try std.testing.expect(std.mem.indexOf(u8, dirent_comp, "\"newText\":\"{DirEntry, File}\"") != null);

    // `E0403` `codeAction` offers `"Import \`zebra_helper\` from \`./alpha\`"` merging into `{BetaItem, zebra_helper}`:
    const ca_frame = findFrameByIdFragment(out_2.frames, "\"id\":25").?;
    try std.testing.expect(std.mem.indexOf(u8, ca_frame, "Import `zebra_helper` from `./alpha`") != null);
    try std.testing.expect(std.mem.indexOf(u8, ca_frame, "\"newText\":\"{BetaItem, zebra_helper}\"") != null);

    // [3] Verify `workspace/willRenameFiles` folder move, sibling-descent `../`, `**/internal/**` jailing, & bare `as old`:
    const old_sast_dir_uri = try std.fmt.allocPrint(allocator, "{s}/src/mir/sast", .{ws_uri});
    defer allocator.free(old_sast_dir_uri);
    const new_sast_dir_uri = try std.fmt.allocPrint(allocator, "{s}/src/mir/borrow_check", .{ws_uri});
    defer allocator.free(new_sast_dir_uri);

    const old_ir_uri = try std.fmt.allocPrint(allocator, "{s}/src/mir/ir.cx", .{ws_uri});
    defer allocator.free(old_ir_uri);
    const new_ir_uri = try std.fmt.allocPrint(allocator, "{s}/src/mir/opt/inline.cx", .{ws_uri});
    defer allocator.free(new_ir_uri);

    const old_codec_uri = try std.fmt.allocPrint(allocator, "{s}/src/http/codec.cx", .{ws_uri});
    defer allocator.free(old_codec_uri);
    const jailed_codec_uri = try std.fmt.allocPrint(allocator, "{s}/src/http/internal/codec.cx", .{ws_uri});
    defer allocator.free(jailed_codec_uri);

    const old_lexer_uri = try std.fmt.allocPrint(allocator, "{s}/src/syntax/lexer.cx", .{ws_uri});
    defer allocator.free(old_lexer_uri);
    const new_lexer_uri = try std.fmt.allocPrint(allocator, "{s}/src/syntax/scanner.cx", .{ws_uri});
    defer allocator.free(new_lexer_uri);

    var turn_3: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_3.deinit(allocator);
    // Restore clean `consumer_cx_v1` at `version: 3` prior to `willRenameFiles` and ranged `didChange` sweeps:
    {
        var restore_v3 = std.Io.Writer.Allocating.init(allocator);
        defer restore_v3.deinit();
        try restore_v3.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&restore_v3.writer, consumer_uri);
        try restore_v3.writer.writeAll(",\"version\":3},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&restore_v3.writer, consumer_cx_v1);
        try restore_v3.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_3, restore_v3.written());
    }

    const will_rename_reqs = [_][]const u8{
        // `id 30`; Folder move `src/mir/sast` -> `src/mir/borrow_check`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"workspace/willRenameFiles\",\"params\":{{" ++
                "\"files\":[{{\"oldUri\":\"{s}\",\"newUri\":\"{s}\"}}]}}}}",
            .{ old_sast_dir_uri, new_sast_dir_uri },
        ),
        // `id 31`; Sibling-descent move `src/mir/ir.cx` -> `src/mir/opt/inline.cx` (`../opt/inline` in `pass2.cx`):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":31,\"method\":\"workspace/willRenameFiles\",\"params\":{{" ++
                "\"files\":[{{\"oldUri\":\"{s}\",\"newUri\":\"{s}\"}}]}}}}",
            .{ old_ir_uri, new_ir_uri },
        ),
        // `id 32`; Move `src/http/codec.cx` into jail `src/http/internal/codec.cx`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":32,\"method\":\"workspace/willRenameFiles\",\"params\":{{" ++
                "\"files\":[{{\"oldUri\":\"{s}\",\"newUri\":\"{s}\"}}]}}}}",
            .{ old_codec_uri, jailed_codec_uri },
        ),
        // `id 33`; Rename `src/syntax/lexer.cx` -> `src/syntax/scanner.cx` (bare `use ./lexer;` -> `./scanner as lexer`):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":33,\"method\":\"workspace/willRenameFiles\",\"params\":{{" ++
                "\"files\":[{{\"oldUri\":\"{s}\",\"newUri\":\"{s}\"}}]}}}}",
            .{ old_lexer_uri, new_lexer_uri },
        ),
    };
    defer for (will_rename_reqs) |owned_wr| allocator.free(owned_wr);
    for (will_rename_reqs) |wr_str| try appendLspFrame(allocator, &turn_3, wr_str);

    var out_3 = try executeSessionTranscript(allocator, &session, turn_3.items);
    defer out_3.deinit(allocator);

    // Folder move (`id 30`); `pass2.cx` untouched, `parser.cx` rewritten to `"pkg/mir/borrow_check/pass2"` (NEVER `demo_pkg/`):
    const wr_folder = findFrameByIdFragment(out_3.frames, "\"id\":30").?;
    try std.testing.expect(std.mem.indexOf(u8, wr_folder, pass2_uri) == null);
    try std.testing.expect(std.mem.indexOf(u8, wr_folder, "\"newText\":\"pkg/mir/borrow_check/pass2\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, wr_folder, "demo_pkg/") == null);

    // Sibling-descent move (`id 31`); `pass2.cx` rewritten to `W0216`-clean `"../opt/inline"`:
    const wr_sib = findFrameByIdFragment(out_3.frames, "\"id\":31").?;
    try std.testing.expect(std.mem.indexOf(u8, wr_sib, "\"newText\":\"../opt/inline\"") != null);

    // `**/internal/**` jailing (`id 32`); `http/facade.cx` rewritten to `"./internal/codec"`, outside `syntax/parser.cx` skipped:
    const wr_jail = findFrameByIdFragment(out_3.frames, "\"id\":32").?;
    try std.testing.expect(std.mem.indexOf(u8, wr_jail, facade_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, wr_jail, "\"newText\":\"./internal/codec\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, wr_jail, parser_uri) == null);

    // Bare module rename (`id 33`); `parser.cx`'s `use ./lexer;` rewritten to `"./scanner as lexer"`:
    const wr_bare = findFrameByIdFragment(out_3.frames, "\"id\":33").?;
    try std.testing.expect(std.mem.indexOf(u8, wr_bare, parser_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, wr_bare, "\"newText\":\"./scanner as lexer\"") != null);

    // [4] Multi-step ranged `textDocument/didChange` break-and-restore across `/` `use` headers, `^label` loops, & `:=` patterns:
    const use_needle = "alpha";
    const use_off = std.mem.indexOf(u8, consumer_cx_v1, "use ./alpha.BetaItem;").? + "use ./".len;
    const use_start = PosUtil.byteToCoord(consumer_cx_v1, use_off);
    const use_end = PosUtil.byteToCoord(consumer_cx_v1, use_off + use_needle.len);

    const lbl_needle = "^find";
    const lbl_off = std.mem.indexOf(u8, consumer_cx_v1, "break ^find entry;").? + "break ".len;
    const lbl_start = PosUtil.byteToCoord(consumer_cx_v1, lbl_off);
    const lbl_end = PosUtil.byteToCoord(consumer_cx_v1, lbl_off + lbl_needle.len);

    const pat_needle = ".Some(val) where val > 0_u32";
    const pat_off = std.mem.indexOf(u8, consumer_cx_v1, pat_needle).?;
    const pat_start = PosUtil.byteToCoord(consumer_cx_v1, pat_off);
    const pat_end = PosUtil.byteToCoord(consumer_cx_v1, pat_off + pat_needle.len);

    const hover_probe_pos = PosUtil.findAfter(consumer_cx_v1, "let base_b = Beta");

    var turn_4: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_4.deinit(allocator);
    const didchange_frames = [_][]const u8{
        // Baseline `semanticTokens/full` (`id 40`):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        // Step A (`v4` break `/` `use` header -> `use ./;`, query diag+sem+hover, `v5` restore -> `0` diags):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":4}},\"contentChanges\":[{{\"range\":{{" ++
                "\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{ consumer_uri, use_start.line, use_start.character, use_end.line, use_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":5}},\"contentChanges\":[{{\"range\":{{" ++
                "\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{ consumer_uri, use_start.line, use_start.character, use_start.line, use_start.character, use_needle },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":43,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        // Step B (`v6` break `^label` target -> `break ^missing entry;`, query diag+hover+sem, `v7` restore -> `0` diags):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":6}},\"contentChanges\":[{{\"range\":{{" ++
                "\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"^missing\"}}]}}}}",
            .{ consumer_uri, lbl_start.line, lbl_start.character, lbl_end.line, lbl_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":44,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":45,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ consumer_uri, hover_probe_pos.line, hover_probe_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":7}},\"contentChanges\":[{{\"range\":{{" ++
                "\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{ consumer_uri, lbl_start.line, lbl_start.character, lbl_start.line, lbl_start.character + "^missing".len, lbl_needle },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":46,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        // Step C (`v8` break `:=` pattern sub-binding -> `whole := =>`, query diag+sem+hover, `v9` restore -> `0` diags):
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":8}},\"contentChanges\":[{{\"range\":{{" ++
                "\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{ consumer_uri, pat_start.line, pat_start.character, pat_end.line, pat_end.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":47,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":48,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":9}},\"contentChanges\":[{{\"range\":{{" ++
                "\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"{s}\"}}]}}}}",
            .{ consumer_uri, pat_start.line, pat_start.character, pat_start.line, pat_start.character, pat_needle },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":49,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{consumer_uri},
        ),
    };
    defer for (didchange_frames) |owned_dc| allocator.free(owned_dc);
    for (didchange_frames) |dc_str| try appendLspFrame(allocator, &turn_4, dc_str);
    try appendLspFrame(allocator, &turn_4, "{\"jsonrpc\":\"2.0\",\"id\":50,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_4, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_4 = try executeSessionTranscript(allocator, &session, turn_4.items);
    defer out_4.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_4.exit_code);
    for (out_4.frames) |frame| {
        try std.testing.expect(std.mem.indexOf(u8, frame, "-32603") == null);
    }

    // Verify broken states emit diagnostics and restored states return cleanly to `0` diagnostics:
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":41").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":43").?, "\"items\":[]") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":44").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":45").?, "pub struct BetaItem") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":46").?, "\"items\":[]") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":47").?, "\"items\":[{") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_4.frames, "\"id\":49").?, "\"items\":[]") != null);
}

test "test_lsp_hover_latex_math_fmt_string_escapes_and_unused_binder_spans" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const uri = "file:///C%3A/virt/hover_math_unused.cx";
    const src =
        "/| Lookup table indexed in $O(1)$ and sorted in $O(N \\log N)$ for $0 \\le x_i < 2^{64} - 1$.\n" ++
        "/| Preserves `$HOME/.cache` and $100 and $200 prices.\n" ++
        "/| $$E = mc^2$$\n" ++
        "pub fn probe(_unused_param: i32, active_val: i32): i32 {\n" ++
        "    let _old_a0: i32 = active_val + 1;\n" ++
        "    let _unused_local: i32 = _old_a0 * 2;\n" ++
        "    _ = f\"failed\\n{{tag}}={_old_a0}\";\n" ++
        "    return _old_a0;\n" ++
        "}\n" ++
        "/| Prototype trait verifying bodyless trait parameters are never marked unused.\n" ++
        "pub trait SampleProto {\n" ++
        "    /| Prototype operation.\n" ++
        "    fn proto_op(_proto_arg: i32): i32;\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, uri, 1, src);

    // `#2` Hover on `probe` (`line 3, character 8`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"file:///C%3A/virt/hover_math_unused.cx\"},\"position\":{\"line\":3,\"character\":8}}}",
    );
    // `#3` `semanticTokens/full`:
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///C%3A/virt/hover_math_unused.cx\"}}}",
    );
    // `#4` Pull `textDocument/diagnostic`:
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{\"textDocument\":{\"uri\":\"file:///C%3A/virt/hover_math_unused.cx\"}}}",
    );
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // [1] Verify LaTeX math formatting and code/currency immunity in hover response:
    const hover_frame = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "<i>O</i>(1)") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "<i>O</i>(<i>N</i> log <i>N</i>)") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "0 ≤ <i>x</i><sub><i>i</i></sub> &lt; 2<sup>64</sup> − 1") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "`$HOME/.cache`") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "$100 and $200") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "<i>E</i> = <i>mc</i><sup>2</sup>") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_frame, "$O(1)$") == null);

    // [2] Verify `_ = f"failed\n{{tag}}={_old_a0}";` on line 6:
    //     - `f` at col 8 has NO `SEM_TOK_OPERATOR` (`18`) override,
    //     - `"failed` is `[9..16)` (`len = 7`), `\n{{` at `[16..20)` is skipped (`\n` `[16..18)`, `{{` `[18..20)`),
    //       `tag` is `[20..23)` (`len = 3`), `}}` at `[23..25)` is skipped, `=` is `[25..26)` (`len = 1`)!
    const sem_tokens = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":3").?,
        "\"data\":[",
    );
    defer allocator.free(sem_tokens);

    var cur_line: u32 = 0;
    var cur_col: u32 = 0;
    var saw_prefix_f_token = false;
    var saw_split_before_escape = false;
    var saw_split_between_escapes = false;
    var saw_escape_overpainted = false;
    var idx: usize = 0;
    while (idx + 4 < sem_tokens.len) : (idx += 5) {
        const d_line = sem_tokens[idx];
        const d_col = sem_tokens[idx + 1];
        const tok_len = sem_tokens[idx + 2];
        const tok_type = sem_tokens[idx + 3];
        if (d_line > 0) {
            cur_line += d_line;
            cur_col = d_col;
        } else {
            cur_col += d_col;
        }
        if (cur_line == 6) {
            if (cur_col == 8) saw_prefix_f_token = true;
            if (cur_col == 9 and tok_len == 7 and tok_type == 16) saw_split_before_escape = true;
            if (cur_col == 20 and tok_len == 3 and tok_type == 16) saw_split_between_escapes = true;
            // Escape bytes `[16..20)` (`\n{{`) and `[23..25)` (`}}`) must not be covered by `SEM_TOK_STRING` (`16`):
            if (tok_type == 16 and ((cur_col < 20 and cur_col + tok_len > 16) or (cur_col < 25 and cur_col + tok_len > 23))) {
                saw_escape_overpainted = true;
            }
        }
    }
    try std.testing.expect(!saw_prefix_f_token);
    try std.testing.expect(saw_split_before_escape);
    try std.testing.expect(saw_split_between_escapes);
    try std.testing.expect(!saw_escape_overpainted);

    // [3] Verify `"unusedRanges"` includes `_unused_param` (`line 3, col 13..26`) and `_unused_local` (`line 5, col 8..21`),
    //     while omitting used `_old_a0` (`line 4`) and prototype `_proto_arg` (`line 12`), with `0` diagnostics (`"items":[]`):
    const diag_frame = findFrameByIdFragment(outcome.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"items\":[]") != null);
    const unused_needle = "\"unusedRanges\":";
    const unused_off = std.mem.indexOf(u8, diag_frame, unused_needle).?;
    try std.testing.expectEqualStrings(
        "\"unusedRanges\":[{\"start\":{\"line\":3,\"character\":13},\"end\":{\"line\":3,\"character\":26}}," ++
            "{\"start\":{\"line\":5,\"character\":8},\"end\":{\"line\":5,\"character\":21}}]}",
        diag_frame[unused_off .. diag_frame.len - 1],
    );
}

test "test_lsp_source_fix_all_save_convergence_and_w0124_line_too_long" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const uri = "file:///C%3A/virt/fix_all_save.cx";
    const long_comment = "// " ++ &@as([155]u8, @splat('w')) ++ ".\n";
    const doc_text =
        long_comment ++
        "// Spec link: https://corex-lang.org/specs/" ++ &@as([140]u8, @splat('u')) ++ "\n" ++
        "pub fn greet(name: str, flag: bool): str {\n" ++
        "    let _banner = f#\"static\"#;\n" ++
        "    if (flag == true) {\n" ++
        "        _ = f#\"hi {name}\"#;\n" ++
        "        return name;\n" ++
        "    }\n" ++
        "    return \"idle\";\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, uri, 1, doc_text);

    // [1] Request `textDocument/diagnostic` to verify `W0124/line-too-long` fires on line 0 (`long_comment`)
    //     while exempting line 1 (`https://…` URL comment):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"" ++ uri ++ "\"}}}",
    );

    // [2] Request `source.fixAll.corex` (simulating `editor.codeActionsOnSave` on `Ctrl+S`):
    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/codeAction\",\"params\":{" ++
            "\"textDocument\":{\"uri\":\"" ++ uri ++ "\"}," ++
            "\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":10,\"character\":0}}," ++
            "\"context\":{\"only\":[\"source.fixAll.corex\"],\"diagnostics\":[]}}}",
    );

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    const init_frame = findFrameByIdFragment(outcome.frames, "\"id\":1").?;
    try std.testing.expect(std.mem.indexOf(u8, init_frame, "\"source.fixAll.corex\"") != null);

    const diag_frame = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "W0121/needless-raw-string-hashes") != null);
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "W0124/line-too-long") != null);
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"tags\":[1]") == null);
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"line\":0,\"character\":150") != null);
    try std.testing.expect(std.mem.indexOf(u8, diag_frame, "\"line\":1,\"character\":150") == null);

    // Verify `source.fixAll.corex` converges `f#"static"#` -> `"static"` (2-pass `W0121` + `W0119`),
    // `if (flag == true)` -> `if flag` (2-pass `W0202` + `W0407`), and `f#"hi {name}"#` -> `f"hi {name}"` (`W0121`):
    const fix_frame = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, fix_frame, "\"kind\":\"source.fixAll.corex\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix_frame, "\\\"static\\\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix_frame, "if flag") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix_frame, "f\\\"hi {name}\\\"") != null);
}

test "test_lsp_phase11_4b_hover_navigation_completions_quickfixes_and_sw035_unused_ranges" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const Pos = struct {
        const LineChar = struct {
            line: u32,
            character: u32,
        };

        fn byteToLineChar(text: []const u8, target_byte: usize) LineChar {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }

        fn locate(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToLineChar(haystack, hit_idx + inner_offset);
        }
    };

    const clean_uri = "file:///C%3A/virt/phase11_4b_clean.cx";
    const clean_src =
        "pub trait Read {\n" ++
        "    fn read_byte(&mut self): u8;\n" ++
        "}\n\n" ++
        "pub trait Write {\n" ++
        "    fn write_byte(&mut self, byte_val: u8);\n" ++
        "}\n\n" ++
        "extern \"C\" {\n" ++
        "    @trusted\n" ++
        "    pub let SSL_VER: *u8;\n\n" ++
        "    pub var errno_slot: i32;\n" ++
        "}\n\n" ++
        "pub bit_field Pte: u64 {\n" ++
        "    pub present: bool,\n" ++
        "    _: 3 = 0,\n" ++
        "    pub delta: i16[6],\n" ++
        "    _: 2 = 0x2,\n" ++
        "    pub phys_pfn: u64[40],\n" ++
        "    _: 12 = 0,\n" ++
        "}\n\n" ++
        "@repr(transparent)\n" ++
        "pub struct WatchId(pub(pkg) u32);\n\n" ++
        "pub fn inspect_clean(duplex: &mut dyn (Read & Write), seed: u32): u64 {\n" ++
        "    let wid: WatchId = WatchId(seed);\n" ++
        "    let raw_watch = wid.0;\n" ++
        "    let reified_val: @Type(@type_info[u64]().id) = raw_watch as u64;\n" ++
        "    _ = duplex;\n" ++
        "    return reified_val;\n" ++
        "}\n";

    const comp_uri = "file:///C%3A/virt/phase11_4b_completions.cx";
    const comp_src =
        "pub trait Read {\n" ++
        "    fn read_byte(&mut self): u8;\n" ++
        "}\n\n" ++
        "pub trait Write {\n" ++
        "    fn write_byte(&mut self, byte_val: u8);\n" ++
        "}\n\n" ++
        "pub fn probe_completions(\n" ++
        "    raw_ptr: *u32,\n" ++
        "    var opt_val: u32?,\n" ++
        "    ro_ints: &[u32],\n" ++
        "    rw_bytes: &mut [u8],\n" ++
        "    duplex: &mut dyn (Read & Write),\n" ++
        ") {\n" ++
        "    raw_ptr.;\n" ++
        "    (*u32).;\n" ++
        "    opt_val.;\n" ++
        "    ro_ints.;\n" ++
        "    rw_bytes.;\n" ++
        "    duplex.;\n" ++
        "    let null_ptr: *u32 = .;\n" ++
        "    unsafe { _ = @atomic_load(raw_ptr, .); }\n" ++
        "    _ = null_ptr;\n" ++
        "}\n";

    const qf_uri = "file:///C%3A/virt/phase11_4b_quickfixes.cx";
    const qf_src =
        "pub bit_field FullByte: u8 {\n" ++
        "    pub raw: u8[8],\n" ++
        "}\n\n" ++
        "@linear\n" ++
        "pub struct OwnedBuf {\n" ++
        "    pub len: usize,\n" ++
        "}\n\n" ++
        "pub enum Carrier {\n" ++
        "    Held(OwnedBuf),\n" ++
        "}\n\n" ++
        "pub fn try_narrow_int(val_u32: u32): u8? {\n" ++
        "    let bad_narrow = val_u32 as u8;\n" ++
        "    return .Some(bad_narrow);\n" ++
        "}\n\n" ++
        "pub fn clamp_float(gain_f64: f64): u8 {\n" ++
        "    return gain_f64 as u8;\n" ++
        "}\n\n" ++
        "pub fn borrow_match_fix(ref_carrier: &Carrier): usize {\n" ++
        "    return match ref_carrier {\n" ++
        "        .Held(buf) => buf.len,\n" ++
        "    };\n" ++
        "}\n\n" ++
        "pub fn missing_return_fix(seed_val: u32): u32 {\n" ++
        "    seed_val + 1_u32\n" ++
        "}\n\n" ++
        "pub fn ptr_and_lint_fixes(raw_ptr: *u32): usize {\n" ++
        "    let _retyped = raw_ptr as *u8;\n" ++
        "    return raw_ptr as usize;\n" ++
        "}\n";

    const warn_qf_uri = "file:///C%3A/virt/phase11_4b_warn_quickfixes.cx";
    const warn_qf_src =
        "@attribute_schema(targets: .Struct)\n" ++
        "pub struct RouteAttr {\n" ++
        "    pub tag: u32? = .None,\n" ++
        "}\n\n" ++
        "@route(tag: .Some(5_u32))\n" ++
        "pub struct TaggedItem {\n" ++
        "    pub val: u32,\n" ++
        "}\n\n" ++
        "pub bit_field FullByte: u8 {\n" ++
        "    pub raw: u8[8],\n" ++
        "}\n\n" ++
        "pub fn lint_warn_fixes(byte_in: u8): u32 {\n" ++
        "    let id_cast = 5_u32 as% u32;\n" ++
        "    let wide_cast = byte_in as% u32;\n" ++
        "    return id_cast +| wide_cast;\n" ++
        "}\n";

    const syntax_qf_uri = "file:///C%3A/virt/phase11_4b_syntax_quickfixes.cx";
    const syntax_qf_src =
        "extern \"C\" {\n" ++
        "    static mut c_errno: i32;\n" ++
        "}\n\n" ++
        "pub bit_field RetiredReg: u8 {\n" ++
        "    pub mode: u8 | 3,\n" ++
        "}\n\n" ++
        "pub fn bad_spaced_cast[T: Copy + Clone](val: i32, _dup: T): u8 {\n" ++
        "    return val as % u8;\n" ++
        "}\n";

    const unused_uri = "file:///C%3A/virt/phase11_4b_sw035_unused.cx";
    const unused_src =
        "/# Padding header ensuring file byte offsets stay far above sub-parser wrapper offset 21.\n" ++
        "/# Second header line for coordinate separation.\n\n" ++
        "fn consume_u32(val: u32): u32 => val;\n\n" ++
        "pub fn check_sw035_unused(flag: bool) {\n" ++
        "    let msg = f\"hdr={unused_hole: u32 := 42_u32:04} ok={used_hole := 7_u32}:{used_hole}\";\n" ++
        "    let _and_res = (unused_chain := flag) and true;\n" ++
        "    let _match_res = match (unused_scrut := 9_u32) {\n" ++
        "        _ => 0_u32,\n" ++
        "    };\n" ++
        "    let _call_res = consume_u32((unused_arg_bind := 5_u32));\n" ++
        "    _ = msg;\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, clean_uri, 1, clean_src);
    try appendDidOpenFrame(allocator, &inbound, comp_uri, 1, comp_src);
    try appendDidOpenFrame(allocator, &inbound, qf_uri, 1, qf_src);
    try appendDidOpenFrame(allocator, &inbound, warn_qf_uri, 1, warn_qf_src);
    try appendDidOpenFrame(allocator, &inbound, syntax_qf_uri, 1, syntax_qf_src);
    try appendDidOpenFrame(allocator, &inbound, unused_uri, 1, unused_src);

    // [1] Hover, definition, references, prepareRename, and rename requests on `clean_uri`:
    const pte_pos = Pos.locate(clean_src, "Pte: u64", 1);
    const pfn_pos = Pos.locate(clean_src, "phys_pfn: u64[40]", 2);
    const pad_pos = Pos.locate(clean_src, "_: 3 = 0", 0);
    const ctor_pos = Pos.locate(clean_src, "WatchId(seed)", 2);
    const proj_zero_pos = Pos.locate(clean_src, "wid.0", 4);
    const reified_pos = Pos.locate(clean_src, "@Type(@type_info", 2);
    const duplex_pos = Pos.locate(clean_src, "duplex: &mut dyn", 2);
    const ssl_ver_pos = Pos.locate(clean_src, "SSL_VER: *u8", 2);
    const errno_pos = Pos.locate(clean_src, "errno_slot: i32", 2);

    const PosRpc = struct {
        fn posReq(
            alloc: std.mem.Allocator,
            req_id: u32,
            method: []const u8,
            doc_uri: []const u8,
            pos: Pos.LineChar,
            tail: []const u8,
        ) ![]u8 {
            return std.fmt.allocPrint(
                alloc,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"{s}\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
                    "\"position\":{{\"line\":{d},\"character\":{d}}}{s}}}}}",
                .{ req_id, method, doc_uri, pos.line, pos.character, tail },
            );
        }
        fn codeActionReq(
            alloc: std.mem.Allocator,
            req_id: u32,
            doc_uri: []const u8,
            start_pos: Pos.LineChar,
            end_pos: Pos.LineChar,
        ) ![]u8 {
            return std.fmt.allocPrint(
                alloc,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/codeAction\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
                    "\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                    "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"context\":{{\"diagnostics\":[]}}}}}}",
                .{ req_id, doc_uri, start_pos.line, start_pos.character, end_pos.line, end_pos.character },
            );
        }
    };

    const req_batch = [_][]u8{
        try PosRpc.posReq(allocator, 10, "textDocument/hover", clean_uri, pte_pos, ""),
        try PosRpc.posReq(allocator, 11, "textDocument/hover", clean_uri, pfn_pos, ""),
        try PosRpc.posReq(allocator, 12, "textDocument/hover", clean_uri, pad_pos, ""),
        try PosRpc.posReq(allocator, 13, "textDocument/hover", clean_uri, ctor_pos, ""),
        try PosRpc.posReq(allocator, 14, "textDocument/definition", clean_uri, ctor_pos, ""),
        try PosRpc.posReq(allocator, 15, "textDocument/hover", clean_uri, proj_zero_pos, ""),
        try PosRpc.posReq(allocator, 16, "textDocument/definition", clean_uri, proj_zero_pos, ""),
        try PosRpc.posReq(
            allocator,
            17,
            "textDocument/references",
            clean_uri,
            proj_zero_pos,
            ",\"context\":{\"includeDeclaration\":true}",
        ),
        try PosRpc.posReq(allocator, 18, "textDocument/prepareRename", clean_uri, proj_zero_pos, ""),
        try PosRpc.posReq(allocator, 19, "textDocument/rename", clean_uri, ctor_pos, ",\"newName\":\"WatchHandle\""),
        try PosRpc.posReq(allocator, 20, "textDocument/hover", clean_uri, reified_pos, ""),
        try PosRpc.posReq(allocator, 21, "textDocument/hover", clean_uri, duplex_pos, ""),
        try PosRpc.posReq(allocator, 22, "textDocument/hover", clean_uri, ssl_ver_pos, ""),
        try PosRpc.posReq(allocator, 23, "textDocument/hover", clean_uri, errno_pos, ""),
    };
    defer for (req_batch) |owned_req| allocator.free(owned_req);
    for (req_batch) |req_str| try appendLspFrame(allocator, &inbound, req_str);

    // [2] Completion requests on `comp_uri`:
    const ptr_comp_pos = Pos.locate(comp_src, "raw_ptr.;", "raw_ptr.".len);
    const static_ptr_comp_pos = Pos.locate(comp_src, "(*u32).;", "(*u32).".len);
    const opt_comp_pos = Pos.locate(comp_src, "opt_val.;", "opt_val.".len);
    const ro_ints_comp_pos = Pos.locate(comp_src, "ro_ints.;", "ro_ints.".len);
    const rw_bytes_comp_pos = Pos.locate(comp_src, "rw_bytes.;", "rw_bytes.".len);
    const duplex_comp_pos = Pos.locate(comp_src, "duplex.;", "duplex.".len);
    const null_dot_pos = Pos.locate(comp_src, "= .;", "= .".len);
    const atomic_ord_pos = Pos.locate(comp_src, "@atomic_load(raw_ptr, .)", "@atomic_load(raw_ptr, .".len);

    const comp_reqs = [_][]u8{
        try PosRpc.posReq(allocator, 30, "textDocument/completion", comp_uri, ptr_comp_pos, ""),
        try PosRpc.posReq(allocator, 31, "textDocument/completion", comp_uri, static_ptr_comp_pos, ""),
        try PosRpc.posReq(allocator, 32, "textDocument/completion", comp_uri, opt_comp_pos, ""),
        try PosRpc.posReq(allocator, 33, "textDocument/completion", comp_uri, ro_ints_comp_pos, ""),
        try PosRpc.posReq(allocator, 34, "textDocument/completion", comp_uri, rw_bytes_comp_pos, ""),
        try PosRpc.posReq(allocator, 35, "textDocument/completion", comp_uri, duplex_comp_pos, ""),
        try PosRpc.posReq(allocator, 36, "textDocument/completion", comp_uri, null_dot_pos, ""),
        try PosRpc.posReq(allocator, 37, "textDocument/completion", comp_uri, atomic_ord_pos, ""),
    };
    defer for (comp_reqs) |owned_creq| allocator.free(owned_creq);
    for (comp_reqs) |creq_str| try appendLspFrame(allocator, &inbound, creq_str);

    // [3] CodeAction requests on `qf_uri` and pull diagnostic (`unusedRanges` + `W0402`) on `unused_uri`:
    const e0451_opt_pos = Pos.locate(qf_src, "val_u32 as u8", 8);
    const e0451_flt_pos = Pos.locate(qf_src, "gain_f64 as u8", 9);
    const all_qf_end = Pos.byteToLineChar(qf_src, qf_src.len);
    const warn_qf_end = Pos.byteToLineChar(warn_qf_src, warn_qf_src.len);
    const syntax_qf_end = Pos.byteToLineChar(syntax_qf_src, syntax_qf_src.len);

    const zero_pos = Pos.LineChar{ .line = 0, .character = 0 };
    const qf_reqs = [_][]u8{
        try PosRpc.codeActionReq(
            allocator,
            40,
            qf_uri,
            e0451_opt_pos,
            .{ .line = e0451_opt_pos.line, .character = e0451_opt_pos.character + 2 },
        ),
        try PosRpc.codeActionReq(
            allocator,
            41,
            qf_uri,
            e0451_flt_pos,
            .{ .line = e0451_flt_pos.line, .character = e0451_flt_pos.character + 2 },
        ),
        try PosRpc.codeActionReq(allocator, 42, qf_uri, zero_pos, all_qf_end),
        try PosRpc.codeActionReq(allocator, 43, syntax_qf_uri, zero_pos, syntax_qf_end),
        try PosRpc.codeActionReq(allocator, 44, warn_qf_uri, zero_pos, warn_qf_end),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":50,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{unused_uri},
        ),
    };
    defer for (qf_reqs) |owned_qreq| allocator.free(owned_qreq);
    for (qf_reqs) |qreq_str| try appendLspFrame(allocator, &inbound, qreq_str);

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // Verify `bit_field` declaration, member, and padding hovers (`DR-31` §3.2):
    const pte_hover = findFrameByIdFragment(outcome.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, pte_hover, "pub bit_field Pte: u64") != null);
    try std.testing.expect(std.mem.indexOf(u8, pte_hover, "pub phys_pfn: u64[40] // bits 12..=51 (40 bits, unsigned -> u64)") != null);
    try std.testing.expect(std.mem.indexOf(u8, pte_hover, "_: 3 = 0 // bits 1..=3 (3 bits, reserved = 0x0)") != null);
    try std.testing.expect(std.mem.indexOf(u8, pte_hover, "pub delta: i16[6] // bits 4..=9 (6 bits, signed -> i16)") != null);

    const pfn_hover = findFrameByIdFragment(outcome.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, pfn_hover, "pub phys_pfn: u64[40] // bits 12..=51 (40 bits, unsigned -> u64)") != null);

    const pad_hover = findFrameByIdFragment(outcome.frames, "\"id\":12").?;
    try std.testing.expect(std.mem.indexOf(u8, pad_hover, "_: 3 = 0 // bits 1..=3 (3 bits, reserved = 0x0)") != null);

    // Verify tuple-struct `WatchId(seed)` and `wid.0` hover, definition, references, prepareRename, and rename:
    const watch_decl_pos = Pos.locate(clean_src, "WatchId(pub(pkg) u32)", 0);
    const tuple_field_decl_pos = Pos.locate(clean_src, "pub(pkg) u32);", 0);

    const ctor_hover = findFrameByIdFragment(outcome.frames, "\"id\":13").?;
    try std.testing.expect(std.mem.indexOf(u8, ctor_hover, "pub struct WatchId(pub(pkg) u32);") != null);

    const ctor_def = findFrameByIdFragment(outcome.frames, "\"id\":14").?;
    const expected_watch_def = try std.fmt.allocPrint(
        allocator,
        "\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ watch_decl_pos.line, watch_decl_pos.character },
    );
    defer allocator.free(expected_watch_def);
    try std.testing.expect(std.mem.indexOf(u8, ctor_def, expected_watch_def) != null);

    const proj_hover = findFrameByIdFragment(outcome.frames, "\"id\":15").?;
    try std.testing.expect(std.mem.indexOf(u8, proj_hover, "pub(pkg) .0: u32") != null);

    const proj_def = findFrameByIdFragment(outcome.frames, "\"id\":16").?;
    const expected_field_def = try std.fmt.allocPrint(
        allocator,
        "\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ tuple_field_decl_pos.line, tuple_field_decl_pos.character },
    );
    defer allocator.free(expected_field_def);
    try std.testing.expect(std.mem.indexOf(u8, proj_def, expected_field_def) != null);

    const proj_refs = findFrameByIdFragment(outcome.frames, "\"id\":17").?;
    try std.testing.expect(std.mem.indexOf(u8, proj_refs, expected_field_def) != null);
    const expected_proj_ref = try std.fmt.allocPrint(
        allocator,
        "\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ proj_zero_pos.line, proj_zero_pos.character },
    );
    defer allocator.free(expected_proj_ref);
    try std.testing.expect(std.mem.indexOf(u8, proj_refs, expected_proj_ref) != null);

    const proj_prep_rename = findFrameByIdFragment(outcome.frames, "\"id\":18").?;
    try std.testing.expect(std.mem.indexOf(u8, proj_prep_rename, "\"result\":null") != null);

    const ctor_rename = findFrameByIdFragment(outcome.frames, "\"id\":19").?;
    try std.testing.expect(std.mem.indexOf(u8, ctor_rename, "\"newText\":\"WatchHandle\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ctor_rename, expected_watch_def) != null);

    // Verify `@Type(expr)` concrete type hover, `&mut dyn (Read & Write)` hover, and `extern let`/`var` hovers:
    const reified_hover = findFrameByIdFragment(outcome.frames, "\"id\":20").?;
    try std.testing.expect(std.mem.indexOf(u8, reified_hover, "@Type(") != null);
    try std.testing.expect(std.mem.indexOf(u8, reified_hover, "): u64") != null);

    const duplex_hover = findFrameByIdFragment(outcome.frames, "\"id\":21").?;
    try std.testing.expect(std.mem.indexOf(u8, duplex_hover, "duplex: &mut dyn (Read & Write)") != null);

    const ssl_hover = findFrameByIdFragment(outcome.frames, "\"id\":22").?;
    try std.testing.expect(std.mem.indexOf(u8, ssl_hover, "extern let SSL_VER: *u8") != null);

    const errno_hover = findFrameByIdFragment(outcome.frames, "\"id\":23").?;
    try std.testing.expect(std.mem.indexOf(u8, errno_hover, "extern var errno_slot: i32") != null);

    // Verify completions (`*T`, `(*T).`, `Option[T]`, `&[u32]`, `&mut [u8]`, `&mut dyn (Read & Write)`, `.null`, `MemoryOrder`):
    const ptr_comp = findFrameByIdFragment(outcome.frames, "\"id\":30").?;
    try std.testing.expect(std.mem.indexOf(u8, ptr_comp, "\"label\":\"cast\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ptr_comp, "\"label\":\"cast_const\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ptr_comp, "\"label\":\"cast_mut\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ptr_comp, "unsafe fn[U = u32](self): *mut U") != null);
    try std.testing.expect(std.mem.indexOf(u8, ptr_comp, "\"label\":\"addr\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ptr_comp, "\"label\":\"with_addr\"") != null);

    const static_ptr_comp = findFrameByIdFragment(outcome.frames, "\"id\":31").?;
    try std.testing.expect(std.mem.indexOf(u8, static_ptr_comp, "\"label\":\"from_addr\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, static_ptr_comp, "\"label\":\"null\"") != null);

    const opt_comp = findFrameByIdFragment(outcome.frames, "\"id\":32").?;
    try std.testing.expect(std.mem.indexOf(u8, opt_comp, "\"label\":\"take\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, opt_comp, "\"label\":\"replace\"") != null);

    const ro_ints_comp = findFrameByIdFragment(outcome.frames, "\"id\":33").?;
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"get\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"get_copy\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"get_range\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"first_chunk\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"last_chunk\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"chunk_at\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"get_mut\"") == null);
    try std.testing.expect(std.mem.indexOf(u8, ro_ints_comp, "\"label\":\"read_le_u32\"") == null);

    const rw_bytes_comp = findFrameByIdFragment(outcome.frames, "\"id\":34").?;
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"get_mut\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"get_range_mut\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"first_chunk_mut\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"last_chunk_mut\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"chunk_at_mut\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"read_le_u16\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"read_be_u64\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"write_le_u32\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, rw_bytes_comp, "\"label\":\"write_be_u128\"") != null);

    const duplex_comp = findFrameByIdFragment(outcome.frames, "\"id\":35").?;
    try std.testing.expect(std.mem.indexOf(u8, duplex_comp, "\"label\":\"read_byte\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, duplex_comp, "\"label\":\"write_byte\"") != null);

    const null_dot_comp = findFrameByIdFragment(outcome.frames, "\"id\":36").?;
    try std.testing.expect(std.mem.indexOf(u8, null_dot_comp, "\"label\":\"null\"") != null);

    const atomic_ord_comp = findFrameByIdFragment(outcome.frames, "\"id\":37").?;
    try std.testing.expect(std.mem.indexOf(u8, atomic_ord_comp, "\"label\":\"Relaxed\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, atomic_ord_comp, "\"label\":\"Acquire\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, atomic_ord_comp, "\"label\":\"Release\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, atomic_ord_comp, "\"label\":\"AcqRel\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, atomic_ord_comp, "\"label\":\"SeqCst\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, atomic_ord_comp, "\"label\":\"Consume\"") == null);

    // Verify `E0451` modal-cast ranking (`as?` first in `T?`-returning fn; `as|` first on float-to-integer) & quick-fixes:
    const e0451_opt_qf = findFrameByIdFragment(outcome.frames, "\"id\":40").?;
    try std.testing.expect(std.mem.indexOf(u8, e0451_opt_qf, "(unsafe fix)") == null);
    const opt_as_q_idx = std.mem.indexOf(u8, e0451_opt_qf, "\"newText\":\"as?\"").?;
    const opt_as_s_idx = std.mem.indexOf(u8, e0451_opt_qf, "\"newText\":\"as|\"").?;
    const opt_as_t_idx = std.mem.indexOf(u8, e0451_opt_qf, "\"newText\":\"as%\"").?;
    try std.testing.expect(opt_as_q_idx < opt_as_s_idx and opt_as_s_idx < opt_as_t_idx);

    const e0451_flt_qf = findFrameByIdFragment(outcome.frames, "\"id\":41").?;
    try std.testing.expect(std.mem.indexOf(u8, e0451_flt_qf, "(unsafe fix)") == null);
    const flt_as_s_idx = std.mem.indexOf(u8, e0451_flt_qf, "\"newText\":\"as|\"").?;
    const flt_as_q_idx = std.mem.indexOf(u8, e0451_flt_qf, "\"newText\":\"as?\"").?;
    try std.testing.expect(flt_as_s_idx < flt_as_q_idx);

    const all_qf = findFrameByIdFragment(outcome.frames, "\"id\":42").?;
    try std.testing.expect(std.mem.indexOf(u8, all_qf, ".cast[u8]()") != null);
    try std.testing.expect(std.mem.indexOf(u8, all_qf, ".addr()") != null);
    try std.testing.expect(std.mem.indexOf(u8, all_qf, "\"newText\":\"u8\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, all_qf, "\"newText\":\"&\"") != null or std.mem.indexOf(u8, all_qf, "&buf") != null);
    try std.testing.expect(std.mem.indexOf(u8, all_qf, "return ") != null);
    try std.testing.expect(std.mem.indexOf(u8, all_qf, "\"isPreferred\":true") != null);

    const warn_qf = findFrameByIdFragment(outcome.frames, "\"id\":44").?;
    try std.testing.expect(std.mem.indexOf(u8, warn_qf, "(unsafe fix)") == null);
    try std.testing.expect(std.mem.indexOf(u8, warn_qf, "\"newText\":\"5_u32\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, warn_qf, "\"newText\":\"as\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, warn_qf, "\"newText\":\"u8\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, warn_qf, "\"isPreferred\":true") != null);

    const syntax_qf = findFrameByIdFragment(outcome.frames, "\"id\":43").?;
    try std.testing.expect(std.mem.indexOf(u8, syntax_qf, "(unsafe fix)") == null);
    try std.testing.expect(std.mem.indexOf(u8, syntax_qf, "\"newText\":\"var\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, syntax_qf, "u8[3]") != null);
    try std.testing.expect(std.mem.indexOf(u8, syntax_qf, "\"newText\":\"&\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, syntax_qf, "as%") != null);
    try std.testing.expect(std.mem.indexOf(u8, syntax_qf, "\"isPreferred\":true") != null);

    // Verify `SW-035` `unusedRanges` and `W0402` diagnostics carry exact file coordinates (never wrapper offset 0.. or 21..):
    const unused_diag = findFrameByIdFragment(outcome.frames, "\"id\":50").?;
    const unused_section_idx = std.mem.indexOf(u8, unused_diag, "\"unusedRanges\":[").?;
    const unused_section = unused_diag[unused_section_idx..];

    for ([_][]const u8{ "unused_hole", "unused_chain", "unused_scrut", "unused_arg_bind" }) |binder_name| {
        const binder_pos = Pos.locate(unused_src, binder_name, 0);
        try std.testing.expect(binder_pos.line >= 5);
        const expected_rng = try std.fmt.allocPrint(
            allocator,
            "{{\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}}",
            .{ binder_pos.line, binder_pos.character, binder_pos.line, binder_pos.character + @as(u32, @intCast(binder_name.len)) },
        );
        defer allocator.free(expected_rng);
        if (std.mem.indexOf(u8, unused_section, expected_rng) == null) {
            std.debug.print(
                "[phase10_lsp_11_4b] missing `{s}` expected_rng={s} in unused_section={s}\n",
                .{ binder_name, expected_rng, unused_section },
            );
        }
        try std.testing.expect(std.mem.indexOf(u8, unused_section, expected_rng) != null);
        try std.testing.expect(std.mem.indexOf(u8, unused_diag[0..unused_section_idx], expected_rng) != null);
    }

    const used_hole_pos = Pos.locate(unused_src, "used_hole := 7_u32", 0);
    const used_hole_rng = try std.fmt.allocPrint(
        allocator,
        "{{\"start\":{{\"line\":{d},\"character\":{d}}},\"end\":{{\"line\":{d},\"character\":{d}}}}}",
        .{ used_hole_pos.line, used_hole_pos.character, used_hole_pos.line, used_hole_pos.character + @as(u32, "used_hole".len) },
    );
    defer allocator.free(used_hole_rng);
    try std.testing.expect(std.mem.indexOf(u8, unused_section, used_hole_rng) == null);
}

test "test_lsp_post_extern_impl_diagnostics_tuple_field_refs_and_generic_meta_type_hover" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const Pos = struct {
        const LineChar = struct {
            line: u32,
            character: u32,
        };

        fn byteToLineChar(text: []const u8, target_byte: usize) LineChar {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }

        fn locate(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToLineChar(haystack, hit_idx + inner_offset);
        }
    };

    const main_uri = "file:///C%3A/virt/post_extern_impl_and_meta.cx";
    const noise_uri = "file:///C%3A/virt/zero_literal_noise.cx";

    // Places `extern "C"` between `pub struct SlotId(pub u32);` and `impl SlotId` (`[T2-1]`), exercises `.0` tuple
    // field references (`[T2-3]`), and declares dependent `@Type(…)` aliases/locals in an uninstantiated generic (`[T2-4]`):
    const src_broken =
        "/| Transparent slot identifier.\n" ++
        "@repr(transparent)\n" ++
        "pub struct SlotId(pub u32);\n\n" ++
        "extern \"C\" {\n" ++
        "    /| Trusted foreign magic tag.\n" ++
        "    @trusted\n" ++
        "    pub let EXT_MAGIC: u32;\n\n" ++
        "    /| Foreign mutable counter.\n" ++
        "    pub var ext_counter: i32;\n" ++
        "}\n\n" ++
        "impl SlotId {\n" ++
        "    /| Returns the incremented slot value.\n" ++
        "    pub fn bump(self): u32 {\n" ++
        "        let wrong_ty: bool = self.0;\n" ++
        "        if wrong_ty {\n" ++
        "            return 0_u32;\n" ++
        "        }\n" ++
        "        return self.0 + 1_u32;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Reifies the first variant payload type of `T`.\n" ++
        "pub fn generic_reify[T](seed_slot: SlotId, raw_ptr: *u8, /): u32 {\n" ++
        "    type Pay0 = @Type(@type_info[T]().as_enum().variants[0_usize].payload_ty_id);\n" ++
        "    let typed_pay: Pay0 = unsafe { @ptr_read[Pay0](raw_ptr.cast[Pay0]()) };\n" ++
        "    let pair_probe = ((walrus_pay: Pay0 := typed_pay), walrus_pay);\n" ++
        "    _ = pair_probe;\n" ++
        "    return seed_slot.0;\n" ++
        "}\n";

    const src_fixed =
        "// leading comment shifting offsets without altering item signatures\n" ++
        "/| Transparent slot identifier.\n" ++
        "@repr(transparent)\n" ++
        "pub struct SlotId(pub u32);\n\n" ++
        "extern \"C\" {\n" ++
        "    /| Trusted foreign magic tag.\n" ++
        "    @trusted\n" ++
        "    pub let EXT_MAGIC: u32;\n\n" ++
        "    /| Foreign mutable counter.\n" ++
        "    pub var ext_counter: i32;\n" ++
        "}\n\n" ++
        "impl SlotId {\n" ++
        "    /| Returns the incremented slot value.\n" ++
        "    pub fn bump(self): u32 => self.0 + 1_u32;\n" ++
        "}\n\n" ++
        "/| Reifies the first variant payload type of `T`.\n" ++
        "pub fn generic_reify[T](seed_slot: SlotId, raw_ptr: *u8, /): u32 {\n" ++
        "    type Pay0 = @Type(@type_info[T]().as_enum().variants[0_usize].payload_ty_id);\n" ++
        "    let typed_pay: Pay0 = unsafe { @ptr_read[Pay0](raw_ptr.cast[Pay0]()) };\n" ++
        "    let pair_probe = ((walrus_pay: Pay0 := typed_pay), walrus_pay);\n" ++
        "    _ = pair_probe;\n" ++
        "    return seed_slot.0;\n" ++
        "}\n";

    const noise_src =
        "pub fn many_zeros(): u32 {\n" ++
        "    let a = 0_u32;\n" ++
        "    let b = 10_u32;\n" ++
        "    let c = [0_u32; 4];\n" ++
        "    return a + b + c[0_usize];\n" ++
        "}\n";

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    try appendLspFrame(
        allocator,
        &inbound,
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{" ++
            "\"general\":{\"positionEncodings\":[\"utf-8\"]},\"textDocument\":{\"diagnostic\":{}}}}}",
    );
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, src_broken);
    try appendDidOpenFrame(allocator, &inbound, noise_uri, 1, noise_src);

    const diag_req_1 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_1);
    try appendLspFrame(allocator, &inbound, diag_req_1);

    const broken_self0_pos = Pos.locate(src_broken, "self.0 + 1_u32", 5);
    const broken_hover_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ main_uri, broken_self0_pos.line, broken_self0_pos.character },
    );
    defer allocator.free(broken_hover_req);
    try appendLspFrame(allocator, &inbound, broken_hover_req);

    // Apply full-document replacement to `src_fixed` and verify diagnostics clear, `.0` references resolve all 3 sites,
    // and dependent `@Type(…)` alias/local hovers omit `<error>`:
    {
        var change_buf = std.Io.Writer.Allocating.init(allocator);
        defer change_buf.deinit();
        try change_buf.writer.print(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":2}},\"contentChanges\":[{{\"text\":",
            .{main_uri},
        );
        try writeEscapedJsonString(&change_buf.writer, src_fixed);
        try change_buf.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &inbound, change_buf.written());
    }

    const diag_req_2 = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/diagnostic\"," ++
            "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
        .{main_uri},
    );
    defer allocator.free(diag_req_2);
    try appendLspFrame(allocator, &inbound, diag_req_2);

    const fixed_dot0_pos = Pos.locate(src_fixed, "seed_slot.0", 10);
    const refs_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/references\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
            "\"context\":{{\"includeDeclaration\":true}}}}}}",
        .{ main_uri, fixed_dot0_pos.line, fixed_dot0_pos.character },
    );
    defer allocator.free(refs_req);
    try appendLspFrame(allocator, &inbound, refs_req);

    const pay0_pos = Pos.locate(src_fixed, "type Pay0", 6);
    const pay0_hover_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ main_uri, pay0_pos.line, pay0_pos.character },
    );
    defer allocator.free(pay0_hover_req);
    try appendLspFrame(allocator, &inbound, pay0_hover_req);

    const typed_pay_pos = Pos.locate(src_fixed, "let typed_pay", 6);
    const typed_pay_hover_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ main_uri, typed_pay_pos.line, typed_pay_pos.character },
    );
    defer allocator.free(typed_pay_hover_req);
    try appendLspFrame(allocator, &inbound, typed_pay_hover_req);

    const walrus_pay_pos = Pos.locate(src_fixed, "walrus_pay: Pay0", 2);
    const walrus_pay_hover_req = try std.fmt.allocPrint(
        allocator,
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/hover\",\"params\":{{" ++
            "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
        .{ main_uri, walrus_pay_pos.line, walrus_pay_pos.character },
    );
    defer allocator.free(walrus_pay_hover_req);
    try appendLspFrame(allocator, &inbound, walrus_pay_hover_req);

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeLspTranscript(allocator, io, inbound.items, null, .{});
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);

    // [1] `impl SlotId` after `extern "C"` emits body type error (`E0401`) and non-null `.0` hover (`[T2-1]`):
    const diag_1 = findFrameByIdFragment(outcome.frames, "\"id\":2").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_1, "E0401") != null);
    const hover_1 = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_1, "pub .0: u32") != null);

    // [2] Fixing `impl SlotId` clears all diagnostics (`"items":[]`):
    const diag_2 = findFrameByIdFragment(outcome.frames, "\"id\":4").?;
    try std.testing.expect(std.mem.indexOf(u8, diag_2, "\"items\":[]") != null);

    // [3] `.0` references return declaration + `self.0` + `seed_slot.0` and zero hits from `noise_uri` (`[T2-3]`):
    const refs_frame = findFrameByIdFragment(outcome.frames, "\"id\":5").?;
    try std.testing.expect(std.mem.indexOf(u8, refs_frame, "zero_literal_noise.cx") == null);
    const decl_pos = Pos.locate(src_fixed, "pub u32);", 0);
    const self0_pos = Pos.locate(src_fixed, "self.0 + 1_u32", 5);
    for ([_]Pos.LineChar{ decl_pos, self0_pos, fixed_dot0_pos }) |expected_pos| {
        const expected_frag = try std.fmt.allocPrint(
            allocator,
            "\"start\":{{\"line\":{d},\"character\":{d}}}",
            .{ expected_pos.line, expected_pos.character },
        );
        defer allocator.free(expected_frag);
        try std.testing.expect(std.mem.indexOf(u8, refs_frame, expected_frag) != null);
    }

    // [4] Uninstantiated generic `@Type(…)` alias and local hover cleanly without `<error>` (`[T2-4]`):
    const pay0_hover = findFrameByIdFragment(outcome.frames, "\"id\":6").?;
    try std.testing.expect(std.mem.indexOf(u8, pay0_hover, "type Pay0 = @Type(") != null);
    try std.testing.expect(std.mem.indexOf(u8, pay0_hover, "<error>") == null);

    const typed_pay_hover = findFrameByIdFragment(outcome.frames, "\"id\":7").?;
    try std.testing.expect(std.mem.indexOf(u8, typed_pay_hover, "let typed_pay: Pay0") != null);
    try std.testing.expect(std.mem.indexOf(u8, typed_pay_hover, "<error>") == null);

    const walrus_pay_hover = findFrameByIdFragment(outcome.frames, "\"id\":8").?;
    try std.testing.expect(std.mem.indexOf(u8, walrus_pay_hover, "let walrus_pay: Pay0") != null);
    try std.testing.expect(std.mem.indexOf(u8, walrus_pay_hover, ":=") == null);
    try std.testing.expect(std.mem.indexOf(u8, walrus_pay_hover, "<error>") == null);
}

test "test_lsp_adr27d_structured_hover_named_arg_signature_help_sem_tokens_and_doc_completions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const Utf16PosUtil = struct {
        const LineChar = struct {
            line: u32,
            character: u32,
        };

        /// Converts UTF-8 `target_byte` in `text` to a 0-based `(line, utf16_col)` position.
        fn byteToUtf16(text: []const u8, target_byte: usize) LineChar {
            var line_idx: u32 = 0;
            var utf16_col: u32 = 0;
            var idx: usize = 0;
            const limit = @min(target_byte, text.len);
            while (idx < limit) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    utf16_col = 0;
                    idx += 1;
                } else if (text[idx] == '\r') {
                    idx += 1;
                } else {
                    const seq_len = std.unicode.utf8ByteSequenceLength(text[idx]) catch 1;
                    const step = @min(seq_len, limit - idx);
                    const codepoint: u21 = if (step == seq_len)
                        (std.unicode.utf8Decode(text[idx .. idx + step]) catch '?')
                    else
                        '?';
                    utf16_col += if (codepoint >= 0x10000) 2 else 1;
                    idx += step;
                }
            }
            return .{ .line = line_idx, .character = utf16_col };
        }

        fn locate(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToUtf16(haystack, hit_idx + inner_offset);
        }

        fn locateAfter(haystack: []const u8, needle: []const u8) LineChar {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToUtf16(haystack, hit_idx + needle.len);
        }
    };

    const DecodedSemTok = struct {
        line: u32,
        start_char: u32,
        length: u32,
        token_type: u32,
        modifiers: u32,
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "adr27d_hover_sem_comp");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"doc-lsp-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/lib.cx",
        "/# Docstring LSP Package Root\n\npub use ./driver;\npub use ./errors;\npub use ./snippets;\n",
    );

    const errors_cx =
        "/# Storage Error & Linear Handle Module\n" ++
        "/#\n" ++
        "/# Exports [StatusCode.Ok], [FsError], and [LeaseHandle].\n\n" ++
        "/| Wire status codes.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum StatusCode {\n" ++
        "    Ok,\n" ++
        "    Retry,\n" ++
        "}\n\n" ++
        "/| Low-level transport error variants.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum SubIoError {\n" ++
        "    BrokenPipe,\n" ++
        "    UnexpectedEof,\n" ++
        "}\n\n" ++
        "/| Filesystem & channel operation errors.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum FsError {\n" ++
        "    Empty,\n" ++
        "    @from Io(SubIoError),\n" ++
        "    TimedOut,\n" ++
        "}\n\n" ++
        "/| Linear lease token consumed on channel close.\n" ++
        "@linear\n" ++
        "pub struct LeaseHandle {\n" ++
        "    pub token: u32,\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/errors.cx", errors_cx);

    const driver_cx =
        "/# Channel Driver Module\n\n" ++
        "use ./errors & .{FsError, LeaseHandle};\n" ++
        "use ./errors.StatusCode.Ok;\n\n" ++
        "/| Summary αβγ links [FsError], [LeaseHandle.token], and [MissingGhost].\n" ++
        "/|\n" ++
        "/| : T: Element payload type.\n" ++
        "/| : buf: Mutable destination byte slice.\n" ++
        "/| : lease: Linear channel lease consumed on entry.\n" ++
        "/| : raw_ptr: Raw byte source pointer.\n" ++
        "/| : timeout_ms: Maximum wait budget in milliseconds.\n" ++
        "/| => Optional decoded payload from [LeaseHandle].\n" ++
        "/| ! Empty: Channel buffer is empty.\n" ++
        "/| ! Io.BrokenPipe: Underlying transport pipe closed.\n" ++
        "/| ! TimedOut: Deadline elapsed before readiness.\n" ++
        "/| ? Channel closed cleanly without payload.\n" ++
        "/| unsafe: `raw_ptr` must reference a readable initialized byte.\n" ++
        "pub unsafe fn open_channel[T: Copy](\n" ++
        "    buf: &mut [u8],\n" ++
        "    lease: own LeaseHandle,\n" ++
        "    raw_ptr: *u8,\n" ++
        "    timeout_ms: u32 = 5_000_u32,\n" ++
        "): T?!FsError {\n" ++
        "    let LeaseHandle { token } = lease;\n" ++
        "    let head_byte = unsafe { @ptr_read[u8](raw_ptr) };\n" ++
        "    _ = buf;\n" ++
        "    if (head_byte as u32) +| token +| timeout_ms == 0_u32 {\n" ++
        "        return .Err(FsError.TimedOut);\n" ++
        "    }\n" ++
        "    return .Ok(.None);\n" ++
        "}\n\n" ++
        "/| Invokes [open_channel] with a named `timeout_ms` argument and [Ok].\n" ++
        "pub fn invoke_driver(out_buf: &mut [u8], handle: own LeaseHandle, ptr_arg: *u8): u32 {\n" ++
        "    let call_res = unsafe {\n" ++
        "        open_channel[u32](out_buf, own handle, ptr_arg, timeout_ms: 250_u32)\n" ++
        "    };\n" ++
        "    _ = errors.StatusCode.Retry;\n" ++
        "    return match call_res {\n" ++
        "        .Ok(_) => match Ok {\n" ++
        "            .Ok => 1_u32,\n" ++
        "            .Retry => 0_u32,\n" ++
        "        },\n" ++
        "        .Err(_) => 0_u32,\n" ++
        "    };\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/driver.cx", driver_cx);

    const snippets_cx =
        "/# Docstring Snippet Completion Fixture\n\n" ++
        "use ./errors.FsError;\n\n" ++
        "/| Pair computation.\n" ++
        "/| :\n" ++
        "/| =\n" ++
        "pub fn calc_pair[G: Copy](left_val: G, right_val: u32): u32 {\n" ++
        "    _ = left_val;\n" ++
        "    return right_val;\n" ++
        "}\n\n" ++
        "/| Fallible probe.\n" ++
        "/| !\n" ++
        "pub fn fallible_op(seed_val: u32): u32!FsError {\n" ++
        "    if seed_val == 0_u32 {\n" ++
        "        return .Err(FsError.Empty);\n" ++
        "    }\n" ++
        "    return .Ok(seed_val);\n" ++
        "}\n\n" ++
        "/| Optional probe.\n" ++
        "/| ?\n" ++
        "pub fn maybe_op(flag_in: bool): u32? {\n" ++
        "    if flag_in {\n" ++
        "        return .Some(1_u32);\n" ++
        "    }\n" ++
        "    return .None;\n" ++
        "}\n\n" ++
        "/| Raw pointer probe referencing [FsE and [`FsE\n" ++
        "/| u\n" ++
        "pub unsafe fn raw_op(ptr_in: *u8): u8 => unsafe { @ptr_read[u8](ptr_in) };\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/snippets.cx", snippets_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const errors_path = try std.fmt.allocPrint(allocator, "{s}/src/errors.cx", .{ws_dir});
    defer allocator.free(errors_path);
    const errors_uri = try resolvePathToFileUri(allocator, io, errors_path);
    defer allocator.free(errors_uri);
    const driver_path = try std.fmt.allocPrint(allocator, "{s}/src/driver.cx", .{ws_dir});
    defer allocator.free(driver_path);
    const driver_uri = try resolvePathToFileUri(allocator, io, driver_path);
    defer allocator.free(driver_uri);
    const snippets_path = try std.fmt.allocPrint(allocator, "{s}/src/snippets.cx", .{ws_dir});
    defer allocator.free(snippets_path);
    const snippets_uri = try resolvePathToFileUri(allocator, io, snippets_path);
    defer allocator.free(snippets_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);

    // Initialize in default UTF-16 mode to verify multi-byte UTF-8 (`αβγ`) -> UTF-16 column math:
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, errors_uri, 1, errors_cx);
    try appendDidOpenFrame(allocator, &inbound, driver_uri, 1, driver_cx);
    try appendDidOpenFrame(allocator, &inbound, snippets_uri, 1, snippets_cx);

    const open_fn_pos = Utf16PosUtil.locate(driver_cx, "pub unsafe fn open_channel", "pub unsafe fn ".len + 2);
    const param_decl_pos = Utf16PosUtil.locate(driver_cx, "timeout_ms: u32 = 5_000_u32", 3);
    const named_arg_pos = Utf16PosUtil.locate(driver_cx, "timeout_ms: 250_u32", 3);
    const sig_help_pos = Utf16PosUtil.locate(driver_cx, "timeout_ms: 250_u32", "timeout_ms: ".len + 1);
    const doc_link_fserr_pos = Utf16PosUtil.locate(driver_cx, "[FsError]", 2);
    const doc_link_field_pos = Utf16PosUtil.locate(driver_cx, "[LeaseHandle.token]", "[LeaseHandle.".len + 1);
    const doc_err_empty_pos = Utf16PosUtil.locate(driver_cx, "! Empty:", "! ".len + 1);
    const doc_err_broken_pos = Utf16PosUtil.locate(driver_cx, "! Io.BrokenPipe:", "! Io.".len + 2);

    const comp_colon_pos = Utf16PosUtil.locateAfter(snippets_cx, "/| :");
    const comp_eq_pos = Utf16PosUtil.locateAfter(snippets_cx, "/| =");
    const comp_bang_pos = Utf16PosUtil.locateAfter(snippets_cx, "/| !");
    const comp_opt_pos = Utf16PosUtil.locateAfter(snippets_cx, "/| ?");
    const comp_unsafe_pos = Utf16PosUtil.locateAfter(snippets_cx, "/| u");
    const comp_link_plain_pos = Utf16PosUtil.locateAfter(snippets_cx, "referencing [FsE");
    const comp_link_bt_pos = Utf16PosUtil.locateAfter(snippets_cx, "and [`FsE");

    const req_list = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{errors_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{driver_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, open_fn_pos.line, open_fn_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, param_decl_pos.line, param_decl_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, named_arg_pos.line, named_arg_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/signatureHelp\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, sig_help_pos.line, sig_help_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{driver_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, doc_link_fserr_pos.line, doc_link_fserr_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":31,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, doc_link_field_pos.line, doc_link_field_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":32,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, doc_err_empty_pos.line, doc_err_empty_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":33,\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ driver_uri, doc_err_broken_pos.line, doc_err_broken_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_colon_pos.line, comp_colon_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_eq_pos.line, comp_eq_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_bang_pos.line, comp_bang_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":43,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_opt_pos.line, comp_opt_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":44,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_unsafe_pos.line, comp_unsafe_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":45,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_link_plain_pos.line, comp_link_plain_pos.character },
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":46,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ snippets_uri, comp_link_bt_pos.line, comp_link_bt_pos.character },
        ),
    };
    defer for (req_list) |owned_req| allocator.free(owned_req);
    for (req_list) |req_json| try appendLspFrame(allocator, &inbound, req_json);
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeSessionTranscript(allocator, &session, inbound.items);
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);
    for (outcome.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }

    // [1] `initialize` advertises all 9 completion trigger characters (`[".","@",":","/","^","=","!","?","["]`):
    const init_frame = findFrameByIdFragment(outcome.frames, "\"id\":1").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            init_frame,
            "\"triggerCharacters\":[\".\",\"@\",\":\",\"/\",\"^\",\"=\",\"!\",\"?\",\"[\"]",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":2").?, "\"items\":[]") != null,
    );
    const driver_diag_frame = findFrameByIdFragment(outcome.frames, "\"id\":3").?;
    try std.testing.expect(std.mem.indexOf(u8, driver_diag_frame, "W0421") != null);
    try std.testing.expect(std.mem.indexOf(u8, driver_diag_frame, "W0215") == null);
    try std.testing.expect(std.mem.indexOf(u8, driver_diag_frame, "W0416") == null);

    // [2] `ADR-27D` structured hover card, clickable `#Lline,col` links, plain broken-link fallback, and `SW-004` `<sub>` footer:
    const fn_hover = findFrameByIdFragment(outcome.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, "```corex\\n") != null);
    const fserr_decl_pos = Utf16PosUtil.locate(errors_cx, "pub enum FsError", "pub enum ".len);
    const expected_fserr_link = try std.fmt.allocPrint(
        allocator,
        "[`FsError`]({s}#L{d},{d})",
        .{ errors_uri, fserr_decl_pos.line + 1, fserr_decl_pos.character + 1 },
    );
    defer allocator.free(expected_fserr_link);
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, expected_fserr_link) != null);
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, "and `MissingGhost`.") != null);
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, "[`MissingGhost`](") == null);

    const idx_tp = std.mem.indexOf(u8, fn_hover, "**Type Parameters**\\n- `T` – Element payload type.").?;
    const idx_params = std.mem.indexOf(u8, fn_hover, "**Parameters**\\n- `buf` – Mutable destination byte slice.").?;
    const idx_ret = std.mem.indexOf(u8, fn_hover, "**Returns**\\n- Optional decoded payload from [`LeaseHandle`](").?;
    const idx_err = std.mem.indexOf(u8, fn_hover, "**Errors**\\n- [`Empty`](").?;
    const idx_none = std.mem.indexOf(u8, fn_hover, "**None**\\n- Channel closed cleanly without payload.").?;
    const idx_safety = std.mem.indexOf(
        u8,
        fn_hover,
        "**Safety**\\n- `raw_ptr` must reference a readable initialized byte.",
    ).?;
    const idx_footer = std.mem.indexOf(u8, fn_hover, "\\n\\n---\\n\\n<sub>").?;
    try std.testing.expect(idx_tp < idx_params and idx_params < idx_ret);
    try std.testing.expect(idx_ret < idx_err and idx_err < idx_none);
    try std.testing.expect(idx_none < idx_safety and idx_safety < idx_footer);
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, "- [`Io.BrokenPipe`](") != null);
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, "**stack:**") != null);
    try std.testing.expect(std.mem.indexOf(u8, fn_hover, "<span style=") == null);

    // Parameter declaration hover AND call-site `timeout_ms: 250_u32` named-argument hover render `: timeout_ms:` prose:
    const param_decl_hover = findFrameByIdFragment(outcome.frames, "\"id\":11").?;
    const named_arg_hover = findFrameByIdFragment(outcome.frames, "\"id\":12").?;
    for ([_][]const u8{ param_decl_hover, named_arg_hover }) |param_hover| {
        try std.testing.expect(std.mem.indexOf(u8, param_hover, "```corex\\ntimeout_ms: u32\\n```") != null);
        try std.testing.expect(
            std.mem.indexOf(u8, param_hover, "\\n\\n---\\n\\nMaximum wait budget in milliseconds.") != null,
        );
    }

    // `textDocument/signatureHelp` populates `SignatureInformation.documentation` and `ParameterInformation.documentation`:
    const sig_help_frame = findFrameByIdFragment(outcome.frames, "\"id\":13").?;
    try std.testing.expect(std.mem.indexOf(u8, sig_help_frame, "\"activeParameter\":3") != null);
    try std.testing.expect(std.mem.indexOf(u8, sig_help_frame, "**Parameters**") != null);
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            sig_help_frame,
            "\"documentation\":{\"kind\":\"markdown\",\"value\":\"Maximum wait budget in milliseconds.\"}",
        ) != null,
    );

    // [3] Semantic tokens: bit-8 `SEM_MOD_DOCUMENTATION` (`256`), MVS parameter modifiers, UTF-16 `αβγ` columns, and quiet `DR-33` `use`:
    const sem_raw = try extractJsonU32Array(
        allocator,
        findFrameByIdFragment(outcome.frames, "\"id\":20").?,
        "\"data\":[",
    );
    defer allocator.free(sem_raw);

    var sem_tokens: std.ArrayListUnmanaged(DecodedSemTok) = .empty;
    defer sem_tokens.deinit(allocator);
    {
        var cur_line: u32 = 0;
        var cur_char: u32 = 0;
        var prev_end_on_line: u32 = 0;
        var has_on_line = false;
        var raw_i: usize = 0;
        while (raw_i + 5 <= sem_raw.len) : (raw_i += 5) {
            if (sem_raw[raw_i] > 0) {
                cur_line += sem_raw[raw_i];
                cur_char = sem_raw[raw_i + 1];
                has_on_line = false;
            } else {
                cur_char += sem_raw[raw_i + 1];
            }
            if (has_on_line) {
                try std.testing.expect(cur_char >= prev_end_on_line);
            }
            const tok_len = sem_raw[raw_i + 2];
            try sem_tokens.append(allocator, .{
                .line = cur_line,
                .start_char = cur_char,
                .length = tok_len,
                .token_type = sem_raw[raw_i + 3],
                .modifiers = sem_raw[raw_i + 4],
            });
            prev_end_on_line = cur_char + tok_len;
            has_on_line = true;
        }
    }

    const findSemAt = struct {
        fn find(list: []const DecodedSemTok, coord: Utf16PosUtil.LineChar) ?DecodedSemTok {
            for (list) |tok_item| {
                if (tok_item.line == coord.line and tok_item.start_char == coord.character) return tok_item;
            }
            return null;
        }
    }.find;

    // `/|` prefix emits a 2-char `SEM_TOK_COMMENT` (`15`), while prose after `/|` emits zero `SEM_TOK_COMMENT`:
    const summary_prefix_pos = Utf16PosUtil.locate(driver_cx, "/| Summary αβγ", 0);
    const summary_marker_tok = findSemAt(sem_tokens.items, summary_prefix_pos).?;
    try std.testing.expectEqual(@as(u32, 2), summary_marker_tok.length);
    try std.testing.expectEqual(@as(u32, 15), summary_marker_tok.token_type);
    for (sem_tokens.items) |tok_item| {
        if (tok_item.line == summary_prefix_pos.line and tok_item.start_char > summary_prefix_pos.character) {
            try std.testing.expect(tok_item.token_type != 15);
        }
    }

    // Multi-byte UTF-8 `αβγ` (6 bytes = 3 UTF-16 code units) shifts `[FsError]` to exact UTF-16 column, while `[MissingGhost]` stays un-overlaid:
    const fserr_link_coord = Utf16PosUtil.locate(driver_cx, "[FsError]", 1);
    const fserr_link_tok = findSemAt(sem_tokens.items, fserr_link_coord).?;
    try std.testing.expectEqual(@as(u32, 7), fserr_link_tok.length);
    try std.testing.expectEqual(@as(u32, 3), fserr_link_tok.token_type); // `SEM_TOK_ENUM`
    try std.testing.expect((fserr_link_tok.modifiers & (1 << 8)) != 0); // `SEM_MOD_DOCUMENTATION`
    const ghost_link_coord = Utf16PosUtil.locate(driver_cx, "[MissingGhost]", 1);
    try std.testing.expect(findSemAt(sem_tokens.items, ghost_link_coord) == null);

    // `: T:`, `: buf:` (`mutable`), `: lease:` (`consumedMove | linearResource`), `: raw_ptr:` (`unsafe`), and `! Io.BrokenPipe:`:
    const tp_doc_tok = findSemAt(sem_tokens.items, Utf16PosUtil.locate(driver_cx, "/| : T:", "/| : ".len)).?;
    try std.testing.expectEqual(@as(u32, 5), tp_doc_tok.token_type); // `SEM_TOK_TYPE_PARAM`
    try std.testing.expectEqual(@as(u32, 1 << 8), tp_doc_tok.modifiers);

    const buf_doc_tok = findSemAt(sem_tokens.items, Utf16PosUtil.locate(driver_cx, "/| : buf:", "/| : ".len)).?;
    try std.testing.expectEqual(@as(u32, 6), buf_doc_tok.token_type); // `SEM_TOK_PARAMETER`
    try std.testing.expect((buf_doc_tok.modifiers & (1 << 8)) != 0);
    try std.testing.expect((buf_doc_tok.modifiers & (1 << 10)) != 0); // `SEM_MOD_MUTABLE`

    const lease_doc_tok = findSemAt(sem_tokens.items, Utf16PosUtil.locate(driver_cx, "/| : lease:", "/| : ".len)).?;
    try std.testing.expectEqual(@as(u32, 6), lease_doc_tok.token_type);
    try std.testing.expect((lease_doc_tok.modifiers & (1 << 8)) != 0);
    try std.testing.expect((lease_doc_tok.modifiers & (1 << 11)) != 0); // `SEM_MOD_CONSUMED_MOVE`
    try std.testing.expect((lease_doc_tok.modifiers & (1 << 14)) != 0); // `SEM_MOD_LINEAR`

    const ptr_doc_tok = findSemAt(sem_tokens.items, Utf16PosUtil.locate(driver_cx, "/| : raw_ptr:", "/| : ".len)).?;
    try std.testing.expectEqual(@as(u32, 6), ptr_doc_tok.token_type);
    try std.testing.expect((ptr_doc_tok.modifiers & (1 << 8)) != 0);
    try std.testing.expect((ptr_doc_tok.modifiers & (1 << 12)) != 0); // `SEM_MOD_UNSAFE`

    const io_outer_tok = findSemAt(sem_tokens.items, Utf16PosUtil.locate(driver_cx, "! Io.BrokenPipe:", "! ".len)).?;
    const io_inner_tok = findSemAt(
        sem_tokens.items,
        Utf16PosUtil.locate(driver_cx, "! Io.BrokenPipe:", "! Io.".len),
    ).?;
    try std.testing.expectEqual(@as(u32, 9), io_outer_tok.token_type); // `SEM_TOK_ENUM_MEMBER`
    try std.testing.expectEqual(@as(u32, 1 << 8), io_outer_tok.modifiers);
    try std.testing.expectEqual(@as(u32, 9), io_inner_tok.token_type);
    try std.testing.expectEqual(@as(u32, 1 << 8), io_inner_tok.modifiers);

    // Quiet `DR-33` `use` punctuation (`0` `SEM_TOK_OPERATOR` = `18`), `hasDualAmp` `declaration` on `errors`, and `StatusCode.Ok`:
    const use_dual_pos = Utf16PosUtil.locate(driver_cx, "use ./errors & .{FsError, LeaseHandle};", "use ./".len);
    const use_var_pos = Utf16PosUtil.locate(driver_cx, "use ./errors.StatusCode.Ok;", "use ./errors.".len);
    for (sem_tokens.items) |tok_item| {
        if (tok_item.line == use_dual_pos.line or tok_item.line == use_var_pos.line) {
            try std.testing.expect(tok_item.token_type != 18);
        }
    }
    const dual_mod_tok = findSemAt(sem_tokens.items, use_dual_pos).?;
    try std.testing.expectEqual(@as(u32, 0), dual_mod_tok.token_type); // `SEM_TOK_NAMESPACE`
    try std.testing.expect((dual_mod_tok.modifiers & 1) != 0); // `SEM_MOD_DECLARATION`
    const status_enum_tok = findSemAt(sem_tokens.items, use_var_pos).?;
    try std.testing.expectEqual(@as(u32, 3), status_enum_tok.token_type); // `SEM_TOK_ENUM`
    const ok_var_tok = findSemAt(
        sem_tokens.items,
        Utf16PosUtil.locate(driver_cx, "use ./errors.StatusCode.Ok;", "use ./errors.StatusCode.".len),
    ).?;
    try std.testing.expectEqual(@as(u32, 9), ok_var_tok.token_type); // `SEM_TOK_ENUM_MEMBER`

    // [4] `[SymbolPath]` & `! Variant:` `textDocument/definition` jump directly to `src/errors.cx` declarations:
    const token_field_pos = Utf16PosUtil.locate(errors_cx, "pub token: u32", "pub ".len);
    const empty_var_pos = Utf16PosUtil.locate(errors_cx, "Empty,", 0);
    const broken_var_pos = Utf16PosUtil.locate(errors_cx, "BrokenPipe,", 0);
    const expected_defs = [_]struct { req_id: []const u8, pos: Utf16PosUtil.LineChar }{
        .{ .req_id = "\"id\":30", .pos = fserr_decl_pos },
        .{ .req_id = "\"id\":31", .pos = token_field_pos },
        .{ .req_id = "\"id\":32", .pos = empty_var_pos },
        .{ .req_id = "\"id\":33", .pos = broken_var_pos },
    };
    for (expected_defs) |exp_def| {
        const def_frame = findFrameByIdFragment(outcome.frames, exp_def.req_id).?;
        const expected_loc = try std.fmt.allocPrint(
            allocator,
            "\"uri\":\"{s}\",\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}",
            .{ errors_uri, exp_def.pos.line, exp_def.pos.character },
        );
        defer allocator.free(expected_loc);
        try std.testing.expect(std.mem.indexOf(u8, def_frame, expected_loc) != null);
    }

    // [5] Context-aware docstring snippet completions (`:`, `=`, `!`, `?`, `u`, `[`, `[``):
    const colon_comp = findFrameByIdFragment(outcome.frames, "\"id\":40").?;
    try std.testing.expect(std.mem.indexOf(u8, colon_comp, "\"insertTextFormat\":2") != null);
    try std.testing.expect(std.mem.indexOf(u8, colon_comp, ": G: $0") != null);
    try std.testing.expect(std.mem.indexOf(u8, colon_comp, ": left_val: $0") != null);
    try std.testing.expect(std.mem.indexOf(u8, colon_comp, ": right_val: $0") != null);
    try std.testing.expect(std.mem.indexOf(u8, colon_comp, "\"label\":\"Document all parameters\"") != null);

    const eq_comp = findFrameByIdFragment(outcome.frames, "\"id\":41").?;
    try std.testing.expect(std.mem.indexOf(u8, eq_comp, "\"insertTextFormat\":2") != null);
    try std.testing.expect(std.mem.indexOf(u8, eq_comp, "=> $0") != null);

    const bang_comp = findFrameByIdFragment(outcome.frames, "\"id\":42").?;
    try std.testing.expect(std.mem.indexOf(u8, bang_comp, "! Empty: $0") != null);
    try std.testing.expect(std.mem.indexOf(u8, bang_comp, "! Io.BrokenPipe: $0") != null);
    try std.testing.expect(std.mem.indexOf(u8, bang_comp, "! TimedOut: $0") != null);
    try std.testing.expect(std.mem.indexOf(u8, bang_comp, "\"label\":\"Document all error variants\"") != null);

    const opt_comp = findFrameByIdFragment(outcome.frames, "\"id\":43").?;
    try std.testing.expect(std.mem.indexOf(u8, opt_comp, "? $0") != null);

    const unsafe_comp = findFrameByIdFragment(outcome.frames, "\"id\":44").?;
    try std.testing.expect(std.mem.indexOf(u8, unsafe_comp, "unsafe: $0") != null);

    const link_plain_comp = findFrameByIdFragment(outcome.frames, "\"id\":45").?;
    try std.testing.expect(std.mem.indexOf(u8, link_plain_comp, "\"newText\":\"FsError]\"") != null);

    const link_bt_comp = findFrameByIdFragment(outcome.frames, "\"id\":46").?;
    try std.testing.expect(std.mem.indexOf(u8, link_bt_comp, "\"newText\":\"FsError`]\"") != null);
}

test "test_lsp_bidirectional_doc_and_named_arg_rename_dr33_auto_import_and_didchange_resilience" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const PosUtil = struct {
        const Coord = struct {
            line: u32,
            character: u32,
        };

        fn byteToCoord(text: []const u8, target_byte: usize) Coord {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }

        fn locate(haystack: []const u8, needle: []const u8, inner_offset: usize) Coord {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToCoord(haystack, hit_idx + inner_offset);
        }

        fn locateAfter(haystack: []const u8, needle: []const u8) Coord {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToCoord(haystack, hit_idx + needle.len);
        }

        fn countSubstr(haystack: []const u8, needle: []const u8) usize {
            if (needle.len == 0) return 0;
            var count: usize = 0;
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, haystack, pos, needle)) |found_idx| {
                count += 1;
                pos = found_idx + needle.len;
            }
            return count;
        }
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "adr27d_rename_dr33_import");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"rename-doc-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/lib.cx",
        "/# Rename & DR-33 Import Package Root\n\npub use ./caller;\npub use ./fs;\npub use ./service;\n",
    );

    const fs_cx =
        "/# Filesystem & Transport Definitions\n\n" ++
        "/| Filesystem error domain.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum FsError {\n" ++
        "    NotFound,\n" ++
        "    PermissionDenied,\n" ++
        "}\n\n" ++
        "/| Exported file descriptor wrapper.\n" ++
        "@derive(Copy)\n" ++
        "pub struct File {\n" ++
        "    pub fd: u32,\n" ++
        "}\n\n" ++
        "/| Exported directory handle.\n" ++
        "@derive(Copy)\n" ++
        "pub struct DirHandle {\n" ++
        "    pub id: u32,\n" ++
        "}\n\n" ++
        "/| Transport interface with named `timeout` parameter.\n" ++
        "pub trait Transport {\n" ++
        "    /| Dispatches a payload frame.\n" ++
        "    /|\n" ++
        "    /| : payload: Frame value.\n" ++
        "    /| : timeout: Deadline in `timeout` ticks (timeout prose stays intact).\n" ++
        "    /| => Transmitted byte count.\n" ++
        "    /| ! NotFound: Endpoint missing.\n" ++
        "    /| ! PermissionDenied: Endpoint rejected credentials.\n" ++
        "    fn send(&self, payload: u32, /, timeout: u32): u32!FsError;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/fs.cx", fs_cx);

    const service_cx =
        "/# Transport Service Implementation\n\n" ++
        "use ./fs as vfs;\n\n" ++
        "/| TCP connection endpoint.\n" ++
        "@derive(Copy)\n" ++
        "pub struct TcpConn {\n" ++
        "    pub port: u32,\n" ++
        "}\n\n" ++
        "/| UDP connection endpoint.\n" ++
        "@derive(Copy)\n" ++
        "pub struct UdpConn {\n" ++
        "    pub port: u32,\n" ++
        "}\n\n" ++
        "impl vfs.Transport for TcpConn {\n" ++
        "    /| Dispatches TCP frame.\n" ++
        "    /|\n" ++
        "    /| : payload: TCP payload value.\n" ++
        "    /| : timeout: TCP `timeout` budget.\n" ++
        "    /| => Sent count.\n" ++
        "    /| ! NotFound: Peer missing.\n" ++
        "    /| ! PermissionDenied: Peer denied access.\n" ++
        "    pub fn send(&self, payload: u32, /, timeout: u32): u32!vfs.FsError {\n" ++
        "        if timeout == 0_u32 {\n" ++
        "            return .Err(vfs.FsError.NotFound);\n" ++
        "        }\n" ++
        "        return .Ok(payload +| timeout +| self.port);\n" ++
        "    }\n" ++
        "}\n\n" ++
        "impl TcpConn | UdpConn {\n" ++
        "    /| Resets shared endpoint.\n" ++
        "    /|\n" ++
        "    /| : retry_limit: Maximum `retry_limit` attempts.\n" ++
        "    /| => Effective retry count.\n" ++
        "    pub fn reset(&self, retry_limit: u32): u32 => retry_limit +| self.port;\n" ++
        "}\n\n" ++
        "/| Reports [vfs.FsError.NotFound] from [vfs].\n" ++
        "/|\n" ++
        "/| => Constant status.\n" ++
        "/| ! NotFound: Entry absent.\n" ++
        "/| ! PermissionDenied: Entry locked.\n" ++
        "pub fn probe_err(flag_ok: bool, /): u32!vfs.FsError {\n" ++
        "    if not flag_ok {\n" ++
        "        return .Err(vfs.FsError.NotFound);\n" ++
        "    }\n" ++
        "    return .Ok(1_u32);\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/service.cx", service_cx);

    const caller_cx_v1 =
        "/# Service Caller Module\n\n" ++
        "use ./fs & .Transport;\n" ++
        "use ./service.{TcpConn, UdpConn};\n\n" ++
        "/| Dispatches one probe frame across a generic [Transport].\n" ++
        "fn send_probe[T: Transport](endpoint: &T): u32 => endpoint.send(7_u32, timeout: 50_u32) catch 0_u32;\n\n" ++
        "/| Runs transport calls with named arguments.\n" ++
        "pub fn run_calls(): u32 {\n" ++
        "    let tcp_conn = TcpConn { port: 80_u32 };\n" ++
        "    let udp_conn = UdpConn { port: 53_u32 };\n" ++
        "    return send_probe(&tcp_conn) +|\n" ++
        "        tcp_conn.reset(retry_limit: 3_u32) +|\n" ++
        "        udp_conn.reset(retry_limit: 2_u32) +|\n" ++
        "        udp_conn.port +|\n" ++
        "        fs.File { fd: 1_u32 }.fd;\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/caller.cx", caller_cx_v1);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const fs_path = try std.fmt.allocPrint(allocator, "{s}/src/fs.cx", .{ws_dir});
    defer allocator.free(fs_path);
    const fs_uri = try resolvePathToFileUri(allocator, io, fs_path);
    defer allocator.free(fs_uri);
    const storage_uri = try std.fmt.allocPrint(
        allocator,
        "{s}/src/storage.cx",
        .{ws_uri},
    );
    defer allocator.free(storage_uri);
    const service_path = try std.fmt.allocPrint(allocator, "{s}/src/service.cx", .{ws_dir});
    defer allocator.free(service_path);
    const service_uri = try resolvePathToFileUri(allocator, io, service_path);
    defer allocator.free(service_uri);
    const caller_path = try std.fmt.allocPrint(allocator, "{s}/src/caller.cx", .{ws_dir});
    defer allocator.free(caller_path);
    const caller_uri = try resolvePathToFileUri(allocator, io, caller_path);
    defer allocator.free(caller_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Open workspace in UTF-8 mode, verify `0` diagnostics, and execute bidirectional atomic `F2` renames:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_1, init_req);
    }
    try appendLspFrame(allocator, &turn_1, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &turn_1, fs_uri, 1, fs_cx);
    try appendDidOpenFrame(allocator, &turn_1, service_uri, 1, service_cx);
    try appendDidOpenFrame(allocator, &turn_1, caller_uri, 1, caller_cx_v1);

    const doc_timeout_pos = PosUtil.locate(fs_cx, "/| : timeout:", "/| : ".len + 2);
    const multi_retry_pos = PosUtil.locate(service_cx, "pub fn reset(&self, retry_limit: u32)", "pub fn reset(&self, ".len + 2);
    const doc_notfound_pos = PosUtil.locate(service_cx, "/| ! NotFound: Entry absent.", "/| ! ".len + 2);
    const alias_vfs_pos = PosUtil.locate(service_cx, "use ./fs as vfs;", "use ./fs as ".len + 1);

    const turn_1_reqs = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{fs_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{service_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{caller_uri},
        ),
        // Rename `: timeout:` from `/|` docstring -> updates `trait`, `impl`, `: timeout:`, `` `timeout` ``, and `.named_arg` label:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"deadline_ms\"}}}}",
            .{ fs_uri, doc_timeout_pos.line, doc_timeout_pos.character },
        ),
        // Rename `retry_limit` on multi-target `impl TcpConn | UdpConn` -> zero duplicate shared-span `TextEdit`s:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"max_retries\"}}}}",
            .{ service_uri, multi_retry_pos.line, multi_retry_pos.character },
        ),
        // Rename `! NotFound:` from `/|` docstring -> updates `enum FsError`, code sites, `! NotFound:`, and `[vfs.FsError.NotFound]`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"MissingEntry\"}}}}",
            .{ service_uri, doc_notfound_pos.line, doc_notfound_pos.character },
        ),
        // Rename `use ./fs as vfs` module alias -> updates `as vfs`, `vfs.*` qualifiers, `[vfs.FsError.NotFound]`, and `[vfs]`:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"fs_mod\"}}}}",
            .{ service_uri, alias_vfs_pos.line, alias_vfs_pos.character },
        ),
    };
    defer for (turn_1_reqs) |owned_req| allocator.free(owned_req);
    for (turn_1_reqs) |req_json| try appendLspFrame(allocator, &turn_1, req_json);

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    for (out_1.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":2").?, "\"items\":[]") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":3").?, "\"items\":[]") != null);
    try std.testing.expect(std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":4").?, "\"items\":[]") != null);

    // Verify `id: 10` (`timeout` -> `deadline_ms`):
    // - `fs.cx`: `: timeout:`, `` `timeout` ``, and `fn send(…, timeout: u32)` = 3 edits (English `(timeout prose…)` untouched!),
    // - `service.cx`: `: timeout:`, `` `timeout` ``, `fn send(…, timeout: u32)`, `if timeout`, `+| timeout` = 5 edits,
    // - `caller.cx`: `tcp_conn.send(7_u32, timeout: 50_u32)` = 1 clean label edit (`"newText":"deadline_ms"`, NEVER `"timeout: deadline_ms"`!):
    const ren_timeout = findFrameByIdFragment(out_1.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, fs_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, service_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, caller_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, ren_timeout, "timeout: deadline_ms") == null);
    try std.testing.expectEqual(@as(usize, 9), PosUtil.countSubstr(ren_timeout, "\"newText\":\"deadline_ms\""));

    // Verify `id: 11` (`retry_limit` -> `max_retries` on `impl TcpConn | UdpConn`):
    // - `service.cx`: `: retry_limit:`, `` `retry_limit` ``, `retry_limit: u32`, `=> retry_limit` = 4 deduplicated edits,
    // - `caller.cx`: `tcp_conn.reset(retry_limit: 3_u32)` + `udp_conn.reset(retry_limit: 2_u32)` = 2 label edits (total = 6):
    const ren_multi = findFrameByIdFragment(out_1.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, ren_multi, "retry_limit: max_retries") == null);
    try std.testing.expectEqual(@as(usize, 6), PosUtil.countSubstr(ren_multi, "\"newText\":\"max_retries\""));

    // Verify `id: 12` (`NotFound` -> `MissingEntry`):
    // - `fs.cx`: `NotFound,` + `! NotFound:` = 2 edits,
    // - `service.cx`: `! NotFound:` (x2), `vfs.FsError.NotFound` (x2), `[vfs.FsError.NotFound]` (x1) = 5 edits (total = 7):
    const ren_variant = findFrameByIdFragment(out_1.frames, "\"id\":12").?;
    try std.testing.expectEqual(@as(usize, 7), PosUtil.countSubstr(ren_variant, "\"newText\":\"MissingEntry\""));

    // Verify `id: 13` (`vfs` -> `fs_mod`):
    // - `service.cx`: `as vfs`, `vfs.Transport`, `vfs.FsError` (x4), `[vfs.FsError.NotFound]`, `[vfs]` = 8 edits:
    const ren_alias = findFrameByIdFragment(out_1.frames, "\"id\":13").?;
    try std.testing.expectEqual(@as(usize, 8), PosUtil.countSubstr(ren_alias, "\"newText\":\"fs_mod\""));

    // [2] Verify `DR-33` auto-import merging (`use ./fs;` -> `use ./fs & .FsError;`, `use ./fs as vfs;` -> `use ./fs as vfs & .File;`,
    // `use ./fs & .FsError;` -> `use ./fs & .{DirHandle, FsError};`) and `willRenameFiles` on `use ./fs & .FsError;`:
    const caller_import_probe_1 =
        "/# Service Caller Module\n\n" ++
        "use ./fs;\n\n" ++
        "pub fn probe_auto_import(): u32 {\n" ++
        "    _ = fs.File { fd: 1_u32 };\n" ++
        "    let err_probe = FsErr\n" ++
        "    return 0_u32;\n" ++
        "}\n";
    const service_import_probe =
        "/# Transport Service Implementation\n\n" ++
        "use ./fs as vfs;\n\n" ++
        "pub fn probe_alias_import(): u32 {\n" ++
        "    let file_probe = Fil\n" ++
        "    return 0_u32;\n" ++
        "}\n";
    const caller_import_probe_2 =
        "/# Service Caller Module\n\n" ++
        "use ./fs & .FsError;\n\n" ++
        "pub fn probe_dual_merge(_err: FsError): u32 {\n" ++
        "    _ = fs.File { fd: 1_u32 };\n" ++
        "    let dir_probe = DirHan\n" ++
        "    return 0_u32;\n" ++
        "}\n";

    var turn_2a: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2a.deinit(allocator);
    for ([_]struct { uri: []const u8, ver: i64, text: []const u8 }{
        .{ .uri = caller_uri, .ver = 2, .text = caller_import_probe_1 },
        .{ .uri = service_uri, .ver = 2, .text = service_import_probe },
    }) |chg| {
        var chg_buf = std.Io.Writer.Allocating.init(allocator);
        defer chg_buf.deinit();
        try chg_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&chg_buf.writer, chg.uri);
        try chg_buf.writer.print(",\"version\":{d}}},\"contentChanges\":[{{\"text\":", .{chg.ver});
        try writeEscapedJsonString(&chg_buf.writer, chg.text);
        try chg_buf.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_2a, chg_buf.written());
    }

    const fserr_comp_pos = PosUtil.locateAfter(caller_import_probe_1, "let err_probe = FsErr");
    const file_comp_pos = PosUtil.locateAfter(service_import_probe, "let file_probe = Fil");
    {
        const req_20 = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ caller_uri, fserr_comp_pos.line, fserr_comp_pos.character },
        );
        defer allocator.free(req_20);
        try appendLspFrame(allocator, &turn_2a, req_20);

        const req_21 = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":21,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ service_uri, file_comp_pos.line, file_comp_pos.character },
        );
        defer allocator.free(req_21);
        try appendLspFrame(allocator, &turn_2a, req_21);
    }

    var out_2a = try executeSessionTranscript(allocator, &session, turn_2a.items);
    defer out_2a.deinit(allocator);
    for (out_2a.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_2a.frames, "\"id\":20").?, "\"newText\":\" & .FsError\"") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_2a.frames, "\"id\":21").?, "\"newText\":\" & .File\"") != null,
    );

    var turn_2b: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2b.deinit(allocator);
    {
        var chg_dual = std.Io.Writer.Allocating.init(allocator);
        defer chg_dual.deinit();
        try chg_dual.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&chg_dual.writer, caller_uri);
        try chg_dual.writer.writeAll(",\"version\":3},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&chg_dual.writer, caller_import_probe_2);
        try chg_dual.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_2b, chg_dual.written());
    }

    const dir_comp_pos = PosUtil.locateAfter(caller_import_probe_2, "let dir_probe = DirHan");
    {
        const req_22 = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":22,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ caller_uri, dir_comp_pos.line, dir_comp_pos.character },
        );
        defer allocator.free(req_22);
        try appendLspFrame(allocator, &turn_2b, req_22);

        const req_23 = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":23,\"method\":\"workspace/willRenameFiles\",\"params\":{{" ++
                "\"files\":[{{\"oldUri\":\"{s}\",\"newUri\":\"{s}\"}}]}}}}",
            .{ fs_uri, storage_uri },
        );
        defer allocator.free(req_23);
        try appendLspFrame(allocator, &turn_2b, req_23);
    }

    var out_2b = try executeSessionTranscript(allocator, &session, turn_2b.items);
    defer out_2b.deinit(allocator);
    for (out_2b.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            findFrameByIdFragment(out_2b.frames, "\"id\":22").?,
            "\"newText\":\"{DirHandle, FsError}\"",
        ) != null,
    );
    const will_rename_frame = findFrameByIdFragment(out_2b.frames, "\"id\":23").?;
    try std.testing.expect(std.mem.indexOf(u8, will_rename_frame, "\"newText\":\"./storage as fs\"") != null);

    // [3] Incremental `didChange` break-and-restore resilience across `/|` and `use … & .…` edits (`0` `-32603` errors):
    const clean_resilience_cx =
        "/# Incremental Resilience Fixture\n\n" ++
        "use ./fs & .FsError;\n\n" ++
        "/| Validates [FsError] resilience.\n" ++
        "/|\n" ++
        "/| : code_in: Input code.\n" ++
        "/| => Checked code.\n" ++
        "/| ! NotFound: Code missing.\n" ++
        "/| ! PermissionDenied: Code denied.\n" ++
        "pub fn check_code(code_in: u32): u32!FsError {\n" ++
        "    if code_in == 0_u32 {\n" ++
        "        return .Err(FsError.NotFound);\n" ++
        "    }\n" ++
        "    return .Ok(code_in +| fs.File { fd: 2_u32 }.fd);\n" ++
        "}\n";

    var turn_3: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_3.deinit(allocator);
    {
        var base_chg = std.Io.Writer.Allocating.init(allocator);
        defer base_chg.deinit();
        try base_chg.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&base_chg.writer, caller_uri);
        try base_chg.writer.writeAll(",\"version\":4},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&base_chg.writer, clean_resilience_cx);
        try base_chg.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_3, base_chg.written());

        const sem_init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{caller_uri},
        );
        defer allocator.free(sem_init_req);
        try appendLspFrame(allocator, &turn_3, sem_init_req);
    }

    var out_3 = try executeSessionTranscript(allocator, &session, turn_3.items);
    defer out_3.deinit(allocator);
    const base_res_id = extractResultIdSlice(findFrameByIdFragment(out_3.frames, "\"id\":30").?).?;

    // Break both `use ./fs & .FsError;` (`FsError` -> ``) and `/| : code_in:` (`code_in` -> `[unclosed`) via ranged `didChange`:
    const use_sym_start = PosUtil.locate(clean_resilience_cx, "FsError;", 0);
    const use_sym_end = PosUtil.locate(clean_resilience_cx, "FsError;", "FsError".len);
    const doc_param_start = PosUtil.locate(clean_resilience_cx, "code_in: Input", 0);
    const doc_param_end = PosUtil.locate(clean_resilience_cx, "code_in: Input", "code_in".len);

    var turn_4a: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_4a.deinit(allocator);
    {
        // Edit lower range first so upper range coordinates remain valid within the same `contentChanges` batch:
        const break_chg = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\",\"version\":5}},\"contentChanges\":[" ++
                "{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"[unclosed\"}}," ++
                "{{\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"end\":{{\"line\":{d},\"character\":{d}}}}},\"text\":\"\"}}]}}}}",
            .{
                caller_uri,
                doc_param_start.line,
                doc_param_start.character,
                doc_param_end.line,
                doc_param_end.character,
                use_sym_start.line,
                use_sym_start.character,
                use_sym_end.line,
                use_sym_end.character,
            },
        );
        defer allocator.free(break_chg);
        try appendLspFrame(allocator, &turn_4a, break_chg);

        const broken_reqs = [_][]const u8{
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":31,\"method\":\"textDocument/diagnostic\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
                .{caller_uri},
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":32,\"method\":\"textDocument/semanticTokens/full/delta\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}},\"previousResultId\":\"{s}\"}}}}",
                .{ caller_uri, base_res_id },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":33,\"method\":\"textDocument/hover\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ caller_uri, doc_param_start.line, doc_param_start.character + 2 },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":34,\"method\":\"textDocument/completion\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ caller_uri, doc_param_start.line, doc_param_start.character + "[unclosed".len },
            ),
        };
        defer for (broken_reqs) |owned_req| allocator.free(owned_req);
        for (broken_reqs) |req_json| try appendLspFrame(allocator, &turn_4a, req_json);
    }

    var out_4a = try executeSessionTranscript(allocator, &session, turn_4a.items);
    defer out_4a.deinit(allocator);
    for (out_4a.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_4a.frames, "\"id\":31").?, "\"items\":[]") == null,
    );

    var turn_4b: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_4b.deinit(allocator);
    {
        // Restore clean document and verify `0` diagnostics:
        var restore_chg = std.Io.Writer.Allocating.init(allocator);
        defer restore_chg.deinit();
        try restore_chg.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&restore_chg.writer, caller_uri);
        try restore_chg.writer.writeAll(",\"version\":6},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&restore_chg.writer, clean_resilience_cx);
        try restore_chg.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_4b, restore_chg.written());

        const clean_diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":35,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{caller_uri},
        );
        defer allocator.free(clean_diag_req);
        try appendLspFrame(allocator, &turn_4b, clean_diag_req);
    }
    try appendLspFrame(allocator, &turn_4b, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_4b, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_4b = try executeSessionTranscript(allocator, &session, turn_4b.items);
    defer out_4b.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_4b.exit_code);
    for (out_4b.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_4b.frames, "\"id\":35").?, "\"items\":[]") != null,
    );
}

test "test_phase114c_post_audit_doc_check_w0214_w0416_w0417_w0420_and_cross_file_cfg_invalidation" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "p114c_post_audit_doc_sema");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"p114c-doc-sema\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/lib.cx",
        "/# Post-Audit Docstring Verification Package\n\npub use ./checks;\npub use ./ext_active;\n",
    );

    const ext_cfg_v1 =
        "@cfg(target.os == \"plan9\");\n" ++
        "/# Plan 9 Platform Overlay\n\n" ++
        "/| Mounts a Plan 9 namespace.\n" ++
        "pub fn plan9_mount(): u32 => 1_u32;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/ext_cfg.cx", ext_cfg_v1);

    const ext_active_v1 =
        "/# Active External Signatures Module\n\n" ++
        "/| Active cross-file target struct.\n" ++
        "@derive(Copy)\n" ++
        "pub struct ActiveTarget {\n" ++
        "    /| Status code.\n" ++
        "    pub code: u32,\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/ext_active.cx", ext_active_v1);

    const cross_caller_cx =
        "/# Cross-File Doc Link Caller\n" ++
        "/#\n" ++
        "/# References [./ext_cfg.plan9_mount] and [./ext_active.ActiveTarget].\n\n" ++
        "use ./checks.InternalFenceOps;\n\n" ++
        "/| Exercises intra-package `pub(pkg)` trait visibility from sibling file.\n" ++
        "fn check_fence_bound[FenceTy: InternalFenceOps](): u32 => 0_u32;\n\n" ++
        "/| Dummy implementor satisfying `InternalFenceOps`.\n" ++
        "struct NoopFence {}\n\n" ++
        "impl InternalFenceOps for NoopFence {\n" ++
        "    pub unsafe fn raw_poke(ptr_dst: *mut u8) {\n" ++
        "        _ = ptr_dst;\n" ++
        "    }\n" ++
        "}\n\n" ++
        "/| Returns constant probe.\n" ++
        "pub fn probe_links(): u32 => check_fence_bound[NoopFence]();\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/cross_caller.cx", cross_caller_cx);

    const clean_rules_cx =
        "/# Clean Prose & Internal Trait Boundary Checks\n\n" ++
        "/| Local parse error with `Empty` variant to ensure `Empty?` prose never false-positives.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum LocalParseErr {\n" ++
        "    /| Input was empty.\n" ++
        "    Empty,\n" ++
        "}\n\n" ++
        "/| First sub-error domain.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum SubErrA {\n" ++
        "    /| Colliding variant across sub-errors.\n" ++
        "    SharedCollision,\n" ++
        "    /| Unique variant in `SubErrA`.\n" ++
        "    UniqueAlpha,\n" ++
        "}\n\n" ++
        "/| Second sub-error domain.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum SubErrB {\n" ++
        "    /| Colliding variant across sub-errors.\n" ++
        "    SharedCollision,\n" ++
        "    /| Unique variant in `SubErrB`.\n" ++
        "    UniqueBeta,\n" ++
        "}\n\n" ++
        "/| Combined error catalog exercising O(V) collision detection.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum CombinedErr {\n" ++
        "    /| Wraps `SubErrA`.\n" ++
        "    @from Left(SubErrA),\n" ++
        "    /| Wraps `SubErrB`.\n" ++
        "    @from Right(SubErrB),\n" ++
        "}\n\n" ++
        "/| Package-internal trait whose `pub unsafe fn` is NOT an external `pub` boundary (`0` `W0420`).\n" ++
        "pub(pkg) trait InternalFenceOps {\n" ++
        "    /| Executes package-internal raw memory poke without requiring external `unsafe:` contract.\n" ++
        "    pub unsafe fn raw_poke(ptr_dst: *mut u8);\n" ++
        "}\n\n" ++
        "/| Validates capitalized question prose after `: param:` and `=>` (`0` `W0214`).\n" ++
        "/|\n" ++
        "/| : allow_empty: Empty? - When true, permits zero-length slices.\n" ++
        "/| => Ready?: True once initialization completes.\n" ++
        "pub fn is_prose_question_allowed(allow_empty: bool): bool => allow_empty;\n\n" ++
        "/| Resolves unambiguous unqualified `@from` variant and qualified colliding `@from` variant.\n" ++
        "/|\n" ++
        "/| : flag_val: Selector value.\n" ++
        "/| => Validated value.\n" ++
        "/| ! Left.SharedCollision: Left collision path.\n" ++
        "/| ! UniqueAlpha: Unambiguous `SubErrA` variant.\n" ++
        "/| ! UniqueBeta: Unambiguous `SubErrB` variant.\n" ++
        "pub fn check_collision_ok(flag_val: u32): u32!CombinedErr {\n" ++
        "    if flag_val == 0_u32 {\n" ++
        "        return .Err(CombinedErr.Left(SubErrA.UniqueAlpha));\n" ++
        "    }\n" ++
        "    return .Ok(flag_val);\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/checks.cx", clean_rules_cx);

    const diag_probes_cx =
        "/# Positive Diagnostic Regression Probes\n\n" ++
        "/| In-scope nominal struct for verified `SpanBox?` post-sigil `W0214` detection.\n" ++
        "@derive(Copy)\n" ++
        "pub struct SpanBox {\n" ++
        "    /| Byte length.\n" ++
        "    pub len: u32,\n" ++
        "}\n\n" ++
        "/| Leaf IO error.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum LeafIoError {\n" ++
        "    /| Access denied.\n" ++
        "    PermissionDenied,\n" ++
        "}\n\n" ++
        "/| Top CLI error wrapping `LeafIoError`.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum CliError {\n" ++
        "    /| Wrapped IO failure.\n" ++
        "    @from Io(LeafIoError),\n" ++
        "}\n\n" ++
        "/| Triggers `W0214` on transitive `CliError.Io.PermissionDenied`, `u32 = 10`, `= 0`, and `SpanBox?`.\n" ++
        "/|\n" ++
        "/| : limit_val: u32 = 10 - Maximum count.\n" ++
        "/| : offset_val: = 0 - Starting offset.\n" ++
        "/| : box_opt: SpanBox? - Optional in-scope box.\n" ++
        "/| => Decoded count.\n" ++
        "/| ! CliError.Io.PermissionDenied: Underlying IO permission failure.\n" ++
        "pub fn probe_w0214(limit_val: u32 = 10_u32, offset_val: u32 = 0_u32, box_opt: Option[SpanBox]): u32!CliError {\n" ++
        "    _ = box_opt;\n" ++
        "    if limit_val == 0_u32 {\n" ++
        "        return .Err(CliError.Io(LeafIoError.PermissionDenied));\n" ++
        "    }\n" ++
        "    return .Ok(limit_val +| offset_val);\n" ++
        "}\n\n" ++
        "/| Generic trait documenting `: encode_item:` on the trait header (`W0417`, never `W0415`).\n" ++
        "/|\n" ++
        "/| : OutBuf: Destination buffer type.\n" ++
        "/| : encode_item: Wrongly documented trait method on container.\n" ++
        "pub trait ItemEncoder[OutBuf] {\n" ++
        "    /| Encodes a value.\n" ++
        "    fn encode_item(&mut self, item_val: u32);\n" ++
        "}\n\n" ++
        "/| Unconverted foreign JSDoc/Doxygen tags (`@note`, `@throws {A|B}`, targetless `@param`) -> `W0417`.\n" ++
        "/|\n" ++
        "/| @note Must run on worker thread.\n" ++
        "/| @param\n" ++
        "/| @throws {LeafIoError|CliError} Multi-union foreign throws.\n" ++
        "pub fn probe_foreign_tags(seed_in: u32): u32 => seed_in;\n\n" ++
        "/| Receiver `: self:` must not mask `W0416` (`partial-doc-params`) for missing `: second_arg:`.\n" ++
        "/|\n" ++
        "/| : self: Receiver instance.\n" ++
        "/| : first_arg: First operand.\n" ++
        "pub fn probe_self_w0416(first_arg: u32, second_arg: u32): u32 => first_arg +| second_arg;\n\n" ++
        "/| Unknown `: bogus_param:` (`1` unknown < `2` missing) must not mask `W0416`.\n" ++
        "/|\n" ++
        "/| : alpha_arg: First operand.\n" ++
        "/| : bogus_param: Unrelated parameter.\n" ++
        "pub fn probe_unknown_lt_missing_w0416(alpha_arg: u32, beta_arg: u32, gamma_arg: u32): u32 {\n" ++
        "    return alpha_arg +| beta_arg +| gamma_arg;\n" ++
        "}\n\n" ++
        "/| Externally `pub` trait with `pub unsafe fn` missing `unsafe:` still fires `W0420`.\n" ++
        "pub trait ExternalFenceOps {\n" ++
        "    /| Missing `unsafe:` precondition on public trait method.\n" ++
        "    pub unsafe fn ext_poke(ptr_dst: *mut u8);\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/diag_probes.cx", diag_probes_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const ext_cfg_path = try std.fmt.allocPrint(allocator, "{s}/src/ext_cfg.cx", .{ws_dir});
    defer allocator.free(ext_cfg_path);
    const ext_cfg_uri = try resolvePathToFileUri(allocator, io, ext_cfg_path);
    defer allocator.free(ext_cfg_uri);
    const ext_active_path = try std.fmt.allocPrint(allocator, "{s}/src/ext_active.cx", .{ws_dir});
    defer allocator.free(ext_active_path);
    const ext_active_uri = try resolvePathToFileUri(allocator, io, ext_active_path);
    defer allocator.free(ext_active_uri);
    const cross_caller_path = try std.fmt.allocPrint(allocator, "{s}/src/cross_caller.cx", .{ws_dir});
    defer allocator.free(cross_caller_path);
    const cross_caller_uri = try resolvePathToFileUri(allocator, io, cross_caller_path);
    defer allocator.free(cross_caller_uri);
    const checks_path = try std.fmt.allocPrint(allocator, "{s}/src/checks.cx", .{ws_dir});
    defer allocator.free(checks_path);
    const checks_uri = try resolvePathToFileUri(allocator, io, checks_path);
    defer allocator.free(checks_uri);
    const diag_probes_path = try std.fmt.allocPrint(allocator, "{s}/src/diag_probes.cx", .{ws_dir});
    defer allocator.free(diag_probes_path);
    const diag_probes_uri = try resolvePathToFileUri(allocator, io, diag_probes_path);
    defer allocator.free(diag_probes_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_1, init_req);
    }
    try appendLspFrame(allocator, &turn_1, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &turn_1, ext_cfg_uri, 1, ext_cfg_v1);
    try appendDidOpenFrame(allocator, &turn_1, ext_active_uri, 1, ext_active_v1);
    try appendDidOpenFrame(allocator, &turn_1, cross_caller_uri, 1, cross_caller_cx);
    try appendDidOpenFrame(allocator, &turn_1, checks_uri, 1, clean_rules_cx);
    try appendDidOpenFrame(allocator, &turn_1, diag_probes_uri, 1, diag_probes_cx);

    const turn_1_reqs = [_][]const u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{cross_caller_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{checks_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{diag_probes_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/codeAction\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}}," ++
                "\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":99,\"character\":0}}}}," ++
                "\"context\":{{\"diagnostics\":[]}}}}}}",
            .{diag_probes_uri},
        ),
    };
    defer for (turn_1_reqs) |owned_req| allocator.free(owned_req);
    for (turn_1_reqs) |req_json| try appendLspFrame(allocator, &turn_1, req_json);

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    for (out_1.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }

    // [1] `cross_caller.cx` and `checks.cx` (`Empty?`, `Ready?`, `pub(pkg) trait` `pub unsafe fn`, O(V) collision) have `0` warnings:
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":10").?, "\"items\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":11").?, "\"items\":[]") != null,
    );

    // [2] Verify positive diagnostics on `diag_probes.cx`:
    const probes_diag = findFrameByIdFragment(out_1.frames, "\"id\":12").?;
    // `probe_w0214` emits 4 `W0214`s (`u32 = 10`, `= 0`, `SpanBox?`, and `CliError.Io.PermissionDenied`) and 0 `W0418`s:
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "W0418") == null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "redundant outer error enum prefix `CliError.`") != null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "redundant type `u32 = 10`") != null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "redundant type `= 0`") != null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "redundant type `SpanBox?`") != null);
    // Quick-fix strips `CliError.` to `Io.PermissionDenied`:
    const probes_ca = findFrameByIdFragment(out_1.frames, "\"id\":13").?;
    try std.testing.expect(std.mem.indexOf(u8, probes_ca, "Io.PermissionDenied") != null);
    // Generic `trait` `: encode_item:` + 3 unconverted foreign `@tag` lines all emit `W0417`:
    try std.testing.expect(
        std.mem.indexOf(u8, probes_diag, "trait methods and associated items are documented with `/|`") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "foreign JSDoc/Doxygen tag `@note`") != null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "foreign `@param` tag is missing") != null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "foreign `@throws` tag must name a single") != null);
    // Both `probe_self_w0416` (`missing : second_arg:`) and `probe_unknown_lt_missing_w0416` (`missing : beta_arg:, : gamma_arg:`) emit `W0416`:
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "missing `: second_arg:`") != null);
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "missing `: beta_arg:`, `: gamma_arg:`") != null);
    // `pub trait ExternalFenceOps` `pub unsafe fn ext_poke` emits `W0420`:
    try std.testing.expect(std.mem.indexOf(u8, probes_diag, "W0420") != null);

    // [3] Mutate BOTH `@cfg`-inactive `ext_cfg.cx` (`plan9_mount` -> `plan9_unmount`) and active `ext_active.cx`
    // (`ActiveTarget` -> `RenamedTarget`) via `didChange`, verifying `cross_caller.cx` invalidates and emits 2 `W0421`s:
    const ext_cfg_v2 =
        "@cfg(target.os == \"plan9\");\n" ++
        "/# Plan 9 Platform Overlay\n\n" ++
        "/| Unmounts a Plan 9 namespace.\n" ++
        "pub fn plan9_unmount(): u32 => 1_u32;\n";
    const ext_active_v2 =
        "/# Active External Signatures Module\n\n" ++
        "/| Renamed cross-file target struct.\n" ++
        "@derive(Copy)\n" ++
        "pub struct RenamedTarget {\n" ++
        "    /| Status code.\n" ++
        "    pub code: u32,\n" ++
        "}\n";

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);
    for ([_]struct { uri: []const u8, text: []const u8 }{
        .{ .uri = ext_cfg_uri, .text = ext_cfg_v2 },
        .{ .uri = ext_active_uri, .text = ext_active_v2 },
    }) |edit_spec| {
        var chg_buf = std.Io.Writer.Allocating.init(allocator);
        defer chg_buf.deinit();
        try chg_buf.writer.writeAll("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":");
        try writeEscapedJsonString(&chg_buf.writer, edit_spec.uri);
        try chg_buf.writer.writeAll(",\"version\":2},\"contentChanges\":[{\"text\":");
        try writeEscapedJsonString(&chg_buf.writer, edit_spec.text);
        try chg_buf.writer.writeAll("}]}}");
        try appendLspFrame(allocator, &turn_2, chg_buf.written());
    }
    {
        const diag_req_2 = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{cross_caller_uri},
        );
        defer allocator.free(diag_req_2);
        try appendLspFrame(allocator, &turn_2, diag_req_2);
    }
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_2, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_2.exit_code);
    const cross_diag_2 = findFrameByIdFragment(out_2.frames, "\"id\":20").?;
    try std.testing.expect(
        std.mem.indexOf(u8, cross_diag_2, "unresolved intra-doc symbol link `[./ext_cfg.plan9_mount]`") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, cross_diag_2, "unresolved intra-doc symbol link `[./ext_active.ActiveTarget]`") != null,
    );
}

test "test_phase114c_post_audit_lsp_fmt_hole_named_arg_impl_self_transitive_err_builtin_hover_and_will_rename" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const PosUtil = struct {
        const Coord = struct {
            line: u32,
            character: u32,
        };

        fn byteToCoord(text: []const u8, target_byte: usize) Coord {
            var line_idx: u32 = 0;
            var col_idx: u32 = 0;
            var idx: usize = 0;
            while (idx < target_byte and idx < text.len) : (idx += 1) {
                if (text[idx] == '\n') {
                    line_idx += 1;
                    col_idx = 0;
                } else if (text[idx] != '\r') {
                    col_idx += 1;
                }
            }
            return .{ .line = line_idx, .character = col_idx };
        }

        fn locate(haystack: []const u8, needle: []const u8, inner_offset: usize) Coord {
            const hit_idx = std.mem.indexOf(u8, haystack, needle).?;
            return byteToCoord(haystack, hit_idx + inner_offset);
        }

        fn countSubstr(haystack: []const u8, needle: []const u8) usize {
            if (needle.len == 0) return 0;
            var count: usize = 0;
            var pos: usize = 0;
            while (std.mem.indexOfPos(u8, haystack, pos, needle)) |found_idx| {
                count += 1;
                pos = found_idx + needle.len;
            }
            return count;
        }
    };

    const ws_dir = try createTempWorkspaceDir(allocator, io, "p114c_post_audit_lsp_features");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"p114c-lsp-pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/lib.cx",
        "/# Phase 11.4c Post-Audit LSP Package\n\npub use ./app;\npub use ./net_err;\n",
    );

    const net_err_cx =
        "/# Nested Transitive Error Hierarchy\n\n" ++
        "/| Lowest-level socket error.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum RawIoError {\n" ++
        "    /| Peer closed pipe.\n" ++
        "    BrokenPipe,\n" ++
        "}\n\n" ++
        "/| Mid-level transport error.\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum NetError {\n" ++
        "    /| Wraps `RawIoError`.\n" ++
        "    @from Io(RawIoError),\n" ++
        "}\n\n" ++
        "/| Top-level service error (`2`-level `@from` chain).\n" ++
        "@derive(Copy, Equatable)\n" ++
        "pub enum ServiceError {\n" ++
        "    /| Wraps `NetError`.\n" ++
        "    @from Net(NetError),\n" ++
        "}\n\n" ++
        "/| Helper struct linked via intra-doc slash path.\n" ++
        "@derive(Copy)\n" ++
        "pub struct PacketMeta {\n" ++
        "    /| Packet tag.\n" ++
        "    pub tag: u32,\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/net_err.cx", net_err_cx);

    // Doc-only file with zero `use ` statements referencing `[./net_err.PacketMeta]` and `` [`./net_err`] ``:
    const doc_notes_cx =
        "/# Architecture Notes Linking [./net_err.PacketMeta] and [`./net_err`]\n\n" ++
        "/| Returns protocol version.\n" ++
        "pub fn protocol_version(): u32 => 1_u32;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/doc_notes.cx", doc_notes_cx);

    const app_cx =
        "/# Application Entrypoints Exercising Phase 11.4c LSP Fixes\n" ++
        "/#\n" ++
        "/# Links built-ins [u32.MAX], [usize.BITS], [Option.None], [Result.Ok], and [./net_err.PacketMeta].\n\n" ++
        "use ./net_err & .{NetError, RawIoError, ServiceError};\n\n" ++
        "/| Generic container holding `Elem`.\n" ++
        "/|\n" ++
        "/| : Elem: Stored `Elem` payload type.\n" ++
        "pub struct Holder[Elem] {\n" ++
        "    /| Direct `Elem` slot and [Elem] link.\n" ++
        "    pub slot: Elem,\n" ++
        "}\n\n" ++
        "impl[ImplElem] Holder[ImplElem] {\n" ++
        "    /| Borrows the stored `ImplElem` reference and [ImplElem] link.\n" ++
        "    pub fn peek(&self): &ImplElem => &self.slot;\n\n" ++
        "    /| Shadowed `ImplElem` method generic whose docstring `ImplElem` stays untouched.\n" ++
        "    pub fn rebind[ImplElem](&self, next_val: own ImplElem): ImplElem => next_val;\n" ++
        "}\n\n" ++
        "/| Left endpoint nominal.\n" ++
        "@derive(Copy)\n" ++
        "pub struct LeftEp {\n" ++
        "    /| Port number.\n" ++
        "    pub port: u32,\n" ++
        "}\n\n" ++
        "/| Right endpoint nominal.\n" ++
        "@derive(Copy)\n" ++
        "pub struct RightEp {\n" ++
        "    /| Port number.\n" ++
        "    pub port: u32,\n" ++
        "}\n\n" ++
        "impl LeftEp | RightEp {\n" ++
        "    /| Delegates to [shared_port] on [Self].\n" ++
        "    pub fn doubled_port(&self): u32 => self.shared_port() *| 2_u32;\n\n" ++
        "    /| Reads raw port from [Self].\n" ++
        "    pub fn shared_port(&self): u32 => self.port;\n" ++
        "}\n\n" ++
        "impl u32 {\n" ++
        "    /| Clamps value via [prim_step] on [Self].\n" ++
        "    fn with_prim_step(self): u32 => self.prim_step();\n\n" ++
        "    /| Increments primitive [Self].\n" ++
        "    fn prim_step(self): u32 => self +| 1_u32;\n" ++
        "}\n\n" ++
        "/| Scales `base_val` by `scale_factor`.\n" ++
        "/|\n" ++
        "/| : base_val: Positional input.\n" ++
        "/| : scale_factor: Named `scale_factor` multiplier.\n" ++
        "/| => Scaled product.\n" ++
        "pub fn apply_scale(base_val: u32, /, scale_factor: u32): u32 => base_val *| scale_factor;\n\n" ++
        "/| Consumes interpolated runtime format arguments.\n" ++
        "fn consume_fmt_args(_fmt_payload: FmtArgs): usize => 1_usize;\n\n" ++
        "/| Sends frame across transport.\n" ++
        "/|\n" ++
        "/| : seed_val: Input frame tag.\n" ++
        "/| => Formatted status length.\n" ++
        "/| ! Net.Io.BrokenPipe: Nested 2-level pipe failure.\n" ++
        "pub fn dispatch_frame(seed_val: u32): usize!ServiceError {\n" ++
        "    if seed_val == 0_u32 {\n" ++
        "        return .Err(ServiceError.Net(NetError.Io(RawIoError.BrokenPipe)));\n" ++
        "    }\n" ++
        "    let pkt_tag = net_err.PacketMeta { tag: seed_val }.tag;\n" ++
        "    return .Ok(consume_fmt_args(f\"scaled={apply_scale(pkt_tag, scale_factor: 4_u32)} step={seed_val.with_prim_step()}\"));\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/app.cx", app_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const net_err_path = try std.fmt.allocPrint(allocator, "{s}/src/net_err.cx", .{ws_dir});
    defer allocator.free(net_err_path);
    const net_err_uri = try resolvePathToFileUri(allocator, io, net_err_path);
    defer allocator.free(net_err_uri);
    const transport_err_uri = try std.fmt.allocPrint(allocator, "{s}/src/transport_err.cx", .{ws_uri});
    defer allocator.free(transport_err_uri);
    const doc_notes_path = try std.fmt.allocPrint(allocator, "{s}/src/doc_notes.cx", .{ws_dir});
    defer allocator.free(doc_notes_path);
    const doc_notes_uri = try resolvePathToFileUri(allocator, io, doc_notes_path);
    defer allocator.free(doc_notes_uri);
    const app_path = try std.fmt.allocPrint(allocator, "{s}/src/app.cx", .{ws_dir});
    defer allocator.free(app_path);
    const app_uri = try resolvePathToFileUri(allocator, io, app_path);
    defer allocator.free(app_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
    defer session.deinit();
    session.bindInternalPointers();

    var inbound: std.ArrayListUnmanaged(u8) = .empty;
    defer inbound.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}," ++
                "\"textDocument\":{{\"diagnostic\":{{}}}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, net_err_uri, 1, net_err_cx);
    try appendDidOpenFrame(allocator, &inbound, doc_notes_uri, 1, doc_notes_cx);
    try appendDidOpenFrame(allocator, &inbound, app_uri, 1, app_cx);

    const u32_max_pos = PosUtil.locate(app_cx, "[u32.MAX]", "[u32.".len + 1);
    const usize_bits_pos = PosUtil.locate(app_cx, "[usize.BITS]", "[usize.".len + 1);
    const opt_none_pos = PosUtil.locate(app_cx, "[Option.None]", "[Option.".len + 1);
    const res_ok_pos = PosUtil.locate(app_cx, "[Result.Ok]", "[Result.".len + 1);

    const multi_self_pos = PosUtil.locate(app_cx, "on [Self].\n    pub fn doubled_port", "on [".len + 1);
    const multi_sib_pos = PosUtil.locate(app_cx, "[shared_port]", 2);
    const prim_self_pos = PosUtil.locate(app_cx, "on [Self].\n    fn with_prim_step", "on [".len + 1);
    const prim_sib_pos = PosUtil.locate(app_cx, "[prim_step]", 2);

    const err_net_pos = PosUtil.locate(app_cx, "! Net.Io.BrokenPipe:", "! ".len + 1);
    const err_mid_io_pos = PosUtil.locate(app_cx, "! Net.Io.BrokenPipe:", "! Net.".len + 1);
    const err_leaf_pos = PosUtil.locate(app_cx, "! Net.Io.BrokenPipe:", "! Net.Io.".len + 2);

    const hole_named_arg_pos = PosUtil.locate(app_cx, "scale_factor: 4_u32", 3);
    const holder_elem_pos = PosUtil.locate(app_cx, "Direct `Elem` slot", "Direct `".len + 1);
    const impl_elem_pos = PosUtil.locate(app_cx, "impl[ImplElem]", "impl[".len + 2);

    const rpcPosReq = struct {
        fn build(
            alloc: std.mem.Allocator,
            req_id: u32,
            method: []const u8,
            uri: []const u8,
            coord: PosUtil.Coord,
            extra_tail: []const u8,
        ) ![]u8 {
            return std.fmt.allocPrint(
                alloc,
                "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"{s}\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}{s}}}}}",
                .{ req_id, method, uri, coord.line, coord.character, extra_tail },
            );
        }
    }.build;

    const req_list = [_][]u8{
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        ),
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{doc_notes_uri},
        ),
        // Built-in associated constant & variant hovers:
        try rpcPosReq(allocator, 10, "textDocument/hover", app_uri, u32_max_pos, ""),
        try rpcPosReq(allocator, 11, "textDocument/hover", app_uri, usize_bits_pos, ""),
        try rpcPosReq(allocator, 12, "textDocument/hover", app_uri, opt_none_pos, ""),
        try rpcPosReq(allocator, 13, "textDocument/hover", app_uri, res_ok_pos, ""),
        // `[Self]` & `[sibling]` in multi-target `impl` and primitive `impl u32`:
        try rpcPosReq(allocator, 20, "textDocument/hover", app_uri, multi_self_pos, ""),
        try rpcPosReq(allocator, 21, "textDocument/hover", app_uri, multi_sib_pos, ""),
        try rpcPosReq(allocator, 22, "textDocument/definition", app_uri, multi_sib_pos, ""),
        try rpcPosReq(allocator, 23, "textDocument/hover", app_uri, prim_self_pos, ""),
        try rpcPosReq(allocator, 24, "textDocument/hover", app_uri, prim_sib_pos, ""),
        try rpcPosReq(allocator, 25, "textDocument/definition", app_uri, prim_sib_pos, ""),
        try rpcPosReq(allocator, 26, "textDocument/rename", app_uri, prim_sib_pos, ",\"newName\":\"prim_advance\""),
        // 2-level transitive `@from` `! Net.Io.BrokenPipe:` hover, definition, and rename on middle segment `Io`:
        try rpcPosReq(allocator, 30, "textDocument/hover", app_uri, err_net_pos, ""),
        try rpcPosReq(allocator, 31, "textDocument/hover", app_uri, err_mid_io_pos, ""),
        try rpcPosReq(allocator, 32, "textDocument/definition", app_uri, err_mid_io_pos, ""),
        try rpcPosReq(allocator, 33, "textDocument/hover", app_uri, err_leaf_pos, ""),
        try rpcPosReq(allocator, 34, "textDocument/rename", app_uri, err_mid_io_pos, ",\"newName\":\"TransportIo\""),
        // `.named_arg` inside `f"…"` interpolation hole hover & bidirectional rename:
        try rpcPosReq(allocator, 40, "textDocument/hover", app_uri, hole_named_arg_pos, ""),
        try rpcPosReq(allocator, 41, "textDocument/rename", app_uri, hole_named_arg_pos, ",\"newName\":\"factor_mul\""),
        // `F2` rename initiated directly on `` `Elem` `` inside `Holder.slot` member docstring + `impl[ImplElem]` shadowing guard:
        try rpcPosReq(allocator, 50, "textDocument/rename", app_uri, holder_elem_pos, ",\"newName\":\"Payload\""),
        try rpcPosReq(allocator, 51, "textDocument/rename", app_uri, impl_elem_pos, ",\"newName\":\"ItemTy\""),
        // `workspace/willRenameFiles` rewriting intra-doc slash links `[./net_err.PacketMeta]` and `` [`./net_err`] ``:
        try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":60,\"method\":\"workspace/willRenameFiles\",\"params\":{{" ++
                "\"files\":[{{\"oldUri\":\"{s}\",\"newUri\":\"{s}\"}}]}}}}",
            .{ net_err_uri, transport_err_uri },
        ),
    };
    defer for (req_list) |owned_req| allocator.free(owned_req);
    for (req_list) |req_json| try appendLspFrame(allocator, &inbound, req_json);
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var outcome = try executeSessionTranscript(allocator, &session, inbound.items);
    defer outcome.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), outcome.exit_code);
    for (outcome.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }

    // [1] Zero diagnostics on `app.cx` and `doc_notes.cx`:
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":2").?, "\"items\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":3").?, "\"items\":[]") != null,
    );

    // [2] Built-in `[u32.MAX]`, `[usize.BITS]`, `[Option.None]`, and `[Result.Ok]` hovers:
    const hover_u32_max = findFrameByIdFragment(outcome.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_u32_max, "pub const u32.MAX: u32") != null);
    const hover_usize_bits = findFrameByIdFragment(outcome.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_usize_bits, "pub const usize.BITS: u32") != null);
    const hover_opt_none = findFrameByIdFragment(outcome.frames, "\"id\":12").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_opt_none, "Option[T].None") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_opt_none, "pub enum Option") == null);
    const hover_res_ok = findFrameByIdFragment(outcome.frames, "\"id\":13").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_res_ok, "Result[T, E].Ok(T)") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_res_ok, "pub enum Result") == null);

    // [3] `[Self]` and `[sibling]` inside `impl LeftEp | RightEp` and `impl u32`:
    const hover_multi_self = findFrameByIdFragment(outcome.frames, "\"id\":20").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_multi_self, "type Self ∈ {LeftEp, RightEp}") != null);
    const hover_multi_sib = findFrameByIdFragment(outcome.frames, "\"id\":21").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_multi_sib, "pub fn shared_port(&self): u32") != null);
    const shared_port_decl = PosUtil.locate(app_cx, "pub fn shared_port", "pub fn ".len);
    const expected_shared_def = try std.fmt.allocPrint(
        allocator,
        "\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ shared_port_decl.line, shared_port_decl.character },
    );
    defer allocator.free(expected_shared_def);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":22").?, expected_shared_def) != null,
    );

    const hover_prim_self = findFrameByIdFragment(outcome.frames, "\"id\":23").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_prim_self, "```corex\\nu32\\n```") != null);
    const hover_prim_sib = findFrameByIdFragment(outcome.frames, "\"id\":24").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_prim_sib, "fn prim_step(self): u32") != null);
    const prim_step_decl = PosUtil.locate(app_cx, "fn prim_step", "fn ".len);
    const expected_prim_def = try std.fmt.allocPrint(
        allocator,
        "\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ prim_step_decl.line, prim_step_decl.character },
    );
    defer allocator.free(expected_prim_def);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":25").?, expected_prim_def) != null,
    );
    // Rename `[prim_step]` -> `[prim_advance]` + `self.prim_advance()` + `fn prim_advance` = 3 edits:
    const ren_prim_sib = findFrameByIdFragment(outcome.frames, "\"id\":26").?;
    try std.testing.expectEqual(@as(usize, 3), PosUtil.countSubstr(ren_prim_sib, "\"newText\":\"prim_advance\""));

    // [4] 2-level transitive `@from` `! Net.Io.BrokenPipe:` hover, definition, and rename on middle segment `Io`:
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":30").?, "ServiceError.Net(NetError)") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":31").?, "NetError.Io(RawIoError)") != null,
    );
    const io_var_decl = PosUtil.locate(net_err_cx, "@from Io(RawIoError)", "@from ".len);
    const expected_io_def = try std.fmt.allocPrint(
        allocator,
        "\"uri\":\"{s}\",\"range\":{{\"start\":{{\"line\":{d},\"character\":{d}}}",
        .{ net_err_uri, io_var_decl.line, io_var_decl.character },
    );
    defer allocator.free(expected_io_def);
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":32").?, expected_io_def) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(outcome.frames, "\"id\":33").?, "RawIoError.BrokenPipe") != null,
    );
    // Renaming middle `Io` -> `TransportIo` updates `net_err.cx` (`@from Io`), `! Net.Io.BrokenPipe:`, and `NetError.Io(…)` = 3 edits:
    const ren_mid_io = findFrameByIdFragment(outcome.frames, "\"id\":34").?;
    try std.testing.expectEqual(@as(usize, 3), PosUtil.countSubstr(ren_mid_io, "\"newText\":\"TransportIo\""));

    // [5] `.named_arg` inside `f"…"` hole hover and rename (`scale_factor` -> `factor_mul`):
    const hover_hole_named = findFrameByIdFragment(outcome.frames, "\"id\":40").?;
    try std.testing.expect(std.mem.indexOf(u8, hover_hole_named, "```corex\\nscale_factor: u32\\n```") != null);
    try std.testing.expect(std.mem.indexOf(u8, hover_hole_named, "Named `scale_factor` multiplier.") != null);
    const ren_hole_named = findFrameByIdFragment(outcome.frames, "\"id\":41").?;
    try std.testing.expect(std.mem.indexOf(u8, ren_hole_named, "scale_factor: factor_mul") == null);
    // Updates `: scale_factor:`, `` `scale_factor` `` (x2), `scale_factor: u32`, `* scale_factor`, and hole `scale_factor:` = 6 edits:
    try std.testing.expectEqual(@as(usize, 6), PosUtil.countSubstr(ren_hole_named, "\"newText\":\"factor_mul\""));

    // [6] `F2` rename on `` `Elem` `` inside `Holder.slot` member docstring (`Elem` -> `Payload`) and `impl[ImplElem]` (`ImplElem` -> `ItemTy`):
    // `Holder[Elem]`: `Holder` doc `` `Elem` `` (x2) + `: Elem:` (x1), `Holder[Elem]` (x1), `slot` doc `` `Elem` `` (x1) + `[Elem]` (x1),
    // `pub slot: Elem` (x1) = 7 edits.
    // `impl[ImplElem]`: `impl[ImplElem]` (x1), `Holder[ImplElem]` (x1), `peek` doc `` `ImplElem` `` (x1) + `[ImplElem]` (x1),
    // `: &ImplElem` (x1) = 5 edits (leaving shadowed `fn rebind[ImplElem]` and its docstring completely untouched!):
    const ren_holder_elem = findFrameByIdFragment(outcome.frames, "\"id\":50").?;
    try std.testing.expectEqual(@as(usize, 7), PosUtil.countSubstr(ren_holder_elem, "\"newText\":\"Payload\""));
    const ren_impl_elem = findFrameByIdFragment(outcome.frames, "\"id\":51").?;
    try std.testing.expectEqual(@as(usize, 5), PosUtil.countSubstr(ren_impl_elem, "\"newText\":\"ItemTy\""));

    // [7] `workspace/willRenameFiles` (`src/net_err.cx` -> `src/transport_err.cx`):
    // Rewrites `use ./net_err` AND `[./net_err.PacketMeta]` in `app.cx`, plus `[./net_err.PacketMeta]` and `` [`./net_err`] ``
    // in `doc_notes.cx` (with zero `as net_err` inside `[…]` links and `[cx/fs.File]` untouched!):
    const will_ren = findFrameByIdFragment(outcome.frames, "\"id\":60").?;
    try std.testing.expect(std.mem.indexOf(u8, will_ren, doc_notes_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, will_ren, app_uri) != null);
    try std.testing.expect(std.mem.indexOf(u8, will_ren, "\"newText\":\"./transport_err as net_err\"") != null);
    try std.testing.expectEqual(@as(usize, 3), PosUtil.countSubstr(will_ren, "\"newText\":\"./transport_err\""));
}
