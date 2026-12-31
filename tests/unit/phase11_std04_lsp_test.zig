//! Phase 11.3 (`STD-04`) Language Server Protocol (`LSP 3.17`) End-to-End Verification Suite
//!
//! Exercises `corex.lsp_server.LspSession` across the Phase 11.3 / Phase 11.4a standard library modules
//! (`stdlib/cx/cli.cx`, `stdlib/cx/serde.cx`, `stdlib/cx/serde/{json,toml}.cx`, `stdlib/cx/test.cx`,
//! `stdlib/cx/test/sim.cx`, and `stdlib/cx/bench.cx`) plus a multi-file consumer workspace using
//! `@cli_command`, `@arg`, `@flag`, `@serde`, `@derive(Serialize, Deserialize, Arbitrary)`,
//! `@no_fuzz_instrument`, `@black_box`, `test`, `async test`, and `bench`.
//!
//! All workspace fixtures execute inside isolated `.zig-cache/tmp/phase11_std04_lsp_*` directories
//! under `std.testing.allocator` with zero memory leaks and zero host-state side effects.

const std = @import("std");
const corex = @import("corex");

const lsp_server = corex.lsp_server;

// ---------------------------------------- TYPES ----------------------------------------

/// Zero-based UTF-8 `(line, character)` coordinate pair used in LSP request payloads.
const LineChar = struct {
    /// Zero-based line index.
    line: u32,
    /// Zero-based UTF-8 column byte index.
    character: u32,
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

/// Rename verification specification pairing a source cursor with its expected placeholder and target name.
const RenameProbeSpec = struct {
    /// Zero-based cursor coordinate inside `src/app.cx`.
    position: LineChar,
    /// Expected `prepareRename` `"placeholder"` identifier slice.
    placeholder: []const u8,
    /// Replacement identifier passed to `textDocument/rename`.
    new_name: []const u8,
    /// Expected declaration + reference edit count inside `src/app.cx`.
    expected_count: usize,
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

/// Feeds `inbound_bytes` into an existing `LspSession` and extracts all outbound JSON bodies.
fn executeSessionTranscript(
    allocator: std.mem.Allocator,
    session: *lsp_server.LspSession,
    inbound_bytes: []const u8,
) !LspTranscriptOutcome {
    var fixed_reader = std.Io.Reader.fixed(inbound_bytes);
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();

    return buildTranscriptOutcome(
        allocator,
        try session.feedStream(&fixed_reader, &out_alloc.writer),
        out_alloc.written(),
    );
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

// ------------- Position & Token Invariant Helpers -------------

/// Converts a UTF-8 byte offset inside `text` to a zero-based `(line, character)` coordinate.
fn byteOffsetToLineChar(text: []const u8, byte_offset: usize) LineChar {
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

/// Locates `needle` + `inner_offset` inside `haystack` as a zero-based `(line, character)` coordinate.
fn locateOffset(haystack: []const u8, needle: []const u8, inner_offset: usize) LineChar {
    return byteOffsetToLineChar(haystack, std.mem.indexOf(u8, haystack, needle).? + inner_offset);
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

/// Validates non-empty, strictly monotonic non-overlapping semantic tokens plus `/#` and `/|` 2-byte markers.
fn verifyModuleSemanticTokens(sem_tokens: []const u32, source_text: []const u8) !void {
    try std.testing.expect(sem_tokens.len >= 20);
    try std.testing.expectEqual(@as(usize, 0), sem_tokens.len % 5);

    var line_starts: std.ArrayListUnmanaged(usize) = .empty;
    defer line_starts.deinit(std.testing.allocator);
    try line_starts.append(std.testing.allocator, 0);
    for (source_text, 0..) |byte_val, i| {
        if (byte_val == '\n') {
            try line_starts.append(std.testing.allocator, i + 1);
        }
    }

    var abs_line: u32 = 0;
    var abs_col: u32 = 0;
    var prev_line_end: u32 = 0;
    var has_prev_tok = false;
    var has_mod_doc_marker = false;
    var has_item_doc_marker = false;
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
                if (std.mem.eql(u8, marker_slice, "/#")) has_mod_doc_marker = true;
                if (std.mem.eql(u8, marker_slice, "/|")) has_item_doc_marker = true;
            }
        }
    }
    try std.testing.expect(has_mod_doc_marker);
    try std.testing.expect(has_item_doc_marker);
}

// ----------------- Workspace Fixture Helpers ------------------

/// Creates an isolated `.zig-cache/tmp/phase11_std04_lsp_<label>_<seq>` directory and returns its relative path.
fn createTempWorkspaceDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const rel_dir = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/tmp/phase11_std04_lsp_{s}_{d}",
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

// -------------- Phase 11.3 STD-04 LSP E2E Suite ---------------

test "test_lsp_phase11_std04_cli_serde_test_bench_end_to_end_verification" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "e2e");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase11-std04\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    const ws_root_cx =
        "/# STD-04 LSP Verification Workspace Root\n" ++
        "/#\n" ++
        "/# Mounts the `STD-04` verification module `app`.\n\n" ++
        "/| End-to-end `STD-04` consumer module exercising `cx/{cli, serde, test, bench}`.\n" ++
        "pub use ./app;\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/lib.cx", ws_root_cx);

    const app_cx =
        "/# Phase 11.3 STD-04 End-to-End IDE Verification Fixture\n" ++
        "/#\n" ++
        "/# Exercises `@cli_command`, `@flag`, `@arg`, `@serde`, `@derive(Serialize, Deserialize, Arbitrary)`,\n" ++
        "/# `@no_fuzz_instrument`, `@black_box`, `test`, `async test`, and `bench` under `corex lsp`.\n\n" ++
        "use cx/cli;\n" ++
        "use cx/mem.Arena;\n" ++
        "use cx/serde;\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Declarative CLI options parsed in zero heap allocations.\n" ++
        "@cli_command(name=\"std04-probe\", version=\"0.1.0\", about=\"STD-04 LSP probe\")\n" ++
        "@derive(Copy, Equatable, Clone, Debug, Default)\n" ++
        "pub struct AppCli {\n" ++
        "    /| Target manifest path argument.\n" ++
        "    @arg(short='m', long=\"manifest\", value_name=\"FILE\")\n" ++
        "    pub manifest_path: str = \"corex.toml\",\n" ++
        "    /| Enables verbose diagnostic tracing.\n" ++
        "    @flag(short='v', long=\"verbose\", negatable=true)\n" ++
        "    pub is_verbose: bool = false,\n" ++
        "}\n\n" ++
        "/| Serializable wire payload for JSON and TOML codecs.\n" ++
        "@serde(rename_all=.SnakeCase, deny_unknown_fields=true)\n" ++
        "@derive(Copy, Equatable, Clone, Debug, Default, Serialize, Deserialize, Arbitrary)\n" ++
        "pub struct AppPayload {\n" ++
        "    /| Retry limit persisted in wire payloads.\n" ++
        "    @serde(rename=\"retry_budget\")\n" ++
        "    pub retry_limit: u32 = 2_u32,\n" ++
        "    /| Optional label elided when `.None`.\n" ++
        "    @serde(skip_if_none=true)\n" ++
        "    pub tag_label: str? = .None,\n" ++
        "}\n\n" ++
        "// -------------------------------------- INTERNALS --------------------------------------\n" ++
        "/| Scales `base_limit` when verbose tracing is active.\n" ++
        "fn scale_retry_limit(base_limit: u32, is_verbose: bool, /): u32 {\n" ++
        "    return if is_verbose => base_limit +| 2_u32 else base_limit;\n" ++
        "}\n\n" ++
        "// ------------------------------------- PUBLIC API --------------------------------------\n" ++
        "/| Parses CLI tokens and guards result via `@black_box` without SanCov instrumentation.\n" ++
        "@no_fuzz_instrument @no_alloc\n" ++
        "pub fn parse_probe_cli(raw_args: &[str], /): AppCli!cli.CliError {\n" ++
        "    let parsed_cli = cx.cli.parse_from_slice[AppCli](raw_args)?;\n" ++
        "    return .Ok(@black_box(parsed_cli));\n" ++
        "}\n\n" ++
        "/| Decodes JSON, patches TOML CST, and computes MAD benchmark statistics.\n" ++
        "pub fn run_serde_and_bench_probe(\n" ++
        "    arena: &mut Arena,\n" ++
        "    json_src: str,\n" ++
        "    toml_src: str,\n" ++
        "    samples_ns: &mut [f64],\n" ++
        "    is_verbose: bool,\n" ++
        "    /,\n" ++
        "): u32!serde.SerdeError {\n" ++
        "    let decoded_dto = cx.serde.json.from_str[AppPayload](&mut arena.*, json_src)?;\n" ++
        "    let parsed_cst = cx.serde.toml.parse_cst(&mut arena.*, toml_src)?;\n" ++
        "    var editor = cx.serde.toml.TomlEditor.new(&mut arena.*, &parsed_cst);\n" ++
        "    editor.set_key(&[\"package\"], \"edition\", \"\\\"2026\\\"\");\n" ++
        "    let patched_len = editor.apply_to_str().len() as% u32;\n" ++
        "    let mad_stats = cx.bench.compute_mad_stats(samples_ns);\n" ++
        "    let scaled = scale_retry_limit(decoded_dto.retry_limit, is_verbose);\n" ++
        "    let combined_score = scaled +| patched_len +| mad_stats.sample_count;\n" ++
        "    return .Ok(combined_score +| (if combined_score > 0_u32 => 1_u32 else 0_u32));\n" ++
        "}\n\n" ++
        "// ---------------------------------------- TESTS ----------------------------------------\n" ++
        "test \"std04 unit and deterministic sim probe\" {\n" ++
        "    let argv: [str; 2] = [\"std04-probe\", \"--verbose\"];\n" ++
        "    let cli_res = parse_probe_cli(&argv);\n" ++
        "    assert(cli_res is .Ok(_));\n" ++
        "    let sim_res = cx.test.sim.run(\n" ++
        "        || {\n" ++
        "            let kept = @black_box(7_u64);\n" ++
        "            assert(kept == 7_u64);\n" ++
        "        },\n" ++
        "        config=cx.test.sim.SimConfig { seed: 0x1234_u64, oom_mode: .Off, .. },\n" ++
        "    );\n" ++
        "    assert(sim_res is .Ok(_));\n" ++
        "}\n\n" ++
        "test \"std04 structured property probe\" (sample_inp: AppPayload) {\n" ++
        "    let effective_limit = scale_retry_limit(sample_inp.retry_limit, false);\n" ++
        "    assert(effective_limit >= sample_inp.retry_limit);\n" ++
        "}\n\n" ++
        "async test \"std04 async yield probe\": unit!i32 {\n" ++
        "    cx.async.yield_now().await;\n" ++
        "    .Ok({})\n" ++
        "}\n\n" ++
        "bench \"std04 mad stats microbench\" (bencher: &mut Bencher) {\n" ++
        "    var local_samples: [f64; 4] = [10.0, 11.0, 10.5, 50.0];\n" ++
        "    bencher.iter(|| cx.bench.compute_mad_stats(&mut local_samples));\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/app.cx", app_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const app_path = try std.fmt.allocPrint(allocator, "{s}/src/app.cx", .{ws_dir});
    defer allocator.free(app_path);
    const app_uri = try resolvePathToFileUri(allocator, io, app_path);
    defer allocator.free(app_uri);

    const serde_json_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/serde/json.cx");
    defer allocator.free(serde_json_uri);
    const serde_toml_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/serde/toml.cx");
    defer allocator.free(serde_toml_uri);
    const test_sim_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/test/sim.cx");
    defer allocator.free(test_sim_uri);

    const std04_paths = [_][]const u8{
        "stdlib/cx/cli.cx",
        "stdlib/cx/serde.cx",
        "stdlib/cx/test.cx",
        "stdlib/cx/bench.cx",
    };
    var std04_uris: [std04_paths.len][]u8 = undefined;
    var std04_sources: [std04_paths.len][]u8 = undefined;
    var loaded_std04: usize = 0;
    defer {
        var i: usize = 0;
        while (i < loaded_std04) : (i += 1) {
            allocator.free(std04_uris[i]);
            allocator.free(std04_sources[i]);
        }
    }
    for (std04_paths, 0..) |mod_rel_path, i| {
        std04_uris[i] = try resolvePathToFileUri(allocator, io, mod_rel_path);
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(io, mod_rel_path, allocator, .limited(8 * 1024 * 1024));
        defer allocator.free(raw_bytes);
        var lf_buf: std.ArrayListUnmanaged(u8) = .empty;
        errdefer lf_buf.deinit(allocator);
        try lf_buf.ensureTotalCapacity(allocator, raw_bytes.len);
        for (raw_bytes) |ch_byte| {
            if (ch_byte != '\r') lf_buf.appendAssumeCapacity(ch_byte);
        }
        std04_sources[i] = try lf_buf.toOwnedSlice(allocator);
        loaded_std04 += 1;
    }

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{ .is_internal_core = true });
    defer session.deinit();
    session.bindInternalPointers();

    // [1] Initialize workspace without `textDocument.diagnostic` so both push `publishDiagnostics` and pull
    // `textDocument/diagnostic` are verified, `didOpen` all 4 `STD-04` modules + `src/app.cx`, and inspect tokens:
    var turn_1: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_1.deinit(allocator);
    {
        const init_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{" ++
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &turn_1, init_req);
    }
    try appendLspFrame(allocator, &turn_1, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    for (std04_uris, std04_sources) |mod_uri, mod_src| {
        try appendDidOpenFrame(allocator, &turn_1, mod_uri, 1, mod_src);
    }
    try appendDidOpenFrame(allocator, &turn_1, app_uri, 1, app_cx);

    for (std04_uris, 0..) |mod_uri, i| {
        const sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{ 10 + i, mod_uri },
        );
        defer allocator.free(sem_req);
        try appendLspFrame(allocator, &turn_1, sem_req);
    }
    {
        const app_sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(app_sem_req);
        try appendLspFrame(allocator, &turn_1, app_sem_req);

        const app_diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(app_diag_req);
        try appendLspFrame(allocator, &turn_1, app_diag_req);
    }

    var out_1 = try executeSessionTranscript(allocator, &session, turn_1.items);
    defer out_1.deinit(allocator);
    for (out_1.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }

    // Confirm all canonical `core/` and `stdlib/cx/` modules are mounted inside `session`:
    for (corex.query_db.STD_CORE_CANONICAL_MODULES) |std_rel_path| {
        const std_fid = try session.vfs.resolveOrCreatePath(io, std_rel_path, .std_core);
        try std.testing.expect(session.mounted_file_set.contains(std_fid.asInt()));
    }

    // Verify monotonic `semanticTokens/full` across all 4 `STD-04` modules + `src/app.cx` and `0` diagnostics:
    for (std04_sources, 0..) |mod_src, i| {
        var id_frag_buf: [24]u8 = undefined;
        const sem_frame = findFrameByIdFragment(
            out_1.frames,
            try std.fmt.bufPrint(&id_frag_buf, "\"id\":{d}", .{10 + i}),
        ).?;
        const sem_tokens = try extractJsonU32Array(allocator, sem_frame, "\"data\":[");
        defer allocator.free(sem_tokens);
        try verifyModuleSemanticTokens(sem_tokens, mod_src);
    }
    const app_sem_v1_frame = findFrameByIdFragment(out_1.frames, "\"id\":14").?;
    const app_v1_res_id = try allocator.dupe(u8, extractResultIdSlice(app_sem_v1_frame).?);
    defer allocator.free(app_v1_res_id);
    {
        const app_sem_tokens = try extractJsonU32Array(allocator, app_sem_v1_frame, "\"data\":[");
        defer allocator.free(app_sem_tokens);
        try verifyModuleSemanticTokens(app_sem_tokens, app_cx);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_1.frames, "\"id\":15").?, "\"items\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out_1.frames, app_uri).?, "\"diagnostics\":[]") != null,
    );

    // [2] Verify `hover`, `codeLens`, `documentSymbol`, cross-module `definition` & `references` into
    // `stdlib/cx/{cli,serde,test,bench}.cx`, and `prepareRename` + `rename` (`F2`) across local, field, and fn:
    const parse_from_slice_pos = locateOffset(app_cx, "cx.cli.parse_from_slice", "cx.cli.".len + 2);
    const json_from_str_pos = locateOffset(app_cx, "cx.serde.json.from_str", "cx.serde.json.".len + 2);
    const toml_editor_pos = locateOffset(app_cx, "cx.serde.toml.TomlEditor", "cx.serde.toml.".len + 2);
    const sim_run_pos = locateOffset(app_cx, "cx.test.sim.run", "cx.test.sim.".len + 1);
    const compute_mad_pos = locateOffset(app_cx, "cx.bench.compute_mad_stats", "cx.bench.".len + 2);
    const black_box_pos = locateOffset(app_cx, "@black_box(parsed_cli)", 2);
    const no_fuzz_attr_pos = locateOffset(app_cx, "@no_fuzz_instrument @no_alloc", 2);
    const bencher_ty_pos = locateOffset(app_cx, "&mut Bencher", "&mut ".len + 2);

    const local_ren_pos = locateOffset(app_cx, "let combined_score =", "let ".len + 2);
    const field_ren_pos = locateOffset(app_cx, "pub retry_limit: u32", "pub ".len + 2);
    const fn_ren_pos = locateOffset(app_cx, "fn scale_retry_limit(", "fn ".len + 2);

    var turn_2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_2.deinit(allocator);

    const hover_positions = [_]LineChar{
        parse_from_slice_pos,
        json_from_str_pos,
        toml_editor_pos,
        sim_run_pos,
        compute_mad_pos,
        black_box_pos,
        no_fuzz_attr_pos,
        bencher_ty_pos,
    };
    for (hover_positions, 0..) |hover_pos, i| {
        const req_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 20 + i, app_uri, hover_pos.line, hover_pos.character },
        );
        defer allocator.free(req_json);
        try appendLspFrame(allocator, &turn_2, req_json);
    }

    {
        const lens_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":28,\"method\":\"textDocument/codeLens\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(lens_req);
        try appendLspFrame(allocator, &turn_2, lens_req);

        const sym_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":29,\"method\":\"textDocument/documentSymbol\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(sym_req);
        try appendLspFrame(allocator, &turn_2, sym_req);
    }

    const def_specs = [_]struct {
        /// Zero-based cursor coordinate inside `src/app.cx`.
        position: LineChar,
        /// Expected target `file://` URI returned by `textDocument/definition`.
        expected_uri: []const u8,
    }{
        .{ .position = parse_from_slice_pos, .expected_uri = std04_uris[0] },
        .{ .position = json_from_str_pos, .expected_uri = serde_json_uri },
        .{ .position = toml_editor_pos, .expected_uri = serde_toml_uri },
        .{ .position = sim_run_pos, .expected_uri = test_sim_uri },
        .{ .position = compute_mad_pos, .expected_uri = std04_uris[3] },
    };
    for (def_specs, 0..) |def_spec, i| {
        const req_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 30 + i, app_uri, def_spec.position.line, def_spec.position.character },
        );
        defer allocator.free(req_json);
        try appendLspFrame(allocator, &turn_2, req_json);
    }

    {
        const cross_refs_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":35,\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ app_uri, compute_mad_pos.line, compute_mad_pos.character },
        );
        defer allocator.free(cross_refs_req);
        try appendLspFrame(allocator, &turn_2, cross_refs_req);
    }

    const rename_specs = [_]RenameProbeSpec{
        .{
            .position = local_ren_pos,
            .placeholder = "combined_score",
            .new_name = "merged_score",
            .expected_count = 3,
        },
        .{
            .position = field_ren_pos,
            .placeholder = "retry_limit",
            .new_name = "max_retries",
            .expected_count = 4,
        },
        .{
            .position = fn_ren_pos,
            .placeholder = "scale_retry_limit",
            .new_name = "adjust_retry_limit",
            .expected_count = 3,
        },
    };
    for (rename_specs, 0..) |ren_spec, i| {
        const refs_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/references\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"context\":{{\"includeDeclaration\":true}}}}}}",
            .{ 40 + i, app_uri, ren_spec.position.line, ren_spec.position.character },
        );
        defer allocator.free(refs_json);
        try appendLspFrame(allocator, &turn_2, refs_json);

        const prep_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 50 + i, app_uri, ren_spec.position.line, ren_spec.position.character },
        );
        defer allocator.free(prep_json);
        try appendLspFrame(allocator, &turn_2, prep_json);

        const ren_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}," ++
                "\"newName\":\"{s}\"}}}}",
            .{ 60 + i, app_uri, ren_spec.position.line, ren_spec.position.character, ren_spec.new_name },
        );
        defer allocator.free(ren_json);
        try appendLspFrame(allocator, &turn_2, ren_json);
    }

    const lib_cx_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/lib.cx");
    defer allocator.free(lib_cx_uri);
    const schema_and_derive_probes = [_]struct {
        /// Zero-based cursor coordinate inside `src/app.cx`.
        position: LineChar,
        /// Expected substring inside the `textDocument/hover` Markdown card.
        expected_hover: []const u8,
        /// Expected target `file://` URI returned by `textDocument/definition`.
        expected_def_uri: []const u8,
    }{
        .{
            .position = locateOffset(app_cx, "@cli_command(name=", 2),
            .expected_hover = "pub struct CliCommandAttr",
            .expected_def_uri = std04_uris[0],
        },
        .{
            .position = locateOffset(app_cx, "@arg(short=", 2),
            .expected_hover = "pub struct ArgAttr",
            .expected_def_uri = std04_uris[0],
        },
        .{
            .position = locateOffset(app_cx, "@flag(short=", 2),
            .expected_hover = "pub struct FlagAttr",
            .expected_def_uri = std04_uris[0],
        },
        .{
            .position = locateOffset(app_cx, "@serde(rename_all=", 2),
            .expected_hover = "pub struct SerdeAttr",
            .expected_def_uri = std04_uris[1],
        },
        .{
            .position = locateOffset(app_cx, "Default, Serialize, Deserialize, Arbitrary)", 1),
            .expected_hover = "pub trait Default",
            .expected_def_uri = lib_cx_uri,
        },
        .{
            .position = locateOffset(app_cx, "Serialize, Deserialize, Arbitrary)\npub struct AppPayload", 2),
            .expected_hover = "pub trait Serialize",
            .expected_def_uri = std04_uris[1],
        },
        .{
            .position = locateOffset(app_cx, "Deserialize, Arbitrary)\npub struct AppPayload", 2),
            .expected_hover = "pub trait Deserialize",
            .expected_def_uri = std04_uris[1],
        },
        .{
            .position = locateOffset(app_cx, "Arbitrary)\npub struct AppPayload", 2),
            .expected_hover = "pub trait Arbitrary",
            .expected_def_uri = std04_uris[2],
        },
    };
    for (schema_and_derive_probes, 0..) |probe, i| {
        const h_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 100 + i, app_uri, probe.position.line, probe.position.character },
        );
        defer allocator.free(h_json);
        try appendLspFrame(allocator, &turn_2, h_json);

        const d_json = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 110 + i, app_uri, probe.position.line, probe.position.character },
        );
        defer allocator.free(d_json);
        try appendLspFrame(allocator, &turn_2, d_json);
    }

    var out_2 = try executeSessionTranscript(allocator, &session, turn_2.items);
    defer out_2.deinit(allocator);
    for (out_2.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "\"error\":") == null);
    }

    // Assert `hover` signatures, `/|` docstrings, and `DR-17` inferred contract/stack footers across all 8 targets:
    const h_cli = findFrameByIdFragment(out_2.frames, "\"id\":20").?;
    try std.testing.expect(
        std.mem.indexOf(u8, h_cli, "pub fn parse_from_slice[T](raw_args: &[str], /): T!CliError") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, h_cli, "Zero-allocation single-pass") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_cli, "**caps:**") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_cli, "**stack:**") != null);

    const h_json = findFrameByIdFragment(out_2.frames, "\"id\":21").?;
    try std.testing.expect(std.mem.indexOf(u8, h_json, "pub fn from_str[T: Deserialize](") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_json, "Deserializes") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_json, "T!SerdeError") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_json, "**stack:**") != null);

    const h_toml_ed = findFrameByIdFragment(out_2.frames, "\"id\":22").?;
    try std.testing.expect(std.mem.indexOf(u8, h_toml_ed, "pub struct TomlEditor") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, h_toml_ed, "Surgical comment- and formatting-preserving TOML manifest patcher") != null,
    );

    const h_sim = findFrameByIdFragment(out_2.frames, "\"id\":23").?;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            h_sim,
            "pub fn run(body: ||, /, *, config: SimConfig = …): u64!SimViolation",
        ) != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, h_sim, "SimWorld") != null);

    const h_mad = findFrameByIdFragment(out_2.frames, "\"id\":24").?;
    try std.testing.expect(std.mem.indexOf(u8, h_mad, "pub fn compute_mad_stats(") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_mad, "1.4826 * MAD") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_mad, "BenchStats") != null);

    const h_black_box = findFrameByIdFragment(out_2.frames, "\"id\":25").?;
    try std.testing.expect(std.mem.indexOf(u8, h_black_box, "@black_box[T](val: own T): T") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_black_box, "Optimization barrier") != null);

    const h_no_fuzz = findFrameByIdFragment(out_2.frames, "\"id\":26").?;
    try std.testing.expect(std.mem.indexOf(u8, h_no_fuzz, "@no_fuzz_instrument") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_no_fuzz, "SanitizerCoverage") != null);

    const h_bencher = findFrameByIdFragment(out_2.frames, "\"id\":27").?;
    try std.testing.expect(std.mem.indexOf(u8, h_bencher, "pub struct Bencher") != null);

    // Assert `codeLens` (`1` `$(play)\u{00A0} Run all tests` + `3` `$(play)\u{00A0} Run test` = `4`, plus `1` `$(play)\u{00A0} Run bench`):
    const lens_frame = findFrameByIdFragment(out_2.frames, "\"id\":28").?;
    try std.testing.expectEqual(@as(usize, 4), countOccurrences(lens_frame, "\"command\":\"corex.runTest\""));
    try std.testing.expectEqual(@as(usize, 1), countOccurrences(lens_frame, "\"command\":\"corex.runBench\""));
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "$(play)\u{00A0} Run all tests") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "$(play)\u{00A0} Run test") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "$(play)\u{00A0} Run bench") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "std04 unit and deterministic sim probe") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "std04 structured property probe") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "std04 async yield probe") != null);
    try std.testing.expect(std.mem.indexOf(u8, lens_frame, "std04 mad stats microbench") != null);

    const sym_frame = findFrameByIdFragment(out_2.frames, "\"id\":29").?;
    try std.testing.expect(std.mem.indexOf(u8, sym_frame, "AppCli") != null);
    try std.testing.expect(std.mem.indexOf(u8, sym_frame, "AppPayload") != null);
    try std.testing.expect(std.mem.indexOf(u8, sym_frame, "parse_probe_cli") != null);
    try std.testing.expect(std.mem.indexOf(u8, sym_frame, "run_serde_and_bench_probe") != null);
    try std.testing.expect(std.mem.indexOf(u8, sym_frame, "std04 async yield probe") != null);

    // Assert cross-module `definition` & `references` into `stdlib/cx/{cli,serde,test,bench}.cx`:
    for (def_specs, 0..) |def_spec, i| {
        var id_buf: [24]u8 = undefined;
        const def_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&id_buf, "\"id\":{d}", .{30 + i}),
        ).?;
        try std.testing.expect(std.mem.indexOf(u8, def_frame, def_spec.expected_uri) != null);
    }
    const cross_refs_frame = findFrameByIdFragment(out_2.frames, "\"id\":35").?;
    try std.testing.expect(std.mem.indexOf(u8, cross_refs_frame, std04_uris[3]) != null);
    try std.testing.expect(std.mem.indexOf(u8, cross_refs_frame, app_uri) != null);

    // Assert `@cli_command`, `@arg`, `@flag`, `@serde` (under `use cx.serde;`), and `@derive` hover + `F12` definition:
    for (schema_and_derive_probes, 0..) |probe, i| {
        var h_id_buf: [24]u8 = undefined;
        const h_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&h_id_buf, "\"id\":{d}", .{100 + i}),
        ).?;
        try std.testing.expect(std.mem.indexOf(u8, h_frame, probe.expected_hover) != null);
        if (i == 3) {
            try std.testing.expect(std.mem.indexOf(u8, h_frame, "mod serde") == null);
        }

        var d_id_buf: [24]u8 = undefined;
        const d_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&d_id_buf, "\"id\":{d}", .{110 + i}),
        ).?;
        try std.testing.expect(std.mem.indexOf(u8, d_frame, probe.expected_def_uri) != null);
    }

    // Assert `references`, `prepareRename`, and `rename` (`F2`) across local, struct field, and function:
    for (rename_specs, 0..) |ren_spec, i| {
        var ref_id_buf: [24]u8 = undefined;
        const ref_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&ref_id_buf, "\"id\":{d}", .{40 + i}),
        ).?;
        try std.testing.expectEqual(ren_spec.expected_count, countOccurrences(ref_frame, app_uri));

        var prep_id_buf: [24]u8 = undefined;
        const prep_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&prep_id_buf, "\"id\":{d}", .{50 + i}),
        ).?;
        var ph_buf: [64]u8 = undefined;
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                prep_frame,
                try std.fmt.bufPrint(&ph_buf, "\"placeholder\":\"{s}\"", .{ren_spec.placeholder}),
            ) != null,
        );

        var ren_id_buf: [24]u8 = undefined;
        const ren_frame = findFrameByIdFragment(
            out_2.frames,
            try std.fmt.bufPrint(&ren_id_buf, "\"id\":{d}", .{60 + i}),
        ).?;
        var new_text_buf: [64]u8 = undefined;
        try std.testing.expectEqual(
            ren_spec.expected_count,
            countOccurrences(
                ren_frame,
                try std.fmt.bufPrint(&new_text_buf, "\"newText\":\"{s}\"", .{ren_spec.new_name}),
            ),
        );
    }

    // [3] Incremental ranged `textDocument/didChange` break-and-restore resilience on `@cli_command` signature:
    const sig_del_needle = ": &[str]";
    const sig_del_byte = std.mem.indexOf(u8, app_cx, "pub fn parse_probe_cli(raw_args: &[str]").? +
        "pub fn parse_probe_cli(raw_args".len;
    const sig_del_start = byteOffsetToLineChar(app_cx, sig_del_byte);
    const sig_del_end = byteOffsetToLineChar(app_cx, sig_del_byte + sig_del_needle.len);

    var turn_v2: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_v2.deinit(allocator);
    try appendRangedDidChangeFrame(allocator, &turn_v2, app_uri, 2, sig_del_start, sig_del_end, "");
    {
        const queries_v2 = [_][]const u8{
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
                "{{\"jsonrpc\":\"2.0\",\"id\":72,\"method\":\"textDocument/semanticTokens/full\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
                .{app_uri},
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":73,\"method\":\"textDocument/hover\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ app_uri, json_from_str_pos.line, json_from_str_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":74,\"method\":\"textDocument/definition\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ app_uri, json_from_str_pos.line, json_from_str_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":75,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ app_uri, local_ren_pos.line, local_ren_pos.character },
            ),
        };
        defer for (queries_v2) |owned_json| allocator.free(owned_json);
        for (queries_v2) |req_json| try appendLspFrame(allocator, &turn_v2, req_json);
    }

    var out_v2 = try executeSessionTranscript(allocator, &session, turn_v2.items);
    defer out_v2.deinit(allocator);
    for (out_v2.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out_v2.frames, app_uri).?, "\"diagnostics\":[{") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v2.frames, "\"id\":70").?, "\"items\":[{") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v2.frames, "\"id\":71").?, "\"result\":{") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v2.frames, "\"id\":72").?, "\"data\":[") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v2.frames, "\"id\":73").?, "pub fn from_str") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v2.frames, "\"id\":74").?, serde_json_uri) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v2.frames, "\"id\":75").?, "\"placeholder\":\"combined_score\"") != null,
    );

    // `v3`: Restore mid-signature `: &[str]` and verify both push and pull diagnostics clear back to `0`:
    var turn_v3: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_v3.deinit(allocator);
    try appendRangedDidChangeFrame(allocator, &turn_v3, app_uri, 3, sig_del_start, sig_del_start, sig_del_needle);
    {
        const diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":76,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(diag_req);
        try appendLspFrame(allocator, &turn_v3, diag_req);

        const sem_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":77,\"method\":\"textDocument/semanticTokens/full\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(sem_req);
        try appendLspFrame(allocator, &turn_v3, sem_req);
    }

    var out_v3 = try executeSessionTranscript(allocator, &session, turn_v3.items);
    defer out_v3.deinit(allocator);
    for (out_v3.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out_v3.frames, app_uri).?, "\"diagnostics\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v3.frames, "\"id\":76").?, "\"items\":[]") != null,
    );
    const app_v3_res_id = try allocator.dupe(
        u8,
        extractResultIdSlice(findFrameByIdFragment(out_v3.frames, "\"id\":77").?).?,
    );
    defer allocator.free(app_v3_res_id);

    // [4] Incremental ranged `textDocument/didChange` break-and-restore resilience on `@serde` consumer body:
    const body_del_needle = "cx.serde.json.from_str[AppPayload](&mut arena.*, json_src)?";
    const body_del_byte = std.mem.indexOf(u8, app_cx, body_del_needle).?;
    const body_del_start = byteOffsetToLineChar(app_cx, body_del_byte);
    const body_del_end = byteOffsetToLineChar(app_cx, body_del_byte + body_del_needle.len);

    var turn_v4: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_v4.deinit(allocator);
    try appendRangedDidChangeFrame(allocator, &turn_v4, app_uri, 4, body_del_start, body_del_end, "");
    {
        const queries_v4 = [_][]const u8{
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
                "{{\"jsonrpc\":\"2.0\",\"id\":82,\"method\":\"textDocument/semanticTokens/full\"," ++
                    "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
                .{app_uri},
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":83,\"method\":\"textDocument/hover\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ app_uri, parse_from_slice_pos.line, parse_from_slice_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":84,\"method\":\"textDocument/definition\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ app_uri, parse_from_slice_pos.line, parse_from_slice_pos.character },
            ),
            try std.fmt.allocPrint(
                allocator,
                "{{\"jsonrpc\":\"2.0\",\"id\":85,\"method\":\"textDocument/prepareRename\",\"params\":{{" ++
                    "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
                .{ app_uri, field_ren_pos.line, field_ren_pos.character },
            ),
        };
        defer for (queries_v4) |owned_json| allocator.free(owned_json);
        for (queries_v4) |req_json| try appendLspFrame(allocator, &turn_v4, req_json);
    }

    var out_v4 = try executeSessionTranscript(allocator, &session, turn_v4.items);
    defer out_v4.deinit(allocator);
    for (out_v4.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out_v4.frames, app_uri).?, "\"diagnostics\":[{") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v4.frames, "\"id\":80").?, "\"items\":[{") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v4.frames, "\"id\":81").?, "\"result\":{") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v4.frames, "\"id\":82").?, "\"data\":[") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v4.frames, "\"id\":83").?, "pub fn parse_from_slice") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v4.frames, "\"id\":84").?, std04_uris[0]) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v4.frames, "\"id\":85").?, "\"placeholder\":\"retry_limit\"") != null,
    );

    // `v5`: Restore mid-body `from_str` expression, assert `0` push/pull diagnostics, and shut down cleanly:
    var turn_v5: std.ArrayListUnmanaged(u8) = .empty;
    defer turn_v5.deinit(allocator);
    try appendRangedDidChangeFrame(allocator, &turn_v5, app_uri, 5, body_del_start, body_del_start, body_del_needle);
    {
        const diag_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":86,\"method\":\"textDocument/diagnostic\"," ++
                "\"params\":{{\"textDocument\":{{\"uri\":\"{s}\"}}}}}}",
            .{app_uri},
        );
        defer allocator.free(diag_req);
        try appendLspFrame(allocator, &turn_v5, diag_req);
    }
    try appendLspFrame(allocator, &turn_v5, "{\"jsonrpc\":\"2.0\",\"id\":87,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &turn_v5, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out_v5 = try executeSessionTranscript(allocator, &session, turn_v5.items);
    defer out_v5.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out_v5.exit_code);
    for (out_v5.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }
    try std.testing.expect(
        std.mem.indexOf(u8, findLastPublishDiagnosticsForUri(out_v5.frames, app_uri).?, "\"diagnostics\":[]") != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, findFrameByIdFragment(out_v5.frames, "\"id\":86").?, "\"items\":[]") != null,
    );
}

test "test_lsp_phase11_std04_unimported_schema_derive_and_type_dot_completion" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "unimported_schema_derive");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-std04-unimported\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    // Deliberately omits `use cx/serde;`, `use cx/cli;`, and `use cx/test;` to verify fallback resolution:
    const main_cx =
        "/# Un-Imported Schema, Derive & Static Type Completion Fixture\n" ++
        "/#\n" ++
        "/# Verifies `@cli_command`, `@cli_subcommand`, `@arg`, `@flag`, `@serde`, `@my_schema`,\n" ++
        "/# un-imported `@derive(Default, Serialize, Deserialize, Arbitrary, From)`, and `Type.<cursor>`.\n\n" ++
        "/| Custom user-defined schema exercised via snake_case `@my_schema`.\n" ++
        "@attribute_schema(targets=.Struct)\n" ++
        "pub struct MySchemaAttr {\n" ++
        "    /| Schema tag label.\n" ++
        "    pub tag: str = \"default\",\n" ++
        "}\n\n" ++
        "/| Unit-like struct with empty `target_scope` deriving static constructors.\n" ++
        "@my_schema(tag=\"unit\")\n" ++
        "@derive(Copy, Equatable, Clone, Debug, Default, Serialize, Deserialize, Arbitrary)\n" ++
        "pub struct EmptyDerived {}\n\n" ++
        "/| Wire DTO using `@serde`, `@cli_command`, `@arg`, and `@flag` without `use` imports.\n" ++
        "@cli_command(name=\"unimp\", version=\"0.1.0\")\n" ++
        "@serde(rename_all=.KebabCase)\n" ++
        "@derive(Copy, Equatable, Clone, Debug, Default, Serialize, Deserialize, Arbitrary)\n" ++
        "pub struct WireDto {\n" ++
        "    /| Positional input path.\n" ++
        "    @arg(positional=true)\n" ++
        "    pub input_path: str = \"in.toml\",\n" ++
        "    /| Quiet output flag.\n" ++
        "    @flag(short='q', long=\"quiet\")\n" ++
        "    @serde(skip=true)\n" ++
        "    pub is_quiet: bool = false,\n" ++
        "}\n\n" ++
        "impl WireDto {\n" ++
        "    /| Explicit constructor coexisting with derived static associated functions.\n" ++
        "    pub fn new(): WireDto {\n" ++
        "        _ = EmptyDerived.;\n" ++
        "        WireDto.\n" ++
        "    }\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);

    const cli_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/cli.cx");
    defer allocator.free(cli_uri);
    const serde_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/serde.cx");
    defer allocator.free(serde_uri);
    const test_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/test.cx");
    defer allocator.free(test_uri);
    const lib_uri = try resolvePathToFileUri(allocator, io, "stdlib/cx/lib.cx");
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
                "\"rootUri\":\"{s}\",\"capabilities\":{{\"general\":{{\"positionEncodings\":[\"utf-8\"]}}}}}}}}",
            .{ws_uri},
        );
        defer allocator.free(init_req);
        try appendLspFrame(allocator, &inbound, init_req);
    }
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_cx);

    const probes = [_]struct {
        /// Zero-based cursor coordinate inside `src/main.cx`.
        position: LineChar,
        /// Expected substring inside the `textDocument/hover` Markdown response.
        expected_hover: []const u8,
        /// Expected target `file://` URI returned by `textDocument/definition`.
        expected_def_uri: []const u8,
    }{
        // Cursor directly on leading `@` of `@my_schema` and on `my_schema`:
        .{
            .position = locateOffset(main_cx, "@my_schema(tag=", 0),
            .expected_hover = "pub struct MySchemaAttr",
            .expected_def_uri = main_uri,
        },
        .{
            .position = locateOffset(main_cx, "@my_schema(tag=", 3),
            .expected_hover = "pub struct MySchemaAttr",
            .expected_def_uri = main_uri,
        },
        // Un-imported `@cli_command`, `@arg`, `@flag`, and `@serde` (container & field):
        .{
            .position = locateOffset(main_cx, "@cli_command(name=", 0),
            .expected_hover = "pub struct CliCommandAttr",
            .expected_def_uri = cli_uri,
        },
        .{
            .position = locateOffset(main_cx, "@arg(positional=", 2),
            .expected_hover = "pub struct ArgAttr",
            .expected_def_uri = cli_uri,
        },
        .{
            .position = locateOffset(main_cx, "@flag(short=", 2),
            .expected_hover = "pub struct FlagAttr",
            .expected_def_uri = cli_uri,
        },
        .{
            .position = locateOffset(main_cx, "@serde(rename_all=", 2),
            .expected_hover = "pub struct SerdeAttr",
            .expected_def_uri = serde_uri,
        },
        .{
            .position = locateOffset(main_cx, "@serde(skip=", 0),
            .expected_hover = "pub struct SerdeAttr",
            .expected_def_uri = serde_uri,
        },
        // Un-imported `@derive(Default, Serialize, Deserialize, Arbitrary)`:
        .{
            .position = locateOffset(main_cx, "Default, Serialize, Deserialize, Arbitrary)\npub struct WireDto", 2),
            .expected_hover = "pub trait Default",
            .expected_def_uri = lib_uri,
        },
        .{
            .position = locateOffset(main_cx, "Serialize, Deserialize, Arbitrary)\npub struct WireDto", 2),
            .expected_hover = "pub trait Serialize",
            .expected_def_uri = serde_uri,
        },
        .{
            .position = locateOffset(main_cx, "Deserialize, Arbitrary)\npub struct WireDto", 2),
            .expected_hover = "pub trait Deserialize",
            .expected_def_uri = serde_uri,
        },
        .{
            .position = locateOffset(main_cx, "Arbitrary)\npub struct WireDto", 2),
            .expected_hover = "pub trait Arbitrary",
            .expected_def_uri = test_uri,
        },
    };

    for (probes, 0..) |probe, i| {
        const h_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 10 + i, main_uri, probe.position.line, probe.position.character },
        );
        defer allocator.free(h_req);
        try appendLspFrame(allocator, &inbound, h_req);

        const d_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/definition\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 40 + i, main_uri, probe.position.line, probe.position.character },
        );
        defer allocator.free(d_req);
        try appendLspFrame(allocator, &inbound, d_req);
    }

    const empty_dot_pos = locateOffset(main_cx, "_ = EmptyDerived.;\n", "_ = EmptyDerived.".len);
    const wire_dot_pos = locateOffset(main_cx, "WireDto.\n", "WireDto.".len);
    for ([_]LineChar{ empty_dot_pos, wire_dot_pos }, 0..) |comp_pos, i| {
        const comp_req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":{d},\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ 80 + i, main_uri, comp_pos.line, comp_pos.character },
        );
        defer allocator.free(comp_req);
        try appendLspFrame(allocator, &inbound, comp_req);
    }

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);
    for (out.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }

    for (probes, 0..) |probe, i| {
        var h_id_buf: [24]u8 = undefined;
        const h_frame = findFrameByIdFragment(
            out.frames,
            try std.fmt.bufPrint(&h_id_buf, "\"id\":{d}", .{10 + i}),
        ).?;
        try std.testing.expect(std.mem.indexOf(u8, h_frame, probe.expected_hover) != null);
        try std.testing.expect(std.mem.indexOf(u8, h_frame, "mod serde") == null);

        var d_id_buf: [24]u8 = undefined;
        const d_frame = findFrameByIdFragment(
            out.frames,
            try std.fmt.bufPrint(&d_id_buf, "\"id\":{d}", .{40 + i}),
        ).?;
        try std.testing.expect(std.mem.indexOf(u8, d_frame, probe.expected_def_uri) != null);
    }

    // Verify hover range on `@my_schema` covers the leading `@` (`character: 0..10`):
    const h_at_schema = findFrameByIdFragment(out.frames, "\"id\":10").?;
    const h_ident_schema = findFrameByIdFragment(out.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, h_at_schema, "\"character\":0") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_at_schema, "\"character\":10") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_ident_schema, "\"character\":0") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_ident_schema, "\"character\":10") != null);

    // Verify `EmptyDerived.` (empty `target_scope`) and `WireDto.` (explicit `new` + `@derive`) static completions:
    const expected_type_names = [_][]const u8{ "EmptyDerived", "WireDto" };
    for ([_]usize{ 80, 81 }, 0..) |comp_id, idx| {
        var c_id_buf: [24]u8 = undefined;
        const comp_frame = findFrameByIdFragment(
            out.frames,
            try std.fmt.bufPrint(&c_id_buf, "\"id\":{d}", .{comp_id}),
        ).?;
        const ty_name = expected_type_names[idx];
        var detail_buf: [128]u8 = undefined;
        try std.testing.expectEqual(@as(usize, 1), countOccurrences(comp_frame, "\"label\":\"default\""));
        const exp_def_detail = try std.fmt.bufPrint(&detail_buf, "\"detail\":\"fn(): {s}\"", .{ty_name});
        try std.testing.expect(std.mem.indexOf(u8, comp_frame, exp_def_detail) != null);
        try std.testing.expectEqual(@as(usize, 1), countOccurrences(comp_frame, "\"label\":\"deserialize\""));
        const exp_de_detail = try std.fmt.bufPrint(
            &detail_buf,
            "\"detail\":\"fn(&mut Deserializer): {s}!SerdeError\"",
            .{ty_name},
        );
        try std.testing.expect(std.mem.indexOf(u8, comp_frame, exp_de_detail) != null);
        try std.testing.expectEqual(@as(usize, 1), countOccurrences(comp_frame, "\"label\":\"arbitrary\""));
        const exp_arb_detail = try std.fmt.bufPrint(
            &detail_buf,
            "\"detail\":\"fn(&mut ChoiceCursor): {s}!ArbitraryError\"",
            .{ty_name},
        );
        try std.testing.expect(std.mem.indexOf(u8, comp_frame, exp_arb_detail) != null);
        if (idx == 1) {
            try std.testing.expectEqual(@as(usize, 1), countOccurrences(comp_frame, "\"label\":\"new\""));
        }
    }
}

test "test_lsp_phase114b_audit_fmt_walrus_rename_subscript_hover_and_reified_type" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const ws_dir = try createTempWorkspaceDir(allocator, io, "phase114b_audit_lsp");
    defer {
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        allocator.free(ws_dir);
    }

    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"lsp-phase114b-audit\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    const main_cx =
        "/# Phase 11.4b LSP Audit Regression Fixture\n" ++
        "/#\n" ++
        "/# Exercises `SW-035` `:=` rename/references in `f\"…\"`, `subscript` hover & completions, and `@Type` hover.\n\n" ++
        "/| Transparent handle wrapper.\n" ++
        "@repr(transparent) @derive(Copy, Equatable, Debug)\n" ++
        "pub struct SlotId(pub u32);\n\n" ++
        "/| Fixed two-slot buffer supporting MVS `subscript`.\n" ++
        "pub struct TwoSlots {\n" ++
        "    /| Backing slots.\n" ++
        "    pub items: [u8; 2],\n" ++
        "}\n\n" ++
        "impl TwoSlots {\n" ++
        "    /| Projects slot `idx` by shared or mutable reference.\n" ++
        "    pub subscript(idx: usize): u8 { & => self.items[idx], &mut => &mut self.items[idx] }\n" ++
        "}\n\n" ++
        "/| Exercises `f\"…\"` `:=` binding rename, `@Type` hover in `f\"…\"`, and `TwoSlots.` dot completion.\n" ++
        "pub fn inspect(slots: &TwoSlots): str {\n" ++
        "    const META_ID = @type_info[SlotId]().id;\n" ++
        "    let handle = SlotId(7_u32);\n" ++
        "    let first_byte = slots[0_usize];\n" ++
        "    _ = slots.;\n" ++
        "    return f\"{first_val := handle.0}:{first_val}:{@size_of[@Type(META_ID)]()}:{first_byte}\";\n" ++
        "}\n";
    try writeWorkspaceFile(allocator, io, ws_dir, "src/main.cx", main_cx);

    const ws_uri = try resolvePathToFileUri(allocator, io, ws_dir);
    defer allocator.free(ws_uri);
    const main_path = try std.fmt.allocPrint(allocator, "{s}/src/main.cx", .{ws_dir});
    defer allocator.free(main_path);
    const main_uri = try resolvePathToFileUri(allocator, io, main_path);
    defer allocator.free(main_uri);

    var session = try lsp_server.LspSession.init(allocator, io, null, null, .{});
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
    try appendDidOpenFrame(allocator, &inbound, main_uri, 1, main_cx);

    // [1] Hover on `subscript`: must render `pub subscript(…)` (never `pub fn subscript(…)`):
    const sub_pos = locateOffset(main_cx, "pub subscript(idx:", "pub ".len + 2);
    {
        const req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ main_uri, sub_pos.line, sub_pos.character },
        );
        defer allocator.free(req);
        try appendLspFrame(allocator, &inbound, req);
    }

    // [2] Hover on `@Type(META_ID)` inside `f"…"` hole:
    const reify_pos = locateOffset(main_cx, "@Type(META_ID)", 2);
    {
        const req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/hover\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ main_uri, reify_pos.line, reify_pos.character },
        );
        defer allocator.free(req);
        try appendLspFrame(allocator, &inbound, req);
    }

    // [3] Rename on `{first_val}` reference inside `f"…"` hole -> must rename BOTH `first_val :=` and `{first_val}`:
    const walrus_use_pos = locateOffset(main_cx, ":{first_val}:", 3);
    {
        const req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/rename\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}},\"newName\":\"slot_num\"}}}}",
            .{ main_uri, walrus_use_pos.line, walrus_use_pos.character },
        );
        defer allocator.free(req);
        try appendLspFrame(allocator, &inbound, req);
    }

    // [4] Dot completion on `slots.` -> must include `items` and NEVER offer `subscript`:
    const dot_pos = locateOffset(main_cx, "_ = slots.;\n", "_ = slots.".len);
    {
        const req = try std.fmt.allocPrint(
            allocator,
            "{{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/completion\",\"params\":{{" ++
                "\"textDocument\":{{\"uri\":\"{s}\"}},\"position\":{{\"line\":{d},\"character\":{d}}}}}}}",
            .{ main_uri, dot_pos.line, dot_pos.character },
        );
        defer allocator.free(req);
        try appendLspFrame(allocator, &inbound, req);
    }

    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    try appendLspFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

    var out = try executeSessionTranscript(allocator, &session, inbound.items);
    defer out.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), out.exit_code);
    for (out.frames) |frame_json| {
        try std.testing.expect(std.mem.indexOf(u8, frame_json, "-32603") == null);
    }

    const sub_hover = findFrameByIdFragment(out.frames, "\"id\":10").?;
    try std.testing.expect(std.mem.indexOf(u8, sub_hover, "pub subscript(idx: usize)") != null);
    try std.testing.expect(std.mem.indexOf(u8, sub_hover, "fn subscript") == null);

    const reify_hover = findFrameByIdFragment(out.frames, "\"id\":11").?;
    try std.testing.expect(std.mem.indexOf(u8, reify_hover, "@Type") != null);
    try std.testing.expect(std.mem.indexOf(u8, reify_hover, "SlotId") != null);

    const rename_frame = findFrameByIdFragment(out.frames, "\"id\":12").?;
    try std.testing.expectEqual(@as(usize, 2), countOccurrences(rename_frame, "\"newText\":\"slot_num\""));

    const comp_frame = findFrameByIdFragment(out.frames, "\"id\":13").?;
    try std.testing.expect(std.mem.indexOf(u8, comp_frame, "\"label\":\"items\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, comp_frame, "\"label\":\"subscript\"") == null);
}
