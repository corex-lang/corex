//! Phase 11.4c Structured `/|` DocAst, 10-Rule Docstring Linter & `DR-33` `use` Verification Suite
//!
//! Deterministically verifies the zero-copy `DocAst` SoA arena (`32 B` `DocBlock`, `12 B` `DocLineSpan`,
//! `24 B` `DocEntry`, `16 B` `DocLinkSpan`), bidirectional virtual-to-source byte bijection, `ADR-27C` /
//! `ADR-29C` `corex fmt` normalization, all 10 docstring lint rules (`W0213`–`W0215`, `W0415`–`W0421`),
//! 1-pass `TransactionalPatcher` fix fusion, all 10 Stage-3 Red-Team regressions (`[HIGH-1]`–`[LOW-3]`),
//! `CompilerDb` Barrier-1 Early Cutoff, 4-tier `--diff-backends` (`6` execution modes) `DR-33` parity,
//! and `>= 2,000` seeded structure-aware PRNG fuzz trials.

const std = @import("std");
const corex = @import("corex");

const AstArena = corex.AstArena;
const CompilerDb = corex.CompilerDb;
const CstNodeIndex = corex.CstNodeIndex;
const DefId = corex.DefId;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const DocAst = corex.DocAst;
const DocBlock = corex.DocBlock;
const DocBlockId = corex.DocBlockId;
const DocEntry = corex.DocEntry;
const DocLineSpan = corex.DocLineSpan;
const DocLinkSpan = corex.DocLinkSpan;
const FileId = corex.FileId;
const LosslessCstArena = corex.LosslessCstArena;
const QueryStage = corex.QueryStage;
const RuleId = corex.RuleId;
const StringInterner = corex.StringInterner;
const SuggestedFix = corex.SuggestedFix;
const TokenBuffer = corex.TokenBuffer;
const TransactionalPatcher = corex.TransactionalPatcher;
const VfsSourceMap = corex.VfsSourceMap;
const check_audit = corex.check_audit;
const doc_ast = corex.doc_ast;
const doc_check = corex.doc_check;
const router = corex.router;
const style = corex.style;

// ---------------------------------------- TYPES ----------------------------------------

/// Captured exit status and monochrome terminal streams from `router.runCli`.
const CliCapture = struct {
    /// Exit status returned by `router.runCli`.
    exit_code: u8,
    /// Owned UTF-8 stdout bytes.
    stdout: []u8,
    /// Owned UTF-8 stderr bytes.
    stderr: []u8,

    /// Frees `stdout` and `stderr` buffers back to `allocator`.
    fn deinit(self: *CliCapture, allocator: std.mem.Allocator) void {
        allocator.free(self.stdout);
        allocator.free(self.stderr);
        self.* = undefined;
    }
};

/// Owned syntax and `DocAst` bundle for standalone zero-copy sub-scanner verification.
const StandaloneDocBundle = struct {
    /// Backing allocator owning all arenas in this bundle.
    allocator: std.mem.Allocator,
    /// Interned identifier table.
    interner: StringInterner,
    /// Lossless token and trivia buffer.
    token_buffer: TokenBuffer,
    /// Lossless Concrete Syntax Tree arena.
    cst_arena: LosslessCstArena,
    /// Lowered Abstract Syntax Tree arena.
    ast_arena: AstArena,
    /// Parser diagnostic sink.
    parse_sink: DiagnosticSink,
    /// Zero-copy SoA docstring arena.
    parsed_docs: DocAst,

    /// Releases all arenas and buffers back to `self.allocator`.
    fn deinit(self: *StandaloneDocBundle) void {
        self.parsed_docs.deinit();
        self.parse_sink.deinit();
        self.ast_arena.deinit();
        self.cst_arena.deinit();
        self.token_buffer.deinit();
        self.interner.deinit();
        self.* = undefined;
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Minimum number of deterministic PRNG `DocAst` + `corex fmt` + `DR-33` trials executed in Test 6.
const FUZZ_TRIAL_COUNT: usize = 2048;

/// Atomic sequence isolating `.zig-cache/phase114c_test_*` scratch directories across parallel runs.
var next_scratch_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// ------------------ Diagnostic & VFS Helpers ------------------

/// Parses `source` into fresh syntax arenas and sub-scans `DocAst` via `doc_ast.parseFileDocAst`.
fn buildStandaloneDocBundle(
    allocator: std.mem.Allocator,
    file_id: FileId,
    source: []const u8,
) !StandaloneDocBundle {
    var interner = try StringInterner.init(allocator);
    errdefer interner.deinit();
    var token_buffer = TokenBuffer.init(allocator);
    errdefer token_buffer.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    errdefer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    errdefer ast_arena.deinit();
    var parse_sink = DiagnosticSink.init(allocator);
    errdefer parse_sink.deinit();

    _ = try corex.parseSource(
        source,
        file_id,
        &token_buffer,
        &cst_arena,
        &ast_arena,
        &parse_sink,
        &interner,
    );
    var parsed_docs = try doc_ast.parseFileDocAst(
        allocator,
        file_id,
        source,
        &token_buffer,
        &cst_arena,
        &ast_arena,
    );
    errdefer parsed_docs.deinit();

    return .{
        .allocator = allocator,
        .interner = interner,
        .token_buffer = token_buffer,
        .cst_arena = cst_arena,
        .ast_arena = ast_arena,
        .parse_sink = parse_sink,
        .parsed_docs = parsed_docs,
    };
}

/// Verifies the $\Phi_B(\Phi_B^{-1}(b)) == b$ byte bijection across every in-content byte of `parsed_docs`.
fn assertDocAstByteBijection(parsed_docs: *const DocAst, source_len: usize) !void {
    for (parsed_docs.blocks.items, 0..) |block_item, blk_idx| {
        const block_id = DocBlockId.fromInt(@intCast(blk_idx));
        const block_lines = parsed_docs.blockLines(block_item);
        for (block_lines) |line_span| {
            const raw_start = line_span.raw_start_byte;
            const content_start = line_span.contentStartByte();
            const content_end = line_span.contentEndByte();
            try std.testing.expect(raw_start <= content_start);
            try std.testing.expect(content_start <= content_end);
            try std.testing.expect(@as(usize, content_end) <= source_len);

            // Prefix bytes `[raw_start .. content_start]` map onto `line_span.virtual_start_byte`:
            var prefix_byte: u32 = raw_start;
            while (prefix_byte < content_start) : (prefix_byte += 1) {
                const mapped_virt = parsed_docs.sourceToVirtualByte(block_id, prefix_byte);
                try std.testing.expectEqual(@as(?u32, line_span.virtual_start_byte), mapped_virt);
            }

            // Every in-content byte `[content_start .. content_end]` satisfies exact round-trip identity:
            var src_byte: u32 = content_start;
            while (src_byte <= content_end) : (src_byte += 1) {
                const virt_byte = parsed_docs.sourceToVirtualByte(block_id, src_byte) orelse {
                    std.debug.print(
                        "sourceToVirtualByte returned null at block={d} byte={d} range=[{d}..{d}]\n",
                        .{ blk_idx, src_byte, content_start, content_end },
                    );
                    return error.TestExpectedEqual;
                };
                try std.testing.expectEqual(
                    line_span.virtual_start_byte + (src_byte - content_start),
                    virt_byte,
                );
                const roundtrip_src = parsed_docs.virtualToSourceByte(block_id, virt_byte);
                try std.testing.expectEqual(@as(?u32, src_byte), roundtrip_src);
            }
        }
    }
}

/// Returns `true` when `sink` contains at least one diagnostic matching `target_code`.
fn hasDiagnosticCode(sink: *const DiagnosticSink, target_code: DiagnosticCode) bool {
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == target_code) return true;
    }
    return false;
}

/// Counts how many diagnostics in `sink` match `target_code`.
fn countDiagnosticCode(sink: *const DiagnosticSink, target_code: DiagnosticCode) usize {
    var total: usize = 0;
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == target_code) total += 1;
    }
    return total;
}

/// Collects all `SuggestedFix` items from `sink` and applies them in 1 pass via `TransactionalPatcher.apply`.
fn applySinkFixesOnePass(
    allocator: std.mem.Allocator,
    source: []const u8,
    file_id: FileId,
    sink: *const DiagnosticSink,
    interner: *const StringInterner,
) !struct {
    patched_source: []u8,
    applied_count: u32,
    skipped_conflict_count: u32,
} {
    var candidate_fixes: std.ArrayListUnmanaged(SuggestedFix) = .empty;
    defer candidate_fixes.deinit(allocator);
    for (sink.asSlice()) |diag_item| {
        for (diag_item.suggestions) |sug_item| {
            try candidate_fixes.append(allocator, sug_item);
        }
    }
    const outcome = try TransactionalPatcher.apply(
        allocator,
        source,
        file_id,
        candidate_fixes.items,
        interner,
    );
    return .{
        .patched_source = outcome.patched_source,
        .applied_count = outcome.applied_count,
        .skipped_conflict_count = outcome.skipped_conflict_count,
    };
}

/// Mounts a single `.root` `.cx` file in a fresh `CompilerDb` and projects its full `DiagnosticSink` + fixes.
fn checkSingleRootSource(
    allocator: std.mem.Allocator,
    virtual_path: []const u8,
    source: []const u8,
    target_codes_check: []const DiagnosticCode,
    forbidden_codes_check: []const DiagnosticCode,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    const file_id = FileId.fromInt(1);
    try db.setFilePackageId(file_id, .root);
    try db.setFilePath(file_id, virtual_path);
    _ = try db.setInput(file_id, source, .low);
    try db.setExplicitLintTargetFiles(&.{file_id});

    const projected_sink = try db.projectFileDiagnostics(file_id);
    for (target_codes_check) |wanted_code| {
        if (!hasDiagnosticCode(projected_sink, wanted_code)) {
            std.debug.print(
                "[{s}] missing expected `{s}`; actual diagnostics ({d}):\n",
                .{ virtual_path, wanted_code.asCodeStr(), projected_sink.countDiagnostics() },
            );
            for (projected_sink.asSlice()) |diag_item| {
                std.debug.print("  - {s}: {s}\n", .{ diag_item.code.asCodeStr(), diag_item.message });
            }
            return error.TestExpectedEqual;
        }
    }
    for (forbidden_codes_check) |banned_code| {
        if (hasDiagnosticCode(projected_sink, banned_code)) {
            std.debug.print(
                "[{s}] emitted forbidden `{s}`:\n",
                .{ virtual_path, banned_code.asCodeStr() },
            );
            for (projected_sink.asSlice()) |diag_item| {
                if (diag_item.code == banned_code) {
                    std.debug.print("  - {s}: {s}\n", .{ diag_item.code.asCodeStr(), diag_item.message });
                }
            }
            return error.TestExpectedEqual;
        }
    }
}

/// Creates an isolated `.zig-cache/phase114c_test_<label>_<seq>` workspace directory on disk.
fn createScratchWorkspace(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase114c_test_{s}_{d}",
        .{ label, next_scratch_seq.fetchAdd(1, .monotonic) },
    );
    errdefer allocator.free(dir_path);
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    try std.Io.Dir.cwd().createDirPath(io, dir_path);
    return dir_path;
}

/// Deletes `dir_path` recursively and frees its owned path slice.
fn removeScratchWorkspace(allocator: std.mem.Allocator, io: std.Io, dir_path: []u8) void {
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    allocator.free(dir_path);
}

/// Writes `content` to `<base_dir>/<rel_path>`, creating parent directories automatically.
fn writeWorkspaceFile(
    allocator: std.mem.Allocator,
    io: std.Io,
    base_dir: []const u8,
    rel_path: []const u8,
    content: []const u8,
) !void {
    const joined = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ base_dir, rel_path });
    defer allocator.free(joined);
    if (std.fs.path.dirname(joined)) |parent_dir| {
        try std.Io.Dir.cwd().createDirPath(io, parent_dir);
    }
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = joined, .data = content });
}

/// Invokes `router.runCli` in-process and verifies zero banned colored emojis in `stdout` and `stderr`.
fn runCliInProcess(
    allocator: std.mem.Allocator,
    io: std.Io,
    args: []const []const u8,
) !CliCapture {
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();
    var err_alloc = std.Io.Writer.Allocating.init(allocator);
    defer err_alloc.deinit();

    const exit_code = try router.runCli(
        allocator,
        io,
        null,
        args,
        &out_alloc.writer,
        &err_alloc.writer,
    );
    const stdout_bytes = try allocator.dupe(u8, out_alloc.written());
    errdefer allocator.free(stdout_bytes);
    const stderr_bytes = try allocator.dupe(u8, err_alloc.written());
    errdefer allocator.free(stderr_bytes);

    try std.testing.expect(!style.hasBannedEmoji(stdout_bytes));
    try std.testing.expect(!style.hasBannedEmoji(stderr_bytes));
    return .{
        .exit_code = exit_code,
        .stdout = stdout_bytes,
        .stderr = stderr_bytes,
    };
}

// ----------------- Fuzz Generation Primitives -----------------

/// Synthesizes a valid `.cx` buffer with randomized `/#`, `DR-33` `use` headers, and `/|` contract blocks.
fn generateFuzzedDocAndUseSource(
    allocator: std.mem.Allocator,
    rng: std.Random,
    trial_idx: usize,
) ![]u8 {
    var builder: std.ArrayListUnmanaged(u8) = .empty;
    errdefer builder.deinit(allocator);

    const newline: []const u8 = if (rng.boolean()) "\r\n" else "\n";

    // [1] Optional `/#` module header with multi-byte UTF-8 (`α`, `─`, `𐍈`), links, and fences:
    if (trial_idx % 17 == 0) {
        // Exercise `/#`-only buffer ending directly at EOF without trailing `\n`:
        try builder.appendSlice(allocator, "/# Module Header α ─ 𐍈 [Span]");
        if (rng.boolean()) {
            try builder.appendSlice(allocator, newline);
            try builder.appendSlice(allocator, "/#");
            try builder.appendSlice(allocator, newline);
            try builder.appendSlice(allocator, "/# EOF summary with `inline [code]` and [ParseErr.Empty]");
        }
        return builder.toOwnedSlice(allocator);
    }

    const module_prose_pool = [_][]const u8{
        "/# Fuzz Module Header α ─ 𐍈",
        "/#",
        "/# Exercises [ItemBox], [`ScaleErr.Empty`], and `inline [not_a_link]` spans.",
    };
    if (rng.boolean()) {
        for (module_prose_pool) |mod_line| {
            try builder.appendSlice(allocator, mod_line);
            try builder.appendSlice(allocator, newline);
        }
        if (rng.intRangeLessThan(usize, 0, 4) == 0) {
            try builder.appendSlice(allocator, "/# ```cx");
            try builder.appendSlice(allocator, newline);
            try builder.appendSlice(allocator, "/# let sample = 1_i32; // [ignored_in_fence]");
            try builder.appendSlice(allocator, newline);
            try builder.appendSlice(allocator, "/# ```");
            try builder.appendSlice(allocator, newline);
        }
        try builder.appendSlice(allocator, newline);
    }

    // [2] Randomized `DR-33` `use` header forms (`& .`, 1-item `{…}`, identity `as`, nested variants):
    const use_templates = [_][]const u8{
        "use ./dep;",
        "use ./dep as dep;",
        "use ./dep.{SymA};",
        "use ./dep.SymA;",
        "use ./dep & .SymA;",
        "use ./dep & .{SymA};",
        "use ./dep as dep & .{SymA, Kind.{One}};",
        "use ./dep as alias_dep & .{SymA, SymB};",
        "use ./dep.Kind.One;",
        "use ./dep.{Kind.{One, Two}, SymB as LocalSymB};",
        "pub use ./net_mod & .{Packet, Verb.Get};",
    };
    const use_count = rng.intRangeLessThan(usize, 1, 5);
    var use_i: usize = 0;
    while (use_i < use_count) : (use_i += 1) {
        const chosen_use = use_templates[rng.intRangeLessThan(usize, 0, use_templates.len)];
        try builder.appendSlice(allocator, chosen_use);
        try builder.appendSlice(allocator, newline);
    }
    try builder.appendSlice(allocator, newline);

    // [3] Supporting nominal types with `/|` member docstrings:
    try builder.appendSlice(allocator, "/| Error variants for randomized fuzz trials.");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "pub enum ScaleErr {");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    /| Empty input slice.");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    Empty,");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    /| Value overflowed ceiling.");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    Overflow,");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "}");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, newline);

    // [4] Randomized `/|` block with shuffled entries, UTF-8, code fences, links, and `> 150`-col lines:
    const entry_fragments = [_][]const u8{
        "/| Summary line with α ─ 𐍈 and [ScaleErr.Empty] plus `tick [skip]`.",
        "/|",
        "/| Details bullet:",
        "/| - [x] GFM checkbox item that is not a link.",
        "/| : second: Second value parameter with [`ScaleErr`] reference and trailing words " ++
            "stretching past column one hundred and fifty for greedy hanging-indent reflow verification.",
        "/| : T: Generic payload type parameter.",
        "/| : first: First value parameter.",
        "/|   Continuation line with +2 spaces and multi-byte α ─ 𐍈 text.",
        "/| : CAP: Compile-time capacity bound.",
        "/| : stray_param: Unmatched parameter preserved losslessly after matched signature params.",
        if (rng.boolean())
            "/| = Computed output value in `[0, CAP)`."
        else if (rng.boolean())
            "/| => Legacy fat-arrow return upgraded to equals."
        else
            "/| -> Legacy thin-arrow return upgraded to equals.",
        "/| ! Overflow: Magnitude exceeded [ScaleErr.Overflow] ceiling with unbreakable_" ++
            "identifier_token_xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" ++
            "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx tail.",
        "/| ! Empty: Input had zero elements.",
        "/| ? Optional threshold produced `.None`.",
        "/| unsafe: Caller must uphold alignment invariants on raw pointers.",
    };

    var perm: [entry_fragments.len]usize = undefined;
    for (&perm, 0..) |*slot, idx| {
        slot.* = idx;
    }
    // Keep summary at index 0 half the time and shuffle all remaining lines deterministically:
    const shuffle_start: usize = if (rng.boolean()) 1 else 0;
    var shuf_i: usize = shuffle_start;
    while (shuf_i + 1 < perm.len) : (shuf_i += 1) {
        const swap_idx = rng.intRangeLessThan(usize, shuf_i, perm.len);
        const saved = perm[shuf_i];
        perm[shuf_i] = perm[swap_idx];
        perm[swap_idx] = saved;
    }

    for (perm) |frag_idx| {
        try builder.appendSlice(allocator, entry_fragments[frag_idx]);
        try builder.appendSlice(allocator, newline);
        if (rng.intRangeLessThan(usize, 0, 6) == 0) {
            try builder.appendSlice(allocator, "/|");
            try builder.appendSlice(allocator, newline);
        }
    }

    if (rng.intRangeLessThan(usize, 0, 3) == 0) {
        try builder.appendSlice(allocator, "/| ```md");
        try builder.appendSlice(allocator, newline);
        try builder.appendSlice(allocator, "/|     ```");
        try builder.appendSlice(allocator, newline);
        try builder.appendSlice(allocator, "/| : not_an_entry_in_fence: kept verbatim");
        try builder.appendSlice(allocator, newline);
        try builder.appendSlice(allocator, "/| ```");
        try builder.appendSlice(allocator, newline);
    }

    try builder.appendSlice(
        allocator,
        "pub unsafe fn fuzz_kernel[T: Copy, const CAP: usize](first: i32, second: i32): i32?!ScaleErr {",
    );
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    if first < 0_i32 {");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "        return .Err(.Empty);");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    }");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    if second == 0_i32 {");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "        return .Ok(.None);");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    }");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "    return .Ok(.Some(first +% second));");
    try builder.appendSlice(allocator, newline);
    try builder.appendSlice(allocator, "}");
    try builder.appendSlice(allocator, newline);

    return builder.toOwnedSlice(allocator);
}

// ---------------------------------------- MAIN -----------------------------------------

// -------------- DocAst Bijection & Normalization --------------

test "test_phase114c_doc_ast_soa_sizes_bijection_and_fmt_normalization" {
    const allocator = std.testing.allocator;

    // [1] Exact zero-padding SoA struct byte sizes and 4-byte alignments (`DR-27` §2.1):
    try std.testing.expectEqual(@as(usize, 32), @sizeOf(DocBlock));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(DocBlock));
    try std.testing.expectEqual(@as(usize, 12), @sizeOf(DocLineSpan));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(DocLineSpan));
    try std.testing.expectEqual(@as(usize, 24), @sizeOf(DocEntry));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(DocEntry));
    try std.testing.expectEqual(@as(usize, 16), @sizeOf(DocLinkSpan));
    try std.testing.expectEqual(@as(usize, 4), @alignOf(DocLinkSpan));

    // [2] `blockForCst` binary search with `module_doc_block == 0` (`attached_cst == .none`) + item blocks,
    //     and exact $\Phi_B / \Phi_B^{-1}$ round-trip across empty `/|`, `LF` & `CRLF`, UTF-8 (`α`, `─`, `𐍈`),
    //     `+4`-space continuations, and EOF `/#` without trailing `\n`:
    const mixed_crlf_utf8_src =
        "/# Module Title α ─ 𐍈\r\n" ++
        "/#\r\n" ++
        "/# Summary referencing [SpanBox] across CRLF.\r\n\r\n" ++
        "/| Documented container α ─ 𐍈.\n" ++
        "/|\n" ++
        "pub struct SpanBox {\n" ++
        "    /| Starting byte offset.\r\n" ++
        "    pub lo: u32,\r\n" ++
        "    pub undocumented_hi: u32,\n" ++
        "}\n\n" ++
        "/| Computes span delta.\r\n" ++
        "/|\r\n" ++
        "/| : box_val: Input [SpanBox] window with UTF-8 α ─ 𐍈\r\n" ++
        "/|   and +2-space continuation line.\r\n" ++
        "/| = Byte width.\n" ++
        "pub fn span_width(box_val: SpanBox): u32 => box_val.undocumented_hi -% box_val.lo;\n" ++
        "pub fn bare_undocumented(): u32 => 0_u32;\n";

    var mixed_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(101), mixed_crlf_utf8_src);
    defer mixed_bundle.deinit();
    try std.testing.expect(!mixed_bundle.parse_sink.hasErrors());
    try std.testing.expectEqual(DocBlockId.fromInt(0), mixed_bundle.parsed_docs.module_doc_block);
    try std.testing.expect(mixed_bundle.parsed_docs.blocks.items[0].attached_cst.isNone());
    try std.testing.expect(mixed_bundle.parsed_docs.blocks.items[0].flags.is_module_doc);
    try std.testing.expectEqual(@as(usize, 4), mixed_bundle.parsed_docs.blocks.items.len);
    try std.testing.expectEqual(DocBlockId.none, mixed_bundle.parsed_docs.blockForCst(.none));

    try assertDocAstByteBijection(&mixed_bundle.parsed_docs, mixed_crlf_utf8_src.len);

    // Verify `blockForCst` resolves every documented CST item in `O(log B)` and returns `.none` on undocumented items:
    var matched_item_blocks: usize = 0;
    var saw_undocumented_fn = false;
    var cst_idx: u32 = 0;
    while (cst_idx < mixed_bundle.cst_arena.countNodes()) : (cst_idx += 1) {
        const cst_id = CstNodeIndex.fromInt(cst_idx);
        const cst_rec = mixed_bundle.cst_arena.getNode(cst_id);
        const found_blk = mixed_bundle.parsed_docs.blockForCst(cst_id);
        if (!found_blk.isNone()) {
            const blk_rec = mixed_bundle.parsed_docs.getBlock(found_blk).?;
            try std.testing.expectEqual(cst_id, blk_rec.attached_cst);
            matched_item_blocks += 1;
        } else if (cst_rec.kind == .fn_item) {
            saw_undocumented_fn = true;
        }
    }
    try std.testing.expectEqual(@as(usize, 3), matched_item_blocks);
    try std.testing.expect(saw_undocumented_fn);

    // Verify EOF `/#` line without trailing `\n` preserves exact byte bijection:
    const eof_mod_doc_src = "/# Standalone EOF Module Header α ─ 𐍈\n/#\n/# Final line without newline α ─ 𐍈";
    var eof_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(102), eof_mod_doc_src);
    defer eof_bundle.deinit();
    try std.testing.expectEqual(DocBlockId.fromInt(0), eof_bundle.parsed_docs.module_doc_block);
    try std.testing.expectEqual(@as(u16, 3), eof_bundle.parsed_docs.blocks.items[0].line_count);
    try assertDocAstByteBijection(&eof_bundle.parsed_docs, eof_mod_doc_src.len);

    // [3] `ADR-27C` `corex fmt` section ordering, `O(P)` stable 3-tuple param sort (lossless unmatched typos),
    //     atomic backtick/link wrapping within `MAX_DOC_COLS = 150` onto `+4`-space `/|     ` continuations,
    //     trailing `// corex check:` reflow firewall, and Pass-1 idempotency (`fmt(fmt(src)) == fmt(src)`):
    const unformatted_doc_src =
        \\/| Summary header for `corex fmt` normalization.
        \\/| unsafe: Caller must guarantee `raw_ptr` points to live aligned storage.
        \\/| ? Input window is empty after trimming.
        \\/| ! Overflow: Value exceeded maximum ceiling.
        \\/| -> Decoded element count in `[0, CAP)`.
    ++ "\n/| : second_val: Second signature parameter with atomic inline backticks and links across column 150 boundary " ++
        "`atomic_code_span_alpha_beta_gamma_delta(1, 2)` and [`VeryLongModule.TargetSymbolName`] wrapped onto +4-space continuation lines.\n" ++
        \\/| : typo_after_second: Unmatched parameter entry one preserved losslessly.
        \\/| : first_val: First signature parameter sorted ahead of `second_val`.
        \\/| : typo_after_first: Unmatched parameter entry two preserved in stable relative order.
        \\/| : CAP: Compile-time upper bound sorted after `T`.
        \\/| : T: Element type parameter sorted first.
        \\/| Details paragraph hoisted above structured contract entries.
        \\pub unsafe fn transform_window[T: Copy, const CAP: usize](
        \\    raw_ptr: *T,
        \\    first_val: u32,
        \\    second_val: u32,
        \\): u32?!ParseErr {
        \\    _ = raw_ptr;
        \\    return .Ok(.Some(first_val +% second_val));
        \\}
        \\
        \\/| Firewall summary.
        \\/|
        \\/| : beta: Kept before directive firewall. // corex check: allow(unknown-doc-param)
        \\/| : alpha: Sorted after firewall boundary without losing trailing directive.
        \\pub fn firewall_order(alpha: u32, beta: u32): u32 => alpha +% beta;
    ++ "\n";

    var fmt_pass1 = try corex.formatSource(allocator, unformatted_doc_src, FileId.fromInt(103));
    defer fmt_pass1.deinit(allocator);
    try std.testing.expect(fmt_pass1.is_changed);
    try std.testing.expect(!fmt_pass1.has_syntax_errors);

    // Pass-1 idempotency (`fmt(fmt(src)) == fmt(src)`):
    var fmt_pass2 = try corex.formatSource(allocator, fmt_pass1.formatted_text, FileId.fromInt(104));
    defer fmt_pass2.deinit(allocator);
    try std.testing.expect(!fmt_pass2.is_changed);
    try std.testing.expectEqualStrings(fmt_pass1.formatted_text, fmt_pass2.formatted_text);

    // Verify canonical section & signature parameter ordering (`Summary` -> `Details` -> `/|` -> `: T:` -> `: CAP:`
    // -> `: raw_ptr:`/value params -> unmatched typo params in stable order -> `=>` -> `!` -> `?` -> `unsafe:`):
    const out_txt = fmt_pass1.formatted_text;
    const pos_summary = std.mem.indexOf(u8, out_txt, "/| Summary header for `corex fmt` normalization.").?;
    const pos_details = std.mem.indexOf(u8, out_txt, "/| Details paragraph hoisted above structured contract entries.\n/|\n").?;
    const pos_gen_t = std.mem.indexOf(u8, out_txt, "/| : T: Element type parameter sorted first.").?;
    const pos_gen_cap = std.mem.indexOf(u8, out_txt, "/| : CAP: Compile-time upper bound sorted after `T`.").?;
    const pos_val_first = std.mem.indexOf(u8, out_txt, "/| : first_val: First signature parameter").?;
    const pos_val_second = std.mem.indexOf(u8, out_txt, "/| : second_val: Second signature parameter").?;
    const pos_typo_one = std.mem.indexOf(u8, out_txt, "/| : typo_after_second: Unmatched parameter entry one").?;
    const pos_typo_two = std.mem.indexOf(u8, out_txt, "/| : typo_after_first: Unmatched parameter entry two").?;
    const pos_returns = std.mem.indexOf(u8, out_txt, "/| = Decoded element count in `[0, CAP)`.").?;
    const pos_err = std.mem.indexOf(u8, out_txt, "/| ! Overflow: Value exceeded maximum ceiling.").?;
    const pos_opt = std.mem.indexOf(u8, out_txt, "/| ? Input window is empty after trimming.").?;
    const pos_unsafe = std.mem.indexOf(u8, out_txt, "/| unsafe: Caller must guarantee `raw_ptr`").?;

    try std.testing.expect(pos_summary < pos_details);
    try std.testing.expect(pos_details < pos_gen_t);
    try std.testing.expect(pos_gen_t < pos_gen_cap);
    try std.testing.expect(pos_gen_cap < pos_val_first);
    try std.testing.expect(pos_val_first < pos_val_second);
    try std.testing.expect(pos_val_second < pos_typo_one);
    try std.testing.expect(pos_typo_one < pos_typo_two);
    try std.testing.expect(pos_typo_two < pos_returns);
    try std.testing.expect(pos_returns < pos_err);
    try std.testing.expect(pos_err < pos_opt);
    try std.testing.expect(pos_opt < pos_unsafe);

    // Atomic inline code & link spans must survive unbroken, wrapped onto `/|   ` (`+2`-space) lines `<= 150` cols:
    try std.testing.expect(std.mem.indexOf(u8, out_txt, "`atomic_code_span_alpha_beta_gamma_delta(1, 2)`") != null);
    try std.testing.expect(std.mem.indexOf(u8, out_txt, "[`VeryLongModule.TargetSymbolName`]") != null);
    try std.testing.expect(std.mem.indexOf(u8, out_txt, "\n/|   ") != null);

    var line_iter = std.mem.splitScalar(u8, out_txt, '\n');
    while (line_iter.next()) |phys_line| {
        try std.testing.expect(doc_ast.countUtf8CodepointsLossy(phys_line) <= doc_ast.MAX_DOC_COLS);
    }

    // Trailing `// corex check:` firewall prevents sorting `: alpha:` past `: beta: // corex check:`:
    const fw_beta = std.mem.indexOf(u8, out_txt, "/| : beta: Kept before directive firewall. // corex check: allow(unknown-doc-param)").?;
    const fw_alpha = std.mem.indexOf(u8, out_txt, "/| : alpha: Sorted after firewall boundary").?;
    try std.testing.expect(fw_beta < fw_alpha);
}

// ------------ Docstring Lints & 1-Pass Fix Fusion -------------

test "test_phase114c_all_10_docstring_lint_rules_fix_fusion_and_suppression_hygiene" {
    const allocator = std.testing.allocator;

    // [1] `W0213` (`duplicate-doc-entry`) across duplicate `: param:`, `=>`, `! Variant:`, `?`, and `unsafe:`:
    try checkSingleRootSource(
        allocator,
        "src/w0213_dup.cx",
        \\/# Duplicate Entry Check
        \\/#
        \\/# Verifies `W0213` detection.
        \\
        \\/| Error enum for duplicate tests.
        \\@derive(Copy)
        \\pub enum DupErr {
        \\    /| Bad input.
        \\    Bad,
        \\}
        \\
        \\/| Checks duplicate entries.
        \\/|
        \\/| : count: First param doc.
        \\/| : count: Duplicate param doc.
        \\/| = First return doc.
        \\/| = Duplicate return doc.
        \\/| ! Bad: First error doc.
        \\/| ! Bad: Duplicate error doc.
        \\/| ? First none doc.
        \\/| ? Duplicate none doc.
        \\/| unsafe: First safety doc.
        \\/| unsafe: Duplicate safety doc.
        \\pub unsafe fn dup_all(count: u32): u32?!DupErr => .Ok(.Some(count));
    ++ "\n",
        &.{.w0213_duplicate_doc_entry},
        &.{},
    );

    // [2] `W0214` (`redundant-doc-type`) stripping `: x: usize - …`, `=> u32: …`, `(u32)`, `{u32}`, and `! ParseError.Overflow:`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(201);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/w0214_types.cx");
        const w0214_src =
            \\/# Redundant Doc Type Check
            \\/#
            \\/# Exercises all `W0214` forms.
            \\
            \\/| Parse failures.
            \\@derive(Copy)
            \\pub enum ParseError {
            \\    /| Overflowed bounds.
            \\    Overflow,
            \\}
            \\
            \\/| Parses count from raw parts.
            \\/|
            \\/| : count: usize - Leading element count.
            \\/| : width (u32): Column width.
            \\/| : {u32} limit: Upper ceiling.
            \\/| = u32: Validated sum.
            \\/| ! ParseError.Overflow: Sum exceeded [u32.MAX].
            \\pub fn parse_parts(count: usize, width: u32, limit: u32): u32!ParseError {
            \\    if width > limit {
            \\        return .Err(.Overflow);
            \\    }
            \\    return .Ok((count as% u32) +% width);
            \\}
        ++ "\n";
        _ = try db.setInput(fid, w0214_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(usize, 5), countDiagnosticCode(pre_sink, .w0214_redundant_doc_type));

        const one_pass = try applySinkFixesOnePass(allocator, w0214_src, fid, pre_sink, &db.interner);
        defer allocator.free(one_pass.patched_source);
        try std.testing.expectEqual(@as(u32, 0), one_pass.skipped_conflict_count);
        try std.testing.expect(std.mem.indexOf(u8, one_pass.patched_source, "/| : count: Leading element count.") != null);
        try std.testing.expect(std.mem.indexOf(u8, one_pass.patched_source, "/| : width: Column width.") != null);
        try std.testing.expect(std.mem.indexOf(u8, one_pass.patched_source, "/| : limit: Upper ceiling.") != null);
        try std.testing.expect(std.mem.indexOf(u8, one_pass.patched_source, "/| = Validated sum.") != null);
        try std.testing.expect(std.mem.indexOf(u8, one_pass.patched_source, "/| ! Overflow: Sum exceeded [u32.MAX].") != null);

        _ = try db.setInput(fid, one_pass.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [3] `W0215` foreign-tag recovery (`@param`, `@returns`, `@throws`, `@safety`, `/| ->`) & 1-pass `TransactionalPatcher`
    //     fusion when co-firing with `W0214`, `W0415` (JW >= 0.88), `W0418` (JW >= 0.88), `W0419`, and `W0421` (JW >= 0.90):
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(202);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/w0215_fusion.cx");
        const fused_src =
            \\/# One-Pass Fix Fusion Check
            \\/#
            \\/# Exercises co-firing `W0214`, `W0215`, `W0415`, `W0418`, `W0419`, and `W0421`.
            \\
            \\/| Inner I/O errors.
            \\@derive(Copy)
            \\pub enum IoError {
            \\    /| Access denied.
            \\    PermissionDenied,
            \\    /| Broken pipe.
            \\    BrokenPipe,
            \\}
            \\
            \\/| Outer composite errors wrapping [IoError].
            \\@derive(Copy, From)
            \\pub enum ServiceError {
            \\    /| Empty payload.
            \\    EmptyPayload,
            \\    /| Wrapped I/O error.
            \\    @from Io(IoError),
            \\    /| Checksum mismatch.
            \\    BadChecksum,
            \\}
            \\
            \\/| Target record referenced by intra-doc links.
            \\@derive(Copy)
            \\pub struct FrameHeader {
            \\    /| Payload length.
            \\    pub byte_len: u32,
            \\}
            \\
            \\/| Decodes a [FrmaeHeader] from raw input.
            \\/| @safety Caller must guarantee `raw_ptr` is valid for `capacity` bytes.
            \\/| @throws BadChecksmu: Checksum did not match [`FrmaeHeader`].
            \\/| ! Io.BrokenPipe: Stream closed early.
            \\/| ! ServiceError.EmptyPayload: Zero bytes supplied.
            \\/| ! Io.PermisisonDenied: Read permission rejected.
            \\/| -> u32: Decoded byte count from [FrmaeHeader].
            \\/| @param {usize} capactiy: Buffer byte capacity.
            \\/| : raw_ptr (*u8): Source pointer.
            \\pub unsafe fn decode_header(raw_ptr: *u8, capacity: usize): u32!ServiceError {
            \\    _ = raw_ptr;
            \\    if capacity == 0_usize {
            \\        return .Err(.EmptyPayload);
            \\    }
            \\    return .Ok(capacity as% u32);
            \\}
        ++ "\n";
        _ = try db.setInput(fid, fused_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0214_redundant_doc_type));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0215_non_canonical_doc_order));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0415_unknown_doc_param));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0418_unknown_doc_error_variant));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0419_unsorted_doc_error_variants));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0421_broken_doc_link));

        // Apply all emitted `MachineApplicable` fixes in ONE `TransactionalPatcher.apply` pass:
        const fused_patch = try applySinkFixesOnePass(allocator, fused_src, fid, pre_sink, &db.interner);
        defer allocator.free(fused_patch.patched_source);
        try std.testing.expectEqual(@as(u32, 0), fused_patch.skipped_conflict_count);
        try std.testing.expectEqual(@as(u32, 1), fused_patch.applied_count);

        _ = try db.setInput(fid, fused_patch.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid);
        if (post_sink.warning_count != 0 or post_sink.error_count != 0) {
            std.debug.print("Post-fusion source:\n{s}\n", .{fused_patch.patched_source});
            for (post_sink.asSlice()) |diag_item| {
                std.debug.print("Residual diag {s}: {s}\n", .{ diag_item.code.asCodeStr(), diag_item.message });
            }
        }
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);

        // Verify semantic variant sort (`EmptyPayload` -> `Io.PermissionDenied` -> `Io.BrokenPipe` -> `BadChecksum`):
        const fixed_txt = fused_patch.patched_source;
        const p_raw = std.mem.indexOf(u8, fixed_txt, "/| : raw_ptr: Source pointer.").?;
        const p_cap = std.mem.indexOf(u8, fixed_txt, "/| : capacity: Buffer byte capacity.").?;
        const p_ret = std.mem.indexOf(u8, fixed_txt, "/| = Decoded byte count from [FrameHeader].").?;
        const p_e1 = std.mem.indexOf(u8, fixed_txt, "/| ! EmptyPayload: Zero bytes supplied.").?;
        const p_e2 = std.mem.indexOf(u8, fixed_txt, "/| ! Io.PermissionDenied: Read permission rejected.").?;
        const p_e3 = std.mem.indexOf(u8, fixed_txt, "/| ! Io.BrokenPipe: Stream closed early.").?;
        const p_e4 = std.mem.indexOf(u8, fixed_txt, "/| ! BadChecksum: Checksum did not match [`FrameHeader`].").?;
        const p_uns = std.mem.indexOf(u8, fixed_txt, "/| unsafe: Caller must guarantee `raw_ptr`").?;
        try std.testing.expect(p_raw < p_cap and p_cap < p_ret and p_ret < p_e1);
        try std.testing.expect(p_e1 < p_e2 and p_e2 < p_e3 and p_e3 < p_e4 and p_e4 < p_uns);
    }

    // [4] Standalone `W0419` permutation fix (when `W0215` does NOT fire) & `W0416` Ruff `D417` zero-noise +
    //     `_` & `@caller_location()` exemptions:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(203);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/w0416_w0419.cx");
        const w0419_only_src =
            \\/# Standalone Error Sort and Partial Params
            \\/#
            \\/# Exercises standalone `W0419` and `W0416` exemptions.
            \\
            \\/| Step error variants.
            \\@derive(Copy)
            \\pub enum StepErr {
            \\    /| Alpha variant (`0`).
            \\    Alpha,
            \\    /| Beta variant (`1`).
            \\    Beta,
            \\}
            \\
            \\/| Prose-only summary documenting zero value params triggers zero `W0416`.
            \\pub fn zero_param_docs(lhs: i32, rhs: i32): i32 => lhs +% rhs;
            \\
            \\/| Exempts `_` and `@caller_location()` parameters when `active_val` is documented.
            \\/|
            \\/| : active_val: Primary input integer.
            \\/| = Incremented value.
            \\pub fn exempt_special_params(
            \\    active_val: i32,
            \\    _ignored: i32,
            \\    *,
            \\    loc: SourceLoc = @caller_location(),
            \\): i32 => active_val +% (loc.line as% i32);
            \\
            \\/| Canonical section order but inverted `! Beta:` before `! Alpha:`.
            \\/|
            \\/| : seed: Input seed.
            \\/| = Validated seed.
            \\/| ! Beta: Seed exceeded ceiling.
            \\/| ! Alpha: Seed was negative.
            \\pub fn standalone_err_sort(seed: i32): i32!StepErr {
            \\    if seed < 0_i32 {
            \\        return .Err(.Alpha);
            \\    }
            \\    if seed > 10_i32 {
            \\        return .Err(.Beta);
            \\    }
            \\    return .Ok(seed);
            \\}
        ++ "\n";
        _ = try db.setInput(fid, w0419_only_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(!hasDiagnosticCode(pre_sink, .w0215_non_canonical_doc_order));
        try std.testing.expect(!hasDiagnosticCode(pre_sink, .w0416_partial_doc_params));
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(pre_sink, .w0419_unsorted_doc_error_variants));

        const sorted_patch = try applySinkFixesOnePass(allocator, w0419_only_src, fid, pre_sink, &db.interner);
        defer allocator.free(sorted_patch.patched_source);
        try std.testing.expectEqual(@as(u32, 0), sorted_patch.skipped_conflict_count);
        _ = try db.setInput(fid, sorted_patch.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // Positive trigger for `W0416` (`partial-doc-params`) when 1 of 2 required parameters is documented:
    try checkSingleRootSource(
        allocator,
        "src/w0416_trigger.cx",
        \\/# Partial Doc Params Trigger
        \\/#
        \\/# Verifies `W0416` fires when `second_arg` is omitted.
        \\
        \\/| Documents only `first_arg`.
        \\/|
        \\/| : first_arg: Documented first operand.
        \\pub fn half_documented(first_arg: i32, second_arg: i32): i32 => first_arg +% second_arg;
    ++ "\n",
        &.{.w0416_partial_doc_params},
        &.{},
    );

    // [5] `W0417` (`invalid-doc-marker`) across `unit`/`never`/`unit!E` `=>`, non-fallible `!`, non-optional `?`,
    //     safe `unsafe:`, `struct`/`enum`/`union`/`bit_field` container headers, and `/#` module headers:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(204);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/w0417_markers.cx");
        const w0417_src =
            \\/# Module Header With Invalid Marker
            \\/#
            \\/# = Module headers cannot declare return contracts.
            \\
            \\/| Error type for `unit!E` check (`enum` forbids `! Variant:` on container header).
            \\/|
            \\/| ! Halt: Must be documented on the variant itself, not the `enum` container.
            \\@derive(Copy)
            \\pub enum HaltErr {
            \\    /| Halted execution.
            \\    Halt,
            \\}
            \\
            \\/| Container `struct` forbids `: field:` entries on the struct header.
            \\/|
            \\/| : width: Forbidden field marker on struct container.
            \\@derive(Copy)
            \\pub struct BoxSpec {
            \\    /| Allowed outer `/|` on field.
            \\    pub width: u32,
            \\}
            \\
            \\/| Container `union` forbids `: payload:` entries on the union header.
            \\/|
            \\/| : word: Forbidden member marker on union container.
            \\pub union RawSlot {
            \\    /| Unsigned payload.
            \\    pub word: u32,
            \\}
            \\
            \\/| Container `bit_field` forbids `: flag:` entries on the bit_field header.
            \\/|
            \\/| : ready: Forbidden member marker on bit_field container.
            \\pub bit_field StatusBits: u8 {
            \\    /| Ready bit.
            \\    pub ready: bool,
            \\    _: 7 = 0,
            \\}
            \\
            \\/| Unit procedure forbids `=`.
            \\/|
            \\/| = Forbidden on `unit` return.
            \\pub fn unit_proc(seed: u32) {
            \\    _ = seed;
            \\}
            \\
            \\/| Diverging `never` function forbids `=`.
            \\/|
            \\/| = Forbidden on `never` return.
            \\pub fn always_traps(): never {
            \\    @trap();
            \\}
            \\
            \\/| Fallible `unit!HaltErr` procedure forbids `=`.
            \\/|
            \\/| = Forbidden on `unit!HaltErr`.
            \\/| ! Halt: Halted cleanly.
            \\pub fn unit_result_proc(flag: bool): unit!HaltErr {
            \\    if flag {
            \\        return .Err(.Halt);
            \\    }
            \\    return .Ok(());
            \\}
            \\
            \\/| Safe infallible non-optional function forbids `!`, `?`, and `unsafe:`.
            \\/|
            \\/| = Doubled integer.
            \\/| ! Halt: Not a `T!E` function.
            \\/| ? Not an optional `T?` function.
            \\/| unsafe: Not an `unsafe` function.
            \\pub fn safe_pure_double(num: i32): i32 => num *% 2_i32;
        ++ "\n";
        _ = try db.setInput(fid, w0417_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), sink.error_count);
        try std.testing.expectEqual(@as(usize, 11), countDiagnosticCode(sink, .w0417_invalid_doc_marker));
    }

    // [6] `W0420` (`missing-unsafe-doc`) fires on `pub unsafe fn` and `pub unsafe trait`, while exempting
    //     documented `pub unsafe`, private `unsafe fn`, and bodyless `pub extern "C" fn`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(205);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/w0420_unsafe.cx");
        const w0420_src =
            \\/# Missing Unsafe Contract Check
            \\/#
            \\/# Verifies `W0420` boundary rules.
            \\
            \\/| Missing `unsafe:` on `pub unsafe trait` must trigger `W0420`.
            \\pub unsafe trait RawPin {
            \\    /| Pinning step.
            \\    fn pin_slot(&self): u32;
            \\}
            \\
            \\/| Missing `unsafe:` on `pub unsafe fn` must trigger `W0420`.
            \\pub unsafe fn missing_contract(ptr: *u32): u32 {
            \\    if ptr != .null {
            \\        return ptr.*;
            \\    }
            \\    return 0_u32;
            \\}
            \\
            \\/| Documented `pub unsafe fn` satisfies `W0420`.
            \\/|
            \\/| : ptr: Valid aligned non-null pointer.
            \\/| = Dereferenced `u32` word.
            \\/| unsafe: `ptr` must be non-null and aligned to 4 bytes.
            \\pub unsafe fn documented_contract(ptr: *u32): u32 {
            \\    if ptr != .null {
            \\        return ptr.*;
            \\    }
            \\    return 0_u32;
            \\}
            \\
            \\/| Private `unsafe fn` is internal-only and exempt from `W0420`.
            \\unsafe fn internal_helper(ptr: *u32): u32 {
            \\    if ptr != .null {
            \\        return ptr.*;
            \\    }
            \\    return 0_u32;
            \\}
            \\
            \\extern "C" {
            \\    /| Bodyless `pub extern` declaration is exempt from mandatory `W0420`.
            \\    pub fn c_abi_clock_ticks(): u64;
            \\}
            \\
            \\/| References private helper so `W0402` stays clean.
            \\/|
            \\/| : ptr: Non-null word pointer.
            \\/| = Loaded word.
            \\/| unsafe: `ptr` must point to an initialized `u32`.
            \\pub unsafe fn call_internal(ptr: *u32): u32 => internal_helper(ptr);
        ++ "\n";
        _ = try db.setInput(fid, w0420_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), sink.error_count);
        try std.testing.expectEqual(@as(usize, 2), countDiagnosticCode(sink, .w0420_missing_unsafe_doc));
    }

    // [7] Scope-3 `@expect(slug, reason: "…")` extending across attached `/|` blocks + `W0002` stale-expect detection,
    //     plus `W0124` (`line-too-long`) vs `W0215` (`non-canonical-doc-order`) `> 150`-column partitioning:
    {
        // Fulfilled `@expect(duplicate-doc-entry, …)` on item suppresses `W0213` in `/|` with 0 `W0002`:
        try checkSingleRootSource(
            allocator,
            "src/expect_fulfilled.cx",
            \\/# Scope-3 Expect Fulfillment Across Attached DocBlock
            \\/#
            \\/# Verifies `@expect` covers preceding `/|` lines.
            \\
            \\/| Intentional duplicate entry guarded by `@expect`.
            \\/|
            \\/| : seed: First parameter description.
            \\/| : seed: Second parameter description.
            \\@expect(duplicate-doc-entry, reason="verifying Scope-3 @expect across DocBlock")
            \\pub fn guarded_dup(seed: i32): i32 => seed;
        ++ "\n",
            &.{},
            &.{ .w0213_duplicate_doc_entry, .w0002_unused_suppression },
        );

        // Removing the duplicate makes `@expect(duplicate-doc-entry, …)` stale -> emits `W0002`:
        try checkSingleRootSource(
            allocator,
            "src/expect_stale.cx",
            \\/# Stale Scope-3 Expect Detection
            \\/#
            \\/# Verifies unfulfilled `@expect` emits `W0002`.
            \\
            \\/| Clean single entry makes `@expect` stale.
            \\/|
            \\/| : seed: Unique parameter description.
            \\@expect(duplicate-doc-entry, reason="now stale after removing duplicate")
            \\pub fn stale_dup_expect(seed: i32): i32 => seed;
        ++ "\n",
            &.{.w0002_unused_suppression},
            &.{.w0213_duplicate_doc_entry},
        );

        // Overlong `> 150`-col wrappable `/|` entry line triggers `W0215` and suppresses duplicate `W0124`:
        try checkSingleRootSource(
            allocator,
            "src/w0215_exempts_w0124.cx",
            \\/# Overlong Wrappable Entry Partitioning
            \\/#
            \\/# Verifies `W0215` owns wrappable `> 150`-column `/|` entries without double-firing `W0124`.
            \\
            \\/| Wrappable entry line test.
            \\/|
        ++ "\n/| : seed: Wrappable parameter description containing plain spaces stretching well beyond " ++
            "column one hundred and fifty so `W0215` reflows onto a hanging indent cleanly.\n" ++
            "pub fn wrappable_entry(seed: i32): i32 => seed;\n",
            &.{.w0215_non_canonical_doc_order},
            &.{.w0124_line_too_long},
        );

        // Overlong `> 150`-col `/|` fenced code line cannot be reflowed by `W0215`, so `W0124` fires cleanly:
        try checkSingleRootSource(
            allocator,
            "src/w0124_fenced_long.cx",
            \\/# Overlong Fenced Code Line Partitioning
            \\/#
            \\/# Verifies `W0124` fires on non-reflowable `> 150`-column `/|` code fence lines.
            \\
            \\/| Fenced example exceeding 150 columns:
            \\/|
            \\/| ```cx
        ++ "\n/| let non_reflowable_code_line: i32 = 1_i32 + 2_i32 + 3_i32 + 4_i32 + 5_i32 + 6_i32 + 7_i32 + " ++
            "8_i32 + 9_i32 + 10_i32 + 11_i32 + 12_i32 + 13_i32 + 14_i32 + 15_i32;\n" ++
            "/| ```\n" ++
            "pub fn fenced_overlong(seed: i32): i32 => seed;\n",
            &.{.w0124_line_too_long},
            &.{.w0215_non_canonical_doc_order},
        );
    }
}

// ------------- Stage-3 Red-Team Regression Suite --------------

test "test_phase114c_stage3_red_team_regressions_high1_to_low3" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [HIGH-1]: `: src: [Span] - Active window.` and `=> [Span]: Trimmed.` do NOT trigger false `W0214`,
    //           and `=> [Spna]: Trimmed.` fixes `[Spna]` -> `[Span]` via `W0421` in 1 pass with 0 conflicts:
    {
        try checkSingleRootSource(
            allocator,
            "src/high1_valid_links.cx",
            \\/# Red-Team HIGH-1 Valid Link vs Slice Disambiguation
            \\/#
            \\/# Ensures `[Span]` intra-doc links after sigils are never misread as slice types by `W0214`.
            \\
            \\/| Byte range handle.
            \\@derive(Copy)
            \\pub struct Span {
            \\    /| Start byte.
            \\    pub lo: u32,
            \\    /| End byte.
            \\    pub hi: u32,
            \\}
            \\
            \\/| Trims `src` window.
            \\/|
            \\/| : src: [Span] - Active window.
            \\/| = [Span]: Trimmed.
            \\pub fn trim_span(src: Span): Span => src;
        ++ "\n",
            &.{},
            &.{ .w0214_redundant_doc_type, .w0421_broken_doc_link },
        );

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(301);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/high1_typo_link.cx");
        const high1_typo_src =
            \\/# Red-Team HIGH-1 Typo Link Fix
            \\/#
            \\/# Verifies `=> [Spna]: Trimmed.` fixes `[Spna]` -> `[Span]` in 1 pass without `W0214` conflict.
            \\
            \\/| Byte range handle.
            \\@derive(Copy)
            \\pub struct Span {
            \\    /| Start byte.
            \\    pub lo: u32,
            \\}
            \\
            \\/| Trims `src` window.
            \\/|
            \\/| : src: [Span] - Active window.
            \\/| = [Spna]: Trimmed.
            \\pub fn trim_span(src: Span): Span => src;
        ++ "\n";
        _ = try db.setInput(fid, high1_typo_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(!hasDiagnosticCode(pre_sink, .w0214_redundant_doc_type));
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(pre_sink, .w0421_broken_doc_link));

        const patch_res = try applySinkFixesOnePass(allocator, high1_typo_src, fid, pre_sink, &db.interner);
        defer allocator.free(patch_res.patched_source);
        try std.testing.expectEqual(@as(u32, 0), patch_res.skipped_conflict_count);
        try std.testing.expectEqual(@as(u32, 1), patch_res.applied_count);
        try std.testing.expect(std.mem.indexOf(u8, patch_res.patched_source, "/| = [Span]: Trimmed.") != null);

        _ = try db.setInput(fid, patch_res.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [HIGH-2]: `: items ([Itme]): Input batch.` does NOT scan `[Itme]` inside `DocEntry` header as a `W0421` link,
    //           and `W0214` rewrites `: items ([Itme]):` -> `: items:` cleanly in 1 pass:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(302);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/high2_header_skip.cx");
        const high2_src =
            \\/# Red-Team HIGH-2 Entry Header Link Exclusion
            \\/#
            \\/# Ensures pasted `( [Itme] )` inside `: items ([Itme]):` does not scan as a `DocLinkSpan`.
            \\
            \\/| Batch element.
            \\@derive(Copy)
            \\pub struct Item {
            \\    /| Tag value.
            \\    pub tag: u32,
            \\}
            \\
            \\/| Counts batch items.
            \\/|
            \\/| : items ([Itme]): Input batch.
            \\/| = Batch length.
            \\pub fn count_batch(items: &[Item]): usize => items.len();
        ++ "\n";
        _ = try db.setInput(fid, high2_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const parsed_docs = try db.parseDocAst(fid);
        try std.testing.expectEqual(@as(usize, 0), parsed_docs.links.items.len);

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(!hasDiagnosticCode(pre_sink, .w0421_broken_doc_link));
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(pre_sink, .w0214_redundant_doc_type));

        const patch_res = try applySinkFixesOnePass(allocator, high2_src, fid, pre_sink, &db.interner);
        defer allocator.free(patch_res.patched_source);
        try std.testing.expectEqual(@as(u32, 0), patch_res.skipped_conflict_count);
        try std.testing.expect(std.mem.indexOf(u8, patch_res.patched_source, "/| : items: Input batch.") != null);

        _ = try db.setInput(fid, patch_res.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [MEDIUM-1]: `4`-space indented `/|     ```` inside `/| ```md` does NOT close the outer code fence early
    //             (zero false `W0420` on subsequent `/| unsafe:` contract):
    try checkSingleRootSource(
        allocator,
        "src/medium1_indented_fence.cx",
        \\/# Red-Team MEDIUM-1 CommonMark 4-Space Indented Fence Guard
        \\/#
        \\/# Ensures 4-space indented triple backticks inside ` ```md ` do not close the fence prematurely.
        \\
        \\/| Demonstrates nested Markdown fence example before `unsafe:` contract.
        \\/|
        \\/| ```md
        \\/|     ```
        \\/|     indented code block inside outer md fence
        \\/|     ```
        \\/| ```
        \\/|
        \\/| : raw_ptr: Non-null aligned word pointer.
        \\/| = Loaded word.
        \\/| unsafe: `raw_ptr` must reference a live aligned `u32` allocation.
        \\pub unsafe fn read_fenced_word(raw_ptr: *u32): u32 => raw_ptr.*;
    ++ "\n",
        &.{},
        &.{ .w0420_missing_unsafe_doc, .w0215_non_canonical_doc_order },
    );

    // [MEDIUM-2]: GFM task-list checkboxes (`/| - [x] Done`, `/| * [X] Checked`, `/| 1. [x] Step`) and unmatched
    //             single backticks before `[ValidSym]` emit zero false `W0421`, while catching `[BrokenUnknownTarget]`:
    {
        try checkSingleRootSource(
            allocator,
            "src/medium2_gfm_and_unmatched_tick_ok.cx",
            \\/# Red-Team MEDIUM-2 GFM Checkboxes and Unmatched Backtick Scanning
            \\/#
            \\/# Verifies CommonMark §6.1 literal unmatched backticks and GFM task lists.
            \\
            \\/| Valid symbol referenced after unmatched backtick.
            \\@derive(Copy)
            \\pub struct ValidSym {
            \\    /| Numeric code.
            \\    pub code: u32,
            \\}
            \\
            \\/| Checklist with literal unmatched ` backtick before [ValidSym]:
            \\/|
            \\/| - [x] Done
            \\/| * [X] Checked
            \\/| 1. [x] Step
            \\pub fn verify_checklist(item: ValidSym): u32 => item.code;
        ++ "\n",
            &.{},
            &.{.w0421_broken_doc_link},
        );

        try checkSingleRootSource(
            allocator,
            "src/medium2_unmatched_tick_broken.cx",
            \\/# Red-Team MEDIUM-2 Broken Link After Unmatched Backtick
            \\/#
            \\/# Verifies genuine broken links after an unmatched backtick still trigger `W0421`.
            \\
            \\/| Unmatched ` backtick followed by [CompletelyMissingLinkTarget].
            \\pub fn broken_after_tick(seed: u32): u32 => seed;
        ++ "\n",
            &.{.w0421_broken_doc_link},
            &.{},
        );
    }

    // [MEDIUM-3]: Cross-file `[file_b.epoll_wait]` (`@cfg`-inactive item via imported `module_sym`) resolves without
    //             false `W0421`, `[file_b.private_helper]` emits `W0421`, and transitive `[file_b.file_c.Sym]` records
    //             `file_c` in `DocCheckArtifact.touched_files` so mutating `file_c` invalidates `checkItemDocs(file_a)`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        try db.setPackageSourceRoot(.root, "D:/p114c_m3/src");

        const file_c_v1 =
            \\/# Transitive Target Module C
            \\/#
            \\/# Exports `Sym` re-exported as a submodule by `file_b.cx`.
            \\
            \\/| Exported target struct in `file_c`.
            \\@derive(Copy)
            \\pub struct Sym {
            \\    /| Payload value.
            \\    pub val: i32,
            \\}
        ++ "\n";
        const file_b_src =
            \\/# Intermediate Module B
            \\/#
            \\/# Re-exports `file_c`, declares `@cfg`-inactive `epoll_wait`, and hides `private_helper`.
            \\
            \\pub use ./file_c;
            \\
            \\/| Platform-gated epoll wrapper resolved via CST fallback when inactive.
            \\@cfg(target.os == "plan9")
            \\pub fn epoll_wait(): i32 => 0_i32;
            \\
            \\/| Private helper inaccessible to `file_a`.
            \\fn private_helper(): i32 => 7_i32;
            \\
            \\/| Active public entrypoint calling `private_helper`.
            \\pub fn active_call(): i32 => private_helper();
        ++ "\n";
        const file_a_valid =
            \\/# Caller Module A
            \\/#
            \\/# Links to `[file_b.epoll_wait]` and transitive `[file_b.file_c.Sym]`.
            \\
            \\use ./file_b;
            \\
            \\/| Invokes [file_b.active_call], referencing [file_b.epoll_wait] and [file_b.file_c.Sym].
            \\pub fn run_a(): i32 => file_b.active_call();
        ++ "\n";
        const file_a_priv_link =
            \\/# Caller Module A Private Link Check
            \\/#
            \\/# Verifies `[file_b.private_helper]` triggers `W0421`.
            \\
            \\use ./file_b;
            \\
            \\/| Illegally links private [file_b.private_helper].
            \\pub fn run_a(): i32 => file_b.active_call();
        ++ "\n";

        const fid_c = try vfs_map.setOverlay("D:/p114c_m3/src/file_c.cx", file_c_v1, .root);
        const fid_b = try vfs_map.setOverlay("D:/p114c_m3/src/file_b.cx", file_b_src, .root);
        const fid_a = try vfs_map.setOverlay("D:/p114c_m3/src/file_a.cx", file_a_valid, .root);
        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_c, .path = "D:/p114c_m3/src/file_c.cx", .src = file_c_v1 },
            .{ .fid = fid_b, .path = "D:/p114c_m3/src/file_b.cx", .src = file_b_src },
            .{ .fid = fid_a, .path = "D:/p114c_m3/src/file_a.cx", .src = file_a_valid },
        }) |entry| {
            try db.setFilePackageId(entry.fid, .root);
            try db.setFilePath(entry.fid, entry.path);
            _ = try db.setInput(entry.fid, entry.src, .low);
        }
        try db.discoverAndMountReachableUseGraph(&.{ fid_a, fid_b, fid_c }, .{ .vfs_map = &vfs_map });
        try db.setExplicitLintTargetFiles(&.{fid_a});

        // `[file_b.epoll_wait]` and `[file_b.file_c.Sym]` resolve with 0 warnings, recording `fid_c` in `touched_files`:
        const valid_sink = try db.projectFileDiagnostics(fid_a);
        try std.testing.expectEqual(@as(u32, 0), valid_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), valid_sink.warning_count);

        const doc_artifact = try db.checkItemDocs(fid_a);
        var recorded_fid_c = false;
        for (doc_artifact.touched_files) |touched_fid| {
            if (touched_fid == fid_c) recorded_fid_c = true;
        }
        try std.testing.expect(recorded_fid_c);

        // Mutating `file_c.cx` (renaming `Sym` -> `OtherStruct`) invalidates `checkItemDocs(fid_a)` and emits `W0421`:
        const file_c_v2 =
            \\/# Transitive Target Module C Renamed
            \\/#
            \\/# Renames `Sym` to verify cross-file docstring link invalidation.
            \\
            \\/| Renamed struct breaking `[file_b.file_c.Sym]` in `file_a.cx`.
            \\@derive(Copy)
            \\pub struct CompletelyDifferentType {
            \\    /| Payload value.
            \\    pub val: i32,
            \\}
        ++ "\n";
        _ = try db.setInput(fid_c, file_c_v2, .low);
        const after_c_edit_sink = try db.projectFileDiagnostics(fid_a);
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(after_c_edit_sink, .w0421_broken_doc_link));

        // Restore `file_c.cx` and verify `[file_b.private_helper]` emits `W0421`:
        _ = try db.setInput(fid_c, file_c_v1, .low);
        _ = try db.setInput(fid_a, file_a_priv_link, .low);
        const priv_sink = try db.projectFileDiagnostics(fid_a);
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(priv_sink, .w0421_broken_doc_link));
    }

    // [MEDIUM-4]: `@cfg`-inactive callable (`@cfg(target.os == "plan9")`) documenting `: ok:` while omitting
    //             `loc: SourceLocation = @caller_location()` emits zero `W0416` warning:
    try checkSingleRootSource(
        allocator,
        "src/medium4_inactive_caller_loc.cx",
        \\/# Red-Team MEDIUM-4 Inactive Callable Caller-Location Exemption
        \\/#
        \\/# Verifies CST `@caller_location()` fallback suppresses false `W0416` on `@cfg`-inactive functions.
        \\
        \\/| Asserts `ok` on Plan 9 while omitting implicit `loc`.
        \\/|
        \\/| : ok: Condition expected to hold.
        \\@cfg(target.os == "plan9")
        \\pub fn plan9_assert(ok: bool, *, loc: SourceLocation = @caller_location()) {
        \\    _ = ok;
        \\    _ = loc;
        \\}
        \\
        \\/| Active placeholder item.
        \\pub fn active_anchor(): i32 => 1_i32;
    ++ "\n",
        &.{},
        &.{.w0416_partial_doc_params},
    );

    // [LOW-1]: `use ./http as http & .{UnusedType, StatusCode.{Ok}};` converges to `use ./http & .StatusCode.Ok;`
    //          in 1 pass (`TransactionalPatcher` applies both `W0202` `" as http"` removal and `W0404` unwrap):
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        try db.setPackageSourceRoot(.root, "D:/p114c_low1/src");

        const http_src =
            \\/# HTTP Status Module
            \\/#
            \\/# Exports `UnusedType`, `StatusCode`, and `is_ok` for `[LOW-1]` 1-pass convergence.
            \\
            \\/| Unused auxiliary record.
            \\@derive(Copy)
            \\pub struct UnusedType {
            \\    /| Numeric tag.
            \\    pub tag: i32,
            \\}
            \\
            \\/| Canonical HTTP status codes.
            \\@derive(Copy, Equatable)
            \\pub enum StatusCode {
            \\    /| Request succeeded (`200`).
            \\    Ok,
            \\    /| Resource missing (`404`).
            \\    NotFound,
            \\}
            \\
            \\/| Checks whether `code` equals [StatusCode.Ok].
            \\pub fn is_ok(code: StatusCode): bool => code == .Ok;
        ++ "\n";
        const client_src =
            \\/# HTTP Consumer Module
            \\/#
            \\/# Exercises simultaneous identity-alias removal (`W0202`) and 2-to-1 nested unwrap (`W0404`).
            \\
            \\use ./http as http & .{UnusedType, StatusCode.{Ok}};
            \\
            \\/| Verifies `Ok` against [http.is_ok].
            \\pub fn is_client_ok(): bool => http.is_ok(Ok);
        ++ "\n";

        const fid_http = try vfs_map.setOverlay("D:/p114c_low1/src/http.cx", http_src, .root);
        const fid_client = try vfs_map.setOverlay("D:/p114c_low1/src/client.cx", client_src, .root);
        try db.setFilePackageId(fid_http, .root);
        try db.setFilePath(fid_http, "D:/p114c_low1/src/http.cx");
        _ = try db.setInput(fid_http, http_src, .low);

        try db.setFilePackageId(fid_client, .root);
        try db.setFilePath(fid_client, "D:/p114c_low1/src/client.cx");
        _ = try db.setInput(fid_client, client_src, .low);

        try db.discoverAndMountReachableUseGraph(&.{ fid_client, fid_http }, .{ .vfs_map = &vfs_map });
        try db.setExplicitLintTargetFiles(&.{fid_client});

        const pre_sink = try db.projectFileDiagnostics(fid_client);
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0202_non_idiomatic_construct));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0404_unused_import));

        // Direct 1-pass `TransactionalPatcher.apply` verification:
        const one_pass = try applySinkFixesOnePass(allocator, client_src, fid_client, pre_sink, &db.interner);
        defer allocator.free(one_pass.patched_source);
        try std.testing.expectEqual(@as(u32, 0), one_pass.skipped_conflict_count);
        try std.testing.expectEqual(@as(u32, 2), one_pass.applied_count);
        try std.testing.expect(std.mem.indexOf(u8, one_pass.patched_source, "use ./http & .StatusCode.Ok;\n") != null);

        // Also verify `applyCheckFixesOnDb` converges in 1 edit pass (+ 1 verification pass = 2) with 0 remaining warnings:
        const fix_report = try check_audit.applyCheckFixesOnDb(allocator, &db, .{
            .vfs = &vfs_map,
            .is_writing_to_disk = false,
            .candidate_files = &.{fid_client},
        });
        try std.testing.expect(!fix_report.is_rolled_back);
        try std.testing.expectEqual(@as(u32, 2), fix_report.applied_fix_count);
        try std.testing.expectEqual(@as(u8, 2), fix_report.pass_count);
        try std.testing.expect(std.mem.indexOf(u8, try db.getSourceText(fid_client), "use ./http & .StatusCode.Ok;\n") != null);
        const post_sink = try db.projectFileDiagnostics(fid_client);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [LOW-2]: Unbraced double-dot `use cx/http.StatusCode. .Ok;` is rejected by the parser with a syntax error,
    //          canonical `SeekMode.{Start, End}` has zero warnings, and `SeekMode.{.Start, .End}` autofixes via `W0202`:
    {
        var bad_bundle = try buildStandaloneDocBundle(
            allocator,
            FileId.fromInt(310),
            "use cx/http.StatusCode. .Ok;\npub fn anchor(): i32 => 0_i32;\n",
        );
        defer bad_bundle.deinit();
        try std.testing.expect(bad_bundle.parse_sink.hasErrors());

        var ok_bundle = try buildStandaloneDocBundle(
            allocator,
            FileId.fromInt(311),
            "use cx/http.StatusCode.Ok;\nuse ./io.SeekMode.{Start, End};\npub fn anchor(): i32 => 0_i32;\n",
        );
        defer ok_bundle.deinit();
        try std.testing.expect(!ok_bundle.parse_sink.hasErrors());

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        try db.setPackageSourceRoot(.root, "D:/p114c_low2/src");

        const io_mod_src =
            \\/# Seek Mode Primitives
            \\/#
            \\/# Exports `SeekMode` for canonical variant projection tests.
            \\
            \\/| Cursor seek anchor.
            \\@derive(Copy, Equatable)
            \\pub enum SeekMode {
            \\    /| From start of stream.
            \\    Start,
            \\    /| From end of stream.
            \\    End,
            \\}
        ++ "\n";
        const use_dotted_variants_src =
            \\/# Consumer With Redundant Variant Dots
            \\/#
            \\/# Verifies `W0202` strips leading `.` inside `SeekMode.{.Start, .End}` in 1 pass.
            \\
            \\use ./io.SeekMode.{.Start, .End};
            \\
            \\/| Checks whether `Start` differs from `End`.
            \\pub fn is_mode_distinct(): bool => Start != End;
        ++ "\n";

        const fid_io = try vfs_map.setOverlay("D:/p114c_low2/src/io.cx", io_mod_src, .root);
        const fid_consumer = try vfs_map.setOverlay("D:/p114c_low2/src/consumer.cx", use_dotted_variants_src, .root);
        try db.setFilePackageId(fid_io, .root);
        try db.setFilePath(fid_io, "D:/p114c_low2/src/io.cx");
        _ = try db.setInput(fid_io, io_mod_src, .low);

        try db.setFilePackageId(fid_consumer, .root);
        try db.setFilePath(fid_consumer, "D:/p114c_low2/src/consumer.cx");
        _ = try db.setInput(fid_consumer, use_dotted_variants_src, .low);

        try db.discoverAndMountReachableUseGraph(&.{ fid_consumer, fid_io }, .{ .vfs_map = &vfs_map });
        try db.setExplicitLintTargetFiles(&.{fid_consumer});

        const pre_sink = try db.projectFileDiagnostics(fid_consumer);
        try std.testing.expectEqual(@as(u32, 0), pre_sink.error_count);
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(pre_sink, .w0202_non_idiomatic_construct));

        const fixed_one_pass = try applySinkFixesOnePass(
            allocator,
            use_dotted_variants_src,
            fid_consumer,
            pre_sink,
            &db.interner,
        );
        defer allocator.free(fixed_one_pass.patched_source);
        try std.testing.expectEqual(@as(u32, 0), fixed_one_pass.skipped_conflict_count);
        try std.testing.expectEqual(@as(u32, 1), fixed_one_pass.applied_count);
        try std.testing.expect(
            std.mem.indexOf(u8, fixed_one_pass.patched_source, "use ./io.SeekMode.{Start, End};\n") != null,
        );

        _ = try db.setInput(fid_consumer, fixed_one_pass.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid_consumer);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [LOW-3]: Blank `/|` line between two `: param:` entries sets `DocBlockFlags.has_non_canonical_order == true`
    //          and triggers `W0215`:
    {
        const low3_src =
            \\/# Red-Team LOW-3 Blank Line Between Structured Entries
            \\/#
            \\/# Verifies interior blank `/|` lines between `: param:` entries trigger `W0215`.
            \\
            \\/| Adds two integers.
            \\/|
            \\/| : lhs: Left operand.
            \\/|
            \\/| : rhs: Right operand.
            \\/| = Sum of `lhs` and `rhs`.
            \\pub fn add_pair(lhs: i32, rhs: i32): i32 => lhs +% rhs;
        ++ "\n";
        var low3_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(312), low3_src);
        defer low3_bundle.deinit();
        try std.testing.expectEqual(@as(usize, 2), low3_bundle.parsed_docs.blocks.items.len);
        try std.testing.expect(low3_bundle.parsed_docs.blocks.items[1].flags.has_non_canonical_order);

        try checkSingleRootSource(
            allocator,
            "src/low3_blank_between_params.cx",
            low3_src,
            &.{.w0215_non_canonical_doc_order},
            &.{},
        );
    }
}

// ------------ Early Cutoff & 4-Tier Backend Parity ------------

test "test_phase114c_compiler_db_barrier1_early_cutoff_and_cross_file_invalidation" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    try db.setPackageSourceRoot(.root, "D:/p114c_cutoff/src");

    const errors_v1 =
        \\/# Parser Error Catalog
        \\/#
        \\/# Defines `ParseError` variants referenced across module boundaries.
        \\
        \\/| Failure variants emitted by `parser.cx`.
        \\@derive(Copy, Equatable)
        \\pub enum ParseError {
        \\    /| Input slice was empty.
        \\    Empty,
        \\    /| Encountered non-digit byte.
        \\    InvalidDigit,
        \\    /| Value overflowed target integer bounds.
        \\    Overflow,
        \\}
    ++ "\n";
    const parser_v1 =
        \\/# Incremental Parser Module
        \\/#
        \\/# Exercises Barrier-1 Early Cutoff on `/|` edits and cross-file `ParseError` invalidation.
        \\
        \\use ./errors.ParseError;
        \\
        \\/| Computes validated positive integer from `raw_val`.
        \\/|
        \\/| : raw_val: Signed input candidate.
        \\/| = Non-negative scaled integer.
        \\/| ! Empty: `raw_val` was zero.
        \\/| ! InvalidDigit: `raw_val` was negative.
        \\/| ! Overflow: `raw_val` exceeded `1_000`.
        \\pub fn compute(raw_val: i32): i32!ParseError {
        \\    if raw_val == 0_i32 {
        \\        return .Err(.Empty);
        \\    }
        \\    if raw_val < 0_i32 {
        \\        return .Err(.InvalidDigit);
        \\    }
        \\    if raw_val > 1_000_i32 {
        \\        return .Err(.Overflow);
        \\    }
        \\    return .Ok(raw_val *% 2_i32);
        \\}
    ++ "\n";

    const fid_errors = try vfs_map.setOverlay("D:/p114c_cutoff/src/errors.cx", errors_v1, .root);
    const fid_parser = try vfs_map.setOverlay("D:/p114c_cutoff/src/parser.cx", parser_v1, .root);
    for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
        .{ .fid = fid_errors, .path = "D:/p114c_cutoff/src/errors.cx", .src = errors_v1 },
        .{ .fid = fid_parser, .path = "D:/p114c_cutoff/src/parser.cx", .src = parser_v1 },
    }) |entry| {
        try db.setFilePackageId(entry.fid, .root);
        try db.setFilePath(entry.fid, entry.path);
        _ = try db.setInput(entry.fid, entry.src, .low);
    }
    try db.discoverAndMountReachableUseGraph(&.{ fid_parser, fid_errors }, .{ .vfs_map = &vfs_map });
    try db.setExplicitLintTargetFiles(&.{ fid_errors, fid_parser });

    // Warm all pipeline stages including `typecheck_body`, `verify_sast_mir`, `parse_doc_ast`, and `check_item_docs`:
    const parser_tree = try db.extractItemTree(fid_parser);
    var compute_def = DefId.NONE;
    for (parser_tree.entries) |item_entry| {
        if (std.mem.eql(u8, item_entry.name_text, "compute")) {
            compute_def = item_entry.def_id;
        }
    }
    try std.testing.expect(!compute_def.isNone());
    _ = try db.typecheckBody(compute_def);
    _ = try db.verifySastMir(compute_def);
    const init_sink = try db.projectFileDiagnostics(fid_parser);
    try std.testing.expectEqual(@as(u32, 0), init_sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), init_sink.warning_count);

    const doc_ast_before = db.telemetry.stage_executions[@backingInt(QueryStage.parse_doc_ast)];
    const doc_chk_before = db.telemetry.stage_executions[@backingInt(QueryStage.check_item_docs)];
    const tc_body_before = db.telemetry.stage_executions[@backingInt(QueryStage.typecheck_body)];
    const sast_before = db.telemetry.stage_executions[@backingInt(QueryStage.verify_sast_mir)];

    // [1] Edit ONLY the `/|` docstring on `fn compute(…)` in `parser.cx`:
    const parser_doc_edited =
        \\/# Incremental Parser Module
        \\/#
        \\/# Exercises Barrier-1 Early Cutoff on `/|` edits and cross-file `ParseError` invalidation.
        \\
        \\use ./errors.ParseError;
        \\
        \\/| Updated docstring summary for `compute` with refined contract prose!
        \\/|
        \\/| : raw_val: Updated description of signed input candidate.
        \\/| = Doubled positive integer within `[2, 2_000]`.
        \\/| ! Empty: `raw_val` equaled zero.
        \\/| ! InvalidDigit: `raw_val` fell below zero.
        \\/| ! Overflow: `raw_val` exceeded `1_000`.
        \\pub fn compute(raw_val: i32): i32!ParseError {
        \\    if raw_val == 0_i32 {
        \\        return .Err(.Empty);
        \\    }
        \\    if raw_val < 0_i32 {
        \\        return .Err(.InvalidDigit);
        \\    }
        \\    if raw_val > 1_000_i32 {
        \\        return .Err(.Overflow);
        \\    }
        \\    return .Ok(raw_val *% 2_i32);
        \\}
    ++ "\n";
    _ = try db.setInput(fid_parser, parser_doc_edited, .low);

    const after_doc_sink = try db.projectFileDiagnostics(fid_parser);
    _ = try db.typecheckBody(compute_def);
    _ = try db.verifySastMir(compute_def);
    try std.testing.expectEqual(@as(u32, 0), after_doc_sink.error_count);
    try std.testing.expectEqual(@as(u32, 0), after_doc_sink.warning_count);

    // `parse_doc_ast` & `check_item_docs` re-ran, while `typecheck_body` & `verify_sast_mir` delta == `0`!
    try std.testing.expect(db.telemetry.stage_executions[@backingInt(QueryStage.parse_doc_ast)] > doc_ast_before);
    try std.testing.expect(db.telemetry.stage_executions[@backingInt(QueryStage.check_item_docs)] > doc_chk_before);
    try std.testing.expectEqual(
        @as(u64, 0),
        db.telemetry.stage_executions[@backingInt(QueryStage.typecheck_body)] - tc_body_before,
    );
    try std.testing.expectEqual(
        @as(u64, 0),
        db.telemetry.stage_executions[@backingInt(QueryStage.verify_sast_mir)] - sast_before,
    );

    // [2] Reordering variants in `errors.cx` invalidates `check_item_docs(parser.cx)` (`W0419`):
    const doc_chk_pre_err_edit = db.telemetry.stage_executions[@backingInt(QueryStage.check_item_docs)];
    const errors_reordered =
        \\/# Parser Error Catalog
        \\/#
        \\/# Reorders `Overflow` ahead of `Empty` to trigger `W0419` in `parser.cx`.
        \\
        \\/| Failure variants emitted by `parser.cx`.
        \\@derive(Copy, Equatable)
        \\pub enum ParseError {
        \\    /| Value overflowed target integer bounds.
        \\    Overflow,
        \\    /| Input slice was empty.
        \\    Empty,
        \\    /| Encountered non-digit byte.
        \\    InvalidDigit,
        \\}
    ++ "\n";
    _ = try db.setInput(fid_errors, errors_reordered, .low);
    const reordered_sink = try db.projectFileDiagnostics(fid_parser);
    try std.testing.expect(db.telemetry.stage_executions[@backingInt(QueryStage.check_item_docs)] > doc_chk_pre_err_edit);
    try std.testing.expect(hasDiagnosticCode(reordered_sink, .w0419_unsorted_doc_error_variants));

    // [3] Renaming `InvalidDigit` -> `MalformedRadixGlyph` in `errors.cx` invalidates `check_item_docs(parser.cx)` (`W0418`):
    const errors_renamed =
        \\/# Parser Error Catalog
        \\/#
        \\/# Renames `InvalidDigit` to verify cross-file `W0418` invalidation.
        \\
        \\/| Failure variants emitted by `parser.cx`.
        \\@derive(Copy, Equatable)
        \\pub enum ParseError {
        \\    /| Input slice was empty.
        \\    Empty,
        \\    /| Encountered non-digit byte.
        \\    MalformedRadixGlyph,
        \\    /| Value overflowed target integer bounds.
        \\    Overflow,
        \\}
    ++ "\n";
    _ = try db.setInput(fid_errors, errors_renamed, .low);
    const renamed_sink = try db.projectFileDiagnostics(fid_parser);
    try std.testing.expect(hasDiagnosticCode(renamed_sink, .w0418_unknown_doc_error_variant));
}

test "test_phase114c_dr33_four_tier_diff_backends_six_execution_modes_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const pkg_dir = try createScratchWorkspace(allocator, io, "dr33_six_modes");
    defer removeScratchWorkspace(allocator, io, pkg_dir);

    const manifest_toml =
        \\[package]
        \\name = "phase114c-dr33-parity"
        \\version = "0.1.0"
        \\edition = "2026"
    ++ "\n";
    const math_mod_src =
        \\/# Scaling Arithmetic and Error Primitives
        \\/#
        \\/# Provides checked scaling modes and bounded integer helpers for `DR-33` 4-tier parity tests.
        \\
        \\/| Failure conditions returned when scaling an input integer fails validation.
        \\@derive(Copy, Equatable)
        \\pub enum ScaleError {
        \\    /| Input factor was negative.
        \\    NegativeFactor,
        \\    /| Scaled product exceeded the caller ceiling.
        \\    LimitExceeded,
        \\}
        \\
        \\/| Overflow handling policy applied by [compute_scaled].
        \\@derive(Copy, Equatable)
        \\pub enum Mode {
        \\    /| Fails with [ScaleError.LimitExceeded] when the scaled product exceeds `ceiling`.
        \\    Strict,
        \\    /| Clamps the scaled product down to `ceiling`.
        \\    Clamp,
        \\}
        \\
        \\/| Default upper ceiling used across scaling steps.
        \\/|
        \\/| = Constant ceiling `100`.
        \\pub fn default_ceiling(): i32 => 100_i32;
        \\
        \\/| Multiplies `base` by `factor` under `mode` against `ceiling`.
        \\/|
        \\/| : base: Base integer operand.
        \\/| : factor: Non-negative multiplier applied to `base`.
        \\/| : ceiling: Maximum permitted result before clamping or failing.
        \\/| : mode: Overflow policy ([Mode.Strict] or [Mode.Clamp]).
        \\/| = Scaled integer bounded by `ceiling`.
        \\/| ! NegativeFactor: `factor` is less than `0`.
        \\/| ! LimitExceeded: Product exceeds `ceiling` while `mode` is [Mode.Strict].
        \\pub fn compute_scaled(base: i32, factor: i32, ceiling: i32, mode: Mode): i32!ScaleError {
        \\    if factor < 0_i32 {
        \\        return .Err(.NegativeFactor);
        \\    }
        \\    let product = base *% factor;
        \\    if product > ceiling {
        \\        if mode == .Clamp {
        \\            return .Ok(ceiling);
        \\        }
        \\        return .Err(.LimitExceeded);
        \\    }
        \\    return .Ok(product);
        \\}
    ++ "\n";
    const step_a_src =
        \\/# Unaliased Dual Module and Single-Symbol Import Step
        \\/#
        \\/# Exercises `use ./math_mod & .ScaleError;` (`DR-33` `ADR-33A` & `ADR-33B`).
        \\
        \\use ./math_mod & .ScaleError;
        \\
        \\/| Evaluates strict scaling using both `math_mod` and direct [ScaleError].
        \\/|
        \\/| : seed: Base integer scaled against [math_mod.default_ceiling].
        \\/| : factor: Multiplier forwarded to [math_mod.compute_scaled].
        \\/| = Strict scaled product bounded by [math_mod.default_ceiling].
        \\/| ! NegativeFactor: `factor` was negative.
        \\/| ! LimitExceeded: Product exceeded [math_mod.default_ceiling].
        \\pub fn run_step_a(seed: i32, factor: i32): i32!ScaleError {
        \\    return math_mod.compute_scaled(seed, factor, math_mod.default_ceiling(), .Strict);
        \\}
    ++ "\n";
    const step_b_src =
        \\/# Aliased Dual Module and Multi-Symbol Import Step
        \\/#
        \\/# Exercises `use ./math_mod as m & .{Mode, compute_scaled};` (`DR-33` `ADR-33A`).
        \\
        \\use ./math_mod as m & .{Mode, compute_scaled};
        \\
        \\/| Evaluates [compute_scaled] under `mode`, adding `+2` on `.Ok` and returning `.None` on error.
        \\/|
        \\/| : seed: Base integer operand.
        \\/| : factor: Multiplier tested against [m.default_ceiling].
        \\/| : mode: Policy forwarded to [compute_scaled].
        \\/| = Biased scaled integer when scaling succeeds.
        \\/| ? `factor` was negative or [Mode.Strict] overflowed [m.default_ceiling].
        \\pub fn run_step_b(seed: i32, factor: i32, mode: Mode): i32? {
        \\    return match compute_scaled(seed, factor, m.default_ceiling(), mode) {
        \\        .Ok(scaled_val) => .Some(scaled_val +% 2_i32),
        \\        .Err(_) => .None,
        \\    };
        \\}
    ++ "\n";
    const main_src =
        \\/# Phase 11.4c Multi-File DR-33 Import and Structured Docstring Parity Entrypoint
        \\/#
        \\/# Exercises unbraced `use ./math_mod.Mode.Clamp;` alongside sibling `DR-33` `& .` modules.
        \\
        \\use ./math_mod.Mode.Clamp;
        \\use ./step_a.run_step_a;
        \\use ./step_b.run_step_b;
        \\
        \\/| Aggregates strict, clamped, and fallible scaling checks across all execution backends.
        \\/|
        \\/| = Computed verification total (`142`).
        \\pub fn verify_all_imports(): i32 {
        \\    var total = 0_i32;
        \\    total +%= run_step_a(10_i32, 3_i32) catch 0_i32;
        \\    total +%= run_step_a(40_i32, 3_i32) catch 7_i32;
        \\    total +%= run_step_b(60_i32, 2_i32, Clamp) orelse 0_i32;
        \\    total +%= run_step_b(10_i32, -1_i32, Clamp) orelse 3_i32;
        \\    return total;
        \\}
        \\
        \\/| Entrypoint verifying identical `0` return code across all 4 backends in `--dev` and `--release`.
        \\/|
        \\/| = Exit status `0` on exact parity (`142`), or `1` on divergence.
        \\pub fn main(): i32 {
        \\    if verify_all_imports() != 142_i32 {
        \\        return 1_i32;
        \\    }
        \\    return 0_i32;
        \\}
    ++ "\n";

    try writeWorkspaceFile(allocator, io, pkg_dir, "corex.toml", manifest_toml);
    try writeWorkspaceFile(allocator, io, pkg_dir, "src/math_mod.cx", math_mod_src);
    try writeWorkspaceFile(allocator, io, pkg_dir, "src/step_a.cx", step_a_src);
    try writeWorkspaceFile(allocator, io, pkg_dir, "src/step_b.cx", step_b_src);
    try writeWorkspaceFile(allocator, io, pkg_dir, "src/main.cx", main_src);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{pkg_dir});
    defer allocator.free(toml_path);
    const src_dir_path = try std.fmt.allocPrint(allocator, "{s}/src", .{pkg_dir});
    defer allocator.free(src_dir_path);

    // [1] `corex fmt --check` must pass with 0 diffs across all 4 package files:
    var fmt_chk = try runCliInProcess(allocator, io, &.{ "--color=never", "fmt", "--check", src_dir_path });
    defer fmt_chk.deinit(allocator);
    if (fmt_chk.exit_code != 0) {
        std.debug.print("phase114c fmt --check failed:\n{s}\n{s}\n", .{ fmt_chk.stdout, fmt_chk.stderr });
    }
    try std.testing.expectEqual(@as(u8, 0), fmt_chk.exit_code);

    // [2] `corex check --sast-strict --deny-warnings` must pass with 0 errors and 0 warnings:
    var chk_res = try runCliInProcess(
        allocator,
        io,
        &.{ "--color=never", "check", "--sast-strict", "--deny-warnings", "--manifest-path", toml_path },
    );
    defer chk_res.deinit(allocator);
    if (chk_res.exit_code != 0) {
        std.debug.print("phase114c check stderr:\n{s}\n", .{chk_res.stderr});
    }
    try std.testing.expectEqual(@as(u8, 0), chk_res.exit_code);

    // [3] Direct `CompilerDb` + `runFourTierDiffOracleOnDb` 4-tier parity check:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        try db.setPackageSourceRoot(.root, "D:/p114c_oracle/src");

        const fid_math = try vfs_map.setOverlay("D:/p114c_oracle/src/math_mod.cx", math_mod_src, .root);
        const fid_a = try vfs_map.setOverlay("D:/p114c_oracle/src/step_a.cx", step_a_src, .root);
        const fid_b = try vfs_map.setOverlay("D:/p114c_oracle/src/step_b.cx", step_b_src, .root);
        const fid_main = try vfs_map.setOverlay("D:/p114c_oracle/src/main.cx", main_src, .root);
        const files_list = [_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_math, .path = "D:/p114c_oracle/src/math_mod.cx", .src = math_mod_src },
            .{ .fid = fid_a, .path = "D:/p114c_oracle/src/step_a.cx", .src = step_a_src },
            .{ .fid = fid_b, .path = "D:/p114c_oracle/src/step_b.cx", .src = step_b_src },
            .{ .fid = fid_main, .path = "D:/p114c_oracle/src/main.cx", .src = main_src },
        };
        for (files_list) |entry| {
            try db.setFilePackageId(entry.fid, .root);
            try db.setFilePath(entry.fid, entry.path);
            _ = try db.setInput(entry.fid, entry.src, .low);
        }
        try db.discoverAndMountReachableUseGraph(&.{ fid_main, fid_a, fid_b, fid_math }, .{ .vfs_map = &vfs_map });

        var oracle_sink = DiagnosticSink.init(allocator);
        defer oracle_sink.deinit();
        var report = try corex.runFourTierDiffOracleOnDb(allocator, &db, fid_main, .{
            .io = io,
            .vfs_source_map = &vfs_map,
            .diagnostic_sink = &oracle_sink,
        });
        defer report.deinit(allocator);
        if (!report.is_all_matching) {
            std.debug.print("{s}\n", .{report.rendered_diff_table});
        }
        try std.testing.expect(report.is_all_matching);
        try std.testing.expect(!report.outcomes[0].has_trapped);
        try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);
    }

    // [4] All 6 execution modes via CLI (`run --diff-backends` [4 tiers], `run --release --ofmt=c`, `run --dev --ofmt=llvm`):
    const cli_modes = [_][]const []const u8{
        &.{ "--color=never", "run", "--diff-backends", "--manifest-path", toml_path },
        &.{ "--color=never", "run", "--release", "--ofmt=c", "--manifest-path", toml_path },
        &.{ "--color=never", "run", "--dev", "--ofmt=llvm", "--manifest-path", toml_path },
    };
    for (cli_modes) |cli_argv| {
        var run_res = try runCliInProcess(allocator, io, cli_argv);
        defer run_res.deinit(allocator);
        if (run_res.exit_code != 0) {
            std.debug.print("CLI mode failed ({s}):\n{s}\n", .{ cli_argv[2], run_res.stderr });
        }
        try std.testing.expectEqual(@as(u8, 0), run_res.exit_code);
    }
}

// ------------ Deterministic Structure-Aware Fuzzer ------------

test "test_phase114c_deterministic_prng_2000_doc_ast_fmt_and_dr33_use_fuzz" {
    const allocator = std.testing.allocator;
    var prng = std.Random.DefaultPrng.init(0xC0DE_C0DE_114C_2027);
    const rng = prng.random();

    var trial_i: usize = 0;
    while (trial_i < FUZZ_TRIAL_COUNT) : (trial_i += 1) {
        const fuzzed_src = try generateFuzzedDocAndUseSource(allocator, rng, trial_i);
        defer allocator.free(fuzzed_src);

        const fid_raw = FileId.fromInt(@intCast(10_000 + trial_i));

        // [1] Zero-copy `DocAst` sub-scan + exact $\Phi_B(\Phi_B^{-1}(b)) == b$ round-trip on every in-content byte:
        var raw_bundle = try buildStandaloneDocBundle(allocator, fid_raw, fuzzed_src);
        defer raw_bundle.deinit();
        try std.testing.expect(!raw_bundle.parse_sink.hasErrors());
        try assertDocAstByteBijection(&raw_bundle.parsed_docs, fuzzed_src.len);

        // [2] Strict `fmt(fmt(src)) == fmt(src)` Pass-1 idempotency across 100% of `2,048` trials:
        var fmt_one = try corex.formatSource(allocator, fuzzed_src, fid_raw);
        defer fmt_one.deinit(allocator);
        try std.testing.expect(!fmt_one.has_syntax_errors);

        var fmt_two = try corex.formatSource(allocator, fmt_one.formatted_text, fid_raw);
        defer fmt_two.deinit(allocator);
        try std.testing.expect(!fmt_two.has_syntax_errors);
        if (!std.mem.eql(u8, fmt_one.formatted_text, fmt_two.formatted_text)) {
            std.debug.print(
                "Fuzz trial {d} violated Pass-1 fmt idempotency!\n--- PASS 1 ---\n{s}\n--- PASS 2 ---\n{s}\n",
                .{ trial_i, fmt_one.formatted_text, fmt_two.formatted_text },
            );
            return error.TestExpectedEqual;
        }

        // [3] Verify formatted output also preserves exact $\Phi_B / \Phi_B^{-1}$ bijection:
        var fmt_bundle = try buildStandaloneDocBundle(allocator, fid_raw, fmt_one.formatted_text);
        defer fmt_bundle.deinit();
        try std.testing.expect(!fmt_bundle.parse_sink.hasErrors());
        try assertDocAstByteBijection(&fmt_bundle.parsed_docs, fmt_one.formatted_text.len);
    }
}

// --------- Post-Phase Verification Regressions (1-6) ----------

test "test_phase114c_post_phase_use_sort_parser_fmt_w0202_and_upgrader_regressions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [Fix 1] Tier-1 `use` sort orders named external packages strictly before quoted `"url@ver"` specifiers:
    {
        const tier1_unsorted =
            \\use "github.com/acme/alpha@v1.0.0" as alpha_url;
            \\use zstd/stream.Decoder;
            \\use "github.com/acme/zeta@v2.0.0" as zeta_url & .Client;
            \\use serde_json/tape.Tape;
            \\
            \\pub fn anchor(): i32 => 0_i32;
        ++ "\n";
        var fmt_one = try corex.formatSource(allocator, tier1_unsorted, FileId.fromInt(401));
        defer fmt_one.deinit(allocator);
        try std.testing.expect(!fmt_one.has_syntax_errors);

        const p_serde = std.mem.indexOf(u8, fmt_one.formatted_text, "use serde_json/tape.Tape;\n").?;
        const p_zstd = std.mem.indexOf(u8, fmt_one.formatted_text, "use zstd/stream.Decoder;\n").?;
        const p_alpha = std.mem.indexOf(u8, fmt_one.formatted_text, "use \"github.com/acme/alpha@v1.0.0\" as alpha_url;\n").?;
        const p_zeta = std.mem.indexOf(u8, fmt_one.formatted_text, "use \"github.com/acme/zeta@v2.0.0\" as zeta_url & .Client;\n").?;
        try std.testing.expect(p_serde < p_zstd);
        try std.testing.expect(p_zstd < p_alpha);
        try std.testing.expect(p_alpha < p_zeta);

        var fmt_two = try corex.formatSource(allocator, fmt_one.formatted_text, FileId.fromInt(402));
        defer fmt_two.deinit(allocator);
        try std.testing.expect(!fmt_two.is_changed);
    }

    // [Fix 2] Identity `as <prim_type>` (`use ./str as str;`), `parseUseNestedVariantItem` validation,
    //         `use pkg.{self};` recovery without invalid `use pkg;`, and `use pkg & .Foo;` vs `async` `E0252`:
    {
        // (2a) `use ./str as str;` and `pub use ./str as str & .{FmtArgs, String};` parse cleanly and strip in 1 pass:
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        try db.setPackageSourceRoot(.root, "D:/p114c_prim_alias/src");

        const str_mod_src =
            \\/# String Primitives Facade
            \\/#
            \\/# Exports `StrCursor`, `StrSlice`, and `trim_ascii` for identity `as str` verification.
            \\
            \\/| Byte cursor record.
            \\@derive(Copy)
            \\pub struct StrCursor {
            \\    /| Current byte index.
            \\    pub count: u32,
            \\}
            \\
            \\/| Borrowed slice descriptor record.
            \\@derive(Copy)
            \\pub struct StrSlice {
            \\    /| Byte length.
            \\    pub byte_len: u32,
            \\}
            \\
            \\/| Returns trimmed byte count.
            \\pub fn trim_ascii(len: u32): u32 => len;
        ++ "\n";
        const facade_src =
            \\/# String Re-Export Facade
            \\/#
            \\/# Exercises redundant `as str` module alias removal via `W0202` and `corex fmt`.
            \\
            \\pub use ./str as str & .{StrCursor, StrSlice};
            \\
            \\/| Combines [./str.trim_ascii] input length from [StrSlice] and [StrCursor].
            \\pub fn check_str(val: StrSlice, cur: StrCursor): u32 => val.byte_len +% cur.count;
        ++ "\n";

        var fmt_str = try corex.formatSource(allocator, facade_src, FileId.fromInt(403));
        defer fmt_str.deinit(allocator);
        try std.testing.expect(!fmt_str.has_syntax_errors);
        try std.testing.expect(std.mem.indexOf(u8, fmt_str.formatted_text, "pub use ./str & .{StrCursor, StrSlice};\n") != null);

        const fid_str = try vfs_map.setOverlay("D:/p114c_prim_alias/src/str.cx", str_mod_src, .root);
        const fid_facade = try vfs_map.setOverlay("D:/p114c_prim_alias/src/lib.cx", facade_src, .root);
        try db.setFilePackageId(fid_str, .root);
        try db.setFilePath(fid_str, "D:/p114c_prim_alias/src/str.cx");
        _ = try db.setInput(fid_str, str_mod_src, .low);

        try db.setFilePackageId(fid_facade, .root);
        try db.setFilePath(fid_facade, "D:/p114c_prim_alias/src/lib.cx");
        _ = try db.setInput(fid_facade, facade_src, .low);
        try db.registerPackageRootFile(.root, fid_facade);
        try db.discoverAndMountReachableUseGraph(&.{ fid_facade, fid_str }, .{ .vfs_map = &vfs_map });
        try db.setExplicitLintTargetFiles(&.{fid_facade});

        const pre_sink = try db.projectFileDiagnostics(fid_facade);
        try std.testing.expectEqual(@as(u32, 0), pre_sink.error_count);
        try std.testing.expectEqual(@as(usize, 1), countDiagnosticCode(pre_sink, .w0202_non_idiomatic_construct));

        const fixed_str = try applySinkFixesOnePass(allocator, facade_src, fid_facade, pre_sink, &db.interner);
        defer allocator.free(fixed_str.patched_source);
        try std.testing.expectEqual(@as(u32, 1), fixed_str.applied_count);
        try std.testing.expect(std.mem.indexOf(u8, fixed_str.patched_source, "pub use ./str & .{StrCursor, StrSlice};\n") != null);

        _ = try db.setInput(fid_facade, fixed_str.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid_facade);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);

        // Retired `use ./str as str.{String};` still emits `E0253` + 1-pass fix to `use ./str & .String;`:
        const retired_str_dot = "use ./str as str.{String};\npub fn anchor(): i32 => 0_i32;\n";
        var retired_str_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(404), retired_str_dot);
        defer retired_str_bundle.deinit();
        try std.testing.expect(hasDiagnosticCode(&retired_str_bundle.parse_sink, .e0253_retired_use_tree_self_item));
        const retired_str_fix = try applySinkFixesOnePass(
            allocator,
            retired_str_dot,
            FileId.fromInt(404),
            &retired_str_bundle.parse_sink,
            &retired_str_bundle.interner,
        );
        defer allocator.free(retired_str_fix.patched_source);
        try std.testing.expect(std.mem.indexOf(u8, retired_str_fix.patched_source, "use ./str & .String;\n") != null);

        // `use cx/async as async;` remains rejected with `E0252`:
        var async_bad_alias = try buildStandaloneDocBundle(
            allocator,
            FileId.fromInt(405),
            "use cx/async as async;\npub fn anchor(): i32 => 0_i32;\n",
        );
        defer async_bad_alias.deinit();
        try std.testing.expect(hasDiagnosticCode(&async_bad_alias.parse_sink, .e0252_invalid_use_placement_or_alias));

        // (2b) `parseUseNestedVariantItem` rejects lowercase `.ident` variants and `as _` on variants with `E0252`:
        for ([_][]const u8{
            "use cx/http.StatusCode.ok;\npub fn anchor(): i32 => 0_i32;\n",
            "use cx/http.StatusCode.{Ok, bad_lower};\npub fn anchor(): i32 => 0_i32;\n",
            "use cx/http.StatusCode.Ok as _;\npub fn anchor(): i32 => 0_i32;\n",
            "use cx/http.StatusCode.{Ok as _};\npub fn anchor(): i32 => 0_i32;\n",
        }, 0..) |bad_var_src, case_i| {
            var var_bundle = try buildStandaloneDocBundle(
                allocator,
                FileId.fromInt(@intCast(410 + case_i)),
                bad_var_src,
            );
            defer var_bundle.deinit();
            try std.testing.expect(hasDiagnosticCode(&var_bundle.parse_sink, .e0252_invalid_use_placement_or_alias));
        }

        // Malformed `PascalCase` variant `Bad_Var` triggers `W0201` casing warning:
        try checkSingleRootSource(
            allocator,
            "src/w0201_variant_case.cx",
            \\/# Variant Casing Warning Check
            \\/#
            \\/# Verifies `Bad_Var` in `use` variant projection emits `W0201` (`E0403` allowed on unresolved module).
            \\
            \\use cx/http.StatusCode.Bad_Var;
            \\
            \\/| Placeholder function.
            \\pub fn anchor(): i32 => 0_i32;
        ++ "\n",
            &.{.w0201_non_canonical_identifier_case},
            &.{},
        );

        // (2c) `use pkg.{self};` emits `E0253` WITHOUT suggesting invalid `use pkg;`,
        //      and `use pkg & .Foo;` distinguishes root `pkg` from `async` in `E0252`:
        var pkg_self_bundle = try buildStandaloneDocBundle(
            allocator,
            FileId.fromInt(420),
            "use pkg.{self};\npub fn anchor(): i32 => 0_i32;\n",
        );
        defer pkg_self_bundle.deinit();
        try std.testing.expect(hasDiagnosticCode(&pkg_self_bundle.parse_sink, .e0253_retired_use_tree_self_item));
        for (pkg_self_bundle.parse_sink.asSlice()) |diag_item| {
            if (diag_item.code == .e0253_retired_use_tree_self_item) {
                try std.testing.expectEqual(@as(usize, 0), diag_item.suggestions.len);
            }
        }

        var pkg_amp_bundle = try buildStandaloneDocBundle(
            allocator,
            FileId.fromInt(421),
            "use pkg & .Foo;\npub fn anchor(): i32 => 0_i32;\n",
        );
        defer pkg_amp_bundle.deinit();
        try std.testing.expect(hasDiagnosticCode(&pkg_amp_bundle.parse_sink, .e0252_invalid_use_placement_or_alias));
        var saw_pkg_msg = false;
        for (pkg_amp_bundle.parse_sink.asSlice()) |diag_item| {
            if (diag_item.code == .e0252_invalid_use_placement_or_alias) {
                try std.testing.expect(std.mem.indexOf(u8, diag_item.message, "async") == null);
                if (std.mem.indexOf(u8, diag_item.message, "`pkg`") != null) saw_pkg_msg = true;
            }
        }
        try std.testing.expect(saw_pkg_msg);
    }

    // [Fix 3] `corex fmt` strips leading `.` when merging `SeekMode.{.Start}` + `SeekMode.End` (Path A & Path B)
    //         and wraps `> 100`-column `& .` dual imports within `<= 100` cols in both Path A and Path B:
    {
        const merge_variants_src =
            \\use ./io.SeekMode.{.Start};
            \\use ./io.SeekMode.End;
            \\
            \\// Path-B comment firewall preserving comments while stripping leading variant dots:
            \\use ./other.SeekMode.{.Start, End};
            \\
            \\pub fn anchor(): i32 => 0_i32;
        ++ "\n";
        var fmt_merged = try corex.formatSource(allocator, merge_variants_src, FileId.fromInt(430));
        defer fmt_merged.deinit(allocator);
        try std.testing.expect(!fmt_merged.has_syntax_errors);
        try std.testing.expect(std.mem.indexOf(u8, fmt_merged.formatted_text, "use ./io.SeekMode.{End, Start};\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, fmt_merged.formatted_text, "use ./other.SeekMode.{End, Start};\n") != null);

        const overlong_dual_src =
            \\use "github.com/very-long-organization-name/extremely-long-package-repo@v1.2.3/sub" as long_pkg_a & .StatusCode.{Ok, NotFound};
            \\use "github.com/very-long-organization-name/extremely-long-package-repo@v1.2.3/two" as long_pkg_b & .{AlphaItem, BetaItem};
            \\// Commented Path-B > 100-col 1-symbol and 2-variant dual imports:
            \\use "github.com/very-long-organization-name/extremely-long-package-repo@v1.2.3/three" as long_pkg_c & .VeryLongClientSymbol;
            \\// Second Path-B firewall:
            \\use "github.com/very-long-organization-name/extremely-long-package-repo@v1.2.3/four" as long_pkg_d & .StatusCode.{Ok, NotFound};
            \\
            \\pub fn anchor(): i32 => 0_i32;
        ++ "\n";
        var fmt_overlong_p1 = try corex.formatSource(allocator, overlong_dual_src, FileId.fromInt(431));
        defer fmt_overlong_p1.deinit(allocator);
        try std.testing.expect(!fmt_overlong_p1.has_syntax_errors);

        var line_it = std.mem.splitScalar(u8, fmt_overlong_p1.formatted_text, '\n');
        while (line_it.next()) |out_line| {
            if (doc_ast.countUtf8CodepointsLossy(out_line) > 100) {
                std.debug.print("Over-100-col formatted use line ({d}): {s}\n", .{ out_line.len, out_line });
                return error.TestExpectedEqual;
            }
        }

        var fmt_overlong_p2 = try corex.formatSource(allocator, fmt_overlong_p1.formatted_text, FileId.fromInt(432));
        defer fmt_overlong_p2.deinit(allocator);
        try std.testing.expect(!fmt_overlong_p2.is_changed);
        try std.testing.expectEqualStrings(fmt_overlong_p1.formatted_text, fmt_overlong_p2.formatted_text);
    }

    // [Fix 6] `upgrade_rules` (`49` rules, updated `UR-30-03` summary) & `upgrade_engine` (`{self, StatusCode.Ok}` and `cx/async.{self, spawn}`):
    {
        try std.testing.expectEqual(@as(usize, 49), corex.upgrade_rules.UPGRADE_RULE_COUNT);
        const ur3003_desc = corex.upgrade_rules.UpgradeRuleId.ur_30_03_use_self_alias_and_flat_trees.asDescriptor();
        try std.testing.expect(std.mem.indexOf(u8, ur3003_desc.summary, "'[as <alias>] & .{A, B}'") != null);

        const legacy_use_src =
            \\/# Legacy Use Brace Tree Upgrade Test
            \\/#
            \\/# Exercises `{self, StatusCode.Ok}`, `{self, StatusCode.{.Ok, .NotFound}}`, and `cx/async.{self, spawn}`.
            \\
            \\use cx/http.{self, StatusCode.Ok};
            \\use ./net.{self, StatusCode.{.Ok, .NotFound}};
            \\use cx/async.{self, spawn};
            \\
            \\/| Entrypoint placeholder.
            \\pub fn anchor(): i32 => 0_i32;
        ++ "\n";
        var up_p1 = try corex.upgrade_engine.upgradeSource(allocator, legacy_use_src, FileId.fromInt(440), .{});
        defer up_p1.deinit(allocator);
        try std.testing.expect(up_p1.is_changed);
        try std.testing.expect(!up_p1.is_rolled_back);
        try std.testing.expect(std.mem.indexOf(u8, up_p1.upgraded_source, "use cx/http & .StatusCode.Ok;\n") != null);
        try std.testing.expect(
            std.mem.indexOf(u8, up_p1.upgraded_source, "use ./net & .StatusCode.{NotFound, Ok};\n") != null,
        );
        try std.testing.expect(
            std.mem.indexOf(u8, up_p1.upgraded_source, "use cx/async as async_mod & .spawn;\n") != null,
        );

        var up_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(441), up_p1.upgraded_source);
        defer up_bundle.deinit();
        try std.testing.expect(!up_bundle.parse_sink.hasErrors());

        var up_p2 = try corex.upgrade_engine.upgradeSource(allocator, up_p1.upgraded_source, FileId.fromInt(442), .{});
        defer up_p2.deinit(allocator);
        try std.testing.expect(!up_p2.is_changed);
    }
}

test "test_phase114c_post_phase_lint_filter_160_line_doc_and_doc_ast_edge_cases" {
    const allocator = std.testing.allocator;

    // [Fix 4] `>= 129`-line (`160`-line) `/|` blocks preserve laminar Scope-3 `@allow(W0215)` and `@expect(W0215)`:
    {
        var long_doc_builder: std.ArrayListUnmanaged(u8) = .empty;
        defer long_doc_builder.deinit(allocator);
        try long_doc_builder.appendSlice(
            allocator,
            "/# Large DocBlock Laminar Suppression Check\n/#\n/# Exercises 160-line `/|` blocks.\n\n",
        );

        // First 160-line block with trailing space on line 0 (`W0215` trigger) suppressed by `@allow(W0215)`:
        try long_doc_builder.appendSlice(allocator, "/| Non-canonical trailing space on line zero.   \n");
        var line_i: usize = 1;
        while (line_i < 160) : (line_i += 1) {
            try long_doc_builder.print(allocator, "/| Prose line {d} inside 160-line attached docstring.\n", .{line_i});
        }
        try long_doc_builder.appendSlice(
            allocator,
            "@allow(W0215) // Testing >= 129-line Scope-3 suppression coverage.\npub fn allowed_large_doc(seed: i32): i32 => seed;\n\n",
        );

        // Second 160-line block with out-of-order entry on line 0 fulfilled by `@expect(non-canonical-doc-order, …)`:
        try long_doc_builder.appendSlice(allocator, "/| : seed: Out-of-order entry on line zero above prose.\n");
        line_i = 1;
        while (line_i < 160) : (line_i += 1) {
            try long_doc_builder.print(allocator, "/| Prose line {d} below entry in 160-line docstring.\n", .{line_i});
        }
        try long_doc_builder.appendSlice(
            allocator,
            "@expect(non-canonical-doc-order, reason=\"verifying O(1) 160-line DocBlock @expect range\")\n" ++
                "pub fn expected_large_doc(seed: i32): i32 => seed;\n",
        );

        try checkSingleRootSource(
            allocator,
            "src/large_160_line_doc_suppression.cx",
            long_doc_builder.items,
            &.{},
            &.{ .w0215_non_canonical_doc_order, .w0002_unused_suppression },
        );
    }

    // [Fix 5a] `[Self.Item: Copy, T]` inline associated-type bound does NOT pollute `extractCstDocSignatureOrder`:
    {
        const assoc_bound_src =
            \\/| Processes elements of type `T`.
            \\/|
            \\/| : T: Target output element type.
            \\pub trait CollectInto {
            \\    /| Associated item type.
            \\    type Item;
            \\
            \\    /| Collects items alongside `T`.
            \\    /|
            \\    /| : T: Extra payload parameter.
            \\    /| : count: Element limit.
            \\    fn collect_with[Self.Item: Copy, T](&self, count: usize);
            \\}
        ++ "\n";
        var assoc_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(450), assoc_bound_src);
        defer assoc_bundle.deinit();
        try std.testing.expect(!assoc_bundle.parse_sink.hasErrors());

        var found_collect_block = false;
        for (assoc_bundle.parsed_docs.blocks.items) |blk_item| {
            if (blk_item.attached_cst.isNone()) continue;
            if (assoc_bundle.cst_arena.getNode(blk_item.attached_cst).kind == .trait_member and blk_item.entry_count == 2) {
                var sig_order = try doc_ast.extractCstDocSignatureOrder(
                    allocator,
                    assoc_bound_src,
                    &assoc_bundle.token_buffer,
                    &assoc_bundle.cst_arena,
                    blk_item.attached_cst,
                );
                defer sig_order.deinit(allocator);
                try std.testing.expectEqual(@as(usize, 1), sig_order.genericParams().len);
                try std.testing.expectEqualStrings("T", sig_order.genericParams()[0]);
                try std.testing.expectEqual(@as(usize, 1), sig_order.valueParams().len);
                try std.testing.expectEqualStrings("count", sig_order.valueParams()[0]);
                found_collect_block = true;
            }
        }
        try std.testing.expect(found_collect_block);
    }

    // [Fix 5b] `[text](https://…/[Foo])`, `[text][Ref]`, and CommonMark `[RFC9110]: url` link reference definitions:
    {
        const md_links_src =
            \\/# Markdown Link Disambiguation
            \\/#
            \\/# Verifies URL destinations, `[text][ref]`, and `[ref]: url` definitions emit zero false `W0421`.
            \\
            \\/| Valid in-scope struct.
            \\@derive(Copy)
            \\pub struct RealTarget {
            \\    /| Value field.
            \\    pub code: u32,
            \\}
            \\
            \\/| Follows [RFC9110] and [spec](https://example.com/api/[NotASymbol]) plus [guide][GuideRef] using [RealTarget].
            \\/|
            \\/| [RFC9110]: https://www.rfc-editor.org/rfc/rfc9110/[IgnoredInDef]
            \\/| [GuideRef]: https://example.com/guide
            \\pub fn parse_http(target: RealTarget): u32 => target.code;
        ++ "\n";
        var link_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(451), md_links_src);
        defer link_bundle.deinit();
        try std.testing.expectEqual(@as(usize, 1), link_bundle.parsed_docs.links.items.len);
        try std.testing.expectEqualStrings("RealTarget", link_bundle.parsed_docs.links.items[0].targetSlice(md_links_src));

        try checkSingleRootSource(
            allocator,
            "src/md_links_clean.cx",
            md_links_src,
            &.{},
            &.{.w0421_broken_doc_link},
        );
    }

    // [Fix 5c] Unparenthesized `: <ident> = <default_expr>:` (`W0214` 1-pass fix) & JSDoc `@param {T} [x=10] - desc`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        const fid = FileId.fromInt(452);
        try db.setFilePackageId(fid, .root);
        try db.setFilePath(fid, "src/unparen_default_and_jsdoc_opt.cx");
        const default_doc_src =
            \\/# Unparenthesized Default and JSDoc Optional Param Check
            \\/#
            \\/# Verifies `: x = default:` and `@param {u32} [step=10] - …` canonicalize in 1 pass.
            \\
            \\/| Formats delimited sequence.
            \\/|
            \\/| : limit = 100: Upper element bound.
            \\/| : sep = ":": Delimiter string containing colon.
            \\/| @param {u32} [step=10] - Stride between items.
            \\/| => Encoded length.
            \\pub fn format_seq(limit: u32, sep: str, step: u32): u32 {
            \\    _ = sep;
            \\    return limit +% step;
            \\}
        ++ "\n";
        _ = try db.setInput(fid, default_doc_src, .low);
        try db.setExplicitLintTargetFiles(&.{fid});

        const pre_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0214_redundant_doc_type));
        try std.testing.expect(hasDiagnosticCode(pre_sink, .w0215_non_canonical_doc_order));
        try std.testing.expect(!hasDiagnosticCode(pre_sink, .w0421_broken_doc_link));

        const patch_one = try applySinkFixesOnePass(allocator, default_doc_src, fid, pre_sink, &db.interner);
        defer allocator.free(patch_one.patched_source);
        try std.testing.expectEqual(@as(u32, 0), patch_one.skipped_conflict_count);
        try std.testing.expect(std.mem.indexOf(u8, patch_one.patched_source, "/| : limit: Upper element bound.\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, patch_one.patched_source, "/| : sep: Delimiter string containing colon.\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, patch_one.patched_source, "/| : step: Stride between items.\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, patch_one.patched_source, "/| = Encoded length.\n") != null);

        _ = try db.setInput(fid, patch_one.patched_source, .low);
        const post_sink = try db.projectFileDiagnostics(fid);
        try std.testing.expectEqual(@as(u32, 0), post_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), post_sink.warning_count);
    }

    // [Fix 5d] Unclosed trailing prose code fence auto-closes before hoisted structured entries (Pass-1 idempotent),
    //          tightened `isVerbatimStructuredContinuation`, `nextAtomicDocWord` (`[0, buf.len())` & double backticks),
    //          zero-width `LinkPatchOverlay` safety, and trailing-space blank `"/| \n"` detection:
    {
        const unclosed_fence_src =
            \\/| : ptr: Non-null word pointer.
            \\/| unsafe: Caller must uphold alignment invariants.
            \\/| Example with unclosed fence hoisted above structured entries:
            \\/| ```cx
            \\/| let sample = 42_u32;
            \\pub unsafe fn read_ptr(ptr: *u32): u32 => ptr.*;
        ++ "\n";
        var fence_p1 = try corex.formatSource(allocator, unclosed_fence_src, FileId.fromInt(453));
        defer fence_p1.deinit(allocator);
        try std.testing.expect(!fence_p1.has_syntax_errors);
        try std.testing.expect(std.mem.indexOf(u8, fence_p1.formatted_text, "/| let sample = 42_u32;\n/| ```\n/|\n/| : ptr:") != null);

        var fence_p2 = try corex.formatSource(allocator, fence_p1.formatted_text, FileId.fromInt(454));
        defer fence_p2.deinit(allocator);
        try std.testing.expect(!fence_p2.is_changed);
        try std.testing.expectEqualStrings(fence_p1.formatted_text, fence_p2.formatted_text);

        var post_fence_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(455), fence_p1.formatted_text);
        defer post_fence_bundle.deinit();
        try std.testing.expectEqual(@as(u16, 2), post_fence_bundle.parsed_docs.blocks.items[0].entry_count);

        // Mid-sentence `#123`, `|x| x + 1`, `> 0`, and `[0, buf.len())` reflow cleanly while `# Heading` & `| A | B |` stay verbatim:
        const cont_and_atomic_src =
            \\/| Evaluates window bounds.
            \\/|
            \\/| : count: Must satisfy `count`
            \\/|     > 0 for issue
            \\/|     #123 with closure
            \\/|     |x| x + 1 across `[0, count)` and [0, buf.len()) plus [``a`b``] tail:
            \\/|     - First bullet item
            \\/|     | Col | Meaning |
            \\/|     ### Notes
            \\pub fn eval_window(count: u32): u32 => count;
        ++ "\n";
        var cont_p1 = try corex.formatSource(allocator, cont_and_atomic_src, FileId.fromInt(456));
        defer cont_p1.deinit(allocator);
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                cont_p1.formatted_text,
                "/| : count: Must satisfy `count` > 0 for issue #123 with closure |x| x + 1",
            ) != null,
        );
        try std.testing.expect(std.mem.indexOf(u8, cont_p1.formatted_text, "\n/|   - First bullet item\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, cont_p1.formatted_text, "\n/|   | Col | Meaning |\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, cont_p1.formatted_text, "\n/|   ### Notes\n") != null);

        var cont_p2 = try corex.formatSource(allocator, cont_p1.formatted_text, FileId.fromInt(457));
        defer cont_p2.deinit(allocator);
        try std.testing.expect(!cont_p2.is_changed);

        // Zero-width `LinkPatchOverlay` (`start_byte == end_byte`) must never drop source bytes:
        var ov_bundle = try buildStandaloneDocBundle(
            allocator,
            FileId.fromInt(458),
            "/| Preserves exact characters.\npub fn keep_chars(): i32 => 1_i32;\n",
        );
        defer ov_bundle.deinit();
        const blk0_line0 = ov_bundle.parsed_docs.lines.items[0];
        const zero_ov = [_]doc_ast.LinkPatchOverlay{.{
            .start_byte = blk0_line0.contentStartByte(),
            .end_byte = blk0_line0.contentStartByte(),
            .replacement = "IGNORED",
        }};
        const ov_norm = try doc_ast.formatNormalizedDocBlock(
            allocator,
            "/| Preserves exact characters.\npub fn keep_chars(): i32 => 1_i32;\n",
            &ov_bundle.token_buffer,
            &ov_bundle.cst_arena,
            &ov_bundle.parsed_docs,
            DocBlockId.fromInt(0),
            .{ .link_overlays = &zero_ov },
        );
        defer allocator.free(ov_norm);
        try std.testing.expectEqualStrings("/| Preserves exact characters.", ov_norm);

        // Trailing-space blank `"/| \n"` sets `has_non_canonical_order == true` and triggers `W0215`:
        const trailing_sp_blank_src =
            "/# Blank Doc Line Space Check\n/#\n/# Verifies `/| ` blank line triggers `W0215`.\n\n" ++
            "/| Summary line.\n/| \n/| Details paragraph.\npub fn trailing_blank_space(): i32 => 1_i32;\n";
        var blank_sp_bundle = try buildStandaloneDocBundle(allocator, FileId.fromInt(459), trailing_sp_blank_src);
        defer blank_sp_bundle.deinit();
        try std.testing.expect(blank_sp_bundle.parsed_docs.blocks.items[1].flags.has_non_canonical_order);

        try checkSingleRootSource(
            allocator,
            "src/trailing_space_blank_doc.cx",
            trailing_sp_blank_src,
            &.{.w0215_non_canonical_doc_order},
            &.{},
        );
    }
}
