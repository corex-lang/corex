//! CoreX Hybrid Steerable Wadler-Lindig Formatter & 8-Byte `DocArena` (`stage0/src/fmt_engine.zig`)
//!
//! Implements the deterministic, comment-preserving source formatter (`corex fmt`) and autofix pass
//! (`corex fmt --fix`) specified in `DR-03` Section 7, `DR-14` Section 1, `DR-22` Section 3.4,
//! `DR-23` Section 2.3, `DR-24` Section 4.1, `DR-27` (`ADR-27C`), `DR-29` (`ADR-29C`), `DR-33`, and `DR-34`.
//! Lowers the lossless Concrete Syntax Tree (`LosslessCstArena`) and `TokenBuffer` into a flat array
//! of 8-byte `DocInst` document algebra instructions with $O(1)$ open-group `flat_width` backpatching.
//!
//! - **8-Byte `DocInst` & $O(1)$ Group Backpatching:** Packs every document algebra instruction into
//!   an `extern struct` of exactly 8 bytes (`DocOp` + `mode_or_delta` + `flat_width` + `payload`).
//!   `DocArena.endGroup()` backpatches `flat_width` in $O(1)$ time without recursive tree walks.
//! - **100% Comment Preservation & `line_suffix` Queue:** Pre-classifies inter-token trivia into
//!   leading `//`, `/|`, and `/#` comments and same-line trailing comments (`line_suffix`), handles
//!   dangling comments in empty `{}` / `()` / `[]` containers, and flushes all unconsumed comments
//!   up through `.eof`.
//! - **Steerable, `DR-24`, `ADR-27C`, `DR-33` & `DR-34` Canonical Formatting:** Respects user trailing
//!   commas (`force_break` vs `auto_fit`), formats literal arrays with `> 8` elements in Unicode
//!   display-width `columnar_grid`, rewrites `Option[T]` to `T?` and `Result[T, E]` to `T!E`, strips
//!   redundant `: unit`, normalizes `/|` item docstrings via `DocAst` (`Summary` -> `Details` -> `: T:`
//!   -> `: param:` -> `=` -> `!` -> `?` -> `unsafe:`, `<= 150`-col `+2`-space hanging indents), merges
//!   `DR-33` `& .` imports, formats compact `key=val` / `key=` on calls and `@attribute`s, coalesces
//!   `/, *,` zone barriers, sorts `@attribute` runs into 4 canonical tiers with `<= 100`-column
//!   horizontal packing, normalizes `42_u64` suffixes and `extern "C"`, dedents/re-indents
//!   `"<newline> … "` multiline strings, formats `{Expr[=][:Spec]}` holes in `f"…"`, formats
//!   `if cond => a else b`, and honors `// corex fmt: off`.

const std = @import("std");
const mem_foundation = @import("mem_foundation.zig");
const vfs_sourcemap = @import("vfs_sourcemap.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const lexer = @import("lexer.zig");
const parser = @import("parser.zig");
const diagnostic = @import("diag/diagnostic.zig");
const doc_ast_mod = @import("doc_ast.zig");

const FileId = mem_foundation.FileId;
const StringInterner = mem_foundation.StringInterner;
const LineIndex = vfs_sourcemap.LineIndex;
const TokenKind = syntax_arenas.TokenKind;
const TokenIndex = mem_foundation.TokenIndex;
const TokenBuffer = syntax_arenas.TokenBuffer;
const TriviaKind = syntax_arenas.TriviaKind;
const TriviaPiece = syntax_arenas.TriviaPiece;
const CstNodeKind = syntax_arenas.CstNodeKind;
const CstNodeIndex = mem_foundation.CstNodeIndex;
const CstNodeRecord = syntax_arenas.CstNodeRecord;
const LosslessCstArena = syntax_arenas.LosslessCstArena;
const AstArena = syntax_arenas.AstArena;
const DiagnosticSink = diagnostic.DiagnosticSink;
const EditPriority = diagnostic.EditPriority;
const SuggestedFix = diagnostic.SuggestedFix;
const TextEdit = diagnostic.TextEdit;
const TransactionalPatcher = diagnostic.TransactionalPatcher;

// ---------------------------------------- TYPES ----------------------------------------

// ---------------- Document Algebra Primitives -----------------

/// Document algebra opcode discriminant (`1` byte inside `DocInst`, `DR-14` Section 1.2).
pub const DocOp = enum(u8) {
    /// No-operation placeholder instruction (`0`).
    nop = 0,
    /// Single-line UTF-8 text slice stored in `DocArena.string_bytes` (`1`).
    text = 1,
    /// Emits `" "` when the enclosing group renders flat, or `"\n"` + indent when broken (`2`).
    line = 2,
    /// Emits `""` when the enclosing group renders flat, or `"\n"` + indent when broken (`3`).
    soft_line = 3,
    /// Unconditional line break (`"\n"` + indent) that poisons all enclosing open groups (`4`).
    hard_line = 4,
    /// Unconditional blank line (`"\n\n"`, clamped to at most 1 blank line) that poisons groups (`5`).
    blank_line = 5,
    /// Increases current indentation level by `mode_or_delta` spaces (`6`).
    indent = 6,
    /// Decreases current indentation level by `mode_or_delta` spaces (`7`).
    dedent = 7,
    /// Begins a formatting group whose `flat_width` is backpatched by `endGroup` (`8`).
    group_begin = 8,
    /// Closes the innermost open formatting group (`9`).
    group_end = 9,
    /// Selects `break_text` when the enclosing group is broken, or `flat_text` when flat (`10`).
    if_break = 10,
    /// Queues a trailing comment to be flushed immediately before the next newline (`11`).
    line_suffix = 11,
    /// Emits a raw multi-line suppressed slice (`// corex fmt: off` … `on`) verbatim (`12`).
    verbatim_text = 12,
    /// Emits a `"""…"""` multiline string shifted by `new_indent - old_indent` (`13`, `DR-22` §3.4).
    multiline_string = 13,
};

/// Group breaking policy stored in `DocInst.mode_or_delta` on `.group_begin` (`DR-14` Section 1.2).
pub const GroupMode = enum(u8) {
    /// Renders flat if `effective_col + flat_width <= max_line_width`, otherwise breaks (`0`).
    auto_fit = 0,
    /// Unconditionally breaks across multiple lines (e.g., user trailing comma steerability) (`1`).
    force_break = 1,
    /// Formats numeric/literal arrays with `> 8` elements in aligned multi-column rows (`2`).
    columnar_grid = 2,
};

/// Exact 8-byte Wadler-Lindig document algebra instruction (`DR-14` Section 1.2).
pub const DocInst = extern struct {
    /// Document algebra opcode discriminant (`1` byte).
    op: DocOp,
    /// `GroupMode` for `.group_begin`, or indentation space delta for `.indent` / `.dedent` (`1` byte).
    mode_or_delta: u8 = 0,
    /// Pre-computed flat column width (`0xFFFF` = `INF_WIDTH` when multiline or poisoned, `2` bytes).
    flat_width: u16 = 0,
    /// Byte offset into `DocArena.string_bytes` or index into auxiliary slice tables (`4` bytes).
    payload: u32 = 0,

    comptime {
        std.debug.assert(@sizeOf(DocInst) == 8);
    }
};

/// Open group stack frame used by `DocArena` for $O(1)$ `flat_width` backpatching (`DR-14` Section 1.2).
pub const OpenGroupFrame = struct {
    /// Index of the `.group_begin` instruction in `DocArena.instructions`.
    inst_index: u32,
    /// Cumulative `DocArena.running_width` recorded when `beginGroup` was called.
    start_width: u32,
    /// Whether an inner `.hard_line`, `.blank_line`, `.line_suffix`, or `force_break` poisoned this group.
    is_broken: bool = false,
};

/// Pair of alternative text slices evaluated by `DocOp.if_break`.
pub const IfBreakPair = struct {
    /// Text emitted when the enclosing group breaks across multiple lines (e.g., `","`).
    break_text: []const u8,
    /// Text emitted when the enclosing group fits on a single flat line (e.g., `""`).
    flat_text: []const u8,
};

/// Stored `"""…"""` multiline string literal and its original source line indentation (`DR-22` §3.4).
pub const MultilineStringEntry = struct {
    /// Owned raw UTF-8 lexeme of the triple-quoted string or byte-string literal.
    raw_lexeme: []u8,
    /// Leading space indentation of the source line containing the opening `"""` delimiter.
    old_line_indent: u32,
};

/// Lightweight state snapshot of `DocArena` used to roll back speculative single-line trial formatting.
pub const DocArenaCheckpoint = struct {
    /// Saved instruction count in `DocArena.instructions`.
    instructions_len: usize,
    /// Saved open-group depth in `DocArena.open_groups`.
    open_groups_len: usize,
    /// Saved `is_broken` bitmask for up to 64 outer `open_groups` frames.
    outer_broken_mask: u64,
    /// Saved byte length in `DocArena.string_bytes`.
    string_bytes_len: usize,
    /// Saved entry count in `DocArena.line_suffix_slices`.
    line_suffix_len: usize,
    /// Saved entry count in `DocArena.if_break_pairs`.
    if_break_len: usize,
    /// Saved entry count in `DocArena.verbatim_slices`.
    verbatim_len: usize,
    /// Saved entry count in `DocArena.multiline_strings`.
    multiline_len: usize,
    /// Saved monotonic `running_width` counter.
    running_width: u32,
    /// Saved active indentation level in spaces.
    current_indent: u32,
};

/// Contiguous arena of 8-byte `DocInst` instructions with $O(1)$ group `flat_width` backpatching.
pub const DocArena = struct {
    /// Backing allocator for instruction, group frame, and text buffers.
    allocator: std.mem.Allocator,
    /// Flat sequence of 8-byte document algebra instructions.
    instructions: std.ArrayList(DocInst) = .empty,
    /// Dynamic stack of currently open formatting groups awaiting `endGroup` backpatching.
    open_groups: std.ArrayList(OpenGroupFrame) = .empty,
    /// Contiguous byte buffer storing all emitted `.text` slices.
    string_bytes: std.ArrayList(u8) = .empty,
    /// Owned copies of queued `.line_suffix` comment strings indexed by `DocInst.payload`.
    line_suffix_slices: std.ArrayList([]const u8) = .empty,
    /// Table of `(break_text, flat_text)` pairs indexed by `.if_break` `DocInst.payload`.
    if_break_pairs: std.ArrayList(IfBreakPair) = .empty,
    /// Table of verbatim suppressed source slices indexed by `.verbatim_text` `DocInst.payload`.
    verbatim_slices: std.ArrayList([]const u8) = .empty,
    /// Table of triple-quoted multiline string literals indexed by `.multiline_string` `DocInst.payload`.
    multiline_strings: std.ArrayList(MultilineStringEntry) = .empty,
    /// Monotonically advancing flat column width counter used to compute group widths in $O(1)$.
    running_width: u32 = 0,
    /// Current logical indentation depth in spaces tracked across `beginIndent` / `endIndent`.
    current_indent: u32 = 0,

    /// Initializes an empty `DocArena` bound to `allocator`.
    pub fn init(allocator: std.mem.Allocator) DocArena {
        return .{ .allocator = allocator };
    }

    /// Releases all instruction, group stack, and string storage owned by `self`.
    pub fn deinit(self: *DocArena) void {
        for (self.line_suffix_slices.items) |slice| {
            self.allocator.free(slice);
        }
        for (self.if_break_pairs.items) |pair| {
            self.allocator.free(pair.break_text);
            self.allocator.free(pair.flat_text);
        }
        for (self.verbatim_slices.items) |slice| {
            self.allocator.free(slice);
        }
        for (self.multiline_strings.items) |entry| {
            self.allocator.free(entry.raw_lexeme);
        }
        self.instructions.deinit(self.allocator);
        self.open_groups.deinit(self.allocator);
        self.string_bytes.deinit(self.allocator);
        self.line_suffix_slices.deinit(self.allocator);
        self.if_break_pairs.deinit(self.allocator);
        self.verbatim_slices.deinit(self.allocator);
        self.multiline_strings.deinit(self.allocator);
        self.* = undefined;
    }

    /// Marks all currently open groups on `self.open_groups` as broken (`flat_width = INF_WIDTH`).
    pub fn poisonOpenGroups(self: *DocArena) void {
        for (self.open_groups.items) |*frame| {
            frame.is_broken = true;
        }
    }

    /// Emits `text` as one or more `.text` instructions, chunking slices larger than `0xFFFE` bytes.
    pub fn emitText(self: *DocArena, text: []const u8) !void {
        if (text.len == 0) return;
        if (std.mem.indexOfScalar(u8, text, '\n') != null) {
            self.poisonOpenGroups();
        }
        var offset: usize = 0;
        while (offset < text.len) {
            const chunk_len: u16 = @intCast(@min(text.len - offset, MAX_TEXT_CHUNK_LEN));
            const chunk_slice = text[offset .. offset + chunk_len];
            const byte_start: u32 = @intCast(self.string_bytes.items.len);
            try self.string_bytes.appendSlice(self.allocator, chunk_slice);
            // Store UTF-8 byte length in `.text` `flat_width` for `getTextSlice`, while advancing `running_width` by display columns:
            try self.instructions.append(self.allocator, .{
                .op = .text,
                .mode_or_delta = 0,
                .flat_width = chunk_len,
                .payload = byte_start,
            });
            self.running_width +|= @intCast(@min(measureSourceColumns(chunk_slice), INF_WIDTH));
            offset += chunk_len;
        }
    }

    /// Emits a raw multi-line suppressed source region (`// corex fmt: off` … `on`) verbatim.
    pub fn emitVerbatimText(self: *DocArena, raw_slice: []const u8) !void {
        if (raw_slice.len == 0) return;
        self.poisonOpenGroups();
        const owned_copy = try self.allocator.dupe(u8, raw_slice);
        errdefer self.allocator.free(owned_copy);
        const slice_idx: u32 = @intCast(self.verbatim_slices.items.len);
        try self.verbatim_slices.append(self.allocator, owned_copy);
        try self.instructions.append(self.allocator, .{
            .op = .verbatim_text,
            .mode_or_delta = 0,
            .flat_width = INF_WIDTH,
            .payload = slice_idx,
        });
    }

    /// Emits a `"""…"""` multiline string literal to be delta-shifted by `DocRenderer` (`DR-22` §3.4).
    pub fn emitMultilineString(
        self: *DocArena,
        raw_lexeme: []const u8,
        old_line_indent: u32,
    ) !void {
        if (raw_lexeme.len == 0) return;
        self.poisonOpenGroups();
        const owned_lexeme = try self.allocator.dupe(u8, raw_lexeme);
        errdefer self.allocator.free(owned_lexeme);
        const entry_idx: u32 = @intCast(self.multiline_strings.items.len);
        try self.multiline_strings.append(self.allocator, .{
            .raw_lexeme = owned_lexeme,
            .old_line_indent = old_line_indent,
        });
        try self.instructions.append(self.allocator, .{
            .op = .multiline_string,
            .mode_or_delta = 0,
            .flat_width = INF_WIDTH,
            .payload = entry_idx,
        });
    }

    /// Emits a `.line` instruction (`" "` when flat, `"\n"` + indent when broken).
    pub fn emitLine(self: *DocArena) !void {
        try self.instructions.append(self.allocator, .{
            .op = .line,
            .mode_or_delta = 1,
            .flat_width = 1,
            .payload = 0,
        });
        self.running_width +|= 1;
    }

    /// Emits a `.soft_line` instruction (`""` when flat, `"\n"` + indent when broken).
    pub fn emitSoftLine(self: *DocArena) !void {
        try self.instructions.append(self.allocator, .{
            .op = .soft_line,
            .mode_or_delta = 0,
            .flat_width = 0,
            .payload = 0,
        });
    }

    /// Emits an unconditional `.hard_line` instruction and poisons all open groups.
    pub fn emitHardLine(self: *DocArena) !void {
        self.poisonOpenGroups();
        try self.instructions.append(self.allocator, .{
            .op = .hard_line,
            .mode_or_delta = 0,
            .flat_width = INF_WIDTH,
            .payload = 0,
        });
    }

    /// Emits an unconditional `.blank_line` instruction (`\n\n`) and poisons all open groups.
    pub fn emitBlankLine(self: *DocArena) !void {
        try self.emitBlankLines(1);
    }

    /// Emits `count` consecutive blank lines (`0` -> `.hard_line`, `1..=2` -> `.blank_line`) and poisons open groups.
    pub fn emitBlankLines(self: *DocArena, count: u8) !void {
        if (count == 0) {
            try self.emitHardLine();
            return;
        }
        self.poisonOpenGroups();
        try self.instructions.append(self.allocator, .{
            .op = .blank_line,
            .mode_or_delta = @min(count, 2),
            .flat_width = INF_WIDTH,
            .payload = 0,
        });
    }

    /// Increases indentation by `spaces` columns (`INDENT_SPACES = 4` by default).
    pub fn beginIndent(self: *DocArena, spaces: u8) !void {
        self.current_indent +|= spaces;
        try self.instructions.append(self.allocator, .{
            .op = .indent,
            .mode_or_delta = spaces,
            .flat_width = 0,
            .payload = 0,
        });
    }

    /// Decreases indentation by `spaces` columns (`INDENT_SPACES = 4` by default).
    pub fn endIndent(self: *DocArena, spaces: u8) !void {
        self.current_indent -|= spaces;
        try self.instructions.append(self.allocator, .{
            .op = .dedent,
            .mode_or_delta = spaces,
            .flat_width = 0,
            .payload = 0,
        });
    }

    /// Opens a formatting group with `mode`, returning the `.group_begin` instruction index.
    pub fn beginGroup(self: *DocArena, mode: GroupMode) !u32 {
        if (mode == .force_break) {
            self.poisonOpenGroups();
        }
        const inst_index: u32 = @intCast(self.instructions.items.len);
        try self.instructions.append(self.allocator, .{
            .op = .group_begin,
            .mode_or_delta = @backingInt(mode),
            .flat_width = 0,
            .payload = 0,
        });
        try self.open_groups.append(self.allocator, .{
            .inst_index = inst_index,
            .start_width = self.running_width,
            .is_broken = (mode == .force_break),
        });
        return inst_index;
    }

    /// Closes the innermost open group and backpatches its `.group_begin` `flat_width` in $O(1)$ time.
    pub fn endGroup(self: *DocArena) !void {
        if (self.open_groups.items.len == 0) return;
        const frame = self.open_groups.pop().?;
        const end_inst_index: u32 = @intCast(self.instructions.items.len);
        const width_delta = self.running_width -| frame.start_width;
        const computed_width: u16 = if (frame.is_broken or width_delta >= INF_WIDTH)
            INF_WIDTH
        else
            @intCast(width_delta);

        self.instructions.items[frame.inst_index].flat_width = computed_width;
        self.instructions.items[frame.inst_index].payload = end_inst_index;
        if (frame.is_broken and self.open_groups.items.len > 0) {
            self.open_groups.items[self.open_groups.items.len - 1].is_broken = true;
        }
        try self.instructions.append(self.allocator, .{
            .op = .group_end,
            .mode_or_delta = 0,
            .flat_width = computed_width,
            .payload = frame.inst_index,
        });
    }

    /// Emits an `.if_break` instruction choosing `break_text` when broken or `flat_text` when flat.
    pub fn emitIfBreak(self: *DocArena, break_text: []const u8, flat_text: []const u8) !void {
        const owned_break = try self.allocator.dupe(u8, break_text);
        errdefer self.allocator.free(owned_break);
        const owned_flat = try self.allocator.dupe(u8, flat_text);
        errdefer self.allocator.free(owned_flat);

        const pair_idx: u32 = @intCast(self.if_break_pairs.items.len);
        try self.if_break_pairs.append(self.allocator, .{
            .break_text = owned_break,
            .flat_text = owned_flat,
        });
        const flat_cols: u16 = @intCast(@min(measureSourceColumns(flat_text), MAX_TEXT_CHUNK_LEN));
        try self.instructions.append(self.allocator, .{
            .op = .if_break,
            .mode_or_delta = 0,
            .flat_width = flat_cols,
            .payload = pair_idx,
        });
        self.running_width +|= flat_cols;
    }

    /// Queues a trailing comment (`line_suffix`) and poisons all enclosing open groups.
    pub fn emitLineSuffix(self: *DocArena, comment_text: []const u8) !void {
        const trimmed = std.mem.trim(u8, comment_text, " \t\r\n");
        if (trimmed.len == 0) return;
        self.poisonOpenGroups();
        const owned_comment = try self.allocator.dupe(u8, trimmed);
        errdefer self.allocator.free(owned_comment);
        const slice_idx: u32 = @intCast(self.line_suffix_slices.items.len);
        try self.line_suffix_slices.append(self.allocator, owned_comment);
        try self.instructions.append(self.allocator, .{
            .op = .line_suffix,
            .mode_or_delta = 0,
            .flat_width = INF_WIDTH,
            .payload = slice_idx,
        });
    }

    /// Returns the UTF-8 slice for a `.text` instruction in $O(1)$ time.
    pub inline fn getTextSlice(self: *const DocArena, inst: DocInst) []const u8 {
        const start: usize = inst.payload;
        const end: usize = start + inst.flat_width;
        return self.string_bytes.items[start..end];
    }

    /// Emits a zero-width `.nop` range-anchor marker (`RANGE_ANCHOR_START` or `RANGE_ANCHOR_END`).
    pub fn emitRangeAnchor(self: *DocArena, anchor_kind: u8) !void {
        try self.instructions.append(self.allocator, .{
            .op = .nop,
            .mode_or_delta = anchor_kind,
            .flat_width = 0,
            .payload = 0,
        });
    }

    /// Captures a `DocArenaCheckpoint` before speculative formatting so emitted instructions can be rolled back.
    pub fn saveCheckpoint(self: *const DocArena) DocArenaCheckpoint {
        var broken_mask: u64 = 0;
        const tracked_groups = @min(self.open_groups.items.len, 64);
        var group_i: usize = 0;
        while (group_i < tracked_groups) : (group_i += 1) {
            if (self.open_groups.items[group_i].is_broken) {
                broken_mask |= (@as(u64, 1) << @intCast(group_i));
            }
        }
        return .{
            .instructions_len = self.instructions.items.len,
            .open_groups_len = self.open_groups.items.len,
            .outer_broken_mask = broken_mask,
            .string_bytes_len = self.string_bytes.items.len,
            .line_suffix_len = self.line_suffix_slices.items.len,
            .if_break_len = self.if_break_pairs.items.len,
            .verbatim_len = self.verbatim_slices.items.len,
            .multiline_len = self.multiline_strings.items.len,
            .running_width = self.running_width,
            .current_indent = self.current_indent,
        };
    }

    /// Restores `self` to `checkpoint`, freeing any auxiliary slices allocated since `saveCheckpoint`.
    pub fn restoreCheckpoint(self: *DocArena, checkpoint: DocArenaCheckpoint) void {
        for (self.line_suffix_slices.items[checkpoint.line_suffix_len..]) |slice| {
            self.allocator.free(slice);
        }
        self.line_suffix_slices.shrinkRetainingCapacity(checkpoint.line_suffix_len);

        for (self.if_break_pairs.items[checkpoint.if_break_len..]) |pair| {
            self.allocator.free(pair.break_text);
            self.allocator.free(pair.flat_text);
        }
        self.if_break_pairs.shrinkRetainingCapacity(checkpoint.if_break_len);

        for (self.verbatim_slices.items[checkpoint.verbatim_len..]) |slice| {
            self.allocator.free(slice);
        }
        self.verbatim_slices.shrinkRetainingCapacity(checkpoint.verbatim_len);

        for (self.multiline_strings.items[checkpoint.multiline_len..]) |entry| {
            self.allocator.free(entry.raw_lexeme);
        }
        self.multiline_strings.shrinkRetainingCapacity(checkpoint.multiline_len);

        self.instructions.shrinkRetainingCapacity(checkpoint.instructions_len);
        self.open_groups.shrinkRetainingCapacity(checkpoint.open_groups_len);
        const tracked_groups = @min(checkpoint.open_groups_len, 64);
        var group_i: usize = 0;
        while (group_i < tracked_groups) : (group_i += 1) {
            self.open_groups.items[group_i].is_broken =
                ((checkpoint.outer_broken_mask >> @intCast(group_i)) & 1) != 0;
        }
        self.string_bytes.shrinkRetainingCapacity(checkpoint.string_bytes_len);
        self.running_width = checkpoint.running_width;
        self.current_indent = checkpoint.current_indent;
    }
};

/// Single-pass $O(N)$ linear renderer executing a `DocArena` into formatted UTF-8 source text.
pub const DocRenderer = struct {
    /// Backing allocator for output bytes and dynamic stacks.
    allocator: std.mem.Allocator,
    /// Maximum target line width before breaking `auto_fit` groups (`100` by default).
    max_line_width: u16 = MAX_LINE_WIDTH,
    /// Output byte buffer accumulating formatted source text.
    out: std.ArrayList(u8) = .empty,
    /// Dynamic queue of trailing comments (`line_suffix`) waiting for the next line break.
    line_suffix_queue: std.ArrayList([]const u8) = .empty,
    /// Stack of active group break decisions (`true` = broken, `false` = flat).
    group_break_stack: std.ArrayList(bool) = .empty,
    /// Current logical indentation level in spaces.
    indent_spaces: u32 = 0,
    /// Current 0-based column offset on the active line.
    current_col: u32 = 0,
    /// Deferred indentation spaces to emit before the first non-empty text on a new line.
    pending_indent_spaces: u32 = 0,
    /// Materialized leading space count of the currently active output line.
    current_line_indent: u32 = 0,
    /// Count of consecutive trailing `\n` bytes currently at the end of `out` (`0..2`).
    consecutive_newlines: u8 = 0,
    /// Whether the renderer is positioned at the start of a fresh line awaiting deferred indent.
    is_at_line_start: bool = true,
    /// Recorded byte offset in `out` when `RANGE_ANCHOR_START` fired (`null` if unset).
    range_start_byte: ?usize = null,
    /// Recorded byte offset in `out` when `RANGE_ANCHOR_END` fired (`null` if unset).
    range_end_byte: ?usize = null,

    /// Initializes a `DocRenderer` bound to `allocator` and `max_line_width`.
    pub fn init(allocator: std.mem.Allocator, max_line_width: u16) DocRenderer {
        return .{
            .allocator = allocator,
            .max_line_width = max_line_width,
        };
    }

    /// Releases internal queues and output buffer if not transferred via `toOwnedSlice`.
    pub fn deinit(self: *DocRenderer) void {
        self.out.deinit(self.allocator);
        self.line_suffix_queue.deinit(self.allocator);
        self.group_break_stack.deinit(self.allocator);
        self.* = undefined;
    }

    /// Returns whether the innermost enclosing formatting group is currently broken.
    pub inline fn isCurrentGroupBroken(self: *const DocRenderer) bool {
        if (self.group_break_stack.items.len == 0) return false;
        return self.group_break_stack.items[self.group_break_stack.items.len - 1];
    }

    /// Appends `slice` to `self.out`, materializing deferred indentation spaces if at line start.
    fn writeTextSlice(self: *DocRenderer, slice: []const u8) !void {
        if (slice.len == 0) return;
        if (self.is_at_line_start) {
            try self.out.appendNTimes(self.allocator, ' ', self.pending_indent_spaces);
            self.current_line_indent = self.pending_indent_spaces;
            self.current_col = self.pending_indent_spaces;
            self.is_at_line_start = false;
            self.consecutive_newlines = 0;
        }
        try self.out.appendSlice(self.allocator, slice);
        self.current_col +|= @intCast(measureSourceColumns(slice));
    }

    /// Appends `slice` to `self.out` while stripping any `\r` carriage returns (`\r\n` -> `\n`).
    fn appendSliceNormalizedLf(self: *DocRenderer, slice: []const u8) !void {
        for (slice) |byte_val| {
            if (byte_val == '\r') continue;
            try self.out.append(self.allocator, byte_val);
        }
    }

    /// Renders a dedented `"<newline> … "` multiline string shifted to active 4-space block indentation (`DR-24` §4.1).
    fn renderMultilineString(self: *DocRenderer, entry: MultilineStringEntry) !void {
        const parsed = extractMultilineDedentedStringParts(entry.raw_lexeme) orelse {
            try self.writeTextSlice(entry.raw_lexeme);
            return;
        };

        try self.writeTextSlice(parsed.open_header);
        const emitted_open_indent = self.current_line_indent;
        try self.out.append(self.allocator, '\n');

        const is_interp_allowed = parsed.is_fmt and !parsed.is_raw and !parsed.is_byte;
        var last_outer_lf: ?usize = null;
        var scan_pos: usize = 0;
        while (findNextOuterLineFeedInMultiline(parsed.body_after_open_nl, scan_pos, parsed.is_raw, is_interp_allowed)) |lf_pos| {
            last_outer_lf = lf_pos;
            scan_pos = lf_pos + 1;
        }

        const close_prefix = if (last_outer_lf) |lf_idx|
            parsed.body_after_open_nl[lf_idx + 1 ..]
        else
            parsed.body_after_open_nl;

        var is_valid_spaces_only = true;
        for (close_prefix) |prefix_byte| {
            if (prefix_byte != ' ') {
                is_valid_spaces_only = false;
                break;
            }
        }
        var min_leading_spaces: usize = close_prefix.len;
        const target_base: usize = @as(usize, emitted_open_indent) + INDENT_SPACES;
        const target_close_spaces: usize = (target_base / INDENT_SPACES) * INDENT_SPACES;

        if (last_outer_lf) |final_lf_idx| {
            const content_end: usize = if (final_lf_idx > 0 and parsed.body_after_open_nl[final_lf_idx - 1] == '\r')
                final_lf_idx - 1
            else
                final_lf_idx;
            const content_bytes = parsed.body_after_open_nl[0..content_end];

            var line_start: usize = 0;
            while (true) {
                const maybe_lf = findNextOuterLineFeedInMultiline(content_bytes, line_start, parsed.is_raw, is_interp_allowed);
                const raw_line_end = maybe_lf orelse content_bytes.len;
                const clean_line_end = if (raw_line_end > line_start and content_bytes[raw_line_end - 1] == '\r')
                    raw_line_end - 1
                else
                    raw_line_end;
                const line_slice = content_bytes[line_start..clean_line_end];

                if (line_slice.len > 0 and !isSpacesOnlyBlankLine(line_slice)) {
                    if (line_slice[0] == '\t') {
                        is_valid_spaces_only = false;
                    } else {
                        var space_count: usize = 0;
                        while (space_count < line_slice.len and line_slice[space_count] == ' ') : (space_count += 1) {}
                        min_leading_spaces = @min(min_leading_spaces, space_count);
                    }
                }
                if (maybe_lf) |lf_pos| {
                    line_start = lf_pos + 1;
                } else {
                    break;
                }
            }

            const is_clean_dedent = is_valid_spaces_only and min_leading_spaces >= close_prefix.len;
            const raw_delta: isize = @as(isize, @intCast(target_close_spaces)) -
                @as(isize, @intCast(close_prefix.len));
            const eff_delta: isize = if (!is_clean_dedent)
                0
            else
                @max(raw_delta, -@as(isize, @intCast(min_leading_spaces)));

            line_start = 0;
            while (true) {
                const maybe_lf = findNextOuterLineFeedInMultiline(content_bytes, line_start, parsed.is_raw, is_interp_allowed);
                const raw_line_end = maybe_lf orelse content_bytes.len;
                const clean_line_end = if (raw_line_end > line_start and content_bytes[raw_line_end - 1] == '\r')
                    raw_line_end - 1
                else
                    raw_line_end;
                const line_slice = content_bytes[line_start..clean_line_end];

                if (line_slice.len > 0 and (!is_clean_dedent or !isSpacesOnlyBlankLine(line_slice))) {
                    if (eff_delta >= 0) {
                        try self.out.appendNTimes(self.allocator, ' ', @intCast(eff_delta));
                        try self.appendSliceNormalizedLf(line_slice);
                    } else {
                        const drop_spaces: usize = @intCast(-eff_delta);
                        try self.appendSliceNormalizedLf(line_slice[drop_spaces..]);
                    }
                }
                try self.out.append(self.allocator, '\n');

                if (maybe_lf) |lf_pos| {
                    line_start = lf_pos + 1;
                } else {
                    break;
                }
            }

            const new_close_spaces: usize = @intCast(@as(isize, @intCast(close_prefix.len)) + eff_delta);
            try self.out.appendNTimes(self.allocator, ' ', new_close_spaces);
            try self.out.appendSlice(self.allocator, parsed.close_delim);
            self.current_line_indent = @intCast(new_close_spaces);
            self.current_col = @intCast(new_close_spaces + measureSourceColumns(parsed.close_delim));
            self.is_at_line_start = false;
            self.consecutive_newlines = 0;
            return;
        }

        const raw_delta: isize = @as(isize, @intCast(target_close_spaces)) -
            @as(isize, @intCast(close_prefix.len));
        const eff_delta: isize = if (!is_valid_spaces_only)
            0
        else
            @max(raw_delta, -@as(isize, @intCast(min_leading_spaces)));
        const new_close_spaces: usize = @intCast(@as(isize, @intCast(close_prefix.len)) + eff_delta);
        try self.out.appendNTimes(self.allocator, ' ', new_close_spaces);
        try self.out.appendSlice(self.allocator, parsed.close_delim);
        self.current_line_indent = @intCast(new_close_spaces);
        self.current_col = @intCast(new_close_spaces + measureSourceColumns(parsed.close_delim));
        self.is_at_line_start = false;
        self.consecutive_newlines = 0;
    }

    /// Strips trailing horizontal spaces and flushes `line_suffix_queue` inline without emitting `\n`.
    fn flushQueuedLineSuffixesInline(self: *DocRenderer) !void {
        while (self.out.items.len > 0 and self.out.items[self.out.items.len - 1] == ' ') {
            _ = self.out.pop();
            self.current_col -|= 1;
        }

        if (self.line_suffix_queue.items.len > 0) {
            if (self.is_at_line_start) {
                try self.out.appendNTimes(self.allocator, ' ', self.pending_indent_spaces);
                self.current_line_indent = self.pending_indent_spaces;
                self.current_col = self.pending_indent_spaces;
                self.is_at_line_start = false;
                self.consecutive_newlines = 0;
            }
            for (self.line_suffix_queue.items) |suffix| {
                if (self.out.items.len > 0 and
                    self.out.items[self.out.items.len - 1] != ' ' and
                    self.out.items[self.out.items.len - 1] != '\n')
                {
                    try self.out.appendSlice(self.allocator, "  ");
                    self.current_col += 2;
                }
                try self.out.appendSlice(self.allocator, suffix);
                self.current_col +|= @intCast(measureSourceColumns(suffix));
            }
            self.line_suffix_queue.clearRetainingCapacity();
        }
    }

    /// Flushes all queued `line_suffix` comments and emits a line break (`0`) or `1..=2` blank lines.
    pub fn flushNewlines(self: *DocRenderer, blank_lines: u8) !void {
        // [1] Flush queued `line_suffix` comments before emitting `\n`:
        try self.flushQueuedLineSuffixesInline();

        // [2] Avoid emitting leading newlines at the very start of the file:
        if (self.out.items.len == 0) {
            self.current_col = 0;
            self.current_line_indent = 0;
            self.is_at_line_start = true;
            self.pending_indent_spaces = self.indent_spaces;
            return;
        }

        // [3] Clamp consecutive newlines (`<= 2` blank lines at root `indent_spaces == 0`, `<= 1` inside bodies):
        if (blank_lines > 0) {
            const max_blanks: u8 = if (self.indent_spaces == 0) 2 else 1;
            const target_newlines: u8 = 1 + @min(blank_lines, max_blanks);
            while (self.consecutive_newlines < target_newlines) {
                try self.out.append(self.allocator, '\n');
                self.consecutive_newlines += 1;
            }
        } else if (self.consecutive_newlines == 0) {
            try self.out.append(self.allocator, '\n');
            self.consecutive_newlines = 1;
        }

        self.current_col = 0;
        self.current_line_indent = 0;
        self.is_at_line_start = true;
        self.pending_indent_spaces = self.indent_spaces;
    }

    /// Flushes all queued `line_suffix` comments and emits a line break (`false`) or single blank line (`true`).
    pub fn flushNewline(self: *DocRenderer, is_blank_line: bool) !void {
        try self.flushNewlines(if (is_blank_line) 1 else 0);
    }

    /// Executes all instructions in `arena` in $O(N)$ time and returns the owned formatted slice.
    pub fn render(self: *DocRenderer, arena: *const DocArena) ![]u8 {
        self.out.clearRetainingCapacity();
        self.line_suffix_queue.clearRetainingCapacity();
        self.group_break_stack.clearRetainingCapacity();
        self.indent_spaces = 0;
        self.current_col = 0;
        self.pending_indent_spaces = 0;
        self.current_line_indent = 0;
        self.consecutive_newlines = 0;
        self.is_at_line_start = true;
        self.range_start_byte = null;
        self.range_end_byte = null;

        for (arena.instructions.items) |inst| {
            switch (inst.op) {
                .nop => {
                    if (inst.mode_or_delta == RANGE_ANCHOR_START) {
                        self.range_start_byte = self.out.items.len;
                    } else if (inst.mode_or_delta == RANGE_ANCHOR_END) {
                        try self.flushQueuedLineSuffixesInline();
                        var end_pos = self.out.items.len;
                        const min_pos = self.range_start_byte orelse 0;
                        while (end_pos > min_pos and self.out.items[end_pos - 1] == '\n') {
                            end_pos -= 1;
                        }
                        self.range_end_byte = end_pos;
                    }
                },
                .text => {
                    try self.writeTextSlice(arena.getTextSlice(inst));
                },
                .verbatim_text => {
                    const raw_slice = arena.verbatim_slices.items[inst.payload];
                    if (raw_slice.len == 0) continue;
                    if (self.is_at_line_start and raw_slice[0] != ' ' and raw_slice[0] != '\t') {
                        try self.out.appendNTimes(self.allocator, ' ', self.pending_indent_spaces);
                        self.current_line_indent = self.pending_indent_spaces;
                        self.current_col = self.pending_indent_spaces;
                    }
                    self.is_at_line_start = false;
                    self.consecutive_newlines = 0;
                    var seg_start: usize = 0;
                    var raw_i: usize = 0;
                    while (raw_i < raw_slice.len) : (raw_i += 1) {
                        const byte_val = raw_slice[raw_i];
                        if (byte_val == '\r') {
                            if (raw_i > seg_start) {
                                const seg_slice = raw_slice[seg_start..raw_i];
                                try self.out.appendSlice(self.allocator, seg_slice);
                                self.current_col +|= @intCast(measureSourceColumns(seg_slice));
                                self.is_at_line_start = false;
                                self.consecutive_newlines = 0;
                            }
                            seg_start = raw_i + 1;
                            continue;
                        }
                        if (byte_val == '\n') {
                            if (raw_i > seg_start) {
                                try self.out.appendSlice(self.allocator, raw_slice[seg_start..raw_i]);
                            }
                            try self.out.append(self.allocator, '\n');
                            self.current_col = 0;
                            self.current_line_indent = 0;
                            self.is_at_line_start = true;
                            self.pending_indent_spaces = self.indent_spaces;
                            if (self.consecutive_newlines < 3) self.consecutive_newlines += 1;
                            seg_start = raw_i + 1;
                        }
                    }
                    if (raw_i > seg_start) {
                        const tail_seg = raw_slice[seg_start..raw_i];
                        try self.out.appendSlice(self.allocator, tail_seg);
                        self.current_col +|= @intCast(measureSourceColumns(tail_seg));
                        self.is_at_line_start = false;
                        self.consecutive_newlines = 0;
                    }
                },
                .multiline_string => {
                    try self.renderMultilineString(arena.multiline_strings.items[inst.payload]);
                },
                .line => {
                    if (self.isCurrentGroupBroken()) {
                        try self.flushNewlines(0);
                    } else if (!self.is_at_line_start) {
                        try self.writeTextSlice(" ");
                    }
                },
                .soft_line => {
                    if (self.isCurrentGroupBroken()) {
                        try self.flushNewlines(0);
                    }
                },
                .hard_line => {
                    try self.flushNewlines(0);
                },
                .blank_line => {
                    try self.flushNewlines(@max(@as(u8, 1), inst.mode_or_delta));
                },
                .indent => {
                    self.indent_spaces += inst.mode_or_delta;
                    if (self.is_at_line_start) {
                        self.pending_indent_spaces = self.indent_spaces;
                    }
                },
                .dedent => {
                    self.indent_spaces -|= inst.mode_or_delta;
                    if (self.is_at_line_start) {
                        self.pending_indent_spaces = self.indent_spaces;
                    }
                },
                .group_begin => {
                    const mode: GroupMode = @fromBackingInt(@intCast(inst.mode_or_delta));
                    const effective_col = if (self.is_at_line_start)
                        self.pending_indent_spaces
                    else
                        self.current_col;
                    const is_broken = switch (mode) {
                        .force_break => true,
                        .auto_fit, .columnar_grid => inst.flat_width == INF_WIDTH or
                            (effective_col + inst.flat_width > self.max_line_width),
                    };
                    try self.group_break_stack.append(self.allocator, is_broken);
                },
                .group_end => {
                    _ = self.group_break_stack.pop();
                },
                .if_break => {
                    const pair = arena.if_break_pairs.items[inst.payload];
                    try self.writeTextSlice(if (self.isCurrentGroupBroken()) pair.break_text else pair.flat_text);
                },
                .line_suffix => {
                    try self.line_suffix_queue.append(
                        self.allocator,
                        arena.line_suffix_slices.items[inst.payload],
                    );
                },
            }
        }

        // Flush any remaining `line_suffix` comments at EOF:
        if (self.line_suffix_queue.items.len > 0) {
            try self.flushNewline(false);
        }

        // Normalize EOF to end with exactly one `\n` for non-empty files:
        while (self.out.items.len > 1 and
            self.out.items[self.out.items.len - 1] == '\n' and
            self.out.items[self.out.items.len - 2] == '\n')
        {
            _ = self.out.pop();
        }
        if (self.out.items.len > 0 and self.out.items[self.out.items.len - 1] != '\n') {
            try self.out.append(self.allocator, '\n');
        }

        return self.out.toOwnedSlice(self.allocator);
    }
};

/// Configuration options controlling `corex fmt` and `corex fmt --fix` (`DR-14` Section 1.5).
pub const FormatOptions = struct {
    /// Whether `--fix` mode (canonical identifier casing and missing `;` insertion) is active.
    is_fix_mode: bool = false,
    /// Target maximum line width in columns (`100` by default).
    max_line_width: u16 = MAX_LINE_WIDTH,
    /// Optional current-package root name placing `<own_pkg_name>/…` imports in Tier 3 (`DR-30` `ADR-30B.4`).
    own_pkg_name: ?[]const u8 = null,
};

/// Result returned by `formatSource`, `formatSourceWithOptions`, and `formatTokensAndCst`.
pub const FormatResult = struct {
    /// Owned UTF-8 formatted text slice (must be freed via `deinit` or `allocator.free`).
    formatted_text: []u8,
    /// Whether `formatted_text` differs from the original input source.
    is_changed: bool,
    /// Whether lexical or parse errors were encountered in the input source.
    has_syntax_errors: bool,

    /// Releases `formatted_text` back to `allocator`.
    pub fn deinit(self: *FormatResult, allocator: std.mem.Allocator) void {
        allocator.free(self.formatted_text);
        self.* = undefined;
    }
};

/// Single surgical byte replacement returned by `formatByteRange` (`null` when unchanged or syntax-errored).
pub const RangeTextEdit = struct {
    /// Inclusive starting byte offset in `source`.
    start_byte: u32,
    /// Exclusive ending byte offset in `source`.
    end_byte: u32,
    /// Newly allocated replacement UTF-8 text owned by caller.
    replacement: []u8,

    /// Releases `replacement` with `allocator`.
    pub fn deinit(self: *RangeTextEdit, allocator: std.mem.Allocator) void {
        allocator.free(self.replacement);
        self.* = undefined;
    }
};

// --------------- Trivia & CST Formatter Context ---------------

/// Selected contiguous CST sibling range `[first_sib .. last_sib]` targeted by `formatByteRange`.
const SiblingRangeTarget = struct {
    /// First sibling CST node included in the formatted range.
    first_sib: CstNodeIndex,
    /// Last sibling CST node included in the formatted range.
    last_sib: CstNodeIndex,
    /// Exclusive ending byte offset of `last_sib`'s line in `source` (before `\r`/`\n`).
    orig_end_byte: u32,
};

/// Extracted sibling list and delimiter tokens for an enclosing CST container node.
const ContainerView = struct {
    /// Opening `{` token of the container (`.none` for root `.file_end`).
    open_brace_tok: TokenIndex = .none,
    /// Closing `}` token of the container (`.none` for root `.file_end`).
    close_brace_tok: TokenIndex = .none,
    /// Ordered formatting siblings directly owned by this container.
    siblings: std.ArrayList(CstNodeIndex) = .empty,

    /// Releases `siblings` back to `allocator`.
    fn deinit(self: *ContainerView, allocator: std.mem.Allocator) void {
        self.siblings.deinit(allocator);
        self.* = undefined;
    }
};

/// Paired `.context_binding` or `.with_resource_binding` CST subtree and its optional trailing `,` token.
const WithBindingEntry = struct {
    /// CST node index of the `.context_binding` or `.with_resource_binding` entry.
    binding_id: CstNodeIndex,
    /// Trailing `,` token index following this binding, or `.none` when omitted.
    comma_tok: TokenIndex = .none,
};

/// Byte range in `source` suppressed by `// corex fmt: off` … `// corex fmt: on`.
const SuppressedRange = struct {
    /// Starting byte offset in `source` (including the `// corex fmt: off` comment).
    off_start: u32,
    /// Ending byte offset in `source` (including the matching `// corex fmt: on` comment or EOF).
    on_end: u32,
    /// Whether this suppressed range has already been emitted into `DocArena`.
    is_emitted: bool = false,
};

/// Syntactic declaration role of an identifier token for `--fix` casing normalization.
const FixDeclRole = enum(u2) {
    none = 0,
    type_decl = 1,
    const_decl = 2,
    value_decl = 3,
};

/// Pre-classified leading and same-line trailing trivia metadata for a single token in `TokenBuffer`.
const TokenTriviaMeta = struct {
    /// Start index in `trivia_slice` for this token's leading trivia.
    leading_start: u32 = 0,
    /// End index in `trivia_slice` for this token's leading trivia.
    leading_end: u32 = 0,
    /// Start index in `trivia_slice` for this token's direct trailing trivia.
    trailing_start: u32 = 0,
    /// End index in `trivia_slice` for this token's direct trailing trivia.
    trailing_end: u32 = 0,
    /// Start index in `trivia_slice` of same-line trailing trivia stolen from next token.
    stolen_trailing_start: u32 = 0,
    /// End index in `trivia_slice` of same-line trailing trivia stolen from next token.
    stolen_trailing_end: u32 = 0,
    /// Whether at least 1 newline occurred between the previous real token and this token.
    has_leading_newline: bool = false,
    /// Whether at least 2 consecutive newlines (a blank line) occurred before this token or its comments.
    has_leading_blank_line: bool = false,
    /// Clamped count (`0..=2`) of consecutive blank lines preceding this token or its comments.
    leading_blank_lines: u2 = 0,
    /// Whether `leading_start .. leading_end` contains any comment or shebang piece.
    has_leading_comments: bool = false,
    /// Whether `leading_start .. leading_end` contains a `///` or `//!` doc comment.
    has_doc_comment: bool = false,
    /// Whether this token has any same-line trailing comments.
    has_trailing_comments: bool = false,
    /// Whether the newline separating the previous token's trailing comment from this token was consumed.
    has_split_newline: bool = false,
    /// Whether this token's leading trivia has been emitted.
    is_leading_consumed: bool = false,
    /// Whether this token's trailing trivia has been emitted.
    is_trailing_consumed: bool = false,
    /// Whether this token itself has been visited by the formatter.
    is_token_emitted: bool = false,
    /// Declaration role if this token is the defining identifier of an item, field, param, or local.
    decl_role: FixDeclRole = .none,
};

/// Prepared formatter trivia table borrowing `TokenBuffer.trivia` or owning an uncoalesced expansion.
const PreparedTriviaTable = struct {
    /// Active trivia slice indexed by `TokenTriviaMeta` ranges.
    trivia_slice: []const TriviaPiece,
    /// Owned expanded trivia buffer when `TRIVIA_FLAG_COALESCED` was present (`null` in the common case).
    owned_trivia: ?[]TriviaPiece = null,
    /// Per-token trivia classification table.
    token_meta: []TokenTriviaMeta,
};

/// Sortable entry representing a single specifier inside a braced `use a/b.{…};` group.
const UseSpecEntry = struct {
    /// CST node index of the child `.use_tree` or `.use_symbol_tree` node.
    node_idx: CstNodeIndex,
    /// Normalized sort key slice (`self` sorts before all other ASCII keys during legacy fallback).
    sort_key: []const u8,
    /// Trailing comma token immediately following this specifier (or `.none` if omitted).
    comma_tok: TokenIndex = .none,
    /// Whether this specifier starts with the `self` keyword.
    is_self: bool,

    /// Compares two `UseSpecEntry` items (`self` first, then lexicographical ASCII byte order).
    pub fn lessThan(_: void, lhs: UseSpecEntry, rhs: UseSpecEntry) bool {
        if (lhs.is_self != rhs.is_self) {
            return lhs.is_self;
        }
        return std.mem.order(u8, lhs.sort_key, rhs.sort_key) == .lt;
    }
};

/// Single enum variant binding inside `Type.{VarA, VarB as Alias}` (`DR-33` §2.1).
const CanonicalUseVariant = struct {
    /// Variant identifier lexeme (`PascalCase` or `SCREAMING_SNAKE_CASE`).
    name: []const u8,
    /// Optional `as <Alias>` target lexeme (`null` when unaliased).
    alias: ?[]const u8 = null,

    /// Compares two `CanonicalUseVariant` entries in canonical ASCII order (`name ASC, alias ASC`).
    pub fn lessThan(_: void, lhs: CanonicalUseVariant, rhs: CanonicalUseVariant) bool {
        const name_cmp = std.mem.order(u8, lhs.name, rhs.name);
        if (name_cmp != .eq) return name_cmp == .lt;
        const lhs_alias = lhs.alias orelse "";
        const rhs_alias = rhs.alias orelse "";
        return std.mem.order(u8, lhs_alias, rhs_alias) == .lt;
    }

    /// Returns `true` when `lhs` and `rhs` denote the exact same variant import binding.
    pub fn eql(lhs: CanonicalUseVariant, rhs: CanonicalUseVariant) bool {
        if (!std.mem.eql(u8, lhs.name, rhs.name)) return false;
        const lhs_alias = lhs.alias orelse "";
        const rhs_alias = rhs.alias orelse "";
        return std.mem.eql(u8, lhs_alias, rhs_alias);
    }
};

/// Single symbol or 1-level `Type.{Variants…}` projection inside a canonical `use` group (`DR-30` `ADR-30B.4`).
const CanonicalUseSymbol = struct {
    /// Imported symbol or nominal type identifier lexeme.
    name: []const u8,
    /// Optional `as <alias>` target lexeme (`null` when unaliased; `"_"` for anonymous trait imports).
    alias: ?[]const u8 = null,
    /// Nested 1-level enum/type variant bindings (`empty` for plain `SymbolBinding`).
    variants: std.ArrayList(CanonicalUseVariant) = .empty,
    /// Whether nested `Type.{…}` braces were explicitly used in source (`false` for `Type.Var`).
    has_variant_braces: bool = false,
    /// Whether nested `Type.{…}` carried a user trailing comma.
    has_variant_trailing_comma: bool = false,

    /// Releases `variants` storage back to `allocator`.
    fn deinit(self: *CanonicalUseSymbol, allocator: std.mem.Allocator) void {
        self.variants.deinit(allocator);
        self.* = undefined;
    }

    /// Orders symbols ASCII-lexicographically (`TYPE_IDENT`/`CONST_IDENT` before `ident`, plain symbol before variants).
    pub fn lessThan(_: void, lhs: CanonicalUseSymbol, rhs: CanonicalUseSymbol) bool {
        const name_cmp = std.mem.order(u8, lhs.name, rhs.name);
        if (name_cmp != .eq) return name_cmp == .lt;
        const lhs_has_vars = lhs.variants.items.len > 0;
        const rhs_has_vars = rhs.variants.items.len > 0;
        if (lhs_has_vars != rhs_has_vars) return !lhs_has_vars;
        const lhs_alias = lhs.alias orelse "";
        const rhs_alias = rhs.alias orelse "";
        return std.mem.order(u8, lhs_alias, rhs_alias) == .lt;
    }
};

/// Merged, deduplicated 4-tier header `use` statement bucket (`DR-33` §3.1 Steps 1–5).
const CanonicalMergedUse = struct {
    /// Visibility sub-tier (`0` = private, `1` = `pub(super)`, `2` = `pub(pkg)`, `3` = `pub`, `4` = custom).
    vis_rank: u8 = 0,
    /// Owned visibility modifier text (`""`, `"pub(super)"`, `"pub(pkg)"`, `"pub"`).
    vis_text: []u8 = &.{},
    /// Owned canonical stacked attribute text (`"@cfg(…)"`, or `""` when unattributed).
    attrs_text: []u8 = &.{},
    /// Canonical 4-tier rank (`0` = `cx`/`core`, `1` = external/`"…"`, `2` = `<own_pkg>`/`pkg`, `3` = `../` & `./`).
    tier: u8,
    /// Owned normalized `/` module specifier (`"cx/fs"`, `"./pass1"`, `"../ir"`, or `"\"url@ver\""`).
    mod_path: []u8,
    /// Whether `mod_path` is a quoted inline package string literal (`"…"`).
    is_string_spec: bool = false,
    /// Whether the default leaf module name is bound (`use ./fs;`, `use ./fs as fs;`, or `use ./fs & .FsError;`).
    binds_default_mod: bool = false,
    /// Sorted, deduplicated non-identity explicit module aliases (`as vfs`; never contains default leaf or `"_"`).
    explicit_mod_aliases: std.ArrayList([]const u8) = .empty,
    /// Whether `use <mod_path> as _;` appeared in this bucket.
    has_discard_mod: bool = false,
    /// Sorted, deduplicated symbols and 1-level variant groups imported from `mod_path`.
    symbols: std.ArrayList(CanonicalUseSymbol) = .empty,
    /// Whether a single unmerged braced `use` carried a trailing comma inside `.{ …, }`.
    has_trailing_comma: bool = false,
    /// Number of source `.use_item` declarations merged into this canonical entry.
    source_count: usize = 1,
    /// Original 0-based order of the first contributing `.use_item` for stable tie-breaking.
    orig_order: usize = 0,

    /// Releases owned `vis_text`, `attrs_text`, `mod_path`, `explicit_mod_aliases`, and `symbols` allocations.
    fn deinit(self: *CanonicalMergedUse, allocator: std.mem.Allocator) void {
        if (self.vis_text.len > 0) allocator.free(self.vis_text);
        if (self.attrs_text.len > 0) allocator.free(self.attrs_text);
        allocator.free(self.mod_path);
        self.explicit_mod_aliases.deinit(allocator);
        for (self.symbols.items) |*sym| sym.deinit(allocator);
        self.symbols.deinit(allocator);
        self.* = undefined;
    }

    /// Orders merged `use` buckets by `(private < re-export, tier ASC, named < quoted, ../ hops DESC, mod_path ASC, vis_rank ASC, attrs ASC)`.
    pub fn lessThan(_: void, lhs: CanonicalMergedUse, rhs: CanonicalMergedUse) bool {
        const lhs_is_reexport = lhs.vis_rank != 0;
        const rhs_is_reexport = rhs.vis_rank != 0;
        if (lhs_is_reexport != rhs_is_reexport) return !lhs_is_reexport;
        if (lhs.tier != rhs.tier) return lhs.tier < rhs.tier;
        if (lhs.is_string_spec != rhs.is_string_spec) return !lhs.is_string_spec;
        if (lhs.tier == 3) {
            const lhs_hops = countUseParentClimbHops(lhs.mod_path);
            const rhs_hops = countUseParentClimbHops(rhs.mod_path);
            if (lhs_hops != rhs_hops) return lhs_hops > rhs_hops;
        }
        const path_cmp = std.mem.order(u8, lhs.mod_path, rhs.mod_path);
        if (path_cmp != .eq) return path_cmp == .lt;
        if (lhs.vis_rank != rhs.vis_rank) return lhs.vis_rank < rhs.vis_rank;
        const vis_cmp = std.mem.order(u8, lhs.vis_text, rhs.vis_text);
        if (vis_cmp != .eq) return vis_cmp == .lt;
        const attr_cmp = std.mem.order(u8, lhs.attrs_text, rhs.attrs_text);
        if (attr_cmp != .eq) return attr_cmp == .lt;
        const lhs_primary_alias = if (lhs.binds_default_mod)
            ""
        else if (lhs.explicit_mod_aliases.items.len > 0)
            lhs.explicit_mod_aliases.items[0]
        else
            "";
        const rhs_primary_alias = if (rhs.binds_default_mod)
            ""
        else if (rhs.explicit_mod_aliases.items.len > 0)
            rhs.explicit_mod_aliases.items[0]
        else
            "";
        const alias_cmp = std.mem.order(u8, lhs_primary_alias, rhs_primary_alias);
        if (alias_cmp != .eq) return alias_cmp == .lt;
        return lhs.orig_order < rhs.orig_order;
    }
};

/// Parsed prefix, body, and closing delimiter slices of a multiline `"<newline> … "` literal (`DR-24` §4.1).
const ParsedMultilineLiteral = struct {
    /// Opening prefix through `"` (e.g., `"`, `f"`, `f#"`, `r"`, `r#"`, `b"`, `br#"`).
    open_header: []const u8,
    /// Raw body bytes strictly after the opening `\r?\n` and before the closing `"[#*]`.
    body_after_open_nl: []const u8,
    /// Closing delimiter slice (`"` followed by matching `#` count).
    close_delim: []const u8,
    /// Whether the literal uses raw `r` / `br` escaping rules.
    is_raw: bool,
    /// Whether the literal uses byte `b` / `br` prefix rules.
    is_byte: bool,
    /// Whether the literal uses `f` / `f#` format interpolation (`ADR-24B`).
    is_fmt: bool,
};

/// Canonical 4-tier `@attribute` sort rank entry (`ADR-24C`).
const AttrSortRank = struct {
    /// Canonical tier (`1..4`: `1` = `@cfg`/`@allow`, `2` = `@repr`/`@link`, `3` = `@derive`/domain, `4` = contracts/hints).
    tier: u8,
    /// Deterministic sub-order within `tier`.
    sub_rank: u8,
};

/// Sortable entry for contiguous comment-free `.attribute` sequences (`ADR-24C`).
const SortedAttrEntry = struct {
    /// CST node index of the `.attribute` node.
    node_idx: CstNodeIndex,
    /// Canonical tier (`1..4`).
    tier: u8,
    /// `true` when this attribute is a parameterless Tier-4 marker (`@inline @no_alloc @no_panic @must_use`).
    is_trailing_marker: bool,
    /// Deterministic sub-order within `tier`.
    sub_rank: u8,
    /// Original 0-based position for stable tie-breaking.
    orig_order: usize,

    /// Orders attributes by `(tier ASC, is_trailing_marker ASC, sub_rank ASC, orig_order ASC)`.
    pub fn lessThan(_: void, lhs: SortedAttrEntry, rhs: SortedAttrEntry) bool {
        if (lhs.tier != rhs.tier) return lhs.tier < rhs.tier;
        if (lhs.is_trailing_marker != rhs.is_trailing_marker) return !lhs.is_trailing_marker;
        if (lhs.sub_rank != rhs.sub_rank) return lhs.sub_rank < rhs.sub_rank;
        return lhs.orig_order < rhs.orig_order;
    }
};

/// Single parsed argument inside a comment-free `@repr(…)` or `@link(…)` attribute (`ADR-24C`).
const CanonicalAttrArg = struct {
    /// Leading identifier token for `key: expr` arguments (`.none` when positional).
    key_tok: TokenIndex = .none,
    /// Separator `:` / `=` token for `key: expr` arguments (`.none` when positional).
    sep_tok: TokenIndex = .none,
    /// Expression CST subtree of the argument value.
    val_cst: CstNodeIndex,
    /// Canonical key-order rank (`0..4`).
    rank: u8,
    /// Original 0-based argument index for stable tie-breaking.
    orig_order: usize,

    /// Orders `@repr` / `@link` arguments by `(rank ASC, orig_order ASC)`.
    pub fn lessThan(_: void, lhs: CanonicalAttrArg, rhs: CanonicalAttrArg) bool {
        if (lhs.rank != rhs.rank) return lhs.rank < rhs.rank;
        return lhs.orig_order < rhs.orig_order;
    }
};

/// Single conditional arm in a flattened fat-arrow `if c1 => v1 else if c2 => v2 else v3` chain (`ADR-24D`).
const FatArrowIfArm = struct {
    /// `else` token preceding `if` (`TokenIndex.none` on the first arm).
    leading_else_tok: TokenIndex = .none,
    /// `if` keyword token of this arm.
    if_tok: TokenIndex,
    /// `.if_cond` CST node of this arm.
    cond_id: CstNodeIndex,
    /// `=>` fat-arrow token of this arm.
    arrow_tok: TokenIndex,
    /// Branch expression CST node of this arm.
    then_id: CstNodeIndex,
};

/// Precedence tiers of the unified 4-tier `Type` grammar (`DR-22` Sections 1.3 & 3.3).
const TypePrec = enum(u8) {
    /// Unparenthesized open context (`|`, `+`, `is`/`where`, `distinct`).
    tier0_open = 0,
    /// Non-associative `Ok ! Err` result type (`Tier 1`).
    tier1_result = 1,
    /// Prefix `&T`, `&mut T`, `&out T`, `own T`, `~T` (`Tier 2`).
    tier2_prefix = 2,
    /// Postfix `T?` optional type (`Tier 3`).
    tier3_postfix = 3,
    /// Atomic/primary types (`T`, `&[T]`, `*T`, `*mut T`, `[T; N]`, `(T, U)`, `fn()`, `|…|`) (`Tier 4`).
    tier4_primary = 4,
};

/// Canonicalizable standard-library `Option[T]` or `Result[T, E]` generic `.named_type` (`DR-22` §3.4).
const CanonicalStdlibType = union(enum) {
    /// `Option[T]` rewritable to `T?`.
    option: struct {
        name_tok: TokenIndex,
        close_bracket_tok: TokenIndex,
        inner_type_id: CstNodeIndex,
    },
    /// `Result[T, E]` rewritable to `T!E`.
    result: struct {
        name_tok: TokenIndex,
        close_bracket_tok: TokenIndex,
        ok_type_id: CstNodeIndex,
        err_type_id: CstNodeIndex,
    },
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical maximum column width for `corex fmt` (`DR-03` Section 7 & `DR-14` Section 1.2).
pub const MAX_LINE_WIDTH: u16 = 100;
/// Canonical block and group indentation step in spaces (`4` spaces).
pub const INDENT_SPACES: u16 = 4;
/// Sentinel `flat_width` value (`0xFFFF`) marking multiline or broken groups.
pub const INF_WIDTH: u16 = 0xFFFF;
/// Maximum byte length of a single `.text` instruction chunk (`0xFFFE` = `65,534`).
pub const MAX_TEXT_CHUNK_LEN: u16 = 0xFFFE;
/// Minimum number of elements (`> 8`) required to activate `GroupMode.columnar_grid` on literal arrays.
pub const COLUMNAR_GRID_MIN_ELEMENTS: usize = 9;
/// Maximum number of columns per row when rendering a `GroupMode.columnar_grid` literal array.
pub const COLUMNAR_GRID_MAX_COLS: usize = 8;
/// `DocInst.mode_or_delta` `.nop` payload marking the start of a range-formatting slice (`1`).
const RANGE_ANCHOR_START: u8 = 1;
/// `DocInst.mode_or_delta` `.nop` payload marking the end of a range-formatting slice (`2`).
const RANGE_ANCHOR_END: u8 = 2;
/// Maximum nested `f"…"` interpolation hole formatting depth (`4`, `ADR-24B`).
const MAX_FMT_HOLE_FORMAT_DEPTH: u8 = 4;
/// Synthetic wrapper prefix used when formatting single-line `{Expr}` holes inside `f"…"` literals.
const FMT_HOLE_WRAPPER_PREFIX: []const u8 = "fn cx_fmt_hole() {\n    let cx_hole_val = ";
/// Synthetic wrapper suffix used when formatting single-line `{Expr}` holes inside `f"…"` literals.
const FMT_HOLE_WRAPPER_SUFFIX: []const u8 = ";\n}\n";

/// $O(1)$ lookup table mapping built-in `@attribute` names to their canonical 4-tier sort rank (`ADR-24C`).
const CANONICAL_ATTR_TIER_MAP = std.StaticStringMap(AttrSortRank).initComptime(.{
    .{ "allow", AttrSortRank{ .tier = 1, .sub_rank = 1 } },
    .{ "arg", AttrSortRank{ .tier = 3, .sub_rank = 14 } },
    .{ "attribute_schema", AttrSortRank{ .tier = 3, .sub_rank = 0 } },
    .{ "bench", AttrSortRank{ .tier = 3, .sub_rank = 19 } },
    .{ "borrowed", AttrSortRank{ .tier = 4, .sub_rank = 13 } },
    .{ "builder", AttrSortRank{ .tier = 3, .sub_rank = 10 } },
    .{ "builder_item", AttrSortRank{ .tier = 3, .sub_rank = 11 } },
    .{ "byte_len", AttrSortRank{ .tier = 4, .sub_rank = 21 } },
    .{ "cfg", AttrSortRank{ .tier = 1, .sub_rank = 0 } },
    .{ "cli_command", AttrSortRank{ .tier = 3, .sub_rank = 13 } },
    .{ "cold", AttrSortRank{ .tier = 4, .sub_rank = 2 } },
    .{ "component", AttrSortRank{ .tier = 3, .sub_rank = 7 } },
    .{ "constructor", AttrSortRank{ .tier = 3, .sub_rank = 9 } },
    .{ "consumes", AttrSortRank{ .tier = 4, .sub_rank = 22 } },
    .{ "deprecated", AttrSortRank{ .tier = 1, .sub_rank = 3 } },
    .{ "derive", AttrSortRank{ .tier = 3, .sub_rank = 1 } },
    .{ "escapes", AttrSortRank{ .tier = 4, .sub_rank = 14 } },
    .{ "expect", AttrSortRank{ .tier = 1, .sub_rank = 2 } },
    .{ "export", AttrSortRank{ .tier = 2, .sub_rank = 3 } },
    .{ "extern", AttrSortRank{ .tier = 2, .sub_rank = 6 } },
    .{ "fbip", AttrSortRank{ .tier = 4, .sub_rank = 10 } },
    .{ "fix_inline", AttrSortRank{ .tier = 1, .sub_rank = 4 } },
    .{ "flag", AttrSortRank{ .tier = 3, .sub_rank = 15 } },
    .{ "free_with", AttrSortRank{ .tier = 4, .sub_rank = 23 } },
    .{ "from", AttrSortRank{ .tier = 3, .sub_rank = 2 } },
    .{ "gpu_kernel", AttrSortRank{ .tier = 3, .sub_rank = 17 } },
    .{ "ifunc", AttrSortRank{ .tier = 2, .sub_rank = 7 } },
    .{ "inline", AttrSortRank{ .tier = 4, .sub_rank = 0 } },
    .{ "interior_mutable", AttrSortRank{ .tier = 3, .sub_rank = 20 } },
    .{ "lang", AttrSortRank{ .tier = 2, .sub_rank = 9 } },
    .{ "linear", AttrSortRank{ .tier = 3, .sub_rank = 3 } },
    .{ "link", AttrSortRank{ .tier = 2, .sub_rank = 1 } },
    .{ "link_lib", AttrSortRank{ .tier = 2, .sub_rank = 2 } },
    .{ "local", AttrSortRank{ .tier = 4, .sub_rank = 11 } },
    .{ "max_stack", AttrSortRank{ .tier = 4, .sub_rank = 6 } },
    .{ "may_be_null", AttrSortRank{ .tier = 4, .sub_rank = 18 } },
    .{ "must_use", AttrSortRank{ .tier = 4, .sub_rank = 8 } },
    .{ "must_vectorize", AttrSortRank{ .tier = 4, .sub_rank = 9 } },
    .{ "no_alloc", AttrSortRank{ .tier = 4, .sub_rank = 3 } },
    .{ "no_block", AttrSortRank{ .tier = 4, .sub_rank = 5 } },
    .{ "no_panic", AttrSortRank{ .tier = 4, .sub_rank = 4 } },
    .{ "noinline", AttrSortRank{ .tier = 4, .sub_rank = 1 } },
    .{ "non_null", AttrSortRank{ .tier = 4, .sub_rank = 17 } },
    .{ "not_send", AttrSortRank{ .tier = 3, .sub_rank = 4 } },
    .{ "not_sync", AttrSortRank{ .tier = 3, .sub_rank = 5 } },
    .{ "null_terminated", AttrSortRank{ .tier = 4, .sub_rank = 19 } },
    .{ "out_param", AttrSortRank{ .tier = 4, .sub_rank = 16 } },
    .{ "overload", AttrSortRank{ .tier = 3, .sub_rank = 12 } },
    .{ "owned_by_caller", AttrSortRank{ .tier = 4, .sub_rank = 15 } },
    .{ "repr", AttrSortRank{ .tier = 2, .sub_rank = 0 } },
    .{ "route", AttrSortRank{ .tier = 3, .sub_rank = 16 } },
    .{ "secret", AttrSortRank{ .tier = 3, .sub_rank = 6 } },
    .{ "simd", AttrSortRank{ .tier = 2, .sub_rank = 10 } },
    .{ "slice_len", AttrSortRank{ .tier = 4, .sub_rank = 20 } },
    .{ "soa", AttrSortRank{ .tier = 2, .sub_rank = 11 } },
    .{ "state", AttrSortRank{ .tier = 3, .sub_rank = 8 } },
    .{ "std_cap_boundary", AttrSortRank{ .tier = 4, .sub_rank = 7 } },
    .{ "test", AttrSortRank{ .tier = 3, .sub_rank = 18 } },
    .{ "thread_local", AttrSortRank{ .tier = 2, .sub_rank = 8 } },
    .{ "trusted", AttrSortRank{ .tier = 4, .sub_rank = 12 } },
    .{ "vectorize_width", AttrSortRank{ .tier = 4, .sub_rank = 24 } },
    .{ "wasm_export", AttrSortRank{ .tier = 2, .sub_rank = 4 } },
    .{ "wasm_import", AttrSortRank{ .tier = 2, .sub_rank = 5 } },
});

// --------------- wcwidth 3-Stage Trie (3,202 B) ---------------

/// Stage-1 index (`512 B`) mapping `256`-scalar BMP/SMP blocks (`(cp >> 2) >> 6`) to `WCWIDTH_S2` blocks.
const WCWIDTH_S1 = [512]u8{
    0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05,
    0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D,
    0x0E, 0x0F, 0x00, 0x10, 0x00, 0x00, 0x00, 0x11,
    0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x00, 0x00,
    0x18, 0x00, 0x00, 0x19, 0x00, 0x1A, 0x1B, 0x1C,
    0x00, 0x00, 0x00, 0x1D, 0x1E, 0x1F, 0x20, 0x21,
    0x22, 0x23, 0x24, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x26, 0x00, 0x27, 0x00,
    0x28, 0x29, 0x2A, 0x2B, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x2C,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x25, 0x25, 0x2D, 0x00, 0x00, 0x2E, 0x2F,
    0x00, 0x30, 0x31, 0x32, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x33, 0x00, 0x00, 0x34, 0x35, 0x36,
    0x37, 0x38, 0x39, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
    0x3F, 0x40, 0x41, 0x00, 0x42, 0x43, 0x44, 0x45,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x46, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x47, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x49, 0x00, 0x00, 0x00, 0x4A,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25,
    0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x25, 0x4B,
    0x25, 0x25, 0x25, 0x25, 0x4C, 0x4D, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4E,
    0x25, 0x4F, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x51, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x52,
    0x00, 0x53, 0x54, 0x55, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x56, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x57, 0x49, 0x58, 0x00, 0x59, 0x5A, 0x00, 0x00,
    0x5B, 0x5C, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x5D, 0x5E, 0x5F, 0x60, 0x61, 0x62, 0x63, 0x64,
    0x00, 0x65, 0x66, 0x00, 0x00, 0x00, 0x00, 0x00,
};

/// Stage-2 index (`1,648 B`, `103` unique 8-way blocks) mapping `(s2_blk << 3) | ((byte_idx >> 3) & 7)` to `WCWIDTH_POOL`.
const WCWIDTH_S2 = [824]u16{
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x001C, 0x001C, 0x001C, 0x0392, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0207, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x01DA, 0x001D, 0x0300, 0x00D2,
    0x016A, 0x00D2, 0x01FE, 0x0185, 0x00D2, 0x00D2, 0x0085, 0x0406,
    0x0099, 0x003D, 0x00C2, 0x00D2, 0x00D2, 0x01EA, 0x00D2, 0x002E,
    0x011F, 0x01D6, 0x00E7, 0x00D2, 0x0298, 0x00D2, 0x0019, 0x001C,
    0x00C4, 0x015F, 0x0178, 0x012D, 0x00A6, 0x0182, 0x0111, 0x015E,
    0x0248, 0x0182, 0x0154, 0x01F8, 0x0248, 0x0182, 0x039E, 0x0084,
    0x00A6, 0x03C1, 0x0243, 0x012D, 0x03C0, 0x00D2, 0x0257, 0x00D2,
    0x031F, 0x012E, 0x03A8, 0x012D, 0x00A6, 0x03C1, 0x02D8, 0x012D,
    0x0181, 0x0302, 0x0111, 0x012D, 0x00A6, 0x00D2, 0x03B5, 0x00D2,
    0x00D2, 0x034B, 0x0211, 0x00D2, 0x00D2, 0x0318, 0x0070, 0x00D2,
    0x0215, 0x024B, 0x00D2, 0x040A, 0x0172, 0x0041, 0x03BF, 0x00D2,
    0x00D2, 0x02F9, 0x000A, 0x01EE, 0x00B2, 0x00D2, 0x00D2, 0x00D2,
    0x0280, 0x0280, 0x02C9, 0x001C, 0x001C, 0x001C, 0x001C, 0x001C,
    0x00D2, 0x00D2, 0x00E6, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x0004, 0x0080, 0x0080, 0x0080, 0x00D2, 0x0109, 0x023B, 0x00D2,
    0x01F4, 0x00D2, 0x00D2, 0x00D2, 0x0247, 0x00A4, 0x00D2, 0x00D2,
    0x00D2, 0x03E1, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x0329, 0x00D2, 0x01C9, 0x0400, 0x00D2, 0x003D, 0x00C1, 0x00D2,
    0x0039, 0x0130, 0x03C0, 0x0366, 0x0181, 0x0000, 0x00D2, 0x0352,
    0x00D2, 0x0159, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00BC, 0x02D1,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x001C, 0x001C,
    0x01F4, 0x0070, 0x00D2, 0x0392, 0x00D2, 0x00D2, 0x003D, 0x0044,
    0x02DC, 0x0326, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x007B,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0321,
    0x01B4, 0x02AC, 0x038A, 0x00C5, 0x037F, 0x014C, 0x0330, 0x0145,
    0x01B1, 0x01C4, 0x0384, 0x00D2, 0x028E, 0x018E, 0x00D2, 0x00D2,
    0x00C6, 0x00D2, 0x004E, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0230,
    0x00D2, 0x00D2, 0x00D2, 0x00A7, 0x00D2, 0x00D2, 0x00D2, 0x001C,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x033B, 0x0280, 0x0280, 0x013E,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x03D5, 0x0370,
    0x0280, 0x0226, 0x03D2, 0x0280, 0x0197, 0x0280, 0x0280, 0x0280,
    0x03D1, 0x02A2, 0x0280, 0x01A7, 0x0276, 0x0280, 0x0280, 0x026E,
    0x0272, 0x0280, 0x02B0, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0220, 0x0280, 0x019E, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x0357, 0x00FD, 0x00D2, 0x00D2, 0x0217,
    0x00FA, 0x00D9, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x02DA, 0x0029,
    0x00D2, 0x00EE, 0x02E3, 0x0281, 0x00C4, 0x00F2, 0x00D2, 0x00A5,
    0x00D2, 0x0093, 0x0262, 0x0182, 0x00D2, 0x03A2, 0x00A6, 0x009E,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00B8,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x038E, 0x001C, 0x001C,
    0x01C7, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x0061, 0x029E, 0x0275, 0x028B, 0x00D2, 0x00D2, 0x00D2, 0x00A7,
    0x03D2, 0x0280, 0x0280, 0x00D1, 0x00D2, 0x0320, 0x00D2, 0x0378,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0315,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0320,
    0x00D2, 0x00D2, 0x00D2, 0x020A, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x0036, 0x03DB, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0247,
    0x00D2, 0x0038, 0x00D2, 0x0294, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0306, 0x00D2, 0x003A,
    0x00D2, 0x00D2, 0x01EA, 0x00D2, 0x0180, 0x00D2, 0x00D2, 0x00D2,
    0x00A6, 0x003B, 0x00C3, 0x03C4, 0x0181, 0x00DD, 0x00A3, 0x00D2,
    0x00C4, 0x02EF, 0x00D2, 0x0049, 0x0181, 0x00FF, 0x01BA, 0x00D2,
    0x00D2, 0x0235, 0x00A6, 0x00D2, 0x00D2, 0x00D2, 0x00A7, 0x0212,
    0x0181, 0x0302, 0x0320, 0x0252, 0x00D2, 0x00A8, 0x02F4, 0x0248,
    0x00D2, 0x003B, 0x03B9, 0x00D2, 0x00D2, 0x025B, 0x00E5, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0115, 0x0009, 0x00D2,
    0x00D2, 0x0266, 0x0320, 0x00D2, 0x00D2, 0x03F3, 0x00D2, 0x00D2,
    0x0249, 0x0124, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x02E8, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x03F9, 0x00FC, 0x00D2, 0x00D2, 0x00D2, 0x0127, 0x0320,
    0x0312, 0x00AA, 0x03CA, 0x00D2, 0x03AE, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x0396, 0x00D2, 0x00D2, 0x0017, 0x008D, 0x00D2, 0x00D2,
    0x00D2, 0x01E2, 0x03F7, 0x00D2, 0x01BE, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0304,
    0x0181, 0x020A, 0x03BA, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x003D, 0x0166, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00FD, 0x035C, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0360,
    0x00D2, 0x006E, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x004A, 0x00D2, 0x036B, 0x00D2, 0x00D2, 0x0342,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x013D,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x03D5, 0x00C5,
    0x00CF, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x030A,
    0x0280, 0x0012, 0x0075, 0x02BD, 0x0280, 0x0280, 0x0280, 0x0280,
    0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280, 0x013C,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D3, 0x0039, 0x00D2, 0x00D2,
    0x001C, 0x0025, 0x00C3, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x03E8, 0x0106, 0x017E, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x0008, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x0280, 0x0280, 0x0374, 0x0374, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x001C, 0x0201, 0x001C, 0x03ED, 0x0264, 0x01DE, 0x00D2, 0x00D2,
    0x01CF, 0x011C, 0x00D2, 0x00D2, 0x004A, 0x00D2, 0x00D2, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x03BD, 0x00D2, 0x0347,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0347,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0081,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x006E, 0x00D2,
    0x00D2, 0x00D2, 0x0071, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x01C5, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x018A, 0x00D2,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x0054, 0x00D2, 0x00D2, 0x00D2,
    0x0138, 0x013C, 0x0069, 0x03D9, 0x00D2, 0x00D2, 0x00D2, 0x00D2,
    0x0280, 0x0335, 0x0280, 0x02C1, 0x013E, 0x0280, 0x022B, 0x0284,
    0x0280, 0x0272, 0x02C8, 0x0280, 0x0280, 0x0280, 0x0280, 0x01A9,
    0x0280, 0x03D3, 0x0193, 0x0141, 0x0323, 0x01C5, 0x00D2, 0x01A0,
    0x0280, 0x0280, 0x013F, 0x00D2, 0x0280, 0x0280, 0x02B7, 0x00CA,
    0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x00D2, 0x02A7,
    0x0139, 0x0273, 0x0339, 0x0280, 0x0280, 0x0280, 0x0280, 0x0280,
    0x00D2, 0x00D2, 0x00D2, 0x021C, 0x027C, 0x0280, 0x0059, 0x0065,
};

/// Stage-3 shortest-superstring overlapped 2-bit width leaf pool (`1,042 B`, 4 scalars per byte).
const WCWIDTH_POOL = [1042]u8{
    0x05, 0x50, 0x10, 0x50, 0x55, 0x55, 0x55, 0x55,
    0x05, 0x54, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x50, 0x05, 0x6A, 0x55, 0x55, 0x55, 0x65, 0x55,
    0x55, 0x55, 0x55, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00,
    0x50, 0x00, 0x00, 0x00, 0x00, 0x50, 0x55, 0x55,
    0x15, 0x00, 0x00, 0x55, 0x55, 0x51, 0x01, 0x41,
    0x55, 0x00, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x54, 0x55, 0x55, 0x55, 0x55, 0x15, 0x55, 0x55,
    0x55, 0x55, 0x56, 0x59, 0x55, 0x55, 0x55, 0x65,
    0xA9, 0xAA, 0x6A, 0x55, 0xA5, 0xAA, 0xAA, 0xAA,
    0x96, 0x00, 0x00, 0x00, 0x00, 0xAA, 0xAA, 0x5A,
    0x55, 0xAA, 0xAA, 0x56, 0x55, 0x5A, 0x55, 0x55,
    0x55, 0x55, 0x00, 0x40, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x6A, 0x59, 0x55, 0x55, 0xA9, 0x56, 0x96,
    0x55, 0x55, 0x55, 0x55, 0x05, 0x55, 0x55, 0x55,
    0x55, 0x55, 0x05, 0x00, 0x10, 0x00, 0x00, 0x05,
    0x00, 0x04, 0x41, 0x55, 0x55, 0x01, 0x40, 0x41,
    0x41, 0x55, 0x55, 0x55, 0x15, 0x51, 0x55, 0x55,
    0x55, 0x50, 0x55, 0x45, 0x55, 0x55, 0x51, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x15, 0x00,
    0x14, 0x40, 0x45, 0x41, 0x55, 0x51, 0x55, 0x55,
    0x55, 0x51, 0x54, 0x51, 0x55, 0x55, 0x55, 0x55,
    0x40, 0x00, 0x00, 0x00, 0x40, 0x55, 0x55, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x95, 0x56, 0x55, 0xAA,
    0xAA, 0x56, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x55, 0x41, 0x55, 0x54, 0x55, 0x55, 0x55,
    0x55, 0x15, 0x40, 0x41, 0x51, 0x04, 0x55, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x55, 0x01, 0x55, 0x05,
    0x00, 0x50, 0x55, 0x55, 0x55, 0x55, 0x15, 0x05,
    0x50, 0x50, 0x45, 0x45, 0x15, 0x55, 0x55, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x05, 0x00, 0x40, 0x01,
    0x00, 0x55, 0x55, 0x55, 0x55, 0x55, 0x10, 0x00,
    0x50, 0x01, 0x54, 0x55, 0x51, 0x55, 0x55, 0x55,
    0x55, 0x05, 0x50, 0x55, 0x10, 0x04, 0x40, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x05, 0x10, 0x00, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x00, 0x05, 0x55, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x55, 0x04, 0x40, 0x54,
    0x6A, 0x55, 0x55, 0x55, 0xAA, 0xAA, 0xAA, 0xAA,
    0xAA, 0xAA, 0xAA, 0x55, 0x55, 0x55, 0x55, 0x65,
    0x55, 0xA5, 0x59, 0x65, 0x59, 0x55, 0xA5, 0x55,
    0x55, 0x55, 0x55, 0x69, 0x41, 0x15, 0x14, 0x50,
    0x51, 0x55, 0x55, 0x55, 0x00, 0x00, 0x05, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x55, 0x45, 0x54, 0x15,
    0x00, 0x00, 0x00, 0x50, 0x55, 0x55, 0x00, 0x00,
    0x40, 0x54, 0x00, 0x04, 0x55, 0x01, 0x00, 0x00,
    0x01, 0x00, 0x54, 0x51, 0x01, 0x00, 0x55, 0x55,
    0x05, 0x50, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x54, 0x55, 0x55, 0x55, 0x95, 0x55, 0x55,
    0x55, 0x55, 0x56, 0x55, 0x55, 0x95, 0x6A, 0xAA,
    0xAA, 0xAA, 0xAA, 0xAA, 0x6A, 0x81, 0xAA, 0x6A,
    0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x95, 0xAA,
    0xA8, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0x96, 0x55, 0x59, 0xA5, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x5A, 0x55, 0x55, 0x01, 0x14, 0x55, 0x55,
    0x55, 0x55, 0x50, 0x11, 0x55, 0x55, 0x56, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x45, 0x00,
    0x40, 0x00, 0x00, 0x00, 0x00, 0x14, 0x00, 0x01,
    0x01, 0x50, 0x55, 0x55, 0x55, 0x55, 0x01, 0x00,
    0x00, 0x00, 0x55, 0x55, 0x55, 0x55, 0x01, 0x40,
    0x45, 0x10, 0x55, 0x05, 0x00, 0x00, 0x54, 0x55,
    0x55, 0x55, 0x01, 0x54, 0x55, 0x55, 0x15, 0x00,
    0x55, 0x55, 0x55, 0x55, 0x50, 0x51, 0x55, 0x55,
    0x15, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x15,
    0x00, 0x50, 0x55, 0x55, 0x55, 0x55, 0x55, 0x05,
    0x40, 0x55, 0x15, 0x00, 0x40, 0x55, 0x55, 0x55,
    0x55, 0x55, 0x55, 0x50, 0x55, 0x55, 0x55, 0x55,
    0xAA, 0xAA, 0xAA, 0x56, 0xAA, 0xAA, 0xAA, 0xAA,
    0x0A, 0xA0, 0xAA, 0xAA, 0xAA, 0x6A, 0x95, 0xAA,
    0x55, 0x55, 0x55, 0x15, 0x50, 0x55, 0x55, 0x55,
    0x15, 0x50, 0x04, 0x55, 0x45, 0x01, 0x00, 0x00,
    0x55, 0x55, 0x51, 0x01, 0x54, 0x55, 0x51, 0x55,
    0x41, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x11, 0x51, 0x55, 0x05, 0x00, 0x54, 0x00, 0x54,
    0x55, 0x55, 0x51, 0x55, 0x55, 0x55, 0x55, 0x15,
    0x00, 0x44, 0x15, 0x55, 0x55, 0x54, 0x55, 0x55,
    0x55, 0x55, 0x15, 0x00, 0x40, 0x11, 0xAA, 0x5A,
    0x55, 0x95, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0xAA, 0x6A, 0xAA, 0xAA, 0xAA, 0xAA, 0x5A, 0x95,
    0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0x56, 0x56, 0xAA, 0xAA, 0x6A, 0xAA, 0x55, 0x55,
    0x55, 0x55, 0x55, 0xA9, 0x55, 0x55, 0x01, 0x50,
    0x55, 0x55, 0x55, 0x55, 0x50, 0x15, 0x00, 0x00,
    0x00, 0x00, 0xAA, 0xAA, 0xAA, 0xAA, 0xA9, 0xAA,
    0xAA, 0xAA, 0x55, 0x56, 0x55, 0x55, 0x55, 0x55,
    0xAA, 0xAA, 0x55, 0x55, 0xAA, 0xAA, 0xAA, 0xAA,
    0x5A, 0x55, 0x56, 0x6A, 0xA9, 0x55, 0xAA, 0x55,
    0x55, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0xA6, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0x2A, 0x04, 0x00, 0x54, 0x51, 0x55, 0x54, 0x50,
    0x55, 0x45, 0x55, 0x50, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x55, 0xA5, 0x55, 0x15, 0x00, 0x00, 0x50,
    0x55, 0x55, 0x55, 0x15, 0x00, 0x00, 0x41, 0x55,
    0x15, 0x00, 0x01, 0x00, 0x54, 0x55, 0x55, 0x45,
    0x44, 0x55, 0x55, 0x55, 0x01, 0x04, 0x00, 0x41,
    0x41, 0x10, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x15, 0x54, 0x55, 0x55, 0x55, 0x55, 0xAA, 0xA9,
    0xAA, 0x69, 0x01, 0x00, 0x40, 0x55, 0x55, 0x55,
    0x55, 0x55, 0x55, 0x55, 0x51, 0x00, 0x00, 0x54,
    0x54, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x69, 0x55, 0x55, 0x55, 0x55, 0x55, 0x15, 0x14,
    0x55, 0x5A, 0x55, 0x65, 0x55, 0x56, 0x55, 0x55,
    0xA9, 0xAA, 0x9A, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0xAA, 0x9A, 0xAA, 0x54, 0x55, 0x55, 0x5A, 0x55,
    0x55, 0x55, 0x00, 0x55, 0x55, 0x55, 0x55, 0x51,
    0x00, 0x40, 0x55, 0x45, 0x50, 0x11, 0x50, 0x55,
    0x55, 0x55, 0x15, 0x40, 0x00, 0x00, 0x50, 0x01,
    0x55, 0x55, 0x55, 0x55, 0x00, 0x54, 0x55, 0x55,
    0x15, 0x00, 0x00, 0x55, 0x55, 0x55, 0x15, 0x40,
    0x55, 0x55, 0x55, 0x55, 0xAA, 0xAA, 0xAA, 0xAA,
    0xAA, 0x6A, 0x55, 0x55, 0x00, 0x00, 0x00, 0x55,
    0x55, 0xA5, 0xAA, 0x95, 0x55, 0x55, 0x55, 0x66,
    0x95, 0x9A, 0x55, 0x55, 0xAA, 0xAA, 0xAA, 0x55,
    0x55, 0x55, 0x00, 0x00, 0x00, 0x00, 0x55, 0x55,
    0x55, 0x55, 0x00, 0x40, 0x00, 0x10, 0x01, 0x10,
    0x54, 0x51, 0x55, 0x55, 0x55, 0x55, 0x04, 0x14,
    0x54, 0x05, 0x04, 0x50, 0x55, 0x41, 0x55, 0x55,
    0x05, 0x00, 0x00, 0x40, 0x50, 0x55, 0x55, 0x45,
    0x55, 0x05, 0x44, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x45, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x14, 0x54, 0x55, 0x15, 0x55, 0x55, 0x01, 0x40,
    0x01, 0x55, 0xA9, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
    0xAA, 0xAA, 0x5A, 0x55, 0x55, 0x55, 0x55, 0x55,
    0x55, 0x40, 0x15, 0x54, 0x55, 0x45, 0x55, 0x01,
    0x55, 0x15, 0x50, 0x55, 0x15, 0x00, 0x00, 0x00,
    0x54, 0x55, 0x51, 0x55, 0x55, 0x15, 0x51, 0x00,
    0x10, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x15,
    0x44, 0x01, 0x00, 0x54, 0x15, 0x00, 0x00, 0x14,
    0x04, 0x50, 0x55, 0x55, 0x55, 0x55, 0x01, 0x00,
    0x00, 0x40,
};

// -------------------------------------- INTERNALS --------------------------------------

// ------------- Unicode 16.0 Display-Column Width --------------

/// Returns the Markus Kuhn / Unicode 16.0 terminal column width of `codepoint` (`-1` for C0/C1 controls, `0`, `1`, or `2`).
fn unicodeCharWidth(codepoint: u32) i8 {
    if (codepoint < 0xA0) {
        if (codepoint == 0) return 0;
        return if (codepoint < 0x20 or codepoint >= 0x7F) -1 else 1;
    }
    if ((codepoint >= 0x3400 and codepoint <= 0x4DBF) or
        (codepoint >= 0x4E00 and codepoint <= 0x9FFF) or
        (codepoint >= 0xAC00 and codepoint <= 0xD7A3))
    {
        return 2;
    }
    if (codepoint >= 0x20000) {
        if (codepoint <= 0x3FFFD) {
            return 2;
        } else if (codepoint >= 0xE0000 and codepoint <= 0xE0FFF) {
            return 0;
        }
        return 1;
    }
    const byte_idx: usize = @intCast((codepoint >> 2) & 0x7FFF);
    const s2_blk: usize = WCWIDTH_S1[(byte_idx >> 6) & 0x1FF];
    const raw_s2_idx: usize = (s2_blk << 3) | ((byte_idx >> 3) & 0x7);
    if (raw_s2_idx >= WCWIDTH_S2.len) return 1;
    const pool_off: usize = WCWIDTH_S2[raw_s2_idx];
    const raw_pool_idx: usize = pool_off + (byte_idx & 0x7);
    if (raw_pool_idx >= WCWIDTH_POOL.len) return 1;
    const packed_byte: u8 = WCWIDTH_POOL[raw_pool_idx];
    const crumb_shift: u3 = @intCast((codepoint & 3) << 1);
    return @intCast((packed_byte >> crumb_shift) & 0x3);
}

/// Measures the Unicode 16.0 terminal display-column width of raw source bytes `utf8_bytes` without unescaping.
fn unicodeSourceDisplayWidth(utf8_bytes: []const u8) usize {
    var total_cols: usize = 0;
    var prev_was_zwj = false;
    var has_odd_regional_indicator = false;
    var prev_base_cols: usize = 0;
    var cursor: usize = 0;

    while (cursor < utf8_bytes.len) {
        const first_byte = utf8_bytes[cursor];
        if (first_byte >= 0x20 and first_byte < 0x7F) {
            var ascii_end = cursor + 1;
            while (ascii_end < utf8_bytes.len and
                utf8_bytes[ascii_end] >= 0x20 and
                utf8_bytes[ascii_end] < 0x7F) : (ascii_end += 1)
            {}
            const ascii_run_len = ascii_end - cursor;
            if (prev_was_zwj) {
                total_cols += ascii_run_len - 1;
                prev_was_zwj = false;
                if (ascii_run_len > 1) prev_base_cols = 1;
            } else {
                total_cols += ascii_run_len;
                prev_base_cols = 1;
            }
            has_odd_regional_indicator = false;
            cursor = ascii_end;
            continue;
        }
        if (first_byte < 0x80) {
            has_odd_regional_indicator = false;
            prev_was_zwj = false;
            cursor += 1;
            continue;
        }

        const seq_len: usize = std.unicode.utf8ByteSequenceLength(first_byte) catch 0;
        var codepoint: u32 = 0xFFFD;
        var step_bytes: usize = 1;
        if (seq_len >= 2 and cursor + seq_len <= utf8_bytes.len) {
            if (std.unicode.utf8Decode(utf8_bytes[cursor .. cursor + seq_len])) |decoded_cp| {
                codepoint = decoded_cp;
                step_bytes = seq_len;
            } else |_| {}
        }
        cursor += step_bytes;

        if (codepoint == 0x200D) {
            prev_was_zwj = true;
            has_odd_regional_indicator = false;
        } else if (codepoint == 0xFE0F) {
            if (prev_base_cols == 1) {
                total_cols += 1;
                prev_base_cols = 2;
            }
            prev_was_zwj = false;
        } else if (codepoint == 0xFE0E) {
            if (prev_base_cols == 2) {
                total_cols -|= 1;
                prev_base_cols = 1;
            }
            prev_was_zwj = false;
        } else if (codepoint >= 0x1F3FB and codepoint <= 0x1F3FF) {
            if (prev_base_cols == 0) {
                total_cols += 2;
                prev_base_cols = 2;
            }
            prev_was_zwj = false;
            has_odd_regional_indicator = false;
        } else if (codepoint >= 0x1F1E6 and codepoint <= 0x1F1FF) {
            if (has_odd_regional_indicator) {
                has_odd_regional_indicator = false;
            } else {
                total_cols += 2;
                has_odd_regional_indicator = true;
                prev_base_cols = 2;
            }
            prev_was_zwj = false;
        } else {
            has_odd_regional_indicator = false;
            const raw_width = unicodeCharWidth(codepoint);
            const cols: usize = if (raw_width > 0) @intCast(raw_width) else 0;
            if (prev_was_zwj) {
                prev_was_zwj = false;
            } else if (cols > 0) {
                total_cols += cols;
                prev_base_cols = cols;
            }
        }
    }
    return total_cols;
}

/// Measures effective editor/terminal columns of `slice` (`@max(display_width, utf8_codepoints)`).
inline fn measureSourceColumns(slice: []const u8) usize {
    return @max(unicodeSourceDisplayWidth(slice), doc_ast_mod.countUtf8CodepointsLossy(slice));
}

// ---------------- Multiline String Indentation ----------------

/// Returns whether `line_slice` contains exclusively ASCII `' '` space bytes (`0..N` spaces).
inline fn isSpacesOnlyBlankLine(line_slice: []const u8) bool {
    for (line_slice) |byte_val| {
        if (byte_val != ' ') return false;
    }
    return true;
}

/// Returns whether `slice[start_idx..]` begins with at least `expected_hashes` `'#'` bytes.
inline fn hasHashPrefixAt(slice: []const u8, start_idx: usize, expected_hashes: usize) bool {
    if (start_idx + expected_hashes > slice.len) return false;
    var hash_idx: usize = 0;
    while (hash_idx < expected_hashes) : (hash_idx += 1) {
        if (slice[start_idx + hash_idx] != '#') return false;
    }
    return true;
}

/// Splits a dedented multiline string or byte-string `lexeme` (`([b][r[#*]]|f[#*])"\r?\n…"[#*]`), or returns `null`.
fn extractMultilineDedentedStringParts(lexeme: []const u8) ?ParsedMultilineLiteral {
    if (lexeme.len < 3) return null;
    var cursor: usize = 0;
    var is_byte = false;
    var is_raw = false;
    var is_fmt = false;

    if (lexeme[cursor] == 'b') {
        is_byte = true;
        cursor += 1;
        if (cursor < lexeme.len and lexeme[cursor] == 'r') {
            is_raw = true;
            cursor += 1;
        }
    } else if (lexeme[cursor] == 'r') {
        is_raw = true;
        cursor += 1;
    } else if (lexeme[cursor] == 'f') {
        is_fmt = true;
        cursor += 1;
    }

    var hash_count: usize = 0;
    if (is_raw or is_fmt) {
        while (cursor < lexeme.len and lexeme[cursor] == '#') : (cursor += 1) {
            hash_count += 1;
        }
    }
    if (cursor + 2 + hash_count > lexeme.len or lexeme[cursor] != '"') return null;

    const close_len: usize = 1 + hash_count;
    const close_pos: usize = lexeme.len - close_len;
    if (close_pos <= cursor) return null;
    if (!hasHashPrefixAt(lexeme, lexeme.len - hash_count, hash_count)) return null;
    if (lexeme[close_pos] != '"') return null;

    // Multiline mode activates strictly when the opening `"` is immediately followed by `\r?\n` (`ADR-24B`):
    var body_start: usize = cursor + 1;
    if (body_start < close_pos and lexeme[body_start] == '\r') {
        body_start += 1;
    }
    if (body_start >= close_pos or lexeme[body_start] != '\n') return null;
    body_start += 1;

    return .{
        .open_header = lexeme[0 .. cursor + 1],
        .body_after_open_nl = lexeme[body_start..close_pos],
        .close_delim = lexeme[close_pos..],
        .is_raw = is_raw,
        .is_byte = is_byte,
        .is_fmt = is_fmt,
    };
}

/// Returns whether `byte_val` is an ASCII identifier continuation character (`[A-Za-z0-9_]`).
inline fn isAsciiIdentContinueByte(byte_val: u8) bool {
    return std.ascii.isAlphanumeric(byte_val) or byte_val == '_';
}

/// Skips a non-interpolated `'…'`, `b'…'`, `"…"`, or `b"…"` literal inside an `{expr}` scan.
fn skipQuotedLiteralInHole(
    body_bytes: []const u8,
    after_open_idx: usize,
    quote_byte: u8,
) usize {
    var cursor = after_open_idx;
    while (cursor < body_bytes.len) {
        if (body_bytes[cursor] == '\\') {
            cursor = @min(cursor + 2, body_bytes.len);
            continue;
        }
        if (body_bytes[cursor] == quote_byte) {
            return cursor + 1;
        }
        cursor += 1;
    }
    return body_bytes.len;
}

/// Skips a raw `r"…"`, `r#"…"#`, `br"…"`, or `br#"…"#` literal inside an `{expr}` scan (`after_r_idx` past `'r'`).
fn skipRawStringInHole(body_bytes: []const u8, after_r_idx: usize) usize {
    var cursor = after_r_idx;
    var hash_count: usize = 0;
    while (cursor < body_bytes.len and body_bytes[cursor] == '#') : (cursor += 1) {
        hash_count += 1;
    }
    if (cursor >= body_bytes.len or body_bytes[cursor] != '"') return cursor;
    cursor += 1;

    while (cursor < body_bytes.len) {
        if (body_bytes[cursor] == '"' and hasHashPrefixAt(body_bytes, cursor + 1, hash_count)) {
            return cursor + 1 + hash_count;
        }
        cursor += 1;
    }
    return body_bytes.len;
}

/// Skips an interpolated `f"…"` or `f#"…"#` literal nested inside an `{expr}` scan (`after_f_idx` past `'f'`).
fn skipFmtStringInHole(body_bytes: []const u8, after_f_idx: usize) usize {
    var cursor = after_f_idx;
    var hash_count: usize = 0;
    while (cursor < body_bytes.len and body_bytes[cursor] == '#') : (cursor += 1) {
        hash_count += 1;
    }
    if (cursor >= body_bytes.len or body_bytes[cursor] != '"') return cursor;
    cursor += 1;

    while (cursor < body_bytes.len) {
        const cur_byte = body_bytes[cursor];
        if (cur_byte == '\\') {
            cursor = @min(cursor + 2, body_bytes.len);
            continue;
        }
        if (cur_byte == '"' and hasHashPrefixAt(body_bytes, cursor + 1, hash_count)) {
            return cursor + 1 + hash_count;
        }
        if (cur_byte == '{') {
            if (cursor + 1 < body_bytes.len and body_bytes[cursor + 1] == '{') {
                cursor += 2;
                continue;
            }
            cursor = skipInterpolationHoleInMultiline(body_bytes, cursor);
            continue;
        }
        cursor += 1;
    }
    return body_bytes.len;
}

/// Returns `true` when a top-level `:` inside an `f"…"` hole precedes a depth-0 `:=` binding before `}` (`SW-035`).
fn hasTopLevelWalrusBeforeHoleCloseInFmt(body_bytes: []const u8, after_colon_idx: usize) bool {
    if (after_colon_idx >= body_bytes.len) return false;
    if (after_colon_idx + 1 < body_bytes.len) {
        const align_cand = body_bytes[after_colon_idx + 1];
        if (align_cand == '<' or align_cand == '>' or align_cand == '^') return false;
    }

    var cursor = after_colon_idx;
    var brace_depth: u32 = 1;
    var paren_depth: u32 = 0;
    var bracket_depth: u32 = 0;
    while (cursor < body_bytes.len and brace_depth > 0) {
        const cur_byte = body_bytes[cursor];
        if (cur_byte == '{') {
            brace_depth += 1;
            cursor += 1;
        } else if (cur_byte == '}') {
            brace_depth -= 1;
            cursor += 1;
        } else if (cur_byte == '(') {
            paren_depth += 1;
            cursor += 1;
        } else if (cur_byte == ')') {
            paren_depth -|= 1;
            cursor += 1;
        } else if (cur_byte == '[') {
            bracket_depth += 1;
            cursor += 1;
        } else if (cur_byte == ']') {
            bracket_depth -|= 1;
            cursor += 1;
        } else if (cur_byte == ':' and brace_depth == 1 and paren_depth == 0 and bracket_depth == 0) {
            if (cursor + 1 < body_bytes.len and body_bytes[cursor + 1] == '=') {
                return true;
            }
            cursor += 1;
        } else if (cur_byte == 'r' and
            (cursor == 0 or !isAsciiIdentContinueByte(body_bytes[cursor - 1])) and
            cursor + 1 < body_bytes.len and
            (body_bytes[cursor + 1] == '"' or body_bytes[cursor + 1] == '#'))
        {
            cursor = skipRawStringInHole(body_bytes, cursor + 1);
        } else if (cur_byte == 'f' and
            (cursor == 0 or !isAsciiIdentContinueByte(body_bytes[cursor - 1])) and
            cursor + 1 < body_bytes.len and
            (body_bytes[cursor + 1] == '"' or body_bytes[cursor + 1] == '#'))
        {
            cursor = skipFmtStringInHole(body_bytes, cursor + 1);
        } else if (cur_byte == 'b' and
            (cursor == 0 or !isAsciiIdentContinueByte(body_bytes[cursor - 1])) and
            cursor + 1 < body_bytes.len)
        {
            if (body_bytes[cursor + 1] == '\'') {
                cursor = skipQuotedLiteralInHole(body_bytes, cursor + 2, '\'');
            } else if (body_bytes[cursor + 1] == '"') {
                cursor = skipQuotedLiteralInHole(body_bytes, cursor + 2, '"');
            } else if (body_bytes[cursor + 1] == 'r' and cursor + 2 < body_bytes.len and
                (body_bytes[cursor + 2] == '"' or body_bytes[cursor + 2] == '#'))
            {
                cursor = skipRawStringInHole(body_bytes, cursor + 2);
            } else {
                cursor += 1;
            }
        } else if (cur_byte == '"') {
            cursor = skipQuotedLiteralInHole(body_bytes, cursor + 1, '"');
        } else if (cur_byte == '\'') {
            cursor = skipQuotedLiteralInHole(body_bytes, cursor + 1, '\'');
        } else if (cur_byte == '/' and cursor + 1 < body_bytes.len and
            (body_bytes[cursor + 1] == '/' or body_bytes[cursor + 1] == '|' or body_bytes[cursor + 1] == '#'))
        {
            cursor += 2;
            while (cursor < body_bytes.len and body_bytes[cursor] != '\n' and body_bytes[cursor] != '\r') {
                cursor += 1;
            }
        } else {
            cursor += 1;
        }
    }
    return false;
}

/// Advances past a `{expr}` interpolation hole inside `body_bytes` starting at `open_brace_idx`.
fn skipInterpolationHoleInMultiline(body_bytes: []const u8, open_brace_idx: usize) usize {
    var cursor = open_brace_idx + 1;
    var brace_depth: u32 = 1;
    var paren_depth: u32 = 0;
    var bracket_depth: u32 = 0;
    var is_in_fmt_spec = false;
    var has_seen_top_level_walrus = false;
    while (cursor < body_bytes.len and brace_depth > 0) {
        const cur_byte = body_bytes[cursor];
        if (cur_byte == '{') {
            brace_depth += 1;
            cursor += 1;
        } else if (cur_byte == '}') {
            brace_depth -= 1;
            if (brace_depth == 0) {
                is_in_fmt_spec = false;
                has_seen_top_level_walrus = false;
            }
            cursor += 1;
        } else if (is_in_fmt_spec) {
            cursor += 1;
        } else if (cur_byte == '(') {
            paren_depth += 1;
            cursor += 1;
        } else if (cur_byte == ')') {
            paren_depth -|= 1;
            cursor += 1;
        } else if (cur_byte == '[') {
            bracket_depth += 1;
            cursor += 1;
        } else if (cur_byte == ']') {
            bracket_depth -|= 1;
            cursor += 1;
        } else if (cur_byte == ':' and brace_depth == 1 and paren_depth == 0 and bracket_depth == 0) {
            if (cursor + 1 < body_bytes.len) {
                if (body_bytes[cursor + 1] == '=') {
                    const is_eq_fill_align = cursor + 2 < body_bytes.len and
                        (body_bytes[cursor + 2] == '<' or
                            body_bytes[cursor + 2] == '^' or
                            body_bytes[cursor + 2] == '>');
                    if (is_eq_fill_align and
                        (has_seen_top_level_walrus or !hasTopLevelWalrusBeforeHoleCloseInFmt(body_bytes, cursor + 1)))
                    {
                        is_in_fmt_spec = true;
                    } else {
                        has_seen_top_level_walrus = true;
                    }
                } else if (body_bytes[cursor + 1] != ':' and
                    (has_seen_top_level_walrus or !hasTopLevelWalrusBeforeHoleCloseInFmt(body_bytes, cursor + 1)))
                {
                    is_in_fmt_spec = true;
                }
            }
            cursor += 1;
        } else if (cur_byte == 'r' and
            (cursor == 0 or !isAsciiIdentContinueByte(body_bytes[cursor - 1])) and
            cursor + 1 < body_bytes.len and
            (body_bytes[cursor + 1] == '"' or body_bytes[cursor + 1] == '#'))
        {
            cursor = skipRawStringInHole(body_bytes, cursor + 1);
        } else if (cur_byte == 'f' and
            (cursor == 0 or !isAsciiIdentContinueByte(body_bytes[cursor - 1])) and
            cursor + 1 < body_bytes.len and
            (body_bytes[cursor + 1] == '"' or body_bytes[cursor + 1] == '#'))
        {
            cursor = skipFmtStringInHole(body_bytes, cursor + 1);
        } else if (cur_byte == 'b' and
            (cursor == 0 or !isAsciiIdentContinueByte(body_bytes[cursor - 1])) and
            cursor + 1 < body_bytes.len)
        {
            if (body_bytes[cursor + 1] == '\'') {
                cursor = skipQuotedLiteralInHole(body_bytes, cursor + 2, '\'');
            } else if (body_bytes[cursor + 1] == '"') {
                cursor = skipQuotedLiteralInHole(body_bytes, cursor + 2, '"');
            } else if (body_bytes[cursor + 1] == 'r' and cursor + 2 < body_bytes.len and
                (body_bytes[cursor + 2] == '"' or body_bytes[cursor + 2] == '#'))
            {
                cursor = skipRawStringInHole(body_bytes, cursor + 2);
            } else {
                cursor += 1;
            }
        } else if (cur_byte == '"') {
            cursor = skipQuotedLiteralInHole(body_bytes, cursor + 1, '"');
        } else if (cur_byte == '\'') {
            cursor = skipQuotedLiteralInHole(body_bytes, cursor + 1, '\'');
        } else if (cur_byte == '/' and cursor + 1 < body_bytes.len and
            (body_bytes[cursor + 1] == '/' or body_bytes[cursor + 1] == '|' or body_bytes[cursor + 1] == '#'))
        {
            cursor += 2;
            while (cursor < body_bytes.len and body_bytes[cursor] != '\n' and body_bytes[cursor] != '\r') {
                cursor += 1;
            }
        } else {
            cursor += 1;
        }
    }
    return cursor;
}

/// Decomposed components of a single `{Expr[=][:Spec]}` hole inside an `f"…"` literal (`ADR-24B`).
const FmtHoleSplit = struct {
    /// Trimmed inner expression slice (`Expr`).
    expr_slice: []const u8,
    /// Verbatim `:Spec` suffix including the leading `:` (empty when omitted).
    spec_with_colon: []const u8,
    /// `true` when the `=` self-documenting debug suffix is present (`{expr=}`).
    has_debug_eq: bool,
};

/// Splits the interior slice of `{Expr[=][:Spec]}` at nesting depth `0` into `(expr_slice, spec_with_colon, has_debug_eq)`.
fn splitFmtHoleTopLevel(hole_inner: []const u8) FmtHoleSplit {
    var spec_colon_idx: ?usize = null;
    var nesting_depth: u32 = 0;
    var cursor: usize = 0;

    while (cursor < hole_inner.len) {
        const cur_byte = hole_inner[cursor];
        if (cur_byte == '(' or cur_byte == '[' or cur_byte == '{') {
            nesting_depth += 1;
            cursor += 1;
        } else if (cur_byte == ')' or cur_byte == ']' or cur_byte == '}') {
            nesting_depth -|= 1;
            cursor += 1;
        } else if (cur_byte == 'r' and
            (cursor == 0 or !isAsciiIdentContinueByte(hole_inner[cursor - 1])) and
            cursor + 1 < hole_inner.len and
            (hole_inner[cursor + 1] == '"' or hole_inner[cursor + 1] == '#'))
        {
            cursor = skipRawStringInHole(hole_inner, cursor + 1);
        } else if (cur_byte == 'f' and
            (cursor == 0 or !isAsciiIdentContinueByte(hole_inner[cursor - 1])) and
            cursor + 1 < hole_inner.len and
            (hole_inner[cursor + 1] == '"' or hole_inner[cursor + 1] == '#'))
        {
            cursor = skipFmtStringInHole(hole_inner, cursor + 1);
        } else if (cur_byte == 'b' and
            (cursor == 0 or !isAsciiIdentContinueByte(hole_inner[cursor - 1])) and
            cursor + 1 < hole_inner.len)
        {
            if (hole_inner[cursor + 1] == '\'') {
                cursor = skipQuotedLiteralInHole(hole_inner, cursor + 2, '\'');
            } else if (hole_inner[cursor + 1] == '"') {
                cursor = skipQuotedLiteralInHole(hole_inner, cursor + 2, '"');
            } else if (hole_inner[cursor + 1] == 'r' and cursor + 2 < hole_inner.len and
                (hole_inner[cursor + 2] == '"' or hole_inner[cursor + 2] == '#'))
            {
                cursor = skipRawStringInHole(hole_inner, cursor + 2);
            } else {
                cursor += 1;
            }
        } else if (cur_byte == '"') {
            cursor = skipQuotedLiteralInHole(hole_inner, cursor + 1, '"');
        } else if (cur_byte == '\'') {
            cursor = skipQuotedLiteralInHole(hole_inner, cursor + 1, '\'');
        } else if (nesting_depth == 0 and cur_byte == ':' and cursor > 0) {
            if (cursor + 1 < hole_inner.len and hole_inner[cursor + 1] == '=') {
                const is_eq_fill_align = cursor + 2 < hole_inner.len and
                    (hole_inner[cursor + 2] == '<' or
                        hole_inner[cursor + 2] == '^' or
                        hole_inner[cursor + 2] == '>');
                if (!is_eq_fill_align) {
                    cursor += 2;
                    continue;
                }
            }
            if (lexer.parseFormatSpec(hole_inner[cursor + 1 ..], false)) |_| {
                spec_colon_idx = cursor;
                break;
            } else |_| {
                cursor += 1;
            }
        } else {
            cursor += 1;
        }
    }

    const before_spec = if (spec_colon_idx) |colon_pos| hole_inner[0..colon_pos] else hole_inner;
    const spec_with_colon = if (spec_colon_idx) |colon_pos| hole_inner[colon_pos..] else "";
    const trimmed_before = std.mem.trim(u8, before_spec, " \t");
    if (trimmed_before.len >= 2 and trimmed_before[trimmed_before.len - 1] == '=') {
        const is_compound_op = switch (trimmed_before[trimmed_before.len - 2]) {
            '=', '!', '<', '>', ':', '+', '-', '*', '/', '%', '&', '|', '^' => true,
            else => false,
        };
        if (!is_compound_op) {
            return .{
                .expr_slice = std.mem.trimEnd(u8, trimmed_before[0 .. trimmed_before.len - 1], " \t"),
                .spec_with_colon = spec_with_colon,
                .has_debug_eq = true,
            };
        }
    }
    return .{
        .expr_slice = trimmed_before,
        .spec_with_colon = spec_with_colon,
        .has_debug_eq = false,
    };
}

/// Scans `body_bytes` from `start_pos` for the next outer `\n`, skipping `{expr}` holes when enabled.
fn findNextOuterLineFeedInMultiline(
    body_bytes: []const u8,
    start_pos: usize,
    is_raw: bool,
    is_interpolation_allowed: bool,
) ?usize {
    var cursor = start_pos;
    while (cursor < body_bytes.len) {
        const cur_byte = body_bytes[cursor];
        if (cur_byte == '\n') return cursor;
        if (!is_raw and cur_byte == '\\' and cursor + 1 < body_bytes.len) {
            const next_byte = body_bytes[cursor + 1];
            if (next_byte != '\n' and next_byte != '\r') {
                cursor += 2;
                continue;
            }
        }
        if (is_interpolation_allowed and !is_raw and cur_byte == '{') {
            if (cursor + 1 < body_bytes.len and body_bytes[cursor + 1] == '{') {
                cursor += 2;
                continue;
            }
            cursor = skipInterpolationHoleInMultiline(body_bytes, cursor);
            continue;
        }
        cursor += 1;
    }
    return null;
}

// --------------- Trivia & Suppression Pre-Pass ----------------

/// Returns whether `kind` is a comment or shebang trivia piece that must be preserved.
inline fn isCommentOrShebangTrivia(kind: TriviaKind) bool {
    return switch (kind) {
        .line_comment,
        .doc_comment,
        .module_doc_comment,
        .shebang,
        => true,
        else => false,
    };
}

/// Returns whether `kind` is a line feed or CRLF newline trivia piece.
inline fn isNewlineTrivia(kind: TriviaKind) bool {
    return kind == .newline_lf or kind == .newline_crlf;
}

/// Classification of `// corex fmt: …` comments (`DR-14` §1.3 & `DR-25` §1.3).
const FmtDirectiveKind = enum(u8) {
    none = 0,
    fmt_off = 1,
    fmt_on = 2,
    fmt_file_off = 3,
};

/// Checks whether a `.line_comment` slice is `// corex fmt: (file-off | off | on) [-- <reason>]`.
fn classifyFmtDirective(comment_slice: []const u8) FmtDirectiveKind {
    if (!std.mem.startsWith(u8, comment_slice, "//")) return .none;
    var rest = std.mem.trimStart(u8, comment_slice[2..], " \t");
    if (!std.mem.startsWith(u8, rest, "corex")) return .none;
    rest = rest["corex".len..];
    const before_ws_len = rest.len;
    rest = std.mem.trimStart(u8, rest, " \t");
    if (rest.len == before_ws_len or !std.mem.startsWith(u8, rest, "fmt:")) return .none;
    rest = std.mem.trimStart(u8, rest["fmt:".len..], " \t");

    var action_len: usize = 0;
    var kind: FmtDirectiveKind = .none;
    if (std.mem.startsWith(u8, rest, "file-off")) {
        action_len = "file-off".len;
        kind = .fmt_file_off;
    } else if (std.mem.startsWith(u8, rest, "off")) {
        action_len = "off".len;
        kind = .fmt_off;
    } else if (std.mem.startsWith(u8, rest, "on")) {
        action_len = "on".len;
        kind = .fmt_on;
    } else {
        return .none;
    }

    const tail = std.mem.trimEnd(u8, rest[action_len..], " \t\r\n");
    if (tail.len == 0) return kind;
    const trimmed_tail = std.mem.trimStart(u8, tail, " \t");
    if (trimmed_tail.len < tail.len and std.mem.startsWith(u8, trimmed_tail, "--")) {
        return kind;
    }
    return .none;
}

/// Returns `true` if `token_buffer` carries a preamble `// corex fmt: file-off [-- <reason>]` directive.
fn hasFmtFileOffPreambleDirective(source: []const u8, token_buffer: *const TokenBuffer) bool {
    var first_code_byte: u32 = @intCast(source.len);
    const tok_count = token_buffer.countTokens();
    var tok_i: usize = 0;
    while (tok_i < tok_count) : (tok_i += 1) {
        const rec = token_buffer.getToken(TokenIndex.fromInt(@intCast(tok_i)));
        if (rec.kind == .eof or rec.flags.is_synthesized) continue;
        first_code_byte = rec.byte_offset;
        break;
    }

    for (token_buffer.trivia.items) |piece| {
        if (piece.byte_offset >= first_code_byte) continue;
        const start: usize = piece.byte_offset;
        const end: usize = @min(source.len, start + piece.byte_len);
        if (start >= end) continue;
        if ((piece.flags & syntax_arenas.TRIVIA_FLAG_COALESCED) == 0) {
            if (piece.kind != .line_comment) continue;
            if (classifyFmtDirective(source[start..end]) == .fmt_file_off) return true;
        } else {
            var cursor = start;
            while (cursor < end) {
                if (source[cursor] == '/' and cursor + 1 < end and source[cursor + 1] == '/') {
                    var line_end = cursor + 2;
                    while (line_end < end and source[line_end] != '\n' and source[line_end] != '\r') : (line_end += 1) {}
                    if (classifyFmtDirective(source[cursor..line_end]) == .fmt_file_off) return true;
                    cursor = line_end;
                } else {
                    cursor += 1;
                }
            }
        }
    }
    return false;
}

/// Extracts all `// corex fmt: off` … `// corex fmt: on` byte ranges from `trivia_slice`.
fn extractSuppressedRanges(
    allocator: std.mem.Allocator,
    source: []const u8,
    trivia_slice: []const TriviaPiece,
) !std.ArrayList(SuppressedRange) {
    var ranges: std.ArrayList(SuppressedRange) = .empty;
    errdefer ranges.deinit(allocator);

    var active_off_start: ?u32 = null;
    for (trivia_slice) |piece| {
        if (piece.kind != .line_comment) continue;
        const start: usize = piece.byte_offset;
        const end: usize = @min(source.len, start + piece.byte_len);
        if (start >= end) continue;
        const slice = source[start..end];
        switch (classifyFmtDirective(slice)) {
            .fmt_off => {
                if (active_off_start == null) {
                    active_off_start = piece.byte_offset;
                }
            },
            .fmt_on => {
                if (active_off_start) |off_byte| {
                    try ranges.append(allocator, .{
                        .off_start = off_byte,
                        .on_end = @intCast(end),
                    });
                    active_off_start = null;
                }
            },
            .fmt_file_off, .none => {},
        }
    }
    if (active_off_start) |off_byte| {
        try ranges.append(allocator, .{
            .off_start = off_byte,
            .on_end = @intCast(source.len),
        });
    }
    return ranges;
}

/// Appends chunked `TriviaPiece` records (`<= 65,535` bytes each) into `dest`.
fn appendChunkedTriviaPieces(
    allocator: std.mem.Allocator,
    dest: *std.ArrayList(TriviaPiece),
    kind: TriviaKind,
    start_offset: u32,
    total_len: usize,
) !void {
    var cur_off = start_offset;
    var rem = total_len;
    while (rem > 0) {
        const chunk: u16 = @intCast(@min(rem, @as(usize, std.math.maxInt(u16))));
        try dest.append(allocator, .{
            .kind = kind,
            .flags = 0,
            .byte_len = chunk,
            .byte_offset = cur_off,
        });
        cur_off += chunk;
        rem -= chunk;
    }
}

/// Expands a `TriviaPiece` (splitting `TRIVIA_FLAG_COALESCED` slots back into atomic pieces) into `dest`.
fn appendExpandedTriviaPiece(
    allocator: std.mem.Allocator,
    source: []const u8,
    piece: TriviaPiece,
    dest: *std.ArrayList(TriviaPiece),
) !void {
    if ((piece.flags & syntax_arenas.TRIVIA_FLAG_COALESCED) == 0) {
        try dest.append(allocator, piece);
        return;
    }
    const start_pos: usize = piece.byte_offset;
    const end_pos: usize = @min(source.len, start_pos + piece.byte_len);
    var cursor = start_pos;
    while (cursor < end_pos) {
        const byte_val = source[cursor];
        if (cursor == 0 and byte_val == '#' and cursor + 1 < end_pos and source[cursor + 1] == '!') {
            const run_start = cursor;
            cursor += 2;
            while (cursor < end_pos and source[cursor] != '\n' and source[cursor] != '\r') : (cursor += 1) {}
            try appendChunkedTriviaPieces(allocator, dest, .shebang, @intCast(run_start), cursor - run_start);
        } else if (byte_val == ' ') {
            const run_start = cursor;
            cursor += 1;
            while (cursor < end_pos and source[cursor] == ' ') : (cursor += 1) {}
            try appendChunkedTriviaPieces(allocator, dest, .spaces, @intCast(run_start), cursor - run_start);
        } else if (byte_val == '\t') {
            const run_start = cursor;
            cursor += 1;
            while (cursor < end_pos and source[cursor] == '\t') : (cursor += 1) {}
            try appendChunkedTriviaPieces(allocator, dest, .tabs, @intCast(run_start), cursor - run_start);
        } else if (byte_val == '\n') {
            try appendChunkedTriviaPieces(allocator, dest, .newline_lf, @intCast(cursor), 1);
            cursor += 1;
        } else if (byte_val == '\r') {
            if (cursor + 1 < end_pos and source[cursor + 1] == '\n') {
                try appendChunkedTriviaPieces(allocator, dest, .newline_crlf, @intCast(cursor), 2);
                cursor += 2;
            } else {
                try appendChunkedTriviaPieces(allocator, dest, .skipped_unexpected, @intCast(cursor), 1);
                cursor += 1;
            }
        } else if (byte_val == '/' and cursor + 1 < end_pos and
            (source[cursor + 1] == '/' or source[cursor + 1] == '|' or source[cursor + 1] == '#'))
        {
            const run_start = cursor;
            const comment_kind: TriviaKind = switch (source[cursor + 1]) {
                '#' => .module_doc_comment,
                '|' => .doc_comment,
                else => .line_comment,
            };
            cursor += 2;
            while (cursor < end_pos and source[cursor] != '\n' and source[cursor] != '\r') : (cursor += 1) {}
            try appendChunkedTriviaPieces(allocator, dest, comment_kind, @intCast(run_start), cursor - run_start);
        } else {
            try appendChunkedTriviaPieces(allocator, dest, .skipped_unexpected, @intCast(cursor), 1);
            cursor += 1;
        }
    }
}

/// Pre-classifies leading and same-line trailing trivia for every token in `token_buffer`.
fn buildTokenTriviaMeta(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
) !PreparedTriviaTable {
    const token_count = token_buffer.countTokens();
    const meta_table = try allocator.alloc(TokenTriviaMeta, token_count);
    errdefer allocator.free(meta_table);
    @memset(meta_table, .{});

    var has_coalesced = false;
    for (token_buffer.trivia.items) |piece| {
        if ((piece.flags & syntax_arenas.TRIVIA_FLAG_COALESCED) != 0) {
            has_coalesced = true;
            break;
        }
    }

    var owned_trivia: ?[]TriviaPiece = null;
    errdefer if (owned_trivia) |owned| allocator.free(owned);

    if (has_coalesced) {
        var expanded: std.ArrayList(TriviaPiece) = .empty;
        errdefer expanded.deinit(allocator);
        var tok_idx: usize = 0;
        while (tok_idx < token_count) : (tok_idx += 1) {
            const tok_id = TokenIndex.fromInt(@intCast(tok_idx));
            meta_table[tok_idx].leading_start = @intCast(expanded.items.len);
            for (token_buffer.getLeadingTrivia(tok_id)) |piece| {
                try appendExpandedTriviaPiece(allocator, source, piece, &expanded);
            }
            meta_table[tok_idx].leading_end = @intCast(expanded.items.len);
            meta_table[tok_idx].trailing_start = @intCast(expanded.items.len);
            for (token_buffer.getTrailingTrivia(tok_id)) |piece| {
                try appendExpandedTriviaPiece(allocator, source, piece, &expanded);
            }
            meta_table[tok_idx].trailing_end = @intCast(expanded.items.len);
        }
        owned_trivia = try expanded.toOwnedSlice(allocator);
    } else {
        var tok_idx: usize = 0;
        while (tok_idx < token_count) : (tok_idx += 1) {
            const rec = token_buffer.getToken(TokenIndex.fromInt(@intCast(tok_idx)));
            const lead_start: u32 = rec.trivia_span.start_index;
            const lead_end: u32 = lead_start + rec.trivia_span.leading_count;
            meta_table[tok_idx].leading_start = lead_start;
            meta_table[tok_idx].leading_end = lead_end;
            meta_table[tok_idx].trailing_start = lead_end;
            meta_table[tok_idx].trailing_end = lead_end + rec.trivia_span.trailing_count;
        }
    }

    const all_trivia: []const TriviaPiece = if (owned_trivia) |owned| owned else token_buffer.trivia.items;
    var prev_real_tok: ?u32 = null;

    var i: usize = 0;
    while (i < token_count) : (i += 1) {
        const tok_id = TokenIndex.fromInt(@intCast(i));
        const rec = token_buffer.getToken(tok_id);
        var meta = &meta_table[i];
        const lead_start: u32 = meta.leading_start;
        const lead_end: u32 = meta.leading_end;
        const trail_start: u32 = meta.trailing_start;
        const trail_end: u32 = meta.trailing_end;

        // Check any explicit trailing trivia attached directly to `tok_id`:
        var tr_idx: u32 = trail_start;
        while (tr_idx < trail_end) : (tr_idx += 1) {
            if (isCommentOrShebangTrivia(all_trivia[tr_idx].kind)) {
                meta.has_trailing_comments = true;
            }
        }

        // Partition `tok_id`'s leading trivia between `prev_real_tok` trailing and `tok_id` leading:
        if (prev_real_tok) |prev_idx| {
            var first_nl_idx: ?u32 = null;
            var has_comment_before_nl = false;
            var scan_idx: u32 = lead_start;
            while (scan_idx < lead_end) : (scan_idx += 1) {
                const kind = all_trivia[scan_idx].kind;
                if (isNewlineTrivia(kind)) {
                    first_nl_idx = scan_idx;
                    break;
                }
                if (isCommentOrShebangTrivia(kind)) {
                    has_comment_before_nl = true;
                }
            }

            if (first_nl_idx) |nl_idx| {
                meta.has_leading_newline = true;
                if (has_comment_before_nl) {
                    meta_table[prev_idx].stolen_trailing_start = lead_start;
                    meta_table[prev_idx].stolen_trailing_end = nl_idx;
                    meta_table[prev_idx].has_trailing_comments = true;
                    meta.leading_start = nl_idx + 1;
                    meta.has_split_newline = true;
                }
            } else if (rec.kind == .eof and has_comment_before_nl) {
                meta_table[prev_idx].stolen_trailing_start = lead_start;
                meta_table[prev_idx].stolen_trailing_end = lead_end;
                meta_table[prev_idx].has_trailing_comments = true;
                meta.leading_start = lead_end;
            }
        }

        // Compute `has_leading_blank_line`, `has_leading_comments`, and `has_doc_comment` on `meta`:
        var consecutive_newlines: u32 = if (meta.has_split_newline) 1 else 0;
        var has_seen_comment = false;
        var scan_idx: u32 = meta.leading_start;
        while (scan_idx < meta.leading_end) : (scan_idx += 1) {
            const kind = all_trivia[scan_idx].kind;
            if (isNewlineTrivia(kind)) {
                consecutive_newlines += 1;
                if (!has_seen_comment and consecutive_newlines >= 2) {
                    meta.has_leading_blank_line = true;
                    meta.leading_blank_lines = if (consecutive_newlines >= 3) 2 else @max(meta.leading_blank_lines, 1);
                }
            } else if (isCommentOrShebangTrivia(kind)) {
                if (!has_seen_comment and consecutive_newlines >= 2) {
                    meta.has_leading_blank_line = true;
                    meta.leading_blank_lines = if (consecutive_newlines >= 3) 2 else @max(meta.leading_blank_lines, 1);
                }
                has_seen_comment = true;
                meta.has_leading_comments = true;
                if (kind == .doc_comment or kind == .module_doc_comment) {
                    meta.has_doc_comment = true;
                }
                consecutive_newlines = 0;
            }
        }
        if (!has_seen_comment and consecutive_newlines >= 2) {
            meta.has_leading_blank_line = true;
            meta.leading_blank_lines = if (consecutive_newlines >= 3) 2 else @max(meta.leading_blank_lines, 1);
        }
        if (consecutive_newlines >= 1) {
            meta.has_leading_newline = true;
        }

        if (!rec.flags.is_synthesized and rec.kind != .eof) {
            prev_real_tok = @intCast(i);
        }
    }

    return .{
        .trivia_slice = all_trivia,
        .owned_trivia = owned_trivia,
        .token_meta = meta_table,
    };
}

// ----------------- CST Node & Token Utilities -----------------

/// Counts leading `"../"` parent-directory hops on a Tier-3 relative `mod_path`.
fn countUseParentClimbHops(mod_path: []const u8) usize {
    var hops: usize = 0;
    var offset: usize = 0;
    while (offset + 3 <= mod_path.len and std.mem.eql(u8, mod_path[offset .. offset + 3], "../")) {
        hops += 1;
        offset += 3;
    }
    return hops;
}

/// Returns `true` if `token_buffer` contains any lexer-errored, invalid, or synthesized recovery token.
fn hasAnyErrorOrSynthesizedTokens(token_buffer: *const TokenBuffer) bool {
    const token_count = token_buffer.countTokens();
    var tok_i: usize = 0;
    while (tok_i < token_count) : (tok_i += 1) {
        const rec = token_buffer.getToken(TokenIndex.fromInt(@intCast(tok_i)));
        if (rec.flags.has_lexer_error or rec.flags.is_synthesized or rec.kind == .invalid_token) {
            return true;
        }
    }
    return false;
}

/// Resolves `byte_offset` to its 0-based line index in `line_index` in $O(\log L)$ time.
fn resolveLineIndex0(line_index: *const LineIndex, byte_offset: u32) u32 {
    const clamped = @min(byte_offset, line_index.source_len);
    var low: usize = 0;
    var high: usize = line_index.line_starts.len;
    while (low + 1 < high) {
        const mid = low + (high - low) / 2;
        if (line_index.line_starts[mid] <= clamped) {
            low = mid;
        } else {
            high = mid;
        }
    }
    return @intCast(low);
}

/// Checks whether `cst_arena` or `token_buffer` contains unrecoverable syntax errors.
fn hasBlockingSyntaxErrors(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    is_fix_mode: bool,
) bool {
    // [1] Any lexical error (unterminated string/comment/char or invalid byte) blocks formatting:
    const token_count = token_buffer.countTokens();
    var tok_i: usize = 0;
    while (tok_i < token_count) : (tok_i += 1) {
        const rec = token_buffer.getToken(TokenIndex.fromInt(@intCast(tok_i)));
        if (rec.flags.has_lexer_error and !isRenamableIdentifierKind(rec.kind)) return true;
        if (rec.kind == .invalid_token and !rec.flags.is_synthesized) return true;
    }

    // [2] Inspect CST nodes for syntax errors, ignoring single-line trailing comma markers in calls:
    const node_count = cst_arena.countNodes();
    var node_i: usize = 0;
    while (node_i < node_count) : (node_i += 1) {
        const node = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(node_i)));
        if (node.kind == .invalid_parse_subtree) return true;
        if (node.kind == .invalid_parse_leaf) {
            if (!node.token.isNone() and node.flags.is_missing_or_injected) {
                const tok_rec = token_buffer.getToken(node.token);
                if (tok_rec.kind == .comma and !tok_rec.flags.is_synthesized) {
                    continue;
                }
            }
            return true;
        }
        if (node.flags.has_error) {
            if (node.kind == .file_end) continue;
            if (node.kind == .call_expr or node.kind == .view_block_expr or node.kind == .field_or_method_expr) {
                if (isHarmlessTrailingCommaCall(token_buffer, cst_arena, CstNodeIndex.fromInt(@intCast(node_i)))) {
                    continue;
                }
            }
            if (is_fix_mode and isFixableMissingSemicolonNode(token_buffer, cst_arena, CstNodeIndex.fromInt(@intCast(node_i)))) {
                continue;
            }
            return true;
        }
    }
    return false;
}

/// Returns `true` if `call_node_idx` only has `has_error` due to a single-line trailing comma before `)`.
fn isHarmlessTrailingCommaCall(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    call_node_idx: CstNodeIndex,
) bool {
    const root_node = cst_arena.getNode(call_node_idx);
    const end_idx: usize = call_node_idx.asInt() + root_node.subtree_size;
    var has_closing_rparen = false;
    var idx: usize = call_node_idx.asInt() + 1;
    while (idx < end_idx) : (idx += 1) {
        const child = cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
        if (child.kind == .invalid_parse_subtree) return false;
        if (child.kind == .invalid_parse_leaf) {
            if (child.token.isNone() or !child.flags.is_missing_or_injected) return false;
            const tok_rec = token_buffer.getToken(child.token);
            if (tok_rec.kind != .comma or tok_rec.flags.is_synthesized) return false;
            continue;
        }
        if (child.subtree_size == 1 and !child.token.isNone()) {
            const tok_rec = token_buffer.getToken(child.token);
            if (tok_rec.flags.is_synthesized) return false;
            if (tok_rec.kind == .rparen) {
                has_closing_rparen = true;
            }
        }
    }
    return has_closing_rparen;
}

/// Returns `true` if `node_idx` in `--fix` mode only has `has_error` due to a missing trailing `;`.
fn isFixableMissingSemicolonNode(
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    node_idx: CstNodeIndex,
) bool {
    const node = cst_arena.getNode(node_idx);
    switch (node.kind) {
        .local_decl_stmt,
        .return_stmt,
        .break_stmt,
        .continue_stmt,
        .yield_stmt,
        .defer_stmt,
        .assign_stmt,
        .expr_stmt,
        .use_item,
        .file_cfg_directive,
        .const_item,
        .extern_static_item,
        .type_alias_item,
        .extern_block_item,
        .fn_item,
        .subscript_item,
        .trait_member,
        .impl_member,
        => {},
        else => return false,
    }
    const end_idx: usize = node_idx.asInt() + node.subtree_size;
    var has_closing_rbrace = false;
    var has_error_child = false;
    var child_idx: usize = node_idx.asInt() + 1;
    while (child_idx < end_idx) : (child_idx += 1) {
        const child_id = CstNodeIndex.fromInt(@intCast(child_idx));
        const child = cst_arena.getNode(child_id);
        if (child.kind == .invalid_parse_subtree or child.kind == .invalid_parse_leaf) {
            return false;
        }
        if (child.flags.has_error) {
            has_error_child = true;
        }
        if (child.subtree_size == 1 and !child.token.isNone()) {
            const tok_rec = token_buffer.getToken(child.token);
            if (tok_rec.flags.is_synthesized and tok_rec.kind != .semi) {
                return false;
            }
            if (!tok_rec.flags.is_synthesized and tok_rec.kind == .rbrace) {
                has_closing_rbrace = true;
            }
        }
    }
    if (node.kind == .extern_block_item) {
        return has_closing_rbrace and has_error_child;
    }
    return true;
}

// ---------------- CstFormatter Implementation -----------------

/// Returns whether `kind` is an identifier token kind eligible for `--fix` casing normalization.
inline fn isRenamableIdentifierKind(kind: TokenKind) bool {
    return kind == .ident or kind == .type_ident or kind == .const_ident;
}

/// Returns whether `kind` is an assignment or compound-assignment operator token.
inline fn isAssignmentOperatorToken(kind: TokenKind) bool {
    return switch (kind) {
        .eq,
        .plus_eq,
        .minus_eq,
        .star_eq,
        .slash_eq,
        .percent_eq,
        .amp_eq,
        .pipe_eq,
        .caret_eq,
        .shl_eq,
        .shr_eq,
        .plus_percent_eq,
        .minus_percent_eq,
        .star_percent_eq,
        .plus_pipe_eq,
        .minus_pipe_eq,
        .star_pipe_eq,
        => true,
        else => false,
    };
}

/// Stateful CST-to-`DocArena` formatter lowering a `LosslessCstArena` and `TokenBuffer` into `DocInst`s.
const CstFormatter = struct {
    /// Backing allocator for temporary child lists, sort buffers, and `--fix` rename maps.
    allocator: std.mem.Allocator,
    /// Original UTF-8 source buffer.
    source: []const u8,
    /// Token and trivia stream produced by the CoreX lexer.
    token_buffer: *const TokenBuffer,
    /// Lossless Concrete Syntax Tree produced by the CoreX parser.
    cst_arena: *const LosslessCstArena,
    /// Target document algebra arena receiving 8-byte `DocInst` instructions.
    doc_arena: *DocArena,
    /// Active trivia slice (borrowed from `token_buffer` or expanded in `owned_trivia`).
    trivia_slice: []const TriviaPiece,
    /// Owned expanded trivia buffer when `TRIVIA_FLAG_COALESCED` was present (`null` otherwise).
    owned_trivia: ?[]TriviaPiece = null,
    /// Pre-classified per-token trivia metadata table indexed by `TokenIndex.asInt()`.
    token_meta: []TokenTriviaMeta,
    /// Pre-extracted `// corex fmt: off` … `// corex fmt: on` byte ranges.
    suppressed_ranges: std.ArrayList(SuppressedRange),
    /// Parsed zero-copy `/|` & `/#` docstring arena for `ADR-27C` item docstring canonicalization.
    doc_ast: doc_ast_mod.DocAst,
    /// Role-specific map from original type/trait/variant lexeme to `PascalCase` replacement in `--fix` mode.
    type_rename_map: std.StringHashMapUnmanaged([]const u8) = .empty,
    /// Role-specific map from original constant lexeme to `SCREAMING_SNAKE_CASE` replacement in `--fix` mode.
    const_rename_map: std.StringHashMapUnmanaged([]const u8) = .empty,
    /// Role-specific map from original function/field/variable lexeme to `snake_case` replacement in `--fix` mode.
    value_rename_map: std.StringHashMapUnmanaged([]const u8) = .empty,
    /// Raw lexemes declared as types, traits, or enum variants in this file.
    declared_type_names: std.StringHashMapUnmanaged(void) = .empty,
    /// Raw lexemes declared as constants in this file.
    declared_const_names: std.StringHashMapUnmanaged(void) = .empty,
    /// Raw lexemes declared as functions, fields, parameters, or local bindings in this file.
    declared_value_names: std.StringHashMapUnmanaged(void) = .empty,
    /// Owned string slices allocated for `*_rename_map` values.
    rename_allocations: std.ArrayList([]u8) = .empty,
    /// Nesting depth of syntactic type positions (e.g., `.named_type`, `.type_params`, `.type_args`).
    in_type_context: u32 = 0,
    /// Nesting depth inside `.index_expr` `[…]` brackets for compact `$-K` formatting (`DR-21` §3.3).
    index_bracket_depth: u32 = 0,
    /// Optional sibling slice target when executing surgical `formatByteRange` rendering.
    range_target: ?SiblingRangeTarget = null,
    /// Active recursion depth when formatting inner `{Expr}` holes of `.fmt_string_lit` tokens.
    in_fmt_hole_depth: u8 = 0,
    /// Nesting depth inside braced `{ … }` containers (`0` strictly at file root `.file_end`).
    container_depth: u32 = 0,
    /// `true` when formatting a chained fat-arrow `if` directly inside `fn … => if …;`.
    is_direct_fn_expr_body_if: bool = false,
    /// `true` when the next `formatSteerableDelimitedList` call wraps a return-position `.tuple_type`.
    is_next_delimited_trailing_aware: bool = false,
    /// `.group_begin` indices whose flat width accounts for same-line `: ReturnType` + `{` / `;` / `=>` suffixes.
    trailing_aware_param_groups: std.ArrayList(u32) = .empty,
    /// Active maximum line width budget in columns (`100` by default).
    max_line_width: u16 = MAX_LINE_WIDTH,
    /// Optional current-package root name used to classify Tier-3 `<own_pkg>/…` imports (`DR-30`).
    own_pkg_name: ?[]const u8 = null,
    /// Whether `--fix` mode (casing normalization and missing `;` synthesis) is enabled.
    is_fix_mode: bool,

    /// Initializes a `CstFormatter` and runs trivia/suppression/rename pre-passes.
    pub fn init(
        allocator: std.mem.Allocator,
        source: []const u8,
        token_buffer: *const TokenBuffer,
        cst_arena: *const LosslessCstArena,
        doc_arena: *DocArena,
        is_fix_mode: bool,
    ) !CstFormatter {
        const prepared = try buildTokenTriviaMeta(allocator, source, token_buffer);
        errdefer {
            allocator.free(prepared.token_meta);
            if (prepared.owned_trivia) |owned| allocator.free(owned);
        }
        var suppressed_ranges = try extractSuppressedRanges(allocator, source, prepared.trivia_slice);
        errdefer suppressed_ranges.deinit(allocator);
        var parsed_doc_ast = try doc_ast_mod.parseFileDocAst(
            allocator,
            .none,
            source,
            token_buffer,
            cst_arena,
            null,
        );
        errdefer parsed_doc_ast.deinit();

        var self = CstFormatter{
            .allocator = allocator,
            .source = source,
            .token_buffer = token_buffer,
            .cst_arena = cst_arena,
            .doc_arena = doc_arena,
            .trivia_slice = prepared.trivia_slice,
            .owned_trivia = prepared.owned_trivia,
            .token_meta = prepared.token_meta,
            .suppressed_ranges = suppressed_ranges,
            .doc_ast = parsed_doc_ast,
            .is_fix_mode = is_fix_mode,
        };
        if (is_fix_mode and cst_arena.countNodes() > 0) {
            try self.collectFixRenames(CstNodeIndex.fromInt(0));
        }
        return self;
    }

    /// Releases temporary trivia metadata, suppression ranges, and `--fix` rename allocations.
    pub fn deinit(self: *CstFormatter) void {
        for (self.rename_allocations.items) |owned_str| {
            self.allocator.free(owned_str);
        }
        self.rename_allocations.deinit(self.allocator);
        self.type_rename_map.deinit(self.allocator);
        self.const_rename_map.deinit(self.allocator);
        self.value_rename_map.deinit(self.allocator);
        self.declared_type_names.deinit(self.allocator);
        self.declared_const_names.deinit(self.allocator);
        self.declared_value_names.deinit(self.allocator);
        self.trailing_aware_param_groups.deinit(self.allocator);
        self.doc_ast.deinit();
        self.suppressed_ranges.deinit(self.allocator);
        if (self.owned_trivia) |owned| self.allocator.free(owned);
        self.allocator.free(self.token_meta);
        self.* = undefined;
    }

    /// Returns whether `leaf_node` is a parser-injected duplicate recovery anchor that must be skipped.
    inline fn shouldSkipLeaf(self: *const CstFormatter, leaf_node: CstNodeRecord) bool {
        if (leaf_node.token.isNone()) return true;
        const tok_rec = self.token_buffer.getToken(leaf_node.token);
        if (leaf_node.flags.is_missing_or_injected and !tok_rec.flags.is_synthesized) {
            return true;
        }
        if (tok_rec.kind == .invalid_token and tok_rec.flags.is_synthesized) {
            return true;
        }
        return false;
    }

    /// Returns whether `leaf_node` is a zero-length comment-carrier leaf (`token == .none` or `.eof`).
    inline fn isZeroLengthCommentCarrierLeaf(self: *const CstFormatter, leaf_node: CstNodeRecord) bool {
        if (leaf_node.subtree_size != 1) return false;
        if (leaf_node.token.isNone()) return true;
        const tok_rec = self.token_buffer.getToken(leaf_node.token);
        if (tok_rec.kind == .eof) return true;
        return tok_rec.kind == .invalid_token and tok_rec.flags.is_synthesized and tok_rec.byte_len == 0;
    }

    /// Appends the direct CST children of composite node `parent_idx` into `out_children`.
    fn collectDirectChildren(
        self: *const CstFormatter,
        parent_idx: CstNodeIndex,
        out_children: *std.ArrayList(CstNodeIndex),
    ) !void {
        const parent = self.cst_arena.getNode(parent_idx);
        const end_idx: usize = parent_idx.asInt() + parent.subtree_size;
        var child_cursor: usize = parent_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1) {
                if (!self.shouldSkipLeaf(child)) {
                    try out_children.append(self.allocator, child_id);
                } else if (!child.token.isNone()) {
                    const tok_rec = self.token_buffer.getToken(child.token);
                    if (tok_rec.kind == .invalid_token and tok_rec.flags.is_synthesized) {
                        // Carrier token; keep in list if it holds comments:
                        const meta = self.token_meta[child.token.asInt()];
                        if (meta.has_leading_comments or meta.has_trailing_comments) {
                            try out_children.append(self.allocator, child_id);
                        }
                    }
                }
            } else {
                try out_children.append(self.allocator, child_id);
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
    }

    /// Returns the first real (non-synthesized) `TokenIndex` inside `node_idx`'s subtree, or `.none`.
    fn findFirstTokenInSubtree(self: *const CstFormatter, node_idx: CstNodeIndex) TokenIndex {
        const root = self.cst_arena.getNode(node_idx);
        if (root.subtree_size == 1) {
            if (!self.shouldSkipLeaf(root)) return root.token;
            return .none;
        }
        const end_idx: usize = node_idx.asInt() + root.subtree_size;
        var idx: usize = node_idx.asInt() + 1;
        while (idx < end_idx) : (idx += 1) {
            const node = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
            if (node.subtree_size == 1 and !self.shouldSkipLeaf(node)) {
                const tok_rec = self.token_buffer.getToken(node.token);
                if (!tok_rec.flags.is_synthesized) return node.token;
            }
        }
        return root.token;
    }

    /// Returns the last real (non-synthesized) `TokenIndex` inside `node_idx`'s subtree, or `.none`.
    fn findLastTokenInSubtree(self: *const CstFormatter, node_idx: CstNodeIndex) TokenIndex {
        const root = self.cst_arena.getNode(node_idx);
        if (root.subtree_size == 1) {
            if (!self.shouldSkipLeaf(root)) return root.token;
            return .none;
        }
        const end_idx: usize = node_idx.asInt() + root.subtree_size;
        var last_tok: TokenIndex = .none;
        var idx: usize = node_idx.asInt() + 1;
        while (idx < end_idx) : (idx += 1) {
            const node = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
            if (node.subtree_size == 1 and !self.shouldSkipLeaf(node)) {
                const tok_rec = self.token_buffer.getToken(node.token);
                if (!tok_rec.flags.is_synthesized) {
                    last_tok = node.token;
                }
            }
        }
        return last_tok;
    }

    /// Returns the raw UTF-8 lexeme of `tok_id` in `self.source`.
    inline fn getTokenLexeme(self: *const CstFormatter, tok_id: TokenIndex) []const u8 {
        if (tok_id.isNone()) return "";
        const rec = self.token_buffer.getToken(tok_id);
        if (rec.flags.is_synthesized) return "";
        const start: usize = rec.byte_offset;
        if (start >= self.source.len) return "";
        const end: usize = @min(self.source.len, start + rec.byte_len);
        return self.source[start..end];
    }

    /// Returns the starting byte offset of `node_idx` (including its leading comments if present).
    fn getNodeLeadingStartByte(self: *const CstFormatter, node_idx: CstNodeIndex) u32 {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        if (first_tok.isNone()) return 0;
        const meta = self.token_meta[first_tok.asInt()];
        const all_trivia = self.trivia_slice;
        var idx: u32 = meta.leading_start;
        while (idx < meta.leading_end) : (idx += 1) {
            if (isCommentOrShebangTrivia(all_trivia[idx].kind)) {
                return all_trivia[idx].byte_offset;
            }
        }
        return self.token_buffer.getToken(first_tok).byte_offset;
    }

    /// Returns the ending byte offset of `node_idx` (including any same-line trailing comments).
    fn getNodeTrailingEndByte(self: *const CstFormatter, node_idx: CstNodeIndex) u32 {
        const last_tok = self.findLastTokenInSubtree(node_idx);
        if (last_tok.isNone()) return 0;
        const rec = self.token_buffer.getToken(last_tok);
        var max_end: u32 = rec.byte_offset + rec.byte_len;
        const meta = self.token_meta[last_tok.asInt()];
        const all_trivia = self.trivia_slice;
        for (all_trivia[meta.trailing_start..meta.trailing_end]) |piece| {
            if (isCommentOrShebangTrivia(piece.kind)) {
                max_end = @max(max_end, piece.byte_offset + piece.byte_len);
            }
        }
        var idx: u32 = meta.stolen_trailing_start;
        while (idx < meta.stolen_trailing_end) : (idx += 1) {
            const piece = all_trivia[idx];
            if (isCommentOrShebangTrivia(piece.kind)) {
                max_end = @max(max_end, piece.byte_offset + piece.byte_len);
            }
        }
        return max_end;
    }

    /// Returns whether `node_idx` is preceded by a user blank line (`>= 2` consecutive newlines).
    fn hasNodeLeadingBlankLine(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        if (first_tok.isNone()) return false;
        return self.token_meta[first_tok.asInt()].has_leading_blank_line;
    }

    /// Returns the clamped count (`0..=2`) of consecutive user blank lines preceding `node_idx`.
    fn getNodeLeadingBlankLines(self: *const CstFormatter, node_idx: CstNodeIndex) u8 {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        if (first_tok.isNone()) return 0;
        return self.token_meta[first_tok.asInt()].leading_blank_lines;
    }

    /// Returns whether `node_idx` has an outer `///` or `//!` doc comment attached to its first token.
    fn hasNodeDocComment(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        if (first_tok.isNone()) return false;
        return self.token_meta[first_tok.asInt()].has_doc_comment;
    }

    /// Returns whether `node_idx` carries an item-attached `/|` doc comment (ignoring detached file-top `/#` module docs).
    fn hasAttachedItemDocComment(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        if (first_tok.isNone() or first_tok.asInt() >= self.token_meta.len) return false;
        const meta = self.token_meta[first_tok.asInt()];
        if (!meta.has_doc_comment) return false;
        const start_idx: u32 = self.findDetachedLeadingTriviaSplit(first_tok) orelse meta.leading_start;
        var scan_idx: u32 = start_idx;
        while (scan_idx < meta.leading_end) : (scan_idx += 1) {
            if (self.trivia_slice[scan_idx].kind == .doc_comment) return true;
        }
        return false;
    }

    /// Returns whether `node_idx`'s tokens span across more than a single source line.
    fn isNodeMultilineInSource(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        const last_tok = self.findLastTokenInSubtree(node_idx);
        if (first_tok.isNone() or last_tok.isNone()) return false;
        const start_byte: usize = self.token_buffer.getToken(first_tok).byte_offset;
        const end_rec = self.token_buffer.getToken(last_tok);
        const end_byte: usize = @min(self.source.len, @as(usize, end_rec.byte_offset) + end_rec.byte_len);
        if (start_byte >= end_byte) return false;
        return std.mem.indexOfScalar(u8, self.source[start_byte..end_byte], '\n') != null;
    }

    /// Returns whether any token in `[start_tok .. end_tok]` has unconsumed leading or trailing comments.
    fn hasUnconsumedCommentsInTokenRange(
        self: *const CstFormatter,
        start_tok: u32,
        end_tok: u32,
        has_end_leading_included: bool,
        has_start_trailing_included: bool,
    ) bool {
        if (start_tok >= self.token_meta.len) return false;
        if (has_start_trailing_included) {
            const start_meta = self.token_meta[start_tok];
            if (!start_meta.is_trailing_consumed and start_meta.has_trailing_comments) return true;
        }
        var tok_i: u32 = start_tok + 1;
        const limit: u32 = @min(end_tok, @as(u32, @intCast(self.token_meta.len)));
        while (tok_i < limit) : (tok_i += 1) {
            const meta = self.token_meta[tok_i];
            if (!meta.is_leading_consumed and meta.has_leading_comments) return true;
            if (!meta.is_trailing_consumed and meta.has_trailing_comments) return true;
        }
        if (has_end_leading_included and end_tok < self.token_meta.len) {
            const end_meta = self.token_meta[end_tok];
            if (!end_meta.is_leading_consumed and end_meta.has_leading_comments) return true;
        }
        return false;
    }

    /// Returns whether `tok_id` has unconsumed leading comments.
    inline fn hasUnconsumedLeadingComments(self: *const CstFormatter, tok_id: TokenIndex) bool {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return false;
        const meta = self.token_meta[tok_id.asInt()];
        return !meta.is_leading_consumed and meta.has_leading_comments;
    }

    /// Returns whether the document instruction stream is currently at the start of a line.
    fn hasTrailingNewlineInstruction(self: *const CstFormatter) bool {
        const insts = self.doc_arena.instructions.items;
        var idx: usize = insts.len;
        while (idx > 0) {
            idx -= 1;
            switch (insts[idx].op) {
                .nop, .indent, .dedent, .group_begin, .group_end => continue,
                .hard_line, .blank_line => return true,
                else => return false,
            }
        }
        return true;
    }

    /// Emits `RANGE_ANCHOR_START` right before `sib_id` when `sib_id` matches `range_target.first_sib`.
    inline fn emitStartAnchorIfTarget(self: *CstFormatter, sib_id: CstNodeIndex) !void {
        if (self.range_target) |target| {
            if (sib_id == target.first_sib) {
                try self.doc_arena.emitRangeAnchor(RANGE_ANCHOR_START);
            }
        }
    }

    /// Emits `RANGE_ANCHOR_END` after `sib_id` (flushing same-line stripped `.semi` comments) when matched.
    fn emitEndAnchorIfTarget(
        self: *CstFormatter,
        sib_id: CstNodeIndex,
        next_limit_tok: TokenIndex,
    ) !void {
        const target = self.range_target orelse return;
        if (sib_id != target.last_sib) return;

        const last_tok = self.findLastTokenInSubtree(sib_id);
        if (!last_tok.isNone()) {
            const limit_idx: u32 = if (next_limit_tok.isNone())
                @intCast(self.token_meta.len)
            else
                @min(next_limit_tok.asInt(), @as(u32, @intCast(self.token_meta.len)));
            var tok_i: u32 = last_tok.asInt() + 1;
            while (tok_i < limit_idx) : (tok_i += 1) {
                const cand_id = TokenIndex.fromInt(tok_i);
                const rec = self.token_buffer.getToken(cand_id);
                if (rec.flags.is_synthesized or rec.kind == .eof) continue;
                if (rec.byte_offset >= target.orig_end_byte) break;
                if (rec.kind == .semi) {
                    if (self.hasUnconsumedLeadingComments(cand_id)) {
                        try self.emitLeadingTrivia(cand_id, false);
                    }
                    self.token_meta[tok_i].is_token_emitted = true;
                    try self.emitTrailingTrivia(cand_id);
                }
            }
        }
        try self.doc_arena.emitRangeAnchor(RANGE_ANCHOR_END);
    }

    /// Populates `out_view` if `node_idx` is a sibling-formatting container, returning `false` otherwise.
    fn extractContainerView(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        out_view: *ContainerView,
    ) std.mem.Allocator.Error!bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size <= 1 and node.kind != .file_end) return false;

        switch (node.kind) {
            .file_end => {
                var raw_children: std.ArrayList(CstNodeIndex) = .empty;
                defer raw_children.deinit(self.allocator);
                try self.collectDirectChildren(node_idx, &raw_children);
                for (raw_children.items) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.kind == .empty_stmt) continue;
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const rec = self.token_buffer.getToken(child.token);
                        if (rec.kind == .semi or rec.kind == .eof or
                            (rec.kind == .invalid_token and rec.flags.is_synthesized))
                        {
                            continue;
                        }
                    }
                    try out_view.siblings.append(self.allocator, child_id);
                }
                return true;
            },
            .mod_item, .trait_item, .impl_item, .extern_block_item => {
                var raw_children: std.ArrayList(CstNodeIndex) = .empty;
                defer raw_children.deinit(self.allocator);
                try self.collectDirectChildren(node_idx, &raw_children);

                var lbrace_pos: ?usize = null;
                var rbrace_pos: ?usize = null;
                for (raw_children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                        if (tok_kind == .rbrace) rbrace_pos = idx;
                    }
                }
                if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
                    return false;
                }
                out_view.open_brace_tok = self.cst_arena.getNode(raw_children.items[lbrace_pos.?]).token;
                out_view.close_brace_tok = self.cst_arena.getNode(raw_children.items[rbrace_pos.?]).token;
                for (raw_children.items[lbrace_pos.? + 1 .. rbrace_pos.?]) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.kind == .empty_stmt) continue;
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const rec = self.token_buffer.getToken(child.token);
                        if (rec.kind == .semi or rec.kind == .eof or
                            (rec.kind == .invalid_token and rec.flags.is_synthesized))
                        {
                            continue;
                        }
                    }
                    try out_view.siblings.append(self.allocator, child_id);
                }
                return true;
            },
            .struct_item, .union_item, .enum_item, .bit_field_item, .type_alias_item => {
                var raw_children: std.ArrayList(CstNodeIndex) = .empty;
                defer raw_children.deinit(self.allocator);
                try self.collectDirectChildren(node_idx, &raw_children);

                var lbrace_pos: ?usize = null;
                var rbrace_pos: ?usize = null;
                for (raw_children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                        if (tok_kind == .rbrace) rbrace_pos = idx;
                    }
                }
                if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
                    return false;
                }
                out_view.open_brace_tok = self.cst_arena.getNode(raw_children.items[lbrace_pos.?]).token;
                out_view.close_brace_tok = self.cst_arena.getNode(raw_children.items[rbrace_pos.?]).token;
                for (raw_children.items[lbrace_pos.? + 1 .. rbrace_pos.?]) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.kind == .struct_field or
                        child.kind == .enum_variant or
                        child.kind == .bit_field_member)
                    {
                        try out_view.siblings.append(self.allocator, child_id);
                    }
                }
                return true;
            },
            .block => {
                var raw_children: std.ArrayList(CstNodeIndex) = .empty;
                defer raw_children.deinit(self.allocator);
                try self.collectDirectChildren(node_idx, &raw_children);

                var inner_block_pos: ?usize = null;
                var wrapper_kw_pos: ?usize = null;
                for (raw_children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.kind == .block and inner_block_pos == null) {
                        inner_block_pos = idx;
                    } else if (child.subtree_size == 1 and !child.token.isNone() and inner_block_pos == null) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .kw_comptime or tok_kind == .kw_unsafe or tok_kind == .kw_async) {
                            wrapper_kw_pos = idx;
                        }
                    }
                }
                if (wrapper_kw_pos != null and inner_block_pos != null and wrapper_kw_pos.? < inner_block_pos.?) {
                    return false;
                }

                var lbrace_pos: ?usize = null;
                var rbrace_pos: ?usize = null;
                for (raw_children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                        if (tok_kind == .rbrace) rbrace_pos = idx;
                    }
                }
                if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
                    return false;
                }
                out_view.open_brace_tok = self.cst_arena.getNode(raw_children.items[lbrace_pos.?]).token;
                out_view.close_brace_tok = self.cst_arena.getNode(raw_children.items[rbrace_pos.?]).token;
                for (raw_children.items[lbrace_pos.? + 1 .. rbrace_pos.?]) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.kind == .empty_stmt) continue;
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const rec = self.token_buffer.getToken(child.token);
                        if (rec.kind == .semi or (rec.kind == .invalid_token and rec.flags.is_synthesized)) {
                            continue;
                        }
                    }
                    try out_view.siblings.append(self.allocator, child_id);
                }
                return true;
            },
            else => return false,
        }
    }

    /// Collects enclosing sibling containers from `.file_end` down to the tightest container around `[sel_start .. sel_end]`.
    fn collectEnclosingContainers(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        sel_start: u32,
        sel_end: u32,
        out_containers: *std.ArrayList(CstNodeIndex),
    ) std.mem.Allocator.Error!void {
        const node = self.cst_arena.getNode(node_idx);
        if (node.kind == .file_end) {
            try out_containers.append(self.allocator, node_idx);
        } else {
            var probe_view: ContainerView = .{};
            defer probe_view.deinit(self.allocator);
            if (try self.extractContainerView(node_idx, &probe_view)) {
                if (!probe_view.open_brace_tok.isNone() and !probe_view.close_brace_tok.isNone()) {
                    const open_rec = self.token_buffer.getToken(probe_view.open_brace_tok);
                    if (sel_start >= open_rec.byte_offset + open_rec.byte_len and
                        sel_end <= self.token_buffer.getToken(probe_view.close_brace_tok).byte_offset)
                    {
                        try out_containers.append(self.allocator, node_idx);
                    }
                }
            }
        }

        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size > 1) {
                const first_tok = self.findFirstTokenInSubtree(child_id);
                const last_tok = self.findLastTokenInSubtree(child_id);
                if (!first_tok.isNone() and !last_tok.isNone()) {
                    const first_rec = self.token_buffer.getToken(first_tok);
                    const last_rec = self.token_buffer.getToken(last_tok);
                    if (first_rec.byte_offset <= sel_end and
                        last_rec.byte_offset + last_rec.byte_len >= sel_start)
                    {
                        try self.collectEnclosingContainers(child_id, sel_start, sel_end, out_containers);
                    }
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
    }

    /// Returns `true` if `trimmed` is a 2-byte `/|` outer doc comment (`ADR-24A`).
    inline fn isOuterDocCommentText(trimmed: []const u8) bool {
        return std.mem.startsWith(u8, trimmed, "/|");
    }

    /// Returns `true` if `trimmed` is a 2-byte `/#` module doc comment (`ADR-24A`).
    inline fn isModuleDocCommentText(trimmed: []const u8) bool {
        return std.mem.startsWith(u8, trimmed, "/#");
    }

    /// Emits a `/#` or fallback `/|` line with `ADR-24A` 2-byte prefix space normalization while preserving fenced code blocks.
    fn emitNormalizedDocComment(
        self: *CstFormatter,
        trimmed: []const u8,
        active_fence_char: *u8,
        active_fence_len: *usize,
    ) !void {
        const after_prefix = trimmed[2..];
        const stripped_after_space = if (after_prefix.len > 0 and after_prefix[0] == ' ')
            after_prefix[1..]
        else
            after_prefix;
        var lead_spaces: usize = 0;
        while (lead_spaces < stripped_after_space.len and stripped_after_space[lead_spaces] == ' ') : (lead_spaces += 1) {}
        const trimmed_left = stripped_after_space[lead_spaces..];

        var is_fence_delim = false;
        if (lead_spaces <= 3) {
            if (active_fence_char.* == 0) {
                if (doc_ast_mod.matchOpeningCodeFence(trimmed_left)) |opened| {
                    active_fence_char.* = opened.fence_char;
                    active_fence_len.* = opened.run_len;
                    is_fence_delim = true;
                }
            } else if (doc_ast_mod.isClosingCodeFence(trimmed_left, active_fence_char.*, active_fence_len.*)) {
                is_fence_delim = true;
                active_fence_char.* = 0;
                active_fence_len.* = 0;
            }
        }
        if (active_fence_char.* != 0 and !is_fence_delim) {
            try self.doc_arena.emitText(trimmed);
            return;
        }
        if (trimmed.len > 2 and trimmed[2] != ' ' and trimmed[2] != '\t') {
            try self.doc_arena.emitText(trimmed[0..2]);
            try self.doc_arena.emitText(" ");
            try self.doc_arena.emitText(trimmed[2..]);
        } else {
            try self.doc_arena.emitText(trimmed);
        }
    }

    /// Looks up an attached item `DocBlockId` whose line-0 `'/'` starts at `slash_byte` in $O(\log B)$ time.
    fn findAttachedItemDocBlockAtByte(
        self: *const CstFormatter,
        slash_byte: u32,
    ) ?doc_ast_mod.DocBlockId {
        const blocks = self.doc_ast.blocks.items;
        if (blocks.len == 0) return null;
        const item_start: usize = if (!self.doc_ast.module_doc_block.isNone() and
            self.doc_ast.module_doc_block.asInt() == 0 and
            blocks[0].flags.is_module_doc)
            1
        else
            0;
        var low: usize = item_start;
        var high: usize = blocks.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            const block = blocks[mid];
            const block_lines = self.doc_ast.blockLines(block);
            if (block_lines.len == 0) return null;
            const first_raw_byte = block_lines[0].raw_start_byte;
            if (first_raw_byte == slash_byte) {
                if (block.flags.is_module_doc or
                    block.attached_cst.isNone() or
                    block.flags.has_u16_saturation)
                {
                    return null;
                }
                return doc_ast_mod.DocBlockId.fromInt(@intCast(mid));
            } else if (first_raw_byte < slash_byte) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        return null;
    }

    /// Formats an attached item `/|` `DocBlock` starting at `slash_byte` via `ADR-27C`, returning the last consumed trivia index.
    fn tryEmitNormalizedItemDocBlock(
        self: *CstFormatter,
        slash_byte: u32,
        start_piece_idx: u32,
        leading_end: u32,
    ) !?u32 {
        const block_id = self.findAttachedItemDocBlockAtByte(slash_byte) orelse return null;
        const block = self.doc_ast.getBlock(block_id) orelse return null;
        if (self.hasFmtOffAttribute(block.attached_cst)) return null;

        const raw_range = self.doc_ast.blockRawByteRange(self.source, block_id, false) orelse return null;
        for (self.suppressed_ranges.items) |supp| {
            if (raw_range.start_byte < supp.on_end and raw_range.end_byte > supp.off_start) {
                return null;
            }
        }

        const block_lines = self.doc_ast.blockLines(block);
        if (block_lines.len == 0) return null;

        var last_piece_idx: u32 = start_piece_idx;
        while (last_piece_idx + 1 < leading_end and
            self.trivia_slice[last_piece_idx + 1].byte_offset < raw_range.end_byte) : (last_piece_idx += 1)
        {}
        if (self.trivia_slice[last_piece_idx].byte_offset < block_lines[block_lines.len - 1].raw_start_byte) {
            return null;
        }

        const active_indent: usize = @intCast(self.doc_arena.current_indent);
        const effective_max_cols: usize = @max(
            @as(usize, 8),
            doc_ast_mod.MAX_DOC_COLS -| active_indent,
        );
        const normalized = try doc_ast_mod.formatNormalizedDocBlock(
            self.allocator,
            self.source,
            self.token_buffer,
            self.cst_arena,
            &self.doc_ast,
            block_id,
            .{
                .indent_spaces = 0,
                .max_cols = effective_max_cols,
            },
        );
        defer self.allocator.free(normalized);

        var line_iter = std.mem.splitScalar(u8, normalized, '\n');
        var is_first_norm_line = true;
        while (line_iter.next()) |raw_norm_line| {
            if (!is_first_norm_line) {
                try self.doc_arena.emitHardLine();
            }
            is_first_norm_line = false;
            const clean_line = if (raw_norm_line.len > 0 and raw_norm_line[raw_norm_line.len - 1] == '\r')
                raw_norm_line[0 .. raw_norm_line.len - 1]
            else
                raw_norm_line;
            try self.doc_arena.emitText(clean_line);
        }
        return last_piece_idx;
    }

    /// Returns `true` when any item token or comment follows token `0`'s leading `/#` module header block.
    fn hasContentFollowingTokenZeroModDoc(self: *const CstFormatter) bool {
        if (self.token_meta.len == 0) return false;
        const tok0_rec = self.token_buffer.getToken(TokenIndex.fromInt(0));
        if (tok0_rec.kind != .eof and tok0_rec.kind != .semi and
            !(tok0_rec.kind == .invalid_token and tok0_rec.flags.is_synthesized))
        {
            return true;
        }
        if (self.token_meta[0].has_trailing_comments) return true;
        var scan_i: usize = 1;
        while (scan_i < self.token_meta.len) : (scan_i += 1) {
            if (self.token_meta[scan_i].has_leading_comments or self.token_meta[scan_i].has_trailing_comments) {
                return true;
            }
            const rec = self.token_buffer.getToken(TokenIndex.fromInt(@intCast(scan_i)));
            if (rec.kind != .eof and rec.kind != .semi and
                !(rec.kind == .invalid_token and rec.flags.is_synthesized))
            {
                return true;
            }
        }
        return false;
    }

    /// Emits all unconsumed leading comments of `tok_id` into `self.doc_arena`.
    fn emitLeadingTrivia(
        self: *CstFormatter,
        tok_id: TokenIndex,
        is_blank_line_allowed: bool,
    ) !void {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return;
        var meta = &self.token_meta[tok_id.asInt()];
        if (meta.is_leading_consumed) return;
        meta.is_leading_consumed = true;

        if (!meta.has_leading_comments) return;

        const all_trivia = self.trivia_slice;
        const tok_rec = self.token_buffer.getToken(tok_id);
        var newline_count: u32 = if (meta.has_split_newline) 1 else 0;
        var has_emitted_any_comment = false;
        var active_fence_char: u8 = 0;
        var active_fence_len: usize = 0;
        var active_doc_kind: ?TriviaKind = null;
        var has_passed_top_mod_doc_region = tok_id.asInt() != 0;
        var is_in_top_mod_doc_block = false;

        var idx: u32 = meta.leading_start;
        while (idx < meta.leading_end) : (idx += 1) {
            const piece = all_trivia[idx];
            if (isNewlineTrivia(piece.kind)) {
                newline_count += 1;
                continue;
            }
            if (!isCommentOrShebangTrivia(piece.kind)) continue;

            const start: usize = piece.byte_offset;
            if (start >= self.source.len) continue;
            const end: usize = @min(self.source.len, start + piece.byte_len);
            const raw_slice = self.source[start..end];
            const trimmed = std.mem.trimEnd(u8, raw_slice, " \t\r\n");

            const is_outer_doc = piece.kind == .doc_comment and isOuterDocCommentText(trimmed);
            const is_mod_doc = piece.kind == .module_doc_comment and isModuleDocCommentText(trimmed);
            const eff_doc_kind: ?TriviaKind = if (is_outer_doc)
                .doc_comment
            else if (is_mod_doc)
                .module_doc_comment
            else
                null;
            if (newline_count >= 2 or eff_doc_kind == null or active_doc_kind != eff_doc_kind) {
                active_fence_char = 0;
                active_fence_len = 0;
                active_doc_kind = eff_doc_kind;
            }

            var should_force_blank_after_mod_doc = false;
            if (piece.kind == .shebang and !has_emitted_any_comment) {
                // Keep `has_passed_top_mod_doc_region` unchanged so `#!` followed by `/#` recognizes the header.
            } else if (!has_passed_top_mod_doc_region and is_mod_doc) {
                if (is_in_top_mod_doc_block and newline_count >= 2) {
                    should_force_blank_after_mod_doc = true;
                    is_in_top_mod_doc_block = false;
                    has_passed_top_mod_doc_region = true;
                } else {
                    is_in_top_mod_doc_block = true;
                }
            } else {
                if (is_in_top_mod_doc_block) {
                    should_force_blank_after_mod_doc = true;
                    is_in_top_mod_doc_block = false;
                }
                has_passed_top_mod_doc_region = true;
            }

            if (has_emitted_any_comment) {
                if (should_force_blank_after_mod_doc or (is_blank_line_allowed and newline_count >= 2)) {
                    try self.doc_arena.emitBlankLines(
                        if (self.container_depth == 0 and is_blank_line_allowed and newline_count >= 3) 2 else 1,
                    );
                } else {
                    try self.doc_arena.emitHardLine();
                }
            } else if (self.doc_arena.instructions.items.len > 0 and
                !self.hasTrailingNewlineInstruction())
            {
                if (is_blank_line_allowed and newline_count >= 2) {
                    try self.doc_arena.emitBlankLines(
                        if (self.container_depth == 0 and newline_count >= 3) 2 else 1,
                    );
                } else {
                    try self.doc_arena.emitHardLine();
                }
            }

            if (is_outer_doc) {
                if (try self.tryEmitNormalizedItemDocBlock(piece.byte_offset, idx, meta.leading_end)) |last_doc_idx| {
                    active_fence_char = 0;
                    active_fence_len = 0;
                    active_doc_kind = .doc_comment;
                    has_emitted_any_comment = true;
                    newline_count = 0;
                    idx = last_doc_idx;
                    continue;
                }
            }
            if (eff_doc_kind != null) {
                try self.emitNormalizedDocComment(trimmed, &active_fence_char, &active_fence_len);
            } else {
                try self.doc_arena.emitText(trimmed);
            }
            has_emitted_any_comment = true;
            newline_count = 0;
        }

        if (has_emitted_any_comment) {
            const should_blank_after_top_mod_doc = is_in_top_mod_doc_block and
                self.hasContentFollowingTokenZeroModDoc();
            if (should_blank_after_top_mod_doc or
                (is_blank_line_allowed and newline_count >= 2 and tok_rec.kind != .eof))
            {
                const allow_two = self.container_depth == 0 and
                    is_blank_line_allowed and newline_count >= 3 and tok_rec.kind != .eof;
                try self.doc_arena.emitBlankLines(if (allow_two) 2 else 1);
            } else {
                try self.doc_arena.emitHardLine();
            }
        }
    }

    /// Emits a single trailing comment piece as a normalized `line_suffix` instruction.
    fn emitTrailingCommentPiece(self: *CstFormatter, piece: TriviaPiece) !void {
        if (!isCommentOrShebangTrivia(piece.kind)) return;
        const start: usize = piece.byte_offset;
        if (start >= self.source.len) return;
        const end: usize = @min(self.source.len, start + piece.byte_len);
        const raw_slice = self.source[start..end];
        const trimmed = std.mem.trimEnd(u8, raw_slice, " \t\r\n");
        const is_doc = (piece.kind == .doc_comment and isOuterDocCommentText(trimmed)) or
            (piece.kind == .module_doc_comment and isModuleDocCommentText(trimmed));
        if (is_doc) {
            if (trimmed.len > 2 and trimmed[2] != ' ' and trimmed[2] != '\t') {
                const norm_buf = try std.fmt.allocPrint(
                    self.allocator,
                    "{s} {s}",
                    .{ trimmed[0..2], trimmed[2..] },
                );
                defer self.allocator.free(norm_buf);
                try self.doc_arena.emitLineSuffix(norm_buf);
            } else {
                try self.doc_arena.emitLineSuffix(trimmed);
            }
            return;
        }
        try self.doc_arena.emitLineSuffix(raw_slice);
    }

    /// Emits all unconsumed same-line trailing comments of `tok_id` as `line_suffix` instructions.
    fn emitTrailingTrivia(self: *CstFormatter, tok_id: TokenIndex) !void {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return;
        var meta = &self.token_meta[tok_id.asInt()];
        if (meta.is_trailing_consumed) return;
        meta.is_trailing_consumed = true;

        if (!meta.has_trailing_comments) return;

        const all_trivia = self.trivia_slice;
        for (all_trivia[meta.trailing_start..meta.trailing_end]) |piece| {
            try self.emitTrailingCommentPiece(piece);
        }

        var idx: u32 = meta.stolen_trailing_start;
        while (idx < meta.stolen_trailing_end) : (idx += 1) {
            try self.emitTrailingCommentPiece(all_trivia[idx]);
        }
    }

    /// Flushes any unconsumed leading or trailing comments on tokens in `[start_tok .. end_tok)`.
    fn flushUnconsumedCommentsInRange(
        self: *CstFormatter,
        start_tok: u32,
        end_tok: u32,
        is_blank_line_allowed: bool,
    ) !void {
        const limit: u32 = @min(end_tok, @as(u32, @intCast(self.token_meta.len)));
        var tok_i: u32 = start_tok;
        while (tok_i < limit) : (tok_i += 1) {
            const tok_id = TokenIndex.fromInt(tok_i);
            const meta = self.token_meta[tok_i];
            const has_lead = !meta.is_leading_consumed and meta.has_leading_comments;
            const has_trail = !meta.is_trailing_consumed and meta.has_trailing_comments;
            if (!has_lead and !has_trail) continue;

            if (has_lead) {
                if (self.doc_arena.instructions.items.len > 0 and !self.hasTrailingNewlineInstruction()) {
                    if (is_blank_line_allowed and meta.has_leading_blank_line) {
                        try self.doc_arena.emitBlankLines(
                            if (self.container_depth == 0 and meta.leading_blank_lines >= 2) 2 else 1,
                        );
                    } else {
                        try self.doc_arena.emitHardLine();
                    }
                }
                try self.emitLeadingTrivia(tok_id, is_blank_line_allowed);
                if (!has_trail and !self.hasTrailingNewlineInstruction()) {
                    try self.doc_arena.emitHardLine();
                }
            }
            if (has_trail) {
                if (!has_lead and meta.has_leading_newline and
                    self.doc_arena.instructions.items.len > 0 and
                    !self.hasTrailingNewlineInstruction())
                {
                    if (is_blank_line_allowed and meta.has_leading_blank_line) {
                        try self.doc_arena.emitBlankLines(
                            if (self.container_depth == 0 and meta.leading_blank_lines >= 2) 2 else 1,
                        );
                    } else {
                        try self.doc_arena.emitHardLine();
                    }
                }
                try self.emitTrailingTrivia(tok_id);
                try self.doc_arena.emitHardLine();
            }
        }
    }

    /// Resolves the output text for `tok_id`, applying role-aware `--fix` renaming when active.
    fn resolveIdentifierFixText(self: *const CstFormatter, tok_id: TokenIndex, kind: TokenKind) []const u8 {
        const raw_lexeme = self.getTokenLexeme(tok_id);
        if (!self.is_fix_mode or !isRenamableIdentifierKind(kind)) return raw_lexeme;

        const role = self.token_meta[tok_id.asInt()].decl_role;
        switch (role) {
            .type_decl => return self.type_rename_map.get(raw_lexeme) orelse raw_lexeme,
            .const_decl => return self.const_rename_map.get(raw_lexeme) orelse raw_lexeme,
            .value_decl => return self.value_rename_map.get(raw_lexeme) orelse raw_lexeme,
            .none => {
                if (self.in_type_context > 0) {
                    if (self.declared_type_names.contains(raw_lexeme)) {
                        return self.type_rename_map.get(raw_lexeme) orelse raw_lexeme;
                    }
                    if (self.declared_const_names.contains(raw_lexeme)) {
                        return self.const_rename_map.get(raw_lexeme) orelse raw_lexeme;
                    }
                    return self.type_rename_map.get(raw_lexeme) orelse raw_lexeme;
                }
                if (self.declared_value_names.contains(raw_lexeme)) {
                    return self.value_rename_map.get(raw_lexeme) orelse raw_lexeme;
                }
                if (self.declared_const_names.contains(raw_lexeme)) {
                    return self.const_rename_map.get(raw_lexeme) orelse raw_lexeme;
                }
                if (self.declared_type_names.contains(raw_lexeme)) {
                    return self.type_rename_map.get(raw_lexeme) orelse raw_lexeme;
                }
                return raw_lexeme;
            },
        }
    }

    /// Computes the leading horizontal column indentation of the line containing `byte_offset` in `self.source`.
    fn computeLineIndentAtByte(self: *const CstFormatter, byte_offset: u32) u32 {
        const clamped_off: usize = @min(self.source.len, @as(usize, byte_offset));
        var line_start: usize = clamped_off;
        while (line_start > 0 and self.source[line_start - 1] != '\n') : (line_start -= 1) {}
        var indent_cols: u32 = 0;
        var scan_idx: usize = line_start;
        while (scan_idx < self.source.len) : (scan_idx += 1) {
            if (self.source[scan_idx] == ' ') {
                indent_cols += 1;
            } else if (self.source[scan_idx] == '\t') {
                indent_cols += INDENT_SPACES;
            } else {
                break;
            }
        }
        return indent_cols;
    }

    /// Applies active `--fix` identifier rename maps across tokens of a single-line hole expression `expr_src`.
    fn applyFixRenamesToSnippetAlloc(self: *const CstFormatter, expr_src: []const u8) !?[]u8 {
        if (!self.is_fix_mode) return null;
        if (self.value_rename_map.count() == 0 and
            self.const_rename_map.count() == 0 and
            self.type_rename_map.count() == 0)
        {
            return null;
        }
        var tok_buf = TokenBuffer.init(self.allocator);
        defer tok_buf.deinit();
        try lexer.tokenize(expr_src, FileId.fromInt(0), &tok_buf, null, null);
        if (hasAnyErrorOrSynthesizedTokens(&tok_buf)) return null;

        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(self.allocator);
        var has_any_rename = false;
        var prev_end: usize = 0;
        const tok_count = tok_buf.countTokens();
        var tok_i: usize = 0;
        while (tok_i < tok_count) : (tok_i += 1) {
            const rec = tok_buf.getToken(TokenIndex.fromInt(@intCast(tok_i)));
            if (rec.kind == .eof) break;
            if (!isRenamableIdentifierKind(rec.kind)) continue;
            const tok_start: usize = rec.byte_offset;
            const tok_end: usize = @min(expr_src.len, tok_start + rec.byte_len);
            if (tok_start < prev_end or tok_start >= tok_end) continue;
            const raw_ident = expr_src[tok_start..tok_end];

            const replacement: ?[]const u8 = if (self.declared_value_names.contains(raw_ident))
                self.value_rename_map.get(raw_ident)
            else if (self.declared_const_names.contains(raw_ident))
                self.const_rename_map.get(raw_ident)
            else if (self.declared_type_names.contains(raw_ident))
                self.type_rename_map.get(raw_ident)
            else
                null;
            if (replacement) |new_ident| {
                if (!std.mem.eql(u8, raw_ident, new_ident)) {
                    try out.appendSlice(self.allocator, expr_src[prev_end..tok_start]);
                    try out.appendSlice(self.allocator, new_ident);
                    prev_end = tok_end;
                    has_any_rename = true;
                }
            }
        }
        if (!has_any_rename) {
            out.deinit(self.allocator);
            return null;
        }
        try out.appendSlice(self.allocator, expr_src[prev_end..]);
        return try out.toOwnedSlice(self.allocator);
    }

    /// Formats a single-line inner `{Expr}` expression canonically via `CstFormatter` (`ADR-24B`).
    fn formatSingleLineFmtHoleExprAlloc(self: *const CstFormatter, expr_slice: []const u8) !?[]u8 {
        if (expr_slice.len == 0 or self.in_fmt_hole_depth >= MAX_FMT_HOLE_FORMAT_DEPTH) return null;
        const maybe_renamed = try self.applyFixRenamesToSnippetAlloc(expr_slice);
        defer if (maybe_renamed) |renamed| self.allocator.free(renamed);
        const active_expr = maybe_renamed orelse expr_slice;

        const wrapped_src = try std.fmt.allocPrint(
            self.allocator,
            "{s}{s}{s}",
            .{ FMT_HOLE_WRAPPER_PREFIX, active_expr, FMT_HOLE_WRAPPER_SUFFIX },
        );
        defer self.allocator.free(wrapped_src);

        var tok_buf = TokenBuffer.init(self.allocator);
        defer tok_buf.deinit();
        var cst_arena = LosslessCstArena.init(self.allocator);
        defer cst_arena.deinit();
        var ast_arena = AstArena.init(self.allocator);
        defer ast_arena.deinit();
        var sink = DiagnosticSink.init(self.allocator);
        defer sink.deinit();

        _ = try parser.parseSource(wrapped_src, FileId.fromInt(0), &tok_buf, &cst_arena, &ast_arena, &sink, null);
        if (sink.error_count > 0 or hasAnyErrorOrSynthesizedTokens(&tok_buf) or cst_arena.countNodes() == 0) {
            return null;
        }

        var doc_arena = DocArena.init(self.allocator);
        defer doc_arena.deinit();
        var sub_fmt = try CstFormatter.init(
            self.allocator,
            wrapped_src,
            &tok_buf,
            &cst_arena,
            &doc_arena,
            false,
        );
        defer sub_fmt.deinit();
        sub_fmt.in_fmt_hole_depth = self.in_fmt_hole_depth + 1;
        try sub_fmt.formatRoot();

        var renderer = DocRenderer.init(self.allocator, 4096);
        defer renderer.deinit();
        const rendered = try renderer.render(&doc_arena);
        defer self.allocator.free(rendered);

        if (!std.mem.startsWith(u8, rendered, FMT_HOLE_WRAPPER_PREFIX) or
            !std.mem.endsWith(u8, rendered, FMT_HOLE_WRAPPER_SUFFIX))
        {
            return null;
        }
        const inner_start = FMT_HOLE_WRAPPER_PREFIX.len;
        const inner_end = rendered.len - FMT_HOLE_WRAPPER_SUFFIX.len;
        if (inner_end < inner_start) return null;
        const formatted_expr = rendered[inner_start..inner_end];
        if (std.mem.indexOfAny(u8, formatted_expr, "\r\n") != null) return null;
        return try self.allocator.dupe(u8, formatted_expr);
    }

    /// Formats single-line `{Expr[=][:Spec]}` holes inside `.fmt_string_lit` (`raw_str`), returning `null` if unchanged.
    fn formatFmtStringLiteralHolesAlloc(self: *const CstFormatter, raw_str: []const u8) !?[]u8 {
        if (self.in_fmt_hole_depth >= MAX_FMT_HOLE_FORMAT_DEPTH or raw_str.len < 3 or raw_str[0] != 'f') {
            return null;
        }
        var open_quote_idx: usize = 1;
        var hash_count: usize = 0;
        while (open_quote_idx < raw_str.len and raw_str[open_quote_idx] == '#') : (open_quote_idx += 1) {
            hash_count += 1;
        }
        if (open_quote_idx + 2 + hash_count > raw_str.len or raw_str[open_quote_idx] != '"') return null;
        const close_quote_idx: usize = raw_str.len - 1 - hash_count;
        if (close_quote_idx <= open_quote_idx or raw_str[close_quote_idx] != '"') return null;
        if (!hasHashPrefixAt(raw_str, raw_str.len - hash_count, hash_count)) return null;

        const body_start = open_quote_idx + 1;
        const body_bytes = raw_str[body_start..close_quote_idx];
        if (std.mem.indexOfScalar(u8, body_bytes, '{') == null) return null;

        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(self.allocator);
        try out.appendSlice(self.allocator, raw_str[0..body_start]);

        var has_any_change = false;
        var cursor: usize = 0;
        while (cursor < body_bytes.len) {
            const cur_byte = body_bytes[cursor];
            if (cur_byte == '\\' and cursor + 1 < body_bytes.len) {
                try out.appendSlice(self.allocator, body_bytes[cursor .. cursor + 2]);
                cursor += 2;
                continue;
            }
            if (cur_byte == '{') {
                if (cursor + 1 < body_bytes.len and body_bytes[cursor + 1] == '{') {
                    try out.appendSlice(self.allocator, "{{");
                    cursor += 2;
                    continue;
                }
                const hole_end = skipInterpolationHoleInMultiline(body_bytes, cursor);
                if (hole_end <= cursor + 1 or hole_end > body_bytes.len or body_bytes[hole_end - 1] != '}') {
                    try out.appendSlice(self.allocator, body_bytes[cursor..hole_end]);
                    cursor = hole_end;
                    continue;
                }
                const raw_hole_with_braces = body_bytes[cursor..hole_end];
                const hole_inner = body_bytes[cursor + 1 .. hole_end - 1];
                if (std.mem.indexOfAny(u8, hole_inner, "\r\n") != null) {
                    try out.appendSlice(self.allocator, raw_hole_with_braces);
                    cursor = hole_end;
                    continue;
                }
                const split = splitFmtHoleTopLevel(hole_inner);
                if (try self.formatSingleLineFmtHoleExprAlloc(split.expr_slice)) |formatted_expr| {
                    defer self.allocator.free(formatted_expr);
                    const start_len = out.items.len;
                    try out.append(self.allocator, '{');
                    try out.appendSlice(self.allocator, formatted_expr);
                    if (split.has_debug_eq) try out.append(self.allocator, '=');
                    try out.appendSlice(self.allocator, split.spec_with_colon);
                    try out.append(self.allocator, '}');
                    if (!std.mem.eql(u8, out.items[start_len..], raw_hole_with_braces)) {
                        has_any_change = true;
                    }
                } else {
                    try out.appendSlice(self.allocator, raw_hole_with_braces);
                }
                cursor = hole_end;
                continue;
            }
            try out.append(self.allocator, cur_byte);
            cursor += 1;
        }

        if (!has_any_change) {
            out.deinit(self.allocator);
            return null;
        }
        try out.appendSlice(self.allocator, raw_str[close_quote_idx..]);
        return try out.toOwnedSlice(self.allocator);
    }

    /// Emits `tok_id`'s leading trivia and glyph text without consuming its trailing trivia yet.
    fn emitTokenLeadingAndGlyph(
        self: *CstFormatter,
        tok_id: TokenIndex,
        override_text: ?[]const u8,
        is_blank_line_allowed: bool,
    ) !void {
        if (tok_id.isNone()) return;
        try self.emitLeadingTrivia(tok_id, is_blank_line_allowed);
        const rec = self.token_buffer.getToken(tok_id);
        self.token_meta[tok_id.asInt()].is_token_emitted = true;

        if (override_text) |custom_str| {
            try self.doc_arena.emitText(custom_str);
        } else if (!rec.flags.is_synthesized and rec.kind != .eof) {
            if (!rec.flags.has_lexer_error and (rec.kind == .int_lit or rec.kind == .float_lit)) {
                const raw_num = self.getTokenLexeme(tok_id);
                if (lexer.extractNumericSuffix(raw_num)) |parsed_num| {
                    if (parsed_num.suffix_type != null and !parsed_num.has_underscore_sep) {
                        try self.doc_arena.emitText(parsed_num.digits_slice);
                        try self.doc_arena.emitText("_");
                        try self.doc_arena.emitText(parsed_num.suffix_slice);
                        return;
                    }
                } else |_| {}
            }
            if (!rec.flags.has_lexer_error and
                (rec.kind == .string_lit or rec.kind == .byte_string_lit or rec.kind == .fmt_string_lit))
            {
                const raw_str = self.getTokenLexeme(tok_id);
                const maybe_fmt_holes = if (rec.kind == .fmt_string_lit)
                    try self.formatFmtStringLiteralHolesAlloc(raw_str)
                else
                    null;
                defer if (maybe_fmt_holes) |owned_fmt| self.allocator.free(owned_fmt);
                const active_str = maybe_fmt_holes orelse raw_str;

                if (extractMultilineDedentedStringParts(active_str) != null) {
                    try self.doc_arena.emitMultilineString(
                        active_str,
                        self.computeLineIndentAtByte(rec.byte_offset),
                    );
                    return;
                }
                if (maybe_fmt_holes != null) {
                    try self.doc_arena.emitText(active_str);
                    return;
                }
            }
            try self.doc_arena.emitText(self.resolveIdentifierFixText(tok_id, rec.kind));
        }
    }

    /// Emits a token leaf (with its leading and trailing trivia), applying `--fix` casing if active.
    fn emitTokenWithTrivia(
        self: *CstFormatter,
        tok_id: TokenIndex,
        override_text: ?[]const u8,
        is_blank_line_allowed: bool,
    ) !void {
        if (tok_id.isNone()) return;
        try self.emitTokenLeadingAndGlyph(tok_id, override_text, is_blank_line_allowed);
        try self.emitTrailingTrivia(tok_id);
    }

    /// Formats an empty delimiter pair (`{}`, `()`, `[]`), preserving any dangling inner comments.
    fn formatEmptyContainer(
        self: *CstFormatter,
        open_tok: TokenIndex,
        close_tok: TokenIndex,
        open_str: []const u8,
        close_str: []const u8,
    ) !void {
        if (!open_tok.isNone()) {
            try self.emitLeadingTrivia(open_tok, false);
            self.token_meta[open_tok.asInt()].is_token_emitted = true;
        }
        try self.doc_arena.emitText(open_str);

        const has_dangling = if (!open_tok.isNone() and !close_tok.isNone())
            self.hasUnconsumedCommentsInTokenRange(open_tok.asInt(), close_tok.asInt(), true, true)
        else
            false;

        if (has_dangling) {
            try self.doc_arena.beginIndent(INDENT_SPACES);
            if (!open_tok.isNone()) {
                try self.emitTrailingTrivia(open_tok);
            }
            try self.doc_arena.emitHardLine();
            try self.flushUnconsumedCommentsInRange(open_tok.asInt() + 1, close_tok.asInt(), true);
            if (self.hasUnconsumedLeadingComments(close_tok)) {
                if (!self.hasTrailingNewlineInstruction()) {
                    try self.doc_arena.emitHardLine();
                }
                try self.emitLeadingTrivia(close_tok, true);
            }
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.emitHardLine();
        } else {
            if (!open_tok.isNone()) {
                try self.emitTrailingTrivia(open_tok);
            }
            if (!close_tok.isNone()) {
                try self.emitLeadingTrivia(close_tok, false);
            }
        }

        try self.doc_arena.emitText(close_str);
        if (!close_tok.isNone()) {
            self.token_meta[close_tok.asInt()].is_token_emitted = true;
            try self.emitTrailingTrivia(close_tok);
        }
    }

    /// Marks all tokens, trivia, and suppression directives in `[start_byte .. end_byte]` as consumed.
    fn markByteRangeConsumed(self: *CstFormatter, start_byte: u32, end_byte: u32) void {
        for (self.suppressed_ranges.items) |*supp| {
            if (supp.off_start >= start_byte and supp.off_start < end_byte) {
                supp.is_emitted = true;
            }
        }

        const all_trivia = self.trivia_slice;
        const token_count = self.token_buffer.countTokens();
        var i: usize = 0;
        while (i < token_count) : (i += 1) {
            const tok_id = TokenIndex.fromInt(@intCast(i));
            const rec = self.token_buffer.getToken(tok_id);
            var meta = &self.token_meta[i];

            if (!rec.flags.is_synthesized and rec.byte_offset >= start_byte and rec.byte_offset < end_byte) {
                meta.is_token_emitted = true;
                meta.is_leading_consumed = true;
                meta.is_trailing_consumed = true;
                continue;
            }
            if (meta.leading_start < meta.leading_end) {
                var has_advanced_lead = false;
                while (meta.leading_start < meta.leading_end) {
                    const piece = all_trivia[meta.leading_start];
                    if (piece.byte_offset >= start_byte and piece.byte_offset < end_byte) {
                        meta.leading_start += 1;
                        has_advanced_lead = true;
                    } else {
                        break;
                    }
                }
                if (meta.leading_start >= meta.leading_end) {
                    meta.is_leading_consumed = true;
                    meta.has_leading_blank_line = false;
                    meta.leading_blank_lines = 0;
                    meta.has_leading_comments = false;
                    meta.has_doc_comment = false;
                } else if (has_advanced_lead) {
                    meta.has_split_newline = false;
                    meta.has_leading_blank_line = false;
                    meta.leading_blank_lines = 0;
                    meta.has_leading_newline = false;
                    meta.has_leading_comments = false;
                    meta.has_doc_comment = false;
                    var consecutive_newlines: u32 = 0;
                    var has_seen_comment = false;
                    var scan_idx: u32 = meta.leading_start;
                    while (scan_idx < meta.leading_end) : (scan_idx += 1) {
                        const kind = all_trivia[scan_idx].kind;
                        if (isNewlineTrivia(kind)) {
                            consecutive_newlines += 1;
                            if (!has_seen_comment and consecutive_newlines >= 2) {
                                meta.has_leading_blank_line = true;
                                meta.leading_blank_lines = if (consecutive_newlines >= 3)
                                    2
                                else
                                    @max(meta.leading_blank_lines, 1);
                            }
                        } else if (isCommentOrShebangTrivia(kind)) {
                            if (!has_seen_comment and consecutive_newlines >= 2) {
                                meta.has_leading_blank_line = true;
                                meta.leading_blank_lines = if (consecutive_newlines >= 3)
                                    2
                                else
                                    @max(meta.leading_blank_lines, 1);
                            }
                            has_seen_comment = true;
                            meta.has_leading_comments = true;
                            if (kind == .doc_comment or kind == .module_doc_comment) {
                                meta.has_doc_comment = true;
                            }
                            consecutive_newlines = 0;
                        }
                    }
                    if (!has_seen_comment and consecutive_newlines >= 2) {
                        meta.has_leading_blank_line = true;
                        meta.leading_blank_lines = if (consecutive_newlines >= 3)
                            2
                        else
                            @max(meta.leading_blank_lines, 1);
                    }
                    if (consecutive_newlines >= 1) {
                        meta.has_leading_newline = true;
                    }
                }
            }
            if (meta.stolen_trailing_start < meta.stolen_trailing_end) {
                const first_tr = all_trivia[meta.stolen_trailing_start];
                const last_tr = all_trivia[meta.stolen_trailing_end - 1];
                if (first_tr.byte_offset >= start_byte and
                    last_tr.byte_offset + last_tr.byte_len <= end_byte)
                {
                    meta.is_trailing_consumed = true;
                }
            }
        }
    }

    /// Returns `true` if `[off_start .. on_end]` lies strictly inside a `{ … }` body of `node_idx` that formats siblings.
    fn isSuppressionStrictlyInsideBody(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        off_start: u32,
        on_end: u32,
    ) bool {
        var has_inner_token = false;
        const tok_total = self.token_buffer.countTokens();
        var tok_i: usize = 0;
        while (tok_i < tok_total) : (tok_i += 1) {
            const rec = self.token_buffer.getToken(TokenIndex.fromInt(@intCast(tok_i)));
            if (rec.kind == .eof or rec.flags.is_synthesized) continue;
            if (rec.byte_offset >= off_start and rec.byte_offset < on_end) {
                has_inner_token = true;
                break;
            }
        }
        if (!has_inner_token) return false;

        const root = self.cst_arena.getNode(node_idx);
        if (root.subtree_size <= 1) return false;
        const sub_end: usize = @min(self.cst_arena.countNodes(), node_idx.asInt() + root.subtree_size);
        var cur: usize = node_idx.asInt();
        while (cur < sub_end) : (cur += 1) {
            const cand_id = CstNodeIndex.fromInt(@intCast(cur));
            const cand = self.cst_arena.getNode(cand_id);
            const is_sibling_container = switch (cand.kind) {
                .block,
                .struct_item,
                .enum_item,
                .union_item,
                .bit_field_item,
                .trait_item,
                .impl_item,
                .extern_block_item,
                => true,
                else => false,
            };
            if (!is_sibling_container or cand.subtree_size <= 1) continue;

            const cand_end: usize = @min(self.cst_arena.countNodes(), cur + cand.subtree_size);
            var open_tok: TokenIndex = .none;
            var close_tok: TokenIndex = .none;
            var child_cur: usize = cur + 1;
            while (child_cur < cand_end) {
                const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cur)));
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    const tk = self.token_buffer.getToken(child.token).kind;
                    if (tk == .lbrace and open_tok.isNone()) open_tok = child.token;
                    if (tk == .rbrace) close_tok = child.token;
                }
                child_cur += @max(@as(usize, 1), child.subtree_size);
            }
            if (!open_tok.isNone() and !close_tok.isNone()) {
                const open_rec = self.token_buffer.getToken(open_tok);
                const close_rec = self.token_buffer.getToken(close_tok);
                const body_start = open_rec.byte_offset + open_rec.byte_len;
                const body_end = close_rec.byte_offset;
                if (off_start >= body_start and on_end <= body_end) return true;
            }
        }
        return false;
    }

    /// Checks if `siblings[index]` starts inside a `// corex fmt: off` range or has `@fmt_off`.
    fn tryEmitSuppressedSiblingSpan(
        self: *CstFormatter,
        siblings: []const CstNodeIndex,
        index: *usize,
    ) !bool {
        const curr_node = siblings[index.*];

        // [1] Check for `@fmt_off` attribute directly on `curr_node`:
        if (self.hasFmtOffAttribute(curr_node)) {
            const start_byte = self.getNodeLeadingStartByte(curr_node);
            const end_byte = self.getNodeTrailingEndByte(curr_node);
            if (end_byte > start_byte and end_byte <= self.source.len) {
                self.markByteRangeConsumed(start_byte, end_byte);
                try self.doc_arena.emitVerbatimText(self.source[start_byte..end_byte]);
                index.* += 1;
                return true;
            }
        }

        // [2] Check `// corex fmt: off` … `// corex fmt: on` directives:
        const node_lead_byte = self.getNodeLeadingStartByte(curr_node);
        const node_end_byte = self.getNodeTrailingEndByte(curr_node);

        for (self.suppressed_ranges.items) |*supp| {
            if (supp.is_emitted) continue;
            if (supp.off_start <= node_end_byte and supp.on_end >= node_lead_byte) {
                if (self.isSuppressionStrictlyInsideBody(curr_node, supp.off_start, supp.on_end)) continue;
                supp.is_emitted = true;
                var max_on_end: u32 = supp.on_end;
                var last_idx = index.*;
                while (true) {
                    var has_advanced = false;
                    while (last_idx + 1 < siblings.len) {
                        const next_first_tok = self.findFirstTokenInSubtree(siblings[last_idx + 1]);
                        if (next_first_tok.isNone()) break;
                        const next_rec = self.token_buffer.getToken(next_first_tok);
                        if (next_rec.kind != .eof and next_rec.byte_offset < max_on_end) {
                            last_idx += 1;
                            has_advanced = true;
                        } else {
                            break;
                        }
                    }
                    const cur_end = @max(max_on_end, self.getNodeTrailingEndByte(siblings[last_idx]));
                    for (self.suppressed_ranges.items) |*other_supp| {
                        if (!other_supp.is_emitted and
                            other_supp.off_start <= cur_end and
                            other_supp.on_end >= node_lead_byte)
                        {
                            other_supp.is_emitted = true;
                            if (other_supp.on_end > max_on_end) {
                                max_on_end = other_supp.on_end;
                                has_advanced = true;
                            }
                        }
                    }
                    if (!has_advanced) break;
                }
                const slice_end: usize = @min(
                    self.source.len,
                    @max(@as(usize, max_on_end), @as(usize, self.getNodeTrailingEndByte(siblings[last_idx]))),
                );
                const slice_start: usize = @min(slice_end, @min(node_lead_byte, supp.off_start));
                self.markByteRangeConsumed(@intCast(slice_start), @intCast(slice_end));
                try self.doc_arena.emitVerbatimText(self.source[slice_start..slice_end]);
                index.* = last_idx + 1;
                return true;
            }
        }
        return false;
    }

    /// Returns whether `node_idx` has a direct `@fmt_off` `.attribute` child.
    fn hasFmtOffAttribute(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size <= 1) return false;
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .attribute) {
                const attr_end: usize = child_cursor + child.subtree_size;
                var tok_cursor: usize = child_cursor + 1;
                while (tok_cursor < attr_end) : (tok_cursor += 1) {
                    const leaf = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(tok_cursor)));
                    if (leaf.subtree_size == 1 and !leaf.token.isNone()) {
                        if (std.mem.eql(u8, self.getTokenLexeme(leaf.token), "fmt_off")) return true;
                    }
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Returns `true` if `node_idx` (`.fn_item`) carries `@constructor` or `@builder_item` (`SE-22`).
    fn hasPascalExemptFnAttr(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .attribute) {
                const attr_end: usize = child_cursor + child.subtree_size;
                var tok_cursor: usize = child_cursor + 1;
                while (tok_cursor < attr_end) : (tok_cursor += 1) {
                    const leaf = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(tok_cursor)));
                    if (leaf.subtree_size == 1 and !leaf.token.isNone()) {
                        const kind = self.token_buffer.getToken(leaf.token).kind;
                        if (kind == .at) continue;
                        const lex = self.getTokenLexeme(leaf.token);
                        if (std.mem.eql(u8, lex, "constructor") or std.mem.eql(u8, lex, "builder_item")) {
                            return true;
                        }
                        break;
                    }
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Pre-scans declarations in `--fix` mode to build the `old_name -> new_name` casing rename map.
    fn collectFixRenames(self: *CstFormatter, root_idx: CstNodeIndex) !void {
        const total_nodes = self.cst_arena.countNodes();
        var exempt_fn_end_idx: usize = 0;
        var extern_fn_end_idx: usize = 0;
        var extern_block_end_idx: usize = 0;
        var idx: usize = root_idx.asInt();
        while (idx < total_nodes) : (idx += 1) {
            const node_id = CstNodeIndex.fromInt(@intCast(idx));
            const node = self.cst_arena.getNode(node_id);
            switch (node.kind) {
                .extern_block_item => {
                    extern_block_end_idx = @max(
                        extern_block_end_idx,
                        idx + @max(@as(usize, 1), node.subtree_size),
                    );
                },
                .fn_item => {
                    const fn_end_idx = idx + @max(@as(usize, 1), node.subtree_size);
                    if (idx < extern_block_end_idx or self.hasDirectTokenKind(node_id, .kw_extern)) {
                        extern_fn_end_idx = @max(extern_fn_end_idx, fn_end_idx);
                    } else if (self.hasPascalExemptFnAttr(node_id)) {
                        exempt_fn_end_idx = @max(exempt_fn_end_idx, fn_end_idx);
                    }
                },
                .struct_item, .union_item, .enum_item, .trait_item, .type_alias_item => {
                    if (self.findDeclIdentifierToken(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .pascal_case);
                    }
                },
                .mod_item => {
                    if (self.findModDeclIdentifierToken(node_id)) |tok_id| {
                        if (lexer.classifyIdentifierOrKeyword(self.getTokenLexeme(tok_id)).has_case_violation) {
                            try self.registerFixRename(tok_id, .pascal_case);
                        }
                    }
                },
                .enum_variant => {
                    if (self.findFirstIdentTokenInDirectChildren(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .pascal_case);
                    }
                },
                .type_param => {
                    if (!self.hasDirectTokenKind(node_id, .kw_const)) {
                        if (self.findFirstIdentTokenInDirectChildren(node_id)) |tok_id| {
                            try self.registerFixRename(tok_id, .pascal_case);
                        }
                    } else if (self.findFirstIdentTokenInDirectChildren(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .screaming_snake_case);
                    }
                },
                .const_item => {
                    if (self.findDeclIdentifierToken(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .screaming_snake_case);
                    }
                },
                .fn_sig => {
                    if (self.findFirstIdentTokenInDirectChildren(node_id)) |tok_id| {
                        const is_extern_exempt = idx < extern_fn_end_idx;
                        const is_pascal_exempt = idx < exempt_fn_end_idx and
                            self.token_buffer.getToken(tok_id).kind == .type_ident;
                        if (!is_extern_exempt and !is_pascal_exempt) {
                            try self.registerFixRename(tok_id, .snake_case);
                        }
                    }
                },
                .struct_field, .fn_param, .closure_param, .loop_label, .at_pat => {
                    if (self.findFirstIdentTokenInDirectChildren(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .snake_case);
                    }
                },
                .walrus_cond_expr => {
                    if (self.findWalrusIdentToken(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .snake_case);
                    }
                },
                .with_resource_binding => {
                    if (self.findWithResourceIdentToken(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .snake_case);
                    }
                },
                .for_header => {
                    try self.registerForHeaderFixRenames(node_id);
                },
                .local_decl_stmt => {
                    if (self.findLocalDeclIdentToken(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .snake_case);
                    }
                },
                .use_tree => {
                    if (self.findInlineUseAliasIdentToken(node_id)) |tok_id| {
                        try self.registerFixRename(tok_id, .snake_case);
                    }
                },
                else => {},
            }
        }
    }

    /// Target casing convention for `--fix` identifier normalization.
    const TargetCase = enum {
        pascal_case,
        snake_case,
        screaming_snake_case,
    };

    /// Converts `tok_id`'s lexeme to `target_case` and records it in the role-specific rename map.
    fn registerFixRename(self: *CstFormatter, tok_id: TokenIndex, target_case: TargetCase) !void {
        if (tok_id.isNone()) return;
        const rec = self.token_buffer.getToken(tok_id);
        if (rec.flags.is_synthesized or rec.flags.has_lexer_error or !isRenamableIdentifierKind(rec.kind)) return;
        const raw_name = self.getTokenLexeme(tok_id);
        if (raw_name.len == 0 or std.mem.eql(u8, raw_name, "_") or std.mem.eql(u8, raw_name, "self") or
            std.mem.eql(u8, raw_name, "Self") or std.mem.eql(u8, raw_name, "subscript"))
        {
            return;
        }
        switch (target_case) {
            .pascal_case => {
                self.token_meta[tok_id.asInt()].decl_role = .type_decl;
                try self.declared_type_names.put(self.allocator, raw_name, {});
            },
            .screaming_snake_case => {
                self.token_meta[tok_id.asInt()].decl_role = .const_decl;
                try self.declared_const_names.put(self.allocator, raw_name, {});
            },
            .snake_case => {
                self.token_meta[tok_id.asInt()].decl_role = .value_decl;
                try self.declared_value_names.put(self.allocator, raw_name, {});
            },
        }
        const converted = switch (target_case) {
            .pascal_case => try lexer.toPascalCase(self.allocator, raw_name),
            .snake_case => try lexer.toSnakeCase(self.allocator, raw_name),
            .screaming_snake_case => try lexer.toScreamingSnakeCase(self.allocator, raw_name),
        };
        if (std.mem.eql(u8, raw_name, converted)) {
            self.allocator.free(converted);
            return;
        }
        try self.rename_allocations.append(self.allocator, converted);
        switch (target_case) {
            .pascal_case => try self.type_rename_map.put(self.allocator, raw_name, converted),
            .screaming_snake_case => try self.const_rename_map.put(self.allocator, raw_name, converted),
            .snake_case => try self.value_rename_map.put(self.allocator, raw_name, converted),
        }
    }

    /// Finds the declaration identifier token immediately following an item introducer keyword.
    fn findDeclIdentifierToken(self: *const CstFormatter, item_idx: CstNodeIndex) ?TokenIndex {
        const item = self.cst_arena.getNode(item_idx);
        const end_idx: usize = item_idx.asInt() + item.subtree_size;
        var seen_introducer = false;
        var child_cursor: usize = item_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (seen_introducer and isRenamableIdentifierKind(tok_kind)) {
                    return child.token;
                }
                switch (child.kind) {
                    .struct_introducer,
                    .union_introducer,
                    .enum_introducer,
                    .trait_introducer,
                    .type_alias_introducer,
                    .const_introducer,
                    => seen_introducer = true,
                    else => {},
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return null;
    }

    /// Finds the first identifier token among the direct leaf children of `node_idx`.
    fn findFirstIdentTokenInDirectChildren(self: *const CstFormatter, node_idx: CstNodeIndex) ?TokenIndex {
        const node = self.cst_arena.getNode(node_idx);
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (isRenamableIdentifierKind(tok_kind)) {
                    return child.token;
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return null;
    }

    /// Finds the bound identifier token inside a `local_decl_stmt` (`let [mut] ident = …`).
    fn findLocalDeclIdentToken(self: *const CstFormatter, decl_idx: CstNodeIndex) ?TokenIndex {
        const decl = self.cst_arena.getNode(decl_idx);
        const end_idx: usize = decl_idx.asInt() + decl.subtree_size;
        var child_cursor: usize = decl_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .ident_pat) {
                if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                    return child.token;
                }
                return self.findFirstIdentTokenInDirectChildren(child_id);
            }
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .colon or tok_kind == .eq) break;
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return null;
    }

    /// Finds the `<snake_alias>` identifier token inside an inline `use "<spec>" as <alias>;` `.use_tree`.
    fn findInlineUseAliasIdentToken(self: *const CstFormatter, tree_idx: CstNodeIndex) ?TokenIndex {
        const end_idx: usize = tree_idx.asInt() + self.cst_arena.getNode(tree_idx).subtree_size;
        var has_leading_string = false;
        var has_seen_as = false;
        var child_cursor: usize = tree_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (!has_leading_string) {
                    if (tok_kind != .string_lit) return null;
                    has_leading_string = true;
                } else if (tok_kind == .kw_as) {
                    has_seen_as = true;
                } else if (has_seen_as and isRenamableIdentifierKind(tok_kind)) {
                    return child.token;
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return null;
    }

    /// Finds the bound identifier token inside a `.walrus_cond_expr` (`([var] ident [: T] := expr)`).
    fn findWalrusIdentToken(self: *const CstFormatter, walrus_idx: CstNodeIndex) ?TokenIndex {
        const walrus = self.cst_arena.getNode(walrus_idx);
        const end_idx: usize = walrus_idx.asInt() + walrus.subtree_size;
        var child_cursor: usize = walrus_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (isRenamableIdentifierKind(tok_kind)) return child.token;
                if (tok_kind == .colon or tok_kind == .colon_eq) break;
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return null;
    }

    /// Finds the module identifier token immediately following contextual `"mod"` inside a `.mod_item`.
    fn findModDeclIdentifierToken(self: *const CstFormatter, mod_idx: CstNodeIndex) ?TokenIndex {
        const mod_node = self.cst_arena.getNode(mod_idx);
        const end_idx: usize = mod_idx.asInt() + mod_node.subtree_size;
        var has_seen_mod_kw = false;
        var child_cursor: usize = mod_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace) break;
                if (!has_seen_mod_kw and tok_kind == .ident and
                    std.mem.eql(u8, self.getTokenLexeme(child.token), "mod"))
                {
                    has_seen_mod_kw = true;
                } else if (has_seen_mod_kw and isRenamableIdentifierKind(tok_kind)) {
                    return child.token;
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return null;
    }

    /// Finds the bound identifier token inside a named `.with_resource_binding` (`[mut] ident [: T] := expr`).
    fn findWithResourceIdentToken(self: *const CstFormatter, bind_idx: CstNodeIndex) ?TokenIndex {
        const bind_node = self.cst_arena.getNode(bind_idx);
        const end_idx: usize = bind_idx.asInt() + bind_node.subtree_size;
        var candidate_tok: ?TokenIndex = null;
        var has_seen_walrus = false;
        var child_cursor: usize = bind_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .colon_eq) {
                    has_seen_walrus = true;
                    break;
                }
                if (candidate_tok == null and tok_kind != .colon and isRenamableIdentifierKind(tok_kind)) {
                    candidate_tok = child.token;
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return if (has_seen_walrus) candidate_tok else null;
    }

    /// Registers bound element/index identifiers inside a `.for_header` (`pat [, idx] in iter`).
    fn registerForHeaderFixRenames(self: *CstFormatter, header_idx: CstNodeIndex) !void {
        const header = self.cst_arena.getNode(header_idx);
        const end_idx: usize = header_idx.asInt() + header.subtree_size;
        var has_seen_comma = false;
        var child_cursor: usize = header_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .ident_pat) {
                const pat_tok = if (child.subtree_size == 1 and !self.shouldSkipLeaf(child))
                    child.token
                else
                    self.findFirstIdentTokenInDirectChildren(child_id) orelse .none;
                try self.registerFixRename(pat_tok, .snake_case);
            } else if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_in) break;
                if (tok_kind == .comma) {
                    has_seen_comma = true;
                } else if (has_seen_comma and isRenamableIdentifierKind(tok_kind)) {
                    try self.registerFixRename(child.token, .snake_case);
                }
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
    }

    /// Returns whether `node_idx` has a direct leaf child whose `TokenKind` equals `target_kind`.
    fn hasDirectTokenKind(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        target_kind: TokenKind,
    ) bool {
        const node = self.cst_arena.getNode(node_idx);
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                if (self.token_buffer.getToken(child.token).kind == target_kind) return true;
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Formats the root `.file_end` CST node and flushes all remaining trivia up to `.eof`.
    pub fn formatRoot(self: *CstFormatter) !void {
        if (self.cst_arena.countNodes() == 0) {
            try self.flushUnconsumedCommentsInRange(0, @intCast(self.token_meta.len), true);
            return;
        }
        const root_id = CstNodeIndex.fromInt(0);
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(root_id, &children);

        try self.formatItemSequence(children.items, true, true);

        // Emit any remaining unemitted `// corex fmt: off` ranges at the end of the file:
        for (self.suppressed_ranges.items) |*supp| {
            if (!supp.is_emitted and supp.off_start < supp.on_end and supp.on_end <= self.source.len) {
                supp.is_emitted = true;
                self.markByteRangeConsumed(supp.off_start, supp.on_end);
                if (self.doc_arena.instructions.items.len > 0) {
                    try self.doc_arena.emitHardLine();
                }
                try self.doc_arena.emitVerbatimText(self.source[supp.off_start..supp.on_end]);
            }
        }

        // Guarantee 100% of comments (including on `.eof`) are flushed:
        const eof_tok_idx: u32 = @intCast(self.token_meta.len);
        const has_tok0_leading = eof_tok_idx > 0 and
            !self.token_meta[0].is_leading_consumed and
            self.token_meta[0].has_leading_comments;
        if (has_tok0_leading or self.hasUnconsumedCommentsInTokenRange(0, eof_tok_idx, false, true)) {
            if (self.doc_arena.instructions.items.len > 0) {
                var last_idx = self.doc_arena.instructions.items.len;
                var last_op: DocOp = .nop;
                while (last_idx > 0) {
                    last_idx -= 1;
                    const cand_op = self.doc_arena.instructions.items[last_idx].op;
                    if (cand_op != .nop) {
                        last_op = cand_op;
                        break;
                    }
                }
                if (last_op != .hard_line and last_op != .blank_line and last_op != .line_suffix) {
                    if (eof_tok_idx > 0 and self.token_meta[eof_tok_idx - 1].has_leading_blank_line) {
                        try self.doc_arena.emitBlankLines(self.token_meta[eof_tok_idx - 1].leading_blank_lines);
                    } else {
                        try self.doc_arena.emitHardLine();
                    }
                }
            }
            try self.flushUnconsumedCommentsInRange(0, eof_tok_idx, true);
        }

        self.backpatchTrailingAwareParamGroupWidths();
    }

    /// Backpatches signature parameter-list `.group_begin` widths to include same-line `: Ret` and `{` / `;` / `=>`.
    fn backpatchTrailingAwareParamGroupWidths(self: *CstFormatter) void {
        const insts = self.doc_arena.instructions.items;
        var idx = self.trailing_aware_param_groups.items.len;
        while (idx > 0) {
            idx -= 1;
            const group_begin_idx: usize = self.trailing_aware_param_groups.items[idx];
            if (group_begin_idx >= insts.len) continue;
            if (insts[group_begin_idx].op != .group_begin) continue;
            if (insts[group_begin_idx].flat_width == INF_WIDTH) continue;

            const group_end_idx: usize = insts[group_begin_idx].payload;
            if (group_end_idx <= group_begin_idx or group_end_idx >= insts.len) continue;

            var suffix_width: u32 = 0;
            var scan_cursor: usize = group_end_idx + 1;
            while (scan_cursor < insts.len) {
                const cur_inst = insts[scan_cursor];
                switch (cur_inst.op) {
                    .nop, .indent, .dedent => {
                        scan_cursor += 1;
                    },
                    .text => {
                        const text_slice = self.doc_arena.getTextSlice(cur_inst);
                        suffix_width +|= @intCast(measureSourceColumns(text_slice));
                        if (std.mem.eql(u8, text_slice, "{") or
                            std.mem.eql(u8, text_slice, ";") or
                            std.mem.eql(u8, text_slice, "=>") or
                            std.mem.eql(u8, text_slice, ","))
                        {
                            break;
                        }
                        scan_cursor += 1;
                    },
                    .if_break => {
                        suffix_width +|= cur_inst.flat_width;
                        scan_cursor += 1;
                    },
                    .group_begin => {
                        const nested_end: usize = cur_inst.payload;
                        if (nested_end <= scan_cursor or nested_end >= insts.len) break;
                        // Stop before `.fn_expr_body` groups whose first break point is `.line`:
                        var inner_probe: usize = scan_cursor + 1;
                        var starts_with_breakable_line = false;
                        while (inner_probe < nested_end) : (inner_probe += 1) {
                            const probe_op = insts[inner_probe].op;
                            if (probe_op == .nop or probe_op == .indent or probe_op == .dedent) continue;
                            starts_with_breakable_line = (probe_op == .line);
                            break;
                        }
                        if (starts_with_breakable_line) break;
                        if (cur_inst.flat_width == INF_WIDTH) break;
                        suffix_width +|= cur_inst.flat_width;
                        scan_cursor = nested_end + 1;
                    },
                    .line,
                    .soft_line,
                    .hard_line,
                    .blank_line,
                    .line_suffix,
                    .verbatim_text,
                    .multiline_string,
                    .group_end,
                    => break,
                }
            }

            if (suffix_width > 0) {
                const combined_width: u16 = @intCast(@min(
                    @as(u32, INF_WIDTH - 1),
                    @as(u32, insts[group_begin_idx].flat_width) +| suffix_width,
                ));
                insts[group_begin_idx].flat_width = combined_width;
                insts[group_end_idx].flat_width = combined_width;
            }
        }
        self.trailing_aware_param_groups.clearRetainingCapacity();
    }

    /// Returns `true` when `node_idx` contains parse errors or synthesized/lexer-error tokens.
    fn hasSubtreeErrorOrSynthTokens(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const root = self.cst_arena.getNode(node_idx);
        if (root.flags.has_error) return true;
        const end_idx: usize = node_idx.asInt() + root.subtree_size;
        var cursor: usize = node_idx.asInt();
        while (cursor < end_idx) : (cursor += 1) {
            const cur = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (cur.flags.has_error or cur.flags.is_missing_or_injected) return true;
            if (cur.subtree_size == 1 and !cur.token.isNone()) {
                const rec = self.token_buffer.getToken(cur.token);
                if (rec.flags.has_lexer_error or rec.flags.is_synthesized or rec.kind == .invalid_token) {
                    return true;
                }
            }
        }
        return false;
    }

    /// Returns `true` when any unemitted `// corex fmt: off` range begins at or before `node_idx`'s end.
    fn hasUnemittedSuppressionUpToNode(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        if (self.suppressed_ranges.items.len == 0) return false;
        const node_end = self.getNodeTrailingEndByte(node_idx);
        for (self.suppressed_ranges.items) |supp| {
            if (!supp.is_emitted and supp.off_start <= node_end) return true;
        }
        return false;
    }

    /// Finds the trivia end index right after a detached banner or top-of-file `#!`/`/#` header on `tok_id`.
    fn findDetachedLeadingTriviaSplit(self: *const CstFormatter, tok_id: TokenIndex) ?u32 {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return null;
        const meta = self.token_meta[tok_id.asInt()];
        if (meta.is_leading_consumed or !meta.has_leading_comments) return null;

        const all_trivia = self.trivia_slice;
        var has_seen_comment = false;
        var newline_run: u32 = if (meta.has_split_newline) 1 else 0;
        var last_detached_split: ?u32 = null;
        var in_top_mod_header = tok_id.asInt() == 0;
        var top_mod_header_with_nl_end: ?u32 = null;
        var seen_top_mod_doc = false;

        var idx: u32 = meta.leading_start;
        while (idx < meta.leading_end) : (idx += 1) {
            const piece = all_trivia[idx];
            if (isNewlineTrivia(piece.kind)) {
                newline_run += 1;
                if (has_seen_comment and newline_run >= 2) {
                    last_detached_split = idx + 1;
                }
                if (in_top_mod_header and seen_top_mod_doc) {
                    top_mod_header_with_nl_end = idx + 1;
                }
                continue;
            }
            if (!isCommentOrShebangTrivia(piece.kind)) continue;

            if (in_top_mod_header) {
                const start: usize = piece.byte_offset;
                const end: usize = @min(self.source.len, start + piece.byte_len);
                const trimmed = if (start < end) std.mem.trimEnd(u8, self.source[start..end], " \t\r\n") else "";
                if (piece.kind == .shebang and !has_seen_comment) {
                    seen_top_mod_doc = true;
                } else if (piece.kind == .module_doc_comment and isModuleDocCommentText(trimmed) and
                    (!seen_top_mod_doc or newline_run < 2))
                {
                    seen_top_mod_doc = true;
                } else {
                    in_top_mod_header = false;
                }
            }
            has_seen_comment = true;
            newline_run = 0;
        }

        if (last_detached_split) |split_idx| return split_idx;
        return top_mod_header_with_nl_end;
    }

    /// Flushes `tok_id`'s leading trivia prefix `[leading_start .. split_end)` and updates `meta` for the remainder.
    fn flushLeadingTriviaPrefix(self: *CstFormatter, tok_id: TokenIndex, split_end: u32) !void {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return;
        const orig_end = self.token_meta[tok_id.asInt()].leading_end;
        if (split_end > orig_end) return;

        self.token_meta[tok_id.asInt()].leading_end = split_end;
        try self.emitLeadingTrivia(tok_id, true);

        var meta = &self.token_meta[tok_id.asInt()];
        meta.leading_start = split_end;
        meta.leading_end = orig_end;
        meta.has_split_newline = false;
        meta.has_leading_blank_line = false;
        meta.leading_blank_lines = 0;
        meta.has_leading_newline = false;
        meta.has_leading_comments = false;
        meta.has_doc_comment = false;
        if (split_end >= orig_end) {
            meta.is_leading_consumed = true;
            return;
        }
        meta.is_leading_consumed = false;
        var scan_idx: u32 = split_end;
        while (scan_idx < orig_end) : (scan_idx += 1) {
            const kind = self.trivia_slice[scan_idx].kind;
            if (isNewlineTrivia(kind)) {
                meta.has_leading_newline = true;
            } else if (isCommentOrShebangTrivia(kind)) {
                meta.has_leading_comments = true;
                if (kind == .doc_comment or kind == .module_doc_comment) {
                    meta.has_doc_comment = true;
                }
            }
        }
    }

    /// Appends the normalized visibility modifier of `use_id` (`""`, `"pub"`, `"pub(pkg)"`, `"pub(super)"`) to `out`.
    fn appendUseVisibilityKey(
        self: *const CstFormatter,
        use_id: CstNodeIndex,
        out: *std.ArrayList(u8),
    ) !void {
        const node = self.cst_arena.getNode(use_id);
        const end_idx: usize = use_id.asInt() + node.subtree_size;
        var cursor: usize = use_id.asInt() + 1;
        while (cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .attribute) {
                cursor += @max(@as(usize, 1), child.subtree_size);
                continue;
            }
            if (child.kind == .visibility_modifier) {
                const vis_end: usize = child_id.asInt() + child.subtree_size;
                var vis_cur: usize = if (child.subtree_size == 1) child_id.asInt() else child_id.asInt() + 1;
                while (vis_cur < vis_end) : (vis_cur += 1) {
                    const leaf = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(vis_cur)));
                    if (leaf.subtree_size == 1 and !self.shouldSkipLeaf(leaf)) {
                        try out.appendSlice(self.allocator, self.getTokenLexeme(leaf.token));
                    }
                }
                return;
            }
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                if (self.token_buffer.getToken(child.token).kind == .kw_pub) {
                    try out.appendSlice(self.allocator, "pub");
                }
                return;
            }
            break;
        }
    }

    /// Returns `true` when `use_id` carries unconsumed interior or trailing comments.
    fn hasUseInteriorOrTrailingComments(self: *const CstFormatter, use_id: CstNodeIndex) bool {
        const first_tok = self.findFirstTokenInSubtree(use_id);
        const last_tok = self.findLastTokenInSubtree(use_id);
        if (first_tok.isNone() or last_tok.isNone()) return false;
        if (self.hasUnconsumedCommentsInTokenRange(first_tok.asInt(), last_tok.asInt(), true, true)) {
            return true;
        }
        return !self.token_meta[last_tok.asInt()].is_trailing_consumed and
            self.token_meta[last_tok.asInt()].has_trailing_comments;
    }

    /// Returns `true` when `kind` is an identifier, primitive type, or `async` segment valid in `ModPath`.
    fn isUseModuleSegmentKind(kind: TokenKind) bool {
        return kind.isIdentifier() or kind == .prim_type or kind == .kw_async;
    }

    /// Returns `true` when `kind` is an identifier or `_` valid as a `use` binding or `as` target.
    fn isUseBindingTargetKind(kind: TokenKind, is_underscore_allowed: bool) bool {
        return kind.isIdentifier() or (is_underscore_allowed and kind == .underscore);
    }

    /// Classifies `mod_path` into its 4-tier `DR-30` `ADR-30B.4` header import rank (`0..3`).
    fn classifyCanonicalUseTier(self: *const CstFormatter, mod_path: []const u8, is_string_spec: bool) u8 {
        if (is_string_spec) return 1;
        if (std.mem.startsWith(u8, mod_path, "../") or std.mem.startsWith(u8, mod_path, "./")) {
            return 3;
        }
        const slash_idx = std.mem.indexOfScalar(u8, mod_path, '/') orelse mod_path.len;
        const root_seg = mod_path[0..slash_idx];
        if (std.mem.eql(u8, root_seg, "cx") or std.mem.eql(u8, root_seg, "core")) {
            return 0;
        }
        if (std.mem.eql(u8, root_seg, "pkg")) {
            return 2;
        }
        if (self.own_pkg_name) |own_pkg| {
            if (own_pkg.len > 0 and std.mem.eql(u8, root_seg, own_pkg)) {
                return 2;
            }
        }
        return 1;
    }

    /// Appends `sym` into `symbols`, deduplicating identical bindings and merging 1-level `Type.{…}` variants.
    fn mergeSymbolIntoCanonicalList(
        allocator: std.mem.Allocator,
        symbols: *std.ArrayList(CanonicalUseSymbol),
        incoming: CanonicalUseSymbol,
    ) !void {
        var sym = incoming;
        errdefer sym.deinit(allocator);

        if (sym.variants.items.len == 0) {
            const sym_alias = sym.alias orelse "";
            for (symbols.items) |existing| {
                if (existing.variants.items.len == 0 and
                    std.mem.eql(u8, existing.name, sym.name) and
                    std.mem.eql(u8, existing.alias orelse "", sym_alias))
                {
                    sym.deinit(allocator);
                    return;
                }
            }
            try symbols.append(allocator, sym);
            return;
        }

        // Deduplicate & sort incoming variants first:
        std.mem.sort(CanonicalUseVariant, sym.variants.items, {}, CanonicalUseVariant.lessThan);
        var write_v: usize = 0;
        for (sym.variants.items) |v_item| {
            if (write_v > 0 and CanonicalUseVariant.eql(sym.variants.items[write_v - 1], v_item)) {
                continue;
            }
            sym.variants.items[write_v] = v_item;
            write_v += 1;
        }
        sym.variants.shrinkRetainingCapacity(write_v);

        for (symbols.items) |*existing| {
            if (existing.variants.items.len > 0 and std.mem.eql(u8, existing.name, sym.name)) {
                for (sym.variants.items) |v_item| {
                    var has_dup = false;
                    for (existing.variants.items) |ex_v| {
                        if (CanonicalUseVariant.eql(ex_v, v_item)) {
                            has_dup = true;
                            break;
                        }
                    }
                    if (!has_dup) {
                        try existing.variants.append(allocator, v_item);
                    }
                }
                if (existing.variants.items.len > 1) {
                    existing.has_variant_braces = true;
                } else if (sym.has_variant_braces) {
                    existing.has_variant_braces = true;
                }
                std.mem.sort(CanonicalUseVariant, existing.variants.items, {}, CanonicalUseVariant.lessThan);
                sym.deinit(allocator);
                return;
            }
        }
        try symbols.append(allocator, sym);
    }

    /// Parses a single `SymbolGroupItem` (`Sym [as al]` or `Type.{VarA, VarB}`) from `toks` starting at `*pos`.
    fn parseCanonicalUseSymbolItem(
        self: *const CstFormatter,
        toks: []const TokenIndex,
        pos: *usize,
    ) !?CanonicalUseSymbol {
        if (pos.* >= toks.len) return null;
        const name_tok = toks[pos.*];
        const name_kind = self.token_buffer.getToken(name_tok).kind;
        if (!name_kind.isIdentifier()) return null;
        const name_text = self.resolveIdentifierFixText(name_tok, name_kind);
        pos.* += 1;

        var sym = CanonicalUseSymbol{ .name = name_text };
        errdefer sym.deinit(self.allocator);

        if (pos.* < toks.len and self.token_buffer.getToken(toks[pos.*]).kind == .dot) {
            if (name_kind != .type_ident) {
                sym.deinit(self.allocator);
                return null;
            }
            pos.* += 1;
            if (pos.* >= toks.len) {
                sym.deinit(self.allocator);
                return null;
            }
            if (self.token_buffer.getToken(toks[pos.*]).kind == .lbrace) {
                sym.has_variant_braces = true;
                pos.* += 1;
                var var_trailing_comma = false;
                while (pos.* < toks.len and self.token_buffer.getToken(toks[pos.*]).kind != .rbrace) {
                    var_trailing_comma = false;
                    if (self.token_buffer.getToken(toks[pos.*]).kind == .dot) {
                        pos.* += 1;
                        if (pos.* >= toks.len) {
                            sym.deinit(self.allocator);
                            return null;
                        }
                    }
                    const v_tok = toks[pos.*];
                    const v_kind = self.token_buffer.getToken(v_tok).kind;
                    if (v_kind != .type_ident and v_kind != .const_ident) {
                        sym.deinit(self.allocator);
                        return null;
                    }
                    const v_name = self.resolveIdentifierFixText(v_tok, v_kind);
                    pos.* += 1;

                    var v_alias: ?[]const u8 = null;
                    if (pos.* < toks.len and self.token_buffer.getToken(toks[pos.*]).kind == .kw_as) {
                        pos.* += 1;
                        if (pos.* >= toks.len) {
                            sym.deinit(self.allocator);
                            return null;
                        }
                        const va_tok = toks[pos.*];
                        const va_kind = self.token_buffer.getToken(va_tok).kind;
                        if (!isUseBindingTargetKind(va_kind, false)) {
                            sym.deinit(self.allocator);
                            return null;
                        }
                        v_alias = self.resolveIdentifierFixText(va_tok, va_kind);
                        pos.* += 1;
                    }
                    try sym.variants.append(self.allocator, .{
                        .name = v_name,
                        .alias = v_alias,
                    });
                    if (pos.* < toks.len and self.token_buffer.getToken(toks[pos.*]).kind == .comma) {
                        var_trailing_comma = true;
                        pos.* += 1;
                    } else {
                        break;
                    }
                }
                if (pos.* >= toks.len or self.token_buffer.getToken(toks[pos.*]).kind != .rbrace or
                    sym.variants.items.len == 0)
                {
                    sym.deinit(self.allocator);
                    return null;
                }
                pos.* += 1;
                sym.has_variant_trailing_comma = var_trailing_comma;
                return sym;
            }

            // Unbraced 1-variant `Type.Var [as Alias]`:
            if (self.token_buffer.getToken(toks[pos.*]).kind == .dot) {
                pos.* += 1;
                if (pos.* >= toks.len) {
                    sym.deinit(self.allocator);
                    return null;
                }
            }
            const v_tok = toks[pos.*];
            const v_kind = self.token_buffer.getToken(v_tok).kind;
            if (v_kind != .type_ident and v_kind != .const_ident) {
                sym.deinit(self.allocator);
                return null;
            }
            const v_name = self.resolveIdentifierFixText(v_tok, v_kind);
            pos.* += 1;
            var v_alias: ?[]const u8 = null;
            if (pos.* < toks.len and self.token_buffer.getToken(toks[pos.*]).kind == .kw_as) {
                pos.* += 1;
                if (pos.* >= toks.len) {
                    sym.deinit(self.allocator);
                    return null;
                }
                const va_tok = toks[pos.*];
                const va_kind = self.token_buffer.getToken(va_tok).kind;
                if (!isUseBindingTargetKind(va_kind, false)) {
                    sym.deinit(self.allocator);
                    return null;
                }
                v_alias = self.resolveIdentifierFixText(va_tok, va_kind);
                pos.* += 1;
            }
            try sym.variants.append(self.allocator, .{
                .name = v_name,
                .alias = v_alias,
            });
            return sym;
        }

        if (pos.* < toks.len and self.token_buffer.getToken(toks[pos.*]).kind == .kw_as) {
            pos.* += 1;
            if (pos.* >= toks.len) {
                sym.deinit(self.allocator);
                return null;
            }
            const al_tok = toks[pos.*];
            const al_kind = self.token_buffer.getToken(al_tok).kind;
            if (!isUseBindingTargetKind(al_kind, true)) {
                sym.deinit(self.allocator);
                return null;
            }
            sym.alias = if (al_kind == .underscore) "_" else self.resolveIdentifierFixText(al_tok, al_kind);
            pos.* += 1;
        }
        return sym;
    }

    /// Returns `true` when `tok_id` has attached leading comments remaining after any detached header split.
    fn hasAttachedLeadingCommentsAfterDetachedSplit(self: *const CstFormatter, tok_id: TokenIndex) bool {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return false;
        const meta = self.token_meta[tok_id.asInt()];
        if (meta.is_leading_consumed or !meta.has_leading_comments) return false;
        const start_idx: u32 = self.findDetachedLeadingTriviaSplit(tok_id) orelse meta.leading_start;
        var idx: u32 = start_idx;
        while (idx < meta.leading_end) : (idx += 1) {
            if (isCommentOrShebangTrivia(self.trivia_slice[idx].kind)) return true;
        }
        return false;
    }

    /// Classifies a normalized visibility text slice into `DR-33` 4-tier rank (`0` = private, `1` = `pub(super)`, `2` = `pub(pkg)`, `3` = `pub`).
    fn classifyUseVisibilityRank(vis_text: []const u8) u8 {
        if (vis_text.len == 0) return 0;
        if (std.mem.eql(u8, vis_text, "pub(super)")) return 1;
        if (std.mem.eql(u8, vis_text, "pub(pkg)")) return 2;
        if (std.mem.eql(u8, vis_text, "pub")) return 3;
        return 4;
    }

    /// Renders leading `.attribute` children of a comment-free `.use_item` into canonical stacked text without mutating `self.token_meta`.
    fn renderUseCanonicalAttributesAlloc(
        self: *CstFormatter,
        attr_children: []const CstNodeIndex,
    ) ![]u8 {
        if (attr_children.len == 0) return &.{};

        const first_tok = self.findFirstTokenInSubtree(attr_children[0]);
        const last_tok = self.findLastTokenInSubtree(attr_children[attr_children.len - 1]);
        if (first_tok.isNone() or last_tok.isNone() or first_tok.asInt() > last_tok.asInt()) return &.{};

        const save_lo: usize = first_tok.asInt();
        const save_hi: usize = @min(@as(usize, last_tok.asInt()) + 1, self.token_meta.len);
        const saved_meta = try self.allocator.dupe(TokenTriviaMeta, self.token_meta[save_lo..save_hi]);
        defer {
            @memcpy(self.token_meta[save_lo..save_hi], saved_meta);
            self.allocator.free(saved_meta);
        }

        // Prevent detached file-top `/#` trivia on `first_tok` from rendering into `scratch_doc`:
        for (self.token_meta[save_lo..save_hi]) |*meta_slot| {
            meta_slot.is_leading_consumed = true;
            meta_slot.is_trailing_consumed = true;
        }

        var scratch_doc = DocArena.init(self.allocator);
        defer scratch_doc.deinit();
        const prev_doc_ptr = self.doc_arena;
        self.doc_arena = &scratch_doc;
        defer self.doc_arena = prev_doc_ptr;

        try self.emitSortedAttrRun(attr_children, .auto_fit);

        var renderer = DocRenderer.init(self.allocator, self.max_line_width);
        defer renderer.deinit();
        const rendered = try renderer.render(&scratch_doc);
        defer self.allocator.free(rendered);

        const trimmed = std.mem.trimEnd(u8, rendered, " \t\r\n");
        if (trimmed.len == 0) return &.{};
        return try self.allocator.dupe(u8, trimmed);
    }

    /// Parses a comment-free `.use_item` CST subtree into a `CanonicalMergedUse` (`DR-33` §3.1), or `null`.
    fn parseCanonicalUseItem(
        self: *CstFormatter,
        use_id: CstNodeIndex,
        orig_order: usize,
    ) !?CanonicalMergedUse {
        if (self.hasSubtreeErrorOrSynthTokens(use_id) or
            self.hasUnemittedSuppressionUpToNode(use_id) or
            !self.hasDirectTokenKind(use_id, .semi) or
            self.hasUseInteriorOrTrailingComments(use_id))
        {
            return null;
        }

        var attr_children: std.ArrayList(CstNodeIndex) = .empty;
        defer attr_children.deinit(self.allocator);
        {
            var direct_children: std.ArrayList(CstNodeIndex) = .empty;
            defer direct_children.deinit(self.allocator);
            try self.collectDirectChildren(use_id, &direct_children);
            for (direct_children.items) |ch_id| {
                const ch_node = self.cst_arena.getNode(ch_id);
                if (ch_node.kind == .attribute) {
                    if (attr_children.items.len > 0) {
                        const attr_first = self.findFirstTokenInSubtree(ch_id);
                        if (!attr_first.isNone() and self.hasUnconsumedLeadingComments(attr_first)) {
                            return null;
                        }
                    }
                    if (self.hasAttrInteriorOrTrailingComments(ch_id)) return null;
                    try attr_children.append(self.allocator, ch_id);
                } else {
                    const post_attr_tok = self.findFirstTokenInSubtree(ch_id);
                    if (attr_children.items.len > 0 and !post_attr_tok.isNone() and
                        self.hasUnconsumedLeadingComments(post_attr_tok))
                    {
                        return null;
                    }
                    break;
                }
            }
        }

        var vis_buf: std.ArrayList(u8) = .empty;
        errdefer vis_buf.deinit(self.allocator);
        try self.appendUseVisibilityKey(use_id, &vis_buf);

        // Collect all real leaf tokens inside `use_id` strictly after `kw_use` and before `.semi`:
        var body_toks: std.ArrayList(TokenIndex) = .empty;
        defer body_toks.deinit(self.allocator);

        const root = self.cst_arena.getNode(use_id);
        const end_idx: usize = use_id.asInt() + root.subtree_size;
        var seen_kw_use = false;
        var cursor: usize = use_id.asInt() + 1;
        while (cursor < end_idx) : (cursor += 1) {
            const cur = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (cur.subtree_size == 1 and !self.shouldSkipLeaf(cur)) {
                const tok_rec = self.token_buffer.getToken(cur.token);
                if (tok_rec.flags.is_synthesized) continue;
                if (!seen_kw_use) {
                    if (cur.kind == .use_introducer or tok_rec.kind == .kw_use) {
                        seen_kw_use = true;
                    }
                    continue;
                }
                if (tok_rec.kind == .semi) break;
                try body_toks.append(self.allocator, cur.token);
            }
        }
        if (!seen_kw_use or body_toks.items.len == 0) {
            vis_buf.deinit(self.allocator);
            return null;
        }

        const toks = body_toks.items;
        var pos: usize = 0;
        var mod_buf: std.ArrayList(u8) = .empty;
        errdefer mod_buf.deinit(self.allocator);
        var is_string_spec = false;

        const first_kind = self.token_buffer.getToken(toks[0]).kind;
        if (first_kind == .string_lit or first_kind == .byte_string_lit) {
            is_string_spec = true;
            try mod_buf.appendSlice(self.allocator, self.getTokenLexeme(toks[0]));
            pos = 1;
        } else {
            if (first_kind == .dot) {
                if (toks.len < 3 or self.token_buffer.getToken(toks[1]).kind != .slash) {
                    mod_buf.deinit(self.allocator);
                    vis_buf.deinit(self.allocator);
                    return null;
                }
                try mod_buf.appendSlice(self.allocator, "./");
                pos = 2;
            } else if (first_kind == .dotdot) {
                while (pos + 1 < toks.len and
                    self.token_buffer.getToken(toks[pos]).kind == .dotdot and
                    self.token_buffer.getToken(toks[pos + 1]).kind == .slash)
                {
                    try mod_buf.appendSlice(self.allocator, "../");
                    pos += 2;
                }
                if (pos == 0) {
                    mod_buf.deinit(self.allocator);
                    vis_buf.deinit(self.allocator);
                    return null;
                }
            }

            if (pos >= toks.len) {
                mod_buf.deinit(self.allocator);
                vis_buf.deinit(self.allocator);
                return null;
            }
            const seg0_kind = self.token_buffer.getToken(toks[pos]).kind;
            if (!isUseModuleSegmentKind(seg0_kind)) {
                mod_buf.deinit(self.allocator);
                vis_buf.deinit(self.allocator);
                return null;
            }
            try mod_buf.appendSlice(self.allocator, self.resolveIdentifierFixText(toks[pos], seg0_kind));
            pos += 1;

            while (pos + 1 < toks.len and self.token_buffer.getToken(toks[pos]).kind == .slash) {
                const next_kind = self.token_buffer.getToken(toks[pos + 1]).kind;
                if (!isUseModuleSegmentKind(next_kind)) {
                    mod_buf.deinit(self.allocator);
                    vis_buf.deinit(self.allocator);
                    return null;
                }
                try mod_buf.append(self.allocator, '/');
                try mod_buf.appendSlice(self.allocator, self.resolveIdentifierFixText(toks[pos + 1], next_kind));
                pos += 2;
            }
        }

        const leaf_name = extractBindableLeafModuleName(mod_buf.items, is_string_spec);
        var has_as_clause = false;
        var has_discard_mod = false;
        var binds_default_mod = false;
        var non_identity_alias: ?[]const u8 = null;

        if (pos < toks.len and self.token_buffer.getToken(toks[pos]).kind == .kw_as) {
            has_as_clause = true;
            pos += 1;
            if (pos >= toks.len) {
                mod_buf.deinit(self.allocator);
                vis_buf.deinit(self.allocator);
                return null;
            }
            const al_tok = toks[pos];
            const al_kind = self.token_buffer.getToken(al_tok).kind;
            pos += 1;
            if (al_kind == .underscore) {
                if (pos != toks.len) {
                    mod_buf.deinit(self.allocator);
                    vis_buf.deinit(self.allocator);
                    return null;
                }
                has_discard_mod = true;
            } else {
                const al_text = self.resolveIdentifierFixText(al_tok, al_kind);
                const is_valid_self_mod_alias = !is_string_spec and
                    isUseModuleSegmentKind(al_kind) and
                    leaf_name.len > 0 and
                    std.mem.eql(u8, al_text, leaf_name);
                if (!isUseBindingTargetKind(al_kind, false) and !is_valid_self_mod_alias) {
                    mod_buf.deinit(self.allocator);
                    vis_buf.deinit(self.allocator);
                    return null;
                }
                if (leaf_name.len > 0 and std.mem.eql(u8, al_text, leaf_name)) {
                    binds_default_mod = true;
                } else {
                    non_identity_alias = al_text;
                }
            }
        }

        const vis_text: []u8 = try vis_buf.toOwnedSlice(self.allocator);
        errdefer if (vis_text.len > 0) self.allocator.free(vis_text);

        const mod_path = try mod_buf.toOwnedSlice(self.allocator);
        var result = CanonicalMergedUse{
            .vis_rank = classifyUseVisibilityRank(vis_text),
            .vis_text = vis_text,
            .tier = self.classifyCanonicalUseTier(mod_path, is_string_spec),
            .mod_path = mod_path,
            .is_string_spec = is_string_spec,
            .binds_default_mod = binds_default_mod or (pos == toks.len and !has_as_clause),
            .has_discard_mod = has_discard_mod,
            .orig_order = orig_order,
        };
        errdefer result.deinit(self.allocator);

        if (non_identity_alias) |al_slice| {
            try result.explicit_mod_aliases.append(self.allocator, al_slice);
        }

        if (pos < toks.len) {
            const next_tok_kind = self.token_buffer.getToken(toks[pos]).kind;
            if (next_tok_kind == .amp) {
                if (has_discard_mod) {
                    result.deinit(self.allocator);
                    return null;
                }
                if (!has_as_clause) {
                    if (leaf_name.len == 0) {
                        result.deinit(self.allocator);
                        return null;
                    }
                    result.binds_default_mod = true;
                }
                pos += 1;
                if (pos >= toks.len or self.token_buffer.getToken(toks[pos]).kind != .dot) {
                    result.deinit(self.allocator);
                    return null;
                }
                pos += 1;
            } else if (next_tok_kind == .dot) {
                if (has_as_clause) {
                    result.deinit(self.allocator);
                    return null;
                }
                pos += 1;
            } else {
                result.deinit(self.allocator);
                return null;
            }

            if (pos >= toks.len) {
                result.deinit(self.allocator);
                return null;
            }

            if (self.token_buffer.getToken(toks[pos]).kind == .lbrace) {
                pos += 1;
                var has_trailing_comma = false;
                while (pos < toks.len and self.token_buffer.getToken(toks[pos]).kind != .rbrace) {
                    has_trailing_comma = false;
                    const sym_item = (try self.parseCanonicalUseSymbolItem(toks, &pos)) orelse {
                        result.deinit(self.allocator);
                        return null;
                    };
                    try mergeSymbolIntoCanonicalList(self.allocator, &result.symbols, sym_item);
                    if (pos < toks.len and self.token_buffer.getToken(toks[pos]).kind == .comma) {
                        has_trailing_comma = true;
                        pos += 1;
                    } else {
                        break;
                    }
                }
                if (pos >= toks.len or self.token_buffer.getToken(toks[pos]).kind != .rbrace or
                    pos + 1 != toks.len or result.symbols.items.len == 0)
                {
                    result.deinit(self.allocator);
                    return null;
                }
                result.has_trailing_comma = has_trailing_comma;
            } else {
                const sym_item = (try self.parseCanonicalUseSymbolItem(toks, &pos)) orelse {
                    result.deinit(self.allocator);
                    return null;
                };
                if (pos != toks.len) {
                    var cleanup = sym_item;
                    cleanup.deinit(self.allocator);
                    result.deinit(self.allocator);
                    return null;
                }
                try mergeSymbolIntoCanonicalList(self.allocator, &result.symbols, sym_item);
            }

            std.mem.sort(CanonicalUseSymbol, result.symbols.items, {}, CanonicalUseSymbol.lessThan);
        }

        if (result.binds_default_mod or result.explicit_mod_aliases.items.len > 0 or result.symbols.items.len > 0) {
            result.has_discard_mod = false;
        }

        if (attr_children.items.len > 0) {
            result.attrs_text = try self.renderUseCanonicalAttributesAlloc(attr_children.items);
        }
        return result;
    }

    /// Extracts the trailing identifier segment of `mod_path`, or `""` when non-bindable (`"…"`, `pkg`, `async`, `_`).
    fn extractBindableLeafModuleName(mod_path: []const u8, is_string_spec: bool) []const u8 {
        if (is_string_spec or mod_path.len == 0 or std.mem.eql(u8, mod_path, "pkg")) return "";
        const leaf = if (std.mem.lastIndexOfScalar(u8, mod_path, '/')) |slash_i|
            mod_path[slash_i + 1 ..]
        else
            mod_path;
        if (leaf.len == 0 or std.mem.eql(u8, leaf, "async") or std.mem.eql(u8, leaf, "_")) return "";
        return leaf;
    }

    /// Merges `incoming` into `existing_list` by exact `(vis, attrs_text, mod_path)` while preserving all aliases (`DR-33` §3.1 Step 3).
    fn appendOrMergeCanonicalUse(
        allocator: std.mem.Allocator,
        existing_list: *std.ArrayList(CanonicalMergedUse),
        incoming: CanonicalMergedUse,
    ) !void {
        var src = incoming;
        errdefer src.deinit(allocator);

        for (existing_list.items) |*dst| {
            if (dst.vis_rank != src.vis_rank or
                !std.mem.eql(u8, dst.vis_text, src.vis_text) or
                !std.mem.eql(u8, dst.attrs_text, src.attrs_text) or
                !std.mem.eql(u8, dst.mod_path, src.mod_path))
            {
                continue;
            }

            // Guard `ISS-007`: bare `use cx/async;` (`leaf_name == ""`) must not merge into `use cx/async & .spawn;` (`E0252`):
            const leaf_name = extractBindableLeafModuleName(dst.mod_path, dst.is_string_spec);
            if (leaf_name.len == 0 and !dst.is_string_spec) {
                const would_bind_default = dst.binds_default_mod or src.binds_default_mod;
                const would_have_syms = dst.symbols.items.len > 0 or src.symbols.items.len > 0;
                const would_lack_alias = dst.explicit_mod_aliases.items.len == 0 and src.explicit_mod_aliases.items.len == 0;
                if (would_bind_default and would_have_syms and would_lack_alias) {
                    continue;
                }
            }

            if (src.binds_default_mod) dst.binds_default_mod = true;
            if (src.has_discard_mod) dst.has_discard_mod = true;

            for (src.explicit_mod_aliases.items) |src_alias| {
                var already_present = false;
                for (dst.explicit_mod_aliases.items) |dst_alias| {
                    if (std.mem.eql(u8, dst_alias, src_alias)) {
                        already_present = true;
                        break;
                    }
                }
                if (!already_present) {
                    try dst.explicit_mod_aliases.append(allocator, src_alias);
                }
            }
            if (dst.explicit_mod_aliases.items.len > 1) {
                std.mem.sort([]const u8, dst.explicit_mod_aliases.items, {}, struct {
                    /// Orders explicit module alias slices in ascending ASCII byte order.
                    fn lessThan(_: void, lhs: []const u8, rhs: []const u8) bool {
                        return std.mem.order(u8, lhs, rhs) == .lt;
                    }
                }.lessThan);
            }

            for (src.symbols.items) |sym_item| {
                try mergeSymbolIntoCanonicalList(allocator, &dst.symbols, sym_item);
            }
            src.symbols.clearRetainingCapacity();
            std.mem.sort(CanonicalUseSymbol, dst.symbols.items, {}, CanonicalUseSymbol.lessThan);

            if (dst.binds_default_mod or dst.explicit_mod_aliases.items.len > 0 or dst.symbols.items.len > 0) {
                dst.has_discard_mod = false;
            }
            dst.source_count += src.source_count;
            dst.has_trailing_comma = false;
            src.deinit(allocator);
            return;
        }

        try existing_list.append(allocator, src);
    }

    /// Marks all tokens and trivia inside `node_idx`'s subtree as emitted after canonical synthesis.
    fn markSubtreeTokensConsumed(self: *CstFormatter, node_idx: CstNodeIndex) void {
        const root = self.cst_arena.getNode(node_idx);
        const end_idx: usize = node_idx.asInt() + root.subtree_size;
        var cursor: usize = node_idx.asInt();
        while (cursor < end_idx) : (cursor += 1) {
            const cur = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (cur.subtree_size == 1 and !cur.token.isNone() and cur.token.asInt() < self.token_meta.len) {
                self.token_meta[cur.token.asInt()].is_token_emitted = true;
                self.token_meta[cur.token.asInt()].is_leading_consumed = true;
                self.token_meta[cur.token.asInt()].is_trailing_consumed = true;
            }
        }
    }

    /// Emits a single `CanonicalUseSymbol` (`Sym [as al]`, `Type.Var`, or `>= 2`-variant `Type.{VarA, VarB}`) into `self.doc_arena`.
    fn emitCanonicalUseSymbol(self: *CstFormatter, sym: CanonicalUseSymbol) !void {
        try self.doc_arena.emitText(sym.name);
        if (sym.variants.items.len == 0) {
            if (sym.alias) |al| {
                try self.doc_arena.emitText(" as ");
                try self.doc_arena.emitText(al);
            }
            return;
        }
        try self.doc_arena.emitText(".");
        if (sym.variants.items.len == 1) {
            const only_v = sym.variants.items[0];
            try self.doc_arena.emitText(only_v.name);
            if (only_v.alias) |va| {
                try self.doc_arena.emitText(" as ");
                try self.doc_arena.emitText(va);
            }
            return;
        }

        try self.doc_arena.emitText("{");
        const mode: GroupMode = if (sym.has_variant_trailing_comma and sym.variants.items.len > 1)
            .force_break
        else
            .auto_fit;
        _ = try self.doc_arena.beginGroup(mode);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);
        for (sym.variants.items, 0..) |v_item, v_i| {
            try self.doc_arena.emitText(v_item.name);
            if (v_item.alias) |va| {
                try self.doc_arena.emitText(" as ");
                try self.doc_arena.emitText(va);
            }
            if (v_i + 1 < sym.variants.items.len) {
                try self.doc_arena.emitText(",");
                try self.doc_arena.emitLine();
            } else {
                try self.doc_arena.emitIfBreak(",", "");
            }
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.endGroup();
        try self.doc_arena.emitText("}");
    }

    /// Emits one canonical `use` statement line under `ADR-33A` (`& .`) and `ADR-33B` (`{…}` iff `arity >= 2`, `<= 100`-col wrapping).
    fn emitSingleCanonicalUseLine(
        self: *CstFormatter,
        entry: CanonicalMergedUse,
        bind_mod: bool,
        mod_alias: ?[]const u8,
        symbols: []const CanonicalUseSymbol,
        allow_steerable_break: bool,
    ) !void {
        if (entry.attrs_text.len > 0) {
            var line_it = std.mem.splitScalar(u8, entry.attrs_text, '\n');
            var attr_line_idx: usize = 0;
            while (line_it.next()) |attr_line| {
                if (attr_line_idx > 0) try self.doc_arena.emitHardLine();
                try self.doc_arena.emitText(attr_line);
                attr_line_idx += 1;
            }
            try self.doc_arena.emitHardLine();
        }
        var head_cols: usize = @as(usize, self.container_depth) * @as(usize, INDENT_SPACES);
        if (entry.vis_text.len > 0) {
            try self.doc_arena.emitText(entry.vis_text);
            try self.doc_arena.emitText(" ");
            head_cols += measureSourceColumns(entry.vis_text) + 1;
        }
        try self.doc_arena.emitText("use ");
        try self.doc_arena.emitText(entry.mod_path);
        head_cols += 4 + measureSourceColumns(entry.mod_path);
        if (bind_mod) {
            if (mod_alias) |mod_al| {
                try self.doc_arena.emitText(" as ");
                try self.doc_arena.emitText(mod_al);
                head_cols += 4 + measureSourceColumns(mod_al);
            }
        }

        // Case 1: Module-only import (`0` symbols) -> `use ./fs;` or `use ./fs as vfs;`
        if (symbols.len == 0) {
            try self.doc_arena.emitText(";");
            return;
        }

        // Case 2: Exactly 1 symbol item -> NEVER wrapped in outer `{…}` braces (`0` exceptions):
        if (symbols.len == 1) {
            const sym0 = symbols[0];
            if (sym0.variants.items.len >= 2) {
                // `>= 2` enum variants (`use cx/http.StatusCode.{…};`): break before `& .` at `+4` spaces first
                // when `head + " & ." + TypeName + ".{"` exceeds `max_line_width`:
                if (bind_mod and
                    head_cols + 6 + measureSourceColumns(sym0.name) > @as(usize, self.max_line_width))
                {
                    try self.doc_arena.beginIndent(INDENT_SPACES);
                    try self.doc_arena.emitHardLine();
                    try self.doc_arena.emitText("& .");
                    try self.emitCanonicalUseSymbol(sym0);
                    try self.doc_arena.emitText(";");
                    try self.doc_arena.endIndent(INDENT_SPACES);
                    return;
                }
                try self.doc_arena.emitText(if (bind_mod) " & ." else ".");
                try self.emitCanonicalUseSymbol(sym0);
                try self.doc_arena.emitText(";");
                return;
            }
            if (bind_mod) {
                // Dual 1-symbol import: flat `" & .Sym;"` if `<= 100` cols, or `"\n    & .Sym;"` at `+4` spaces (`0` braces) if `> 100` cols:
                _ = try self.doc_arena.beginGroup(.auto_fit);
                try self.doc_arena.beginIndent(INDENT_SPACES);
                try self.doc_arena.emitLine();
                try self.doc_arena.emitText("& .");
                try self.emitCanonicalUseSymbol(sym0);
                try self.doc_arena.emitText(";");
                try self.doc_arena.endIndent(INDENT_SPACES);
                try self.doc_arena.endGroup();
                return;
            }
            try self.doc_arena.emitText(".");
            try self.emitCanonicalUseSymbol(sym0);
            try self.doc_arena.emitText(";");
            return;
        }

        // Case 3: `symbols.len >= 2` -> outer `{…}` group (flat if `<= 100` cols, else `+4`-space multi-line):
        const break_before_outer_amp = bind_mod and head_cols + 5 > @as(usize, self.max_line_width);
        if (break_before_outer_amp) {
            try self.doc_arena.beginIndent(INDENT_SPACES);
            try self.doc_arena.emitHardLine();
            try self.doc_arena.emitText("& .{");
        } else {
            try self.doc_arena.emitText(if (bind_mod) " & .{" else ".{");
        }
        const group_mode: GroupMode = if (allow_steerable_break and
            entry.source_count == 1 and
            entry.has_trailing_comma)
            .force_break
        else
            .auto_fit;
        _ = try self.doc_arena.beginGroup(group_mode);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);

        for (symbols, 0..) |sym, sym_i| {
            try self.emitCanonicalUseSymbol(sym);
            if (sym_i + 1 < symbols.len) {
                try self.doc_arena.emitText(",");
                try self.doc_arena.emitLine();
            } else {
                try self.doc_arena.emitIfBreak(",", "");
            }
        }

        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.endGroup();
        try self.doc_arena.emitText("};");
        if (break_before_outer_amp) {
            try self.doc_arena.endIndent(INDENT_SPACES);
        }
    }

    /// Emits all canonical `use` lines for `entry`, preserving every distinct module alias (`0` alias loss, `DR-33` §3.1 Step 3).
    fn emitCanonicalMergedUse(
        self: *CstFormatter,
        entry: CanonicalMergedUse,
    ) !void {
        const syms = entry.symbols.items;
        const aliases = entry.explicit_mod_aliases.items;

        if (!entry.binds_default_mod and aliases.len == 0) {
            if (syms.len > 0) {
                try self.emitSingleCanonicalUseLine(entry, false, null, syms, true);
            } else if (entry.has_discard_mod) {
                try self.emitSingleCanonicalUseLine(entry, true, "_", &.{}, false);
            }
            return;
        }

        if (entry.binds_default_mod) {
            try self.emitSingleCanonicalUseLine(entry, true, null, syms, true);
            for (aliases) |extra_alias| {
                if (entry.attrs_text.len > 0) {
                    try self.doc_arena.emitBlankLine();
                } else {
                    try self.doc_arena.emitHardLine();
                }
                try self.emitSingleCanonicalUseLine(entry, true, extra_alias, &.{}, false);
            }
            return;
        }

        try self.emitSingleCanonicalUseLine(entry, true, aliases[0], syms, true);
        for (aliases[1..]) |extra_alias| {
            if (entry.attrs_text.len > 0) {
                try self.doc_arena.emitBlankLine();
            } else {
                try self.doc_arena.emitHardLine();
            }
            try self.emitSingleCanonicalUseLine(entry, true, extra_alias, &.{}, false);
        }
    }

    /// Returns `true` when `node_idx` has at least one direct `.attribute` CST child.
    fn hasDirectAttributeChild(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size <= 1) return false;
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.kind == .attribute) return true;
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Returns `true` when `.use_item` `node_idx` carries an explicit visibility modifier (`pub`, `pub(pkg)`, `pub(super)`).
    fn hasPublicUseVisibility(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size <= 1) return false;
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.kind == .visibility_modifier) return true;
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tk = self.token_buffer.getToken(child.token).kind;
                if (tk == .kw_pub) return true;
                if (tk == .kw_use) return false;
            }
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Returns `true` when `(prev_id, child_id)` may group with `0` blank lines (including `/|` docstrings).
    fn isCompactGroupableItemPair(
        self: *const CstFormatter,
        prev_id: CstNodeIndex,
        child_id: CstNodeIndex,
        is_module_scope: bool,
    ) bool {
        const prev_kind = self.cst_arena.getNode(prev_id).kind;
        const curr_kind = self.cst_arena.getNode(child_id).kind;
        if (prev_kind == .use_item and curr_kind == .use_item) {
            return !self.hasDirectAttributeChild(prev_id) and
                !self.hasDirectAttributeChild(child_id) and
                self.hasPublicUseVisibility(prev_id) == self.hasPublicUseVisibility(child_id) and
                !self.hasUnconsumedLeadingComments(self.findFirstTokenInSubtree(child_id));
        }
        if (prev_kind == .compile_assert_item and curr_kind == .compile_assert_item) {
            return !self.hasDirectAttributeChild(prev_id) and
                !self.hasDirectAttributeChild(child_id) and
                !self.hasUnconsumedLeadingComments(self.findFirstTokenInSubtree(child_id));
        }
        if (self.isNodeMultilineInSource(prev_id) or self.isNodeMultilineInSource(child_id)) {
            return false;
        }
        if ((prev_kind == .const_item and curr_kind == .const_item) or
            (prev_kind == .type_alias_item and curr_kind == .type_alias_item) or
            (prev_kind == .extern_static_item and curr_kind == .extern_static_item))
        {
            return true;
        }
        if (!is_module_scope and
            self.isCompactTraitSignatureItem(prev_id) and
            self.isCompactTraitSignatureItem(child_id))
        {
            return true;
        }
        return false;
    }

    /// Emits the canonical inter-item separator (`0..=2` at root, `0..=1` inside `{ … }`) before `child_id`.
    fn emitInterItemSeparator(
        self: *CstFormatter,
        prev_id: CstNodeIndex,
        child_id: CstNodeIndex,
        is_module_scope: bool,
        is_root_scope: bool,
    ) !void {
        if (self.cst_arena.getNode(prev_id).kind == .file_cfg_directive) {
            try self.doc_arena.emitBlankLine();
            return;
        }
        const max_blanks: u8 = if (is_root_scope) 2 else 1;
        const user_blanks: u8 = @min(self.getNodeLeadingBlankLines(child_id), max_blanks);
        if (self.isCompactGroupableItemPair(prev_id, child_id, is_module_scope)) {
            try self.doc_arena.emitBlankLines(user_blanks);
        } else {
            try self.doc_arena.emitBlankLines(@max(@as(u8, 1), user_blanks));
        }
    }

    /// Formats a sequence of top-level or member items (`DR-14` §1.4 & `DR-30` `ADR-30B.4` 4-tier `use` rules).
    fn formatItemSequence(
        self: *CstFormatter,
        items: []const CstNodeIndex,
        is_module_scope: bool,
        is_root_scope: bool,
    ) anyerror!void {
        if (!is_root_scope) self.container_depth += 1;
        defer if (!is_root_scope) {
            self.container_depth -= 1;
        };

        var prev_item_idx: ?CstNodeIndex = null;
        var i: usize = 0;
        while (i < items.len) {
            const child_id = items[i];
            const child = self.cst_arena.getNode(child_id);

            // Strip standalone `.empty_stmt` or bare `.semi` leaves while preserving their comments:
            if (child.kind == .empty_stmt or
                (child.subtree_size == 1 and !child.token.isNone() and
                    self.token_buffer.getToken(child.token).kind == .semi))
            {
                try self.flushNodeComments(child_id);
                i += 1;
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const rec = self.token_buffer.getToken(child.token);
                if (rec.kind == .eof or (rec.kind == .invalid_token and rec.flags.is_synthesized)) {
                    if (rec.kind != .eof) {
                        try self.flushNodeComments(child_id);
                    }
                    i += 1;
                    continue;
                }
            }

            // Auto-group, merge, deduplicate & sort contiguous comment-free `.use_item` runs via `DR-33` §3.1
            // Steps 1–5 (private imports above re-exports, 4-tier sort, `@cfg` predicate bucketing, `0` dropped comments):
            if (child.kind == .use_item and self.range_target == null and
                !self.hasUnemittedSuppressionUpToNode(child_id) and
                !self.hasAttachedItemDocComment(child_id) and
                !self.hasAttachedLeadingCommentsAfterDetachedSplit(self.findFirstTokenInSubtree(child_id)))
            {
                var merged_entries: std.ArrayList(CanonicalMergedUse) = .empty;
                defer {
                    for (merged_entries.items) |*entry| entry.deinit(self.allocator);
                    merged_entries.deinit(self.allocator);
                }

                if (try self.parseCanonicalUseItem(child_id, 0)) |first_parsed| {
                    try appendOrMergeCanonicalUse(self.allocator, &merged_entries, first_parsed);
                    var run_end: usize = i + 1;

                    while (run_end < items.len) {
                        const cand_id = items[run_end];
                        const cand_node = self.cst_arena.getNode(cand_id);
                        if (cand_node.kind != .use_item) break;
                        const cand_first_tok = self.findFirstTokenInSubtree(cand_id);
                        if (self.hasUnconsumedLeadingComments(cand_first_tok) or
                            self.hasAttachedItemDocComment(cand_id))
                        {
                            break;
                        }
                        const next_parsed = (try self.parseCanonicalUseItem(cand_id, run_end - i)) orelse break;
                        try appendOrMergeCanonicalUse(self.allocator, &merged_entries, next_parsed);
                        run_end += 1;
                    }

                    if (prev_item_idx) |prev_id| {
                        try self.emitInterItemSeparator(prev_id, child_id, is_module_scope, is_root_scope);
                    }
                    const lead_tok = self.findFirstTokenInSubtree(child_id);
                    if (self.findDetachedLeadingTriviaSplit(lead_tok)) |split_end| {
                        try self.flushLeadingTriviaPrefix(lead_tok, split_end);
                    }
                    if (!lead_tok.isNone() and self.hasUnconsumedLeadingComments(lead_tok)) {
                        try self.emitLeadingTrivia(lead_tok, false);
                    }

                    var consumed_i: usize = i;
                    while (consumed_i < run_end) : (consumed_i += 1) {
                        self.markSubtreeTokensConsumed(items[consumed_i]);
                    }

                    std.mem.sort(CanonicalMergedUse, merged_entries.items, {}, CanonicalMergedUse.lessThan);
                    for (merged_entries.items, 0..) |entry, entry_i| {
                        if (entry_i > 0) {
                            const prev_entry = merged_entries.items[entry_i - 1];
                            const is_reexport_transition = (entry.vis_rank != 0) != (prev_entry.vis_rank != 0);
                            const has_stacked_attrs = entry.attrs_text.len > 0 or prev_entry.attrs_text.len > 0;
                            if (is_reexport_transition or entry.tier != prev_entry.tier or has_stacked_attrs) {
                                try self.doc_arena.emitBlankLine();
                            } else {
                                try self.doc_arena.emitHardLine();
                            }
                        }
                        try self.emitCanonicalMergedUse(entry);
                    }
                    prev_item_idx = items[run_end - 1];
                    i = run_end;
                    continue;
                }
            }

            if (prev_item_idx) |prev_id| {
                try self.emitInterItemSeparator(prev_id, child_id, is_module_scope, is_root_scope);
            }

            if (try self.tryEmitSuppressedSiblingSpan(items, &i)) {
                prev_item_idx = items[i - 1];
                continue;
            }

            try self.emitStartAnchorIfTarget(child_id);
            try self.formatNode(child_id);
            const next_item_tok: TokenIndex = if (i + 1 < items.len)
                self.findFirstTokenInSubtree(items[i + 1])
            else
                .none;
            try self.emitEndAnchorIfTarget(child_id, next_item_tok);
            prev_item_idx = child_id;
            i += 1;
        }
    }

    /// Returns whether `node_idx` is a bodyless member signature (`type`, `const`, `static`, `fn …;`, or `subscript …;`).
    fn isCompactTraitSignatureItem(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        return switch (node.kind) {
            .type_alias_item, .const_item, .extern_static_item => true,
            .trait_member, .fn_item, .subscript_item => !self.hasDirectChildKind(node_idx, .block) and
                !self.hasDirectChildKind(node_idx, .fn_expr_body),
            else => false,
        };
    }

    /// Returns whether `node_idx` has a direct composite child with `CstNodeKind == target_kind`.
    fn hasDirectChildKind(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        target_kind: CstNodeKind,
    ) bool {
        const node = self.cst_arena.getNode(node_idx);
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var child_cursor: usize = node_idx.asInt() + 1;
        while (child_cursor < end_idx) {
            const child = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(child_cursor)));
            if (child.kind == target_kind) return true;
            child_cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Flushes all leading and trailing comments attached to tokens within `node_idx`.
    fn flushNodeComments(self: *CstFormatter, node_idx: CstNodeIndex) !void {
        const first_tok = self.findFirstTokenInSubtree(node_idx);
        const last_tok = self.findLastTokenInSubtree(node_idx);
        if (first_tok.isNone() or last_tok.isNone()) return;
        try self.flushUnconsumedCommentsInRange(first_tok.asInt(), last_tok.asInt() + 1, true);
    }

    /// Formats a `.visibility_modifier` CST node (`pub`, `pub(pkg)`, or `pub(super)`, `ADR-22E`).
    fn formatVisibilityModifier(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size == 1) {
            if (!self.shouldSkipLeaf(node)) {
                try self.emitTokenWithTrivia(node.token, "pub", false);
            }
            return;
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                } else if (tok_kind == .lparen) {
                    try self.emitTokenWithTrivia(child.token, "(", false);
                } else if (tok_kind == .rparen) {
                    try self.emitTokenWithTrivia(child.token, ")", false);
                } else {
                    const scope_lex = self.getTokenLexeme(child.token);
                    try self.emitTokenWithTrivia(child.token, scope_lex, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Extracts the identifier name of an `.attribute` CST node (`@inline` -> `"inline"`).
    fn extractAttributeSortName(self: *const CstFormatter, attr_id: CstNodeIndex) []const u8 {
        const attr_node = self.cst_arena.getNode(attr_id);
        const end_idx: usize = attr_id.asInt() + attr_node.subtree_size;
        var cursor: usize = attr_id.asInt() + 1;
        while (cursor < end_idx) : (cursor += 1) {
            const leaf = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (leaf.subtree_size == 1 and !self.shouldSkipLeaf(leaf)) {
                const tok_kind = self.token_buffer.getToken(leaf.token).kind;
                if (tok_kind != .at) {
                    return self.getTokenLexeme(leaf.token);
                }
            }
        }
        return "";
    }

    /// Classifies `attr_id` into its canonical 4-tier `SortedAttrEntry` (`ADR-24C`).
    fn classifySortedAttrEntry(
        self: *const CstFormatter,
        attr_id: CstNodeIndex,
        orig_order: usize,
    ) SortedAttrEntry {
        const attr_name = self.extractAttributeSortName(attr_id);
        const has_parens = self.hasDirectTokenKind(attr_id, .lparen);
        const rank: AttrSortRank = CANONICAL_ATTR_TIER_MAP.get(attr_name) orelse .{
            .tier = 3,
            .sub_rank = 100,
        };
        return .{
            .node_idx = attr_id,
            .tier = rank.tier,
            .is_trailing_marker = (rank.tier == 4 and !has_parens),
            .sub_rank = rank.sub_rank,
            .orig_order = orig_order,
        };
    }

    /// Returns `true` when `attr_id` carries unconsumed interior or trailing comments.
    fn hasAttrInteriorOrTrailingComments(self: *const CstFormatter, attr_id: CstNodeIndex) bool {
        const first_tok = self.findFirstTokenInSubtree(attr_id);
        const last_tok = self.findLastTokenInSubtree(attr_id);
        if (first_tok.isNone() or last_tok.isNone()) return false;
        if (self.hasUnconsumedCommentsInTokenRange(first_tok.asInt(), last_tok.asInt(), false, true)) {
            return true;
        }
        return !self.token_meta[last_tok.asInt()].is_trailing_consumed and
            self.token_meta[last_tok.asInt()].has_trailing_comments;
    }

    /// Sorts and emits a comment-free slice of `.attribute` nodes with `group_mode` (`ADR-24C`).
    fn emitSortedAttrRun(
        self: *CstFormatter,
        attr_slice: []const CstNodeIndex,
        group_mode: GroupMode,
    ) anyerror!void {
        if (attr_slice.len == 0) return;
        if (attr_slice.len == 1) {
            try self.formatAttribute(attr_slice[0]);
            try self.doc_arena.emitHardLine();
            return;
        }

        var entries: std.ArrayList(SortedAttrEntry) = .empty;
        defer entries.deinit(self.allocator);
        try entries.ensureTotalCapacity(self.allocator, attr_slice.len);
        for (attr_slice, 0..) |attr_id, order_i| {
            entries.appendAssumeCapacity(self.classifySortedAttrEntry(attr_id, order_i));
        }
        std.mem.sort(SortedAttrEntry, entries.items, {}, SortedAttrEntry.lessThan);

        _ = try self.doc_arena.beginGroup(group_mode);
        for (entries.items, 0..) |entry, entry_i| {
            if (entry_i > 0) {
                if (entries.items[entry_i - 1].is_trailing_marker and entry.is_trailing_marker) {
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.doc_arena.emitLine();
                }
            }
            try self.formatAttribute(entry.node_idx);
        }
        try self.doc_arena.endGroup();
        try self.doc_arena.emitHardLine();
    }

    /// Formats leading `.attribute` children on items/members: 4-tier sorted and `<= 100`-col horizontal (`ADR-24C`).
    fn formatLeadingStackedAttributes(
        self: *CstFormatter,
        children: []const CstNodeIndex,
    ) anyerror!usize {
        var attr_end: usize = 0;
        while (attr_end < children.len and self.cst_arena.getNode(children[attr_end]).kind == .attribute) {
            attr_end += 1;
        }
        if (attr_end == 0) return 0;
        if (attr_end == 1) {
            try self.formatAttribute(children[0]);
            try self.doc_arena.emitHardLine();
            return 1;
        }

        const first_tok = self.findFirstTokenInSubtree(children[0]);
        if (!first_tok.isNone()) {
            try self.emitLeadingTrivia(first_tok, false);
        }

        var has_intervening_comments = false;
        for (children[0..attr_end], 0..) |attr_id, idx| {
            if (idx > 0) {
                const attr_first = self.findFirstTokenInSubtree(attr_id);
                if (!attr_first.isNone() and
                    !self.token_meta[attr_first.asInt()].is_leading_consumed and
                    self.token_meta[attr_first.asInt()].has_leading_comments)
                {
                    has_intervening_comments = true;
                    break;
                }
            }
            if (self.hasAttrInteriorOrTrailingComments(attr_id)) {
                has_intervening_comments = true;
                break;
            }
        }

        if (!has_intervening_comments) {
            try self.emitSortedAttrRun(children[0..attr_end], .auto_fit);
            return attr_end;
        }

        var run_start: usize = 0;
        var idx: usize = 0;
        while (idx < attr_end) : (idx += 1) {
            const attr_id = children[idx];
            const attr_first = self.findFirstTokenInSubtree(attr_id);
            const has_leading_cmt = idx > run_start and
                !attr_first.isNone() and
                !self.token_meta[attr_first.asInt()].is_leading_consumed and
                self.token_meta[attr_first.asInt()].has_leading_comments;
            const has_inner_or_trail_cmt = self.hasAttrInteriorOrTrailingComments(attr_id);

            if (has_leading_cmt) {
                try self.emitSortedAttrRun(children[run_start..idx], .force_break);
                if (!attr_first.isNone()) {
                    try self.emitLeadingTrivia(attr_first, true);
                }
                run_start = idx;
            }
            if (has_inner_or_trail_cmt) {
                if (run_start < idx) {
                    try self.emitSortedAttrRun(children[run_start..idx], .force_break);
                }
                try self.formatAttribute(attr_id);
                try self.doc_arena.emitHardLine();
                run_start = idx + 1;
            }
        }
        if (run_start < attr_end) {
            try self.emitSortedAttrRun(children[run_start..attr_end], .force_break);
        }
        return attr_end;
    }

    /// Formats leading inline `.attribute` children (`@builder |…|`, `@unused x: i32`, `@state var x`), sorting by tier.
    fn formatLeadingInlineAttributes(
        self: *CstFormatter,
        children: []const CstNodeIndex,
    ) anyerror!usize {
        var attr_end: usize = 0;
        while (attr_end < children.len and self.cst_arena.getNode(children[attr_end]).kind == .attribute) {
            attr_end += 1;
        }
        if (attr_end == 0) return 0;
        if (attr_end == 1) {
            try self.formatAttribute(children[0]);
            try self.doc_arena.emitText(" ");
            return 1;
        }

        const first_tok = self.findFirstTokenInSubtree(children[0]);
        const last_tok = self.findLastTokenInSubtree(children[attr_end - 1]);
        if (!first_tok.isNone()) {
            try self.emitLeadingTrivia(first_tok, false);
        }

        const has_inner_comments = !first_tok.isNone() and !last_tok.isNone() and
            (self.hasUnconsumedCommentsInTokenRange(first_tok.asInt(), last_tok.asInt(), true, true) or
                (!self.token_meta[last_tok.asInt()].is_trailing_consumed and
                    self.token_meta[last_tok.asInt()].has_trailing_comments));

        if (has_inner_comments) {
            for (children[0..attr_end]) |attr_id| {
                try self.formatAttribute(attr_id);
                try self.doc_arena.emitText(" ");
            }
            return attr_end;
        }

        var entries: std.ArrayList(SortedAttrEntry) = .empty;
        defer entries.deinit(self.allocator);
        try entries.ensureTotalCapacity(self.allocator, attr_end);
        for (children[0..attr_end], 0..) |attr_id, order_i| {
            entries.appendAssumeCapacity(self.classifySortedAttrEntry(attr_id, order_i));
        }
        std.mem.sort(SortedAttrEntry, entries.items, {}, SortedAttrEntry.lessThan);

        for (entries.items) |entry| {
            try self.formatAttribute(entry.node_idx);
            try self.doc_arena.emitText(" ");
        }
        return attr_end;
    }

    /// Formats a comment-free `@repr(…)` or `@link(…)` attribute in canonical key order, or returns `false`.
    fn tryFormatCanonicalReprOrLinkAttr(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        children: []const CstNodeIndex,
    ) anyerror!bool {
        if (self.cst_arena.getNode(node_idx).flags.has_error or children.len < 5) return false;
        const at_node = self.cst_arena.getNode(children[0]);
        const name_node = self.cst_arena.getNode(children[1]);
        const open_node = self.cst_arena.getNode(children[2]);
        const close_node = self.cst_arena.getNode(children[children.len - 1]);
        if (at_node.subtree_size != 1 or at_node.token.isNone() or
            name_node.subtree_size != 1 or name_node.token.isNone() or
            open_node.subtree_size != 1 or open_node.token.isNone() or
            close_node.subtree_size != 1 or close_node.token.isNone())
        {
            return false;
        }
        if (self.token_buffer.getToken(at_node.token).kind != .at or
            self.token_buffer.getToken(open_node.token).kind != .lparen or
            self.token_buffer.getToken(close_node.token).kind != .rparen)
        {
            return false;
        }
        const attr_name = self.getTokenLexeme(name_node.token);
        const is_repr = std.mem.eql(u8, attr_name, "repr");
        const is_link = std.mem.eql(u8, attr_name, "link");
        if (!is_repr and !is_link) return false;

        if (self.hasUnconsumedCommentsInTokenRange(at_node.token.asInt(), close_node.token.asInt(), false, true)) {
            return false;
        }

        var args: std.ArrayList(CanonicalAttrArg) = .empty;
        defer args.deinit(self.allocator);
        var comma_tokens: std.ArrayList(TokenIndex) = .empty;
        defer comma_tokens.deinit(self.allocator);

        const inner_children = children[3 .. children.len - 1];
        var has_trailing_comma = false;
        var seg_start: usize = 0;
        var idx: usize = 0;
        while (idx <= inner_children.len) : (idx += 1) {
            const is_comma = if (idx < inner_children.len) blk: {
                const child = self.cst_arena.getNode(inner_children[idx]);
                if (child.subtree_size == 1 and !child.token.isNone() and
                    self.token_buffer.getToken(child.token).kind == .comma)
                {
                    try comma_tokens.append(self.allocator, child.token);
                    has_trailing_comma = true;
                    break :blk true;
                }
                if (!self.isZeroLengthCommentCarrierLeaf(child)) {
                    has_trailing_comma = false;
                }
                break :blk false;
            } else true;

            if (!is_comma) continue;
            const seg = inner_children[seg_start..idx];
            seg_start = idx + 1;
            if (seg.len == 0) continue;

            if (seg.len == 1) {
                const val_cst = seg[0];
                const val_first = self.findFirstTokenInSubtree(val_cst);
                const val_last = self.findLastTokenInSubtree(val_cst);
                var rank: u8 = if (is_repr) 4 else 2;
                if (is_repr and !val_first.isNone() and val_first.asInt() == val_last.asInt()) {
                    const lex = self.getTokenLexeme(val_first);
                    if (std.mem.eql(u8, lex, "C") or std.mem.eql(u8, lex, "transparent")) {
                        rank = 0;
                    }
                }
                try args.append(self.allocator, .{
                    .val_cst = val_cst,
                    .rank = rank,
                    .orig_order = args.items.len,
                });
            } else if (seg.len == 3) {
                const key_node = self.cst_arena.getNode(seg[0]);
                const sep_node = self.cst_arena.getNode(seg[1]);
                if (key_node.subtree_size != 1 or key_node.token.isNone() or
                    sep_node.subtree_size != 1 or sep_node.token.isNone())
                {
                    return false;
                }
                const sep_kind = self.token_buffer.getToken(sep_node.token).kind;
                if (sep_kind != .colon and sep_kind != .eq) return false;
                const key_lex = self.getTokenLexeme(key_node.token);
                const rank: u8 = if (is_repr) blk_r: {
                    if (std.mem.eql(u8, key_lex, "packed")) break :blk_r 1;
                    if (std.mem.eql(u8, key_lex, "align")) break :blk_r 2;
                    if (std.mem.eql(u8, key_lex, "zero_pad")) break :blk_r 3;
                    break :blk_r 4;
                } else blk_l: {
                    if (std.mem.eql(u8, key_lex, "name")) break :blk_l 0;
                    if (std.mem.eql(u8, key_lex, "section")) break :blk_l 1;
                    break :blk_l 2;
                };
                try args.append(self.allocator, .{
                    .key_tok = key_node.token,
                    .sep_tok = sep_node.token,
                    .val_cst = seg[2],
                    .rank = rank,
                    .orig_order = args.items.len,
                });
            } else {
                return false;
            }
        }
        if (args.items.len == 0) return false;

        std.mem.sort(CanonicalAttrArg, args.items, {}, CanonicalAttrArg.lessThan);

        try self.emitTokenWithTrivia(at_node.token, "@", false);
        try self.emitTokenWithTrivia(name_node.token, null, false);
        try self.emitTokenLeadingAndGlyph(open_node.token, "(", false);
        const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
        _ = try self.doc_arena.beginGroup(group_mode);
        try self.emitTrailingTrivia(open_node.token);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);

        for (comma_tokens.items) |comma_tok| {
            self.token_meta[comma_tok.asInt()].is_token_emitted = true;
        }
        for (args.items, 0..) |arg, arg_i| {
            if (!arg.key_tok.isNone() and !arg.sep_tok.isNone()) {
                try self.emitTokenWithTrivia(arg.key_tok, null, false);
                if (self.token_buffer.getToken(arg.sep_tok).kind == .eq) {
                    try self.emitTokenWithTrivia(arg.sep_tok, "=", false);
                } else {
                    try self.emitTokenWithTrivia(arg.sep_tok, ":", false);
                    try self.doc_arena.emitText(" ");
                }
            }
            try self.formatNode(arg.val_cst);
            if (arg_i + 1 < args.items.len) {
                try self.doc_arena.emitText(",");
                try self.doc_arena.emitLine();
            } else {
                try self.doc_arena.emitIfBreak(",", "");
            }
        }

        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.endGroup();
        try self.emitTokenWithTrivia(close_node.token, ")", false);
        return true;
    }

    /// Formats an `@attribute` CST node (`@attr` or `@attr(args)` with compact `key=val` and steerable wrapping, `ADR-34A`).
    fn formatAttribute(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        if (try self.tryFormatCanonicalReprOrLinkAttr(node_idx, children.items)) {
            return;
        }

        if (!self.cst_arena.getNode(node_idx).flags.has_error) {
            var lparen_pos: ?usize = null;
            var rparen_pos: ?usize = null;
            for (children.items, 0..) |child_id, idx| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    const tok_kind = self.token_buffer.getToken(child.token).kind;
                    if (tok_kind == .lparen and lparen_pos == null) lparen_pos = idx;
                    if (tok_kind == .rparen) rparen_pos = idx;
                }
            }

            if (lparen_pos != null and rparen_pos != null and
                rparen_pos.? > lparen_pos.? and rparen_pos.? + 1 == children.items.len)
            {
                const open_idx = lparen_pos.?;
                const close_idx = rparen_pos.?;
                for (children.items[0..open_idx]) |prefix_id| {
                    try self.formatNode(prefix_id);
                }

                const open_tok = self.cst_arena.getNode(children.items[open_idx]).token;
                const close_tok = self.cst_arena.getNode(children.items[close_idx]).token;

                // Comma-delimited argument slice inside `@attr(…)`:
                const AttrArgSegment = struct {
                    /// Inclusive start index in `children.items`.
                    start_idx: usize,
                    /// Exclusive end index in `children.items`.
                    end_idx: usize,
                    /// Optional trailing `.comma` separator token.
                    comma_tok: TokenIndex = .none,
                };
                var segments: std.ArrayList(AttrArgSegment) = .empty;
                defer segments.deinit(self.allocator);

                var has_trailing_comma = false;
                var current_start: ?usize = null;
                var scan_i: usize = open_idx + 1;
                while (scan_i < close_idx) : (scan_i += 1) {
                    const child = self.cst_arena.getNode(children.items[scan_i]);
                    if (self.isZeroLengthCommentCarrierLeaf(child)) continue;
                    if (child.subtree_size == 1 and !child.token.isNone() and
                        self.token_buffer.getToken(child.token).kind == .comma)
                    {
                        if (current_start) |start_pos| {
                            try segments.append(self.allocator, .{
                                .start_idx = start_pos,
                                .end_idx = scan_i,
                                .comma_tok = child.token,
                            });
                            current_start = null;
                        } else if (segments.items.len > 0) {
                            segments.items[segments.items.len - 1].comma_tok = child.token;
                        }
                        has_trailing_comma = true;
                        continue;
                    }
                    has_trailing_comma = false;
                    if (current_start == null) {
                        current_start = scan_i;
                    }
                }
                if (current_start) |start_pos| {
                    try segments.append(self.allocator, .{
                        .start_idx = start_pos,
                        .end_idx = close_idx,
                    });
                }

                if (segments.items.len == 0) {
                    try self.formatEmptyContainer(open_tok, close_tok, "(", ")");
                    return;
                }

                try self.emitTokenLeadingAndGlyph(open_tok, "(", false);
                const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
                _ = try self.doc_arena.beginGroup(group_mode);
                try self.emitTrailingTrivia(open_tok);
                try self.doc_arena.emitSoftLine();
                try self.doc_arena.beginIndent(INDENT_SPACES);

                for (segments.items, 0..) |seg, seg_i| {
                    var prev_seg_tok: ?TokenKind = null;
                    for (children.items[seg.start_idx..seg.end_idx]) |sub_id| {
                        const sub = self.cst_arena.getNode(sub_id);
                        if (self.isZeroLengthCommentCarrierLeaf(sub)) {
                            if (!sub.token.isNone()) {
                                try self.flushUnconsumedCommentsInRange(sub.token.asInt(), sub.token.asInt() + 1, false);
                            }
                            continue;
                        }
                        if (sub.subtree_size == 1 and !sub.token.isNone()) {
                            const tok_kind = self.token_buffer.getToken(sub.token).kind;
                            if (prev_seg_tok == .colon) {
                                try self.doc_arena.emitText(" ");
                            }
                            if (tok_kind == .eq) {
                                try self.emitTokenWithTrivia(sub.token, "=", false);
                            } else if (tok_kind == .colon) {
                                try self.emitTokenWithTrivia(sub.token, ":", false);
                            } else {
                                try self.emitTokenWithTrivia(sub.token, null, false);
                            }
                            prev_seg_tok = tok_kind;
                        } else {
                            if (prev_seg_tok == .colon) {
                                try self.doc_arena.emitText(" ");
                            }
                            try self.formatNode(sub_id);
                            prev_seg_tok = .ident;
                        }
                    }

                    if (!seg.comma_tok.isNone()) {
                        try self.emitLeadingTrivia(seg.comma_tok, false);
                        self.token_meta[seg.comma_tok.asInt()].is_token_emitted = true;
                    }
                    if (seg_i + 1 < segments.items.len) {
                        try self.doc_arena.emitText(",");
                        if (!seg.comma_tok.isNone()) {
                            try self.emitTrailingTrivia(seg.comma_tok);
                        }
                        try self.doc_arena.emitLine();
                    } else {
                        try self.doc_arena.emitIfBreak(",", "");
                        if (!seg.comma_tok.isNone()) {
                            try self.emitTrailingTrivia(seg.comma_tok);
                        }
                    }
                }

                if (!close_tok.isNone() and self.hasUnconsumedLeadingComments(close_tok)) {
                    try self.doc_arena.emitHardLine();
                    try self.emitLeadingTrivia(close_tok, true);
                }
                try self.doc_arena.endIndent(INDENT_SPACES);
                try self.doc_arena.emitSoftLine();
                try self.doc_arena.endGroup();
                try self.emitTokenWithTrivia(close_tok, ")", false);
                return;
            }
        }

        // Lossless recovery fallback (`has_error` CSTs preserve `: ` and compact `=`):
        var prev_tok_kind: ?TokenKind = null;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (prev_tok_kind) |prev_k| {
                    if (prev_k == .comma and tok_kind != .rparen) {
                        try self.doc_arena.emitText(" ");
                    } else if (prev_k == .colon) {
                        try self.doc_arena.emitText(" ");
                    }
                }
                try self.emitTokenWithTrivia(child.token, null, false);
                prev_tok_kind = tok_kind;
            } else {
                if (prev_tok_kind) |prev_k| {
                    if (prev_k == .comma or prev_k == .colon) {
                        try self.doc_arena.emitText(" ");
                    }
                }
                try self.formatNode(child_id);
                prev_tok_kind = .ident;
            }
        }
    }

    /// Extracts the bindable default leaf module name from a `.use_module_spec` CST node for Path-B normalization.
    fn extractModuleSpecCstBindableLeaf(self: *const CstFormatter, spec_cst: CstNodeIndex) []const u8 {
        if (spec_cst.isNone()) return "";
        const root = self.cst_arena.getNode(spec_cst);
        const end_idx: usize = spec_cst.asInt() + root.subtree_size;
        var has_slash = false;
        var last_seg_tok: TokenIndex = .none;
        var cursor: usize = spec_cst.asInt() + 1;
        while (cursor < end_idx) : (cursor += 1) {
            const leaf = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (leaf.subtree_size == 1 and !self.shouldSkipLeaf(leaf)) {
                const tok_rec = self.token_buffer.getToken(leaf.token);
                if (tok_rec.flags.is_synthesized) continue;
                if (tok_rec.kind == .string_lit or tok_rec.kind == .byte_string_lit or tok_rec.kind == .fmt_string_lit) {
                    return "";
                }
                if (tok_rec.kind == .slash) {
                    has_slash = true;
                } else if (isUseModuleSegmentKind(tok_rec.kind)) {
                    last_seg_tok = leaf.token;
                }
            }
        }
        if (last_seg_tok.isNone()) return "";
        const last_kind = self.token_buffer.getToken(last_seg_tok).kind;
        if (last_kind == .kw_async) return "";
        const last_lex = self.resolveIdentifierFixText(last_seg_tok, last_kind);
        if (last_lex.len == 0 or std.mem.eql(u8, last_lex, "_")) return "";
        if (!has_slash and std.mem.eql(u8, last_lex, "pkg")) return "";
        return last_lex;
    }

    /// Sums the rendered codepoint width of real leaf tokens inside `subtree_cst` for Path-B column measurement.
    fn measureUseSubtreeFlatCodepoints(self: *const CstFormatter, subtree_cst: CstNodeIndex) usize {
        if (subtree_cst.isNone()) return 0;
        const root = self.cst_arena.getNode(subtree_cst);
        const end_idx: usize = subtree_cst.asInt() + root.subtree_size;
        var total_cols: usize = 0;
        var cursor: usize = subtree_cst.asInt();
        while (cursor < end_idx) : (cursor += 1) {
            const leaf = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(cursor)));
            if (leaf.subtree_size == 1 and !self.shouldSkipLeaf(leaf)) {
                const tok_rec = self.token_buffer.getToken(leaf.token);
                if (tok_rec.flags.is_synthesized) continue;
                const text = self.resolveIdentifierFixText(leaf.token, tok_rec.kind);
                total_cols += measureSourceColumns(text);
            }
        }
        return total_cols;
    }

    /// Inspects a Path-B `.use_symbol_tree` after `&` and returns the codepoint width up through a retained `{`
    /// (`2` for `.{…}`, `3 + len(Type)` for `.Type.{…}`), or `null` when 1-item brace unwrapping leaves `0` braces.
    fn measurePathBSymbolTreeRetainedBracePrefixCols(
        self: *const CstFormatter,
        sym_cst: CstNodeIndex,
        inherited_prefix_cols: usize,
    ) !?usize {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(sym_cst, &children);

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) {
                    lbrace_pos = idx;
                } else if (tok_kind == .rbrace) {
                    rbrace_pos = idx;
                }
            }
        }
        if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
            return null;
        }
        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;

        var pre_brace_cols = inherited_prefix_cols;
        for (children.items[0..lb_idx]) |pre_id| {
            pre_brace_cols += self.measureUseSubtreeFlatCodepoints(pre_id);
        }

        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;
        var spec_count: usize = 0;
        var sole_spec_id: CstNodeIndex = .none;
        var sole_is_self = false;
        for (children.items[lb_idx + 1 .. rb_idx]) |mid_id| {
            const mid = self.cst_arena.getNode(mid_id);
            if (mid.kind == .use_tree or mid.kind == .use_symbol_tree) {
                spec_count += 1;
                sole_spec_id = mid_id;
                const first_tok = self.findFirstTokenInSubtree(mid_id);
                if (!first_tok.isNone() and self.token_buffer.getToken(first_tok).kind == .kw_self_val) {
                    sole_is_self = true;
                }
            }
        }

        const has_inner_comments = if (!open_brace_tok.isNone() and !close_brace_tok.isNone())
            self.hasUnconsumedCommentsInTokenRange(open_brace_tok.asInt(), close_brace_tok.asInt(), true, true)
        else
            false;

        if (spec_count == 1 and
            !sole_is_self and
            !has_inner_comments and
            !open_brace_tok.isNone() and
            !close_brace_tok.isNone() and
            !self.hasUnconsumedLeadingComments(open_brace_tok) and
            !self.token_meta[close_brace_tok.asInt()].has_trailing_comments)
        {
            return self.measurePathBSymbolTreeRetainedBracePrefixCols(sole_spec_id, pre_brace_cols);
        }
        return pre_brace_cols + 1;
    }

    /// Formats a `.use_item` declaration (`[Vis] use <ModuleSpec> [as <IDENT>] [& .SymbolTree];`) in Path-B fallback.
    fn formatUseItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var default_leaf: []const u8 = "";
        var seen_mod_spec = false;
        for (children.items[start_idx..]) |ch_id| {
            if (self.cst_arena.getNode(ch_id).kind == .use_module_spec) {
                default_leaf = self.extractModuleSpecCstBindableLeaf(ch_id);
                break;
            }
        }

        var head_cols: usize = @as(usize, self.container_depth) * @as(usize, INDENT_SPACES);
        var prev_emitted_tok: TokenIndex = .none;
        var has_emitted_semi = false;
        var has_entered_sym_tree = false;
        var idx: usize = start_idx;
        while (idx < children.items.len) : (idx += 1) {
            const child_id = children.items[idx];
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                head_cols += self.measureUseSubtreeFlatCodepoints(child_id) + 1;
                const last_vis_tok = self.findLastTokenInSubtree(child_id);
                if (!last_vis_tok.isNone()) prev_emitted_tok = last_vis_tok;
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                    head_cols += 4;
                    prev_emitted_tok = child.token;
                } else if (child.kind == .use_introducer or tok_kind == .kw_use) {
                    try self.emitTokenWithTrivia(child.token, "use", false);
                    try self.doc_arena.emitText(" ");
                    head_cols += 4;
                    prev_emitted_tok = child.token;
                } else if (tok_kind == .kw_as) {
                    // Strip comment-free redundant identity `as <leaf>` in Path B (`use ./fs as fs;` / `use ./fs as fs & .File;`):
                    if (seen_mod_spec and !has_entered_sym_tree and default_leaf.len > 0 and idx + 1 < children.items.len) {
                        const al_child_id = children.items[idx + 1];
                        const al_child = self.cst_arena.getNode(al_child_id);
                        if (al_child.subtree_size == 1 and !al_child.token.isNone()) {
                            const al_kind = self.token_buffer.getToken(al_child.token).kind;
                            const al_lex = self.resolveIdentifierFixText(al_child.token, al_kind);
                            const next_is_valid_post_alias = if (idx + 2 < children.items.len) blk_post: {
                                const post_child = self.cst_arena.getNode(children.items[idx + 2]);
                                if (post_child.subtree_size == 1 and !post_child.token.isNone()) {
                                    const pk = self.token_buffer.getToken(post_child.token).kind;
                                    break :blk_post pk == .amp or pk == .semi;
                                }
                                break :blk_post false;
                            } else true;
                            if (next_is_valid_post_alias and
                                std.mem.eql(u8, al_lex, default_leaf) and
                                !self.hasUnconsumedLeadingComments(child.token) and
                                !self.hasUnconsumedCommentsInTokenRange(child.token.asInt(), al_child.token.asInt(), true, true) and
                                !self.token_meta[al_child.token.asInt()].has_trailing_comments)
                            {
                                self.markSubtreeTokensConsumed(child_id);
                                self.markSubtreeTokensConsumed(al_child_id);
                                idx += 1;
                                continue;
                            }
                        }
                    }
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "as", false);
                    try self.doc_arena.emitText(" ");
                    head_cols += 4;
                    prev_emitted_tok = child.token;
                } else if (tok_kind == .amp) {
                    has_entered_sym_tree = true;
                    const has_sym_next = idx + 1 < children.items.len and
                        (self.cst_arena.getNode(children.items[idx + 1]).kind == .use_symbol_tree or
                            self.cst_arena.getNode(children.items[idx + 1]).kind == .use_tree);
                    const has_semi_after_sym = has_sym_next and idx + 2 == children.items.len - 1 and blk_semi: {
                        const tail_node = self.cst_arena.getNode(children.items[idx + 2]);
                        break :blk_semi tail_node.subtree_size == 1 and
                            !tail_node.token.isNone() and
                            self.token_buffer.getToken(tail_node.token).kind == .semi;
                    };
                    const can_wrap_tail = has_sym_next and (idx + 2 == children.items.len or has_semi_after_sym);
                    if (can_wrap_tail) {
                        const sym_child_id = children.items[idx + 1];
                        const opt_semi_tok: ?TokenIndex = if (has_semi_after_sym)
                            self.cst_arena.getNode(children.items[idx + 2]).token
                        else
                            null;
                        const prev_had_trailing_cmt = !prev_emitted_tok.isNone() and
                            self.token_meta[prev_emitted_tok.asInt()].has_trailing_comments;
                        const amp_has_leading_cmt = self.hasUnconsumedLeadingComments(child.token);
                        const retained_brace_cols = try self.measurePathBSymbolTreeRetainedBracePrefixCols(sym_child_id, 0);

                        if (retained_brace_cols == null) {
                            const mode: GroupMode = if (prev_had_trailing_cmt or amp_has_leading_cmt)
                                .force_break
                            else
                                .auto_fit;
                            _ = try self.doc_arena.beginGroup(mode);
                            try self.doc_arena.beginIndent(INDENT_SPACES);
                            try self.doc_arena.emitLine();
                            try self.emitTokenWithTrivia(child.token, "&", false);
                            try self.doc_arena.emitText(" ");
                            try self.formatUseTree(sym_child_id, false);
                            if (opt_semi_tok == null) {
                                try self.doc_arena.emitText(";");
                            }
                            try self.doc_arena.endIndent(INDENT_SPACES);
                            try self.doc_arena.endGroup();
                            if (opt_semi_tok) |semi_tok| {
                                try self.emitTokenWithTrivia(semi_tok, ";", false);
                            }
                            has_emitted_semi = true;
                            break;
                        }

                        if (prev_had_trailing_cmt or
                            amp_has_leading_cmt or
                            head_cols + 3 + retained_brace_cols.? > @as(usize, self.max_line_width))
                        {
                            try self.doc_arena.beginIndent(INDENT_SPACES);
                            try self.doc_arena.emitHardLine();
                            try self.emitTokenWithTrivia(child.token, "&", false);
                            try self.doc_arena.emitText(" ");
                            try self.formatUseTree(sym_child_id, false);
                            if (opt_semi_tok) |semi_tok| {
                                try self.emitTokenWithTrivia(semi_tok, ";", false);
                            } else {
                                try self.doc_arena.emitText(";");
                            }
                            has_emitted_semi = true;
                            try self.doc_arena.endIndent(INDENT_SPACES);
                            break;
                        }
                    }
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "&", false);
                    try self.doc_arena.emitText(" ");
                    prev_emitted_tok = child.token;
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                    prev_emitted_tok = child.token;
                } else {
                    const tok_txt = self.resolveIdentifierFixText(child.token, tok_kind);
                    head_cols += doc_ast_mod.countUtf8CodepointsLossy(tok_txt);
                    try self.emitTokenWithTrivia(child.token, null, false);
                    prev_emitted_tok = child.token;
                }
            } else if (child.kind == .use_module_spec) {
                seen_mod_spec = true;
                head_cols += self.measureUseSubtreeFlatCodepoints(child_id);
                const last_spec_tok = self.findLastTokenInSubtree(child_id);
                if (!last_spec_tok.isNone()) prev_emitted_tok = last_spec_tok;
                try self.formatUseTree(child_id, false);
            } else if (child.kind == .use_tree or child.kind == .use_symbol_tree) {
                has_entered_sym_tree = true;
                try self.formatUseTree(child_id, false);
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a `.use_tree`, `.use_module_spec`, or `.use_symbol_tree` node, sorting `>= 2` braced items and unwrapping 1-item `{…}` braces.
    fn formatUseTree(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        strip_leading_variant_dot: bool,
    ) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        // Find `{` and `}` among direct children if this `use` subtree has a braced group:
        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) {
                    lbrace_pos = idx;
                } else if (tok_kind == .rbrace) {
                    rbrace_pos = idx;
                }
            }
        }

        if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
            // Simple path or `as` alias:
            for (children.items, 0..) |child_id, ch_i| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    const tok_kind = self.token_buffer.getToken(child.token).kind;
                    if (strip_leading_variant_dot and ch_i == 0 and tok_kind == .dot and
                        !self.token_meta[child.token.asInt()].has_trailing_comments)
                    {
                        try self.emitLeadingTrivia(child.token, false);
                        self.token_meta[child.token.asInt()].is_token_emitted = true;
                        self.token_meta[child.token.asInt()].is_trailing_consumed = true;
                        continue;
                    }
                    if (tok_kind == .kw_as) {
                        try self.doc_arena.emitText(" ");
                        try self.emitTokenWithTrivia(child.token, "as", false);
                        try self.doc_arena.emitText(" ");
                    } else {
                        try self.emitTokenWithTrivia(child.token, null, false);
                    }
                } else if (child.kind == .use_tree or
                    child.kind == .use_module_spec or
                    child.kind == .use_symbol_tree)
                {
                    try self.formatUseTree(child_id, false);
                } else {
                    try self.formatNode(child_id);
                }
            }
            return;
        }

        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;
        var has_type_prefix_before_brace = false;

        // [1] Emit prefix before `{`:
        for (children.items[0..lb_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .type_ident) has_type_prefix_before_brace = true;
                if (tok_kind == .kw_as) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "as", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }

        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;

        // [2] Collect `.use_tree` / `.use_symbol_tree` specifiers and detect trailing comma inside `{ … }`:
        var specs: std.ArrayList(UseSpecEntry) = .empty;
        defer specs.deinit(self.allocator);
        var has_trailing_comma = false;

        for (children.items[lb_idx + 1 .. rb_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .use_tree or child.kind == .use_symbol_tree) {
                has_trailing_comma = false;
                const first_tok = self.findFirstTokenInSubtree(child_id);
                const last_tok = self.findLastTokenInSubtree(child_id);
                var sort_key: []const u8 = "";
                if (!first_tok.isNone() and !last_tok.isNone()) {
                    const start_b: usize = self.token_buffer.getToken(first_tok).byte_offset;
                    const end_rec = self.token_buffer.getToken(last_tok);
                    const end_b: usize = @min(self.source.len, @as(usize, end_rec.byte_offset) + end_rec.byte_len);
                    if (start_b < end_b) {
                        sort_key = std.mem.trim(u8, self.source[start_b..end_b], " \t\r\n");
                        if (has_type_prefix_before_brace and sort_key.len > 1 and sort_key[0] == '.') {
                            sort_key = std.mem.trimStart(u8, sort_key[1..], " \t\r\n");
                        }
                    }
                }
                const is_self = std.mem.eql(u8, sort_key, "self") or
                    std.mem.startsWith(u8, sort_key, "self ");
                try specs.append(self.allocator, .{
                    .node_idx = child_id,
                    .sort_key = sort_key,
                    .is_self = is_self,
                });
            } else if (child.subtree_size == 1 and !child.token.isNone()) {
                if (self.token_buffer.getToken(child.token).kind == .comma) {
                    has_trailing_comma = true;
                    if (specs.items.len > 0) {
                        specs.items[specs.items.len - 1].comma_tok = child.token;
                    }
                }
            }
        }

        if (specs.items.len == 0) {
            // Fallback when parser leaves bare identifier/alias tokens directly inside `{ … }`:
            if (rb_idx > lb_idx + 1) {
                try self.formatSteerableDelimitedList(node_idx, null, .lbrace, .rbrace, "{", "}", false);
                return;
            }
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
            return;
        }

        const has_inner_comments = if (!open_brace_tok.isNone() and !close_brace_tok.isNone())
            self.hasUnconsumedCommentsInTokenRange(open_brace_tok.asInt(), close_brace_tok.asInt(), true, true)
        else
            false;

        // Unwrap comment-free 1-item `{…}` braces in Path B (`ADR-33B` universal `arity >= 2` brace law):
        if (specs.items.len == 1 and
            !specs.items[0].is_self and
            !has_inner_comments and
            !open_brace_tok.isNone() and
            !close_brace_tok.isNone() and
            !self.hasUnconsumedLeadingComments(open_brace_tok) and
            !self.token_meta[close_brace_tok.asInt()].has_trailing_comments)
        {
            self.markSubtreeTokensConsumed(children.items[lb_idx]);
            for (children.items[lb_idx + 1 .. rb_idx]) |mid_id| {
                const mid_node = self.cst_arena.getNode(mid_id);
                if (mid_node.subtree_size == 1 and !mid_node.token.isNone() and
                    self.token_buffer.getToken(mid_node.token).kind == .comma)
                {
                    self.markSubtreeTokensConsumed(mid_id);
                }
            }
            self.markSubtreeTokensConsumed(children.items[rb_idx]);
            try self.formatUseTree(specs.items[0].node_idx, has_type_prefix_before_brace);
            return;
        }

        if (!has_inner_comments and specs.items.len > 1) {
            std.mem.sort(UseSpecEntry, specs.items, {}, UseSpecEntry.lessThan);
        }

        // Mark comma tokens inside `{ … }` as consumed when no inner comments are attached:
        if (!has_inner_comments) {
            for (children.items[lb_idx + 1 .. rb_idx]) |child_id| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    if (self.token_buffer.getToken(child.token).kind == .comma) {
                        self.token_meta[child.token.asInt()].is_token_emitted = true;
                    }
                }
            }
        }

        try self.emitTokenLeadingAndGlyph(open_brace_tok, "{", false);
        const group_mode: GroupMode = if (has_trailing_comma or has_inner_comments)
            .force_break
        else
            .auto_fit;
        _ = try self.doc_arena.beginGroup(group_mode);
        try self.emitTrailingTrivia(open_brace_tok);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);

        for (specs.items, 0..) |spec, spec_i| {
            try self.formatUseTree(spec.node_idx, has_type_prefix_before_brace);
            if (!spec.comma_tok.isNone()) {
                try self.emitLeadingTrivia(spec.comma_tok, false);
                self.token_meta[spec.comma_tok.asInt()].is_token_emitted = true;
            }
            if (spec_i + 1 < specs.items.len) {
                try self.doc_arena.emitText(",");
                if (!spec.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(spec.comma_tok);
                }
                try self.doc_arena.emitLine();
            } else {
                try self.doc_arena.emitIfBreak(",", "");
                if (!spec.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(spec.comma_tok);
                }
            }
        }

        if (self.hasUnconsumedLeadingComments(close_brace_tok)) {
            try self.doc_arena.emitHardLine();
            try self.emitLeadingTrivia(close_brace_tok, false);
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.endGroup();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Formats a `.const_item` declaration (`[Vis] const NAME: Type = expr;`).
    fn formatConstItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_emitted_semi = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .const_introducer or tok_kind == .kw_const) {
                    try self.emitTokenWithTrivia(child.token, "const", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a `.type_alias_item` declaration (`[Vis] type Name[T] = Target;`).
    fn formatTypeAliasItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        // Check if this is a `type Name = bit_field u32 { … }` with a braced field block:
        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }
        if (lbrace_pos != null and rbrace_pos != null) {
            try self.formatStructOrUnionOrEnum(node_idx);
            return;
        }

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_emitted_semi = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .type_alias_introducer or tok_kind == .kw_type) {
                    try self.emitTokenWithTrivia(child.token, "type", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .plus or tok_kind == .amp or tok_kind == .pipe) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_is) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "is", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a file-top `.file_cfg_directive` (`@cfg(expr);`, `DR-30` `ADR-30A`).
    fn formatFileCfgDirective(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_emitted_semi = false;
        var prev_tok_kind: ?TokenKind = null;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .attribute) {
                try self.formatAttribute(child_id);
                prev_tok_kind = .rparen;
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    if (prev_tok_kind) |prev_k| {
                        if (prev_k == .comma and tok_kind != .rparen) {
                            try self.doc_arena.emitText(" ");
                        } else if (prev_k == .colon) {
                            try self.doc_arena.emitText(" ");
                        }
                    }
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
                prev_tok_kind = tok_kind;
            } else {
                if (prev_tok_kind) |prev_k| {
                    if (prev_k == .comma or prev_k == .colon) {
                        try self.doc_arena.emitText(" ");
                    }
                }
                try self.formatNode(child_id);
                prev_tok_kind = .ident;
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a top-level or `mod`-scoped `.compile_assert_item` (`[Attrs] @compile_assert(…);`, `SW-031`).
    fn formatCompileAssertItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_emitted_semi = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats an inline `.mod_item` sub-module declaration (`[Attrs] [Vis] mod Name { … }`, `SW-047`).
    fn formatModItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }

        const header_end = lbrace_pos orelse children.items.len;
        const start_idx = try self.formatLeadingStackedAttributes(children.items[0..header_end]);
        var has_emitted_mod_kw = false;
        for (children.items[start_idx..header_end]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (!has_emitted_mod_kw and tok_kind == .ident and
                    std.mem.eql(u8, self.getTokenLexeme(child.token), "mod"))
                {
                    has_emitted_mod_kw = true;
                    try self.emitTokenWithTrivia(child.token, "mod", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }

        if (lbrace_pos == null or rbrace_pos == null) return;
        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;
        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;

        try self.doc_arena.emitText(" ");
        const body_items = children.items[lb_idx + 1 .. rb_idx];
        var has_real_body_item = false;
        for (body_items) |body_id| {
            const body_child = self.cst_arena.getNode(body_id);
            if (body_child.kind == .empty_stmt) continue;
            if (self.isZeroLengthCommentCarrierLeaf(body_child)) continue;
            if (body_child.subtree_size == 1 and !body_child.token.isNone() and
                self.token_buffer.getToken(body_child.token).kind == .semi)
            {
                continue;
            }
            has_real_body_item = true;
            break;
        }
        if (!has_real_body_item) {
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
            return;
        }

        try self.emitTokenWithTrivia(open_brace_tok, "{", false);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.formatItemSequence(body_items, true, false);
        try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Emits any unconsumed leading comments on `close_tok` while still inside `+4` block indentation.
    fn emitLeadingTriviaBeforeCloseBrace(self: *CstFormatter, close_tok: TokenIndex) !void {
        if (close_tok.isNone() or close_tok.asInt() >= self.token_meta.len) return;
        const meta = self.token_meta[close_tok.asInt()];
        if (!meta.is_leading_consumed and meta.has_leading_comments) {
            if (meta.has_leading_blank_line) {
                try self.doc_arena.emitBlankLine();
            } else {
                try self.doc_arena.emitHardLine();
            }
            try self.emitLeadingTrivia(close_tok, true);
        }
    }

    /// Formats a `.struct_item` (braced or tuple struct), `.bit_field_item`, `.union_item`, or `.enum_item` declaration.
    fn formatStructOrUnionOrEnum(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const decl_node = self.cst_arena.getNode(node_idx);
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        var lparen_pos: ?usize = null;
        var rparen_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
                if (decl_node.kind == .struct_item and lbrace_pos == null) {
                    if (tok_kind == .lparen and lparen_pos == null) lparen_pos = idx;
                    if (tok_kind == .rparen) rparen_pos = idx;
                }
            }
        }

        const is_tuple_struct = (decl_node.kind == .struct_item and
            lbrace_pos == null and
            lparen_pos != null and
            rparen_pos != null and
            rparen_pos.? > lparen_pos.?);

        const header_end = if (is_tuple_struct)
            lparen_pos.?
        else
            (lbrace_pos orelse children.items.len);
        const start_idx = try self.formatLeadingStackedAttributes(children.items[0..header_end]);
        for (children.items[start_idx..header_end]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_struct or tok_kind == .kw_union or
                    tok_kind == .kw_enum or tok_kind == .kw_bit_field or tok_kind == .kw_type)
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma) {
                    try self.emitTokenWithTrivia(child.token, ",", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }

        if (is_tuple_struct) {
            const lp_idx = lparen_pos.?;
            const rp_idx = rparen_pos.?;
            const open_paren_tok = self.cst_arena.getNode(children.items[lp_idx]).token;
            const close_paren_tok = self.cst_arena.getNode(children.items[rp_idx]).token;

            // Parsed tuple-struct field CST node paired with its optional trailing comma token:
            const TupleFieldEntry = struct {
                /// Tuple-struct field CST node index.
                field_id: CstNodeIndex,
                /// Trailing `.comma` token immediately following `field_id` (`.none` when absent).
                comma_tok: TokenIndex = .none,
            };
            var tuple_fields: std.ArrayList(TupleFieldEntry) = .empty;
            defer tuple_fields.deinit(self.allocator);
            var has_trailing_comma = false;

            for (children.items[lp_idx + 1 .. rp_idx]) |child_id| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    if (self.token_buffer.getToken(child.token).kind == .comma) {
                        has_trailing_comma = true;
                        if (tuple_fields.items.len > 0) {
                            tuple_fields.items[tuple_fields.items.len - 1].comma_tok = child.token;
                        }
                        continue;
                    }
                }
                if (self.isZeroLengthCommentCarrierLeaf(child)) continue;
                has_trailing_comma = false;
                try tuple_fields.append(self.allocator, .{ .field_id = child_id });
            }

            if (tuple_fields.items.len == 0) {
                try self.formatEmptyContainer(open_paren_tok, close_paren_tok, "(", ")");
            } else {
                try self.emitTokenLeadingAndGlyph(open_paren_tok, "(", false);
                const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
                const list_group_idx = try self.doc_arena.beginGroup(group_mode);
                if (group_mode == .auto_fit) {
                    try self.trailing_aware_param_groups.append(self.allocator, list_group_idx);
                }
                try self.emitTrailingTrivia(open_paren_tok);
                try self.doc_arena.emitSoftLine();
                try self.doc_arena.beginIndent(INDENT_SPACES);

                for (tuple_fields.items, 0..) |entry, field_i| {
                    try self.formatNode(entry.field_id);
                    if (!entry.comma_tok.isNone()) {
                        try self.emitLeadingTrivia(entry.comma_tok, false);
                        self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
                    }
                    if (field_i + 1 < tuple_fields.items.len) {
                        try self.doc_arena.emitText(",");
                        if (!entry.comma_tok.isNone()) {
                            try self.emitTrailingTrivia(entry.comma_tok);
                        }
                        try self.doc_arena.emitLine();
                    } else {
                        try self.doc_arena.emitIfBreak(",", "");
                        if (!entry.comma_tok.isNone()) {
                            try self.emitTrailingTrivia(entry.comma_tok);
                        }
                    }
                }

                if (!close_paren_tok.isNone()) {
                    const close_meta = self.token_meta[close_paren_tok.asInt()];
                    if (!close_meta.is_leading_consumed and close_meta.has_leading_comments) {
                        try self.doc_arena.emitHardLine();
                        try self.emitLeadingTrivia(close_paren_tok, true);
                    }
                }
                try self.doc_arena.endIndent(INDENT_SPACES);
                try self.doc_arena.emitSoftLine();
                try self.doc_arena.endGroup();
                try self.emitTokenWithTrivia(close_paren_tok, ")", false);
            }

            var has_emitted_semi = false;
            for (children.items[rp_idx + 1 ..]) |after_id| {
                const after = self.cst_arena.getNode(after_id);
                if (after.subtree_size == 1 and !after.token.isNone()) {
                    if (self.token_buffer.getToken(after.token).kind == .semi) {
                        try self.emitTokenWithTrivia(after.token, ";", false);
                        has_emitted_semi = true;
                    } else {
                        try self.emitTokenWithTrivia(after.token, null, false);
                    }
                } else {
                    try self.formatNode(after_id);
                }
            }
            if (!has_emitted_semi) {
                try self.doc_arena.emitText(";");
            }
            return;
        }

        if (lbrace_pos == null or rbrace_pos == null) return;
        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;
        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;

        try self.doc_arena.emitText(" ");

        var members: std.ArrayList(CstNodeIndex) = .empty;
        defer members.deinit(self.allocator);
        for (children.items[lb_idx + 1 .. rb_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .struct_field or
                child.kind == .enum_variant or
                child.kind == .bit_field_member)
            {
                try members.append(self.allocator, child_id);
            }
        }

        if (members.items.len == 0) {
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
        } else {
            self.container_depth += 1;
            defer self.container_depth -= 1;
            try self.emitTokenWithTrivia(open_brace_tok, "{", false);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            try self.doc_arena.emitHardLine();

            var mem_i: usize = 0;
            while (mem_i < members.items.len) {
                if (mem_i > 0) {
                    if (self.hasNodeLeadingBlankLine(members.items[mem_i])) {
                        try self.doc_arena.emitBlankLine();
                    } else {
                        try self.doc_arena.emitHardLine();
                    }
                }
                if (try self.tryEmitSuppressedSiblingSpan(members.items, &mem_i)) {
                    continue;
                }
                const mem_id = members.items[mem_i];
                try self.emitStartAnchorIfTarget(mem_id);
                const mem_node = self.cst_arena.getNode(mem_id);
                if (mem_node.kind == .struct_field or mem_node.kind == .bit_field_member) {
                    try self.formatStructField(mem_id);
                } else {
                    try self.formatEnumVariant(mem_id);
                }
                const next_mem_tok: TokenIndex = if (mem_i + 1 < members.items.len)
                    self.findFirstTokenInSubtree(members.items[mem_i + 1])
                else
                    close_brace_tok;
                try self.emitEndAnchorIfTarget(mem_id, next_mem_tok);
                mem_i += 1;
            }

            try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.emitHardLine();
            try self.emitTokenWithTrivia(close_brace_tok, "}", false);
        }

        // Strip optional trailing `;` after `type Name = bit_field u32 { … };` while preserving comments:
        for (children.items[rb_idx + 1 ..]) |after_id| {
            const after = self.cst_arena.getNode(after_id);
            if (after.subtree_size == 1 and !after.token.isNone() and
                self.token_buffer.getToken(after.token).kind == .semi)
            {
                if (self.hasUnconsumedLeadingComments(after.token)) {
                    if (!self.hasTrailingNewlineInstruction()) {
                        try self.doc_arena.emitHardLine();
                    }
                    try self.emitLeadingTrivia(after.token, false);
                }
                self.token_meta[after.token.asInt()].is_token_emitted = true;
                try self.emitTrailingTrivia(after.token);
            }
        }
    }

    /// Formats a `.tuple_struct_field` (`{ Attribute } [ Vis ] Type`) inside `struct Name(…);` (`ADR-31C`).
    fn formatTupleStructField(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var attr_end: usize = 0;
        var should_stack_attrs = false;
        while (attr_end < children.items.len and
            self.cst_arena.getNode(children.items[attr_end]).kind == .attribute) : (attr_end += 1)
        {
            const attr_id = children.items[attr_end];
            const first_tok = self.findFirstTokenInSubtree(attr_id);
            const last_tok = self.findLastTokenInSubtree(attr_id);
            if (!first_tok.isNone() and !last_tok.isNone() and
                (self.hasUnconsumedLeadingComments(first_tok) or
                    self.token_meta[last_tok.asInt()].has_trailing_comments or
                    self.hasUnconsumedCommentsInTokenRange(first_tok.asInt(), last_tok.asInt(), true, true)))
            {
                should_stack_attrs = true;
            }
        }
        if (attr_end > 0 and attr_end < children.items.len) {
            const after_tok = self.findFirstTokenInSubtree(children.items[attr_end]);
            if (!after_tok.isNone() and
                (self.token_meta[after_tok.asInt()].has_leading_newline or
                    self.hasUnconsumedLeadingComments(after_tok)))
            {
                should_stack_attrs = true;
            }
        }

        const start_idx = if (attr_end > 0 and should_stack_attrs)
            try self.formatLeadingStackedAttributes(children.items)
        else
            try self.formatLeadingInlineAttributes(children.items);

        self.in_type_context += 1;
        defer self.in_type_context -= 1;

        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.struct_field` or `.bit_field_member` node, normalizing bare `_: W` padding to `_: W = 0,` (`ADR-31C`).
    fn formatStructField(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const field_node = self.cst_arena.getNode(node_idx);
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var is_anon_bit_field_padding = false;
        var has_explicit_eq = false;
        if (field_node.kind == .bit_field_member and !field_node.flags.has_error) {
            for (children.items[start_idx..]) |scan_id| {
                const scan_child = self.cst_arena.getNode(scan_id);
                if (scan_child.subtree_size == 1 and !scan_child.token.isNone()) {
                    const scan_kind = self.token_buffer.getToken(scan_child.token).kind;
                    if (scan_kind == .underscore) is_anon_bit_field_padding = true;
                    if (scan_kind == .eq) has_explicit_eq = true;
                }
            }
        }
        const needs_default_zero_pad = is_anon_bit_field_padding and !has_explicit_eq;
        var has_emitted_zero_pad = false;
        var has_emitted_comma = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .pipe) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "|", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma or tok_kind == .semi) {
                    if (needs_default_zero_pad and !has_emitted_zero_pad) {
                        try self.doc_arena.emitText(" = 0");
                        has_emitted_zero_pad = true;
                    }
                    try self.emitTokenWithTrivia(child.token, ",", false);
                    has_emitted_comma = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (needs_default_zero_pad and !has_emitted_zero_pad) {
            try self.doc_arena.emitText(" = 0");
        }
        if (!has_emitted_comma) {
            try self.doc_arena.emitText(",");
        }
    }

    /// Formats an `.enum_variant` node, ensuring a trailing `,` separator.
    fn formatEnumVariant(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        // Check if variant has a struct-style `{ … }` payload:
        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }

        const header_end = lbrace_pos orelse children.items.len;
        var idx = try self.formatLeadingStackedAttributes(children.items[0..header_end]);
        var has_emitted_comma = false;
        while (idx < children.items.len) : (idx += 1) {
            if (lbrace_pos != null and rbrace_pos != null and idx == lbrace_pos.?) {
                const lb_idx = lbrace_pos.?;
                const rb_idx = rbrace_pos.?;
                const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
                const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;
                try self.doc_arena.emitText(" ");
                const inner_fields = children.items[lb_idx + 1 .. rb_idx];
                if (inner_fields.len == 0) {
                    try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
                } else {
                    try self.emitTokenWithTrivia(open_brace_tok, "{", false);
                    try self.doc_arena.beginIndent(INDENT_SPACES);
                    try self.doc_arena.emitHardLine();
                    for (inner_fields, 0..) |field_id, field_i| {
                        if (field_i > 0) try self.doc_arena.emitHardLine();
                        try self.formatStructField(field_id);
                    }
                    try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
                    try self.doc_arena.endIndent(INDENT_SPACES);
                    try self.doc_arena.emitHardLine();
                    try self.emitTokenWithTrivia(close_brace_tok, "}", false);
                }
                idx = rb_idx;
                continue;
            }

            const child_id = children.items[idx];
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .attribute) {
                try self.formatAttribute(child_id);
                try self.doc_arena.emitHardLine();
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .comma or tok_kind == .semi) {
                    if (idx + 1 == children.items.len) {
                        try self.emitTokenWithTrivia(child.token, ",", false);
                        has_emitted_comma = true;
                    } else {
                        try self.emitTokenWithTrivia(child.token, ",", false);
                        try self.doc_arena.emitText(" ");
                    }
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_comma) {
            try self.doc_arena.emitText(",");
        }
    }

    /// Formats a `.trait_item` or `.impl_item` declaration.
    fn formatTraitOrImpl(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }

        const header_end = lbrace_pos orelse children.items.len;
        const start_idx = try self.formatLeadingStackedAttributes(children.items[0..header_end]);
        {
            self.in_type_context += 1;
            defer self.in_type_context -= 1;
            var prev_was_impl_with_type_params = false;
            var idx: usize = start_idx;
            while (idx < header_end) : (idx += 1) {
                const child_id = children.items[idx];
                const child = self.cst_arena.getNode(child_id);
                if (child.kind == .visibility_modifier) {
                    try self.formatVisibilityModifier(child_id);
                    try self.doc_arena.emitText(" ");
                    continue;
                }
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    const tok_kind = self.token_buffer.getToken(child.token).kind;
                    if (tok_kind == .kw_pub) {
                        try self.emitTokenWithTrivia(child.token, "pub", false);
                        try self.doc_arena.emitText(" ");
                    } else if (tok_kind == .kw_unsafe) {
                        try self.emitTokenWithTrivia(child.token, "unsafe", false);
                        try self.doc_arena.emitText(" ");
                    } else if (child.kind == .trait_introducer or tok_kind == .kw_trait) {
                        try self.emitTokenWithTrivia(child.token, "trait", false);
                        try self.doc_arena.emitText(" ");
                    } else if (child.kind == .impl_introducer or tok_kind == .kw_impl) {
                        try self.emitTokenWithTrivia(child.token, "impl", false);
                        const next_is_type_params = (idx + 1 < header_end and
                            self.cst_arena.getNode(children.items[idx + 1]).kind == .type_params);
                        if (!next_is_type_params) {
                            try self.doc_arena.emitText(" ");
                        } else {
                            prev_was_impl_with_type_params = true;
                        }
                    } else if (tok_kind == .kw_for) {
                        try self.doc_arena.emitText(" ");
                        try self.emitTokenWithTrivia(child.token, "for", false);
                        try self.doc_arena.emitText(" ");
                    } else if (tok_kind == .colon) {
                        try self.emitTokenWithTrivia(child.token, ":", false);
                        try self.doc_arena.emitText(" ");
                    } else if (tok_kind == .plus or tok_kind == .amp) {
                        try self.doc_arena.emitText(" ");
                        try self.emitTokenWithTrivia(child.token, null, false);
                        try self.doc_arena.emitText(" ");
                    } else if (tok_kind == .pipe) {
                        try self.doc_arena.emitText(" ");
                        try self.emitTokenWithTrivia(child.token, "|", false);
                        try self.doc_arena.emitText(" ");
                    } else {
                        try self.emitTokenWithTrivia(child.token, null, false);
                    }
                } else if (child.kind == .impl_target_list) {
                    try self.formatImplTargetList(child_id);
                } else {
                    try self.formatNode(child_id);
                    if (child.kind == .type_params and prev_was_impl_with_type_params) {
                        try self.doc_arena.emitText(" ");
                        prev_was_impl_with_type_params = false;
                    }
                }
            }
        }

        if (lbrace_pos == null or rbrace_pos == null) return;
        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;
        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;

        try self.doc_arena.emitText(" ");
        const body_items = children.items[lb_idx + 1 .. rb_idx];
        if (body_items.len == 0) {
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
            return;
        }

        try self.emitTokenWithTrivia(open_brace_tok, "{", false);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.formatItemSequence(body_items, false, false);
        try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Formats a multi-target `.impl_target_list` (`T1 | T2 | T3`, wrapping at `+4` when `> 100` cols, `ADR-26B`).
    fn formatImplTargetList(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        self.in_type_context += 1;
        defer self.in_type_context -= 1;

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);
        if (children.items.len == 0) return;

        const TargetStep = struct {
            pipe_tok: TokenIndex = .none,
            target_id: CstNodeIndex,
        };
        var steps: std.ArrayList(TargetStep) = .empty;
        defer steps.deinit(self.allocator);

        var pending_pipe: TokenIndex = .none;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone() and
                self.token_buffer.getToken(child.token).kind == .pipe)
            {
                pending_pipe = child.token;
                continue;
            }
            try steps.append(self.allocator, .{
                .pipe_tok = pending_pipe,
                .target_id = child_id,
            });
            pending_pipe = .none;
        }

        if (steps.items.len <= 1) {
            for (children.items) |child_id| try self.formatNode(child_id);
            return;
        }

        var has_user_newline = false;
        for (steps.items[1..]) |step| {
            if (!step.pipe_tok.isNone() and self.token_meta[step.pipe_tok.asInt()].has_leading_newline) {
                has_user_newline = true;
                break;
            }
        }

        const mode: GroupMode = if (has_user_newline) .force_break else .auto_fit;
        _ = try self.doc_arena.beginGroup(mode);
        try self.formatNode(steps.items[0].target_id);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        for (steps.items[1..]) |step| {
            try self.doc_arena.emitLine();
            if (!step.pipe_tok.isNone()) {
                try self.emitTokenWithTrivia(step.pipe_tok, "|", false);
            } else {
                try self.doc_arena.emitText("|");
            }
            try self.doc_arena.emitText(" ");
            try self.formatNode(step.target_id);
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.endGroup();
    }

    /// Formats a `.fn_item`, `.trait_member`, or `.impl_member` declaration (`DR-22` §3.4).
    fn formatFnOrMember(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_block_body = false;
        var has_emitted_semi = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_async or tok_kind == .kw_unsafe or
                    tok_kind == .kw_extern or tok_kind == .kw_comptime)
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .string_lit) {
                    const abi_lex = self.getTokenLexeme(child.token);
                    const abi_override: ?[]const u8 = if (std.ascii.eqlIgnoreCase(abi_lex, "\"c\""))
                        "\"C\""
                    else
                        null;
                    try self.emitTokenWithTrivia(child.token, abi_override, false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .fn_introducer or tok_kind == .kw_fn) {
                    try self.emitTokenWithTrivia(child.token, "fn", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .fn_sig) {
                try self.formatFnSigWithOptions(child_id, true);
            } else if (child.kind == .fn_expr_body) {
                has_emitted_semi = true;
                try self.formatFnExprBody(child_id);
            } else if (child.kind == .block) {
                has_block_body = true;
                try self.doc_arena.emitText(" ");
                try self.formatBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_block_body and !has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats an `.extern_block_item` declaration (`[attrs] [vis] [unsafe] extern ["C"] { … }`).
    fn formatExternBlockItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }

        const header_end = lbrace_pos orelse children.items.len;
        const start_idx = try self.formatLeadingStackedAttributes(children.items[0..header_end]);
        for (children.items[start_idx..header_end]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_unsafe) {
                    try self.emitTokenWithTrivia(child.token, "unsafe", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_extern) {
                    try self.emitTokenWithTrivia(child.token, "extern", false);
                } else if (tok_kind == .string_lit) {
                    try self.doc_arena.emitText(" ");
                    const abi_lex = self.getTokenLexeme(child.token);
                    const abi_override: ?[]const u8 = if (std.ascii.eqlIgnoreCase(abi_lex, "\"c\""))
                        "\"C\""
                    else
                        null;
                    try self.emitTokenWithTrivia(child.token, abi_override, false);
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }

        if (lbrace_pos == null or rbrace_pos == null) return;
        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;
        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;

        try self.doc_arena.emitText(" ");
        const body_items = children.items[lb_idx + 1 .. rb_idx];
        if (body_items.len == 0) {
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
            return;
        }

        try self.emitTokenWithTrivia(open_brace_tok, "{", false);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.formatItemSequence(body_items, false, false);
        try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Formats an `.extern_static_item` declaration (`[attrs] [vis] [extern ["ABI"]] (let | var) name: Type;`, `ADR-31D`).
    fn formatExternStaticItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_seen_static_kw = false;
        var has_seen_colon = false;
        var has_emitted_semi = false;

        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_unsafe) {
                    try self.emitTokenWithTrivia(child.token, "unsafe", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_extern) {
                    try self.emitTokenWithTrivia(child.token, "extern", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .string_lit and !has_seen_static_kw) {
                    const abi_lex = self.getTokenLexeme(child.token);
                    const abi_override: ?[]const u8 = if (std.ascii.eqlIgnoreCase(abi_lex, "\"c\""))
                        "\"C\""
                    else
                        null;
                    try self.emitTokenWithTrivia(child.token, abi_override, false);
                    try self.doc_arena.emitText(" ");
                } else if (!has_seen_static_kw and
                    (tok_kind == .kw_let or tok_kind == .kw_var or
                        (tok_kind == .ident and std.mem.eql(u8, self.getTokenLexeme(child.token), "static"))))
                {
                    has_seen_static_kw = true;
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_mut and !has_seen_colon) {
                    try self.emitTokenWithTrivia(child.token, "mut", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    has_seen_colon = true;
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Decomposed `subscript` accessor arm view used for `ADR-31D` Pass-1 normalization and ordering.
    const SubscriptArmView = struct {
        /// `.subscript_arm` CST node index.
        arm_id: CstNodeIndex,
        /// Leading `&` token of the accessor arm.
        amp_tok: TokenIndex = .none,
        /// Optional `mut` token on a `&mut` accessor arm.
        mut_tok: TokenIndex = .none,
        /// `=>` fat-arrow token introducing an expression accessor arm.
        arrow_tok: TokenIndex = .none,
        /// Optional trailing `,` separator token after the arm.
        comma_tok: TokenIndex = .none,
        /// Target expression CST node on an `=> expr` or normalized `{ yield expr; }` arm.
        expr_id: CstNodeIndex = .none,
        /// Body `.block` CST node on a block accessor arm.
        block_id: CstNodeIndex = .none,
        /// Discarded `{` token when normalized from a single-`yield` block.
        norm_open_tok: TokenIndex = .none,
        /// Discarded `yield` keyword token when normalized from a single-`yield` block.
        norm_yield_tok: TokenIndex = .none,
        /// Discarded `;` token when normalized from a single-`yield` block.
        norm_semi_tok: TokenIndex = .none,
        /// Discarded `}` token when normalized from a single-`yield` block.
        norm_close_tok: TokenIndex = .none,
        /// `true` when this arm is the `&mut` mutable projection arm.
        is_mut: bool = false,
        /// `true` when this arm renders in `=> expr` single-expression form.
        is_expr_arm: bool = false,
        /// `true` when normalized from a comment-free 1-statement `{ yield expr; }` block.
        is_normalized_from_block: bool = false,
    };

    /// Marks `tok_id` and its leading/trailing trivia as consumed when discarding syntax sugar tokens.
    fn markDiscardedSugarTokenConsumed(self: *CstFormatter, tok_id: TokenIndex) void {
        if (tok_id.isNone() or tok_id.asInt() >= self.token_meta.len) return;
        self.token_meta[tok_id.asInt()].is_token_emitted = true;
        self.token_meta[tok_id.asInt()].is_leading_consumed = true;
        self.token_meta[tok_id.asInt()].is_trailing_consumed = true;
    }

    /// Inspects `arm_id` and extracts a `SubscriptArmView`, matching 0-comment 1-statement `{ yield expr; }` blocks (`ADR-31D`).
    fn inspectSubscriptArmView(self: *const CstFormatter, arm_id: CstNodeIndex) !?SubscriptArmView {
        const arm_node = self.cst_arena.getNode(arm_id);
        if (arm_node.kind != .subscript_arm or arm_node.flags.has_error) return null;

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(arm_id, &children);

        var view = SubscriptArmView{ .arm_id = arm_id };
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (self.isZeroLengthCommentCarrierLeaf(child)) continue;
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .amp and view.amp_tok.isNone()) {
                    view.amp_tok = child.token;
                } else if (tok_kind == .kw_mut and view.mut_tok.isNone()) {
                    view.mut_tok = child.token;
                    view.is_mut = true;
                } else if (tok_kind == .fat_arrow and view.arrow_tok.isNone()) {
                    view.arrow_tok = child.token;
                    view.is_expr_arm = true;
                } else if ((tok_kind == .comma or tok_kind == .semi) and view.comma_tok.isNone()) {
                    view.comma_tok = child.token;
                } else if (view.is_expr_arm and view.expr_id.isNone()) {
                    view.expr_id = child_id;
                } else {
                    return null;
                }
            } else if (child.kind == .block and !view.is_expr_arm and view.block_id.isNone()) {
                view.block_id = child_id;
            } else if (view.is_expr_arm and view.expr_id.isNone()) {
                view.expr_id = child_id;
            } else {
                return null;
            }
        }
        if (view.amp_tok.isNone()) return null;
        if (view.is_expr_arm) {
            if (view.expr_id.isNone()) return null;
            return view;
        }
        if (view.block_id.isNone()) return null;

        // Check if `{ yield expr; }` has 0 comments and 1 single-line-eligible `yield` statement:
        const blk_node = self.cst_arena.getNode(view.block_id);
        if (!blk_node.flags.has_error) {
            var blk_children: std.ArrayList(CstNodeIndex) = .empty;
            defer blk_children.deinit(self.allocator);
            try self.collectDirectChildren(view.block_id, &blk_children);

            var open_tok: TokenIndex = .none;
            var close_tok: TokenIndex = .none;
            var only_stmt_id: CstNodeIndex = .none;
            var is_clean_single_yield = true;

            for (blk_children.items) |blk_child_id| {
                const blk_child = self.cst_arena.getNode(blk_child_id);
                if (self.isZeroLengthCommentCarrierLeaf(blk_child)) {
                    is_clean_single_yield = false;
                    break;
                }
                if (blk_child.subtree_size == 1 and !blk_child.token.isNone()) {
                    const tk = self.token_buffer.getToken(blk_child.token).kind;
                    if (tk == .lbrace and open_tok.isNone()) {
                        open_tok = blk_child.token;
                    } else if (tk == .rbrace and close_tok.isNone()) {
                        close_tok = blk_child.token;
                    } else {
                        is_clean_single_yield = false;
                        break;
                    }
                } else if (blk_child.kind == .yield_stmt and only_stmt_id.isNone() and !blk_child.flags.has_error) {
                    only_stmt_id = blk_child_id;
                } else {
                    is_clean_single_yield = false;
                    break;
                }
            }

            if (is_clean_single_yield and !open_tok.isNone() and !close_tok.isNone() and !only_stmt_id.isNone()) {
                const check_end_tok = if (!view.comma_tok.isNone()) view.comma_tok else close_tok;
                if (!self.hasUnconsumedCommentsInTokenRange(view.amp_tok.asInt(), check_end_tok.asInt(), false, true) and
                    !self.token_meta[open_tok.asInt()].has_leading_comments)
                {
                    var yield_children: std.ArrayList(CstNodeIndex) = .empty;
                    defer yield_children.deinit(self.allocator);
                    try self.collectDirectChildren(only_stmt_id, &yield_children);

                    var yield_kw_tok: TokenIndex = .none;
                    var yield_semi_tok: TokenIndex = .none;
                    var yield_expr_id: CstNodeIndex = .none;
                    var is_yield_valid = true;
                    for (yield_children.items) |yield_child_id| {
                        const yield_child = self.cst_arena.getNode(yield_child_id);
                        if (yield_child.subtree_size == 1 and !yield_child.token.isNone()) {
                            const yield_kind = self.token_buffer.getToken(yield_child.token).kind;
                            if ((yield_kind == .kw_yield or yield_child.kind == .return_introducer) and yield_kw_tok.isNone()) {
                                yield_kw_tok = yield_child.token;
                            } else if (yield_kind == .semi and yield_semi_tok.isNone()) {
                                yield_semi_tok = yield_child.token;
                            } else if (!yield_kw_tok.isNone() and yield_expr_id.isNone()) {
                                yield_expr_id = yield_child_id;
                            } else {
                                is_yield_valid = false;
                                break;
                            }
                        } else if (!yield_kw_tok.isNone() and yield_expr_id.isNone() and yield_child.kind != .block) {
                            yield_expr_id = yield_child_id;
                        } else {
                            is_yield_valid = false;
                            break;
                        }
                    }

                    if (is_yield_valid and !yield_kw_tok.isNone() and !yield_expr_id.isNone()) {
                        view.expr_id = yield_expr_id;
                        view.norm_open_tok = open_tok;
                        view.norm_yield_tok = yield_kw_tok;
                        view.norm_semi_tok = yield_semi_tok;
                        view.norm_close_tok = close_tok;
                        view.is_expr_arm = true;
                        view.is_normalized_from_block = true;
                    }
                }
            }
        }
        return view;
    }

    /// Emits a single `SubscriptArmView` without its trailing comma (caller controls flat vs. broken comma).
    fn emitSubscriptArmViewCore(self: *CstFormatter, view: SubscriptArmView) anyerror!void {
        try self.emitTokenWithTrivia(view.amp_tok, "&", false);
        if (!view.mut_tok.isNone()) {
            try self.emitTokenWithTrivia(view.mut_tok, "mut", false);
        }
        if (view.is_normalized_from_block) {
            self.markDiscardedSugarTokenConsumed(view.norm_open_tok);
            self.markDiscardedSugarTokenConsumed(view.norm_yield_tok);
            try self.doc_arena.emitText(" => ");
            try self.formatNode(view.expr_id);
            self.markDiscardedSugarTokenConsumed(view.norm_semi_tok);
            self.markDiscardedSugarTokenConsumed(view.norm_close_tok);
        } else if (view.is_expr_arm) {
            try self.doc_arena.emitText(" ");
            try self.emitTokenWithTrivia(view.arrow_tok, "=>", false);
            try self.doc_arena.emitText(" ");
            try self.formatNode(view.expr_id);
        } else {
            try self.doc_arena.emitText(" ");
            try self.formatBlock(view.block_id);
        }
    }

    /// Formats the `{ … }` accessor body of a `.subscript_item` (`ADR-31D`).
    fn formatSubscriptBodyBlock(self: *CstFormatter, block_idx: CstNodeIndex) anyerror!void {
        const blk_node = self.cst_arena.getNode(block_idx);
        if (blk_node.flags.has_error) {
            try self.formatBlock(block_idx);
            return;
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(block_idx, &children);

        var open_brace_tok: TokenIndex = .none;
        var close_brace_tok: TokenIndex = .none;
        var arm_views: std.ArrayList(SubscriptArmView) = .empty;
        defer arm_views.deinit(self.allocator);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (self.isZeroLengthCommentCarrierLeaf(child)) continue;
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tk = self.token_buffer.getToken(child.token).kind;
                if (tk == .lbrace and open_brace_tok.isNone()) {
                    open_brace_tok = child.token;
                } else if (tk == .rbrace and close_brace_tok.isNone()) {
                    close_brace_tok = child.token;
                } else if (tk == .comma or tk == .semi) {
                    if (arm_views.items.len > 0 and arm_views.items[arm_views.items.len - 1].comma_tok.isNone()) {
                        arm_views.items[arm_views.items.len - 1].comma_tok = child.token;
                    } else {
                        try self.formatBlock(block_idx);
                        return;
                    }
                } else {
                    try self.formatBlock(block_idx);
                    return;
                }
            } else if (child.kind == .subscript_arm) {
                const arm_view = (try self.inspectSubscriptArmView(child_id)) orelse {
                    try self.formatBlock(block_idx);
                    return;
                };
                try arm_views.append(self.allocator, arm_view);
            } else {
                try self.formatBlock(block_idx);
                return;
            }
        }

        if (open_brace_tok.isNone() or close_brace_tok.isNone() or arm_views.items.len == 0) {
            try self.formatBlock(block_idx);
            return;
        }

        const has_interior_comments = self.token_meta[open_brace_tok.asInt()].has_trailing_comments or
            self.hasUnconsumedCommentsInTokenRange(open_brace_tok.asInt() + 1, close_brace_tok.asInt(), true, false) or
            self.hasUnconsumedLeadingComments(close_brace_tok);
        const block_start_byte = self.getNodeLeadingStartByte(block_idx);
        const block_end_byte = self.getNodeTrailingEndByte(block_idx);
        const has_suppressed_arm = blk_supp: {
            for (self.suppressed_ranges.items) |supp| {
                if (!supp.is_emitted and supp.off_start < block_end_byte and supp.on_end > block_start_byte) {
                    break :blk_supp true;
                }
            }
            break :blk_supp false;
        };
        if (has_suppressed_arm) {
            try self.formatBlock(block_idx);
            return;
        }

        // Order `&` arm above `&mut` arm when both are present and comment-free (`ADR-31D`):
        if (!has_interior_comments and
            self.range_target == null and
            arm_views.items.len == 2 and
            arm_views.items[0].is_mut and
            !arm_views.items[1].is_mut)
        {
            const tmp_view = arm_views.items[0];
            arm_views.items[0] = arm_views.items[1];
            arm_views.items[1] = tmp_view;
        }

        var are_all_expr_arms = true;
        for (arm_views.items) |arm_view| {
            if (!arm_view.is_expr_arm) {
                are_all_expr_arms = false;
                break;
            }
        }

        // Fast path: 0-comment `=>` arms format flat (`<= 100` cols) or multiline with trailing commas (`> 100` cols):
        if (are_all_expr_arms and !has_interior_comments and self.range_target == null) {
            self.container_depth += 1;
            defer self.container_depth -= 1;

            try self.emitTokenLeadingAndGlyph(open_brace_tok, "{", false);
            _ = try self.doc_arena.beginGroup(.auto_fit);
            try self.emitTrailingTrivia(open_brace_tok);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            try self.doc_arena.emitLine();

            for (arm_views.items, 0..) |arm_view, arm_i| {
                try self.emitSubscriptArmViewCore(arm_view);
                self.markDiscardedSugarTokenConsumed(arm_view.comma_tok);
                if (arm_i + 1 < arm_views.items.len) {
                    try self.doc_arena.emitText(",");
                    try self.doc_arena.emitLine();
                } else {
                    try self.doc_arena.emitIfBreak(",", "");
                }
            }

            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.emitLine();
            try self.emitTokenLeadingAndGlyph(close_brace_tok, "}", false);
            try self.doc_arena.endGroup();
            try self.emitTrailingTrivia(close_brace_tok);
            return;
        }

        // Multiline block path (braced `yield` coroutine arms or interior comments):
        self.container_depth += 1;
        defer self.container_depth -= 1;
        try self.emitTokenWithTrivia(open_brace_tok, "{", false);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();

        var prev_end_tok: u32 = open_brace_tok.asInt() + 1;
        for (arm_views.items, 0..) |arm_view, arm_i| {
            const first_tok = self.findFirstTokenInSubtree(arm_view.arm_id);
            if (!first_tok.isNone() and first_tok.asInt() > prev_end_tok) {
                try self.flushUnconsumedCommentsInRange(prev_end_tok, first_tok.asInt(), true);
            }
            if (arm_i > 0) {
                if (self.hasNodeLeadingBlankLine(arm_view.arm_id) or self.hasNodeDocComment(arm_view.arm_id)) {
                    try self.doc_arena.emitBlankLine();
                } else {
                    try self.doc_arena.emitHardLine();
                }
            }
            try self.emitStartAnchorIfTarget(arm_view.arm_id);
            try self.emitSubscriptArmViewCore(arm_view);
            if (arm_view.is_expr_arm) {
                if (!arm_view.comma_tok.isNone()) {
                    try self.emitTokenWithTrivia(arm_view.comma_tok, ",", false);
                } else {
                    try self.doc_arena.emitText(",");
                }
            } else if (!arm_view.comma_tok.isNone()) {
                try self.emitLeadingTrivia(arm_view.comma_tok, false);
                self.token_meta[arm_view.comma_tok.asInt()].is_token_emitted = true;
                try self.emitTrailingTrivia(arm_view.comma_tok);
            }
            const next_arm_tok: TokenIndex = if (arm_i + 1 < arm_views.items.len)
                self.findFirstTokenInSubtree(arm_views.items[arm_i + 1].arm_id)
            else
                close_brace_tok;
            try self.emitEndAnchorIfTarget(arm_view.arm_id, next_arm_tok);
            const last_tok = self.findLastTokenInSubtree(arm_view.arm_id);
            if (!last_tok.isNone()) prev_end_tok = last_tok.asInt() + 1;
        }

        if (close_brace_tok.asInt() > prev_end_tok) {
            try self.flushUnconsumedCommentsInRange(prev_end_tok, close_brace_tok.asInt(), true);
        }
        try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Formats a `.subscript_item` declaration (`[Vis] subscript[T](params): Type { & => …, &mut => … }`, `ADR-31D`).
    fn formatSubscriptItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_block_body = false;
        var has_emitted_semi = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .visibility_modifier) {
                try self.formatVisibilityModifier(child_id);
                try self.doc_arena.emitText(" ");
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_pub) {
                    try self.emitTokenWithTrivia(child.token, "pub", false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .subscript_introducer or tok_kind == .kw_subscript) {
                    try self.emitTokenWithTrivia(child.token, "subscript", false);
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .fn_sig) {
                try self.formatFnSigWithOptions(child_id, false);
            } else if (child.kind == .block) {
                has_block_body = true;
                try self.doc_arena.emitText(" ");
                try self.formatSubscriptBodyBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_block_body and !has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a `.subscript_arm` accessor (`& => expr,`, `&mut => &mut place,`, or braced `& { … }` / `&mut { … }`).
    fn formatSubscriptArm(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        if (try self.inspectSubscriptArmView(node_idx)) |arm_view| {
            try self.emitSubscriptArmViewCore(arm_view);
            if (arm_view.is_expr_arm) {
                if (!arm_view.comma_tok.isNone()) {
                    try self.emitTokenWithTrivia(arm_view.comma_tok, ",", false);
                } else {
                    try self.doc_arena.emitText(",");
                }
            } else if (!arm_view.comma_tok.isNone()) {
                try self.emitLeadingTrivia(arm_view.comma_tok, false);
                self.token_meta[arm_view.comma_tok.asInt()].is_token_emitted = true;
                try self.emitTrailingTrivia(arm_view.comma_tok);
            }
            return;
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .amp) {
                    try self.emitTokenWithTrivia(child.token, "&", false);
                } else if (tok_kind == .kw_mut) {
                    try self.emitTokenWithTrivia(child.token, "mut", false);
                } else if (tok_kind == .fat_arrow) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=>", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .block) {
                try self.doc_arena.emitText(" ");
                try self.formatBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.test_item` or `.bench_item` declaration (`[async] test "…" [(params)] [-> Ret] { … }`, `SE-16`).
    fn formatTestOrBenchItem(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_async) {
                    try self.emitTokenWithTrivia(child.token, "async", false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .test_introducer or
                    (tok_kind == .ident and std.mem.eql(u8, self.getTokenLexeme(child.token), "test")))
                {
                    try self.emitTokenWithTrivia(child.token, "test", false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .bench_introducer or
                    (tok_kind == .ident and std.mem.eql(u8, self.getTokenLexeme(child.token), "bench")))
                {
                    try self.emitTokenWithTrivia(child.token, "bench", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .param_list) {
                try self.doc_arena.emitText(" ");
                try self.formatParamList(child_id);
            } else if (child.kind == .return_type) {
                try self.formatReturnTypeWithOptions(child_id, true);
            } else if (child.kind == .block) {
                try self.doc_arena.emitText(" ");
                try self.formatBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Returns whether `cst_id` is an `.if_expr` using the fat-arrow `if cond => a else b` form (`ADR-24D`).
    fn isFatArrowIfCst(self: *const CstFormatter, cst_id: CstNodeIndex) bool {
        if (self.cst_arena.getNode(cst_id).kind != .if_expr) return false;
        return self.hasDirectTokenKind(cst_id, .fat_arrow);
    }

    /// Returns whether `expr_id` is a delimited/block-headed expression that hugs `=` in `= expr;`.
    fn isHuggedFnBodyExpr(self: *const CstFormatter, expr_id: CstNodeIndex) bool {
        return switch (self.cst_arena.getNode(expr_id).kind) {
            .block,
            .match_expr,
            .struct_lit_expr,
            .view_block_expr,
            .with_expr,
            .for_stmt,
            .while_stmt,
            .loop_expr,
            .array_expr,
            .call_expr,
            .closure_expr,
            => true,
            .if_expr => !self.isFatArrowIfCst(expr_id),
            else => false,
        };
    }

    /// Formats a `.fn_expr_body` node (` => expr;` inline when `<= 100` cols, or indented on break, `ADR-26A`).
    fn formatFnExprBody(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var intro_tok: TokenIndex = .none;
        var intro_glyph: []const u8 = "=>";
        var semi_tok: TokenIndex = .none;
        var expr_id: ?CstNodeIndex = null;

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (self.isZeroLengthCommentCarrierLeaf(child)) {
                if (!child.token.isNone()) {
                    try self.flushUnconsumedCommentsInRange(child.token.asInt(), child.token.asInt() + 1, true);
                }
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if ((tok_kind == .fat_arrow or tok_kind == .eq) and intro_tok.isNone()) {
                    intro_tok = child.token;
                    intro_glyph = if (tok_kind == .fat_arrow) "=>" else "=";
                    continue;
                } else if (tok_kind == .semi) {
                    semi_tok = child.token;
                    continue;
                }
            }
            if (expr_id == null) {
                expr_id = child_id;
            }
        }

        if (!intro_tok.isNone()) {
            try self.doc_arena.emitText(" ");
            try self.emitTokenWithTrivia(intro_tok, intro_glyph, false);
        }

        if (expr_id) |body_expr_id| {
            const first_expr_tok = self.findFirstTokenInSubtree(body_expr_id);
            const has_user_break = !first_expr_tok.isNone() and
                self.token_meta[first_expr_tok.asInt()].has_leading_newline;

            if (self.isHuggedFnBodyExpr(body_expr_id) and !has_user_break) {
                try self.doc_arena.emitText(" ");
                try self.formatNode(body_expr_id);
                if (!semi_tok.isNone()) {
                    try self.emitTokenWithTrivia(semi_tok, ";", false);
                } else {
                    try self.doc_arena.emitText(";");
                }
                return;
            }

            const mode: GroupMode = if (has_user_break) .force_break else .auto_fit;
            _ = try self.doc_arena.beginGroup(mode);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            try self.doc_arena.emitLine();
            if (self.isFatArrowIfCst(body_expr_id)) {
                self.is_direct_fn_expr_body_if = true;
            }
            defer self.is_direct_fn_expr_body_if = false;
            try self.formatNode(body_expr_id);
            if (!semi_tok.isNone()) {
                if (self.hasUnconsumedLeadingComments(semi_tok)) {
                    try self.emitLeadingTrivia(semi_tok, false);
                }
                self.token_meta[semi_tok.asInt()].is_token_emitted = true;
            }
            try self.doc_arena.emitText(";");
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.endGroup();
            if (!semi_tok.isNone()) {
                try self.emitTrailingTrivia(semi_tok);
            }
            return;
        }

        if (!semi_tok.isNone()) {
            try self.emitTokenWithTrivia(semi_tok, ";", false);
        } else {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a `.fn_sig` node (`name[T](params) -> Ret where …`), stripping redundant `-> unit`.
    fn formatFnSig(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatFnSigWithOptions(node_idx, true);
    }

    /// Formats a `.fn_sig` node, stripping `-> unit` when `is_unit_strip_allowed` is `true` (`false` on `subscript`).
    fn formatFnSigWithOptions(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        is_unit_strip_allowed: bool,
    ) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                try self.emitTokenWithTrivia(child.token, null, false);
            } else if (child.kind == .type_params) {
                try self.formatTypeParams(child_id);
            } else if (child.kind == .param_list) {
                try self.formatParamList(child_id);
            } else if (child.kind == .return_type) {
                try self.formatReturnTypeWithOptions(child_id, is_unit_strip_allowed);
            } else if (child.kind == .where_clause) {
                try self.formatWhereClause(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Returns whether `colon_tok` + `type_node_id` is a comment-free `: unit` return annotation (`DR-29`).
    fn isStrippableUnitReturnPair(
        self: *const CstFormatter,
        colon_tok: TokenIndex,
        type_node_id: CstNodeIndex,
    ) bool {
        if (colon_tok.isNone() or colon_tok.asInt() >= self.token_meta.len) return false;
        const type_node = self.cst_arena.getNode(type_node_id);
        if (type_node.kind != .prim_type_node or type_node.subtree_size != 1 or type_node.token.isNone()) {
            return false;
        }
        if (!std.mem.eql(u8, self.getTokenLexeme(type_node.token), "unit")) return false;
        if (self.hasUnconsumedLeadingComments(colon_tok)) return false;
        const colon_meta = self.token_meta[colon_tok.asInt()];
        if (!colon_meta.is_trailing_consumed and colon_meta.has_trailing_comments) return false;
        if (self.hasUnconsumedLeadingComments(type_node.token)) return false;
        return true;
    }

    /// Marks a stripped `: unit` token pair as consumed while preserving any trailing comment on `unit`.
    fn consumeStrippedUnitReturnPair(
        self: *CstFormatter,
        colon_tok: TokenIndex,
        type_node_id: CstNodeIndex,
    ) !void {
        const unit_tok = self.cst_arena.getNode(type_node_id).token;
        self.token_meta[colon_tok.asInt()].is_token_emitted = true;
        self.token_meta[colon_tok.asInt()].is_leading_consumed = true;
        self.token_meta[colon_tok.asInt()].is_trailing_consumed = true;
        if (!unit_tok.isNone() and unit_tok.asInt() < self.token_meta.len) {
            self.token_meta[unit_tok.asInt()].is_token_emitted = true;
            self.token_meta[unit_tok.asInt()].is_leading_consumed = true;
            try self.emitTrailingTrivia(unit_tok);
        }
    }

    /// Returns whether `callable_id` (`.fn_type`, `.closure_type`, or `own` `.mode_type`) carries a return type.
    fn hasNonStrippableCallableReturnType(self: *const CstFormatter, callable_id: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(callable_id);
        if (node.subtree_size <= 1) return false;
        if (node.kind == .mode_type) {
            const first_tok = self.findFirstTokenInSubtree(callable_id);
            if (first_tok.isNone() or self.token_buffer.getToken(first_tok).kind != .kw_own) return false;
            const end_idx: usize = callable_id.asInt() + node.subtree_size;
            var cursor: usize = callable_id.asInt() + 1;
            while (cursor < end_idx) {
                const child_id = CstNodeIndex.fromInt(@intCast(cursor));
                const child = self.cst_arena.getNode(child_id);
                if (child.kind == .closure_type or child.kind == .fn_type) {
                    return self.hasNonStrippableCallableReturnType(child_id);
                }
                cursor += @max(@as(usize, 1), child.subtree_size);
            }
            return false;
        }
        if (node.kind != .fn_type and node.kind != .closure_type) return false;

        const end_idx: usize = callable_id.asInt() + node.subtree_size;
        var has_closed_params = false;
        var pipe_count: u8 = 0;
        var cursor: usize = callable_id.asInt() + 1;
        while (cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .return_type) return true;
            if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (node.kind == .fn_type and tok_kind == .rparen) {
                    has_closed_params = true;
                } else if (node.kind == .closure_type and tok_kind == .pipepipe) {
                    has_closed_params = true;
                } else if (node.kind == .closure_type and tok_kind == .pipe) {
                    pipe_count +|= 1;
                    if (pipe_count >= 2) has_closed_params = true;
                } else if (has_closed_params and tok_kind == .colon) {
                    return true;
                }
            }
            cursor += @max(@as(usize, 1), child.subtree_size);
        }
        return false;
    }

    /// Opens a steerable 1-element `(` group identical to Pass 2's `.tuple_type` / `.tuple_pat` layout.
    fn beginSteerableParenWrap(self: *CstFormatter, is_trailing_aware: bool) !void {
        try self.doc_arena.emitText("(");
        const group_idx = try self.doc_arena.beginGroup(.auto_fit);
        if (is_trailing_aware) {
            try self.trailing_aware_param_groups.append(self.allocator, group_idx);
        }
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);
    }

    /// Closes a steerable 1-element `)` group opened by `beginSteerableParenWrap`.
    fn endSteerableParenWrap(self: *CstFormatter) !void {
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.endGroup();
        try self.doc_arena.emitText(")");
    }

    /// Formats a return-position `Type` node, canonically grouping `: (fn(A): B)` / `: (own |A|: B)` without oscillation.
    fn formatReturnTargetTypeNode(self: *CstFormatter, type_id: CstNodeIndex) anyerror!void {
        const type_node = self.cst_arena.getNode(type_id);
        if (self.hasNonStrippableCallableReturnType(type_id)) {
            const first_tok = self.findFirstTokenInSubtree(type_id);
            if (!first_tok.isNone()) {
                try self.emitLeadingTrivia(first_tok, false);
            }
            try self.beginSteerableParenWrap(true);
            try self.formatTypeNode(type_id);
            try self.endSteerableParenWrap();
            return;
        }
        // Unwrap redundant outer `(fn())` parens when an inner callable has NO return type so `: (fn())` == `: fn()`:
        if (type_node.kind == .tuple_type) {
            var tup_children: std.ArrayList(CstNodeIndex) = .empty;
            defer tup_children.deinit(self.allocator);
            try self.collectDirectChildren(type_id, &tup_children);
            if (tup_children.items.len == 3) {
                const open_c = self.cst_arena.getNode(tup_children.items[0]);
                const inner_id = tup_children.items[1];
                const close_c = self.cst_arena.getNode(tup_children.items[2]);
                const inner_kind = self.cst_arena.getNode(inner_id).kind;
                const is_bare_callable = inner_kind == .fn_type or inner_kind == .closure_type or
                    (inner_kind == .mode_type and self.hasCallableTail(inner_id));
                if (is_bare_callable and
                    !self.hasNonStrippableCallableReturnType(inner_id) and
                    open_c.subtree_size == 1 and !open_c.token.isNone() and
                    close_c.subtree_size == 1 and !close_c.token.isNone() and
                    self.token_buffer.getToken(open_c.token).kind == .lparen and
                    self.token_buffer.getToken(close_c.token).kind == .rparen and
                    !self.token_buffer.getToken(close_c.token).flags.is_synthesized and
                    !self.hasUnconsumedCommentsInTokenRange(open_c.token.asInt(), close_c.token.asInt(), true, true))
                {
                    try self.emitLeadingTrivia(open_c.token, false);
                    self.token_meta[open_c.token.asInt()].is_token_emitted = true;
                    try self.formatTypeNode(inner_id);
                    self.token_meta[close_c.token.asInt()].is_token_emitted = true;
                    try self.emitTrailingTrivia(close_c.token);
                    return;
                }
            }
            self.is_next_delimited_trailing_aware = true;
        }
        try self.formatNode(type_id);
    }

    /// Formats a `.return_type` node (`: Type`), omitting redundant `: unit` on `fn`/`trait`/`impl`/`test`/`bench`.
    fn formatReturnType(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatReturnTypeWithOptions(node_idx, true);
    }

    /// Formats a `.return_type` node, stripping `: unit` when `is_unit_strip_allowed` is `true`.
    fn formatReturnTypeWithOptions(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        is_unit_strip_allowed: bool,
    ) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        if (is_unit_strip_allowed and children.items.len == 2) {
            const first_child = self.cst_arena.getNode(children.items[0]);
            if (first_child.subtree_size == 1 and !first_child.token.isNone() and
                self.token_buffer.getToken(first_child.token).kind == .colon and
                self.isStrippableUnitReturnPair(first_child.token, children.items[1]))
            {
                try self.consumeStrippedUnitReturnPair(first_child.token, children.items[1]);
                return;
            }
        }

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (self.isTypeCstNode(child_id)) {
                try self.formatReturnTargetTypeNode(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.param_list` node (including `/`, `*` zone separators and `...` variadics, `DR-22` §3.4).
    fn formatParamList(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        self.is_next_delimited_trailing_aware = true;
        try self.formatSteerableDelimitedList(node_idx, null, .lparen, .rparen, "(", ")", false);
    }

    /// Formats a single `.fn_param` node (`[var] [&[mut] | own] self` or `[var] name: Type [= default]`).
    fn formatFnParam(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingInlineAttributes(children.items);
        var idx: usize = start_idx;
        while (idx < children.items.len) : (idx += 1) {
            const child_id = children.items[idx];
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_var or tok_kind == .kw_mut or tok_kind == .kw_own or
                    tok_kind == .kw_let or tok_kind == .kw_comptime)
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .ident and idx > 0) {
                    const prev_child = self.cst_arena.getNode(children.items[idx - 1]);
                    const is_after_colon = prev_child.subtree_size == 1 and !prev_child.token.isNone() and
                        self.token_buffer.getToken(prev_child.token).kind == .colon;
                    try self.emitTokenWithTrivia(child.token, null, false);
                    if (is_after_colon and idx + 1 < children.items.len) {
                        try self.doc_arena.emitText(" ");
                    }
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.type_params` generic parameter list (`[T: Bound1 + Bound2, const N: usize]`).
    fn formatTypeParams(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        self.in_type_context += 1;
        defer self.in_type_context -= 1;
        try self.formatSteerableDelimitedList(
            node_idx,
            .type_param,
            .lbracket,
            .rbracket,
            "[",
            "]",
            false,
        );
    }

    /// Formats a single `.type_param` node (`T: Bound1 + Bound2 = Default` or `const N: usize`).
    fn formatTypeParam(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_const) {
                    try self.emitTokenWithTrivia(child.token, "const", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .plus or tok_kind == .amp or tok_kind == .pipe) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.where_clause` node (` where T: Bound1 + Bound2, U: Bound3`).
    fn formatWhereClause(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        self.in_type_context += 1;
        defer self.in_type_context -= 1;
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        try self.doc_arena.emitText(" ");
        var pred_count: usize = 0;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_where) {
                    try self.emitTokenWithTrivia(child.token, "where", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma) {
                    try self.emitTokenWithTrivia(child.token, ",", false);
                }
            } else if (child.kind == .where_pred) {
                if (pred_count > 0) {
                    try self.doc_arena.emitText(" ");
                }
                try self.formatWherePred(child_id);
                pred_count += 1;
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.where_pred` node (`T: Bound1 + Bound2`).
    fn formatWherePred(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .plus) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "+", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.type_args` list (`[T, U]`).
    fn formatTypeArgs(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatSteerableDelimitedList(node_idx, null, .lbracket, .rbracket, "[", "]", false);
    }

    /// Extracts the underlying token when `elem_id` is a bare `/` or `*` parameter zone barrier.
    fn extractZoneBarrierToken(
        self: *const CstFormatter,
        elem_id: CstNodeIndex,
        expected_kind: TokenKind,
    ) ?TokenIndex {
        const elem_node = self.cst_arena.getNode(elem_id);
        if (elem_node.subtree_size == 1) {
            if (self.shouldSkipLeaf(elem_node)) return null;
            return if (self.token_buffer.getToken(elem_node.token).kind == expected_kind)
                elem_node.token
            else
                null;
        }
        if (elem_node.kind != .param_zone_sep) return null;
        const end_idx: usize = elem_id.asInt() + elem_node.subtree_size;
        var found_tok: TokenIndex = .none;
        var idx: usize = elem_id.asInt() + 1;
        while (idx < end_idx) : (idx += 1) {
            const sub = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
            if (sub.subtree_size == 1 and !self.shouldSkipLeaf(sub)) {
                if (!found_tok.isNone()) return null;
                found_tok = sub.token;
            }
        }
        if (found_tok.isNone()) return null;
        return if (self.token_buffer.getToken(found_tok).kind == expected_kind) found_tok else null;
    }

    /// Formats a steerable comma-separated list (`()`, `[]`, `{}`) with `if_break(",", "")`.
    fn formatSteerableDelimitedList(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        expected_elem_kind: ?CstNodeKind,
        open_kind: TokenKind,
        close_kind: TokenKind,
        open_str: []const u8,
        close_str: []const u8,
        has_flat_inner_padding: bool,
    ) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const is_trailing_aware = self.is_next_delimited_trailing_aware;
        self.is_next_delimited_trailing_aware = false;

        var open_pos: ?usize = null;
        var close_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == open_kind and open_pos == null) open_pos = idx;
                if (tok_kind == close_kind) close_pos = idx;
            }
        }

        if (open_pos == null or close_pos == null or close_pos.? <= open_pos.?) {
            try self.formatGenericChildren(node_idx);
            return;
        }

        const op_idx = open_pos.?;
        const cl_idx = close_pos.?;

        // Emit any prefix children before `open_kind`:
        for (children.items[0..op_idx]) |prefix_id| {
            try self.formatNode(prefix_id);
        }

        const open_tok = self.cst_arena.getNode(children.items[op_idx]).token;
        const close_tok = self.cst_arena.getNode(children.items[cl_idx]).token;

        const ElemWithSep = struct {
            elem_id: CstNodeIndex,
            comma_tok: TokenIndex = .none,
        };
        var elements: std.ArrayList(ElemWithSep) = .empty;
        defer elements.deinit(self.allocator);
        var has_trailing_comma = false;

        for (children.items[op_idx + 1 .. cl_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .comma) {
                    has_trailing_comma = true;
                    if (elements.items.len > 0) {
                        elements.items[elements.items.len - 1].comma_tok = child.token;
                    }
                    continue;
                }
            }
            if (expected_elem_kind) |exp_k| {
                if (child.kind != exp_k) continue;
            }
            has_trailing_comma = false;
            try elements.append(self.allocator, .{ .elem_id = child_id });
        }

        if (elements.items.len == 0) {
            try self.formatEmptyContainer(open_tok, close_tok, open_str, close_str);
            return;
        }

        const node_kind_opt: ?CstNodeKind = if (node_idx.asInt() < self.cst_arena.countNodes())
            self.cst_arena.getNode(node_idx).kind
        else
            null;
        const is_call_node = (node_kind_opt == .call_expr);
        if (is_call_node and elements.items.len == 1 and
            self.isHuggedSingleClosureCallArg(
                elements.items[0].elem_id,
                open_tok,
                close_tok,
                has_trailing_comma,
            ))
        {
            try self.emitTokenWithTrivia(open_tok, open_str, false);
            try self.formatCallArg(elements.items[0].elem_id);
            try self.emitTokenWithTrivia(close_tok, close_str, false);
            return;
        }

        try self.emitTokenLeadingAndGlyph(open_tok, open_str, false);
        const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
        const list_group_idx = try self.doc_arena.beginGroup(group_mode);
        if (is_trailing_aware and group_mode == .auto_fit) {
            try self.trailing_aware_param_groups.append(self.allocator, list_group_idx);
        }
        try self.emitTrailingTrivia(open_tok);
        if (has_flat_inner_padding) {
            try self.doc_arena.emitLine();
        } else {
            try self.doc_arena.emitSoftLine();
        }
        try self.doc_arena.beginIndent(INDENT_SPACES);

        const is_index_brackets = (node_kind_opt == .index_expr);
        if (is_index_brackets) {
            self.index_bracket_depth += 1;
        }
        defer if (is_index_brackets) {
            self.index_bracket_depth -= 1;
        };

        const is_param_list = (node_kind_opt == .param_list);
        var elem_i: usize = 0;
        while (elem_i < elements.items.len) : (elem_i += 1) {
            const entry = elements.items[elem_i];

            // Coalesce adjacent `/, *,` parameter zone barriers onto one line when comment-free:
            if (is_param_list and elem_i + 1 < elements.items.len) {
                if (self.extractZoneBarrierToken(entry.elem_id, .slash)) |slash_tok| {
                    if (self.extractZoneBarrierToken(elements.items[elem_i + 1].elem_id, .star)) |star_tok| {
                        if (!self.hasUnconsumedCommentsInTokenRange(slash_tok.asInt(), star_tok.asInt(), true, true)) {
                            try self.formatNode(entry.elem_id);
                            if (!entry.comma_tok.isNone()) {
                                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
                                self.token_meta[entry.comma_tok.asInt()].is_leading_consumed = true;
                                self.token_meta[entry.comma_tok.asInt()].is_trailing_consumed = true;
                            }
                            try self.doc_arena.emitText(", ");
                            continue;
                        }
                    }
                }
            }

            try self.formatNode(entry.elem_id);
            if (!entry.comma_tok.isNone()) {
                try self.emitLeadingTrivia(entry.comma_tok, false);
                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
            }
            if (elem_i + 1 < elements.items.len) {
                try self.doc_arena.emitText(",");
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
                try self.doc_arena.emitLine();
            } else {
                const elem_node = self.cst_arena.getNode(entry.elem_id);
                const is_variadic_or_slice_rest = elem_node.kind == .variadic_param or
                    (node_kind_opt == .slice_pat and
                        ((!elem_node.token.isNone() and
                            elem_node.subtree_size == 1 and
                            self.token_buffer.getToken(elem_node.token).kind == .dotdot) or
                            self.hasDirectTokenKind(entry.elem_id, .dotdot)));
                const is_paren_or_tuple = (node_kind_opt == .tuple_or_paren_expr or
                    node_kind_opt == .tuple_type or
                    node_kind_opt == .tuple_pat);
                if (is_variadic_or_slice_rest) {
                    // Never emit a trailing comma after `...` variadic param or `.slice_pat` `..` rest pattern.
                } else if (is_paren_or_tuple and elements.items.len == 1) {
                    if (has_trailing_comma) {
                        try self.doc_arena.emitText(",");
                    }
                } else {
                    try self.doc_arena.emitIfBreak(",", "");
                }
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
            }
        }

        if (!close_tok.isNone()) {
            const close_meta = self.token_meta[close_tok.asInt()];
            if (!close_meta.is_leading_consumed and close_meta.has_leading_comments) {
                try self.doc_arena.emitHardLine();
                try self.emitLeadingTrivia(close_tok, true);
            }
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        if (has_flat_inner_padding) {
            try self.doc_arena.emitLine();
        } else {
            try self.doc_arena.emitSoftLine();
        }
        try self.doc_arena.endGroup();
        try self.emitTokenWithTrivia(close_tok, close_str, false);
    }

    /// Formats a `.block` CST node (`{ stmts… [tail_expr] }` or `unsafe { … }` / `comptime { … }`).
    fn formatBlock(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        // Check for prefix `comptime` / `unsafe` / `async` block wrapper (with optional attributes/trailing `;`):
        var inner_block_pos: ?usize = null;
        var wrapper_kw_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .block and inner_block_pos == null) {
                inner_block_pos = idx;
            } else if (child.subtree_size == 1 and !child.token.isNone() and inner_block_pos == null) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_comptime or tok_kind == .kw_unsafe or tok_kind == .kw_async) {
                    wrapper_kw_pos = idx;
                }
            }
        }
        if (wrapper_kw_pos != null and inner_block_pos != null and wrapper_kw_pos.? < inner_block_pos.?) {
            const blk_idx = inner_block_pos.?;
            const kw_tok = self.cst_arena.getNode(children.items[wrapper_kw_pos.?]).token;
            const is_stacked_wrapper_attr = !kw_tok.isNone() and
                (self.token_meta[kw_tok.asInt()].has_leading_newline or
                    self.hasUnconsumedLeadingComments(kw_tok));
            const start_idx = if (is_stacked_wrapper_attr)
                try self.formatLeadingStackedAttributes(children.items[0..blk_idx])
            else
                try self.formatLeadingInlineAttributes(children.items[0..blk_idx]);
            for (children.items[start_idx..blk_idx]) |prefix_id| {
                const prefix = self.cst_arena.getNode(prefix_id);
                if (prefix.subtree_size == 1 and !prefix.token.isNone()) {
                    try self.emitTokenWithTrivia(prefix.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.formatNode(prefix_id);
                }
            }
            try self.formatBlock(children.items[blk_idx]);
            for (children.items[blk_idx + 1 ..]) |suffix_id| {
                const suffix = self.cst_arena.getNode(suffix_id);
                if (suffix.subtree_size == 1 and !suffix.token.isNone() and
                    self.token_buffer.getToken(suffix.token).kind == .semi)
                {
                    if (self.hasUnconsumedLeadingComments(suffix.token)) {
                        if (!self.hasTrailingNewlineInstruction()) {
                            try self.doc_arena.emitHardLine();
                        }
                        try self.emitLeadingTrivia(suffix.token, false);
                    }
                    self.token_meta[suffix.token.asInt()].is_token_emitted = true;
                    try self.emitTrailingTrivia(suffix.token);
                } else {
                    try self.formatNode(suffix_id);
                }
            }
            return;
        }

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }

        if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
            try self.formatGenericChildren(node_idx);
            return;
        }

        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;
        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;

        if (lb_idx > 0) {
            const is_stacked_block_attr = !open_brace_tok.isNone() and
                (self.token_meta[open_brace_tok.asInt()].has_leading_newline or
                    self.hasUnconsumedLeadingComments(open_brace_tok));
            if (is_stacked_block_attr) {
                _ = try self.formatLeadingStackedAttributes(children.items[0..lb_idx]);
            } else {
                _ = try self.formatLeadingInlineAttributes(children.items[0..lb_idx]);
            }
        }

        // Filter out standalone `.empty_stmt` and bare `.semi` tokens while flushing their comments:
        var real_stmts: std.ArrayList(CstNodeIndex) = .empty;
        defer real_stmts.deinit(self.allocator);

        for (children.items[lb_idx + 1 .. rb_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .empty_stmt or
                (child.subtree_size == 1 and !child.token.isNone() and
                    self.token_buffer.getToken(child.token).kind == .semi))
            {
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const rec = self.token_buffer.getToken(child.token);
                if (rec.kind == .invalid_token and rec.flags.is_synthesized) {
                    continue;
                }
            }
            try real_stmts.append(self.allocator, child_id);
        }

        if (real_stmts.items.len == 0) {
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
            return;
        }

        self.container_depth += 1;
        defer self.container_depth -= 1;
        try self.emitTokenWithTrivia(open_brace_tok, "{", false);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();

        var stmt_i: usize = 0;
        var prev_end_tok: u32 = open_brace_tok.asInt() + 1;
        while (stmt_i < real_stmts.items.len) {
            const stmt_id = real_stmts.items[stmt_i];
            const first_tok = self.findFirstTokenInSubtree(stmt_id);
            if (!first_tok.isNone() and first_tok.asInt() > prev_end_tok) {
                try self.flushUnconsumedCommentsInRange(prev_end_tok, first_tok.asInt(), true);
            }

            if (stmt_i > 0) {
                if (self.hasNodeLeadingBlankLine(stmt_id) or self.hasNodeDocComment(stmt_id)) {
                    try self.doc_arena.emitBlankLine();
                } else {
                    try self.doc_arena.emitHardLine();
                }
            }

            if (try self.tryEmitSuppressedSiblingSpan(real_stmts.items, &stmt_i)) {
                const last_emitted = real_stmts.items[stmt_i - 1];
                const last_t = self.findLastTokenInSubtree(last_emitted);
                if (!last_t.isNone()) prev_end_tok = last_t.asInt() + 1;
                continue;
            }

            try self.emitStartAnchorIfTarget(stmt_id);
            try self.formatNode(stmt_id);
            const next_stmt_tok: TokenIndex = if (stmt_i + 1 < real_stmts.items.len)
                self.findFirstTokenInSubtree(real_stmts.items[stmt_i + 1])
            else
                close_brace_tok;
            try self.emitEndAnchorIfTarget(stmt_id, next_stmt_tok);
            const last_t = self.findLastTokenInSubtree(stmt_id);
            if (!last_t.isNone()) prev_end_tok = last_t.asInt() + 1;
            stmt_i += 1;
        }

        if (!close_brace_tok.isNone() and close_brace_tok.asInt() > prev_end_tok) {
            try self.flushUnconsumedCommentsInRange(prev_end_tok, close_brace_tok.asInt(), true);
        }
        try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Formats a `.local_decl_stmt` (`[@state] (let | var) pat [: Type] [= expr [else { … }]];`).
    fn formatLocalDeclStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var attr_end: usize = 0;
        var is_inline_attr_eligible = true;
        while (attr_end < children.items.len and
            self.cst_arena.getNode(children.items[attr_end]).kind == .attribute) : (attr_end += 1)
        {
            const attr_id = children.items[attr_end];
            if (self.hasDirectTokenKind(attr_id, .lparen)) {
                is_inline_attr_eligible = false;
            }
            const first_tok = self.findFirstTokenInSubtree(attr_id);
            const last_tok = self.findLastTokenInSubtree(attr_id);
            if (!first_tok.isNone() and !last_tok.isNone() and
                (self.token_meta[last_tok.asInt()].has_trailing_comments or
                    self.hasUnconsumedCommentsInTokenRange(first_tok.asInt(), last_tok.asInt(), true, true)))
            {
                is_inline_attr_eligible = false;
            }
        }
        if (attr_end > 0 and attr_end < children.items.len) {
            const after_tok = self.findFirstTokenInSubtree(children.items[attr_end]);
            if (after_tok.isNone() or
                self.token_meta[after_tok.asInt()].has_leading_newline or
                self.hasUnconsumedLeadingComments(after_tok))
            {
                is_inline_attr_eligible = false;
            }
        }
        const start_idx = if (attr_end > 0 and is_inline_attr_eligible)
            try self.formatLeadingInlineAttributes(children.items)
        else
            try self.formatLeadingStackedAttributes(children.items);

        var has_decl_kw = false;
        var has_emitted_semi = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (child.kind == .local_decl_introducer or
                    tok_kind == .kw_let or
                    tok_kind == .kw_var or
                    tok_kind == .kw_const)
                {
                    has_decl_kw = true;
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_mut) {
                    try self.emitTokenWithTrivia(child.token, "mut", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (has_decl_kw and !has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a `.loop_label` CST node (`^label` on loops/`match` and `break ^label` / `continue ^label`).
    fn formatLoopLabel(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                try self.emitTokenWithTrivia(child.token, null, false);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.return_stmt`, `.break_stmt`, or `.continue_stmt` with a guaranteed `;`.
    fn formatJumpStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatJumpCore(node_idx, true);
    }

    /// Formats an expression-position `.diverging_expr` (`return`, `break`, `continue`) without `;`.
    fn formatDivergingExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatJumpCore(node_idx, false);
    }

    /// Shared jump formatter for statement (`require_semi = true`) and expression (`false`) positions.
    fn formatJumpCore(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        has_required_semi: bool,
    ) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_emitted_semi = false;
        var has_emitted_kw = false;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (!has_emitted_kw and (tok_kind == .kw_return or tok_kind == .kw_break or
                    tok_kind == .kw_continue or tok_kind == .kw_yield))
                {
                    has_emitted_kw = true;
                    try self.emitTokenWithTrivia(child.token, null, false);
                    const has_payload = (idx + 1 < children.items.len and
                        !(self.cst_arena.getNode(children.items[idx + 1]).subtree_size == 1 and
                            !self.cst_arena.getNode(children.items[idx + 1]).token.isNone() and
                            self.token_buffer.getToken(self.cst_arena.getNode(children.items[idx + 1]).token).kind == .semi));
                    if (has_payload) {
                        try self.doc_arena.emitText(" ");
                    }
                } else if (tok_kind == .semi) {
                    if (has_required_semi) {
                        try self.emitTokenWithTrivia(child.token, ";", false);
                        has_emitted_semi = true;
                    }
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .loop_label) {
                try self.formatLoopLabel(child_id);
                const has_following_expr = (idx + 1 < children.items.len and
                    !(self.cst_arena.getNode(children.items[idx + 1]).subtree_size == 1 and
                        !self.cst_arena.getNode(children.items[idx + 1]).token.isNone() and
                        self.token_buffer.getToken(self.cst_arena.getNode(children.items[idx + 1]).token).kind == .semi));
                if (has_following_expr) {
                    try self.doc_arena.emitText(" ");
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        // Only emit trailing `;` when `node_idx` is a statement (not `diverging_expr`):
        if (has_required_semi and !has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Formats a `.defer_stmt` (`defer SimpleCleanupStmt;`, `defer { … }`, or `errdefer |err| …`, `ADR-32C`).
    fn formatDeferStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_block_body = false;
        var has_emitted_semi = false;
        var pipe_count: usize = 0;

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (child.kind == .defer_introducer or tok_kind == .kw_defer or tok_kind == .kw_errdefer) {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .pipe) {
                    pipe_count += 1;
                    try self.emitTokenWithTrivia(child.token, "|", false);
                    if (pipe_count == 2) {
                        try self.doc_arena.emitText(" ");
                    }
                } else if (pipe_count == 1 and tok_kind == .kw_var) {
                    try self.emitTokenWithTrivia(child.token, "var", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .semi) {
                    if (has_block_body or has_emitted_semi) {
                        if (self.hasUnconsumedLeadingComments(child.token)) {
                            if (!self.hasTrailingNewlineInstruction()) {
                                try self.doc_arena.emitHardLine();
                            }
                            try self.emitLeadingTrivia(child.token, false);
                        }
                        self.token_meta[child.token.asInt()].is_token_emitted = true;
                        try self.emitTrailingTrivia(child.token);
                    } else {
                        try self.emitTokenWithTrivia(child.token, ";", false);
                        has_emitted_semi = true;
                    }
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .block) {
                if (try self.tryUnwrapSingleStmtDeferBlock(child_id)) {
                    has_emitted_semi = true;
                } else {
                    has_block_body = true;
                    try self.formatBlock(child_id);
                }
            } else {
                try self.formatNode(child_id);
                // Guard against double `;;` when `body_node` is a statement that already emitted `;`:
                switch (child.kind) {
                    .assign_stmt,
                    .expr_stmt,
                    .local_decl_stmt,
                    .return_stmt,
                    .break_stmt,
                    .continue_stmt,
                    .yield_stmt,
                    => has_emitted_semi = true,
                    else => {},
                }
            }
        }
        if (!has_block_body and !has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Returns the column offset at the current `DocArena` cursor since the start of the active line.
    fn measureCurrentLinePrefixWidth(self: *const CstFormatter) u32 {
        var line_text_width: u32 = 0;
        const insts = self.doc_arena.instructions.items;
        var idx: usize = insts.len;
        while (idx > 0) {
            idx -= 1;
            const inst = insts[idx];
            switch (inst.op) {
                .hard_line, .blank_line, .verbatim_text, .multiline_string => break,
                .text => line_text_width +|= @intCast(measureSourceColumns(self.doc_arena.getTextSlice(inst))),
                .line, .if_break => line_text_width +|= inst.flat_width,
                else => {},
            }
        }
        return self.doc_arena.current_indent +| line_text_width;
    }

    /// Returns whether `tok_kind` cannot begin a braceless `defer SimpleCleanupStmt;` (`DR-32` `ADR-32C`).
    fn isForbiddenBracelessDeferStartToken(tok_kind: TokenKind) bool {
        return switch (tok_kind) {
            .kw_if,
            .kw_match,
            .kw_for,
            .kw_while,
            .kw_loop,
            .kw_with,
            .kw_return,
            .kw_break,
            .kw_continue,
            .kw_yield,
            .kw_let,
            .kw_var,
            .kw_const,
            .kw_defer,
            .kw_errdefer,
            .kw_unsafe,
            .kw_comptime,
            .kw_async,
            .caret,
            .lbrace,
            => true,
            else => false,
        };
    }

    /// Returns whether `expr_id` is a call or call-recovery cleanup expression valid in braceless `defer`.
    fn isSimpleCleanupCallExprCst(self: *const CstFormatter, expr_id: CstNodeIndex) bool {
        if (self.isBlockBodiedStmtCst(expr_id)) return false;
        const first_tok = self.findFirstTokenInSubtree(expr_id);
        if (first_tok.isNone()) return false;
        if (isForbiddenBracelessDeferStartToken(self.token_buffer.getToken(first_tok).kind)) return false;

        const expr_node = self.cst_arena.getNode(expr_id);
        return switch (expr_node.kind) {
            .call_expr => true,
            .postfix_await_expr, .postfix_try_expr => blk_post: {
                const end_idx: usize = expr_id.asInt() + expr_node.subtree_size;
                var child_cursor: usize = expr_id.asInt() + 1;
                while (child_cursor < end_idx) {
                    const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size > 1) {
                        break :blk_post self.isSimpleCleanupCallExprCst(child_id);
                    }
                    child_cursor += 1;
                }
                break :blk_post false;
            },
            .infix_expr => blk_infix: {
                var has_recovery_kw = false;
                var lhs_child: CstNodeIndex = .none;
                const end_idx: usize = expr_id.asInt() + expr_node.subtree_size;
                var child_cursor: usize = expr_id.asInt() + 1;
                while (child_cursor < end_idx) {
                    const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                        const tk = self.token_buffer.getToken(child.token).kind;
                        if (tk == .kw_catch or tk == .kw_orelse) has_recovery_kw = true;
                    } else if (child.subtree_size > 1 and lhs_child.isNone()) {
                        lhs_child = child_id;
                    }
                    child_cursor += @max(@as(usize, 1), child.subtree_size);
                }
                break :blk_infix has_recovery_kw and !lhs_child.isNone() and self.isSimpleCleanupCallExprCst(lhs_child);
            },
            else => false,
        };
    }

    /// Returns whether `stmt_id` is a single-statement `SimpleCleanupStmt` eligible for braceless `defer` unwrapping.
    fn isSimpleCleanupStmtCst(self: *const CstFormatter, stmt_id: CstNodeIndex) bool {
        if (self.hasDirectChildKind(stmt_id, .attribute)) return false;
        const first_tok = self.findFirstTokenInSubtree(stmt_id);
        if (first_tok.isNone()) return false;
        if (isForbiddenBracelessDeferStartToken(self.token_buffer.getToken(first_tok).kind)) return false;

        const stmt_node = self.cst_arena.getNode(stmt_id);
        return switch (stmt_node.kind) {
            .assign_stmt => true,
            .expr_stmt => blk_expr_stmt: {
                const end_idx: usize = stmt_id.asInt() + stmt_node.subtree_size;
                var child_cursor: usize = stmt_id.asInt() + 1;
                while (child_cursor < end_idx) {
                    const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !self.shouldSkipLeaf(child) and
                        self.token_buffer.getToken(child.token).kind == .semi)
                    {
                        child_cursor += 1;
                        continue;
                    }
                    if (!self.isZeroLengthCommentCarrierLeaf(child)) {
                        break :blk_expr_stmt self.isSimpleCleanupCallExprCst(child_id);
                    }
                    child_cursor += @max(@as(usize, 1), child.subtree_size);
                }
                break :blk_expr_stmt false;
            },
            else => self.isSimpleCleanupCallExprCst(stmt_id),
        };
    }

    /// Unwraps a comment-free, single-statement `defer { stmt; }` block when it fits in `<= max_line_width` (`ADR-32C`).
    fn tryUnwrapSingleStmtDeferBlock(self: *CstFormatter, block_id: CstNodeIndex) anyerror!bool {
        if (self.range_target != null) return false;
        if (self.hasSubtreeErrorOrSynthTokens(block_id)) return false;
        if (self.hasUnemittedSuppressionUpToNode(block_id)) return false;

        var block_children: std.ArrayList(CstNodeIndex) = .empty;
        defer block_children.deinit(self.allocator);
        try self.collectDirectChildren(block_id, &block_children);
        if (block_children.items.len < 3) return false;

        const first_child = self.cst_arena.getNode(block_children.items[0]);
        const last_child = self.cst_arena.getNode(block_children.items[block_children.items.len - 1]);
        if (first_child.subtree_size != 1 or first_child.token.isNone() or
            last_child.subtree_size != 1 or last_child.token.isNone())
        {
            return false;
        }
        const open_brace_tok = first_child.token;
        const close_brace_tok = last_child.token;
        if (self.token_buffer.getToken(open_brace_tok).kind != .lbrace or
            self.token_buffer.getToken(close_brace_tok).kind != .rbrace)
        {
            return false;
        }
        if (open_brace_tok.asInt() >= close_brace_tok.asInt() or
            close_brace_tok.asInt() >= self.token_meta.len)
        {
            return false;
        }
        if (self.hasUnconsumedLeadingComments(open_brace_tok)) return false;
        if (self.hasUnconsumedCommentsInTokenRange(open_brace_tok.asInt(), close_brace_tok.asInt(), true, true)) {
            return false;
        }
        const close_meta = self.token_meta[close_brace_tok.asInt()];
        if (!close_meta.is_trailing_consumed and close_meta.has_trailing_comments) return false;

        var only_stmt_id: CstNodeIndex = .none;
        for (block_children.items[1 .. block_children.items.len - 1]) |inner_id| {
            const inner_node = self.cst_arena.getNode(inner_id);
            if (inner_node.kind == .empty_stmt or
                (inner_node.subtree_size == 1 and !inner_node.token.isNone() and
                    self.token_buffer.getToken(inner_node.token).kind == .semi))
            {
                continue;
            }
            if (self.isZeroLengthCommentCarrierLeaf(inner_node)) continue;
            if (!only_stmt_id.isNone()) return false;
            only_stmt_id = inner_id;
        }
        if (only_stmt_id.isNone() or !self.isSimpleCleanupStmtCst(only_stmt_id)) return false;

        const prefix_col = self.measureCurrentLinePrefixWidth();
        const meta_lo: usize = open_brace_tok.asInt();
        const meta_hi: usize = close_brace_tok.asInt() + 1;
        const saved_meta = try self.allocator.dupe(TokenTriviaMeta, self.token_meta[meta_lo..meta_hi]);
        defer self.allocator.free(saved_meta);
        const saved_trailing_groups_len = self.trailing_aware_param_groups.items.len;
        const checkpoint = self.doc_arena.saveCheckpoint();

        self.token_meta[open_brace_tok.asInt()].is_token_emitted = true;
        self.token_meta[open_brace_tok.asInt()].is_leading_consumed = true;
        self.token_meta[open_brace_tok.asInt()].is_trailing_consumed = true;

        const trial_group_idx = try self.doc_arena.beginGroup(.auto_fit);
        try self.formatNode(only_stmt_id);
        const only_stmt_kind = self.cst_arena.getNode(only_stmt_id).kind;
        if (only_stmt_kind != .assign_stmt and only_stmt_kind != .expr_stmt) {
            try self.doc_arena.emitText(";");
        }
        try self.doc_arena.endGroup();

        for (block_children.items[1 .. block_children.items.len - 1]) |inner_id| {
            const inner_node = self.cst_arena.getNode(inner_id);
            if (inner_node.subtree_size == 1 and !inner_node.token.isNone() and
                self.token_buffer.getToken(inner_node.token).kind == .semi)
            {
                self.token_meta[inner_node.token.asInt()].is_token_emitted = true;
                self.token_meta[inner_node.token.asInt()].is_leading_consumed = true;
                self.token_meta[inner_node.token.asInt()].is_trailing_consumed = true;
            }
        }
        self.token_meta[close_brace_tok.asInt()].is_token_emitted = true;
        self.token_meta[close_brace_tok.asInt()].is_leading_consumed = true;
        self.token_meta[close_brace_tok.asInt()].is_trailing_consumed = true;

        const stmt_flat_width = self.doc_arena.instructions.items[trial_group_idx].flat_width;
        if (stmt_flat_width != INF_WIDTH and prefix_col +| stmt_flat_width <= self.max_line_width) {
            return true;
        }

        self.doc_arena.restoreCheckpoint(checkpoint);
        self.trailing_aware_param_groups.shrinkRetainingCapacity(saved_trailing_groups_len);
        @memcpy(self.token_meta[meta_lo..meta_hi], saved_meta);
        return false;
    }

    /// Formats an `.assign_stmt` (`lhs = rhs;` or `lhs += rhs;`).
    fn formatAssignStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_emitted_semi = false;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    has_emitted_semi = true;
                } else if (isAssignmentOperatorToken(tok_kind)) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_semi) {
            try self.doc_arena.emitText(";");
        }
    }

    /// Returns whether `cst_id` is a block-bodied control-flow or `comptime` statement CST node.
    fn isBlockBodiedStmtCst(self: *const CstFormatter, cst_id: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(cst_id);
        return switch (node.kind) {
            .if_expr => !self.isFatArrowIfCst(cst_id),
            .match_expr,
            .for_stmt,
            .while_stmt,
            .loop_expr,
            .with_expr,
            .block,
            => true,
            .prefix_expr => blk: {
                if (node.subtree_size <= 1) break :blk false;
                const end_idx: usize = cst_id.asInt() + node.subtree_size;
                var first_child_id: CstNodeIndex = .none;
                var last_child_id: CstNodeIndex = .none;
                var child_cursor: usize = cst_id.asInt() + 1;
                while (child_cursor < end_idx) {
                    const child_id = CstNodeIndex.fromInt(@intCast(child_cursor));
                    const child = self.cst_arena.getNode(child_id);
                    if (!self.shouldSkipLeaf(child)) {
                        if (first_child_id.isNone()) first_child_id = child_id;
                        last_child_id = child_id;
                    }
                    child_cursor += @max(@as(usize, 1), child.subtree_size);
                }
                if (first_child_id.isNone() or last_child_id.isNone()) break :blk false;
                const first_child = self.cst_arena.getNode(first_child_id);
                if (first_child.subtree_size != 1 or first_child.token.isNone()) break :blk false;
                if (self.token_buffer.getToken(first_child.token).kind != .kw_comptime) break :blk false;
                break :blk self.isBlockBodiedStmtCst(last_child_id);
            },
            else => false,
        };
    }

    /// Formats an `.expr_stmt`, stripping redundant `;` on block-bodied control-flow statements.
    fn formatExprStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var expr_child: ?CstNodeIndex = null;
        var semi_tok: TokenIndex = .none;

        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (self.isZeroLengthCommentCarrierLeaf(child)) {
                if (!child.token.isNone()) {
                    try self.flushUnconsumedCommentsInRange(child.token.asInt(), child.token.asInt() + 1, true);
                }
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone() and
                self.token_buffer.getToken(child.token).kind == .semi)
            {
                semi_tok = child.token;
            } else if (expr_child == null) {
                expr_child = child_id;
            }
        }

        if (expr_child) |inner_id| {
            try self.formatNode(inner_id);
            if (self.isBlockBodiedStmtCst(inner_id)) {
                if (!semi_tok.isNone()) {
                    if (self.hasUnconsumedLeadingComments(semi_tok)) {
                        if (!self.hasTrailingNewlineInstruction()) {
                            try self.doc_arena.emitHardLine();
                        }
                        try self.emitLeadingTrivia(semi_tok, false);
                    }
                    self.token_meta[semi_tok.asInt()].is_token_emitted = true;
                    try self.emitTrailingTrivia(semi_tok);
                }
            } else {
                if (!semi_tok.isNone()) {
                    try self.emitTokenWithTrivia(semi_tok, ";", false);
                } else {
                    try self.doc_arena.emitText(";");
                }
            }
        } else if (!semi_tok.isNone()) {
            if (self.hasUnconsumedLeadingComments(semi_tok)) {
                if (!self.hasTrailingNewlineInstruction()) {
                    try self.doc_arena.emitHardLine();
                }
                try self.emitLeadingTrivia(semi_tok, false);
            }
            self.token_meta[semi_tok.asInt()].is_token_emitted = true;
            try self.emitTrailingTrivia(semi_tok);
        }
    }

    /// Returns whether `subtree_idx` contains a braced expression or pattern requiring outer parens.
    fn hasStructLitOrBlockInSubtree(self: *const CstFormatter, subtree_idx: CstNodeIndex) bool {
        const root = self.cst_arena.getNode(subtree_idx);
        const end_idx: usize = subtree_idx.asInt() + root.subtree_size;
        var idx: usize = subtree_idx.asInt();
        while (idx < end_idx) : (idx += 1) {
            const node = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
            if (node.kind == .struct_lit_expr or
                node.kind == .view_block_expr or
                node.kind == .with_expr or
                node.kind == .struct_pat or
                node.kind == .block)
            {
                return true;
            }
            if (node.kind == .contextual_variant_expr or
                node.kind == .variant_pat or
                node.kind == .path_pat)
            {
                const sub_end: usize = @min(end_idx, idx + node.subtree_size);
                var sub_idx: usize = idx + 1;
                while (sub_idx < sub_end) : (sub_idx += 1) {
                    const sub_node = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(sub_idx)));
                    if (sub_node.kind == .field_init or
                        sub_node.kind == .field_pat or
                        sub_node.kind == .struct_pat_start)
                    {
                        return true;
                    }
                    if (sub_node.subtree_size == 1 and !sub_node.token.isNone() and
                        self.token_buffer.getToken(sub_node.token).kind == .lbrace)
                    {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    /// Formats a control-flow header expression, stripping redundant outer `(` and `)`.
    fn formatHeaderExprStrippingOuterParens(
        self: *CstFormatter,
        expr_idx: CstNodeIndex,
    ) anyerror!void {
        const node = self.cst_arena.getNode(expr_idx);
        if (node.kind == .tuple_or_paren_expr) {
            var children: std.ArrayList(CstNodeIndex) = .empty;
            defer children.deinit(self.allocator);
            try self.collectDirectChildren(expr_idx, &children);

            if (children.items.len == 3) {
                const open_child = self.cst_arena.getNode(children.items[0]);
                const inner_id = children.items[1];
                const close_child = self.cst_arena.getNode(children.items[2]);

                if (open_child.subtree_size == 1 and !open_child.token.isNone() and
                    close_child.subtree_size == 1 and !close_child.token.isNone() and
                    self.token_buffer.getToken(open_child.token).kind == .lparen and
                    self.token_buffer.getToken(close_child.token).kind == .rparen and
                    !self.token_buffer.getToken(close_child.token).flags.is_synthesized and
                    !self.hasStructLitOrBlockInSubtree(inner_id) and
                    !self.isTypeCstNode(inner_id) and
                    !self.isFatArrowIfCst(inner_id) and
                    !self.token_meta[open_child.token.asInt()].has_leading_comments and
                    !self.token_meta[close_child.token.asInt()].has_trailing_comments and
                    !self.hasUnconsumedCommentsInTokenRange(
                        open_child.token.asInt(),
                        close_child.token.asInt(),
                        true,
                        true,
                    ))
                {
                    try self.emitLeadingTrivia(open_child.token, false);
                    self.token_meta[open_child.token.asInt()].is_token_emitted = true;
                    try self.formatHeaderExprStrippingOuterParens(inner_id);
                    self.token_meta[close_child.token.asInt()].is_token_emitted = true;
                    try self.emitTrailingTrivia(close_child.token);
                    return;
                }
            }
        }
        try self.formatNode(expr_idx);
    }

    /// Attempts to format a fat-arrow `if c1 => v1 else if c2 => v2 else v3` chain (`ADR-24D`).
    fn tryFormatFatArrowIfChain(
        self: *CstFormatter,
        root_idx: CstNodeIndex,
        is_fn_body_chain: bool,
    ) anyerror!bool {
        if (self.cst_arena.getNode(root_idx).flags.has_error) return false;

        var arms: std.ArrayList(FatArrowIfArm) = .empty;
        defer arms.deinit(self.allocator);
        var final_else_tok: TokenIndex = .none;
        var final_else_id: CstNodeIndex = .none;

        var cur_id = root_idx;
        var pending_else_tok: TokenIndex = .none;
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        var else_children: std.ArrayList(CstNodeIndex) = .empty;
        defer else_children.deinit(self.allocator);

        while (true) {
            children.clearRetainingCapacity();
            try self.collectDirectChildren(cur_id, &children);

            var if_tok: TokenIndex = .none;
            var cond_id: CstNodeIndex = .none;
            var arrow_tok: TokenIndex = .none;
            var then_id: CstNodeIndex = .none;
            var else_tok: TokenIndex = .none;
            var else_target_id: CstNodeIndex = .none;

            for (children.items) |child_id| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone()) {
                    const tok_kind = self.token_buffer.getToken(child.token).kind;
                    if ((child.kind == .if_introducer or tok_kind == .kw_if) and if_tok.isNone()) {
                        if_tok = child.token;
                    } else if (tok_kind == .fat_arrow and arrow_tok.isNone()) {
                        arrow_tok = child.token;
                    } else if (tok_kind == .kw_else and else_tok.isNone()) {
                        else_tok = child.token;
                    } else if (!else_tok.isNone() and else_target_id.isNone()) {
                        else_target_id = child_id;
                    } else if (!arrow_tok.isNone() and then_id.isNone()) {
                        then_id = child_id;
                    } else {
                        return false;
                    }
                } else if (child.kind == .if_cond and cond_id.isNone()) {
                    cond_id = child_id;
                } else if (child.kind == .else_branch and else_tok.isNone()) {
                    else_children.clearRetainingCapacity();
                    try self.collectDirectChildren(child_id, &else_children);
                    for (else_children.items) |eb_child_id| {
                        const eb_child = self.cst_arena.getNode(eb_child_id);
                        if (eb_child.subtree_size == 1 and !eb_child.token.isNone() and
                            self.token_buffer.getToken(eb_child.token).kind == .kw_else and
                            else_tok.isNone())
                        {
                            else_tok = eb_child.token;
                        } else if (else_target_id.isNone()) {
                            else_target_id = eb_child_id;
                        } else {
                            return false;
                        }
                    }
                } else if (!else_tok.isNone() and else_target_id.isNone()) {
                    else_target_id = child_id;
                } else if (!arrow_tok.isNone() and then_id.isNone()) {
                    then_id = child_id;
                } else {
                    return false;
                }
            }

            if (if_tok.isNone() or cond_id.isNone() or arrow_tok.isNone() or
                then_id.isNone() or else_tok.isNone() or else_target_id.isNone())
            {
                return false;
            }

            try arms.append(self.allocator, .{
                .leading_else_tok = pending_else_tok,
                .if_tok = if_tok,
                .cond_id = cond_id,
                .arrow_tok = arrow_tok,
                .then_id = then_id,
            });

            if (self.cst_arena.getNode(else_target_id).kind == .if_expr and
                self.isFatArrowIfCst(else_target_id) and
                !self.cst_arena.getNode(else_target_id).flags.has_error)
            {
                pending_else_tok = else_tok;
                cur_id = else_target_id;
                continue;
            }
            final_else_tok = else_tok;
            final_else_id = else_target_id;
            break;
        }

        if (arms.items.len == 1) {
            const single_arm = arms.items[0];
            _ = try self.doc_arena.beginGroup(.auto_fit);
            try self.emitTokenWithTrivia(single_arm.if_tok, "if", false);
            try self.doc_arena.emitText(" ");
            try self.formatConditionHeader(single_arm.cond_id);
            try self.doc_arena.emitText(" ");
            try self.emitTokenWithTrivia(single_arm.arrow_tok, "=>", false);
            try self.doc_arena.emitText(" ");
            try self.formatNode(single_arm.then_id);

            const extra_indent: u8 = if (is_fn_body_chain) 0 else INDENT_SPACES;
            if (extra_indent > 0) try self.doc_arena.beginIndent(extra_indent);
            try self.doc_arena.emitLine();
            try self.emitTokenWithTrivia(final_else_tok, "else", false);
            try self.doc_arena.emitText(" ");
            try self.formatNode(final_else_id);
            if (extra_indent > 0) try self.doc_arena.endIndent(extra_indent);
            try self.doc_arena.endGroup();
            return true;
        }

        _ = try self.doc_arena.beginGroup(.force_break);
        const chain_indent: u8 = if (is_fn_body_chain) 0 else INDENT_SPACES;
        for (arms.items, 0..) |arm, arm_i| {
            if (arm_i > 0) {
                try self.doc_arena.emitLine();
                try self.emitTokenWithTrivia(arm.leading_else_tok, "else", false);
                try self.doc_arena.emitText(" ");
            }
            try self.emitTokenWithTrivia(arm.if_tok, "if", false);
            try self.doc_arena.emitText(" ");
            try self.formatConditionHeader(arm.cond_id);
            try self.doc_arena.emitText(" ");
            try self.emitTokenWithTrivia(arm.arrow_tok, "=>", false);
            try self.doc_arena.emitText(" ");
            try self.formatNode(arm.then_id);
            if (arm_i == 0 and chain_indent > 0) {
                try self.doc_arena.beginIndent(chain_indent);
            }
        }
        try self.doc_arena.emitLine();
        try self.emitTokenWithTrivia(final_else_tok, "else", false);
        try self.doc_arena.emitText(" ");
        try self.formatNode(final_else_id);
        if (chain_indent > 0) {
            try self.doc_arena.endIndent(chain_indent);
        }
        try self.doc_arena.endGroup();
        return true;
    }

    /// Formats an `.if_expr` (`if cond { … } else { … }` or `if cond => a else b`).
    fn formatIfExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const is_fn_body_chain = self.is_direct_fn_expr_body_if;
        self.is_direct_fn_expr_body_if = false;

        if (self.isFatArrowIfCst(node_idx)) {
            if (try self.tryFormatFatArrowIfChain(node_idx, is_fn_body_chain)) {
                return;
            }
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (child.kind == .if_introducer or tok_kind == .kw_if) {
                    try self.emitTokenWithTrivia(child.token, "if", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .fat_arrow) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=>", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_else) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "else", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .if_cond) {
                try self.formatConditionHeader(child_id);
                if (!self.isFatArrowIfCst(node_idx)) {
                    try self.doc_arena.emitText(" ");
                }
            } else if (child.kind == .block) {
                try self.formatBlock(child_id);
            } else if (child.kind == .else_branch) {
                try self.doc_arena.emitText(" ");
                try self.formatElseBranch(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats an `.if_cond` or `.while_header` condition, stripping redundant outer parens while preserving `(x := expr)`.
    fn formatConditionHeader(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        if (children.items.len == 1) {
            try self.formatHeaderExprStrippingOuterParens(children.items[0]);
            return;
        }

        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_let) {
                    try self.emitTokenWithTrivia(child.token, "let", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .eq) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (idx == 0 or (idx > 0 and
                self.cst_arena.getNode(children.items[idx - 1]).subtree_size == 1 and
                !self.cst_arena.getNode(children.items[idx - 1]).token.isNone() and
                self.token_buffer.getToken(self.cst_arena.getNode(children.items[idx - 1]).token).kind == .eq))
            {
                try self.formatHeaderExprStrippingOuterParens(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats an `.else_branch` (`else if …` or `else { … }`).
    fn formatElseBranch(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_else) {
                    try self.emitTokenWithTrivia(child.token, "else", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.for_stmt` (`[label:] [comptime] for pat [, idx] in iter { … }`), stripping outer parens on `iter`.
    fn formatForStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_comptime) {
                    try self.emitTokenWithTrivia(child.token, "comptime", false);
                    try self.doc_arena.emitText(" ");
                } else if (child.kind == .for_introducer or tok_kind == .kw_for) {
                    try self.emitTokenWithTrivia(child.token, "for", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .loop_label) {
                try self.formatLoopLabel(child_id);
                try self.doc_arena.emitText(" ");
            } else if (child.kind == .for_header) {
                try self.formatForHeader(child_id);
                try self.doc_arena.emitText(" ");
            } else if (child.kind == .block) {
                try self.formatBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.for_header` (`[&[mut] | ref [mut] | own | mut] pat [, idx] in iter`).
    fn formatForHeader(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_seen_in = false;
        for (children.items, 0..) |child_id, child_idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_in) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "in", false);
                    try self.doc_arena.emitText(" ");
                    has_seen_in = true;
                    continue;
                } else if (!has_seen_in and tok_kind == .comma) {
                    try self.emitTokenWithTrivia(child.token, ",", false);
                    try self.doc_arena.emitText(" ");
                    continue;
                } else if (!has_seen_in and tok_kind == .amp) {
                    try self.emitTokenWithTrivia(child.token, "&", false);
                    continue;
                } else if (!has_seen_in and
                    (tok_kind == .kw_var or tok_kind == .kw_mut or tok_kind == .kw_own))
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                    continue;
                } else if (has_seen_in and tok_kind == .kw_own) {
                    var next_is_question = false;
                    for (children.items[child_idx + 1 ..]) |next_id| {
                        const next_child = self.cst_arena.getNode(next_id);
                        if (self.isZeroLengthCommentCarrierLeaf(next_child)) continue;
                        if (next_child.subtree_size == 1 and !next_child.token.isNone() and
                            self.token_buffer.getToken(next_child.token).kind == .question)
                        {
                            next_is_question = true;
                        }
                        break;
                    }
                    try self.emitTokenWithTrivia(child.token, "own", false);
                    if (!next_is_question) {
                        try self.doc_arena.emitText(" ");
                    }
                    continue;
                } else if (has_seen_in and tok_kind == .question) {
                    try self.emitTokenWithTrivia(child.token, "?", false);
                    try self.doc_arena.emitText(" ");
                    continue;
                }
            }
            if (has_seen_in) {
                try self.formatHeaderExprStrippingOuterParens(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.while_stmt` (`[label:] while cond { … }`), stripping outer parens on `cond`.
    fn formatWhileStmt(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (child.kind == .while_introducer or tok_kind == .kw_while) {
                    try self.emitTokenWithTrivia(child.token, "while", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .loop_label) {
                try self.formatLoopLabel(child_id);
                try self.doc_arena.emitText(" ");
            } else if (child.kind == .while_header) {
                try self.formatConditionHeader(child_id);
                try self.doc_arena.emitText(" ");
            } else if (child.kind == .block) {
                try self.formatBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.loop_expr` (`[label:] loop { … }`).
    fn formatLoopExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (child.kind == .loop_introducer or tok_kind == .kw_loop) {
                    try self.emitTokenWithTrivia(child.token, "loop", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .loop_label) {
                try self.formatLoopLabel(child_id);
                try self.doc_arena.emitText(" ");
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.walrus_cond_expr` (`([var] name [: Type] := expr)`), always preserving parens (`DR-21` §3.3).
    fn formatWalrusCondExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var is_expecting_type = false;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_var) {
                    try self.emitTokenWithTrivia(child.token, "var", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                    is_expecting_type = true;
                } else if (tok_kind == .colon_eq) {
                    is_expecting_type = false;
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, ":=", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (is_expecting_type) {
                is_expecting_type = false;
                self.in_type_context += 1;
                defer self.in_type_context -= 1;
                try self.formatNode(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `with` binding value expression, stripping redundant outer parens around `StructLit` (`ADR-26A`).
    fn formatContextBindingValueExpr(self: *CstFormatter, expr_idx: CstNodeIndex) anyerror!void {
        const node = self.cst_arena.getNode(expr_idx);
        if (node.kind == .tuple_or_paren_expr) {
            var paren_children: std.ArrayList(CstNodeIndex) = .empty;
            defer paren_children.deinit(self.allocator);
            try self.collectDirectChildren(expr_idx, &paren_children);
            if (paren_children.items.len == 3) {
                const open_child = self.cst_arena.getNode(paren_children.items[0]);
                const inner_id = paren_children.items[1];
                const close_child = self.cst_arena.getNode(paren_children.items[2]);
                const inner_kind = self.cst_arena.getNode(inner_id).kind;
                const is_unambiguous_struct_lit = inner_kind == .struct_lit_expr or
                    (inner_kind == .contextual_variant_expr and
                        (self.hasDirectChildKind(inner_id, .struct_lit_start) or
                            self.hasDirectTokenKind(inner_id, .lbrace)));
                if (is_unambiguous_struct_lit and
                    open_child.subtree_size == 1 and !open_child.token.isNone() and
                    close_child.subtree_size == 1 and !close_child.token.isNone() and
                    self.token_buffer.getToken(open_child.token).kind == .lparen and
                    self.token_buffer.getToken(close_child.token).kind == .rparen and
                    !self.token_buffer.getToken(close_child.token).flags.is_synthesized and
                    !self.token_meta[open_child.token.asInt()].has_leading_comments and
                    !self.token_meta[close_child.token.asInt()].has_trailing_comments and
                    !self.hasUnconsumedCommentsInTokenRange(
                        open_child.token.asInt(),
                        close_child.token.asInt(),
                        true,
                        true,
                    ))
                {
                    try self.emitLeadingTrivia(open_child.token, false);
                    self.token_meta[open_child.token.asInt()].is_token_emitted = true;
                    try self.formatNode(inner_id);
                    self.token_meta[close_child.token.asInt()].is_token_emitted = true;
                    try self.emitTrailingTrivia(close_child.token);
                    return;
                }
            }
        }
        try self.formatNode(expr_idx);
    }

    /// Formats a `.context_binding` (`context.slot = expr`), stripping redundant parens around `StructLit`.
    fn formatContextBinding(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_seen_eq = false;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                if (self.token_buffer.getToken(child.token).kind == .eq) {
                    has_seen_eq = true;
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (has_seen_eq) {
                try self.formatContextBindingValueExpr(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.with_resource_binding` (`[mut] [name [: Type] :=] expr`), stripping redundant parens around `StructLit`.
    fn formatWithResourceBinding(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_walrus = false;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone() and
                self.token_buffer.getToken(child.token).kind == .colon_eq)
            {
                has_walrus = true;
                break;
            }
        }

        if (!has_walrus) {
            for (children.items) |child_id| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone() and
                    self.token_buffer.getToken(child.token).kind == .kw_mut)
                {
                    try self.emitTokenWithTrivia(child.token, "mut", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.formatContextBindingValueExpr(child_id);
                }
            }
            return;
        }

        var is_in_type = false;
        var has_passed_walrus = false;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (!has_passed_walrus and child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_mut) {
                    try self.emitTokenWithTrivia(child.token, "mut", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                    is_in_type = true;
                } else if (tok_kind == .colon_eq) {
                    is_in_type = false;
                    has_passed_walrus = true;
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, ":=", false);
                    try self.doc_arena.emitText(" ");
                } else if (is_in_type) {
                    self.in_type_context += 1;
                    defer self.in_type_context -= 1;
                    try self.formatNode(child_id);
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (is_in_type) {
                self.in_type_context += 1;
                defer self.in_type_context -= 1;
                try self.formatNode(child_id);
            } else if (has_passed_walrus) {
                try self.formatContextBindingValueExpr(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.with_expr` (`with clause, … { … }`) with trailing-comma steerability.
    fn formatWithExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var with_tok: TokenIndex = .none;
        var bindings: std.ArrayList(WithBindingEntry) = .empty;
        defer bindings.deinit(self.allocator);
        var block_id: CstNodeIndex = .none;
        var has_trailing_comma = false;

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_with and with_tok.isNone()) {
                    with_tok = child.token;
                } else if (tok_kind == .comma) {
                    has_trailing_comma = true;
                    if (bindings.items.len > 0) {
                        bindings.items[bindings.items.len - 1].comma_tok = child.token;
                    }
                }
            } else if (child.kind == .context_binding or child.kind == .with_resource_binding) {
                has_trailing_comma = false;
                try bindings.append(self.allocator, .{ .binding_id = child_id });
            } else if (child.kind == .block) {
                block_id = child_id;
            }
        }

        if (with_tok.isNone() or bindings.items.len == 0 or block_id.isNone()) {
            try self.formatGenericChildren(node_idx);
            return;
        }

        try self.emitTokenLeadingAndGlyph(with_tok, "with", false);
        const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
        _ = try self.doc_arena.beginGroup(group_mode);
        try self.emitTrailingTrivia(with_tok);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitLine();

        for (bindings.items, 0..) |entry, bind_i| {
            if (self.cst_arena.getNode(entry.binding_id).kind == .with_resource_binding) {
                try self.formatWithResourceBinding(entry.binding_id);
            } else {
                try self.formatContextBinding(entry.binding_id);
            }
            if (!entry.comma_tok.isNone()) {
                try self.emitLeadingTrivia(entry.comma_tok, false);
                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
            }
            if (bind_i + 1 < bindings.items.len) {
                try self.doc_arena.emitText(",");
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
                try self.doc_arena.emitLine();
            } else {
                try self.doc_arena.emitIfBreak(",", "");
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
            }
        }

        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitLine();
        try self.doc_arena.endGroup();
        try self.formatBlock(block_id);
    }

    /// Formats a `.contextual_variant_expr` (`.Variant`, `.Variant(args)`, or `.Variant { fields }`).
    fn formatContextualVariantExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        if (self.hasDirectChildKind(node_idx, .struct_lit_start) or
            self.hasDirectTokenKind(node_idx, .lbrace))
        {
            try self.formatStructLitExpr(node_idx);
        } else if (self.hasDirectTokenKind(node_idx, .lparen)) {
            try self.formatCallExpr(node_idx);
        } else {
            try self.formatGenericChildren(node_idx);
        }
    }

    /// Formats a `.match_expr` (`match scrutinee { arms… }`), stripping outer parens on `scrutinee`.
    fn formatMatchExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var lbrace_pos: ?usize = null;
        var rbrace_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .lbrace and lbrace_pos == null) lbrace_pos = idx;
                if (tok_kind == .rbrace) rbrace_pos = idx;
            }
        }

        if (lbrace_pos == null or rbrace_pos == null or rbrace_pos.? <= lbrace_pos.?) {
            try self.formatGenericChildren(node_idx);
            return;
        }

        const lb_idx = lbrace_pos.?;
        const rb_idx = rbrace_pos.?;

        for (children.items[0..lb_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .loop_label) {
                try self.formatLoopLabel(child_id);
                try self.doc_arena.emitText(" ");
            } else if (child.subtree_size == 1 and !child.token.isNone() and
                (child.kind == .match_introducer or
                    self.token_buffer.getToken(child.token).kind == .kw_match))
            {
                try self.emitTokenWithTrivia(child.token, "match", false);
                try self.doc_arena.emitText(" ");
            } else {
                try self.formatHeaderExprStrippingOuterParens(child_id);
            }
        }

        try self.doc_arena.emitText(" ");
        const open_brace_tok = self.cst_arena.getNode(children.items[lb_idx]).token;
        const close_brace_tok = self.cst_arena.getNode(children.items[rb_idx]).token;
        const arms = children.items[lb_idx + 1 .. rb_idx];

        if (arms.len == 0) {
            try self.formatEmptyContainer(open_brace_tok, close_brace_tok, "{", "}");
            return;
        }

        try self.emitTokenWithTrivia(open_brace_tok, "{", false);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();

        for (arms, 0..) |arm_id, arm_i| {
            if (arm_i > 0) {
                if (self.hasNodeLeadingBlankLine(arm_id)) {
                    try self.doc_arena.emitBlankLine();
                } else {
                    try self.doc_arena.emitHardLine();
                }
            }
            try self.formatMatchArm(arm_id);
        }

        try self.emitLeadingTriviaBeforeCloseBrace(close_brace_tok);
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitHardLine();
        try self.emitTokenWithTrivia(close_brace_tok, "}", false);
    }

    /// Formats a `.match_guard` clause (`where CondExpr`, `DR-32` `ADR-32B`).
    fn formatMatchGuard(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        try self.doc_arena.emitText(" ");
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_where or tok_kind == .kw_if) {
                    const kw_text: []const u8 = if (tok_kind == .kw_where) "where" else "if";
                    try self.emitTokenWithTrivia(child.token, kw_text, false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatHeaderExprStrippingOuterParens(child_id);
            }
        }
    }

    /// Formats a `.match_arm` (`[{ Attribute }] pat [where guard] => body,`), wrapping multiline `OrPat` with `where`.
    fn formatMatchArm(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingStackedAttributes(children.items);
        var has_guard = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .match_guard) {
                has_guard = true;
                break;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tk = self.token_buffer.getToken(child.token).kind;
                if (tk == .fat_arrow) break;
                if (tk == .kw_where or tk == .kw_if) {
                    has_guard = true;
                    break;
                }
            }
        }

        var has_seen_pat = false;
        var has_emitted_comma = false;
        for (children.items[start_idx..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_where or tok_kind == .kw_if) {
                    has_seen_pat = true;
                    const kw_text: []const u8 = if (tok_kind == .kw_where) "where" else "if";
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, kw_text, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .fat_arrow) {
                    has_seen_pat = true;
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "=>", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma) {
                    try self.emitTokenWithTrivia(child.token, ",", false);
                    has_emitted_comma = true;
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    has_seen_pat = true;
                }
            } else if (child.kind == .match_guard) {
                has_seen_pat = true;
                try self.formatMatchGuard(child_id);
            } else if (!has_seen_pat and has_guard and child.kind == .or_pat) {
                has_seen_pat = true;
                try self.formatGuardedMatchArmOrPat(child_id);
            } else {
                has_seen_pat = true;
                try self.formatNode(child_id);
            }
        }
        if (!has_emitted_comma) {
            try self.doc_arena.emitText(",");
        }
    }

    /// Formats a guarded `.or_pat` in a `.match_arm`, wrapping in a steerable `( … )` group when multiline or `> max_line_width`.
    fn formatGuardedMatchArmOrPat(self: *CstFormatter, or_pat_id: CstNodeIndex) anyerror!void {
        const first_tok = self.findFirstTokenInSubtree(or_pat_id);
        const last_tok = self.findLastTokenInSubtree(or_pat_id);
        if (self.isNodeMultilineInSource(or_pat_id)) {
            if (!first_tok.isNone()) {
                try self.emitLeadingTrivia(first_tok, false);
            }
            try self.beginSteerableParenWrap(false);
            try self.formatOrPat(or_pat_id);
            try self.endSteerableParenWrap();
            return;
        }

        if (!first_tok.isNone() and !last_tok.isNone() and
            first_tok.asInt() <= last_tok.asInt() and
            last_tok.asInt() < self.token_meta.len and
            !self.hasUnemittedSuppressionUpToNode(or_pat_id))
        {
            try self.emitLeadingTrivia(first_tok, false);
            const prefix_col = self.measureCurrentLinePrefixWidth();
            const meta_lo: usize = first_tok.asInt();
            const meta_hi: usize = last_tok.asInt() + 1;
            const saved_meta = try self.allocator.dupe(TokenTriviaMeta, self.token_meta[meta_lo..meta_hi]);
            defer self.allocator.free(saved_meta);
            const saved_trailing_groups_len = self.trailing_aware_param_groups.items.len;
            const checkpoint = self.doc_arena.saveCheckpoint();

            const trial_group_idx = try self.doc_arena.beginGroup(.auto_fit);
            try self.formatOrPat(or_pat_id);
            try self.doc_arena.endGroup();

            const pat_flat_width = self.doc_arena.instructions.items[trial_group_idx].flat_width;
            if (pat_flat_width != INF_WIDTH and prefix_col +| pat_flat_width <= self.max_line_width) {
                return;
            }

            self.doc_arena.restoreCheckpoint(checkpoint);
            self.trailing_aware_param_groups.shrinkRetainingCapacity(saved_trailing_groups_len);
            @memcpy(self.token_meta[meta_lo..meta_hi], saved_meta);

            try self.beginSteerableParenWrap(false);
            try self.formatOrPat(or_pat_id);
            try self.endSteerableParenWrap();
            return;
        }

        try self.formatOrPat(or_pat_id);
    }

    /// Formats a `.call_expr` (`callee[T](arg1, name=arg2, loc=)`).
    fn formatCallExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatSteerableDelimitedList(
            node_idx,
            .call_arg,
            .lparen,
            .rparen,
            "(",
            ")",
            false,
        );
    }

    /// Formats a `.call_arg` (`expr`, `label=expr`, or punned `label=`, preserving `k=k` tokens on save per `ADR-34A`).
    fn formatCallArg(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items, 0..) |child_id, child_idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .eq) {
                    try self.emitTokenWithTrivia(child.token, "=", false);
                    if (child_idx + 1 < children.items.len and
                        self.token_meta[child.token.asInt()].has_trailing_comments)
                    {
                        try self.doc_arena.emitHardLine();
                    }
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.struct_lit_expr` (`Point { x: 1, y: 2 }` or `Point { ..base }`).
    fn formatStructLitExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var open_pos: ?usize = null;
        var close_pos: ?usize = null;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if ((child.kind == .struct_lit_start or tok_kind == .lbrace) and open_pos == null) {
                    open_pos = idx;
                } else if (tok_kind == .rbrace) {
                    close_pos = idx;
                }
            }
        }

        if (open_pos == null or close_pos == null or close_pos.? <= open_pos.?) {
            try self.formatGenericChildren(node_idx);
            return;
        }

        const op_idx = open_pos.?;
        const cl_idx = close_pos.?;
        {
            self.in_type_context += 1;
            defer self.in_type_context -= 1;
            for (children.items[0..op_idx]) |prefix_id| {
                try self.formatNode(prefix_id);
            }
        }
        try self.doc_arena.emitText(" ");

        const open_tok = self.cst_arena.getNode(children.items[op_idx]).token;
        const close_tok = self.cst_arena.getNode(children.items[cl_idx]).token;

        const FieldWithSep = struct {
            field_id: CstNodeIndex,
            comma_tok: TokenIndex = .none,
            is_spread: bool = false,
        };
        var fields: std.ArrayList(FieldWithSep) = .empty;
        defer fields.deinit(self.allocator);
        var has_trailing_comma = false;

        for (children.items[op_idx + 1 .. cl_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                if (self.token_buffer.getToken(child.token).kind == .comma) {
                    has_trailing_comma = true;
                    if (fields.items.len > 0) {
                        fields.items[fields.items.len - 1].comma_tok = child.token;
                    }
                    continue;
                }
            }
            if (child.kind == .field_init) {
                has_trailing_comma = false;
                const is_spread = self.hasDirectTokenKind(child_id, .dotdot);
                try fields.append(self.allocator, .{
                    .field_id = child_id,
                    .is_spread = is_spread,
                });
            }
        }

        if (fields.items.len == 0) {
            try self.formatEmptyContainer(open_tok, close_tok, "{", "}");
            return;
        }

        try self.emitTokenLeadingAndGlyph(open_tok, "{", false);
        const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
        _ = try self.doc_arena.beginGroup(group_mode);
        try self.emitTrailingTrivia(open_tok);
        try self.doc_arena.emitLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);

        for (fields.items, 0..) |entry, field_i| {
            try self.formatFieldInit(entry.field_id);
            if (!entry.comma_tok.isNone()) {
                try self.emitLeadingTrivia(entry.comma_tok, false);
                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
            }
            if (field_i + 1 < fields.items.len) {
                try self.doc_arena.emitText(",");
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
                try self.doc_arena.emitLine();
            } else {
                if (!entry.is_spread) {
                    try self.doc_arena.emitIfBreak(",", "");
                }
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
            }
        }

        if (!close_tok.isNone()) {
            const close_meta = self.token_meta[close_tok.asInt()];
            if (!close_meta.is_leading_consumed and close_meta.has_leading_comments) {
                try self.doc_arena.emitHardLine();
                try self.emitLeadingTrivia(close_tok, true);
            }
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitLine();
        try self.doc_arena.endGroup();
        try self.emitTokenWithTrivia(close_tok, "}", false);
    }

    /// Formats a `.field_init` (`name: expr`, shorthand `name`, `..`, `..base`, or `..own base`).
    fn formatFieldInit(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_own) {
                    try self.emitTokenWithTrivia(child.token, "own", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma) {
                    self.token_meta[child.token.asInt()].is_token_emitted = true;
                    try self.emitTrailingTrivia(child.token);
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.view_block_expr` (`Component(args) { … }` or `Component { … }`).
    fn formatViewBlockExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .block) {
                try self.doc_arena.emitText(" ");
                try self.formatBlock(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Decomposed single-line scalar literal element (`[+|-] lit_tok`) eligible for `GroupMode.columnar_grid`.
    const ScalarGridElement = struct {
        /// Number of leading unary `+` or `-` operator columns (`0` or `1`).
        sign_cols: usize = 0,
        /// Underlying scalar literal token index.
        lit_tok: TokenIndex,
    };

    /// Extracts a `ScalarGridElement` when `node_idx` is a single-line scalar literal (or unary `+/-` numeric literal).
    fn extractScalarGridElement(self: *const CstFormatter, node_idx: CstNodeIndex) ?ScalarGridElement {
        const node = self.cst_arena.getNode(node_idx);
        if (node.flags.has_error) return null;

        var sign_cols: usize = 0;
        var lit_tok: TokenIndex = .none;

        if (node.kind == .literal_expr) {
            if (node.subtree_size == 1) {
                if (self.shouldSkipLeaf(node)) return null;
                lit_tok = node.token;
            } else {
                const end_idx: usize = node_idx.asInt() + node.subtree_size;
                var idx: usize = node_idx.asInt() + 1;
                while (idx < end_idx) : (idx += 1) {
                    const sub = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
                    if (sub.subtree_size == 1 and !self.shouldSkipLeaf(sub)) {
                        if (!lit_tok.isNone()) return null;
                        lit_tok = sub.token;
                    }
                }
            }
        } else if (node.kind == .prefix_expr) {
            const end_idx: usize = node_idx.asInt() + node.subtree_size;
            var has_sign = false;
            var idx: usize = node_idx.asInt() + 1;
            while (idx < end_idx) : (idx += 1) {
                const sub = self.cst_arena.getNode(CstNodeIndex.fromInt(@intCast(idx)));
                if (sub.subtree_size == 1 and !self.shouldSkipLeaf(sub)) {
                    const sub_kind = self.token_buffer.getToken(sub.token).kind;
                    if (!has_sign and (sub_kind == .minus or sub_kind == .plus)) {
                        has_sign = true;
                        sign_cols = 1;
                    } else if (has_sign and lit_tok.isNone()) {
                        if (sub_kind != .int_lit and sub_kind != .float_lit) return null;
                        lit_tok = sub.token;
                    } else {
                        return null;
                    }
                }
            }
            if (!has_sign) return null;
        } else {
            return null;
        }

        if (lit_tok.isNone()) return null;
        const tok_rec = self.token_buffer.getToken(lit_tok);
        if (tok_rec.flags.is_synthesized or tok_rec.flags.has_lexer_error) return null;
        const raw_lex = self.getTokenLexeme(lit_tok);
        if (std.mem.indexOfAny(u8, raw_lex, "\r\n") != null) return null;
        if (tok_rec.kind == .fmt_string_lit and std.mem.indexOfScalar(u8, raw_lex, '{') != null) {
            return null;
        }
        return .{
            .sign_cols = sign_cols,
            .lit_tok = lit_tok,
        };
    }

    /// Returns whether `node_idx` is a single-line scalar literal or unary-signed numeric literal expression.
    fn isScalarLiteralElement(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        return self.extractScalarGridElement(node_idx) != null;
    }

    /// Returns whether `node_idx` is an integer or float scalar literal (with optional unary `+` or `-`).
    fn isNumericScalarElement(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const extracted = self.extractScalarGridElement(node_idx) orelse return false;
        const tok_kind = self.token_buffer.getToken(extracted.lit_tok).kind;
        return tok_kind == .int_lit or tok_kind == .float_lit;
    }

    /// Returns the formatted display-column width of `tok_id` (accounting for `42u64` -> `42_u64` suffix normalization).
    fn measureTokenFormattedDisplayCols(self: *const CstFormatter, tok_id: TokenIndex) usize {
        if (tok_id.isNone()) return 0;
        const tok_rec = self.token_buffer.getToken(tok_id);
        if (tok_rec.flags.is_synthesized) return 0;
        const raw_lex = self.getTokenLexeme(tok_id);
        var cols: usize = unicodeSourceDisplayWidth(raw_lex);
        if (!tok_rec.flags.has_lexer_error and (tok_rec.kind == .int_lit or tok_rec.kind == .float_lit)) {
            if (lexer.extractNumericSuffix(raw_lex)) |parsed| {
                if (parsed.suffix_type != null and !parsed.has_underscore_sep) {
                    cols += 1;
                }
            } else |_| {}
        }
        return cols;
    }

    /// Measures the exact formatted display-column width of scalar literal element `elem_id`.
    fn measureScalarLiteralWidth(self: *const CstFormatter, elem_id: CstNodeIndex) usize {
        if (self.extractScalarGridElement(elem_id)) |extracted| {
            return extracted.sign_cols + self.measureTokenFormattedDisplayCols(extracted.lit_tok);
        }
        return 0;
    }

    /// Formats an `.array_expr` (`[a, b, c]`, `[val; count]`, `[val; _]`, or `GroupMode.columnar_grid`).
    fn formatArrayExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        // [1] Check for repeat array syntax `[val; count]` or `[val; _]`:
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone() and
                self.token_buffer.getToken(child.token).kind == .semi)
            {
                for (children.items) |sub_id| {
                    const sub = self.cst_arena.getNode(sub_id);
                    if (sub.subtree_size == 1 and !sub.token.isNone()) {
                        const tk = self.token_buffer.getToken(sub.token).kind;
                        if (tk == .semi) {
                            try self.emitTokenWithTrivia(sub.token, ";", false);
                            try self.doc_arena.emitText(" ");
                        } else {
                            try self.emitTokenWithTrivia(sub.token, null, false);
                        }
                    } else {
                        try self.formatNode(sub_id);
                    }
                }
                return;
            }
        }

        // [2] Check if eligible for `GroupMode.columnar_grid` (`> 8` scalar literal elements):
        var open_tok: TokenIndex = .none;
        var close_tok: TokenIndex = .none;
        var elements: std.ArrayList(CstNodeIndex) = .empty;
        defer elements.deinit(self.allocator);
        var has_trailing_comma = false;
        var is_all_scalars = true;

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tk = self.token_buffer.getToken(child.token).kind;
                if (tk == .lbracket and open_tok.isNone()) {
                    open_tok = child.token;
                    continue;
                } else if (tk == .rbracket) {
                    close_tok = child.token;
                    continue;
                } else if (tk == .comma) {
                    has_trailing_comma = true;
                    continue;
                }
            }
            has_trailing_comma = false;
            if (!self.isScalarLiteralElement(child_id)) {
                is_all_scalars = false;
            }
            try elements.append(self.allocator, child_id);
        }

        const has_inner_comments = if (!open_tok.isNone() and !close_tok.isNone())
            self.hasUnconsumedCommentsInTokenRange(open_tok.asInt(), close_tok.asInt(), true, true)
        else
            false;

        if (is_all_scalars and elements.items.len >= COLUMNAR_GRID_MIN_ELEMENTS and !has_inner_comments) {
            // Measure max display-column width and classify numeric-only right alignment vs left alignment:
            var max_elem_len: usize = 1;
            var is_all_numeric = true;
            for (elements.items) |elem_id| {
                max_elem_len = @max(max_elem_len, self.measureScalarLiteralWidth(elem_id));
                if (!self.isNumericScalarElement(elem_id)) {
                    is_all_numeric = false;
                }
            }

            for (children.items) |child_id| {
                const child = self.cst_arena.getNode(child_id);
                if (child.subtree_size == 1 and !child.token.isNone() and
                    self.token_buffer.getToken(child.token).kind == .comma)
                {
                    self.token_meta[child.token.asInt()].is_token_emitted = true;
                }
            }

            const cell_width = max_elem_len + 2;
            const cols_per_row: usize = std.math.clamp(
                (MAX_LINE_WIDTH - 8) / @max(@as(usize, 1), cell_width),
                1,
                COLUMNAR_GRID_MAX_COLS,
            );
            const grid_padding_spaces: [MAX_LINE_WIDTH]u8 = @splat(' ');
            const group_mode: GroupMode = if (has_trailing_comma) .force_break else .columnar_grid;

            try self.emitTokenLeadingAndGlyph(open_tok, "[", false);
            _ = try self.doc_arena.beginGroup(group_mode);
            try self.emitTrailingTrivia(open_tok);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            try self.doc_arena.emitSoftLine();

            for (elements.items, 0..) |elem_id, elem_i| {
                const elem_len = self.measureScalarLiteralWidth(elem_id);
                const is_row_end = ((elem_i + 1) % cols_per_row == 0) or
                    (elem_i + 1 == elements.items.len);

                // Right-align numeric arrays via leading spaces; left-align non-numeric arrays without EOL spaces:
                if (is_all_numeric and elem_len < max_elem_len) {
                    const pad_len = @min(max_elem_len - elem_len, grid_padding_spaces.len);
                    try self.doc_arena.emitIfBreak(grid_padding_spaces[0..pad_len], "");
                }
                try self.formatNode(elem_id);

                if (elem_i + 1 < elements.items.len) {
                    try self.doc_arena.emitText(",");
                    if (!is_row_end) {
                        try self.doc_arena.emitText(" ");
                        if (!is_all_numeric and elem_len < max_elem_len) {
                            const pad_len = @min(max_elem_len - elem_len, grid_padding_spaces.len);
                            try self.doc_arena.emitIfBreak(grid_padding_spaces[0..pad_len], "");
                        }
                    } else {
                        try self.doc_arena.emitLine();
                    }
                } else {
                    try self.doc_arena.emitIfBreak(",", "");
                }
            }

            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.emitSoftLine();
            try self.emitTokenWithTrivia(close_tok, "]", false);
            try self.doc_arena.endGroup();
            return;
        }

        try self.formatSteerableDelimitedList(node_idx, null, .lbracket, .rbracket, "[", "]", false);
    }

    /// Formats a `.tuple_or_paren_expr` (`(a)` or `(a, b)`).
    fn formatTupleOrParenExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatSteerableDelimitedList(node_idx, null, .lparen, .rparen, "(", ")", false);
    }

    /// Formats a `.closure_expr` (`[@builder] [own] [async] |a: i32, b| [: Ret =>] expr` or `|| [: Ret] { … }`).
    fn formatClosureExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        const start_idx = try self.formatLeadingInlineAttributes(children.items);
        var pipe_count: usize = 0;
        var param_count: usize = 0;
        for (children.items[start_idx..], start_idx..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            const has_return_type_next = idx + 1 < children.items.len and
                (self.cst_arena.getNode(children.items[idx + 1]).kind == .return_type or
                    (self.cst_arena.getNode(children.items[idx + 1]).subtree_size == 1 and
                        !self.cst_arena.getNode(children.items[idx + 1]).token.isNone() and
                        self.token_buffer.getToken(self.cst_arena.getNode(children.items[idx + 1]).token).kind == .colon));
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_own or tok_kind == .kw_async) {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .pipepipe) {
                    try self.emitTokenWithTrivia(child.token, "||", false);
                    if (!has_return_type_next and idx + 1 < children.items.len) {
                        try self.doc_arena.emitText(" ");
                    }
                    pipe_count = 2;
                } else if (tok_kind == .pipe) {
                    pipe_count += 1;
                    try self.emitTokenWithTrivia(child.token, "|", false);
                    if (pipe_count == 2 and !has_return_type_next and idx + 1 < children.items.len) {
                        try self.doc_arena.emitText(" ");
                    }
                } else if (tok_kind == .colon and pipe_count >= 2) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .fat_arrow) {
                    try self.emitTokenWithTrivia(child.token, "=>", false);
                    if (idx + 1 < children.items.len) {
                        try self.doc_arena.emitText(" ");
                    }
                } else if (tok_kind == .comma) {
                    try self.emitTokenWithTrivia(child.token, ",", false);
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (child.kind == .closure_param) {
                if (param_count > 0) {
                    try self.doc_arena.emitText(" ");
                }
                try self.formatClosureParam(child_id);
                param_count += 1;
            } else if (child.kind == .return_type) {
                try self.formatReturnTypeWithOptions(child_id, false);
                if (idx + 1 < children.items.len) {
                    try self.doc_arena.emitText(" ");
                }
            } else {
                const is_direct_return_type = pipe_count >= 2 and idx > start_idx and blk_ret: {
                    const prev_child = self.cst_arena.getNode(children.items[idx - 1]);
                    break :blk_ret prev_child.subtree_size == 1 and !prev_child.token.isNone() and
                        self.token_buffer.getToken(prev_child.token).kind == .colon;
                };
                if (is_direct_return_type and self.isTypeCstNode(child_id)) {
                    try self.formatReturnTargetTypeNode(child_id);
                } else {
                    try self.formatNode(child_id);
                }
                // Emit space after direct return-type child when parser didn't wrap `: Ret` in `.return_type`:
                if (is_direct_return_type and idx + 1 < children.items.len) {
                    try self.doc_arena.emitText(" ");
                }
            }
        }
    }

    /// Formats a `.closure_param` (`[var | &[mut] | own] name [: Type]`).
    fn formatClosureParam(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_var or tok_kind == .kw_mut or tok_kind == .kw_own) {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Step in a flattened right-associative `orelse` / `catch` chain (`lhs orelse rhs`).
    const FallbackChainStep = struct {
        /// Operator keyword token (`orelse` or `catch`).
        op_tok: TokenIndex,
        /// Opening `|` token for a `catch |[var | &]err|` payload capture, or `.none`.
        open_pipe_tok: TokenIndex = .none,
        /// Optional `var` or `&` modifier token inside `catch |[var | &]err|`, or `.none`.
        capture_mod_tok: TokenIndex = .none,
        /// Captured error identifier token inside `catch |err|`, or `.none`.
        capture_tok: TokenIndex = .none,
        /// Closing `|` token for a `catch |err|` payload capture, or `.none`.
        close_pipe_tok: TokenIndex = .none,
        /// Right-hand fallback expression or block CST node index.
        rhs_node: CstNodeIndex,
    };

    /// Extracts a single `orelse` or `catch [|[var | &]err|]` `.infix_expr` step when `node_idx` matches.
    fn extractFallbackStep(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        lhs_out: *CstNodeIndex,
        step_out: *FallbackChainStep,
    ) !bool {
        if (self.cst_arena.getNode(node_idx).kind != .infix_expr) return false;

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);
        if (children.items.len < 3) return false;

        const op_child = self.cst_arena.getNode(children.items[1]);
        if (op_child.subtree_size != 1 or op_child.token.isNone()) return false;
        const op_kind = self.token_buffer.getToken(op_child.token).kind;
        if (op_kind != .kw_orelse and op_kind != .kw_catch) return false;

        if (children.items.len == 3) {
            lhs_out.* = children.items[0];
            step_out.* = .{
                .op_tok = op_child.token,
                .rhs_node = children.items[2],
            };
            return true;
        }
        if (children.items.len == 6 and op_kind == .kw_catch) {
            const open_pipe = self.cst_arena.getNode(children.items[2]);
            const cap_ident = self.cst_arena.getNode(children.items[3]);
            const close_pipe = self.cst_arena.getNode(children.items[4]);
            if (open_pipe.subtree_size == 1 and !open_pipe.token.isNone() and
                cap_ident.subtree_size == 1 and !cap_ident.token.isNone() and
                close_pipe.subtree_size == 1 and !close_pipe.token.isNone() and
                self.token_buffer.getToken(open_pipe.token).kind == .pipe and
                self.token_buffer.getToken(close_pipe.token).kind == .pipe)
            {
                lhs_out.* = children.items[0];
                step_out.* = .{
                    .op_tok = op_child.token,
                    .open_pipe_tok = open_pipe.token,
                    .capture_tok = cap_ident.token,
                    .close_pipe_tok = close_pipe.token,
                    .rhs_node = children.items[5],
                };
                return true;
            }
        }
        if (children.items.len == 7 and op_kind == .kw_catch) {
            const open_pipe = self.cst_arena.getNode(children.items[2]);
            const cap_mod = self.cst_arena.getNode(children.items[3]);
            const cap_ident = self.cst_arena.getNode(children.items[4]);
            const close_pipe = self.cst_arena.getNode(children.items[5]);
            if (open_pipe.subtree_size == 1 and !open_pipe.token.isNone() and
                cap_mod.subtree_size == 1 and !cap_mod.token.isNone() and
                cap_ident.subtree_size == 1 and !cap_ident.token.isNone() and
                close_pipe.subtree_size == 1 and !close_pipe.token.isNone() and
                self.token_buffer.getToken(open_pipe.token).kind == .pipe and
                self.token_buffer.getToken(close_pipe.token).kind == .pipe)
            {
                const mod_kind = self.token_buffer.getToken(cap_mod.token).kind;
                if (mod_kind == .kw_var or mod_kind == .amp) {
                    lhs_out.* = children.items[0];
                    step_out.* = .{
                        .op_tok = op_child.token,
                        .open_pipe_tok = open_pipe.token,
                        .capture_mod_tok = cap_mod.token,
                        .capture_tok = cap_ident.token,
                        .close_pipe_tok = close_pipe.token,
                        .rhs_node = children.items[6],
                    };
                    return true;
                }
            }
        }
        return false;
    }

    /// Emits `orelse` or `catch [|[var | &]err|]` operator tokens for `step`.
    fn emitFallbackStepOp(self: *CstFormatter, step: FallbackChainStep) anyerror!void {
        const op_glyph: []const u8 = if (self.token_buffer.getToken(step.op_tok).kind == .kw_orelse)
            "orelse"
        else
            "catch";
        try self.emitTokenWithTrivia(step.op_tok, op_glyph, false);
        if (!step.open_pipe_tok.isNone()) {
            try self.doc_arena.emitText(" ");
            try self.emitTokenWithTrivia(step.open_pipe_tok, "|", false);
            if (!step.capture_mod_tok.isNone()) {
                const mod_kind = self.token_buffer.getToken(step.capture_mod_tok).kind;
                if (mod_kind == .kw_var) {
                    try self.emitTokenWithTrivia(step.capture_mod_tok, "var", false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(step.capture_mod_tok, "&", false);
                }
            }
            try self.emitTokenWithTrivia(step.capture_tok, null, false);
            try self.emitTokenWithTrivia(step.close_pipe_tok, "|", false);
        }
    }

    /// Step in a flattened left-associative binary `.infix_expr` chain (`DR-14` §1.2 Rule 9).
    const BreakableInfixStep = struct {
        /// Binary operator token index.
        op_tok: TokenIndex,
        /// Right-hand operand CST node index.
        rhs_node: CstNodeIndex,
    };

    /// Returns `true` if `op_kind` is a standard binary operator eligible for `DR-14` Rule 9 line-breaking.
    fn isBreakableBinaryOpKind(op_kind: TokenKind) bool {
        return switch (op_kind) {
            .dotdot,
            .dotdoteq,
            .kw_is,
            .kw_not,
            .kw_orelse,
            .kw_catch,
            => false,
            else => true,
        };
    }

    /// Recursively collects left-associative same-operator `.infix_expr` steps into `steps`.
    fn collectSameOpInfixChain(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        expected_op: ?TokenKind,
        base_out: *CstNodeIndex,
        steps: *std.ArrayList(BreakableInfixStep),
    ) !bool {
        if (self.cst_arena.getNode(node_idx).kind != .infix_expr) return false;

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);
        if (children.items.len != 3) return false;

        const lhs_child = self.cst_arena.getNode(children.items[0]);
        const op_child = self.cst_arena.getNode(children.items[1]);
        const rhs_child = self.cst_arena.getNode(children.items[2]);
        if (op_child.subtree_size != 1 or op_child.token.isNone()) return false;

        const op_kind = self.token_buffer.getToken(op_child.token).kind;
        if (!isBreakableBinaryOpKind(op_kind)) return false;
        if (expected_op) |exp_k| {
            if (op_kind != exp_k) return false;
        }

        // Preserve compact `$-K` and `$+K` offsets inside `[…]` (`DR-21` §3.3):
        if (self.index_bracket_depth > 0 and
            lhs_child.subtree_size == 1 and !lhs_child.token.isNone() and
            rhs_child.subtree_size == 1 and !rhs_child.token.isNone() and
            self.token_buffer.getToken(lhs_child.token).kind == .dollar and
            (op_kind == .minus or op_kind == .plus) and
            self.token_buffer.getToken(rhs_child.token).kind == .int_lit and
            !self.hasUnconsumedCommentsInTokenRange(
                lhs_child.token.asInt(),
                rhs_child.token.asInt(),
                true,
                true,
            ))
        {
            return false;
        }

        const lhs_id = children.items[0];
        const rhs_id = children.items[2];
        if (!(try self.collectSameOpInfixChain(lhs_id, op_kind, base_out, steps))) {
            base_out.* = lhs_id;
        }
        try steps.append(self.allocator, .{
            .op_tok = op_child.token,
            .rhs_node = rhs_id,
        });
        return true;
    }

    /// Formats an `.infix_expr`, aligning `orelse` / `catch` fallbacks and binary chains (`DR-14` §1.2, `DR-21` §3.3).
    fn formatInfixExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var fallback_lhs: CstNodeIndex = .none;
        var curr_fallback: FallbackChainStep = undefined;
        if (try self.extractFallbackStep(node_idx, &fallback_lhs, &curr_fallback)) {
            var fallback_steps: std.ArrayList(FallbackChainStep) = .empty;
            defer fallback_steps.deinit(self.allocator);

            var next_lhs: CstNodeIndex = .none;
            var next_step: FallbackChainStep = undefined;
            while (try self.extractFallbackStep(curr_fallback.rhs_node, &next_lhs, &next_step)) {
                curr_fallback.rhs_node = next_lhs;
                try fallback_steps.append(self.allocator, curr_fallback);
                curr_fallback = next_step;
            }
            try fallback_steps.append(self.allocator, curr_fallback);

            try self.formatNode(fallback_lhs);
            if (fallback_steps.items.len == 1 and
                !self.token_meta[fallback_steps.items[0].op_tok.asInt()].has_leading_newline and
                self.isBlockBodiedStmtCst(fallback_steps.items[0].rhs_node))
            {
                try self.doc_arena.emitText(" ");
                try self.emitFallbackStepOp(fallback_steps.items[0]);
                try self.doc_arena.emitText(" ");
                try self.formatNode(fallback_steps.items[0].rhs_node);
                return;
            }

            var has_fallback_newline = false;
            for (fallback_steps.items) |step| {
                if (self.token_meta[step.op_tok.asInt()].has_leading_newline) {
                    has_fallback_newline = true;
                }
            }
            const fallback_mode: GroupMode = if (has_fallback_newline) .force_break else .auto_fit;
            _ = try self.doc_arena.beginGroup(fallback_mode);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            for (fallback_steps.items) |step| {
                try self.doc_arena.emitLine();
                try self.emitFallbackStepOp(step);
                try self.doc_arena.emitText(" ");
                try self.formatNode(step.rhs_node);
            }
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.endGroup();
            return;
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        // Compact `$-K` and `$+K` integer-literal offsets inside `[…]` (`DR-21` §3.3):
        if (self.index_bracket_depth > 0 and children.items.len == 3) {
            const lhs_child = self.cst_arena.getNode(children.items[0]);
            const op_child = self.cst_arena.getNode(children.items[1]);
            const rhs_child = self.cst_arena.getNode(children.items[2]);
            if (lhs_child.subtree_size == 1 and !lhs_child.token.isNone() and
                op_child.subtree_size == 1 and !op_child.token.isNone() and
                rhs_child.subtree_size == 1 and !rhs_child.token.isNone())
            {
                const lhs_kind = self.token_buffer.getToken(lhs_child.token).kind;
                const op_kind = self.token_buffer.getToken(op_child.token).kind;
                const rhs_kind = self.token_buffer.getToken(rhs_child.token).kind;
                if (lhs_kind == .dollar and
                    (op_kind == .minus or op_kind == .plus) and
                    rhs_kind == .int_lit and
                    !self.hasUnconsumedCommentsInTokenRange(
                        lhs_child.token.asInt(),
                        rhs_child.token.asInt(),
                        true,
                        true,
                    ))
                {
                    try self.formatNode(children.items[0]);
                    try self.emitTokenWithTrivia(op_child.token, null, false);
                    try self.formatNode(children.items[2]);
                    return;
                }
            }
        }

        var base_infix: CstNodeIndex = .none;
        var infix_steps: std.ArrayList(BreakableInfixStep) = .empty;
        defer infix_steps.deinit(self.allocator);

        if (try self.collectSameOpInfixChain(node_idx, null, &base_infix, &infix_steps)) {
            _ = try self.doc_arena.beginGroup(.auto_fit);
            try self.formatNode(base_infix);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            for (infix_steps.items) |step| {
                try self.doc_arena.emitLine();
                try self.emitTokenWithTrivia(step.op_tok, null, false);
                try self.doc_arena.emitText(" ");
                try self.formatNode(step.rhs_node);
            }
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.endGroup();
            return;
        }

        var pipe_capture_count: usize = 0;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (idx > 0 and idx + 1 < children.items.len and
                child.subtree_size == 1 and !child.token.isNone())
            {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .dotdot or tok_kind == .dotdoteq) {
                    // Range operators `0..10` and `0..=10` have no spaces around `..` / `..=`:
                    try self.emitTokenWithTrivia(child.token, null, false);
                } else if (tok_kind == .kw_is) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "is", false);
                    const next_child = self.cst_arena.getNode(children.items[idx + 1]);
                    const is_followed_by_not = next_child.subtree_size == 1 and
                        !next_child.token.isNone() and
                        self.token_buffer.getToken(next_child.token).kind == .kw_not;
                    if (!is_followed_by_not) {
                        try self.doc_arena.emitText(" ");
                    }
                } else if (tok_kind == .kw_not) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "not", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .kw_catch or tok_kind == .kw_orelse) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .pipe and pipe_capture_count > 0) {
                    pipe_capture_count = 0;
                    try self.emitTokenWithTrivia(child.token, "|", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .pipe and children.items.len > 3) {
                    pipe_capture_count = 1;
                    try self.emitTokenWithTrivia(child.token, "|", false);
                } else if (pipe_capture_count == 1 and tok_kind == .kw_var) {
                    try self.emitTokenWithTrivia(child.token, "var", false);
                    try self.doc_arena.emitText(" ");
                } else if (pipe_capture_count == 1 and
                    (tok_kind == .amp or tok_kind == .underscore or isRenamableIdentifierKind(tok_kind)))
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                } else {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a `.prefix_expr` (`-x`, `not x`, `~x`, `&x`, `&mut x`, `&out x`, `&raw [mut] x`, `own x`, `..b`).
    fn formatPrefixExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if ((tok_kind == .kw_mut or tok_kind == .kw_own or
                    tok_kind == .kw_let or tok_kind == .kw_not or tok_kind == .kw_comptime or
                    tok_kind == .ident) and
                    idx + 1 < children.items.len)
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .minus and idx + 1 < children.items.len) {
                    try self.emitTokenWithTrivia(child.token, "-", false);
                    const next_tok = self.findFirstTokenInSubtree(children.items[idx + 1]);
                    if (!next_tok.isNone() and self.token_buffer.getToken(next_tok).kind == .minus) {
                        try self.doc_arena.emitText(" ");
                    }
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a chain of `.field_or_method_expr`, `.postfix_deref_expr`, `.postfix_try_expr`, and `.postfix_await_expr`.
    fn formatPostfixChain(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var chain_nodes: std.ArrayList(CstNodeIndex) = .empty;
        defer chain_nodes.deinit(self.allocator);

        var curr_id = node_idx;
        var dot_link_count: usize = 0;
        var has_user_newline = false;

        while (true) {
            const curr = self.cst_arena.getNode(curr_id);
            if (curr.kind != .field_or_method_expr and
                curr.kind != .postfix_deref_expr and
                curr.kind != .postfix_try_expr and
                curr.kind != .postfix_await_expr)
            {
                break;
            }
            var sub_children: std.ArrayList(CstNodeIndex) = .empty;
            defer sub_children.deinit(self.allocator);
            try self.collectDirectChildren(curr_id, &sub_children);
            if (sub_children.items.len < 2) break;

            if (curr.kind == .field_or_method_expr) {
                dot_link_count += 1;
                const second = self.cst_arena.getNode(sub_children.items[1]);
                if (second.subtree_size == 1 and !second.token.isNone() and
                    self.token_meta[second.token.asInt()].has_leading_newline)
                {
                    has_user_newline = true;
                }
            }
            try chain_nodes.append(self.allocator, curr_id);
            curr_id = sub_children.items[0];
        }

        const base_id = curr_id;
        std.mem.reverse(CstNodeIndex, chain_nodes.items);

        var is_qualified_path_prefix = self.cst_arena.getNode(base_id).subtree_size == 1;
        if (is_qualified_path_prefix and chain_nodes.items.len > 1) {
            for (chain_nodes.items[0 .. chain_nodes.items.len - 1]) |prefix_link_id| {
                const prefix_link = self.cst_arena.getNode(prefix_link_id);
                if (prefix_link.kind != .field_or_method_expr or
                    self.hasDirectTokenKind(prefix_link_id, .lparen))
                {
                    is_qualified_path_prefix = false;
                    break;
                }
            }
        }

        if ((dot_link_count >= 2 and !is_qualified_path_prefix) or has_user_newline) {
            const mode: GroupMode = if (has_user_newline) .force_break else .auto_fit;
            _ = try self.doc_arena.beginGroup(mode);
            try self.formatNode(base_id);
            try self.doc_arena.beginIndent(INDENT_SPACES);

            for (chain_nodes.items) |link_id| {
                const link = self.cst_arena.getNode(link_id);
                if (link.kind == .field_or_method_expr) {
                    try self.doc_arena.emitSoftLine();
                    try self.formatSingleChainSuffix(link_id);
                } else {
                    try self.formatSingleChainSuffix(link_id);
                }
            }

            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.endGroup();
        } else {
            try self.formatNode(base_id);
            for (chain_nodes.items) |link_id| {
                try self.formatSingleChainSuffix(link_id);
            }
        }
    }

    /// Formats the suffix portion (excluding `children[0]` receiver) of a postfix chain node.
    fn formatSingleChainSuffix(self: *CstFormatter, link_id: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(link_id, &children);
        if (children.items.len < 2) return;

        // Check if this `.field_or_method_expr` has a call argument list `( … )`:
        var lparen_pos: ?usize = null;
        var rparen_pos: ?usize = null;
        for (children.items[1..], 1..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tk = self.token_buffer.getToken(child.token).kind;
                if (tk == .lparen and lparen_pos == null) lparen_pos = idx;
                if (tk == .rparen) rparen_pos = idx;
            }
        }

        if (lparen_pos != null and rparen_pos != null and rparen_pos.? > lparen_pos.?) {
            const lp_idx = lparen_pos.?;
            for (children.items[1..lp_idx]) |pre_id| {
                const pre = self.cst_arena.getNode(pre_id);
                if (pre.subtree_size == 1 and !pre.token.isNone()) {
                    try self.emitTokenWithTrivia(pre.token, null, false);
                } else {
                    try self.formatNode(pre_id);
                }
            }
            // Format `( … )` call args on the method call using steerable comma rules:
            const open_tok = self.cst_arena.getNode(children.items[lp_idx]).token;
            const close_tok = self.cst_arena.getNode(children.items[rparen_pos.?]).token;

            const ArgWithSep = struct {
                arg_id: CstNodeIndex,
                comma_tok: TokenIndex = .none,
            };
            var args: std.ArrayList(ArgWithSep) = .empty;
            defer args.deinit(self.allocator);
            var has_trailing_comma = false;

            for (children.items[lp_idx + 1 .. rparen_pos.?]) |arg_child_id| {
                const arg_child = self.cst_arena.getNode(arg_child_id);
                if (arg_child.subtree_size == 1 and !arg_child.token.isNone()) {
                    if (self.token_buffer.getToken(arg_child.token).kind == .comma) {
                        has_trailing_comma = true;
                        if (args.items.len > 0) {
                            args.items[args.items.len - 1].comma_tok = arg_child.token;
                        }
                        continue;
                    }
                }
                if (arg_child.kind == .call_arg) {
                    has_trailing_comma = false;
                    try args.append(self.allocator, .{ .arg_id = arg_child_id });
                }
            }

            if (args.items.len == 0) {
                try self.formatEmptyContainer(open_tok, close_tok, "(", ")");
                return;
            }

            if (args.items.len == 1 and
                self.isHuggedSingleClosureCallArg(
                    args.items[0].arg_id,
                    open_tok,
                    close_tok,
                    has_trailing_comma,
                ))
            {
                try self.emitTokenWithTrivia(open_tok, "(", false);
                try self.formatCallArg(args.items[0].arg_id);
                try self.emitTokenWithTrivia(close_tok, ")", false);
                return;
            }

            try self.emitTokenLeadingAndGlyph(open_tok, "(", false);
            const arg_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
            _ = try self.doc_arena.beginGroup(arg_mode);
            try self.emitTrailingTrivia(open_tok);
            try self.doc_arena.emitSoftLine();
            try self.doc_arena.beginIndent(INDENT_SPACES);

            for (args.items, 0..) |entry, arg_i| {
                try self.formatCallArg(entry.arg_id);
                if (!entry.comma_tok.isNone()) {
                    try self.emitLeadingTrivia(entry.comma_tok, false);
                    self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
                }
                if (arg_i + 1 < args.items.len) {
                    try self.doc_arena.emitText(",");
                    if (!entry.comma_tok.isNone()) {
                        try self.emitTrailingTrivia(entry.comma_tok);
                    }
                    try self.doc_arena.emitLine();
                } else {
                    try self.doc_arena.emitIfBreak(",", "");
                    if (!entry.comma_tok.isNone()) {
                        try self.emitTrailingTrivia(entry.comma_tok);
                    }
                }
            }

            if (self.hasUnconsumedLeadingComments(close_tok)) {
                try self.doc_arena.emitHardLine();
                try self.emitLeadingTrivia(close_tok, true);
            }
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.emitSoftLine();
            try self.doc_arena.endGroup();
            try self.emitTokenWithTrivia(close_tok, ")", false);
            return;
        }

        for (children.items[1..]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                try self.emitTokenWithTrivia(child.token, null, false);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Returns whether `call_arg_id` is a single block-bodied closure argument that hugs `(` and `)`.
    fn isHuggedSingleClosureCallArg(
        self: *const CstFormatter,
        call_arg_id: CstNodeIndex,
        open_tok: TokenIndex,
        close_tok: TokenIndex,
        has_trailing_comma: bool,
    ) bool {
        if (has_trailing_comma or open_tok.isNone() or close_tok.isNone()) return false;
        const open_meta = self.token_meta[open_tok.asInt()];
        if (!open_meta.is_trailing_consumed and open_meta.has_trailing_comments) return false;
        if (self.hasUnconsumedLeadingComments(close_tok)) return false;

        const arg_node = self.cst_arena.getNode(call_arg_id);
        if (arg_node.kind != .call_arg or arg_node.subtree_size <= 1) return false;
        const first_arg_tok = self.findFirstTokenInSubtree(call_arg_id);
        if (first_arg_tok.isNone() or self.token_meta[first_arg_tok.asInt()].has_leading_newline) {
            return false;
        }

        const end_idx: usize = call_arg_id.asInt() + arg_node.subtree_size;
        var expr_id: CstNodeIndex = .none;
        var cursor: usize = call_arg_id.asInt() + 1;
        while (cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(cursor));
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and self.shouldSkipLeaf(child)) {
                cursor += 1;
                continue;
            }
            if (!expr_id.isNone()) return false;
            expr_id = child_id;
            cursor += @max(@as(usize, 1), child.subtree_size);
        }
        if (expr_id.isNone()) return false;
        if (self.cst_arena.getNode(expr_id).kind != .closure_expr) return false;
        return self.hasDirectChildKind(expr_id, .block);
    }

    /// Formats an `.index_expr` (`base[i, j]`).
    fn formatIndexExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatSteerableDelimitedList(node_idx, null, .lbracket, .rbracket, "[", "]", false);
    }

    /// Step in a flattened left-associative modal `.cast_expr` chain (`ADR-31A`).
    const BreakableCastStep = struct {
        /// `as` keyword token index.
        as_tok: TokenIndex,
        /// Optional modal sigil token (`%`, `|`, or `?`; `.none` for lossless `as`).
        sigil_tok: TokenIndex = .none,
        /// Target type CST node following `as` / `as%` / `as|` / `as?`.
        target_type_id: CstNodeIndex,
    };

    /// Recursively collects left-associative `.cast_expr` steps (`as`, `as%`, `as|`, `as?`) into `steps`.
    fn collectCastChain(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        base_out: *CstNodeIndex,
        steps: *std.ArrayList(BreakableCastStep),
    ) !bool {
        const cast_node = self.cst_arena.getNode(node_idx);
        if (cast_node.kind != .cast_expr or cast_node.flags.has_error) return false;

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);
        if (children.items.len != 3 and children.items.len != 4) return false;

        const lhs_id = children.items[0];
        const as_child = self.cst_arena.getNode(children.items[1]);
        if (as_child.subtree_size != 1 or as_child.token.isNone() or
            self.token_buffer.getToken(as_child.token).kind != .kw_as)
        {
            return false;
        }

        var sigil_tok: TokenIndex = .none;
        var target_type_id: CstNodeIndex = .none;
        if (children.items.len == 4) {
            const sig_child = self.cst_arena.getNode(children.items[2]);
            if (sig_child.subtree_size != 1 or sig_child.token.isNone()) return false;
            const sig_kind = self.token_buffer.getToken(sig_child.token).kind;
            if (sig_kind != .percent and sig_kind != .pipe and sig_kind != .question) return false;
            sigil_tok = sig_child.token;
            target_type_id = children.items[3];
        } else {
            target_type_id = children.items[2];
        }

        if (!(try self.collectCastChain(lhs_id, base_out, steps))) {
            base_out.* = lhs_id;
        }
        try steps.append(self.allocator, .{
            .as_tok = as_child.token,
            .sigil_tok = sigil_tok,
            .target_type_id = target_type_id,
        });
        return true;
    }

    /// Formats a `.cast_expr` (`expr as Type`, `expr as% Type`, `expr as| Type`, `expr as? Type`, `ADR-31A`).
    fn formatCastExpr(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var base_expr: CstNodeIndex = .none;
        var cast_steps: std.ArrayList(BreakableCastStep) = .empty;
        defer cast_steps.deinit(self.allocator);

        if (try self.collectCastChain(node_idx, &base_expr, &cast_steps)) {
            try self.formatNode(base_expr);
            var has_cast_newline = false;
            for (cast_steps.items) |step| {
                if (self.token_meta[step.as_tok.asInt()].has_leading_newline) {
                    has_cast_newline = true;
                }
            }
            const cast_group_mode: GroupMode = if (has_cast_newline) .force_break else .auto_fit;
            const cast_group_idx = try self.doc_arena.beginGroup(cast_group_mode);
            try self.trailing_aware_param_groups.append(self.allocator, cast_group_idx);
            try self.doc_arena.beginIndent(INDENT_SPACES);
            for (cast_steps.items) |step| {
                try self.doc_arena.emitLine();
                try self.emitTokenWithTrivia(step.as_tok, "as", false);
                if (!step.sigil_tok.isNone()) {
                    try self.emitTokenWithTrivia(step.sigil_tok, null, false);
                }
                try self.doc_arena.emitText(" ");
                try self.formatCastTargetType(step.target_type_id);
            }
            try self.doc_arena.endIndent(INDENT_SPACES);
            try self.doc_arena.endGroup();
            return;
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var has_pending_cast_sigil = false;
        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_as) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "as", false);
                    const next_is_cast_sigil = idx + 1 < children.items.len and blk_sig: {
                        const next_c = self.cst_arena.getNode(children.items[idx + 1]);
                        if (next_c.subtree_size != 1 or next_c.token.isNone()) break :blk_sig false;
                        const next_k = self.token_buffer.getToken(next_c.token).kind;
                        break :blk_sig (next_k == .percent or next_k == .pipe or next_k == .question);
                    };
                    if (next_is_cast_sigil) {
                        has_pending_cast_sigil = true;
                    } else {
                        try self.doc_arena.emitText(" ");
                    }
                } else if (has_pending_cast_sigil and
                    (tok_kind == .percent or tok_kind == .pipe or tok_kind == .question))
                {
                    has_pending_cast_sigil = false;
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (idx > 0 and self.isTypeCstNode(child_id)) {
                try self.formatCastTargetType(child_id);
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Formats a modal `.cast_expr` target (`NonCallablePrimaryType`, `ADR-31A`), parenthesizing non-primary types.
    fn formatCastTargetType(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const node = self.cst_arena.getNode(node_idx);
        if (!node.flags.has_error and node.subtree_size > 1) {
            if (node.kind == .ref_type and !self.isSliceRefTypeNode(node_idx)) {
                self.in_type_context += 1;
                defer self.in_type_context -= 1;
                var children: std.ArrayList(CstNodeIndex) = .empty;
                defer children.deinit(self.allocator);
                try self.collectDirectChildren(node_idx, &children);
                for (children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (self.isTypeCstNode(child_id)) {
                        try self.formatCastTargetType(child_id);
                    } else if (child.kind == .attribute) {
                        try self.formatAttribute(child_id);
                        if (idx + 1 < children.items.len) {
                            try self.doc_arena.emitText(" ");
                        }
                    } else if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        try self.emitTokenWithTrivia(child.token, null, false);
                        if (tok_kind == .kw_mut or tok_kind == .kw_let or
                            (tok_kind == .ident and idx + 1 < children.items.len))
                        {
                            try self.doc_arena.emitText(" ");
                        }
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                return;
            }
            if (node.kind == .mode_type and !self.hasDirectChildKind(node_idx, .closure_type)) {
                const first_tok = self.findFirstTokenInSubtree(node_idx);
                if (!first_tok.isNone() and self.token_buffer.getToken(first_tok).kind == .kw_own) {
                    self.in_type_context += 1;
                    defer self.in_type_context -= 1;
                    var children: std.ArrayList(CstNodeIndex) = .empty;
                    defer children.deinit(self.allocator);
                    try self.collectDirectChildren(node_idx, &children);
                    for (children.items, 0..) |child_id, idx| {
                        const child = self.cst_arena.getNode(child_id);
                        if (self.isTypeCstNode(child_id)) {
                            try self.formatCastTargetType(child_id);
                        } else if (child.kind == .attribute) {
                            try self.formatAttribute(child_id);
                            if (idx + 1 < children.items.len) {
                                try self.doc_arena.emitText(" ");
                            }
                        } else if (child.subtree_size == 1 and !child.token.isNone()) {
                            const tok_kind = self.token_buffer.getToken(child.token).kind;
                            try self.emitTokenWithTrivia(child.token, null, false);
                            if ((tok_kind == .kw_own or tok_kind == .ident) and idx + 1 < children.items.len) {
                                try self.doc_arena.emitText(" ");
                            }
                        } else {
                            try self.formatNode(child_id);
                        }
                    }
                    return;
                }
            }
        }
        try self.formatTypeNodeWithPrec(node_idx, .tier4_primary, false, true);
    }

    /// Returns whether `node_idx` is a CST node representing a syntactic `Type` expression (including `_` type holes).
    fn isTypeCstNode(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size == 1 and !node.token.isNone() and
            self.token_buffer.getToken(node.token).kind == .underscore)
        {
            return true;
        }
        return switch (node.kind) {
            .prim_type_node,
            .named_type,
            .ref_type,
            .ptr_type,
            .mode_type,
            .slice_or_array_type,
            .tuple_type,
            .fn_type,
            .closure_type,
            .optional_type,
            .result_type,
            .assoc_type_arg,
            .reified_type,
            .bit_field_subwidth_type,
            .intersect_bound_type,
            .union_bound_type,
            => true,
            .wildcard_pat => blk: {
                const first_tok = self.findFirstTokenInSubtree(node_idx);
                break :blk !first_tok.isNone() and self.token_buffer.getToken(first_tok).kind == .underscore;
            },
            else => false,
        };
    }

    /// Returns whether `node_idx` is a Tier 4 slice reference `&[T]`, `&mut [T]`, or `&[mut] @soa [T]`.
    fn isSliceRefTypeNode(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.kind != .ref_type or node.subtree_size <= 1) return false;
        const end_idx: usize = node_idx.asInt() + node.subtree_size;
        var target_id: CstNodeIndex = .none;
        var cursor: usize = node_idx.asInt() + 1;
        while (cursor < end_idx) {
            const child_id = CstNodeIndex.fromInt(@intCast(cursor));
            const child = self.cst_arena.getNode(child_id);
            if (self.isTypeCstNode(child_id)) {
                target_id = child_id;
                break;
            }
            if (child.kind == .attribute) {
                if (!std.mem.eql(u8, self.extractAttributeSortName(child_id), "soa")) return false;
            } else if (child.subtree_size == 1 and !self.shouldSkipLeaf(child)) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                const is_soa_tok = tok_kind == .at or
                    (tok_kind == .ident and std.mem.eql(u8, self.getTokenLexeme(child.token), "soa")) or
                    (tok_kind == .ident and std.mem.eql(u8, self.getTokenLexeme(child.token), "out"));
                if (tok_kind != .amp and tok_kind != .kw_mut and !is_soa_tok) return false;
            }
            cursor += @max(@as(usize, 1), child.subtree_size);
        }
        if (target_id.isNone()) return false;
        // Unwrap `@soa [T]` `.mode_type` wrapper when present:
        const target_node = self.cst_arena.getNode(target_id);
        if (target_node.kind == .mode_type) {
            const first_tok = self.findFirstTokenInSubtree(target_id);
            if (!first_tok.isNone() and self.token_buffer.getToken(first_tok).kind == .at) {
                const mode_end: usize = target_id.asInt() + target_node.subtree_size;
                var m_cur: usize = target_id.asInt() + 1;
                while (m_cur < mode_end) {
                    const m_child_id = CstNodeIndex.fromInt(@intCast(m_cur));
                    const m_child = self.cst_arena.getNode(m_child_id);
                    if (self.isTypeCstNode(m_child_id)) {
                        target_id = m_child_id;
                        break;
                    }
                    m_cur += @max(@as(usize, 1), m_child.subtree_size);
                }
            }
        }
        if (self.cst_arena.getNode(target_id).kind != .slice_or_array_type) return false;
        return !self.hasDirectTokenKind(target_id, .semi);
    }

    /// Matches comment-free `Option[T]` or `Result[T, E]` `.named_type` nodes for `T?` / `T!E` rewriting (`DR-22` §3.4).
    fn matchCanonicalStdlibType(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
    ) !?CanonicalStdlibType {
        const node = self.cst_arena.getNode(node_idx);
        if (node.kind != .named_type or node.subtree_size <= 1 or node.flags.has_error) return null;

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);
        if (children.items.len != 2) return null;

        const name_child = self.cst_arena.getNode(children.items[0]);
        const args_id = children.items[1];
        const args_node = self.cst_arena.getNode(args_id);
        if (name_child.subtree_size != 1 or name_child.token.isNone() or args_node.kind != .type_args or args_node.flags.has_error) {
            return null;
        }
        const name_tok = name_child.token;
        const name_rec = self.token_buffer.getToken(name_tok);
        if (name_rec.flags.is_synthesized or name_rec.kind != .type_ident) return null;
        const name_lex = self.getTokenLexeme(name_tok);
        const is_option = std.mem.eql(u8, name_lex, "Option");
        const is_result = std.mem.eql(u8, name_lex, "Result");
        if (!is_option and !is_result) return null;

        var arg_children: std.ArrayList(CstNodeIndex) = .empty;
        defer arg_children.deinit(self.allocator);
        try self.collectDirectChildren(args_id, &arg_children);
        if (arg_children.items.len < 3) return null;

        const open_child = self.cst_arena.getNode(arg_children.items[0]);
        const close_child = self.cst_arena.getNode(arg_children.items[arg_children.items.len - 1]);
        if (open_child.subtree_size != 1 or open_child.token.isNone() or
            close_child.subtree_size != 1 or close_child.token.isNone())
        {
            return null;
        }
        const close_tok = close_child.token;
        if (self.token_buffer.getToken(open_child.token).kind != .lbracket or
            self.token_buffer.getToken(close_tok).kind != .rbracket or
            self.token_buffer.getToken(close_tok).flags.is_synthesized)
        {
            return null;
        }
        if (self.hasUnconsumedCommentsInTokenRange(name_tok.asInt(), close_tok.asInt(), true, true)) {
            return null;
        }

        var type_args_buf: [2]CstNodeIndex = .{ .none, .none };
        var type_arg_count: usize = 0;
        for (arg_children.items[1 .. arg_children.items.len - 1]) |arg_child_id| {
            if (self.isTypeCstNode(arg_child_id)) {
                if (type_arg_count >= 2) return null;
                type_args_buf[type_arg_count] = arg_child_id;
                type_arg_count += 1;
            } else {
                const leaf = self.cst_arena.getNode(arg_child_id);
                if (leaf.subtree_size != 1 or leaf.token.isNone() or
                    self.token_buffer.getToken(leaf.token).kind != .comma)
                {
                    return null;
                }
            }
        }

        if (is_option and type_arg_count == 1) {
            return .{
                .option = .{
                    .name_tok = name_tok,
                    .close_bracket_tok = close_tok,
                    .inner_type_id = type_args_buf[0],
                },
            };
        }
        if (is_result and type_arg_count == 2) {
            return .{
                .result = .{
                    .name_tok = name_tok,
                    .close_bracket_tok = close_tok,
                    .ok_type_id = type_args_buf[0],
                    .err_type_id = type_args_buf[1],
                },
            };
        }
        return null;
    }

    /// Computes the intrinsic 4-tier `TypePrec` of `node_idx` (`DR-22` §1.3 & `DR-29` §2.1).
    fn intrinsicTypePrec(self: *const CstFormatter, node_idx: CstNodeIndex) !TypePrec {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size <= 1) return .tier4_primary;
        return switch (node.kind) {
            .assoc_type_arg, .intersect_bound_type, .union_bound_type, .fn_type, .closure_type => .tier0_open,
            .result_type => .tier1_result,
            .optional_type => .tier3_postfix,
            .ref_type => if (self.isSliceRefTypeNode(node_idx)) .tier4_primary else .tier2_prefix,
            .mode_type => blk: {
                if (self.hasDirectChildKind(node_idx, .closure_type)) break :blk .tier0_open;
                const first_tok = self.findFirstTokenInSubtree(node_idx);
                if (!first_tok.isNone()) {
                    const tok_kind = self.token_buffer.getToken(first_tok).kind;
                    if (tok_kind == .kw_own or tok_kind == .tilde) break :blk .tier2_prefix;
                    if (tok_kind == .ident and std.mem.eql(u8, self.getTokenLexeme(first_tok), "distinct")) {
                        break :blk .tier0_open;
                    }
                }
                break :blk .tier4_primary;
            },
            .named_type => if (try self.matchCanonicalStdlibType(node_idx)) |canon| switch (canon) {
                .option => .tier3_postfix,
                .result => .tier1_result,
            } else .tier4_primary,
            else => .tier4_primary,
        };
    }

    /// Returns whether `node_idx` ends in an unparenthesized `.fn_type` or `.closure_type` tail.
    fn hasCallableTail(self: *const CstFormatter, node_idx: CstNodeIndex) bool {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size <= 1) return false;
        return switch (node.kind) {
            .fn_type, .closure_type => true,
            .ptr_type, .ref_type, .mode_type => blk: {
                if (node.kind == .ref_type and self.isSliceRefTypeNode(node_idx)) break :blk false;
                const end_idx: usize = node_idx.asInt() + node.subtree_size;
                var last_type_child: CstNodeIndex = .none;
                var cursor: usize = node_idx.asInt() + 1;
                while (cursor < end_idx) {
                    const child_id = CstNodeIndex.fromInt(@intCast(cursor));
                    const child = self.cst_arena.getNode(child_id);
                    if (self.isTypeCstNode(child_id)) {
                        last_type_child = child_id;
                    }
                    cursor += @max(@as(usize, 1), child.subtree_size);
                }
                if (last_type_child.isNone()) break :blk false;
                break :blk self.hasCallableTail(last_type_child);
            },
            else => false,
        };
    }

    /// Marks discarded `Option[…]` / `Result[…]` wrapper tokens as consumed while preserving outer trivia.
    fn consumeStdlibTypeWrapperTokens(
        self: *CstFormatter,
        named_idx: CstNodeIndex,
        close_bracket_tok: TokenIndex,
    ) !void {
        var named_children: std.ArrayList(CstNodeIndex) = .empty;
        defer named_children.deinit(self.allocator);
        try self.collectDirectChildren(named_idx, &named_children);
        if (named_children.items.len != 2) return;

        const name_tok = self.cst_arena.getNode(named_children.items[0]).token;
        if (!name_tok.isNone() and name_tok.asInt() < self.token_meta.len) {
            self.token_meta[name_tok.asInt()].is_token_emitted = true;
            self.token_meta[name_tok.asInt()].is_leading_consumed = true;
            self.token_meta[name_tok.asInt()].is_trailing_consumed = true;
        }

        var arg_children: std.ArrayList(CstNodeIndex) = .empty;
        defer arg_children.deinit(self.allocator);
        try self.collectDirectChildren(named_children.items[1], &arg_children);
        for (arg_children.items) |arg_child_id| {
            if (self.isTypeCstNode(arg_child_id)) continue;
            const leaf = self.cst_arena.getNode(arg_child_id);
            if (leaf.subtree_size == 1 and !leaf.token.isNone() and leaf.token.asInt() < self.token_meta.len) {
                self.token_meta[leaf.token.asInt()].is_token_emitted = true;
                self.token_meta[leaf.token.asInt()].is_leading_consumed = true;
                if (leaf.token.asInt() != close_bracket_tok.asInt()) {
                    self.token_meta[leaf.token.asInt()].is_trailing_consumed = true;
                }
            }
        }
    }

    /// Formats a type CST node under the unified 4-tier `DR-22` precedence & `Option`/`Result` canonicalization rules.
    fn formatTypeNode(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        try self.formatTypeNodeWithPrec(node_idx, .tier0_open, false, false);
    }

    /// Formats `node_idx` with contextual minimum precedence `min_prec` and callable-tail parenthesization guards.
    fn formatTypeNodeWithPrec(
        self: *CstFormatter,
        node_idx: CstNodeIndex,
        min_prec: TypePrec,
        has_right_suffix: bool,
        is_wrapping_bare_callable: bool,
    ) anyerror!void {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size == 1) {
            if (!self.shouldSkipLeaf(node)) {
                self.in_type_context += 1;
                defer self.in_type_context -= 1;
                try self.emitTokenWithTrivia(node.token, null, false);
            }
            return;
        }

        const own_prec = try self.intrinsicTypePrec(node_idx);
        const needs_parens = (@backingInt(own_prec) < @backingInt(min_prec)) or
            ((has_right_suffix or is_wrapping_bare_callable) and self.hasCallableTail(node_idx));

        if (node.kind == .named_type) {
            if (try self.matchCanonicalStdlibType(node_idx)) |canon| {
                self.in_type_context += 1;
                defer self.in_type_context -= 1;
                switch (canon) {
                    .option => |opt_info| {
                        try self.emitLeadingTrivia(opt_info.name_tok, false);
                        try self.consumeStdlibTypeWrapperTokens(node_idx, opt_info.close_bracket_tok);
                        if (needs_parens) try self.beginSteerableParenWrap(false);
                        try self.formatTypeNodeWithPrec(opt_info.inner_type_id, .tier3_postfix, true, false);
                        try self.doc_arena.emitText("?");
                        if (needs_parens) try self.endSteerableParenWrap();
                        try self.emitTrailingTrivia(opt_info.close_bracket_tok);
                        return;
                    },
                    .result => |res_info| {
                        try self.emitLeadingTrivia(res_info.name_tok, false);
                        try self.consumeStdlibTypeWrapperTokens(node_idx, res_info.close_bracket_tok);
                        if (needs_parens) try self.beginSteerableParenWrap(false);
                        try self.formatTypeNodeWithPrec(res_info.ok_type_id, .tier2_prefix, true, true);
                        try self.doc_arena.emitText("!");
                        try self.formatTypeNodeWithPrec(res_info.err_type_id, .tier2_prefix, false, true);
                        if (needs_parens) try self.endSteerableParenWrap();
                        try self.emitTrailingTrivia(res_info.close_bracket_tok);
                        return;
                    },
                }
            }
        }

        const first_tok = self.findFirstTokenInSubtree(node_idx);
        if (needs_parens and !first_tok.isNone()) {
            try self.emitLeadingTrivia(first_tok, false);
        }
        if (needs_parens) {
            try self.beginSteerableParenWrap(false);
        }

        self.in_type_context += 1;
        defer self.in_type_context -= 1;

        if (node.kind == .tuple_type) {
            try self.formatSteerableDelimitedList(node_idx, null, .lparen, .rparen, "(", ")", false);
            if (needs_parens) try self.endSteerableParenWrap();
            return;
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        switch (node.kind) {
            .optional_type => {
                for (children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (idx == 0 and self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, .tier3_postfix, true, false);
                    } else if (child.subtree_size == 1 and !child.token.isNone()) {
                        try self.emitTokenWithTrivia(child.token, null, false);
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .result_type => {
                var has_seen_bang = false;
                for (children.items) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone() and
                        self.token_buffer.getToken(child.token).kind == .bang)
                    {
                        has_seen_bang = true;
                        try self.emitTokenWithTrivia(child.token, "!", false);
                    } else if (self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, .tier2_prefix, !has_seen_bang, true);
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .ptr_type => {
                for (children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, .tier4_primary, false, false);
                    } else if (child.kind == .attribute) {
                        try self.formatAttribute(child_id);
                        if (idx + 1 < children.items.len) {
                            try self.doc_arena.emitText(" ");
                        }
                    } else if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        try self.emitTokenWithTrivia(child.token, null, false);
                        if (tok_kind == .kw_mut or tok_kind == .kw_const or
                            (tok_kind == .ident and idx + 1 < children.items.len))
                        {
                            try self.doc_arena.emitText(" ");
                        }
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .ref_type => {
                const target_prec: TypePrec = if (self.isSliceRefTypeNode(node_idx)) .tier4_primary else .tier2_prefix;
                for (children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, target_prec, false, false);
                    } else if (child.kind == .attribute) {
                        try self.formatAttribute(child_id);
                        if (idx + 1 < children.items.len) {
                            try self.doc_arena.emitText(" ");
                        }
                    } else if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        try self.emitTokenWithTrivia(child.token, null, false);
                        if (tok_kind == .kw_mut or tok_kind == .kw_let or
                            (tok_kind == .ident and idx + 1 < children.items.len))
                        {
                            try self.doc_arena.emitText(" ");
                        }
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .mode_type => {
                const target_prec: TypePrec = switch (own_prec) {
                    .tier0_open => .tier0_open,
                    .tier2_prefix => .tier2_prefix,
                    else => .tier4_primary,
                };
                var idx: usize = 0;
                while (idx < children.items.len) : (idx += 1) {
                    const child_id = children.items[idx];
                    const child = self.cst_arena.getNode(child_id);
                    // Handle explicit `dyn (Read & Write)` / redundant `dyn (Write)` parens without double-wrapping (`ADR-31B`):
                    if (child.subtree_size == 1 and !child.token.isNone() and
                        self.token_buffer.getToken(child.token).kind == .lparen and
                        idx + 2 < children.items.len and
                        self.isTypeCstNode(children.items[idx + 1]))
                    {
                        const inner_id = children.items[idx + 1];
                        const close_child = self.cst_arena.getNode(children.items[idx + 2]);
                        if (close_child.subtree_size == 1 and !close_child.token.isNone() and
                            self.token_buffer.getToken(close_child.token).kind == .rparen)
                        {
                            const inner_node = self.cst_arena.getNode(inner_id);
                            const can_strip_single_dyn_parens = !node.flags.has_error and
                                inner_node.kind == .named_type and
                                (try self.matchCanonicalStdlibType(inner_id)) == null and
                                !self.hasCallableTail(inner_id) and
                                !self.hasUnconsumedCommentsInTokenRange(
                                    child.token.asInt(),
                                    close_child.token.asInt(),
                                    true,
                                    true,
                                );
                            if (can_strip_single_dyn_parens) {
                                self.markDiscardedSugarTokenConsumed(child.token);
                                try self.formatTypeNodeWithPrec(inner_id, .tier4_primary, false, false);
                                self.markDiscardedSugarTokenConsumed(close_child.token);
                            } else {
                                try self.emitTokenWithTrivia(child.token, "(", false);
                                try self.formatTypeNodeWithPrec(inner_id, .tier0_open, false, false);
                                try self.emitTokenWithTrivia(close_child.token, ")", false);
                            }
                            idx += 2;
                            continue;
                        }
                    }

                    if (self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, target_prec, false, false);
                    } else if (child.kind == .attribute) {
                        try self.formatAttribute(child_id);
                        if (idx + 1 < children.items.len) {
                            try self.doc_arena.emitText(" ");
                        }
                    } else if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        try self.emitTokenWithTrivia(child.token, null, false);
                        if ((tok_kind == .kw_own or tok_kind == .ident) and
                            idx + 1 < children.items.len)
                        {
                            try self.doc_arena.emitText(" ");
                        }
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .assoc_type_arg => {
                for (children.items) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .eq) {
                            try self.doc_arena.emitText(" ");
                            try self.emitTokenWithTrivia(child.token, "=", false);
                            try self.doc_arena.emitText(" ");
                        } else if (tok_kind == .colon) {
                            try self.emitTokenWithTrivia(child.token, ":", false);
                            try self.doc_arena.emitText(" ");
                        } else {
                            try self.emitTokenWithTrivia(child.token, null, false);
                        }
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .reified_type => {
                for (children.items) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        try self.emitTokenWithTrivia(child.token, null, false);
                    } else {
                        const saved_type_ctx = self.in_type_context;
                        self.in_type_context = 0;
                        defer self.in_type_context = saved_type_ctx;
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .bit_field_subwidth_type => {
                for (children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (idx == 0 and self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, .tier4_primary, false, false);
                    } else if (child.subtree_size == 1 and !child.token.isNone()) {
                        try self.emitTokenWithTrivia(child.token, null, false);
                    } else {
                        const saved_type_ctx = self.in_type_context;
                        self.in_type_context = 0;
                        defer self.in_type_context = saved_type_ctx;
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .slice_or_array_type => {
                var has_seen_semi = false;
                for (children.items) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .semi) {
                            has_seen_semi = true;
                            try self.emitTokenWithTrivia(child.token, ";", false);
                            try self.doc_arena.emitText(" ");
                        } else if (has_seen_semi and tok_kind != .rbracket) {
                            const saved_type_ctx = self.in_type_context;
                            self.in_type_context = 0;
                            defer self.in_type_context = saved_type_ctx;
                            try self.emitTokenWithTrivia(child.token, null, false);
                        } else {
                            try self.emitTokenWithTrivia(child.token, null, false);
                        }
                    } else if (has_seen_semi) {
                        const saved_type_ctx = self.in_type_context;
                        self.in_type_context = 0;
                        defer self.in_type_context = saved_type_ctx;
                        try self.formatNode(child_id);
                    } else if (self.isTypeCstNode(child_id)) {
                        try self.formatTypeNodeWithPrec(child_id, .tier0_open, false, false);
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            .intersect_bound_type, .union_bound_type => {
                for (children.items) |child_id| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if (tok_kind == .plus or tok_kind == .amp or tok_kind == .pipe) {
                            try self.doc_arena.emitText(" ");
                            try self.emitTokenWithTrivia(child.token, null, false);
                            try self.doc_arena.emitText(" ");
                        } else {
                            try self.emitTokenWithTrivia(child.token, null, false);
                        }
                    } else {
                        try self.formatNode(child_id);
                    }
                }
                if (needs_parens) try self.endSteerableParenWrap();
                return;
            },
            else => {},
        }

        const start_idx = if (node.kind == .fn_type or node.kind == .closure_type)
            try self.formatLeadingInlineAttributes(children.items)
        else
            0;

        var has_closed_callable_params = false;
        var callable_pipe_count: u8 = 0;
        var idx: usize = start_idx;

        if (node.kind == .fn_type) {
            var lparen_pos: ?usize = null;
            var rparen_pos: ?usize = null;
            var scan_pos: usize = start_idx;
            while (scan_pos < children.items.len) : (scan_pos += 1) {
                const scan_child = self.cst_arena.getNode(children.items[scan_pos]);
                if (scan_child.subtree_size == 1 and !scan_child.token.isNone()) {
                    const tk = self.token_buffer.getToken(scan_child.token).kind;
                    if (tk == .lparen and lparen_pos == null) {
                        lparen_pos = scan_pos;
                    } else if (tk == .rparen and lparen_pos != null and rparen_pos == null) {
                        rparen_pos = scan_pos;
                        break;
                    }
                }
            }
            if (lparen_pos != null and rparen_pos != null and rparen_pos.? > lparen_pos.?) {
                const open_idx = lparen_pos.?;
                const close_idx = rparen_pos.?;
                while (idx < open_idx) : (idx += 1) {
                    const prefix_id = children.items[idx];
                    const prefix_child = self.cst_arena.getNode(prefix_id);
                    if (prefix_child.subtree_size == 1 and !prefix_child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(prefix_child.token).kind;
                        if (tok_kind == .kw_mut or tok_kind == .kw_own or
                            tok_kind == .kw_const or tok_kind == .kw_let or
                            tok_kind == .kw_async or tok_kind == .kw_unsafe or tok_kind == .kw_extern)
                        {
                            try self.emitTokenWithTrivia(prefix_child.token, null, false);
                            try self.doc_arena.emitText(" ");
                        } else if (tok_kind == .string_lit) {
                            const abi_lex = self.getTokenLexeme(prefix_child.token);
                            const abi_override: ?[]const u8 = if (std.ascii.eqlIgnoreCase(abi_lex, "\"c\""))
                                "\"C\""
                            else
                                null;
                            try self.emitTokenWithTrivia(prefix_child.token, abi_override, false);
                            try self.doc_arena.emitText(" ");
                        } else {
                            try self.emitTokenWithTrivia(prefix_child.token, null, false);
                        }
                    } else {
                        try self.formatNode(prefix_id);
                    }
                }
                try self.formatFnTypeParamRange(children.items, open_idx, close_idx);
                has_closed_callable_params = true;
                idx = close_idx + 1;
            }
        }

        while (idx < children.items.len) : (idx += 1) {
            const child_id = children.items[idx];
            const child = self.cst_arena.getNode(child_id);
            if (child.kind == .return_type and (node.kind == .fn_type or node.kind == .closure_type)) {
                // Never strip `: unit` on `FnType` (`fn(): unit`) or `ClosureType` (`||: unit`):
                try self.formatReturnTypeWithOptions(child_id, false);
                continue;
            }
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (node.kind == .fn_type and tok_kind == .rparen) {
                    has_closed_callable_params = true;
                } else if (node.kind == .closure_type and tok_kind == .pipepipe) {
                    has_closed_callable_params = true;
                } else if (node.kind == .closure_type and tok_kind == .pipe) {
                    callable_pipe_count +|= 1;
                    if (callable_pipe_count >= 2) has_closed_callable_params = true;
                }

                if (tok_kind == .kw_mut or tok_kind == .kw_own or
                    tok_kind == .kw_const or tok_kind == .kw_let or
                    (tok_kind == .kw_async and node.kind != .named_type) or
                    tok_kind == .kw_unsafe or tok_kind == .kw_extern)
                {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .string_lit and node.kind == .fn_type) {
                    const abi_lex = self.getTokenLexeme(child.token);
                    const abi_override: ?[]const u8 = if (std.ascii.eqlIgnoreCase(abi_lex, "\"c\""))
                        "\"C\""
                    else
                        null;
                    try self.emitTokenWithTrivia(child.token, abi_override, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                    if (has_closed_callable_params and
                        (node.kind == .fn_type or node.kind == .closure_type) and
                        idx + 1 < children.items.len and
                        self.isTypeCstNode(children.items[idx + 1]))
                    {
                        try self.formatReturnTargetTypeNode(children.items[idx + 1]);
                        idx += 1;
                        continue;
                    }
                } else if (tok_kind == .semi) {
                    try self.emitTokenWithTrivia(child.token, ";", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma) {
                    const is_after_variadic = idx > 0 and
                        self.cst_arena.getNode(children.items[idx - 1]).kind == .variadic_param;
                    if (is_after_variadic) {
                        try self.emitLeadingTrivia(child.token, false);
                        self.token_meta[child.token.asInt()].is_token_emitted = true;
                        try self.emitTrailingTrivia(child.token);
                    } else {
                        try self.emitTokenWithTrivia(child.token, ",", false);
                        if (idx + 1 < children.items.len) {
                            const next_c = self.cst_arena.getNode(children.items[idx + 1]);
                            const is_close = next_c.subtree_size == 1 and !next_c.token.isNone() and
                                (self.token_buffer.getToken(next_c.token).kind == .rparen or
                                    self.token_buffer.getToken(next_c.token).kind == .pipe);
                            if (!is_close) try self.doc_arena.emitText(" ");
                        }
                    }
                } else if (tok_kind == .bang and idx > 0) {
                    try self.emitTokenWithTrivia(child.token, "!", false);
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else {
                try self.formatNode(child_id);
            }
        }
        if (needs_parens) {
            try self.endSteerableParenWrap();
        }
    }

    /// Formats the `( … )` parameter list of a `.fn_type` node with steerable `<= max_line_width` wrapping.
    fn formatFnTypeParamRange(
        self: *CstFormatter,
        children: []const CstNodeIndex,
        open_idx: usize,
        close_idx: usize,
    ) anyerror!void {
        const open_tok = self.cst_arena.getNode(children[open_idx]).token;
        const close_tok = self.cst_arena.getNode(children[close_idx]).token;

        const FnTypeParamSlice = struct {
            start_idx: usize,
            end_idx: usize,
            comma_tok: TokenIndex = .none,
            is_variadic: bool = false,
        };
        var param_entries: std.ArrayList(FnTypeParamSlice) = .empty;
        defer param_entries.deinit(self.allocator);

        var has_trailing_comma = false;
        var current_start: ?usize = null;
        var scan_i: usize = open_idx + 1;
        while (scan_i < close_idx) : (scan_i += 1) {
            const child_id = children[scan_i];
            const child = self.cst_arena.getNode(child_id);
            if (self.isZeroLengthCommentCarrierLeaf(child)) continue;
            if (child.subtree_size == 1 and !child.token.isNone() and
                self.token_buffer.getToken(child.token).kind == .comma)
            {
                if (current_start) |start_pos| {
                    const last_param_node = self.cst_arena.getNode(children[scan_i - 1]);
                    try param_entries.append(self.allocator, .{
                        .start_idx = start_pos,
                        .end_idx = scan_i,
                        .comma_tok = child.token,
                        .is_variadic = (last_param_node.kind == .variadic_param),
                    });
                    current_start = null;
                } else if (param_entries.items.len > 0) {
                    param_entries.items[param_entries.items.len - 1].comma_tok = child.token;
                }
                has_trailing_comma = true;
                continue;
            }
            has_trailing_comma = false;
            if (current_start == null) {
                current_start = scan_i;
            }
        }
        if (current_start) |start_pos| {
            const last_param_node = self.cst_arena.getNode(children[close_idx - 1]);
            try param_entries.append(self.allocator, .{
                .start_idx = start_pos,
                .end_idx = close_idx,
                .is_variadic = (last_param_node.kind == .variadic_param),
            });
        }

        if (param_entries.items.len == 0) {
            try self.formatEmptyContainer(open_tok, close_tok, "(", ")");
            return;
        }

        const is_last_variadic = param_entries.items[param_entries.items.len - 1].is_variadic;
        const group_mode: GroupMode = if (has_trailing_comma and !is_last_variadic) .force_break else .auto_fit;

        try self.emitTokenLeadingAndGlyph(open_tok, "(", false);
        const param_group_idx = try self.doc_arena.beginGroup(group_mode);
        if (group_mode == .auto_fit) {
            try self.trailing_aware_param_groups.append(self.allocator, param_group_idx);
        }
        try self.emitTrailingTrivia(open_tok);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);

        var entry_i: usize = 0;
        while (entry_i < param_entries.items.len) : (entry_i += 1) {
            const entry = param_entries.items[entry_i];

            // Coalesce adjacent `/, *,` parameter zone barriers onto one line when comment-free:
            if (entry_i + 1 < param_entries.items.len and
                entry.end_idx == entry.start_idx + 1 and
                param_entries.items[entry_i + 1].end_idx == param_entries.items[entry_i + 1].start_idx + 1)
            {
                if (self.extractZoneBarrierToken(children[entry.start_idx], .slash)) |slash_tok| {
                    if (self.extractZoneBarrierToken(children[param_entries.items[entry_i + 1].start_idx], .star)) |star_tok| {
                        if (!self.hasUnconsumedCommentsInTokenRange(slash_tok.asInt(), star_tok.asInt(), true, true)) {
                            try self.formatNode(children[entry.start_idx]);
                            if (!entry.comma_tok.isNone()) {
                                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
                                self.token_meta[entry.comma_tok.asInt()].is_leading_consumed = true;
                                self.token_meta[entry.comma_tok.asInt()].is_trailing_consumed = true;
                            }
                            try self.doc_arena.emitText(", ");
                            continue;
                        }
                    }
                }
            }

            var sub_i: usize = entry.start_idx;
            while (sub_i < entry.end_idx) : (sub_i += 1) {
                const sub_id = children[sub_i];
                const sub = self.cst_arena.getNode(sub_id);
                if (self.isZeroLengthCommentCarrierLeaf(sub)) {
                    if (!sub.token.isNone()) {
                        try self.flushUnconsumedCommentsInRange(sub.token.asInt(), sub.token.asInt() + 1, false);
                    }
                    continue;
                }
                if (sub.subtree_size == 1 and !sub.token.isNone()) {
                    const tok_kind = self.token_buffer.getToken(sub.token).kind;
                    if (tok_kind == .colon) {
                        try self.emitTokenWithTrivia(sub.token, ":", false);
                        try self.doc_arena.emitText(" ");
                    } else if (tok_kind == .kw_var or tok_kind == .kw_mut or
                        tok_kind == .kw_own or tok_kind == .kw_const or tok_kind == .kw_let)
                    {
                        try self.emitTokenWithTrivia(sub.token, null, false);
                        try self.doc_arena.emitText(" ");
                    } else {
                        const is_param_label = sub_i + 1 < entry.end_idx and blk_lbl: {
                            const next_sub = self.cst_arena.getNode(children[sub_i + 1]);
                            break :blk_lbl next_sub.subtree_size == 1 and !next_sub.token.isNone() and
                                self.token_buffer.getToken(next_sub.token).kind == .colon;
                        };
                        if (is_param_label and self.in_type_context > 0) {
                            self.in_type_context -= 1;
                            defer self.in_type_context += 1;
                            try self.emitTokenWithTrivia(sub.token, null, false);
                        } else {
                            try self.emitTokenWithTrivia(sub.token, null, false);
                        }
                    }
                } else {
                    try self.formatNode(sub_id);
                }
            }

            if (!entry.comma_tok.isNone()) {
                try self.emitLeadingTrivia(entry.comma_tok, false);
                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
            }
            if (entry_i + 1 < param_entries.items.len) {
                try self.doc_arena.emitText(",");
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
                try self.doc_arena.emitLine();
            } else {
                if (!entry.is_variadic) {
                    try self.doc_arena.emitIfBreak(",", "");
                }
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
            }
        }

        if (!close_tok.isNone() and self.hasUnconsumedLeadingComments(close_tok)) {
            try self.doc_arena.emitHardLine();
            try self.emitLeadingTrivia(close_tok, true);
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitSoftLine();
        try self.doc_arena.endGroup();
        try self.emitTokenWithTrivia(close_tok, ")", false);
    }

    /// Formats a braced pattern (`.struct_pat` or `{ … }`-bodied `.variant_pat`), suppressing `,` after `..`.
    fn formatBracedPatternNode(
        self: *CstFormatter,
        children: []const CstNodeIndex,
        op_idx: usize,
        cl_idx: usize,
    ) anyerror!void {
        {
            self.in_type_context += 1;
            defer self.in_type_context -= 1;
            for (children[0..op_idx]) |prefix_id| {
                try self.formatNode(prefix_id);
            }
        }
        try self.doc_arena.emitText(" ");

        const open_tok = self.cst_arena.getNode(children[op_idx]).token;
        const close_tok = self.cst_arena.getNode(children[cl_idx]).token;

        const PatFieldWithSep = struct {
            field_id: CstNodeIndex,
            comma_tok: TokenIndex = .none,
            is_rest: bool = false,
        };
        var fields: std.ArrayList(PatFieldWithSep) = .empty;
        defer fields.deinit(self.allocator);
        var has_trailing_comma = false;

        for (children[op_idx + 1 .. cl_idx]) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                if (self.token_buffer.getToken(child.token).kind == .comma) {
                    has_trailing_comma = true;
                    if (fields.items.len > 0) {
                        fields.items[fields.items.len - 1].comma_tok = child.token;
                    }
                    continue;
                }
            }
            has_trailing_comma = false;
            const is_rest = self.hasDirectTokenKind(child_id, .dotdot) or
                (child.subtree_size == 1 and !child.token.isNone() and
                    self.token_buffer.getToken(child.token).kind == .dotdot);
            try fields.append(self.allocator, .{
                .field_id = child_id,
                .is_rest = is_rest,
            });
        }

        if (fields.items.len == 0) {
            try self.formatEmptyContainer(open_tok, close_tok, "{", "}");
            return;
        }

        try self.emitTokenLeadingAndGlyph(open_tok, "{", false);
        const group_mode: GroupMode = if (has_trailing_comma) .force_break else .auto_fit;
        _ = try self.doc_arena.beginGroup(group_mode);
        try self.emitTrailingTrivia(open_tok);
        try self.doc_arena.emitLine();
        try self.doc_arena.beginIndent(INDENT_SPACES);

        for (fields.items, 0..) |entry, field_i| {
            try self.formatNode(entry.field_id);
            if (!entry.comma_tok.isNone()) {
                try self.emitLeadingTrivia(entry.comma_tok, false);
                self.token_meta[entry.comma_tok.asInt()].is_token_emitted = true;
            }
            if (field_i + 1 < fields.items.len) {
                try self.doc_arena.emitText(",");
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
                try self.doc_arena.emitLine();
            } else {
                if (!entry.is_rest) {
                    try self.doc_arena.emitIfBreak(",", "");
                }
                if (!entry.comma_tok.isNone()) {
                    try self.emitTrailingTrivia(entry.comma_tok);
                }
            }
        }

        if (self.hasUnconsumedLeadingComments(close_tok)) {
            try self.doc_arena.emitHardLine();
            try self.emitLeadingTrivia(close_tok, true);
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.emitLine();
        try self.doc_arena.endGroup();
        try self.emitTokenWithTrivia(close_tok, "}", false);
    }

    /// Single `| rhs` step inside a flattened `.or_pat` chain.
    const OrPatStep = struct {
        /// Pipe token preceding `rhs_id`.
        pipe_tok: TokenIndex,
        /// Right-hand pattern CST node index.
        rhs_id: CstNodeIndex,
    };

    /// Flattens a left-associative `.or_pat` chain (`A | B | C`) for comment-safe group breaking.
    fn collectOrPatChain(
        self: *const CstFormatter,
        node_idx: CstNodeIndex,
        out_first: *CstNodeIndex,
        out_steps: *std.ArrayList(OrPatStep),
    ) !void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        var pending_pipe: TokenIndex = .none;
        for (children.items) |child_id| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone() and
                self.token_buffer.getToken(child.token).kind == .pipe)
            {
                pending_pipe = child.token;
                continue;
            }
            if (out_first.isNone()) {
                if (child.kind == .or_pat) {
                    try self.collectOrPatChain(child_id, out_first, out_steps);
                } else {
                    out_first.* = child_id;
                }
            } else if (!pending_pipe.isNone()) {
                try out_steps.append(self.allocator, .{
                    .pipe_tok = pending_pipe,
                    .rhs_id = child_id,
                });
                pending_pipe = .none;
            }
        }
    }

    /// Formats an `.or_pat` (`A | B | C`), breaking before `|` when exceeding `max_line_width` or carrying comments.
    fn formatOrPat(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var first_pat: CstNodeIndex = .none;
        var steps: std.ArrayList(OrPatStep) = .empty;
        defer steps.deinit(self.allocator);
        try self.collectOrPatChain(node_idx, &first_pat, &steps);

        if (first_pat.isNone() or steps.items.len == 0) {
            try self.formatGenericChildren(node_idx);
            return;
        }

        _ = try self.doc_arena.beginGroup(.auto_fit);
        try self.formatNode(first_pat);
        try self.doc_arena.beginIndent(INDENT_SPACES);
        for (steps.items) |step| {
            try self.doc_arena.emitLine();
            try self.emitTokenWithTrivia(step.pipe_tok, "|", false);
            try self.doc_arena.emitText(" ");
            try self.formatNode(step.rhs_id);
        }
        try self.doc_arena.endIndent(INDENT_SPACES);
        try self.doc_arena.endGroup();
    }

    /// Formats a pattern CST node (`.tuple_pat`, `.slice_pat`, `.struct_pat`, `.at_pat`, `.or_pat`, `.ident_pat`).
    fn formatPatternNode(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const node = self.cst_arena.getNode(node_idx);
        switch (node.kind) {
            .or_pat => {
                try self.formatOrPat(node_idx);
                return;
            },
            .tuple_pat => {
                try self.formatSteerableDelimitedList(node_idx, null, .lparen, .rparen, "(", ")", false);
                return;
            },
            .slice_pat => {
                if (self.hasDirectTokenKind(node_idx, .semi)) {
                    var pat_children: std.ArrayList(CstNodeIndex) = .empty;
                    defer pat_children.deinit(self.allocator);
                    try self.collectDirectChildren(node_idx, &pat_children);

                    var has_seen_semi = false;
                    for (pat_children.items) |sub_id| {
                        const sub = self.cst_arena.getNode(sub_id);
                        if (sub.subtree_size == 1 and !sub.token.isNone()) {
                            const tok_kind = self.token_buffer.getToken(sub.token).kind;
                            if (tok_kind == .semi) {
                                has_seen_semi = true;
                                try self.emitTokenWithTrivia(sub.token, ";", false);
                                try self.doc_arena.emitText(" ");
                            } else if (has_seen_semi and tok_kind != .rbracket) {
                                const saved_type_ctx = self.in_type_context;
                                self.in_type_context = 0;
                                defer self.in_type_context = saved_type_ctx;
                                try self.emitTokenWithTrivia(sub.token, null, false);
                            } else {
                                try self.emitTokenWithTrivia(sub.token, null, false);
                            }
                        } else if (has_seen_semi) {
                            const saved_type_ctx = self.in_type_context;
                            self.in_type_context = 0;
                            defer self.in_type_context = saved_type_ctx;
                            try self.formatNode(sub_id);
                        } else {
                            try self.formatNode(sub_id);
                        }
                    }
                    return;
                }
                try self.formatSteerableDelimitedList(node_idx, null, .lbracket, .rbracket, "[", "]", false);
                return;
            },
            .struct_pat, .variant_pat => {
                var children: std.ArrayList(CstNodeIndex) = .empty;
                defer children.deinit(self.allocator);
                try self.collectDirectChildren(node_idx, &children);

                var lbrace_pos: ?usize = null;
                var rbrace_pos: ?usize = null;
                var lparen_pos: ?usize = null;
                var rparen_pos: ?usize = null;
                for (children.items, 0..) |child_id, idx| {
                    const child = self.cst_arena.getNode(child_id);
                    if (child.subtree_size == 1 and !child.token.isNone()) {
                        const tok_kind = self.token_buffer.getToken(child.token).kind;
                        if ((child.kind == .struct_pat_start or tok_kind == .lbrace) and lbrace_pos == null) {
                            lbrace_pos = idx;
                        } else if (tok_kind == .rbrace) {
                            rbrace_pos = idx;
                        } else if (tok_kind == .lparen and lparen_pos == null) {
                            lparen_pos = idx;
                        } else if (tok_kind == .rparen) {
                            rparen_pos = idx;
                        }
                    }
                }
                if (lbrace_pos != null and rbrace_pos != null and rbrace_pos.? > lbrace_pos.?) {
                    try self.formatBracedPatternNode(children.items, lbrace_pos.?, rbrace_pos.?);
                    return;
                }
                if (lparen_pos != null and rparen_pos != null and rparen_pos.? > lparen_pos.?) {
                    try self.formatSteerableDelimitedList(node_idx, null, .lparen, .rparen, "(", ")", false);
                    return;
                }
            },
            else => {},
        }

        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items, 0..) |child_id, idx| {
            const child = self.cst_arena.getNode(child_id);
            if (child.subtree_size == 1 and !child.token.isNone()) {
                const tok_kind = self.token_buffer.getToken(child.token).kind;
                if (tok_kind == .kw_var or tok_kind == .kw_mut or tok_kind == .kw_own) {
                    try self.emitTokenWithTrivia(child.token, null, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .colon) {
                    try self.emitTokenWithTrivia(child.token, ":", false);
                    try self.doc_arena.emitText(" ");
                } else if ((tok_kind == .colon_eq or tok_kind == .at) and node.kind == .at_pat) {
                    const bind_glyph: []const u8 = if (tok_kind == .colon_eq) ":=" else "@";
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, bind_glyph, false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .pipe) {
                    try self.doc_arena.emitText(" ");
                    try self.emitTokenWithTrivia(child.token, "|", false);
                    try self.doc_arena.emitText(" ");
                } else if (tok_kind == .comma) {
                    try self.emitTokenWithTrivia(child.token, ",", false);
                    if (idx + 1 < children.items.len) {
                        const next_c = self.cst_arena.getNode(children.items[idx + 1]);
                        const is_close = next_c.subtree_size == 1 and !next_c.token.isNone() and
                            (self.token_buffer.getToken(next_c.token).kind == .rparen or
                                self.token_buffer.getToken(next_c.token).kind == .rbrace);
                        if (!is_close) try self.doc_arena.emitText(" ");
                    }
                } else {
                    try self.emitTokenWithTrivia(child.token, null, false);
                }
            } else if (node.kind == .at_pat and child.kind == .or_pat) {
                const first_or_tok = self.findFirstTokenInSubtree(child_id);
                if (!first_or_tok.isNone()) {
                    try self.emitLeadingTrivia(first_or_tok, false);
                }
                try self.beginSteerableParenWrap(false);
                try self.formatPatternNode(child_id);
                try self.endSteerableParenWrap();
            } else {
                try self.formatNode(child_id);
            }
        }
    }

    /// Fallback helper formatting all direct children of `node_idx` sequentially.
    fn formatGenericChildren(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        var children: std.ArrayList(CstNodeIndex) = .empty;
        defer children.deinit(self.allocator);
        try self.collectDirectChildren(node_idx, &children);

        for (children.items) |child_id| {
            try self.formatNode(child_id);
        }
    }

    /// Dispatches CST node `node_idx` to its canonical `DR-03` / `DR-14` / `DR-21` / `DR-22` formatting routine.
    fn formatNode(self: *CstFormatter, node_idx: CstNodeIndex) anyerror!void {
        const node = self.cst_arena.getNode(node_idx);
        if (node.subtree_size == 1) {
            if (!self.shouldSkipLeaf(node)) {
                try self.emitTokenWithTrivia(node.token, null, false);
            }
            return;
        }

        switch (node.kind) {
            .file_end => try self.formatRoot(),
            .file_cfg_directive => try self.formatFileCfgDirective(node_idx),
            .attribute => try self.formatAttribute(node_idx),
            .visibility_modifier => try self.formatVisibilityModifier(node_idx),
            .use_item => try self.formatUseItem(node_idx),
            .use_tree, .use_module_spec, .use_symbol_tree => try self.formatUseTree(node_idx, false),
            .mod_item => try self.formatModItem(node_idx),
            .compile_assert_item => try self.formatCompileAssertItem(node_idx),
            .const_item => try self.formatConstItem(node_idx),
            .type_alias_item => try self.formatTypeAliasItem(node_idx),
            .struct_item, .union_item, .enum_item, .bit_field_item => {
                try self.formatStructOrUnionOrEnum(node_idx);
            },
            .struct_field, .bit_field_member => try self.formatStructField(node_idx),
            .tuple_struct_field => try self.formatTupleStructField(node_idx),
            .enum_variant => try self.formatEnumVariant(node_idx),
            .trait_item, .impl_item => try self.formatTraitOrImpl(node_idx),
            .impl_target_list => try self.formatImplTargetList(node_idx),
            .extern_block_item => try self.formatExternBlockItem(node_idx),
            .extern_static_item => try self.formatExternStaticItem(node_idx),
            .fn_item, .trait_member, .impl_member => try self.formatFnOrMember(node_idx),
            .subscript_item => try self.formatSubscriptItem(node_idx),
            .subscript_arm => try self.formatSubscriptArm(node_idx),
            .test_item, .bench_item => try self.formatTestOrBenchItem(node_idx),
            .fn_sig => try self.formatFnSig(node_idx),
            .fn_expr_body => try self.formatFnExprBody(node_idx),
            .return_type => try self.formatReturnType(node_idx),
            .param_list => try self.formatParamList(node_idx),
            .fn_param => try self.formatFnParam(node_idx),
            .type_params => try self.formatTypeParams(node_idx),
            .type_param => try self.formatTypeParam(node_idx),
            .where_clause => try self.formatWhereClause(node_idx),
            .where_pred => try self.formatWherePred(node_idx),
            .type_args => try self.formatTypeArgs(node_idx),
            .block => try self.formatBlock(node_idx),
            .local_decl_stmt => try self.formatLocalDeclStmt(node_idx),
            .return_stmt, .break_stmt, .continue_stmt, .yield_stmt => try self.formatJumpStmt(node_idx),
            .diverging_expr => try self.formatDivergingExpr(node_idx),
            .loop_label => try self.formatLoopLabel(node_idx),
            .defer_stmt => try self.formatDeferStmt(node_idx),
            .assign_stmt => try self.formatAssignStmt(node_idx),
            .expr_stmt => try self.formatExprStmt(node_idx),
            .empty_stmt => try self.flushNodeComments(node_idx),
            .if_expr => try self.formatIfExpr(node_idx),
            .if_cond, .while_header => try self.formatConditionHeader(node_idx),
            .else_branch => try self.formatElseBranch(node_idx),
            .for_stmt => try self.formatForStmt(node_idx),
            .for_header => try self.formatForHeader(node_idx),
            .while_stmt => try self.formatWhileStmt(node_idx),
            .loop_expr => try self.formatLoopExpr(node_idx),
            .walrus_cond_expr => try self.formatWalrusCondExpr(node_idx),
            .with_expr => try self.formatWithExpr(node_idx),
            .context_binding => try self.formatContextBinding(node_idx),
            .with_resource_binding => try self.formatWithResourceBinding(node_idx),
            .contextual_variant_expr => try self.formatContextualVariantExpr(node_idx),
            .match_expr => try self.formatMatchExpr(node_idx),
            .match_guard => try self.formatMatchGuard(node_idx),
            .match_arm => try self.formatMatchArm(node_idx),
            .call_expr => try self.formatCallExpr(node_idx),
            .call_arg => try self.formatCallArg(node_idx),
            .struct_lit_expr => try self.formatStructLitExpr(node_idx),
            .field_init => try self.formatFieldInit(node_idx),
            .view_block_expr => try self.formatViewBlockExpr(node_idx),
            .array_expr => try self.formatArrayExpr(node_idx),
            .tuple_or_paren_expr => try self.formatTupleOrParenExpr(node_idx),
            .closure_expr => try self.formatClosureExpr(node_idx),
            .closure_param => try self.formatClosureParam(node_idx),
            .infix_expr => try self.formatInfixExpr(node_idx),
            .prefix_expr => try self.formatPrefixExpr(node_idx),
            .field_or_method_expr, .postfix_deref_expr, .postfix_try_expr, .postfix_await_expr => {
                try self.formatPostfixChain(node_idx);
            },
            .index_expr => try self.formatIndexExpr(node_idx),
            .cast_expr => try self.formatCastExpr(node_idx),
            .prim_type_node,
            .named_type,
            .ref_type,
            .ptr_type,
            .mode_type,
            .slice_or_array_type,
            .tuple_type,
            .fn_type,
            .closure_type,
            .optional_type,
            .result_type,
            .assoc_type_arg,
            .reified_type,
            .bit_field_subwidth_type,
            .intersect_bound_type,
            .union_bound_type,
            => try self.formatTypeNode(node_idx),
            .wildcard_pat,
            .literal_pat,
            .range_pat,
            .tuple_pat,
            .slice_pat,
            .ident_pat,
            .at_pat,
            .variant_pat,
            .path_pat,
            .struct_pat,
            .field_pat,
            .or_pat,
            => try self.formatPatternNode(node_idx),
            else => try self.formatGenericChildren(node_idx),
        }
    }
};

// ---------------- Script Frontmatter Splicing -----------------

/// Byte-range metadata for an optional top-of-file `#!` + `--- … ---` script TOML frontmatter block.
const ScriptFrontmatterPrefix = struct {
    /// Byte offset immediately following the closing `---` fence line (including its line ending).
    fence_end: usize,
    /// `true` when at least one blank line separates the closing `---` fence from a non-empty `.cx` body.
    has_blank_separator: bool,
};

/// Returns `true` when `line_no_nl` is a TOML frontmatter `---` delimiter followed only by `' '` or `'\t'`.
fn isFrontmatterFenceLine(line_no_nl: []const u8) bool {
    if (line_no_nl.len < 3 or !std.mem.startsWith(u8, line_no_nl, "---")) return false;
    for (line_no_nl[3..]) |byte_val| {
        if (byte_val != ' ' and byte_val != '\t') return false;
    }
    return true;
}

/// Returns `true` when `rest_slice` begins with an empty/whitespace-only line terminated by `\n`.
fn hasLeadingBlankLineInSlice(rest_slice: []const u8) bool {
    var idx: usize = 0;
    while (idx < rest_slice.len) : (idx += 1) {
        const byte_val = rest_slice[idx];
        if (byte_val == '\n') return true;
        if (byte_val == '\r') {
            return idx + 1 < rest_slice.len and rest_slice[idx + 1] == '\n';
        }
        if (byte_val != ' ' and byte_val != '\t') return false;
    }
    return false;
}

/// Scans `source` for a top-of-file `[BOM][#!…\n]---\n…\n---[\n]` script TOML frontmatter prefix.
fn extractScriptFrontmatterPrefix(source: []const u8) ?ScriptFrontmatterPrefix {
    var cursor: usize = if (std.mem.startsWith(u8, source, "\xEF\xBB\xBF")) 3 else 0;
    if (cursor < source.len and std.mem.startsWith(u8, source[cursor..], "#!")) {
        const shebang_nl = std.mem.indexOfScalar(u8, source[cursor..], '\n') orelse return null;
        cursor += shebang_nl + 1;
    }
    if (cursor >= source.len) return null;
    const open_nl = std.mem.indexOfScalar(u8, source[cursor..], '\n') orelse return null;
    const open_raw = source[cursor .. cursor + open_nl];
    const open_line = if (open_raw.len > 0 and open_raw[open_raw.len - 1] == '\r')
        open_raw[0 .. open_raw.len - 1]
    else
        open_raw;
    if (!isFrontmatterFenceLine(open_line)) return null;
    cursor += open_nl + 1;

    while (cursor < source.len) {
        if (std.mem.indexOfScalar(u8, source[cursor..], '\n')) |line_nl| {
            const line_raw = source[cursor .. cursor + line_nl];
            const line_clean = if (line_raw.len > 0 and line_raw[line_raw.len - 1] == '\r')
                line_raw[0 .. line_raw.len - 1]
            else
                line_raw;
            const next_cursor = cursor + line_nl + 1;
            if (isFrontmatterFenceLine(line_clean)) {
                return .{
                    .fence_end = next_cursor,
                    .has_blank_separator = hasLeadingBlankLineInSlice(source[next_cursor..]),
                };
            }
            cursor = next_cursor;
        } else {
            const tail_raw = source[cursor..];
            const tail_clean = if (tail_raw.len > 0 and tail_raw[tail_raw.len - 1] == '\r')
                tail_raw[0 .. tail_raw.len - 1]
            else
                tail_raw;
            if (isFrontmatterFenceLine(tail_clean)) {
                return .{
                    .fence_end = source.len,
                    .has_blank_separator = false,
                };
            }
            break;
        }
    }
    return null;
}

/// Allocates a copy of `source` with non-newline bytes in `[0 .. fence_end)` blanked to `' '` (`0x20`).
fn allocateMaskedFrontmatterSource(
    allocator: std.mem.Allocator,
    source: []const u8,
    fence_end: usize,
) ![]u8 {
    const masked = try allocator.dupe(u8, source);
    var i: usize = 0;
    while (i < fence_end) : (i += 1) {
        if (masked[i] != '\n' and masked[i] != '\r') {
            masked[i] = ' ';
        }
    }
    return masked;
}

/// Splices the script frontmatter `prefix` (normalizing `\r\n` to `\n`) onto the formatted `.cx` `body_text`.
fn spliceFrontmatterAndBody(
    allocator: std.mem.Allocator,
    source: []const u8,
    prefix: ScriptFrontmatterPrefix,
    body_text: []const u8,
) ![]u8 {
    const raw_header = source[0..prefix.fence_end];
    var cr_skip_count: usize = 0;
    for (raw_header, 0..) |byte_val, i| {
        if (byte_val == '\r' and (i + 1 == raw_header.len or raw_header[i + 1] == '\n')) {
            cr_skip_count += 1;
        }
    }
    const norm_header_len = raw_header.len - cr_skip_count;
    const extra_header_nl: usize = if (raw_header.len == 0 or raw_header[raw_header.len - 1] != '\n') 1 else 0;
    const extra_sep_nl: usize = if (body_text.len > 0 and prefix.has_blank_separator) 1 else 0;

    const out_buf = try allocator.alloc(u8, norm_header_len + extra_header_nl + extra_sep_nl + body_text.len);
    var write_off: usize = 0;
    if (cr_skip_count == 0) {
        @memcpy(out_buf[0..raw_header.len], raw_header);
        write_off = raw_header.len;
    } else {
        for (raw_header, 0..) |byte_val, i| {
            if (byte_val == '\r' and (i + 1 == raw_header.len or raw_header[i + 1] == '\n')) continue;
            out_buf[write_off] = byte_val;
            write_off += 1;
        }
    }
    if (extra_header_nl == 1) {
        out_buf[write_off] = '\n';
        write_off += 1;
    }
    if (extra_sep_nl == 1) {
        out_buf[write_off] = '\n';
        write_off += 1;
    }
    if (body_text.len > 0) {
        @memcpy(out_buf[write_off .. write_off + body_text.len], body_text);
    }
    return out_buf;
}

/// Converts the body of a `/** … */` or `/*! … */` block doc comment into `line_prefix` (`"///"` or `"//!"`) lines.
pub fn renderBlockDocAsLineComments(
    allocator: std.mem.Allocator,
    inner_body: []const u8,
    line_prefix: []const u8,
    indent_slice: []const u8,
    needs_leading_newline: bool,
) ![]u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(allocator);
    if (needs_leading_newline) {
        try out.append(allocator, '\n');
        try out.appendSlice(allocator, indent_slice);
    }

    if (std.mem.indexOfAny(u8, inner_body, "\r\n") == null) {
        const clean_single = std.mem.trim(u8, inner_body, " \t");
        try out.appendSlice(allocator, line_prefix);
        if (clean_single.len > 0) {
            try out.append(allocator, ' ');
            try out.appendSlice(allocator, clean_single);
        }
        return out.toOwnedSlice(allocator);
    }

    var raw_lines: std.ArrayList([]const u8) = .empty;
    defer raw_lines.deinit(allocator);
    var scan_pos: usize = 0;
    while (scan_pos <= inner_body.len) {
        const nl_rel = std.mem.indexOfAnyPos(u8, inner_body, scan_pos, "\r\n");
        const seg_end = nl_rel orelse inner_body.len;
        try raw_lines.append(allocator, inner_body[scan_pos..seg_end]);
        if (nl_rel) |found_nl| {
            scan_pos = if (inner_body[found_nl] == '\r' and
                found_nl + 1 < inner_body.len and
                inner_body[found_nl + 1] == '\n')
                found_nl + 2
            else
                found_nl + 1;
        } else {
            break;
        }
    }

    var start_line: usize = 0;
    var end_line: usize = raw_lines.items.len;
    if (start_line < end_line and std.mem.trim(u8, raw_lines.items[start_line], " \t").len == 0) {
        start_line += 1;
    }
    if (end_line > start_line and std.mem.trim(u8, raw_lines.items[end_line - 1], " \t").len == 0) {
        end_line -= 1;
    }

    if (start_line >= end_line) {
        try out.appendSlice(allocator, line_prefix);
        return out.toOwnedSlice(allocator);
    }

    var idx = start_line;
    while (idx < end_line) : (idx += 1) {
        if (idx > start_line) {
            try out.append(allocator, '\n');
            try out.appendSlice(allocator, indent_slice);
        }
        const raw_ln = raw_lines.items[idx];
        const trimmed_left = std.mem.trimStart(u8, raw_ln, " \t");
        var payload: []const u8 = trimmed_left;
        if (std.mem.startsWith(u8, trimmed_left, "*")) {
            const after_star = trimmed_left[1..];
            if (after_star.len == 0) {
                payload = "";
            } else if (after_star[0] == ' ' or after_star[0] == '\t') {
                payload = after_star[1..];
            }
        }
        const clean_payload = std.mem.trimEnd(u8, payload, " \t");
        try out.appendSlice(allocator, line_prefix);
        if (clean_payload.len > 0) {
            try out.append(allocator, ' ');
            try out.appendSlice(allocator, clean_payload);
        }
    }
    return out.toOwnedSlice(allocator);
}

/// Collects `corex fmt --fix` patches for `E0118`, `E0229`, `E0230`, `E0234`, and `E0235` onto `fixes_out`.
fn collectPreFormatSyntaxFixes(
    allocator: std.mem.Allocator,
    parse_sink: *const DiagnosticSink,
    fixes_out: *std.ArrayList(SuggestedFix),
) !void {
    for (parse_sink.diagnostics.items) |diag_item| {
        const is_fmt_fix_diag = switch (diag_item.code) {
            .e0118_block_doc_comment_forbidden,
            .e0229_misplaced_module_doc_comment,
            .e0230_unattached_doc_comment,
            .e0234_non_binding_wildcard_let_var,
            .e0235_all_wildcard_destructuring_assign,
            => true,
            else => false,
        };
        if (!is_fmt_fix_diag) continue;
        for (diag_item.suggestions) |sug| {
            if (sug.applicability != .machine_applicable or sug.edits.len == 0) continue;
            try fixes_out.append(allocator, sug);
        }
    }
}

/// Applies up to 2 bounded pre-CST `SuggestedFix` passes (`E0118`, `E0230`, `E0234`, `E0235`) when `--fix` is active.
fn applyPreFormatSyntaxFixes(
    allocator: std.mem.Allocator,
    initial_source: []const u8,
    file_id: FileId,
) !?[]u8 {
    var owned_working: ?[]u8 = null;
    errdefer if (owned_working) |buf| allocator.free(buf);

    var pass: u8 = 0;
    while (pass < 2) : (pass += 1) {
        const active_src: []const u8 = owned_working orelse initial_source;
        var tok_buf = TokenBuffer.init(allocator);
        defer tok_buf.deinit();
        var cst_arena = LosslessCstArena.init(allocator);
        defer cst_arena.deinit();
        var ast_arena = AstArena.init(allocator);
        defer ast_arena.deinit();
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();
        var fixes: std.ArrayList(SuggestedFix) = .empty;
        defer fixes.deinit(allocator);

        _ = try parser.parseSource(active_src, file_id, &tok_buf, &cst_arena, &ast_arena, &sink, &interner);
        try collectPreFormatSyntaxFixes(allocator, &sink, &fixes);
        if (fixes.items.len == 0) break;

        const patch_res = try TransactionalPatcher.apply(
            allocator,
            active_src,
            file_id,
            fixes.items,
            &interner,
        );
        if (patch_res.applied_count == 0 or std.mem.eql(u8, active_src, patch_res.patched_source)) {
            allocator.free(patch_res.patched_source);
            break;
        }
        if (owned_working) |prev| allocator.free(prev);
        owned_working = patch_res.patched_source;
    }
    return owned_working;
}

/// Formats an already-masked `masked_source` with its corresponding `token_buffer` and `cst_arena`, then splices `prefix`.
fn formatMaskedTokensAndCstWithPrefix(
    allocator: std.mem.Allocator,
    original_source: []const u8,
    masked_source: []const u8,
    prefix: ScriptFrontmatterPrefix,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    options: FormatOptions,
) !FormatResult {
    if (hasFmtFileOffPreambleDirective(masked_source, token_buffer)) {
        return .{
            .formatted_text = try allocator.dupe(u8, original_source),
            .is_changed = false,
            .has_syntax_errors = false,
        };
    }

    const is_fix_mode = options.is_fix_mode;
    if (hasBlockingSyntaxErrors(token_buffer, cst_arena, is_fix_mode)) {
        return .{
            .formatted_text = try allocator.dupe(u8, original_source),
            .is_changed = false,
            .has_syntax_errors = true,
        };
    }

    var doc_arena = DocArena.init(allocator);
    defer doc_arena.deinit();

    var cst_formatter = try CstFormatter.init(
        allocator,
        masked_source,
        token_buffer,
        cst_arena,
        &doc_arena,
        is_fix_mode,
    );
    defer cst_formatter.deinit();
    cst_formatter.max_line_width = options.max_line_width;
    cst_formatter.own_pkg_name = options.own_pkg_name;

    try cst_formatter.formatRoot();

    var renderer = DocRenderer.init(allocator, options.max_line_width);
    defer renderer.deinit();

    const formatted_body = try renderer.render(&doc_arena);
    defer allocator.free(formatted_body);

    const spliced = try spliceFrontmatterAndBody(allocator, original_source, prefix, formatted_body);
    return .{
        .formatted_text = spliced,
        .is_changed = !std.mem.eql(u8, original_source, spliced),
        .has_syntax_errors = false,
    };
}

/// Measures the canonical post-`corex fmt` single-line width of `expr_slice`, or returns `null` if forced multiline.
fn measureCanonicalSingleLineExprWidth(
    allocator: std.mem.Allocator,
    expr_slice: []const u8,
) !?usize {
    if (expr_slice.len == 0 or std.mem.indexOfAny(u8, expr_slice, "\r\n") != null) return null;

    const wrapped_src = try std.fmt.allocPrint(
        allocator,
        "{s}{s}{s}",
        .{ FMT_HOLE_WRAPPER_PREFIX, expr_slice, FMT_HOLE_WRAPPER_SUFFIX },
    );
    defer allocator.free(wrapped_src);

    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try parser.parseSource(wrapped_src, FileId.fromInt(0), &tok_buf, &cst_arena, &ast_arena, &sink, null);
    if (sink.error_count > 0 or hasAnyErrorOrSynthesizedTokens(&tok_buf) or cst_arena.countNodes() == 0) {
        return measureSourceColumns(expr_slice);
    }

    var doc_arena = DocArena.init(allocator);
    defer doc_arena.deinit();
    var sub_fmt = try CstFormatter.init(allocator, wrapped_src, &tok_buf, &cst_arena, &doc_arena, false);
    defer sub_fmt.deinit();
    sub_fmt.in_fmt_hole_depth = 1;
    try sub_fmt.formatRoot();

    var renderer = DocRenderer.init(allocator, 4096);
    defer renderer.deinit();
    const rendered = try renderer.render(&doc_arena);
    defer allocator.free(rendered);

    if (!std.mem.startsWith(u8, rendered, FMT_HOLE_WRAPPER_PREFIX) or
        !std.mem.endsWith(u8, rendered, FMT_HOLE_WRAPPER_SUFFIX))
    {
        return null;
    }
    const inner_start = FMT_HOLE_WRAPPER_PREFIX.len;
    const inner_end = rendered.len - FMT_HOLE_WRAPPER_SUFFIX.len;
    if (inner_end < inner_start) return null;
    const formatted_expr = rendered[inner_start..inner_end];
    if (std.mem.indexOfAny(u8, formatted_expr, "\r\n") != null) return null;
    return measureSourceColumns(formatted_expr);
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Converts `ident` to `PascalCase` (`DR-03` Section 3.3 & `DR-14` Section 1.5).
pub const toPascalCase = lexer.toPascalCase;
/// Converts `ident` to `snake_case` (`DR-03` Section 3.3 & `DR-14` Section 1.5).
pub const toSnakeCase = lexer.toSnakeCase;
/// Converts `ident` to `SCREAMING_SNAKE_CASE` (`DR-03` Section 3.3 & `DR-14` Section 1.5).
pub const toScreamingSnakeCase = lexer.toScreamingSnakeCase;

/// Formats an already-tokenized `token_buffer` and `cst_arena` using `options`.
pub fn formatTokensAndCst(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    options: FormatOptions,
) anyerror!FormatResult {
    if (extractScriptFrontmatterPrefix(source)) |prefix| {
        const has_unmasked_frontmatter_tokens = token_buffer.countTokens() > 0 and
            token_buffer.getToken(TokenIndex.fromInt(0)).byte_offset < prefix.fence_end;
        if (has_unmasked_frontmatter_tokens) {
            return formatSourceWithOptions(allocator, source, FileId.fromInt(0), options);
        }
        const masked_source = try allocateMaskedFrontmatterSource(allocator, source, prefix.fence_end);
        defer allocator.free(masked_source);
        return formatMaskedTokensAndCstWithPrefix(
            allocator,
            source,
            masked_source,
            prefix,
            token_buffer,
            cst_arena,
            options,
        );
    }

    if (hasFmtFileOffPreambleDirective(source, token_buffer)) {
        return .{
            .formatted_text = try allocator.dupe(u8, source),
            .is_changed = false,
            .has_syntax_errors = false,
        };
    }

    const is_fix_mode = options.is_fix_mode;
    if (is_fix_mode) {
        if (try applyPreFormatSyntaxFixes(allocator, source, FileId.fromInt(0))) |healed_source| {
            defer allocator.free(healed_source);
            var healed_toks = TokenBuffer.init(allocator);
            defer healed_toks.deinit();
            var healed_cst = LosslessCstArena.init(allocator);
            defer healed_cst.deinit();
            var healed_ast = AstArena.init(allocator);
            defer healed_ast.deinit();
            _ = try parser.parseSource(healed_source, FileId.fromInt(0), &healed_toks, &healed_cst, &healed_ast, null, null);
            if (!hasBlockingSyntaxErrors(&healed_toks, &healed_cst, true)) {
                var doc_arena = DocArena.init(allocator);
                defer doc_arena.deinit();
                var cst_formatter = try CstFormatter.init(
                    allocator,
                    healed_source,
                    &healed_toks,
                    &healed_cst,
                    &doc_arena,
                    true,
                );
                defer cst_formatter.deinit();
                cst_formatter.max_line_width = options.max_line_width;
                cst_formatter.own_pkg_name = options.own_pkg_name;
                try cst_formatter.formatRoot();
                var renderer = DocRenderer.init(allocator, options.max_line_width);
                defer renderer.deinit();
                const formatted = try renderer.render(&doc_arena);
                return .{
                    .formatted_text = formatted,
                    .is_changed = !std.mem.eql(u8, source, formatted),
                    .has_syntax_errors = false,
                };
            }
        }
    }
    const has_errors = hasBlockingSyntaxErrors(token_buffer, cst_arena, is_fix_mode);
    if (has_errors) {
        const verbatim_copy = try allocator.dupe(u8, source);
        return .{
            .formatted_text = verbatim_copy,
            .is_changed = false,
            .has_syntax_errors = true,
        };
    }

    var doc_arena = DocArena.init(allocator);
    defer doc_arena.deinit();

    var cst_formatter = try CstFormatter.init(
        allocator,
        source,
        token_buffer,
        cst_arena,
        &doc_arena,
        is_fix_mode,
    );
    defer cst_formatter.deinit();
    cst_formatter.max_line_width = options.max_line_width;
    cst_formatter.own_pkg_name = options.own_pkg_name;

    try cst_formatter.formatRoot();

    var renderer = DocRenderer.init(allocator, options.max_line_width);
    defer renderer.deinit();

    const formatted = try renderer.render(&doc_arena);
    const is_changed = !std.mem.eql(u8, source, formatted);
    return .{
        .formatted_text = formatted,
        .is_changed = is_changed,
        .has_syntax_errors = false,
    };
}

/// Tokenizes, parses, and formats `source` according to `options` (`DR-14` Section 1).
pub fn formatSourceWithOptions(
    allocator: std.mem.Allocator,
    source: []const u8,
    file_id: FileId,
    options: FormatOptions,
) anyerror!FormatResult {
    var token_buffer = TokenBuffer.init(allocator);
    defer token_buffer.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();

    if (extractScriptFrontmatterPrefix(source)) |prefix| {
        const raw_masked = try allocateMaskedFrontmatterSource(allocator, source, prefix.fence_end);
        defer allocator.free(raw_masked);
        const healed_masked = if (options.is_fix_mode)
            try applyPreFormatSyntaxFixes(allocator, raw_masked, file_id)
        else
            null;
        defer if (healed_masked) |buf| allocator.free(buf);
        const active_masked: []const u8 = healed_masked orelse raw_masked;

        _ = try parser.parseSource(
            active_masked,
            file_id,
            &token_buffer,
            &cst_arena,
            &ast_arena,
            null,
            null,
        );
        return formatMaskedTokensAndCstWithPrefix(
            allocator,
            source,
            active_masked,
            prefix,
            &token_buffer,
            &cst_arena,
            options,
        );
    }

    if (options.is_fix_mode) {
        if (try applyPreFormatSyntaxFixes(allocator, source, file_id)) |healed_src| {
            defer allocator.free(healed_src);
            _ = try parser.parseSource(
                healed_src,
                file_id,
                &token_buffer,
                &cst_arena,
                &ast_arena,
                null,
                null,
            );
            var res = try formatTokensAndCst(
                allocator,
                healed_src,
                &token_buffer,
                &cst_arena,
                .{
                    .max_line_width = options.max_line_width,
                    .is_fix_mode = true,
                    .own_pkg_name = options.own_pkg_name,
                },
            );
            res.is_changed = !std.mem.eql(u8, source, res.formatted_text);
            return res;
        }
    }

    _ = try parser.parseSource(
        source,
        file_id,
        &token_buffer,
        &cst_arena,
        &ast_arena,
        null,
        null,
    );
    return formatTokensAndCst(allocator, source, &token_buffer, &cst_arena, options);
}

/// Tokenizes, parses, and formats `source` using canonical default `FormatOptions`.
pub fn formatSource(
    allocator: std.mem.Allocator,
    source: []const u8,
    file_id: FileId,
) !FormatResult {
    return formatSourceWithOptions(allocator, source, file_id, .{});
}

/// Formats the tightest CST sibling slice covering `[req_start_byte .. req_end_byte]` into a surgical edit.
pub fn formatByteRange(
    allocator: std.mem.Allocator,
    source: []const u8,
    token_buffer: *const TokenBuffer,
    cst_arena: *const LosslessCstArena,
    line_index: *const LineIndex,
    req_start_byte: u32,
    req_end_byte: u32,
    options: FormatOptions,
) !?RangeTextEdit {
    if (source.len == 0 or source.len > std.math.maxInt(u32)) return null;
    const source_len_u32: u32 = @intCast(source.len);
    if (line_index.countLines() == 0 or line_index.source_len != source_len_u32) return null;
    if (cst_arena.countNodes() == 0 or cst_arena.has_parse_errors) return null;
    if (!options.is_fix_mode and hasAnyErrorOrSynthesizedTokens(token_buffer)) return null;
    if (hasBlockingSyntaxErrors(token_buffer, cst_arena, options.is_fix_mode)) return null;

    const clamped_start: u32 = @min(req_start_byte, source_len_u32);
    const clamped_end: u32 = @max(clamped_start, @min(req_end_byte, source_len_u32));

    // [1] Guard `---` script frontmatter overlap before inspecting CST nodes:
    var owned_masked_source: ?[]u8 = null;
    defer if (owned_masked_source) |masked| allocator.free(masked);
    const active_source: []const u8 = if (extractScriptFrontmatterPrefix(source)) |prefix| blk: {
        if (clamped_start <= prefix.fence_end) return null;
        if (token_buffer.countTokens() > 0 and
            token_buffer.getToken(TokenIndex.fromInt(0)).byte_offset < prefix.fence_end)
        {
            return null;
        }
        const masked = try allocateMaskedFrontmatterSource(allocator, source, prefix.fence_end);
        owned_masked_source = masked;
        break :blk masked;
    } else source;

    if (hasFmtFileOffPreambleDirective(active_source, token_buffer)) return null;

    // Trim trailing `\r?\n` on whole-line selections ending at column 0 of the next line:
    var sel_end: u32 = clamped_end;
    if (sel_end > clamped_start and source[sel_end - 1] == '\n') {
        sel_end -= 1;
        if (sel_end > clamped_start and source[sel_end - 1] == '\r') {
            sel_end -= 1;
        }
    }

    var doc_arena = DocArena.init(allocator);
    defer doc_arena.deinit();

    var cst_formatter = try CstFormatter.init(
        allocator,
        active_source,
        token_buffer,
        cst_arena,
        &doc_arena,
        options.is_fix_mode,
    );
    defer cst_formatter.deinit();
    cst_formatter.max_line_width = options.max_line_width;
    cst_formatter.own_pkg_name = options.own_pkg_name;

    // [2] Locate tightest enclosing container and snap to `[first_sib .. last_sib]`:
    var containers: std.ArrayList(CstNodeIndex) = .empty;
    defer containers.deinit(allocator);
    try cst_formatter.collectEnclosingContainers(
        CstNodeIndex.fromInt(0),
        clamped_start,
        sel_end,
        &containers,
    );

    for (containers.items) |anc_id| {
        if (cst_formatter.hasFmtOffAttribute(anc_id)) return null;
    }

    var chosen_target: ?SiblingRangeTarget = null;
    var orig_start_byte: u32 = 0;
    var orig_end_byte: u32 = 0;

    var depth_idx: usize = containers.items.len;
    while (depth_idx > 0) {
        depth_idx -= 1;
        var view: ContainerView = .{};
        defer view.deinit(allocator);
        if (!(try cst_formatter.extractContainerView(containers.items[depth_idx], &view))) continue;
        if (view.siblings.items.len == 0) continue;

        const sib_count = view.siblings.items.len;
        const sib_start_lines = try allocator.alloc(u32, sib_count);
        defer allocator.free(sib_start_lines);
        const sib_end_lines = try allocator.alloc(u32, sib_count);
        defer allocator.free(sib_end_lines);

        var first_match: ?usize = null;
        var last_match: usize = 0;

        for (view.siblings.items, 0..) |sib_id, sib_i| {
            const lead_byte = cst_formatter.getNodeLeadingStartByte(sib_id);
            const trail_byte = cst_formatter.getNodeTrailingEndByte(sib_id);
            const start_line = resolveLineIndex0(line_index, lead_byte);
            const end_line = resolveLineIndex0(
                line_index,
                if (trail_byte > lead_byte) trail_byte - 1 else lead_byte,
            );
            sib_start_lines[sib_i] = start_line;
            sib_end_lines[sib_i] = end_line;

            const line_start_b = line_index.line_starts[start_line];
            const line_end_b = line_index.getLineBounds(source, end_line).end;
            const is_overlapping = if (clamped_start < sel_end)
                (clamped_start < line_end_b and sel_end > line_start_b)
            else
                (clamped_start >= line_start_b and clamped_start <= line_end_b);
            if (is_overlapping) {
                if (first_match == null) first_match = sib_i;
                last_match = sib_i;
            }
        }

        var first_idx: usize = first_match orelse return null;
        var last_idx: usize = last_match;
        var start_line_0: u32 = sib_start_lines[first_idx];
        var end_line_0: u32 = sib_end_lines[last_idx];

        // Expand slice to include any adjacent sibling sharing `start_line_0` or `end_line_0`:
        while (true) {
            var has_expanded = false;
            while (first_idx > 0 and sib_end_lines[first_idx - 1] >= start_line_0) {
                first_idx -= 1;
                start_line_0 = @min(start_line_0, sib_start_lines[first_idx]);
                end_line_0 = @max(end_line_0, sib_end_lines[first_idx]);
                has_expanded = true;
            }
            while (last_idx + 1 < sib_count and sib_start_lines[last_idx + 1] <= end_line_0) {
                last_idx += 1;
                start_line_0 = @min(start_line_0, sib_start_lines[last_idx]);
                end_line_0 = @max(end_line_0, sib_end_lines[last_idx]);
                has_expanded = true;
            }
            if (!has_expanded) break;
        }

        // Walk up to parent container if `{` or `}` shares a physical line with `[first_idx .. last_idx]`:
        if (!view.open_brace_tok.isNone() and !view.close_brace_tok.isNone()) {
            const open_line_0 = resolveLineIndex0(
                line_index,
                token_buffer.getToken(view.open_brace_tok).byte_offset,
            );
            const close_line_0 = resolveLineIndex0(
                line_index,
                token_buffer.getToken(view.close_brace_tok).byte_offset,
            );
            if (start_line_0 <= open_line_0 or end_line_0 >= close_line_0) {
                continue;
            }
            if (cst_formatter.hasUnconsumedLeadingComments(view.close_brace_tok)) {
                const close_meta = cst_formatter.token_meta[view.close_brace_tok.asInt()];
                var tr_i: u32 = close_meta.leading_start;
                var has_close_comment_collision = false;
                while (tr_i < close_meta.leading_end) : (tr_i += 1) {
                    const piece = cst_formatter.trivia_slice[tr_i];
                    if (isCommentOrShebangTrivia(piece.kind)) {
                        if (end_line_0 >= resolveLineIndex0(line_index, piece.byte_offset)) {
                            has_close_comment_collision = true;
                        }
                        break;
                    }
                }
                if (has_close_comment_collision) continue;
            }
        }

        for (view.siblings.items[first_idx .. last_idx + 1]) |sel_sib| {
            if (cst_formatter.hasFmtOffAttribute(sel_sib)) return null;
        }

        orig_start_byte = line_index.line_starts[start_line_0];
        orig_end_byte = line_index.getLineBounds(source, end_line_0).end;
        chosen_target = .{
            .first_sib = view.siblings.items[first_idx],
            .last_sib = view.siblings.items[last_idx],
            .orig_end_byte = orig_end_byte,
        };
        break;
    }

    cst_formatter.range_target = chosen_target orelse return null;
    if (orig_start_byte > orig_end_byte or orig_end_byte > source_len_u32) return null;

    // [3] Bail out if `[orig_start_byte .. orig_end_byte]` overlaps any `// corex fmt: off` span:
    for (cst_formatter.suppressed_ranges.items) |supp| {
        const has_supp_overlap = if (orig_start_byte < orig_end_byte)
            (orig_start_byte < supp.on_end and orig_end_byte > supp.off_start)
        else
            (orig_start_byte >= supp.off_start and orig_start_byte <= supp.on_end);
        if (has_supp_overlap) return null;
    }

    // [4] Format via `DocArena` / `DocRenderer` and slice `[fmt_start_byte .. fmt_end_byte]`:
    try cst_formatter.formatRoot();

    var renderer = DocRenderer.init(allocator, options.max_line_width);
    defer renderer.deinit();

    const formatted = try renderer.render(&doc_arena);
    defer allocator.free(formatted);

    const fmt_start = renderer.range_start_byte orelse return null;
    const fmt_end = renderer.range_end_byte orelse return null;
    if (fmt_start > fmt_end or fmt_end > formatted.len) return null;

    // [5] Trim common prefix and suffix bytes while preserving UTF-8 scalar boundaries:
    var edit_orig_start: usize = orig_start_byte;
    var edit_orig_end: usize = orig_end_byte;
    var orig_slice: []const u8 = source[edit_orig_start..edit_orig_end];
    var fmt_slice: []const u8 = formatted[fmt_start..fmt_end];

    var prefix_len: usize = 0;
    const max_prefix = @min(orig_slice.len, fmt_slice.len);
    while (prefix_len < max_prefix and orig_slice[prefix_len] == fmt_slice[prefix_len]) : (prefix_len += 1) {}
    while (prefix_len > 0 and prefix_len < orig_slice.len and (orig_slice[prefix_len] & 0xC0) == 0x80) {
        prefix_len -= 1;
    }
    edit_orig_start += prefix_len;
    orig_slice = orig_slice[prefix_len..];
    fmt_slice = fmt_slice[prefix_len..];

    var suffix_len: usize = 0;
    const max_suffix = @min(orig_slice.len, fmt_slice.len);
    while (suffix_len < max_suffix and
        orig_slice[orig_slice.len - 1 - suffix_len] == fmt_slice[fmt_slice.len - 1 - suffix_len]) : (suffix_len += 1)
    {}
    while (suffix_len > 0 and (orig_slice[orig_slice.len - suffix_len] & 0xC0) == 0x80) {
        suffix_len -= 1;
    }
    edit_orig_end -= suffix_len;
    orig_slice = orig_slice[0 .. orig_slice.len - suffix_len];
    fmt_slice = fmt_slice[0 .. fmt_slice.len - suffix_len];

    if (orig_slice.len == 0 and fmt_slice.len == 0) return null;

    return .{
        .start_byte = @intCast(edit_orig_start),
        .end_byte = @intCast(edit_orig_end),
        .replacement = try allocator.dupe(u8, fmt_slice),
    };
}

/// Returns whether rewriting a braced `if` expression at `[if_start_byte, if_end_byte)` in `source`
/// into an inline `if cond => arm` chain fits within `MAX_LINE_WIDTH` (`100` columns) under `corex fmt`
/// without wrapping any condition or arm expression across multiple lines.
pub fn fitsInlineFatArrowIfLineBudget(
    allocator: std.mem.Allocator,
    source: []const u8,
    if_start_byte: u32,
    if_end_byte: u32,
    cond_slices: []const []const u8,
    arm_slices: []const []const u8,
    needs_parens: bool,
    is_direct_fn_expr_body: bool,
) !bool {
    if (cond_slices.len == 0 or cond_slices.len > 4 or arm_slices.len != cond_slices.len + 1) {
        return false;
    }

    var cond_lens: [4]usize = undefined;
    var arm_lens: [5]usize = undefined;
    for (cond_slices, 0..) |cond_str, idx| {
        cond_lens[idx] = (try measureCanonicalSingleLineExprWidth(allocator, cond_str)) orelse return false;
    }
    for (arm_slices, 0..) |arm_str, idx| {
        arm_lens[idx] = (try measureCanonicalSingleLineExprWidth(allocator, arm_str)) orelse return false;
    }

    const clamped_start = @min(@as(usize, if_start_byte), source.len);
    const line_bol: usize = if (std.mem.lastIndexOfScalar(u8, source[0..clamped_start], '\n')) |nl_idx|
        nl_idx + 1
    else
        0;

    var if_start_col: usize = 0;
    const line_prefix_slice = source[line_bol..clamped_start];
    if (std.mem.indexOfAny(u8, line_prefix_slice, "\r\t") == null) {
        if_start_col = measureSourceColumns(line_prefix_slice);
    } else {
        var seg_start: usize = 0;
        var seg_i: usize = 0;
        while (seg_i < line_prefix_slice.len) : (seg_i += 1) {
            const byte_val = line_prefix_slice[seg_i];
            if (byte_val == '\r' or byte_val == '\t') {
                if (seg_i > seg_start) {
                    if_start_col += measureSourceColumns(line_prefix_slice[seg_start..seg_i]);
                }
                if (byte_val == '\t') {
                    if_start_col += INDENT_SPACES;
                }
                seg_start = seg_i + 1;
            }
        }
        if (seg_i > seg_start) {
            if_start_col += measureSourceColumns(line_prefix_slice[seg_start..seg_i]);
        }
    }

    var line_base_indent: usize = 0;
    var indent_scan = line_bol;
    while (indent_scan < source.len) : (indent_scan += 1) {
        if (source[indent_scan] == ' ') {
            line_base_indent += 1;
        } else if (source[indent_scan] == '\t') {
            line_base_indent += INDENT_SPACES;
        } else {
            break;
        }
    }

    var scan_after = @min(@as(usize, if_end_byte), source.len);
    while (scan_after < source.len and (source[scan_after] == ' ' or source[scan_after] == '\t')) : (scan_after += 1) {}
    var trailing_punct_len: usize = 0;
    if (scan_after < source.len) {
        switch (source[scan_after]) {
            ';', ',' => trailing_punct_len = 1,
            '{' => trailing_punct_len = 2,
            '\r', '\n', '}' => trailing_punct_len = 0,
            else => {
                if (!(scan_after + 1 < source.len and source[scan_after] == '/' and source[scan_after + 1] == '/')) {
                    var cur_after = scan_after;
                    while (cur_after < source.len) : (cur_after += 1) {
                        const after_byte = source[cur_after];
                        if (after_byte == '\r' or after_byte == '\n' or after_byte == '}' or after_byte == '{') break;
                        if (after_byte == '/' and cur_after + 1 < source.len and source[cur_after + 1] == '/') break;
                        trailing_punct_len += 1;
                        if (after_byte == ';' or after_byte == ',') break;
                    }
                }
            },
        }
    }

    const paren_len: usize = if (needs_parens) 1 else 0;
    const max_width: usize = MAX_LINE_WIDTH;

    if (cond_slices.len == 1) {
        const flat_len = paren_len + "if ".len + cond_lens[0] + " => ".len + arm_lens[0] +
            " else ".len + arm_lens[1] + paren_len;
        if (if_start_col + flat_len + trailing_punct_len <= max_width) {
            return true;
        }
    }

    const is_aligned_fn_body = is_direct_fn_expr_body and !needs_parens;
    const fn_body_indent = if (if_start_col == line_base_indent)
        line_base_indent
    else
        line_base_indent + INDENT_SPACES;
    const first_line_col = if (is_aligned_fn_body) fn_body_indent else if_start_col;
    const cont_indent = if (is_aligned_fn_body) fn_body_indent else line_base_indent + INDENT_SPACES;

    if (first_line_col + paren_len + "if ".len + cond_lens[0] + " => ".len + arm_lens[0] > max_width) {
        return false;
    }
    var chain_idx: usize = 1;
    while (chain_idx < cond_slices.len) : (chain_idx += 1) {
        if (cont_indent + "else if ".len + cond_lens[chain_idx] + " => ".len + arm_lens[chain_idx] > max_width) {
            return false;
        }
    }
    if (cont_indent + "else ".len + arm_lens[cond_slices.len] + paren_len + trailing_punct_len > max_width) {
        return false;
    }
    return true;
}

/// Extracts and normalizes `[package].name` (`kebab-case` -> `snake_case`) from raw `corex.toml` bytes (`DR-30`).
pub fn extractManifestOwnPkgSnakeAlloc(
    allocator: std.mem.Allocator,
    toml_bytes: []const u8,
) std.mem.Allocator.Error!?[]u8 {
    var content = toml_bytes;
    if (std.mem.startsWith(u8, content, "\xEF\xBB\xBF")) {
        content = content[3..];
    }

    var is_in_package_section = false;
    var line_iter = std.mem.splitScalar(u8, content, '\n');
    while (line_iter.next()) |raw_line| {
        // Strip unquoted `#` TOML comment without backtracking:
        var active_quote: u8 = 0;
        var is_escaped = false;
        var comment_pos: usize = raw_line.len;
        for (raw_line, 0..) |byte_val, idx| {
            if (is_escaped) {
                is_escaped = false;
                continue;
            }
            if (active_quote == '"' and byte_val == '\\') {
                is_escaped = true;
                continue;
            }
            if (active_quote == 0) {
                if (byte_val == '"' or byte_val == '\'') {
                    active_quote = byte_val;
                } else if (byte_val == '#') {
                    comment_pos = idx;
                    break;
                }
            } else if (byte_val == active_quote) {
                active_quote = 0;
            }
        }

        const trimmed_line = std.mem.trim(u8, raw_line[0..comment_pos], " \t\r");
        if (trimmed_line.len == 0) continue;

        if (trimmed_line[0] == '[') {
            if (trimmed_line.len >= 2 and
                trimmed_line[1] != '[' and
                trimmed_line[trimmed_line.len - 1] == ']')
            {
                const section_name = std.mem.trim(u8, trimmed_line[1 .. trimmed_line.len - 1], " \t");
                is_in_package_section = std.mem.eql(u8, section_name, "package");
            } else {
                is_in_package_section = false;
            }
            continue;
        }

        if (!is_in_package_section) continue;
        const eq_idx = std.mem.indexOfScalar(u8, trimmed_line, '=') orelse continue;
        const key_name = std.mem.trim(u8, trimmed_line[0..eq_idx], " \t");
        if (!std.mem.eql(u8, key_name, "name")) continue;

        const val_part = std.mem.trimStart(u8, trimmed_line[eq_idx + 1 ..], " \t");
        if (val_part.len < 2) continue;
        const open_quote = val_part[0];
        if (open_quote != '"' and open_quote != '\'') continue;

        var close_idx: ?usize = null;
        var str_escaped = false;
        var str_i: usize = 1;
        while (str_i < val_part.len) : (str_i += 1) {
            const ch_byte = val_part[str_i];
            if (str_escaped) {
                str_escaped = false;
                continue;
            }
            if (open_quote == '"' and ch_byte == '\\') {
                str_escaped = true;
                continue;
            }
            if (ch_byte == open_quote) {
                close_idx = str_i;
                break;
            }
        }
        const end_quote = close_idx orelse continue;
        const raw_pkg_name = std.mem.trim(u8, val_part[1..end_quote], " \t");
        if (raw_pkg_name.len == 0) continue;

        const normalized = try allocator.alloc(u8, raw_pkg_name.len);
        for (raw_pkg_name, 0..) |byte_val, char_i| {
            normalized[char_i] = if (byte_val == '-') '_' else std.ascii.toLower(byte_val);
        }
        return normalized;
    }
    return null;
}

/// Walks upward from `file_path` (up to `16` ancestor directories) to discover the nearest `corex.toml` `[package].name`.
pub fn discoverNearestOwnPkgSnakeAlloc(
    allocator: std.mem.Allocator,
    io: std.Io,
    file_path: []const u8,
) std.mem.Allocator.Error!?[]u8 {
    if (file_path.len == 0) return null;

    var cur_rel_opt: ?[]const u8 = std.fs.path.dirname(file_path);
    var hops: usize = 0;
    while (cur_rel_opt) |dir_slice| : (hops += 1) {
        if (hops >= 16) return null;
        const manifest_path = try std.fs.path.join(allocator, &.{ dir_slice, "corex.toml" });
        defer allocator.free(manifest_path);
        if (std.Io.Dir.cwd().readFileAlloc(
            io,
            manifest_path,
            allocator,
            .limited(vfs_sourcemap.MAX_SOURCE_FILE_BYTES),
        )) |toml_bytes| {
            defer allocator.free(toml_bytes);
            if (try extractManifestOwnPkgSnakeAlloc(allocator, toml_bytes)) |pkg_snake| {
                return pkg_snake;
            }
        } else |_| {}
        cur_rel_opt = std.fs.path.dirname(dir_slice);
    }

    if (std.fs.path.isAbsolute(file_path)) return null;

    const real_cwd = std.Io.Dir.cwd().realPathFileAlloc(io, ".", allocator) catch return null;
    defer allocator.free(real_cwd);

    var cur_abs_opt: ?[]const u8 = real_cwd;
    while (cur_abs_opt) |abs_dir| : (hops += 1) {
        if (hops >= 16) break;
        const manifest_path = try std.fs.path.join(allocator, &.{ abs_dir, "corex.toml" });
        defer allocator.free(manifest_path);
        if (std.Io.Dir.cwd().readFileAlloc(
            io,
            manifest_path,
            allocator,
            .limited(vfs_sourcemap.MAX_SOURCE_FILE_BYTES),
        )) |toml_bytes| {
            defer allocator.free(toml_bytes);
            if (try extractManifestOwnPkgSnakeAlloc(allocator, toml_bytes)) |pkg_snake| {
                return pkg_snake;
            }
        } else |_| {}
        const parent_opt = std.fs.path.dirname(abs_dir);
        if (parent_opt != null and std.mem.eql(u8, parent_opt.?, abs_dir)) break;
        cur_abs_opt = parent_opt;
    }
    return null;
}

// ---------------------------------------- MAIN -----------------------------------------

test "test_doc_inst_is_exact_8_bytes_and_arena_backpatches_flat_width" {
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(DocInst));

    var arena = DocArena.init(std.testing.allocator);
    defer arena.deinit();

    const grp_idx = try arena.beginGroup(.auto_fit);
    try arena.emitText("fn foo(");
    try arena.emitSoftLine();
    try arena.emitText("x: i32");
    try arena.emitIfBreak(",", "");
    try arena.emitSoftLine();
    try arena.emitText(")");
    try arena.endGroup();

    // "fn foo(" (7) + "x: i32" (6) + ")" (1) = 14 columns in flat mode:
    try std.testing.expectEqual(@as(u16, 14), arena.instructions.items[grp_idx].flat_width);

    // Poisoned group with `.hard_line` must backpatch `INF_WIDTH` (`0xFFFF`):
    const broken_idx = try arena.beginGroup(.auto_fit);
    try arena.emitText("a");
    try arena.emitHardLine();
    try arena.emitText("b");
    try arena.endGroup();
    try std.testing.expectEqual(INF_WIDTH, arena.instructions.items[broken_idx].flat_width);
}

test "test_doc_renderer_flushes_line_suffix_comments_and_clamps_blank_lines" {
    var arena = DocArena.init(std.testing.allocator);
    defer arena.deinit();

    try arena.emitText("let a = 1;");
    try arena.emitLineSuffix("// first comment");
    try arena.emitBlankLine();
    try arena.emitBlankLine();
    try arena.emitText("let b = 2;");

    var renderer = DocRenderer.init(std.testing.allocator, MAX_LINE_WIDTH);
    defer renderer.deinit();
    const out = try renderer.render(&arena);
    defer std.testing.allocator.free(out);

    try std.testing.expectEqualStrings(
        "let a = 1;  // first comment\n\nlet b = 2;\n",
        out,
    );
}

test "test_format_use_tree_sorting_and_trailing_comma_steerability" {
    const src_flat =
        "use cx/col.{HashMap, BTreeMap, Vec};\n" ++
        "use cx/mem;\n";
    var res_flat = try formatSource(std.testing.allocator, src_flat, FileId.fromInt(0));
    defer res_flat.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(
        "use cx/col.{BTreeMap, HashMap, Vec};\n" ++
            "use cx/mem;\n",
        res_flat.formatted_text,
    );

    // Trailing comma inside `use` braces forces multiline break:
    const src_broken = "use cx/col.{Vec, BTreeMap,};\n";
    var res_broken = try formatSource(std.testing.allocator, src_broken, FileId.fromInt(0));
    defer res_broken.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(
        "use cx/col.{\n" ++
            "    BTreeMap,\n" ++
            "    Vec,\n" ++
            "};\n",
        res_broken.formatted_text,
    );
}

test "test_format_columnar_grid_array_with_more_than_8_elements" {
    const src =
        "fn main() {\n" ++
        "    let table = [\n" ++
        "        1, 20, 300, 4, 50, 600, 7, 80, 900, 10,\n" ++
        "    ];\n" ++
        "}\n";
    var res = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);

    const expected =
        "fn main() {\n" ++
        "    let table = [\n" ++
        "          1,  20, 300,   4,  50, 600,   7,  80,\n" ++
        "        900,  10,\n" ++
        "    ];\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected, res.formatted_text);
}

test "test_format_method_chains" {
    const src =
        "fn process() {\n" ++
        "    let res = input\n" ++
        "        .parse()\n" ++
        "        .validate();\n" ++
        "    let items = data\n" ++
        "        .iter()\n" ++
        "        .collect()?;\n" ++
        "}\n";
    var res = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(src, res.formatted_text);
}

test "test_format_strips_redundant_outer_parens_and_redundant_semicolons" {
    const src =
        "fn check(val: i32) {\n" ++
        "    ;\n" ++
        "    if (val > 0) {\n" ++
        "        while (val > 10) {\n" ++
        "            break;\n" ++
        "        };\n" ++
        "    };\n" ++
        "    for item in (0..10) {\n" ++
        "        match (item) {\n" ++
        "            0 => {},\n" ++
        "            _ => {},\n" ++
        "        };\n" ++
        "    };\n" ++
        "}\n";
    var res = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);

    const expected =
        "fn check(val: i32) {\n" ++
        "    if val > 0 {\n" ++
        "        while val > 10 {\n" ++
        "            break;\n" ++
        "        }\n" ++
        "    }\n" ++
        "    for item in 0..10 {\n" ++
        "        match item {\n" ++
        "            0 => {},\n" ++
        "            _ => {},\n" ++
        "        }\n" ++
        "    }\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected, res.formatted_text);
}

test "test_format_preserves_100_percent_comments_and_is_idempotent" {
    const src =
        "// Module header comment\n" ++
        "struct Point {\n" ++
        "    x: i32, // trailing on x\n" ++
        "    // leading on y\n" ++
        "    y: i32\n" ++
        "}\n" ++
        "fn empty_fn() {\n" ++
        "    // dangling comment in empty block\n" ++
        "}\n" ++
        "// trailing EOF comment\n";

    var pass1 = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);

    const expected =
        "// Module header comment\n" ++
        "struct Point {\n" ++
        "    x: i32,  // trailing on x\n" ++
        "    // leading on y\n" ++
        "    y: i32,\n" ++
        "}\n\n" ++
        "fn empty_fn() {\n" ++
        "    // dangling comment in empty block\n" ++
        "}\n" ++
        "// trailing EOF comment\n";
    try std.testing.expectEqualStrings(expected, pass1.formatted_text);

    // Verify `fmt(fmt(source)) == fmt(source)` idempotency:
    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
    try std.testing.expect(!pass2.is_changed);
}

test "test_format_honors_corex_fmt_off_and_on_directives" {
    const src =
        "const A: i32 = 1;\n\n" ++
        "// corex fmt: off\n" ++
        "const   RAW_MATRIX:   i32  =   42;\n" ++
        "// corex fmt: on\n\n" ++
        "const B: i32 = 2;\n";

    var res = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(src, res.formatted_text);
}

test "test_format_fix_mode_normalizes_casing_and_inserts_missing_semicolons" {
    const src =
        "const max_limit: i32 = 100\n" ++
        "struct my_point {\n" ++
        "     XVal: i32,\n" ++
        "}\n" ++
        "fn ComputeSum(InputVal: i32): i32 {\n" ++
        "    let LocalTotal = InputVal + max_limit\n" ++
        "    return LocalTotal\n" ++
        "}\n";

    var res = try formatSourceWithOptions(
        std.testing.allocator,
        src,
        FileId.fromInt(0),
        .{ .is_fix_mode = true },
    );
    defer res.deinit(std.testing.allocator);

    const expected =
        "const MAX_LIMIT: i32 = 100;\n\n" ++
        "struct MyPoint {\n" ++
        "    x_val: i32,\n" ++
        "}\n\n" ++
        "fn compute_sum(input_val: i32): i32 {\n" ++
        "    let local_total = input_val + MAX_LIMIT;\n" ++
        "    return local_total;\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected, res.formatted_text);
    try std.testing.expect(res.is_changed);
}

test "test_format_broken_syntax_falls_back_safely" {
    const broken_src = "fn broken( { let x = ; }\n";
    var res = try formatSource(std.testing.allocator, broken_src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(broken_src, res.formatted_text);
    try std.testing.expect(!res.is_changed);
    try std.testing.expect(res.has_syntax_errors);
}

test "test_format_red_team_syntax_constructs_and_patterns" {
    const src =
        "unsafe impl Send for Foo {}\n\n" ++
        "type Callback = unsafe fn(lhs: i32, rhs: i32): i32;\n" ++
        "type AsyncTask = async fn(input_val: i32): i32;\n\n" ++
        "impl Grid {\n" ++
        "    subscript(idx: usize): &i32 { & => &self.cells[idx], &mut => &mut self.cells[idx] }\n" ++
        "}\n\n" ++
        "fn evaluate(point_val: Point, opt_val: Option): i32 {\n" ++
        "    let neg_one = -point_val.x;\n" ++
        "    let double_neg = - -neg_one;\n" ++
        "    match point_val {\n" ++
        "        Point { x, y, .. } => x + y,\n" ++
        "    }\n" ++
        "    return match opt_val {\n" ++
        "        Option.Some(inner_val) => inner_val,\n" ++
        "        Option.Pair { first_val, second_val } => first_val + second_val,\n" ++
        "        _ => double_neg,\n" ++
        "    };\n" ++
        "}\n";

    var res = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(src, res.formatted_text);
    try std.testing.expect(!res.is_changed);
}

test "test_format_red_team_comments_and_idempotency" {
    const src =
        "use cx/io.{\n" ++
        "    Read, // comment on Read\n" ++
        "    Write,\n" ++
        "    // comment before close brace\n" ++
        "};\n\n" ++
        "fn comment_edges(cond: bool): i32 {\n" ++
        "    ; // comment on empty stmt\n" ++
        "    let assigned =\n" ++
        "        // comment after eq\n" ++
        "        42;\n" ++
        "    if (\n" ++
        "        // keep parens\n" ++
        "        cond\n" ++
        "    ) {\n" ++
        "        defer {\n" ++
        "            let clean = 1;\n" ++
        "            _ = clean;\n" ++
        "        }\n" ++
        "        // comment before stripped defer semi\n" ++
        "        ;\n" ++
        "    }\n" ++
        "    // comment before stripped if semi\n" ++
        "    ;\n" ++
        "    return assigned;\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);

    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "Read,  // comment on Read") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "// comment before close brace") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "// comment on empty stmt") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "// comment after eq\n    42;") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "// keep parens") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "// comment before stripped defer semi") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "// comment before stripped if semi") != null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
    try std.testing.expect(!pass2.is_changed);
}

test "test_format_red_team_role_aware_fix_renaming" {
    const src =
        "struct foo {\n" ++
        "    inner_val: i32,\n" ++
        "}\n\n" ++
        "fn process_item(foo: foo): i32 {\n" ++
        "    return foo.inner_val;\n" ++
        "}\n";

    var res = try formatSourceWithOptions(
        std.testing.allocator,
        src,
        FileId.fromInt(0),
        .{ .is_fix_mode = true },
    );
    defer res.deinit(std.testing.allocator);

    const expected =
        "struct Foo {\n" ++
        "    inner_val: i32,\n" ++
        "}\n\n" ++
        "fn process_item(foo: Foo): i32 {\n" ++
        "    return foo.inner_val;\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected, res.formatted_text);
}

test "test_format_phase5_comptime_intrinsics_and_is_pattern_idempotence" {
    const src =
        "fn inspect[T](comptime label: str, status: Status): usize {\n" ++
        "    @compile_assert(@size_of[T]() > 0, label);\n" ++
        "    comptime {\n" ++
        "        @compile_assert(true, \"ok\");\n" ++
        "    };\n" ++
        "    comptime if @size_of[T]() == 8 {\n" ++
        "        let sz = @align_of[T]();\n" ++
        "    };\n" ++
        "    comptime for idx in 0..4 {\n" ++
        "        let step = idx;\n" ++
        "    }\n" ++
        "    if status is Ready {\n" ++
        "        return comptime @size_of[T]();\n" ++
        "    }\n" ++
        "    return 0;\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);

    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "fn inspect[T](comptime label: str, status: Status): usize") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "@compile_assert(@size_of[T]() > 0, label);") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "comptime for idx in 0..4 {") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "if status is Ready {") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "return comptime @size_of[T]();") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    };\n") == null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);

    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
    try std.testing.expect(!pass2.is_changed);
}

test "test_format_dr21_surface_elevations_and_legacy_coloncolon_bailout" {
    const src =
        "fn is_empty(buf: &[u8]): bool => buf.len() == 0;\n\n" ++
        "fn process(items: &[u32], opt_val: Option[u32], raw: str): usize {\n" ++
        "    if (count := items.len()) > 0 and opt_val is not .None {\n" ++
        "        with context.allocator = arena, context.logger = log {\n" ++
        "            let parsed = parse_usize(trim(raw)) catch |err| 0;\n" ++
        "            let found = ^search for item, idx in items[1..$ - 1] {\n" ++
        "                if item == parsed {\n" ++
        "                    break ^search idx;\n" ++
        "                }\n" ++
        "            } orelse return 0;\n" ++
        "            match items {\n" ++
        "                whole := [first, ..&middle, last] => return found + whole.len(),\n" ++
        "                _ => return count,\n" ++
        "            }\n" ++
        "        }\n" ++
        "    }\n" ++
        "    return 0;\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "if (count := items.len()) > 0 and opt_val is not .None {") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "items[1..$-1]") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "} orelse return 0;") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "whole := [first, ..&middle, last]") != null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
    try std.testing.expect(!pass2.is_changed);

    // Legacy `::` emits `E0112` (`has_lexer_error`), causing safe verbatim formatter bailout:
    const legacy_src = "use cx::io::Read;\n";
    var legacy_res = try formatSource(std.testing.allocator, legacy_src, FileId.fromInt(0));
    defer legacy_res.deinit(std.testing.allocator);
    try std.testing.expect(legacy_res.has_syntax_errors);
    try std.testing.expect(!legacy_res.is_changed);
    try std.testing.expectEqualStrings(legacy_src, legacy_res.formatted_text);
}

test "test_format_dr22_canonical_rules_multiline_strings_and_idempotency" {
    const src =
        "pub(pkg) extern \"c\" fn printf(fmt: *u8, ...): i32;\n\n" ++
        "@no_panic\n" ++
        "@cfg(target_os=\"linux\")\n" ++
        "@inline\n" ++
        "@no_alloc\n" ++
        "pub(super) fn compute[T: Clone & Hash | Default](\n" ++
        "    ptr: *mut Option[u8],\n" ++
        "    opt_ptr: Option[*mut u8],\n" ++
        "    slice_opt: Option[&[u8]],\n" ++
        "    ref_opt: Option[&u8],\n" ++
        "    cb_opt: Option[fn()],\n" ++
        "    nested_res: Result[Result[u32, E1], E2],\n" ++
        "    ref_res: &Result[u32, IoError],\n" ++
        "    /,\n" ++
        "    *,\n" ++
        "    out_slot: &out u64,\n" ++
        "): unit {\n" ++
        "    @state var paused: bool = false;\n" ++
        "    let count = 42u64;\n" ++
        "    let ratio = 0.5f32;\n" ++
        "    let raw_p = &raw mut out_slot;\n" ++
        "    out_slot = raw_p.* + count + (ratio as| u64);\n" ++
        "    let updated = Config { enabled: not paused, ..own base_cfg };\n" ++
        "    let task = own async || {\n" ++
        "  let msg = \"\n" ++
        "  line one\n" ++
        "    line two\n" ++
        "  \";\n" ++
        "            let dedented = \"\n" ++
        "            alpha\n" ++
        "              beta\n" ++
        "            \";\n" ++
        "    };\n" ++
        "    ^fsm match state {\n" ++
        "        0 => continue ^fsm 1,\n" ++
        "        _ => {},\n" ++
        "    }\n" ++
        "}\n\n" ++
        "fn render(body: @builder |&mut UiScope|): unit {\n" ++
        "    Card(title=\"Demo\") {\n" ++
        "        body(&mut scope);\n" ++
        "    }\n" ++
        "}\n\n" ++
        "test \"unit return stripped\" (fx: &Fixture): unit {\n" ++
        "    let ok = fx.check();\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);

    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "pub(pkg) extern \"C\" fn printf(fmt: *u8, ...): i32;") != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "@cfg(target_os=\"linux\") @inline @no_alloc @no_panic\npub(super) fn compute[T: Clone & Hash | Default](",
    ) != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "ptr: *mut (u8?),") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "opt_ptr: *mut u8?,") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "slice_opt: &[u8]?,") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "ref_opt: (&u8)?,") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "cb_opt: (fn())?,") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "nested_res: (u32!E1)!E2,") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "ref_res: &(u32!IoError),") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    /, *,\n    out_slot: &out u64,\n) {\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    @state var paused: bool = false;\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    let count = 42_u64;\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    let ratio = 0.5_f32;\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    let raw_p = &raw mut out_slot;\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    out_slot = raw_p.* + count + (ratio as| u64);\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "..own base_cfg") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    let task = own async || {\n") != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "        let msg = \"\n            line one\n              line two\n            \";\n",
    ) != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "        let dedented = \"\n            alpha\n              beta\n            \";\n",
    ) != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    ^fsm match state {\n        0 => continue ^fsm 1,\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "fn render(body: @builder |&mut UiScope|) {\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    Card(title=\"Demo\") {\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "test \"unit return stripped\" (fx: &Fixture) {\n") != null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
    try std.testing.expect(!pass2.is_changed);
}

test "test_stage4_attributed_block_match_no_spurious_semi_and_raw_quote_runs" {
    const src =
        "pub fn run(state: i32, ptr: *i32) {\n" ++
        "    let quoted = r#\"\"\"\"#;\n" ++
        "    let doc = f\"\n" ++
        "        prefix {r#\"\"\"\"#} suffix\n" ++
        "        \";\n" ++
        "    @cfg(debug)\n" ++
        "    comptime {\n" ++
        "        _ = 1;\n" ++
        "    }\n" ++
        "    @cfg(debug)\n" ++
        "    ^fsm match state {\n" ++
        "        0 => continue ^fsm 1,\n" ++
        "        _ => { _ = (state, doc, ptr); },\n" ++
        "    }\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "let quoted = r#\"\"\"\"#;\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    comptime {\n        _ = 1;\n    }\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    comptime {\n        _ = 1;\n    };") == null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    }\n}\n") != null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
    try std.testing.expect(!pass2.is_changed);
}

test "test_format_extern_blocks_extern_static_and_comments_idempotency" {
    const raw_src =
        "// Leading extern block comment\n" ++
        "pub extern \"c\" {\n" ++
        "    // Foreign allocator signature\n" ++
        "    pub fn CreateFileW(path: *u16, access: u32): *mut opaque; // inline comment\n" ++
        "    fn EVP_DigestInit_ex(ctx: *mut opaque): i32;\n" ++
        "    pub(pkg) var _errno: i32;\n" ++
        "    const INVALID_HANDLE: usize = 0;\n" ++
        "    // Dangling comment before close\n" ++
        "}\n\n" ++
        "extern {}\n\n" ++
        "@link(name = \"_errno\")\n" ++
        "pub extern \"c\" var __errno_ptr: *mut i32;\n";

    var pass1 = try formatSource(std.testing.allocator, raw_src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);

    const expected =
        "// Leading extern block comment\n" ++
        "pub extern \"C\" {\n" ++
        "    // Foreign allocator signature\n" ++
        "    pub fn CreateFileW(path: *u16, access: u32): *mut opaque;  // inline comment\n" ++
        "    fn EVP_DigestInit_ex(ctx: *mut opaque): i32;\n" ++
        "    pub(pkg) var _errno: i32;\n" ++
        "    const INVALID_HANDLE: usize = 0;\n" ++
        "    // Dangling comment before close\n" ++
        "}\n\n" ++
        "extern {}\n\n" ++
        "@link(name=\"_errno\")\n" ++
        "pub extern \"C\" var __errno_ptr: *mut i32;\n";
    try std.testing.expectEqualStrings(expected, pass1.formatted_text);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(expected, pass2.formatted_text);

    // Verify `--fix` mode preserves foreign C symbol names while inserting missing `;`:
    const fix_src =
        "extern \"C\" {\n" ++
        "    fn CreateFileW(path: *u16): *mut opaque;\n" ++
        "    var _errno_Val: i32\n" ++
        "}\n";
    var fix_res = try formatSourceWithOptions(
        std.testing.allocator,
        fix_src,
        FileId.fromInt(1),
        .{ .is_fix_mode = true },
    );
    defer fix_res.deinit(std.testing.allocator);
    try std.testing.expect(!fix_res.has_syntax_errors);
    try std.testing.expect(std.mem.indexOf(u8, fix_res.formatted_text, "fn CreateFileW(") != null);
    try std.testing.expect(std.mem.indexOf(u8, fix_res.formatted_text, "var _errno_Val: i32;") != null);
}

test "test_format_kw_async_module_paths_canonical_unchanged" {
    const canonical_src =
        "use cx/async.{TaskGroup, TaskHandle};\n\n" ++
        "pub async fn spawn_all(grp: &mut cx.async.TaskGroup[IoError], sub: &async.TaskGroup[IoError]) {\n" ++
        "    async.yield_now().await;\n" ++
        "    cx.async.task_group(|group| {\n" ++
        "        _ = group;\n" ++
        "    });\n" ++
        "}\n";

    var res = try formatSource(std.testing.allocator, canonical_src, FileId.fromInt(0));
    defer res.deinit(std.testing.allocator);
    try std.testing.expect(!res.has_syntax_errors);
    try std.testing.expect(!res.is_changed);
    try std.testing.expectEqualStrings(canonical_src, res.formatted_text);
}

test "test_format_r1_wrapped_variadic_extern_fn_and_slice_rest_pattern_no_trailing_comma" {
    const raw_src =
        "pub extern \"C\" fn cx_format_diagnostic_variadic_record(" ++
        "sink_handle: *mut DiagnosticSink, format_template_utf8: *u8, severity_level: u32, ...): i32;\n\n" ++
        "pub fn inspect_long_slice(elements: &[i32]): i32 {\n" ++
        "    return match elements {\n" ++
        "        [first_header_word, second_header_word, third_header_word, " ++
        "fourth_header_word, ..&trailing_payload_words] => first_header_word,\n" ++
        "        [only_first_long_element_binding, only_second_long_element_binding, " ++
        "only_third_long_element_binding, ..] => only_first_long_element_binding,\n" ++
        "        _ => 0,\n" ++
        "    };\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, raw_src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "...,") == null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "..&trailing_payload_words,") == null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "..,") == null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    ...\n): i32;") != null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
}

test "test_format_script_toml_frontmatter_and_inline_string_use_idempotency" {
    const raw_script =
        "#!/usr/bin/env corex\n" ++
        "---\n" ++
        "[dependencies]\n" ++
        "corex-http = \"2.1.0\" # preserve verbatim TOML comment\n" ++
        "---\n\n" ++
        "use   \"https://github.com/org/repo.git#v1.0.0\"   as   repo_client ;\n\n" ++
        "pub fn main(): i32 { return 0; }\n";

    var pass1 = try formatSource(std.testing.allocator, raw_script, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    const expected =
        "#!/usr/bin/env corex\n" ++
        "---\n" ++
        "[dependencies]\n" ++
        "corex-http = \"2.1.0\" # preserve verbatim TOML comment\n" ++
        "---\n\n" ++
        "use \"https://github.com/org/repo.git#v1.0.0\" as repo_client;\n\n" ++
        "pub fn main(): i32 {\n" ++
        "    return 0;\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected, pass1.formatted_text);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(expected, pass2.formatted_text);

    const fix_src = "use \"corex-http@^2.1.0\" as http_client\n";
    var fix_res = try formatSourceWithOptions(
        std.testing.allocator,
        fix_src,
        FileId.fromInt(1),
        .{ .is_fix_mode = true },
    );
    defer fix_res.deinit(std.testing.allocator);
    try std.testing.expect(!fix_res.has_syntax_errors);
    try std.testing.expectEqualStrings("use \"corex-http@^2.1.0\" as http_client;\n", fix_res.formatted_text);

    const crlf_script =
        "#!/usr/bin/env corex\r\n" ++
        "---\r\n" ++
        "[dependencies]\r\n" ++
        "corex-http = \"2.1.0\"\r\n" ++
        "---\r\n\r\n" ++
        "pub fn main(): i32 { return 0; }\r\n";
    var crlf_res = try formatSource(std.testing.allocator, crlf_script, FileId.fromInt(2));
    defer crlf_res.deinit(std.testing.allocator);
    try std.testing.expect(!crlf_res.has_syntax_errors);
    try std.testing.expect(crlf_res.is_changed);
    try std.testing.expect(std.mem.indexOfScalar(u8, crlf_res.formatted_text, '\r') == null);
}

test "test_format_byte_range_nested_statement_trailing_comment_and_idempotency" {
    const unformatted_prefix = "const   EARLY_UNTOUCHED :  i32  =   99 ;\n\n";
    const fn_header = "fn compute_target(input_val: i32): i32 {\n";
    const messy_stmt = "        let   shifted_val  =   input_val +  42 ; // inline comment\n";
    const fn_footer = "    return shifted_val;\n}\n\n";
    const unformatted_suffix = "fn   later_untouched( ): i32 { return   0 ; }\n";
    const initial_src = unformatted_prefix ++ fn_header ++ messy_stmt ++ fn_footer ++ unformatted_suffix;

    const req_start: u32 = @intCast(unformatted_prefix.len + fn_header.len + 8);
    const req_end: u32 = @intCast(unformatted_prefix.len + fn_header.len + messy_stmt.len - 1);

    // [1] First pass formats ONLY `messy_stmt` (`4` spaces, never `8`), preserving `// inline comment`:
    var tok_buf_1 = TokenBuffer.init(std.testing.allocator);
    defer tok_buf_1.deinit();
    var cst_1 = LosslessCstArena.init(std.testing.allocator);
    defer cst_1.deinit();
    var ast_1 = AstArena.init(std.testing.allocator);
    defer ast_1.deinit();
    _ = try parser.parseSource(
        initial_src,
        FileId.fromInt(0),
        &tok_buf_1,
        &cst_1,
        &ast_1,
        null,
        null,
    );
    var line_idx_1 = try LineIndex.build(std.testing.allocator, initial_src);
    defer line_idx_1.deinit(std.testing.allocator);

    var edit_1 = (try formatByteRange(
        std.testing.allocator,
        initial_src,
        &tok_buf_1,
        &cst_1,
        &line_idx_1,
        req_start,
        req_end,
        .{},
    )).?;
    defer edit_1.deinit(std.testing.allocator);

    var patched: std.ArrayList(u8) = .empty;
    defer patched.deinit(std.testing.allocator);
    try patched.appendSlice(std.testing.allocator, initial_src[0..edit_1.start_byte]);
    try patched.appendSlice(std.testing.allocator, edit_1.replacement);
    try patched.appendSlice(std.testing.allocator, initial_src[edit_1.end_byte..]);

    const expected_after_range_fmt =
        unformatted_prefix ++
        fn_header ++
        "    let shifted_val = input_val + 42;  // inline comment\n" ++
        fn_footer ++
        unformatted_suffix;
    try std.testing.expectEqualStrings(expected_after_range_fmt, patched.items);

    // [2] Second idempotency pass on the formatted statement must return `null`:
    var tok_buf_2 = TokenBuffer.init(std.testing.allocator);
    defer tok_buf_2.deinit();
    var cst_2 = LosslessCstArena.init(std.testing.allocator);
    defer cst_2.deinit();
    var ast_2 = AstArena.init(std.testing.allocator);
    defer ast_2.deinit();
    _ = try parser.parseSource(
        patched.items,
        FileId.fromInt(0),
        &tok_buf_2,
        &cst_2,
        &ast_2,
        null,
        null,
    );
    var line_idx_2 = try LineIndex.build(std.testing.allocator, patched.items);
    defer line_idx_2.deinit(std.testing.allocator);

    const new_stmt_start: u32 = @intCast(unformatted_prefix.len + fn_header.len);
    const new_stmt_end: u32 = new_stmt_start + @as(u32, @intCast("    let shifted_val = input_val + 42;  // inline comment".len));
    const edit_2 = try formatByteRange(
        std.testing.allocator,
        patched.items,
        &tok_buf_2,
        &cst_2,
        &line_idx_2,
        new_stmt_start,
        new_stmt_end,
        .{},
    );
    try std.testing.expect(edit_2 == null);

    // [3] Verify `// corex fmt: off` overlap safely returns `null`:
    const suppressed_src =
        "fn keep_raw() {\n" ++
        "    // corex fmt: off\n" ++
        "    let   raw_val  =   1 +   2 ;\n" ++
        "    // corex fmt: on\n" ++
        "}\n";
    var sup_toks = TokenBuffer.init(std.testing.allocator);
    defer sup_toks.deinit();
    var sup_cst = LosslessCstArena.init(std.testing.allocator);
    defer sup_cst.deinit();
    var sup_ast = AstArena.init(std.testing.allocator);
    defer sup_ast.deinit();
    _ = try parser.parseSource(suppressed_src, FileId.fromInt(1), &sup_toks, &sup_cst, &sup_ast, null, null);
    var sup_lines = try LineIndex.build(std.testing.allocator, suppressed_src);
    defer sup_lines.deinit(std.testing.allocator);
    try std.testing.expect(
        (try formatByteRange(std.testing.allocator, suppressed_src, &sup_toks, &sup_cst, &sup_lines, 42, 60, .{})) == null,
    );
}

test "test_dr23_doc_comment_normalization_mod_header_blank_line_and_fmt_fix" {
    // [1] `ADR-24A` 2-byte `/#` & `/|` doc-comment normalization, fenced code preservation, and 1-blank-line `/#` rule:
    const raw_doc_src =
        "/#Module Header\n" ++
        "/#   \n" ++
        "/#     indented detail\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/|Summary without leading space.\n" ++
        "/|   \n" ++
        "/|     indented list item\n" ++
        "/|```cx\n" ++
        "/|keep_verbatim_in_fence();\n" ++
        "/|```\n" ++
        "pub struct RingBuf {\n" ++
        "    /|Field doc\n" ++
        "    pub cap: usize,\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, raw_doc_src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    const expected_doc =
        "/# Module Header\n" ++
        "/#\n" ++
        "/#     indented detail\n\n" ++
        "// ---------------------------------------- TYPES ----------------------------------------\n" ++
        "/| Summary without leading space.\n" ++
        "/|\n" ++
        "/|     indented list item\n" ++
        "/| ```cx\n" ++
        "/| keep_verbatim_in_fence();\n" ++
        "/| ```\n" ++
        "pub struct RingBuf {\n" ++
        "    /| Field doc\n" ++
        "    pub cap: usize,\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected_doc, pass1.formatted_text);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(expected_doc, pass2.formatted_text);

    // [2] `/#` immediately followed by `.eof` emits zero trailing blank lines:
    const eof_mod_src = "/#Solo Header   \n";
    var eof_res = try formatSource(std.testing.allocator, eof_mod_src, FileId.fromInt(1));
    defer eof_res.deinit(std.testing.allocator);
    try std.testing.expectEqualStrings("/# Solo Header\n", eof_res.formatted_text);
    var eof_idem = try formatSource(std.testing.allocator, eof_res.formatted_text, FileId.fromInt(1));
    defer eof_idem.deinit(std.testing.allocator);
    try std.testing.expect(!eof_idem.is_changed);

    // [3] `corex fmt --fix` heals `E0118`, `E0230`, `E0234`, and `E0235`:
    const fix_src =
        "//! Module Doc From Legacy\n\n" ++
        "/// Computes tuple sum.\n" ++
        "pub fn check_discards(pair: (u32, u32)) {\n" ++
        "    let _ = 1_u32;\n" ++
        "    var _ = 2_u32;\n" ++
        "    let (_, _) = pair;\n" ++
        "    (_, _) = pair;\n" ++
        "}\n";
    var fix_res = try formatSourceWithOptions(
        std.testing.allocator,
        fix_src,
        FileId.fromInt(2),
        .{ .is_fix_mode = true },
    );
    defer fix_res.deinit(std.testing.allocator);
    try std.testing.expect(!fix_res.has_syntax_errors);
    const expected_fixed =
        "/# Module Doc From Legacy\n\n" ++
        "/| Computes tuple sum.\n" ++
        "pub fn check_discards(pair: (u32, u32)) {\n" ++
        "    _ = 1_u32;\n" ++
        "    _ = 2_u32;\n" ++
        "    _ = pair;\n" ++
        "    _ = pair;\n" ++
        "}\n";
    try std.testing.expectEqualStrings(expected_fixed, fix_res.formatted_text);
}

test "test_dr24_attributes_inline_if_fmt_strings_and_showcases" {
    const raw_src =
        "/# DR-24 canonical formatter showcase.\n" ++
        "@derive(Copy, Debug)\n" ++
        "@repr(zero_pad = true, align = .CacheLine, C)\n" ++
        "@cfg(target_os = \"linux\")\n" ++
        "pub struct SlabHeader {\n" ++
        "    /| Address payload.\n" ++
        "    pub addr: u64,\n" ++
        "}\n\n" ++
        "@must_use\n" ++
        "@no_panic\n" ++
        "@no_alloc\n" ++
        "@link(section = \".text.hot\", name = \"classify_tier\")\n" ++
        "@cfg(target_os = \"linux\")\n" ++
        "@allow(W0202)\n" ++
        "pub fn classify(byte_len: u32, flags: u16, healthy: bool): u16 =>\n" ++
        "    if byte_len == 0_u32 => 0_u16 else if (flags & 1_u16) != 0_u16 => 2_u16 else 1_u16;\n\n" ++
        "pub fn format_diag(port: u16, mask: u32, healthy: bool): str {\n" ++
        "    if healthy => touch_a() else touch_b();\n" ++
        "    let tag = if healthy => 1_u16 else 0_u16;\n" ++
        "    let tier = if port == 0_u16 => 0_u16 else if port < 1024_u16 => 1_u16 else 2_u16;\n" ++
        "    return f\"diag: { port = } mask={mask:#010x} st={if healthy =>  \"UP\"  else  \"DEGRADED\"} t={tag + tier}\";\n" ++
        "}\n";

    var pass1 = try formatSource(std.testing.allocator, raw_src, FileId.fromInt(0));
    defer pass1.deinit(std.testing.allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    // `<= 100`-col attribute sequence packs onto 1 single line with canonical `@repr` key order and compact `=`:
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "@cfg(target_os=\"linux\") @repr(C, align=.CacheLine, zero_pad=true) @derive(Copy, Debug)\n" ++
            "pub struct SlabHeader",
    ) != null);
    // Let's check exact `> 100`-col stacking + `@link` key order + trailing Tier-4 marker packing:
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "@cfg(target_os=\"linux\")\n" ++
            "@allow(W0202)\n" ++
            "@link(name=\"classify_tier\", section=\".text.hot\")\n" ++
            "@no_alloc @no_panic @must_use\n" ++
            "pub fn classify(",
    ) != null);
    // Chained fat-arrow `if` under `fn … =` aligns `if` / `else if` / `else` vertically at `+4`:
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "pub fn classify(byte_len: u32, flags: u16, healthy: bool): u16 =>\n" ++
            "    if byte_len == 0_u32 => 0_u16\n" ++
            "    else if (flags & 1_u16) != 0_u16 => 2_u16\n" ++
            "    else 1_u16;\n",
    ) != null);
    // Statement-level `if c => a else b;` preserves `;`, binary `if` stays 1-line, chained `let` indents `+4`:
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    if healthy => touch_a() else touch_b();\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    let tag = if healthy => 1_u16 else 0_u16;\n") != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "    let tier = if port == 0_u16 => 0_u16\n" ++
            "        else if port < 1024_u16 => 1_u16\n" ++
            "        else 2_u16;\n",
    ) != null);
    // Inner `{Expr[=][:Spec]}` holes format canonically while keeping `:Spec` verbatim:
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "f\"diag: {port=} mask={mask:#010x} st={if healthy => \"UP\" else \"DEGRADED\"} t={tag + tier}\"",
    ) != null);

    var pass2 = try formatSource(std.testing.allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(std.testing.allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
}

test "test_fmt_dr25_expect_tier_sorting_file_off_and_attributed_constructs" {
    const allocator = std.testing.allocator;

    // [1] `// corex fmt: file-off -- reason` preserves file verbatim (`is_changed == false` & `formatByteRange == null`):
    const file_off_src =
        "// corex fmt: file-off -- hand-aligned lookup table\n" ++
        "pub fn   unformatted_fn(  x: i32  ): i32 {   return   x+1; }\n";
    var file_off_res = try formatSource(allocator, file_off_src, FileId.fromInt(0));
    defer file_off_res.deinit(allocator);
    try std.testing.expect(!file_off_res.has_syntax_errors);
    try std.testing.expect(!file_off_res.is_changed);
    try std.testing.expectEqualStrings(file_off_src, file_off_res.formatted_text);

    var tok_buf = TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = AstArena.init(allocator);
    defer ast_arena.deinit();
    _ = try parser.parseSource(file_off_src, FileId.fromInt(0), &tok_buf, &cst_arena, &ast_arena, null, null);
    var line_idx = try LineIndex.build(allocator, file_off_src);
    defer line_idx.deinit(allocator);
    const range_edit = try formatByteRange(
        allocator,
        file_off_src,
        &tok_buf,
        &cst_arena,
        &line_idx,
        0,
        @intCast(file_off_src.len),
        .{},
    );
    try std.testing.expect(range_edit == null);

    // [2] `@expect` Tier-1 sorting (`@cfg` < `@allow` < `@expect` < `@deprecated`), `off -- reason`, & `// corex check:`:
    const lint_src =
        "// corex check: file-expect(single-char-ident, reason=\"math kernel\")\n\n" ++
        "@deprecated(\"use v2\")\n" ++
        "@expect(single-char-ident, collapsible-if, reason = \"matrix loop\")\n" ++
        "@allow(non-canonical-case, reason = \"C FFI binding\")\n" ++
        "@cfg(target_os = \"linux\")\n" ++
        "pub fn KernelStep(n: i32): i32 {\n" ++
        "    // corex fmt: off -- preserve aligned matrix weights\n" ++
        "    let base = 1   +   2;\n" ++
        "    // corex fmt: on\n" ++
        "    @expect(non-idiomatic-syntax, reason = \"stmt attr\")\n" ++
        "    let blk_val = @expect(non-idiomatic-syntax, reason = \"block attr\") { base + n };\n" ++
        "    return match blk_val {\n" ++
        "        @expect(unreachable-pattern, reason = \"exhaustiveness probe\")\n" ++
        "        0 => 0,\n" ++
        "        other => other,\n" ++
        "    };\n" ++
        "}\n";
    var pass1 = try formatSource(allocator, lint_src, FileId.fromInt(1));
    defer pass1.deinit(allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "// corex check: file-expect(single-char-ident, reason=\"math kernel\")\n",
    ) != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "@cfg(target_os=\"linux\")\n" ++
            "@allow(non-canonical-case, reason=\"C FFI binding\")\n" ++
            "@expect(single-char-ident, collapsible-if, reason=\"matrix loop\")\n" ++
            "@deprecated(\"use v2\")\n" ++
            "pub fn KernelStep(",
    ) != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "    let base = 1   +   2;\n") != null);

    var pass2 = try formatSource(allocator, pass1.formatted_text, FileId.fromInt(1));
    defer pass2.deinit(allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
}

test "test_phase114a_use_tiers_callable_returns_multi_impl_and_defer_idempotency" {
    const allocator = std.testing.allocator;
    const raw_src =
        "/# Phase 11.4a formatter showcase.\n" ++
        "@cfg(target.os == .Linux);\n\n\n" ++
        "use ./local_helper.{Helper};\n" ++
        "use ../parent_ir.MirBody;\n" ++
        "use pkg/syntax/span.Span;\n" ++
        "use http_pkg/client.Client;\n" ++
        "use cx/fs.open;\n" ++
        "use cx/fs;\n" ++
        "use cx/fs.File;\n" ++
        "use cx/fs.open;\n\n" ++
        "pub fn make_pred(limit: i32): fn(i32): bool => |val: i32|: bool => val > limit;\n\n" ++
        "impl Hash for u32 | u64 | usize {\n" ++
        "    pub fn step(var acc: u64, delta: u64, items: own Vec[u64], buf: &mut @soa [Particle]): u64 {\n" ++
        "        defer acc = 0_u64;\n" ++
        "        with context.logger = (Logger { level: 1_u8 }) {\n" ++
        "            for item in own items {\n" ++
        "                acc +%= item;\n" ++
        "                acc *|= delta;\n" ++
        "            }\n" ++
        "        }\n" ++
        "        return match acc {\n" ++
        "            (0_u64 | 1_u64) where delta > 0_u64 => 1_u64,\n" ++
        "            other => other,\n" ++
        "        };\n" ++
        "    }\n" ++
        "}\n";

    var pass1 = try formatSource(allocator, raw_src, FileId.fromInt(0));
    defer pass1.deinit(allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "/# Phase 11.4a formatter showcase.\n\n" ++
            "@cfg(target.os == .Linux);\n\n" ++
            "use cx/fs & .{File, open};\n\n" ++
            "use http_pkg/client.Client;\n\n" ++
            "use pkg/syntax/span.Span;\n\n" ++
            "use ../parent_ir.MirBody;\n" ++
            "use ./local_helper.Helper;\n",
    ) != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "pub fn make_pred(limit: i32): (fn(i32): bool) => |val: i32|: bool => val > limit;\n",
    ) != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "impl Hash for u32 | u64 | usize {\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "defer acc = 0_u64;\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, ";;") == null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "with context.logger = Logger { level: 1_u8 } {") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "for item in own items {") != null);
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, "(0_u64 | 1_u64) where delta > 0_u64 => 1_u64,") != null);

    var pass2 = try formatSource(allocator, pass1.formatted_text, FileId.fromInt(0));
    defer pass2.deinit(allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
}

test "test_fmt_dr33_five_step_use_merge_alias_preservation_unwrap_and_wrapping" {
    const allocator = std.testing.allocator;

    // [1] Steps 1–4: Private above re-exports, 4-tier sort, identity `as` folding, multi-alias preservation (`0` alias loss),
    // `@cfg` predicate bucketing, universal `arity >= 2` `{…}` brace law, and `StatusCode.{.Ok}` -> `StatusCode.Ok`:
    const dr33_src =
        "pub use ./col & .{Vec, Map};\n" ++
        "pub use ./str & .{String};\n" ++
        "use ./fs as fs;\n" ++
        "use ./fs as vfs;\n" ++
        "use ./fs as alt_fs;\n" ++
        "use ./fs as _;\n" ++
        "use ./fs.{FsError};\n" ++
        "use cx/http.{StatusCode.{.Ok}};\n" ++
        "use cx/async;\n" ++
        "use cx/async.{sleep};\n" ++
        "@cfg(target.os == \"linux\")\n" ++
        "use ./sys/linux;\n" ++
        "@cfg(target.os == \"linux\")\n" ++
        "use ./sys/linux.{EpollEvent};\n" ++
        "@cfg(target.os == \"windows\")\n" ++
        "use ./sys/linux.{IocpStub};\n" ++
        "// Comment firewall barrier:\n" ++
        "use ./barrier as barrier&.{\n" ++
        "    StatusCode.{.Ok},\n" ++
        "};  // keep trailing comment\n";

    var pass1 = try formatSource(allocator, dr33_src, FileId.fromInt(10));
    defer pass1.deinit(allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    const expected_dr33 =
        "use cx/async;\n" ++
        "use cx/async.sleep;\n" ++
        "use cx/http.StatusCode.Ok;\n\n" ++
        "use ./fs & .FsError;\n" ++
        "use ./fs as alt_fs;\n" ++
        "use ./fs as vfs;\n\n" ++
        "@cfg(target.os == \"linux\")\n" ++
        "use ./sys/linux & .EpollEvent;\n\n" ++
        "@cfg(target.os == \"windows\")\n" ++
        "use ./sys/linux.IocpStub;\n\n" ++
        "pub use ./col & .{Map, Vec};\n" ++
        "pub use ./str & .String;\n\n" ++
        "// Comment firewall barrier:\n" ++
        "use ./barrier & .StatusCode.Ok;  // keep trailing comment\n";
    try std.testing.expectEqualStrings(expected_dr33, pass1.formatted_text);

    var pass2 = try formatSource(allocator, pass1.formatted_text, FileId.fromInt(11));
    defer pass2.deinit(allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);

    // [2] Step 5: `> 100`-col 1-item `>= 2`-variant `StatusCode.{\n    …\n};` & `> 100`-col 1-symbol dual `\n    & .Sym;`:
    const wrap_src =
        "use cx/http.StatusCode.{BadGateway, GatewayTimeout, InternalServerError, MethodNotAllowed, NotFound, Ok};\n" ++
        "use \"github.com/very-long-organization/enterprise-telemetry-sdk@1.4.2/sub\" " ++
        "as enterprise_telemetry & .{ VeryLongTelemetryExporter as Exporter };\n";

    var wrap_p1 = try formatSource(allocator, wrap_src, FileId.fromInt(12));
    defer wrap_p1.deinit(allocator);
    try std.testing.expect(!wrap_p1.has_syntax_errors);

    const expected_wrap =
        "use cx/http.StatusCode.{\n" ++
        "    BadGateway,\n" ++
        "    GatewayTimeout,\n" ++
        "    InternalServerError,\n" ++
        "    MethodNotAllowed,\n" ++
        "    NotFound,\n" ++
        "    Ok,\n" ++
        "};\n\n" ++
        "use \"github.com/very-long-organization/enterprise-telemetry-sdk@1.4.2/sub\" as enterprise_telemetry\n" ++
        "    & .VeryLongTelemetryExporter as Exporter;\n";
    try std.testing.expectEqualStrings(expected_wrap, wrap_p1.formatted_text);

    var wrap_p2 = try formatSource(allocator, wrap_p1.formatted_text, FileId.fromInt(13));
    defer wrap_p2.deinit(allocator);
    try std.testing.expect(!wrap_p2.has_syntax_errors);
    try std.testing.expect(!wrap_p2.is_changed);
    try std.testing.expectEqualStrings(wrap_p1.formatted_text, wrap_p2.formatted_text);
}

test "test_fmt_adr27c_doc_ast_section_order_param_sort_wrap_and_directives" {
    const allocator = std.testing.allocator;

    // [1] Full `ADR-27C` + `Phase 11.4h` 5-step normalization; `/#` module doc cleanup, section ordering, `O(P)` CST param
    // sorting, `/| ->` / `/| =>` -> `/| =`, `<= 150`-col `+2`-space wrapping, CommonMark preservation, and `fmt: off` immunity:
    const raw_src =
        "/#Structured Docstring Showcase   \n" ++
        "/#   \n" ++
        "/#~~~cx   \n" ++
        "/#keep_fenced_mod_line();\n" ++
        "/#~~~   \n\n" ++
        "/| unsafe: `dst` and `src` must both be non-null, aligned to at least `ALIGN` bytes, valid for " ++
        "`count * @size_of[T]()` bytes, and strictly non-overlapping across the entire copied memory window.\n" ++
        "/| ? `count` equals `0` and caller requested non-empty transfer.\n" ++
        "/| ! Misaligned: Either pointer failed `ALIGN` alignment check.\n" ++
        "/| -> Number of copied elements when non-empty.\n" ++
        "/| : count: Element count to copy.\n" ++
        "/| : src: Source pointer read from offset `0`.\n" ++
        "/| : dst: Destination pointer written from offset `0`.\n" ++
        "/| : ALIGN: Minimum power-of-two byte alignment.\n" ++
        "/| : T: Copyable element type.\n" ++
        "/| Copies `count` elements from `src` into `dst`.\n" ++
        "/|\n" ++
        "/|\n" ++
        "/| Fast-path notes:\n" ++
        "/| - fast_path: uses SIMD loads when `ALIGN >= 16`.\n" ++
        "/| ```cx\n" ++
        "/| let copied = copy_aligned(dst, src, count=4);\n" ++
        "/| ```\n" ++
        "@no_panic\n" ++
        "@no_alloc\n" ++
        "pub unsafe fn copy_aligned[T: Copy, const ALIGN: usize](\n" ++
        "    dst: *mut T,\n" ++
        "    src: *T,\n" ++
        "    /,\n" ++
        "    *,\n" ++
        "    count: usize,\n" ++
        "): usize?!CopyError {\n" ++
        "    _ = (dst, src, count);\n" ++
        "    return .Ok(.Some(0_usize));\n" ++
        "}\n\n" ++
        "impl CopyGuard {\n" ++
        "    /| => Guard capacity in elements. // corex check: allow(W0215) -- keep directive\n" ++
        "    /| : extra: Extra elements added to capacity that trigger 150-column wrapping inside an indented " ++
        "`impl` block while keeping [`CopyGuard.capacity`] atomic.\n" ++
        "    /| : base: Base element count.\n" ++
        "    /| Computes total capacity.\n" ++
        "    pub fn capacity(&self, base: usize, extra: usize): usize => base +% extra;\n" ++
        "}\n\n" ++
        "// corex fmt: off\n" ++
        "/| -> Suppressed arrow sigil stays untouched.\n" ++
        "/| : second: Out-of-order suppressed param.\n" ++
        "/| : first: First suppressed param.\n" ++
        "pub fn suppressed_doc_fn(first: u32, second: u32): u32 => first;\n" ++
        "// corex fmt: on\n";

    var pass1 = try formatSource(allocator, raw_src, FileId.fromInt(20));
    defer pass1.deinit(allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    // Verify `/#` header normalization & fenced `~~~` preservation:
    try std.testing.expect(std.mem.startsWith(
        u8,
        pass1.formatted_text,
        "/# Structured Docstring Showcase\n" ++
            "/#\n" ++
            "/# ~~~cx\n" ++
            "/#keep_fenced_mod_line();\n" ++
            "/# ~~~\n\n",
    ));

    // Verify canonical section ordering, CST `[T, ALIGN]` + `(dst, src, count)` sorting, `->` -> `=`, and `+2` wrap:
    const expected_fn_doc =
        "/| Copies `count` elements from `src` into `dst`.\n" ++
        "/|\n" ++
        "/| Fast-path notes:\n" ++
        "/| - fast_path: uses SIMD loads when `ALIGN >= 16`.\n" ++
        "/| ```cx\n" ++
        "/| let copied = copy_aligned(dst, src, count=4);\n" ++
        "/| ```\n" ++
        "/|\n" ++
        "/| : T: Copyable element type.\n" ++
        "/| : ALIGN: Minimum power-of-two byte alignment.\n" ++
        "/| : dst: Destination pointer written from offset `0`.\n" ++
        "/| : src: Source pointer read from offset `0`.\n" ++
        "/| : count: Element count to copy.\n" ++
        "/| = Number of copied elements when non-empty.\n" ++
        "/| ! Misaligned: Either pointer failed `ALIGN` alignment check.\n" ++
        "/| ? `count` equals `0` and caller requested non-empty transfer.\n" ++
        "/| unsafe: `dst` and `src` must both be non-null, aligned to at least `ALIGN` bytes, valid for " ++
        "`count * @size_of[T]()` bytes, and strictly\n" ++
        "/|   non-overlapping across the entire copied memory window.\n" ++
        "@no_alloc @no_panic\n" ++
        "pub unsafe fn copy_aligned[T: Copy, const ALIGN: usize](\n" ++
        "    dst: *mut T,\n" ++
        "    src: *T,\n" ++
        "    /, *,\n" ++
        "    count: usize,\n" ++
        "): usize?!CopyError {";
    try std.testing.expect(std.mem.indexOf(u8, pass1.formatted_text, expected_fn_doc) != null);

    // Verify trailing `// corex check:` firewall & nested `impl` (`4`-space indent -> `<= 150` total cols) `+2` wrapping:
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "    /| = Guard capacity in elements. // corex check: allow(W0215) -- keep directive\n" ++
            "    /| : base: Base element count.\n" ++
            "    /| : extra: Extra elements added to capacity that trigger 150-column wrapping inside an indented " ++
            "`impl` block while keeping [`CopyGuard.capacity`]\n" ++
            "    /|   atomic.\n" ++
            "    /| Computes total capacity.\n",
    ) != null);

    // Verify `// corex fmt: off` immunity preserves raw `/| ->` and out-of-order `: second:` verbatim:
    try std.testing.expect(std.mem.indexOf(
        u8,
        pass1.formatted_text,
        "// corex fmt: off\n" ++
            "/| -> Suppressed arrow sigil stays untouched.\n" ++
            "/| : second: Out-of-order suppressed param.\n" ++
            "/| : first: First suppressed param.\n",
    ) != null);

    // Verify every non-suppressed line respects `<= 150` Unicode codepoints:
    var line_iter = std.mem.splitScalar(u8, pass1.formatted_text, '\n');
    while (line_iter.next()) |fmt_line| {
        try std.testing.expect(doc_ast_mod.countUtf8CodepointsLossy(fmt_line) <= doc_ast_mod.MAX_DOC_COLS);
    }

    // [2] Verify strict Pass-1 idempotency (`fmt(fmt(src)) == fmt(src)`):
    var pass2 = try formatSource(allocator, pass1.formatted_text, FileId.fromInt(21));
    defer pass2.deinit(allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(pass1.formatted_text, pass2.formatted_text);
}

test "test_fmt_phase114h_dr34_kw_args_arrays_zone_coalescing_and_unicode_grid" {
    const allocator = std.testing.allocator;

    const raw_src =
        "const PROGRESS_BLOCKS_8: [str; _] = [\n" ++
        "    \" \", \"▏\", \"▎\", \"▍\", \"▌\", \"▋\", \"▊\", \"▉\", \"█\",\n" ++
        "];\n\n" ++
        "const FRAMES_WINDMILL: [str; _] = [\n" ++
        "    \"⠓⠆\", \"⠳⠄\", \"⠹⠄\", \"⠽ \", \"⠯ \", \"⠟ \", \"⠻ \", \"⢍ \", \"⢋ \",\n" ++
        "];\n\n" ++
        "const MIXED_LABELS: [str; _] = [\n" ++
        "    \"a\", \"中\", \"wide\", \"b\", \"文\", \"x\", \"yz\", \"k\", \"end\",\n" ++
        "];\n\n" ++
        "const NUMERIC_WEIGHTS: [i32; _] = [\n" ++
        "    1, -20, 300, 4, -5, 60, 7, 800, 9,\n" ++
        "];\n\n" ++
        "@repr(zero_pad = true, C, align = 8)\n" ++
        "pub struct Packet {\n" ++
        "    payload: u32,\n" ++
        "}\n\n" ++
        "pub trait CallbackHandler {\n" ++
        "    fn on_callback_invocation(\n" ++
        "        context_ptr: *mut u8,\n" ++
        "        payload_slice: &[u8; 64],\n" ++
        "        /,\n" ++
        "        *,\n" ++
        "        execution_flags: u32 = 0_u32,\n" ++
        "    ): usize;\n" ++
        "}\n\n" ++
        "@opt(\n" ++
        "    \"-o\",\n" ++
        "    \"--output\",\n" ++
        "    value_name = \"FILE\",\n" ++
        "    env = \"COREX_OUT\",\n" ++
        ")\n" ++
        "pub fn emit_step(\n" ++
        "    buf: &[u8; 64],\n" ++
        "    /,\n" ++
        "    *,\n" ++
        "    fatal: bool = true,\n" ++
        "    loc: SourceLoc = @caller_location(),\n" ++
        "): usize {\n" ++
        "    let scratch: [_; 64] = [0_u8; _];\n" ++
        "    _ = scratch;\n" ++
        "    panic_at(\"check\", fatal = fatal, loc = );\n" ++
        "    return match buf.* {\n" ++
        "        [0_u8 ; 64] => 0_usize,\n" ++
        "        [0xFF_u8 ; _] => 64_usize,\n" ++
        "        _ => 1_usize,\n" ++
        "    };\n" ++
        "}\n\n" ++
        "pub fn flat_zones(lhs: i32, /, *, rhs: i32 = 1_i32): i32 => lhs +% rhs;\n\n" ++
        "pub fn commented_zones(\n" ++
        "    lhs: i32,\n" ++
        "    /,\n" ++
        "    // Keep `/` and `*` on separate lines when an interior comment intervenes:\n" ++
        "    *,\n" ++
        "    rhs: i32,\n" ++
        "): i32 => lhs +% rhs;\n";

    var pass1 = try formatSource(allocator, raw_src, FileId.fromInt(30));
    defer pass1.deinit(allocator);
    try std.testing.expect(!pass1.has_syntax_errors);
    try std.testing.expect(pass1.is_changed);

    const expected =
        "const PROGRESS_BLOCKS_8: [str; _] = [\n" ++
        "    \" \", \"▏\", \"▎\", \"▍\", \"▌\", \"▋\", \"▊\", \"▉\",\n" ++
        "    \"█\",\n" ++
        "];\n\n" ++
        "const FRAMES_WINDMILL: [str; _] = [\n" ++
        "    \"⠓⠆\", \"⠳⠄\", \"⠹⠄\", \"⠽ \", \"⠯ \", \"⠟ \", \"⠻ \", \"⢍ \",\n" ++
        "    \"⢋ \",\n" ++
        "];\n\n" ++
        "const MIXED_LABELS: [str; _] = [\n" ++
        "    \"a\",    \"中\",   \"wide\", \"b\",    \"文\",   \"x\",    \"yz\",   \"k\",\n" ++
        "    \"end\",\n" ++
        "];\n\n" ++
        "const NUMERIC_WEIGHTS: [i32; _] = [\n" ++
        "      1, -20, 300,   4,  -5,  60,   7, 800,\n" ++
        "      9,\n" ++
        "];\n\n" ++
        "@repr(C, align=8, zero_pad=true)\n" ++
        "pub struct Packet {\n" ++
        "    payload: u32,\n" ++
        "}\n\n" ++
        "pub trait CallbackHandler {\n" ++
        "    fn on_callback_invocation(\n" ++
        "        context_ptr: *mut u8,\n" ++
        "        payload_slice: &[u8; 64],\n" ++
        "        /, *,\n" ++
        "        execution_flags: u32 = 0_u32,\n" ++
        "    ): usize;\n" ++
        "}\n\n" ++
        "@opt(\n" ++
        "    \"-o\",\n" ++
        "    \"--output\",\n" ++
        "    value_name=\"FILE\",\n" ++
        "    env=\"COREX_OUT\",\n" ++
        ")\n" ++
        "pub fn emit_step(\n" ++
        "    buf: &[u8; 64],\n" ++
        "    /, *,\n" ++
        "    fatal: bool = true,\n" ++
        "    loc: SourceLoc = @caller_location(),\n" ++
        "): usize {\n" ++
        "    let scratch: [_; 64] = [0_u8; _];\n" ++
        "    _ = scratch;\n" ++
        "    panic_at(\"check\", fatal=fatal, loc=);\n" ++
        "    return match buf.* {\n" ++
        "        [0_u8; 64] => 0_usize,\n" ++
        "        [0xFF_u8; _] => 64_usize,\n" ++
        "        _ => 1_usize,\n" ++
        "    };\n" ++
        "}\n\n" ++
        "pub fn flat_zones(lhs: i32, /, *, rhs: i32 = 1_i32): i32 => lhs +% rhs;\n\n" ++
        "pub fn commented_zones(\n" ++
        "    lhs: i32,\n" ++
        "    /,\n" ++
        "    // Keep `/` and `*` on separate lines when an interior comment intervenes:\n" ++
        "    *,\n" ++
        "    rhs: i32,\n" ++
        "): i32 => lhs +% rhs;\n";
    try std.testing.expectEqualStrings(expected, pass1.formatted_text);

    // Verify strict Pass-1 idempotency and zero EOL trailing spaces:
    var line_it = std.mem.splitScalar(u8, pass1.formatted_text, '\n');
    while (line_it.next()) |out_line| {
        if (out_line.len > 0) {
            try std.testing.expect(out_line[out_line.len - 1] != ' ');
        }
    }

    var pass2 = try formatSource(allocator, pass1.formatted_text, FileId.fromInt(31));
    defer pass2.deinit(allocator);
    try std.testing.expect(!pass2.has_syntax_errors);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(expected, pass2.formatted_text);
}
