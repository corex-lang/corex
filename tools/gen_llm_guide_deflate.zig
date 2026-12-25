//! Build-Time Raw-DEFLATE Compressor for `docs/llm_guide.md` (`corex doc --llm-guide`)
//!
//! Compresses `docs/llm_guide.md` into an RFC 1951 headerless raw-DEFLATE `.rodata` asset
//! (`llm_guide.deflate`) using Zig `0.17.1` `std.compress.flate.Compress` (`.raw`, `.best`).
//!
//! Enforces the `<= 4,096 B` compressed footprint ceiling (`ADR-28C`) and verifies bit-exact
//! round-trip decompression before writing the output artifact.

const std = @import("std");

// --------------------------------------- CONSTS ----------------------------------------

/// Hard upper bound on uncompressed `docs/llm_guide.md` input size (`64 KiB`).
const MAX_GUIDE_RAW_BYTES: usize = 64 * 1024;
/// Hard `.rodata` compressed byte budget for `llm_guide.deflate` (`4,096 B` / `4.00 KiB`).
const MAX_GUIDE_DEFLATE_BYTES: usize = 4096;

// -------------------------------------- INTERNALS --------------------------------------

/// Compresses `raw_utf8` into a raw-DEFLATE stream (`level_9` / `.best`) allocated in `arena`.
fn compressRawDeflateBest(arena: std.mem.Allocator, raw_utf8: []const u8) ![]const u8 {
    // [1] Allocate output buffer (`> 8 B` invariant required by `flate.Compress.init`), window, and compressor:
    var out_writer = std.Io.Writer.fixed(
        try arena.alloc(u8, @max(@as(usize, 1024), raw_utf8.len + 512)),
    );
    const compressor = try arena.create(std.compress.flate.Compress);
    compressor.* = try std.compress.flate.Compress.init(
        &out_writer,
        try arena.alloc(u8, std.compress.flate.max_window_len),
        .raw,
        .best,
    );

    // [2] Stream `raw_utf8` through the LZ77/Huffman encoder and finalize the terminal DEFLATE block:
    try compressor.writer.writeAll(raw_utf8);
    try compressor.finish();
    return out_writer.buffered();
}

/// Verifies that `deflated_bytes` inflates back to `expected_utf8` bit-for-bit without heap allocation.
fn verifyRoundTripDecompress(
    window_buf: []u8,
    verify_storage: []u8,
    deflated_bytes: []const u8,
    expected_utf8: []const u8,
) !void {
    var in_reader = std.Io.Reader.fixed(deflated_bytes);
    var decompressor = std.compress.flate.Decompress.init(&in_reader, .raw, window_buf);
    var verify_writer = std.Io.Writer.fixed(verify_storage);
    if ((try decompressor.reader.streamRemaining(&verify_writer)) != expected_utf8.len or
        !std.mem.eql(u8, verify_writer.buffered(), expected_utf8))
    {
        return error.DeflateRoundTripMismatch;
    }
}

// ---------------------------------------- MAIN -----------------------------------------

/// Build-step entrypoint invoked as `gen_llm_guide_deflate <input_md_path> <output_deflate_path>`.
pub fn main(init: std.process.Init) !void {
    const arena = init.arena.allocator();

    // [1] Parse `<input_md_path>` and `<output_deflate_path>` positional arguments:
    var arg_iter = try std.process.Args.Iterator.initAllocator(init.minimal.args, arena);
    defer arg_iter.deinit();
    _ = arg_iter.skip();
    const input_md_path = arg_iter.next() orelse return error.MissingInputMarkdownArg;
    const output_deflate_path = arg_iter.next() orelse return error.MissingOutputDeflateArg;
    if (arg_iter.next() != null) return error.UnexpectedExtraCliArg;

    // [2] Read `docs/llm_guide.md` and normalize any accidental `\r\n` checkouts to canonical `\n`:
    const raw_file_bytes = try std.Io.Dir.cwd().readFileAlloc(
        init.io,
        input_md_path,
        arena,
        .limited(MAX_GUIDE_RAW_BYTES),
    );
    const normalized_utf8: []const u8 = if (std.mem.indexOfScalar(u8, raw_file_bytes, '\r') == null)
        raw_file_bytes
    else blk_lf: {
        var clean_buf = try std.ArrayList(u8).initCapacity(arena, raw_file_bytes.len);
        for (raw_file_bytes) |byte_val| {
            if (byte_val != '\r') {
                clean_buf.appendAssumeCapacity(byte_val);
            }
        }
        break :blk_lf clean_buf.items;
    };
    if (normalized_utf8.len == 0) return error.EmptyLlmGuideMarkdown;

    // [3] Compress with `.raw` + `.best`, enforce `<= 4,096 B` budget, and verify bit-exact inflation:
    const deflated_bytes = try compressRawDeflateBest(arena, normalized_utf8);
    if (deflated_bytes.len == 0 or deflated_bytes.len > MAX_GUIDE_DEFLATE_BYTES) {
        std.debug.print(
            "gen_llm_guide_deflate: compressed size {d} B exceeds MAX_GUIDE_DEFLATE_BYTES ({d} B)\n",
            .{ deflated_bytes.len, MAX_GUIDE_DEFLATE_BYTES },
        );
        return error.LlmGuideDeflateBudgetExceeded;
    }

    try verifyRoundTripDecompress(
        try arena.alloc(u8, std.compress.flate.max_window_len),
        try arena.alloc(u8, normalized_utf8.len + 64),
        deflated_bytes,
        normalized_utf8,
    );

    // [4] Write verified raw-DEFLATE bytes to `<output_deflate_path>`:
    try std.Io.Dir.cwd().writeFile(init.io, .{
        .sub_path = output_deflate_path,
        .data = deflated_bytes,
    });
}
