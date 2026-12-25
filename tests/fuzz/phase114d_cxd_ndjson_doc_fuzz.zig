//! Phase 11.4d (`DR-28`) Binary `.cxd`, `corex doc` Query Jail & NDJSON/SARIF/IPC Fuzz Suite
//!
//! Executes deterministic `std.Random.DefaultPrng` structure-aware fuzzing across untrusted `.cxd`
//! sidecar buffers (both raw byte/truncation corruptions and rehashed `body_blake3_lo64` interior
//! table/slab mutations), `corex doc` path-traversal query validation and normalization, and
//! `json_renderer` `Span4`/`SarifRegion`/`normalizePosixRelPath`/`extractCxTestIpcEventObjectsAlloc`.
//!
//! Enforces zero panics, zero OOB slices, monotonic clamped spans, and zero memory leaks under
//! `std.testing.allocator` across 7,000+ adversarial mutations.

const std = @import("std");
const corex = @import("corex");

const CxdBuilder = corex.CxdBuilder;
const CxdHeader = corex.CxdHeader;
const CxdView = corex.CxdView;
const JsonDiagRenderer = corex.JsonDiagRenderer;
const Span = corex.Span;
const StringInterner = corex.StringInterner;
const VfsSourceMap = corex.VfsSourceMap;
const doc_engine = corex.doc_engine;
const diagnostic = corex.diagnostic;
const json_renderer = corex.json_renderer;
const pkg_cxd_seam = corex.pkg_cxd_seam;
const router = corex.router;

// --------------------------------------- CONSTS ----------------------------------------

// -------------------- Fuzzing Seed Corpora --------------------

/// Total corrupted and rehashed `.cxd` buffers validated per deterministic PRNG run (`>= 2,000`).
const CXD_FUZZ_ITERATIONS: usize = 2400;

/// Total adversarial `corex doc` path/symbol queries validated per deterministic PRNG run (`>= 2,000`).
const DOC_QUERY_FUZZ_ITERATIONS: usize = 2400;

/// Total adversarial UTF-8/corrupted buffers, span queries, paths, and IPC streams verified (`>= 2,000`).
const NDJSON_SPAN_IPC_FUZZ_ITERATIONS: usize = 2200;

/// Total arbitrary-byte `JsonDiagRenderer` (`diag`, batch `json`, `SARIF 2.1.0`) iterations (`>= 1,200`).
const JSON_RENDERER_ARBITRARY_BYTES_ITERATIONS: usize = 1200;

/// Total arbitrary-byte `router.parseAndNormalizeFuzzInputHex` iterations (`>= 2,400`).
const FUZZ_INPUT_HEX_ITERATIONS: usize = 2400;

/// Query fragments combined to synthesize valid and escaping `corex doc` queries.
const DOC_QUERY_FRAGMENTS = [_][]const u8{
    "cx",
    "core",
    "fs",
    "io",
    "test",
    "fuzz",
    "File",
    "open",
    "write_atomic",
    "ChoiceCursor",
    "./local_mod",
    "src/net",
    "..",
    ".",
    "",
    "C:",
    "D:",
    "/etc/passwd",
    "\\Windows\\System32",
    "pkg/router",
};

/// Separator and corruption tokens spliced between `DOC_QUERY_FRAGMENTS`.
const DOC_QUERY_SEPARATORS = [_][]const u8{
    "/",
    ".",
    "\\",
    "//",
    "..",
    "./",
    "../",
    "..\\",
    ":",
    " ",
    "`",
    "\x00",
    "\n",
    "\r",
    "\t",
    "\x1b",
    "\x7f",
};

/// Valid and corrupted UTF-8 lines spliced into `VfsSourceMap` fuzz buffers.
const UTF8_AND_CORRUPT_CHUNKS = [_][]const u8{
    "pub fn alpha(val: u32, /): u32 => val +% 1_u32;\n",
    "/| Multi-byte café • λ 𐍈𝐀 docstring.\r\n",
    "let broken_ff = \"\xFF\xFE\";\n",
    "let trunc_3b = \"\xE2\x80\";\r\n",
    "let trunc_4b = \"\xF0\x9F\x92\";\n",
    "let lone_cont = \x80\xBF\xC0\xAF;\n",
    "let overlong_f4 = \xF4\x90\x80\x80;\n",
    "",
    "\n\n\r\n",
};

/// Path prefixes exercised across `normalizePosixRelPath` fuzzing.
const FUZZ_PATH_PREFIXES = [_][]const u8{
    "D:\\GitHub\\corex\\",
    "d:/github/corex/",
    "\\\\?\\D:\\GitHub\\corex\\",
    "\\\\?\\UNC\\srv01\\build_share\\ws\\",
    "//SRV01/BUILD_SHARE/ws/",
    "/home/User/workspace/",
    "/home/user/workspace/",
    "./",
    ".\\",
    "/",
    "",
    "   \t\r\n",
};

/// Relative path tails appended to `FUZZ_PATH_PREFIXES`.
const FUZZ_PATH_TAILS = [_][]const u8{
    "src\\net\\socket.cx",
    "src/main.cx",
    "stdlib\\cx\\test.cx",
    "core/lib.cx",
    ".\\sub\\mod_a.cx",
    "",
};

/// Candidate workspace root arguments paired with fuzzed paths.
const FUZZ_WORKSPACE_ROOTS = [_]?[]const u8{
    null,
    "",
    "/",
    "d:/GitHub/corex",
    "D:\\GitHub\\corex\\",
    "\\\\?\\D:\\GitHub\\corex",
    "//srv01/build_share/ws",
    "\\\\?\\UNC\\SRV01\\build_share\\ws\\",
    "/home/user/workspace",
    "/home/User/workspace/",
};

/// Adversarial and valid `cx.test` IPC frame fragments combined into synthetic child `stderr` streams.
const IPC_FRAME_FRAGMENTS = [_][]const u8{
    "plain progress line before IPC\n",
    "\x1ECX_TEST_EVT:corrupt_unclosed_prefix_without_unit_sep",
    "\x1ECX_TEST_EVT:{\"unclosed_json\":123\x1F",
    "\x1ECX_TEST_EVT:[]\x1F",
    "\x1ECX_TEST_EVT:{\"v\":1}\x1F",
    "\x1ECX_TEST_EVT:{\"k\":\"unknown_kind\",\"file\":\"src/a.cx\"}\x1F",
    "\x1ECX_TEST_EVT:{\"v\":1,\"k\":\"test_fail\",\"test\":\"net.parse\",\"mode\":\"sim\"," ++
        "\"seed\":\"0x9E3779B97F4A7C15\",\"sim_time_ns\":800,\"file\":\"\\\\\\\\?\\\\D:\\\\GitHub\\\\corex\\\\src\\\\fuzz.cx\"," ++
        "\"span\":[0,0,2,5],\"msg\":\"boom\",\"diff\":{\"op\":\"==\",\"actual\":\"1\",\"expect\":\"2\"}," ++
        "\"replay\":\"corex test --sim\"}\x1F",
    "\x1ECX_TEST_EVT:{\"v\":1,\"k\":\"fuzz_fail\",\"test\":\"fuzz_target\",\"runs\":14,\"shrunk\":2," ++
        "\"seed\":\"0x000000000000002A\",\"input_hex\":\"21ff\",\"file\":\"D:\\\\GitHub\\\\corex\\\\src\\\\fuzz.cx\"," ++
        "\"span\":[0,0,999,40],\"msg\":\"panic\",\"replay\":\"corex test --fuzz-input=0x21ff --filter=\\\"fuzz_target\\\"\"}\x1F",
};

// -------------------------------------- INTERNALS --------------------------------------

// ------------------ Fuzz Mutation Generators ------------------

/// Builds a valid multi-symbol `.cxd` buffer with multi-byte UTF-8 prose, parameters, and error variants.
fn buildBaselineMultiSymbolCxdAlloc(allocator: std.mem.Allocator) ![]align(8) u8 {
    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();

    const io_kind_hash = pkg_cxd_seam.computeSymbolPathHash("cx/io.IoErrorKind");
    const fs_err_hash = pkg_cxd_seam.computeSymbolPathHash("cx/fs.FsError");

    try builder.addSymbol(.{
        .fqn = "cx/fs",
        .parent_fqn = "",
        .decl_ordinal = 0,
        .signature = "module cx/fs",
        .summary = "Filesystem primitives • café λ 𐍈.",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 1,
        .kind = .module,
    });
    try builder.addSymbol(.{
        .fqn = "cx/io",
        .parent_fqn = "",
        .decl_ordinal = 1,
        .signature = "module cx/io",
        .summary = "Buffered I/O traits and error taxonomy.",
        .file_path = "stdlib/cx/io.cx",
        .decl_line_1b = 1,
        .kind = .module,
    });
    try builder.addSymbol(.{
        .fqn = "cx/io.IoErrorKind",
        .parent_fqn = "cx/io",
        .decl_ordinal = 0,
        .signature = "pub enum IoErrorKind: u8",
        .summary = "Categorized OS I/O error classes.",
        .file_path = "stdlib/cx/io.cx",
        .decl_line_1b = 24,
        .kind = .enum_type,
        .error_variants = &.{
            .{
                .owner_enum_hash = io_kind_hash,
                .name = "NotFound",
                .doc_str = "Path entry missing – café.",
            },
            .{
                .owner_enum_hash = io_kind_hash,
                .name = "PermissionDenied",
                .payload_ty = "i32",
                .doc_str = "Insufficient privileges (λ).",
            },
        },
    });
    try builder.addSymbol(.{
        .fqn = "cx/fs.FsError",
        .parent_fqn = "cx/fs",
        .decl_ordinal = 0,
        .signature = "pub enum FsError",
        .summary = "Filesystem error sum type.",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 18,
        .kind = .enum_type,
        .error_variants = &.{
            .{
                .owner_enum_hash = fs_err_hash,
                .from_enum_hash = io_kind_hash,
                .name = "Io",
                .payload_ty = "IoErrorKind",
                .doc_str = "Underlying I/O failure.",
                .flags = pkg_cxd_seam.CXD_ERR_VAR_FROM_DELEGATE,
            },
        },
    });
    try builder.addSymbol(.{
        .fqn = "cx/fs.File",
        .parent_fqn = "cx/fs",
        .decl_ordinal = 1,
        .signature = "@linear pub struct File",
        .summary = "Linear OS file descriptor handle.",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 55,
        .kind = .struct_type,
    });
    try builder.addSymbol(.{
        .fqn = "cx/fs.File.open",
        .parent_fqn = "cx/fs.File",
        .decl_ordinal = 0,
        .error_type_fqn = "cx/fs.FsError",
        .signature = "pub fn open(target: Path, /): File!FsError",
        .summary = "Opens `target` in read-only mode (𐍈).",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 72,
        .kind = .constructor,
        .max_subtree_bytes = 256,
        .inferred_effects = .{ .fs = true, .blocking_sync = true },
        .contracts_scratch = .{ .has_no_alloc = true, .has_no_panic = true },
        .entries = &.{
            .{
                .kind = .value_param,
                .name = "target",
                .ty_str = "Path",
                .doc_str = "Filesystem path to open.",
                .param_meta = .{ .zone = .pos_only, .mode = .val },
            },
            .{
                .kind = .returns,
                .name = "File",
                .ty_str = "cx/fs.FsError",
                .doc_str = "Opened linear `File` handle.",
            },
        },
    });
    try builder.addSymbol(.{
        .fqn = "cx/fs.write_atomic",
        .parent_fqn = "cx/fs",
        .decl_ordinal = 2,
        .error_type_fqn = "cx/fs.FsError",
        .signature = "pub fn write_atomic[B: Bytes](dest: Path, data: &B, /, *, sync_all: bool = true): unit!FsError",
        .summary = "Stages and renames `data` atomically into `dest`.",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 140,
        .kind = .function,
        .max_subtree_bytes = 512,
        .inferred_effects = .{ .fs = true, .blocking_sync = true },
        .contracts_scratch = .{ .has_no_panic = true },
        .entries = &.{
            .{ .kind = .type_param, .name = "B", .doc_str = "Contiguous byte container." },
            .{
                .kind = .value_param,
                .name = "dest",
                .ty_str = "Path",
                .doc_str = "Target destination path.",
                .param_meta = .{ .zone = .pos_only, .mode = .val },
            },
            .{
                .kind = .value_param,
                .name = "data",
                .ty_str = "&B",
                .doc_str = "Payload bytes.",
                .param_meta = .{ .zone = .pos_only, .mode = .borrow },
            },
            .{
                .kind = .value_param,
                .name = "sync_all",
                .ty_str = "bool",
                .default_str = "true",
                .doc_str = "Flush parent directory entry.",
                .param_meta = .{ .zone = .kw_only, .mode = .val },
            },
            .{ .kind = .returns, .name = "unit", .ty_str = "cx/fs.FsError" },
            .{ .kind = .error_variant, .name = "Io.NotFound", .doc_str = "Parent directory missing." },
        },
    });

    return builder.finishAlloc(allocator, @splat(0x5A));
}

/// Exercises every read accessor on a validated `CxdView`, verifying UTF-8 validity and bounds safety.
fn exerciseValidatedCxdView(view: CxdView) !void {
    try std.testing.expectEqual(@as(usize, view.header.symbol_count), view.symbols.len);
    try std.testing.expectEqual(@as(usize, view.header.symbol_count), view.metas.len);
    try std.testing.expectEqual(@as(usize, view.header.symbol_count), view.children.len);
    try std.testing.expect(std.unicode.utf8ValidateSlice(view.string_slab));

    const root_children = view.childrenForParentHash(0);
    for (root_children) |root_edge| {
        try std.testing.expect(root_edge.symbol_index < view.symbols.len);
        _ = view.isDirectChildOfParentFqn(root_edge.symbol_index, "");
    }

    var sym_i: u32 = 0;
    while (sym_i < view.symbols.len) : (sym_i += 1) {
        const fqn = view.symbolFqn(sym_i);
        const sig = view.symbolSignature(sym_i);
        const summary = view.symbolSummary(sym_i);
        const file_path = view.symbolFilePath(sym_i);
        try std.testing.expect(std.unicode.utf8ValidateSlice(fqn));
        try std.testing.expect(std.unicode.utf8ValidateSlice(sig));
        try std.testing.expect(std.unicode.utf8ValidateSlice(summary));
        try std.testing.expect(std.unicode.utf8ValidateSlice(file_path));

        if (fqn.len > 0 and view.symbols[sym_i].symbol_path_hash == pkg_cxd_seam.computeSymbolPathHash(fqn)) {
            _ = view.findSymbolIndex(fqn);
        }

        const rec = view.symbols[sym_i];
        for (view.childrenForParentHash(rec.symbol_path_hash)) |child_edge| {
            try std.testing.expect(child_edge.symbol_index < view.symbols.len);
            _ = view.isDirectChildOfParentFqn(child_edge.symbol_index, fqn);
        }

        for (view.entriesForSymbol(sym_i)) |entry_rec| {
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.entryName(entry_rec)));
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.entryType(entry_rec)));
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.entryDefault(entry_rec)));
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.entryDoc(entry_rec)));
        }

        for (view.errorVariantsForSymbol(sym_i)) |err_var| {
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.errorVariantName(err_var)));
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.errorVariantPayloadType(err_var)));
            try std.testing.expect(std.unicode.utf8ValidateSlice(view.errorVariantDoc(err_var)));
        }
    }
}

/// Returns `true` when `raw_query` objectively violates any `ADR-28B` query-jail invariant.
fn hasKnownEscapingOrMalformedPattern(raw_query: []const u8) bool {
    for (raw_query) |byte_val| {
        if (std.ascii.isControl(byte_val)) return true;
    }
    const trimmed = std.mem.trim(u8, raw_query, " `");
    if (trimmed.len == 0) return true;
    if (std.mem.eql(u8, trimmed, ".") or std.mem.eql(u8, trimmed, "..")) return true;
    if (trimmed[0] == '/' or trimmed[0] == '\\') return true;
    if (trimmed[trimmed.len - 1] == '/' or trimmed[trimmed.len - 1] == '\\') return true;
    if (std.mem.indexOfScalar(u8, trimmed, ':') != null) return true;
    if (std.mem.indexOfScalar(u8, trimmed, ' ') != null) return true;
    if (std.mem.indexOf(u8, trimmed, "//") != null or
        std.mem.indexOf(u8, trimmed, "\\\\") != null or
        std.mem.indexOf(u8, trimmed, "/\\") != null or
        std.mem.indexOf(u8, trimmed, "\\/") != null)
    {
        return true;
    }
    const body = if (std.mem.startsWith(u8, trimmed, "./") or std.mem.startsWith(u8, trimmed, ".\\"))
        trimmed[2..]
    else
        trimmed;
    if (body.len == 0 or body[0] == '.' or body[body.len - 1] == '.') return true;
    if (std.mem.indexOf(u8, body, "..") != null) return true;
    return false;
}

// ---------------------------------------- MAIN -----------------------------------------

// ----------------- Deterministic Fuzz Suites ------------------

test "test_fuzz_phase114d_cxd_parse_and_validate_corrupted_headers_tables_and_rehashed_bodies" {
    const allocator = std.testing.allocator;
    const base_cxd = try buildBaselineMultiSymbolCxdAlloc(allocator);
    defer allocator.free(base_cxd);

    // Baseline sanity check before mutation campaign:
    const clean_view = try CxdView.parseAndValidate(base_cxd);
    try exerciseValidatedCxdView(clean_view);

    var prng = std.Random.DefaultPrng.init(0x114D_C8D1_2026_0001);
    const random = prng.random();

    const work_buf = try allocator.alignedAlloc(u8, .@"8", base_cxd.len + 16);
    defer allocator.free(work_buf);

    const base_hdr = std.mem.bytesAsValue(CxdHeader, base_cxd[0..64]);
    const sym_count: usize = base_hdr.symbol_count;
    const entry_count: usize = base_hdr.entry_count;
    const err_count: usize = base_hdr.error_variant_count;
    const sym_off: usize = @sizeOf(CxdHeader);
    const meta_off: usize = sym_off + sym_count * @sizeOf(corex.CxdSymbolRecord);
    const child_off: usize = meta_off + sym_count * @sizeOf(corex.CxdSymbolMeta);
    const entry_off: usize = child_off + sym_count * @sizeOf(corex.CxdChildIndex);
    const err_off: usize = entry_off + entry_count * @sizeOf(corex.CxdDocEntry);
    const slab_off: usize = err_off + err_count * @sizeOf(corex.CxdErrorVariant);

    // Deterministic reserved-bit rejection checks (`inferred_effects` byte `51 & 0xF0` and `CxdErrorVariant.flags & ~0x03`):
    {
        @memcpy(work_buf[0..base_cxd.len], base_cxd);
        work_buf[sym_off + 51] |= 0x10;
        std.mem.bytesAsValue(CxdHeader, work_buf[0..64]).body_blake3_lo64 =
            pkg_cxd_seam.computeBodyBlake3Lo64(work_buf[64..base_cxd.len]);
        try std.testing.expectError(
            error.InvalidEnumTag,
            CxdView.parseAndValidate(work_buf[0..base_cxd.len]),
        );

        @memcpy(work_buf[0..base_cxd.len], base_cxd);
        const err_slice_mut = std.mem.bytesAsSlice(
            corex.CxdErrorVariant,
            work_buf[err_off..slab_off],
        );
        err_slice_mut[0].flags |= 0x0004;
        std.mem.bytesAsValue(CxdHeader, work_buf[0..64]).body_blake3_lo64 =
            pkg_cxd_seam.computeBodyBlake3Lo64(work_buf[64..base_cxd.len]);
        try std.testing.expectError(
            error.InvalidEnumTag,
            CxdView.parseAndValidate(work_buf[0..base_cxd.len]),
        );
    }

    var iter: usize = 0;
    while (iter < CXD_FUZZ_ITERATIONS) : (iter += 1) {
        @memcpy(work_buf[0..base_cxd.len], base_cxd);

        if ((iter & 1) == 0) {
            // [1] 50% Raw bit/byte/truncation/alignment mutations:
            switch (random.uintLessThan(u8, 5)) {
                0 => {
                    const cut_len = random.uintLessThan(usize, base_cxd.len);
                    if (CxdView.parseAndValidate(work_buf[0..cut_len])) |parsed_view| {
                        try exerciseValidatedCxdView(parsed_view);
                    } else |_| {}
                    continue;
                },
                1 => {
                    const shift = random.intRangeAtMost(usize, 1, 7);
                    @memcpy(work_buf[shift .. shift + base_cxd.len], base_cxd);
                    try std.testing.expectError(
                        error.UnalignedBuffer,
                        CxdView.parseAndValidate(work_buf[shift .. shift + base_cxd.len]),
                    );
                    continue;
                },
                else => {
                    const flips = random.intRangeAtMost(usize, 1, 6);
                    var flip_i: usize = 0;
                    while (flip_i < flips) : (flip_i += 1) {
                        const pos = random.uintLessThan(usize, base_cxd.len);
                        work_buf[pos] ^= @as(u8, 1) << random.int(u3);
                    }
                },
            }
        } else {
            // [2] 50% Interior table/slab/header mutations with recomputed `body_blake3_lo64` (hammering Steps [3]–[8]):
            const hdr_mut = std.mem.bytesAsValue(CxdHeader, work_buf[0..64]);
            switch (random.uintLessThan(u8, 14)) {
                0 => {
                    // Corrupt UTF-8 string slab bytes (`InvalidUtf8StringSlab`):
                    const pos = slab_off + random.uintLessThan(usize, base_cxd.len - slab_off);
                    work_buf[pos] = if (random.boolean()) 0xFF else 0xC0;
                },
                1 => {
                    // Corrupt `CxdSymbolRecord.kind` or `_pad` (`InvalidEnumDiscriminant` / `InvalidReservedBytes`):
                    const rec_idx = random.uintLessThan(usize, sym_count);
                    const rec_base = sym_off + rec_idx * @sizeOf(corex.CxdSymbolRecord);
                    if (random.boolean()) {
                        work_buf[rec_base + 55] = random.intRangeAtMost(u8, 13, 255);
                    } else {
                        work_buf[rec_base + 57 + random.uintLessThan(usize, 7)] = random.intRangeAtMost(u8, 1, 255);
                    }
                },
                2 => {
                    // Corrupt `CxdDocEntry` kind, `param_meta`, or `_reserved`:
                    const ent_idx = random.uintLessThan(usize, entry_count);
                    const ent_base = entry_off + ent_idx * @sizeOf(corex.CxdDocEntry);
                    switch (random.uintLessThan(u8, 3)) {
                        0 => work_buf[ent_base + 13] = random.intRangeAtMost(u8, 6, 255),
                        1 => work_buf[ent_base + 14] = 0xC0 | random.uintLessThan(u8, 64),
                        else => work_buf[ent_base + 15] = random.intRangeAtMost(u8, 1, 255),
                    }
                },
                3 => {
                    // 32-bit overflow & OOB spans in `CxdDocEntry.meta_str_off` / `doc_str_off`:
                    const mut_entries = std.mem.bytesAsSlice(
                        corex.CxdDocEntry,
                        work_buf[entry_off..err_off],
                    );
                    const target_ent = &mut_entries[random.uintLessThan(usize, entry_count)];
                    if (random.boolean()) {
                        target_ent.meta_str_off = 0xFFFF_FFF0 + random.uintLessThan(u32, 15);
                        target_ent.name_byte_len = 24;
                    } else {
                        target_ent.doc_str_off = base_hdr.string_slab_bytes + 4;
                        target_ent.doc_byte_len = 8;
                    }
                },
                4 => {
                    // Split multi-byte UTF-8 codepoint boundaries (`Utf8CodepointSplit`) or shift FQN offsets:
                    const mut_syms = std.mem.bytesAsSlice(
                        corex.CxdSymbolRecord,
                        work_buf[sym_off..meta_off],
                    );
                    const target_sym = &mut_syms[random.uintLessThan(usize, sym_count)];
                    target_sym.summary_str_off = random.uintLessThan(u32, base_hdr.string_slab_bytes);
                    target_sym.summary_byte_len = random.intRangeAtMost(u16, 1, 20);
                },
                5 => {
                    // Swap or duplicate `CxdSymbolRecord` rows (`UnsortedSymbolRecords`):
                    const mut_syms = std.mem.bytesAsSlice(
                        corex.CxdSymbolRecord,
                        work_buf[sym_off..meta_off],
                    );
                    const idx_a = random.uintLessThan(usize, sym_count - 1);
                    if (random.boolean()) {
                        const saved = mut_syms[idx_a];
                        mut_syms[idx_a] = mut_syms[idx_a + 1];
                        mut_syms[idx_a + 1] = saved;
                    } else {
                        mut_syms[idx_a + 1] = mut_syms[idx_a];
                    }
                },
                6 => {
                    // Corrupt `CxdChildIndex` order, `symbol_index`, or `parent_path_hash`:
                    const mut_children = std.mem.bytesAsSlice(
                        corex.CxdChildIndex,
                        work_buf[child_off..entry_off],
                    );
                    const child_i = random.uintLessThan(usize, sym_count);
                    switch (random.uintLessThan(u8, 3)) {
                        0 => mut_children[child_i].symbol_index = @intCast(sym_count + random.uintLessThan(usize, 64)),
                        1 => mut_children[child_i].parent_path_hash ^= 0xDEAD_BEEF_CAFE_BABE,
                        else => if (child_i > 0) {
                            mut_children[child_i] = mut_children[child_i - 1];
                        },
                    }
                },
                7 => {
                    // OOB `doc_entry_start` / `err_var_start` spans:
                    if (random.boolean()) {
                        const mut_syms = std.mem.bytesAsSlice(
                            corex.CxdSymbolRecord,
                            work_buf[sym_off..meta_off],
                        );
                        mut_syms[random.uintLessThan(usize, sym_count)].doc_entry_start = 0xFFFF_FFFE;
                    } else {
                        const mut_metas = std.mem.bytesAsSlice(
                            corex.CxdSymbolMeta,
                            work_buf[meta_off..child_off],
                        );
                        mut_metas[random.uintLessThan(usize, sym_count)].err_var_start = 0xFFFF_FFFE;
                    }
                },
                8 => {
                    // Corrupt `CxdErrorVariant._reserved` or string offsets:
                    const mut_errs = std.mem.bytesAsSlice(
                        corex.CxdErrorVariant,
                        work_buf[err_off..slab_off],
                    );
                    const target_err = &mut_errs[random.uintLessThan(usize, err_count)];
                    if (random.boolean()) {
                        target_err._reserved = random.intRangeAtMost(u32, 1, 0xFFFF);
                    } else {
                        target_err.name_str_off = 0xFFFF_FFF8;
                        target_err.name_byte_len = 16;
                    }
                },
                9 => {
                    // Mutate `cxi_blake3` (`bytes[24..56]`, including `bytes[32..40]`) – valid metadata change:
                    random.bytes(work_buf[32..40]);
                },
                10 => {
                    // Overflow header counts (`SizeOverflow` / `LengthMismatch`):
                    hdr_mut.symbol_count = 0x4000_0000;
                    hdr_mut.entry_count = 0x4000_0000;
                },
                11 => {
                    // Set reserved high bits in `inferred_effects` (`byte 51 & 0xF0`):
                    const rec_idx = random.uintLessThan(usize, sym_count);
                    const rec_base = sym_off + rec_idx * @sizeOf(corex.CxdSymbolRecord);
                    work_buf[rec_base + 51] |= @as(u8, random.intRangeAtMost(u8, 1, 15)) << 4;
                    hdr_mut.body_blake3_lo64 = pkg_cxd_seam.computeBodyBlake3Lo64(work_buf[64..base_cxd.len]);
                    try std.testing.expectError(
                        error.InvalidEnumTag,
                        CxdView.parseAndValidate(work_buf[0..base_cxd.len]),
                    );
                    continue;
                },
                12 => {
                    // Set reserved high bits in `CxdErrorVariant.flags & ~0x03`:
                    const mut_errs = std.mem.bytesAsSlice(
                        corex.CxdErrorVariant,
                        work_buf[err_off..slab_off],
                    );
                    const target_err = &mut_errs[random.uintLessThan(usize, err_count)];
                    target_err.flags |= @as(u16, random.intRangeAtMost(u16, 1, 0x3FFF)) << 2;
                    hdr_mut.body_blake3_lo64 = pkg_cxd_seam.computeBodyBlake3Lo64(work_buf[64..base_cxd.len]);
                    try std.testing.expectError(
                        error.InvalidEnumTag,
                        CxdView.parseAndValidate(work_buf[0..base_cxd.len]),
                    );
                    continue;
                },
                else => {
                    // Random body byte flip before rehashing:
                    const body_pos = 64 + random.uintLessThan(usize, base_cxd.len - 64);
                    work_buf[body_pos] ^= random.intRangeAtMost(u8, 1, 255);
                },
            }
            hdr_mut.body_blake3_lo64 = pkg_cxd_seam.computeBodyBlake3Lo64(work_buf[64..base_cxd.len]);
        }

        if (CxdView.parseAndValidate(work_buf[0..base_cxd.len])) |parsed_view| {
            try exerciseValidatedCxdView(parsed_view);
        } else |_| {}
    }
}

test "test_fuzz_phase114d_doc_query_jail_and_normalization" {
    const allocator = std.testing.allocator;
    var prng = std.Random.DefaultPrng.init(0x114D_D0C0_2026_0002);
    const random = prng.random();

    var query_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer query_buf.deinit(allocator);

    var iter: usize = 0;
    while (iter < DOC_QUERY_FUZZ_ITERATIONS) : (iter += 1) {
        query_buf.clearRetainingCapacity();

        const seg_count = random.intRangeAtMost(usize, 0, 5);
        var seg_i: usize = 0;
        while (seg_i < seg_count) : (seg_i += 1) {
            if (seg_i > 0) {
                const sep = DOC_QUERY_SEPARATORS[random.uintLessThan(usize, DOC_QUERY_SEPARATORS.len)];
                try query_buf.appendSlice(allocator, sep);
            }
            const frag = DOC_QUERY_FRAGMENTS[random.uintLessThan(usize, DOC_QUERY_FRAGMENTS.len)];
            try query_buf.appendSlice(allocator, frag);
        }
        if (random.uintLessThan(u8, 5) == 0) {
            try query_buf.append(allocator, random.int(u8));
        }

        const query_slice = query_buf.items;
        const is_rejected = doc_engine.isMalformedOrEscapingDocQuery(query_slice);
        if (hasKnownEscapingOrMalformedPattern(query_slice)) {
            try std.testing.expect(is_rejected);
        }

        const explicit_pkg: ?[]const u8 = if (random.uintLessThan(u8, 4) == 0) "http-router" else null;
        var norm_res = try doc_engine.normalizeDocQuery(allocator, query_slice, explicit_pkg);
        defer norm_res.deinit(allocator);

        if (!is_rejected) {
            try std.testing.expect(norm_res.canonical_fqn.len > 0);
            try std.testing.expect(std.mem.indexOf(u8, norm_res.module_stem, "..") == null);
            try std.testing.expect(std.mem.indexOfScalar(u8, norm_res.module_stem, '\\') == null);
        }
    }
}

test "test_fuzz_phase114d_ndjson_spans_paths_and_ipc_frame_extraction" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    var prng = std.Random.DefaultPrng.init(0x114D_4D15_2026_0003);
    const random = prng.random();

    var src_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer src_buf.deinit(allocator);
    var ipc_stream_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer ipc_stream_buf.deinit(allocator);
    var norm_path_buf: [json_renderer.MAX_NORM_PATH_BYTES]u8 = undefined;

    var iter: usize = 0;
    while (iter < NDJSON_SPAN_IPC_FUZZ_ITERATIONS) : (iter += 1) {
        // [1] Synthesize valid + corrupted UTF-8 source buffer and mount in `VfsSourceMap`:
        src_buf.clearRetainingCapacity();
        const chunk_count = random.intRangeAtMost(usize, 0, 6);
        var chunk_i: usize = 0;
        while (chunk_i < chunk_count) : (chunk_i += 1) {
            const chunk = UTF8_AND_CORRUPT_CHUNKS[random.uintLessThan(usize, UTF8_AND_CORRUPT_CHUNKS.len)];
            try src_buf.appendSlice(allocator, chunk);
        }
        if (random.uintLessThan(u8, 4) == 0 and src_buf.items.len > 0) {
            const pos = random.uintLessThan(usize, src_buf.items.len);
            src_buf.items[pos] = random.int(u8);
        }

        var interner = try StringInterner.init(allocator);
        defer interner.deinit();
        var source_map = VfsSourceMap.init(allocator, &interner);
        defer source_map.deinit(io);

        const fid = try source_map.setOverlay("D:\\GitHub\\corex\\src\\fuzz.cx", src_buf.items, .root);
        const ws_opt = FUZZ_WORKSPACE_ROOTS[random.uintLessThan(usize, FUZZ_WORKSPACE_ROOTS.len)];
        const rend = JsonDiagRenderer.init(&source_map, &interner, ws_opt);

        // [2] Random `(start_byte, end_byte)` queries across `resolveSpan4` & `resolveSarifRegion`:
        const upper_bound: u32 = @intCast(src_buf.items.len + 64);
        const rand_start: u32 = if (random.uintLessThan(u8, 8) == 0)
            std.math.maxInt(u32)
        else
            random.uintLessThan(u32, upper_bound + 1);
        const rand_end: u32 = if (random.uintLessThan(u8, 8) == 0)
            0
        else
            random.uintLessThan(u32, upper_bound + 1);

        const query_span: Span = .{ .file_id = fid, .start_byte = rand_start, .end_byte = rand_end };
        const span4 = json_renderer.resolveSpan4(&source_map, query_span);
        try std.testing.expect(span4.start_byte <= span4.end_byte);
        try std.testing.expect(span4.end_byte <= src_buf.items.len);
        try std.testing.expect(span4.line_1b >= 1);
        try std.testing.expect(span4.col_1b_utf8 >= 1);

        const region = rend.resolveSarifRegion(query_span);
        try std.testing.expect(region.byte_offset <= src_buf.items.len);
        try std.testing.expect(region.byte_offset + region.byte_length <= src_buf.items.len);
        try std.testing.expect(region.start_line >= 1);
        try std.testing.expect(region.start_col >= 1);
        try std.testing.expect(
            region.end_line > region.start_line or
                (region.end_line == region.start_line and region.end_col >= region.start_col),
        );

        // [3] Random `(line_1b, col_1b)` queries across `resolveLineColToSpan4`:
        const query_line: u32 = switch (random.uintLessThan(u8, 4)) {
            0 => 0,
            1 => 999,
            2 => std.math.maxInt(u32),
            else => random.intRangeAtMost(u32, 1, 12),
        };
        const query_col: u32 = switch (random.uintLessThan(u8, 4)) {
            0 => 0,
            1 => 500,
            2 => std.math.maxInt(u32),
            else => random.intRangeAtMost(u32, 1, 48),
        };
        const lc_span4 = json_renderer.resolveLineColToSpan4(
            &source_map,
            ws_opt,
            "\\\\?\\D:\\GitHub\\corex\\src\\fuzz.cx",
            query_line,
            query_col,
        );
        try std.testing.expect(lc_span4.start_byte <= lc_span4.end_byte);
        try std.testing.expect(lc_span4.end_byte <= src_buf.items.len);
        try std.testing.expect(lc_span4.line_1b >= 1);
        try std.testing.expect(lc_span4.col_1b_utf8 >= 1);

        // [4] Random Win32/verbatim/UNC/POSIX `normalizePosixRelPath` inputs:
        const pfx = FUZZ_PATH_PREFIXES[random.uintLessThan(usize, FUZZ_PATH_PREFIXES.len)];
        const tail = FUZZ_PATH_TAILS[random.uintLessThan(usize, FUZZ_PATH_TAILS.len)];
        const combined_path = try std.fmt.allocPrint(allocator, "{s}{s}", .{ pfx, tail });
        defer allocator.free(combined_path);
        const norm_rel = json_renderer.normalizePosixRelPath(combined_path, ws_opt, &norm_path_buf);
        try std.testing.expect(norm_rel.len > 0);
        try std.testing.expect(std.mem.indexOfScalar(u8, norm_rel, '\\') == null);

        // [5] Corrupted `\x1ECX_TEST_EVT:…\x1F` `stderr` stream extraction:
        ipc_stream_buf.clearRetainingCapacity();
        const frame_n = random.intRangeAtMost(usize, 1, 5);
        var frame_i: usize = 0;
        while (frame_i < frame_n) : (frame_i += 1) {
            const frag = IPC_FRAME_FRAGMENTS[random.uintLessThan(usize, IPC_FRAME_FRAGMENTS.len)];
            try ipc_stream_buf.appendSlice(allocator, frag);
        }
        if (random.uintLessThan(u8, 3) == 0 and ipc_stream_buf.items.len > 4) {
            const mut_at = random.uintLessThan(usize, ipc_stream_buf.items.len);
            ipc_stream_buf.items[mut_at] ^= random.int(u8);
        }

        var extracted: std.ArrayListUnmanaged([]u8) = .empty;
        defer {
            for (extracted.items) |obj_bytes| allocator.free(obj_bytes);
            extracted.deinit(allocator);
        }
        try rend.extractCxTestIpcEventObjectsAlloc(allocator, ipc_stream_buf.items, &extracted);
        for (extracted.items) |json_obj_slice| {
            var parsed = try std.json.parseFromSlice(std.json.Value, allocator, json_obj_slice, .{});
            defer parsed.deinit();
            try std.testing.expect(parsed.value == .object);
        }
    }
}

test "test_fuzz_phase114d_json_renderer_arbitrary_bytes_and_fuzz_input_hex_normalizer" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    var prng = std.Random.DefaultPrng.init(0x114D_7504_2026_0004);
    const random = prng.random();

    const all_codes = std.enums.values(diagnostic.DiagnosticCode);

    // [1] Structure-aware `JsonDiagRenderer` fuzzing with arbitrary `0x00..0xFF` bytes across all fields:
    var iter: usize = 0;
    while (iter < JSON_RENDERER_ARBITRARY_BYTES_ITERATIONS) : (iter += 1) {
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();
        var source_map = VfsSourceMap.init(allocator, &interner);
        defer source_map.deinit(io);

        var msg_buf: [48]u8 = undefined;
        var path_tail_buf: [32]u8 = undefined;
        var label_buf: [32]u8 = undefined;
        var repl_buf: [32]u8 = undefined;
        var fix_msg_buf: [28]u8 = undefined;
        var hop_sym_buf: [24]u8 = undefined;
        var hop_reason_buf: [20]u8 = undefined;
        var hop_cf_buf: [28]u8 = undefined;
        var fuzz_utf8_buf: [24]u8 = undefined;

        const msg_len = random.uintLessThan(usize, msg_buf.len + 1);
        random.bytes(msg_buf[0..msg_len]);
        const path_tail_len = random.intRangeAtMost(usize, 1, path_tail_buf.len);
        random.bytes(path_tail_buf[0..path_tail_len]);
        const label_len = random.uintLessThan(usize, label_buf.len + 1);
        random.bytes(label_buf[0..label_len]);
        const repl_len = random.uintLessThan(usize, repl_buf.len + 1);
        random.bytes(repl_buf[0..repl_len]);
        const fix_msg_len = random.uintLessThan(usize, fix_msg_buf.len + 1);
        random.bytes(fix_msg_buf[0..fix_msg_len]);
        const hop_sym_len = random.intRangeAtMost(usize, 1, hop_sym_buf.len);
        random.bytes(hop_sym_buf[0..hop_sym_len]);
        const hop_reason_len = random.uintLessThan(usize, hop_reason_buf.len + 1);
        random.bytes(hop_reason_buf[0..hop_reason_len]);
        const hop_cf_len = random.intRangeAtMost(usize, 1, hop_cf_buf.len);
        random.bytes(hop_cf_buf[0..hop_cf_len]);
        const fuzz_utf8_len = random.uintLessThan(usize, fuzz_utf8_buf.len + 1);
        random.bytes(fuzz_utf8_buf[0..fuzz_utf8_len]);

        const raw_path = try std.fmt.allocPrint(
            allocator,
            "D:\\GitHub\\corex\\src\\{s}.cx",
            .{path_tail_buf[0..path_tail_len]},
        );
        defer allocator.free(raw_path);

        const src_chunk = UTF8_AND_CORRUPT_CHUNKS[random.uintLessThan(usize, UTF8_AND_CORRUPT_CHUNKS.len)];
        const fid = try source_map.setOverlay(raw_path, src_chunk, .root);
        const repl_id = try interner.intern(repl_buf[0..repl_len]);
        const ws_opt = FUZZ_WORKSPACE_ROOTS[random.uintLessThan(usize, FUZZ_WORKSPACE_ROOTS.len)];
        const rend = JsonDiagRenderer.init(&source_map, &interner, ws_opt);

        const chosen_code = all_codes[random.uintLessThan(usize, all_codes.len)];
        const max_off: u32 = @intCast(src_chunk.len + 16);
        const p_span: Span = .{
            .file_id = fid,
            .start_byte = random.uintLessThan(u32, max_off + 1),
            .end_byte = random.uintLessThan(u32, max_off + 1),
        };
        const s_span: Span = .{
            .file_id = fid,
            .start_byte = random.uintLessThan(u32, max_off + 1),
            .end_byte = random.uintLessThan(u32, max_off + 1),
        };

        const labels = [_]diagnostic.LabeledSpan{
            .{ .span = s_span, .label = label_buf[0..label_len], .style = .secondary },
        };
        const edits = [_]diagnostic.TextEdit{
            .{
                .file_id = fid,
                .start_byte = p_span.start_byte,
                .end_byte = p_span.end_byte,
                .replacement_id = repl_id,
            },
        };
        const fixes = [_]diagnostic.SuggestedFix{
            .{
                .message = fix_msg_buf[0..fix_msg_len],
                .applicability = switch (random.uintLessThan(u8, 3)) {
                    0 => .machine_applicable,
                    1 => .maybe_incorrect,
                    else => .has_placeholders,
                },
                .edits = &edits,
            },
        };
        const hops = [_]diagnostic.WitnessHop{
            .{
                .fn_symbol = hop_sym_buf[0..hop_sym_len],
                .span = s_span,
                .reason = if (hop_reason_len > 0) hop_reason_buf[0..hop_reason_len] else null,
                .cross_file = if (random.boolean()) hop_cf_buf[0..hop_cf_len] else null,
            },
        };

        const fuzzed_diag: diagnostic.Diagnostic = .{
            .code = chosen_code,
            .severity = if (random.boolean()) .err else .warning,
            .primary_span = p_span,
            .message = msg_buf[0..msg_len],
            .labels = &labels,
            .suggestions = &fixes,
            .witness = .{
                .contract_or_pkg = "@no_panic",
                .violating_effect_or_budget = "may_panic",
                .hops = &hops,
            },
            .was_applied_by_fix = false,
        };
        var fixed_audit_diag = fuzzed_diag;
        fixed_audit_diag.was_applied_by_fix = true;

        // (a) `writeDiagnosticEvent` -> valid single-line JSON object:
        {
            var nd_alloc = std.Io.Writer.Allocating.init(allocator);
            defer nd_alloc.deinit();
            _ = try rend.writeDiagnosticEvent(&nd_alloc.writer, fuzzed_diag);
            const trimmed_line = std.mem.trimEnd(u8, nd_alloc.written(), "\n");
            try std.testing.expectEqual(@as(usize, 0), std.mem.count(u8, trimmed_line, "\n"));
            var parsed_nd = try std.json.parseFromSlice(std.json.Value, allocator, trimmed_line, .{});
            defer parsed_nd.deinit();
            try std.testing.expect(parsed_nd.value == .object);
        }

        // (b) `writeBatchJsonEnvelope` (with `fixed_audit_diag`, `fuzzed_diag`, and arbitrary-byte `fuzz_fail`):
        const fuzzed_ff: json_renderer.FuzzFailureEvent = .{
            .test_name = hop_sym_buf[0..hop_sym_len],
            .runs = random.intRangeAtMost(u64, 0, 500),
            .shrunk = random.intRangeAtMost(u64, 0, 64),
            .seed = random.int(u64),
            .file = raw_path,
            .span = json_renderer.resolveSpan4(&source_map, p_span),
            .input_hex = "deadbeef",
            .input_str = fuzz_utf8_buf[0..fuzz_utf8_len],
            .msg = msg_buf[0..msg_len],
            .replay = fix_msg_buf[0..fix_msg_len],
        };
        {
            var batch_alloc = std.Io.Writer.Allocating.init(allocator);
            defer batch_alloc.deinit();
            try rend.writeBatchJsonEnvelope(
                &batch_alloc.writer,
                .{
                    .cmd = "test",
                    .pkg = hop_sym_buf[0..hop_sym_len],
                    .seed = random.int(u64),
                },
                &.{fixed_audit_diag},
                &.{fuzzed_diag},
                &.{.{ .fuzz_fail = fuzzed_ff }},
                .{
                    .ok = false,
                    .errors = 1,
                    .warnings = 0,
                    .fixed = 1,
                    .passed = 2,
                    .failed = 1,
                    .truncated = 0,
                    .elapsed_ns = 1_500_000,
                },
            );
            var parsed_batch = try std.json.parseFromSlice(
                std.json.Value,
                allocator,
                batch_alloc.written(),
                .{},
            );
            defer parsed_batch.deinit();
            try std.testing.expect(parsed_batch.value == .object);
        }

        // (c) `writeSarifReport` -> valid OASIS `SARIF 2.1.0` JSON object:
        {
            var sarif_alloc = std.Io.Writer.Allocating.init(allocator);
            defer sarif_alloc.deinit();
            try rend.writeSarifReport(&sarif_alloc.writer, &.{fuzzed_diag}, hop_sym_buf[0..hop_sym_len]);
            var parsed_sarif = try std.json.parseFromSlice(
                std.json.Value,
                allocator,
                sarif_alloc.written(),
                .{},
            );
            defer parsed_sarif.deinit();
            try std.testing.expectEqualStrings("2.1.0", parsed_sarif.value.object.get("version").?.string);
        }

        // (d) Framed `fuzz_fail` IPC extraction with arbitrary `0x00..0xFF` bytes serialized + mutated:
        {
            var raw_ff_alloc = std.Io.Writer.Allocating.init(allocator);
            defer raw_ff_alloc.deinit();
            try raw_ff_alloc.writer.writeAll(json_renderer.CX_TEST_IPC_PREFIX);
            try rend.writeFuzzFailureEventObject(&raw_ff_alloc.writer, fuzzed_ff);
            try raw_ff_alloc.writer.writeByte(json_renderer.CX_TEST_IPC_SUFFIX_BYTE);

            const frame_copy = try allocator.dupe(u8, raw_ff_alloc.written());
            defer allocator.free(frame_copy);
            if (random.uintLessThan(u8, 3) == 0 and frame_copy.len > 16) {
                const flip_pos = random.uintLessThan(usize, frame_copy.len);
                frame_copy[flip_pos] = random.int(u8);
            }

            var out_ipc: std.ArrayListUnmanaged([]u8) = .empty;
            defer {
                for (out_ipc.items) |obj_b| allocator.free(obj_b);
                out_ipc.deinit(allocator);
            }
            try rend.extractCxTestIpcEventObjectsAlloc(allocator, frame_copy, &out_ipc);
            for (out_ipc.items) |norm_obj| {
                var parsed_ipc = try std.json.parseFromSlice(std.json.Value, allocator, norm_obj, .{});
                defer parsed_ipc.deinit();
                try std.testing.expect(parsed_ipc.value == .object);
            }
        }
    }

    // [2] Fuzz `router.parseAndNormalizeFuzzInputHex` across valid, malformed, control-byte, and `> 64 KiB` inputs:
    const hex_alphabet = "0123456789abcdefABCDEF";
    var hex_iter: usize = 0;
    while (hex_iter < FUZZ_INPUT_HEX_ITERATIONS) : (hex_iter += 1) {
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const arena_alloc = arena.allocator();

        var cand_buf: std.ArrayListUnmanaged(u8) = .empty;
        if (hex_iter == 0) {
            try cand_buf.appendNTimes(arena_alloc, 'F', 131_074);
        } else {
            switch (random.uintLessThan(u8, 5)) {
                0 => {
                    if (random.boolean()) try cand_buf.appendSlice(arena_alloc, "  \t");
                    if (random.boolean()) {
                        try cand_buf.appendSlice(arena_alloc, if (random.boolean()) "0x" else "0X");
                    }
                    const pair_count = random.uintLessThan(usize, 40);
                    var pair_i: usize = 0;
                    while (pair_i < pair_count * 2) : (pair_i += 1) {
                        try cand_buf.append(
                            arena_alloc,
                            hex_alphabet[random.uintLessThan(usize, hex_alphabet.len)],
                        );
                    }
                    if (random.boolean()) try cand_buf.appendSlice(arena_alloc, "\r\n ");
                },
                1 => {
                    const odd_count = random.uintLessThan(usize, 32) * 2 + 1;
                    var ch_i: usize = 0;
                    while (ch_i < odd_count) : (ch_i += 1) {
                        try cand_buf.append(
                            arena_alloc,
                            hex_alphabet[random.uintLessThan(usize, hex_alphabet.len)],
                        );
                    }
                },
                else => {
                    const arb_len = random.uintLessThan(usize, 64);
                    const slice = try arena_alloc.alloc(u8, arb_len);
                    random.bytes(slice);
                    try cand_buf.appendSlice(arena_alloc, slice);
                },
            }
        }

        const parsed_hex = try router.parseAndNormalizeFuzzInputHex(arena_alloc, cand_buf.items);
        var trimmed = std.mem.trim(u8, cand_buf.items, " \t\r\n");
        if (std.mem.startsWith(u8, trimmed, "0x") or std.mem.startsWith(u8, trimmed, "0X")) {
            trimmed = trimmed[2..];
        }
        switch (parsed_hex) {
            .ok => |norm_hex| {
                try std.testing.expect(norm_hex.len <= 131_072);
                try std.testing.expectEqual(@as(usize, 0), norm_hex.len % 2);
                try std.testing.expectEqual(trimmed.len, norm_hex.len);
                for (norm_hex) |ch_b| {
                    try std.testing.expect((ch_b >= '0' and ch_b <= '9') or (ch_b >= 'a' and ch_b <= 'f'));
                }
            },
            .exceeds_max_bytes => {
                try std.testing.expect(trimmed.len > 131_072);
            },
            .invalid_hex => {
                var has_non_hex = (trimmed.len % 2) != 0;
                for (trimmed) |ch_b| {
                    if (!std.ascii.isHex(ch_b)) {
                        has_non_hex = true;
                        break;
                    }
                }
                try std.testing.expect(has_non_hex);
            },
        }
    }
}
