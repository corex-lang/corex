//! Phase 11.4g Scoped `with`, `for … in own[?]`, Wishlist (`SW-028`–`SW-050`) & Bug Regressions Suite
//!
//! Exercises all Phase 11.4g language, type-system, SAST, and `stdlib/cx/` deliverables across
//! `core/{mem,atomic}.cx`, `stdlib/cx/{lib,mem,io,path,str,test}.cx`, and Stage 0:
//! - Scoped `with [mut] [name :=] expr, … { … }` reverse-LIFO finalization across multi-guard blocks,
//!   anonymous guards, `break`, `continue`, early `return`, and `?` partial-acquisition unwind, plus
//!   `SW-050` `for x in own iter` & `for x in own? iter` auto-closing across 4 backends (`--dev` & `--release`),
//! - Implicit `&mut T` / `&mut [T]` loop/branch reborrowing + two-phase evaluation, multi-level nested
//!   Maranget `match` exhaustiveness, selective `use` of `@attribute_schema`, caller-side `W0401`
//!   (and `@cfg(false)` / `comptime if false` non-triggering), complete `SW-028`–`SW-049` &
//!   `impl Path | PathBuf` 4-tier differential parity, and all 4 mandatory session bug regressions,
//! - Negative `compile_fail` matrix (`E0313` manual consumption note on `with`, `E0306` escape, `E0402`
//!   non-`Scoped` value in `with`, `E0459` fallible `for` missing `own?`, `E0305` `both_mut(x, x)` &
//!   destructive `arena.reset()` / `arena.restore(caller_cp)`, `E0306` `&mut &T` & `ArenaWriter` escape,
//!   `E0415` nested `match` guard/missing-pattern witness, `E0510`/`E0502` top-level `@compile_assert`,
//!   `E0215` `SW-040` trailing-`and` note, `E0409`/`E0250` `mod`, `E0401` `*T -> *mut opaque`, `E0309`
//!   `UnsafeCell` `!Sync`, and `E0304` `@linear` `mem.drop`).
//!
//! Consolidates 4-tier native C99/LLVM builds and reuses warm `CompilerDb` state so surgical Debug runs
//! stay fast while verifying 100% of `--dev` and `--release` backends.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const CompilerDb = corex.CompilerDb;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const FileId = corex.FileId;
const TargetSpec = corex.TargetSpec;
const VfsSourceMap = corex.VfsSourceMap;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for all canonical `STD_CORE_CANONICAL_MODULES` (`core/` + `stdlib/cx/`).
const MountedStdBundle = struct {
    /// Fixed storage for every canonical `core/` and `stdlib/cx/` `FileId` (+ optional test seam module).
    storage: [STD_CORE_MODULES.len + 2]FileId = undefined,
    /// Active mounted module count.
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const MountedStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

/// Table-driven negative `compile_fail` test case pairing a `.cx` snippet with its expected diagnostic.
const CompileFailCase = struct {
    /// Descriptive case identifier printed on assertion failure.
    label: []const u8,
    /// Complete `.cx` module expected to fail parsing, type-checking, HIR lowering, or SAST verification.
    source: []const u8,
    /// Expected primary `DiagnosticCode` emitted by the compiler pipeline.
    expected_code: DiagnosticCode,
    /// Optional substring required inside the matching diagnostic's primary message, labels, or notes.
    expected_note_or_msg_substr: ?[]const u8 = null,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core/` and `stdlib/cx/` module path table (`58` files).
const STD_CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES;

/// Number of `core/` kernel files at the prefix of `STD_CORE_MODULES`.
const CORE_MODULE_COUNT: usize = 14;

/// Monotonic atomic counter guaranteeing collision-free `.zig-cache/phase114g_tmp_*` directories.
var next_tmp_seq: std.atomic.Value(u32) = .init(1);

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

/// Mounts the 14 foundational `core/*.cx` files into `db` as `"core"` & `"cx"` (`0` Tier-3 `stdlib/cx/` overhead).
fn mountCoreTreeIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) ![CORE_MODULE_COUNT]FileId {
    var file_ids: [CORE_MODULE_COUNT]FileId = undefined;
    for (STD_CORE_MODULES[0..CORE_MODULE_COUNT], 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        file_ids[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.symbol_table.markCoreKernelFile(fid);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const core_root_fid = file_ids[0];
    try db.registerRootModule("core", core_root_fid);
    try db.registerRootModule("cx", core_root_fid);
    try db.discoverAndMountReachableUseGraph(&file_ids, .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (file_ids) |fid| {
        _ = try db.parseCst(fid);
        _ = try db.resolveSignatures(fid);
    }
    return file_ids;
}

/// Mounts all canonical `core/` + `stdlib/cx/` files into `db` with `.std_core` privileges on demand.
fn mountStdCoreAndCxIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) !MountedStdBundle {
    var bundle: MountedStdBundle = .{};
    for (STD_CORE_MODULES, 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        bundle.storage[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        if (i < CORE_MODULE_COUNT) {
            try db.symbol_table.markCoreKernelFile(fid);
        }
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const cx_root_fid = bundle.storage[CORE_MODULE_COUNT];
    try db.registerRootModule("core", bundle.storage[0]);
    try db.registerRootModule("cx", cx_root_fid);
    try db.registerCxStdlibPreludeRoot(cx_root_fid);

    bundle.count = STD_CORE_MODULES.len;
    try db.discoverAndMountReachableUseGraph(bundle.asSlice(), .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (bundle.storage[0 .. CORE_MODULE_COUNT + 1]) |seed_fid| {
        _ = try db.parseCst(seed_fid);
        _ = try db.resolveSignatures(seed_fid);
    }
    return bundle;
}

/// Mounts `core/` + unmodified `stdlib/cx/{col,io,math,mem,path,str}.cx` (with a minimal `fs` sentinel seam) for fast 6-mode codegen.
fn mountFocusedStdIoPathMemIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) !MountedStdBundle {
    var bundle: MountedStdBundle = .{};
    for (STD_CORE_MODULES[0..CORE_MODULE_COUNT], 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(i)));
        bundle.storage[i] = fid;
        try db.setFilePackageId(fid, .std_core);
        try db.symbol_table.markCoreKernelFile(fid);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }
    bundle.count = CORE_MODULE_COUNT;

    // Trim unused subsystem `pub use` re-exports from `stdlib/cx/lib.cx` while keeping prelude traits/helpers verbatim:
    const raw_lib = try std.Io.Dir.cwd().readFileAlloc(
        io,
        "stdlib/cx/lib.cx",
        allocator,
        .limited(1024 * 1024),
    );
    defer allocator.free(raw_lib);
    const norm_lib = try normalizeLfAlloc(allocator, raw_lib);
    defer allocator.free(norm_lib);

    const types_marker = "// ---------------------------------------- TYPES ----------------------------------------";
    const types_pos = std.mem.indexOf(u8, norm_lib, types_marker) orelse return error.InvalidCharacter;
    const trimmed_lib_prefix =
        \\/# Focused `cx` Prelude Mount for `io`/`path`/`mem`/`col`/`str` 6-Mode Differential Verification
        \\/#
        \\/# Preserves `stdlib/cx/lib.cx` prelude traits verbatim while omitting unrelated network/HTTP/FS trees.
        \\
        \\use core/panic.notify_test_panic_hook;
        \\
        \\pub use core/atomic;
        \\pub use core/ffi;
        \\pub use core/runtime;
        \\pub use core/simd;
        \\pub use core/sys;
        \\
        \\pub use ./col & .{Map, Set, Vec};
        \\pub use ./fs;
        \\pub use ./io;
        \\pub use ./math;
        \\pub use ./mem;
        \\pub use ./path;
        \\pub use ./str & .String;
        \\
        \\
    ;
    const trimmed_lib = try std.fmt.allocPrint(allocator, "{s}{s}", .{ trimmed_lib_prefix, norm_lib[types_pos..] });
    defer allocator.free(trimmed_lib);

    const cx_root_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(bundle.count)));
    bundle.storage[bundle.count] = cx_root_fid;
    bundle.count += 1;
    try db.setFilePackageId(cx_root_fid, .std_core);
    try db.setFilePath(cx_root_fid, "stdlib/cx/lib.cx");
    _ = try db.setInput(cx_root_fid, trimmed_lib, .high);

    const focused_cx_paths = [_][]const u8{
        "stdlib/cx/col.cx",
        "stdlib/cx/io.cx",
        "stdlib/cx/math.cx",
        "stdlib/cx/mem.cx",
        "stdlib/cx/path.cx",
        "stdlib/cx/str.cx",
    };
    for (focused_cx_paths) |mod_path| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(
            io,
            mod_path,
            allocator,
            .limited(4 * 1024 * 1024),
        );
        defer allocator.free(raw_bytes);
        const norm_bytes = try normalizeLfAlloc(allocator, raw_bytes);
        defer allocator.free(norm_bytes);

        const fid = FileId.fromInt(base_file_id + @as(u32, @intCast(bundle.count)));
        bundle.storage[bundle.count] = fid;
        bundle.count += 1;
        try db.setFilePackageId(fid, .std_core);
        try db.setFilePath(fid, mod_path);
        _ = try db.setInput(fid, norm_bytes, .high);
    }

    const fs_stub_fid = FileId.fromInt(base_file_id + @as(u32, @intCast(bundle.count)));
    bundle.storage[bundle.count] = fs_stub_fid;
    bundle.count += 1;
    const fs_stub_src =
        \\/# Minimal `stdlib/cx/fs.cx` Sentinel Seam for Pure In-Memory `cx/io` & `cx/path` Tests
        \\/#
        \\/# Supplies the six `file_sentinel_*` callbacks imported by `stdlib/cx/io.cx` without `18.6K` LOC of OS FS code.
        \\
        \\use ./io.{IoError, IoSlice, IoSliceMut, OutBuf, SeekFrom};
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Sentinel read callback stub.
        \\pub(pkg) fn file_sentinel_read_out(_ctx: *mut opaque, _out: &mut OutBuf, /): usize!IoError => .Ok(0_usize);
        \\/| Sentinel vectored read callback stub.
        \\pub(pkg) fn file_sentinel_read_vectored(_ctx: *mut opaque, _bufs: &mut [IoSliceMut], /): usize!IoError => .Ok(0_usize);
        \\/| Sentinel write callback stub.
        \\pub(pkg) fn file_sentinel_write(_ctx: *mut opaque, _buf: &[u8], /): usize!IoError => .Ok(0_usize);
        \\/| Sentinel vectored write callback stub.
        \\pub(pkg) fn file_sentinel_write_vectored(_ctx: *mut opaque, _bufs: &[IoSlice], /): usize!IoError => .Ok(0_usize);
        \\/| Sentinel flush callback stub.
        \\pub(pkg) fn file_sentinel_flush(_ctx: *mut opaque, /): unit!IoError => .Ok(());
        \\/| Sentinel seek callback stub.
        \\pub(pkg) fn file_sentinel_seek(_ctx: *mut opaque, _pos: SeekFrom, /): u64!IoError => .Ok(0_u64);
    ++ "\n";
    try db.setFilePackageId(fs_stub_fid, .std_core);
    try db.setFilePath(fs_stub_fid, "stdlib/cx/fs.cx");
    _ = try db.setInput(fs_stub_fid, fs_stub_src, .high);

    try db.registerRootModule("core", bundle.storage[0]);
    try db.registerRootModule("cx", cx_root_fid);
    try db.registerCxStdlibPreludeRoot(cx_root_fid);
    try db.discoverAndMountReachableUseGraph(bundle.asSlice(), .{
        .io = null,
        .vfs_map = vfs_map,
        .default_durability = .high,
    });
    for (bundle.asSlice()) |mounted_fid| {
        _ = try db.parseCst(mounted_fid);
        _ = try db.resolveSignatures(mounted_fid);
    }
    return bundle;
}

/// Mounts a virtual `.cx` source buffer at `rel_path` into `db` as `.root` and resolves its `use` graph.
fn mountUserSourceIntoDb(
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    fid: FileId,
    rel_path: []const u8,
    source_text: []const u8,
) !void {
    try db.setFilePackageId(fid, .root);
    try db.setFilePath(fid, rel_path);
    _ = try db.setInput(fid, source_text, .low);
    try db.discoverAndMountReachableUseGraph(&.{fid}, .{
        .io = null,
        .vfs_map = vfs_map,
    });
}

/// Collects parse, signature, body, HIR, `comptime`, and 4-pass SAST diagnostics on single-file `root_fid`.
fn collectSingleFileDiagnostics(
    db: *CompilerDb,
    root_fid: FileId,
    out_sink: *DiagnosticSink,
) !void {
    const parsed = try db.parseCst(root_fid);
    for (parsed.diagnostics.diagnostics.items) |diag_item| {
        _ = try out_sink.emit(diag_item);
    }
    _ = try db.resolveSignatures(root_fid);
    if (db.getSignatureDiagnostics(root_fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| {
            _ = try out_sink.emit(diag_item);
        }
    }
    const tree = try db.extractItemTree(root_fid);
    const entry_copy = try db.allocator.dupe(corex.query_db.ItemTreeEntry, tree.entries);
    defer db.allocator.free(entry_copy);
    for (entry_copy) |entry| {
        _ = try db.typecheckBody(entry.def_id);
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.lowerDefHir(entry.def_id);
        if (db.hir_diagnostics.getPtr(entry.def_id.asInt())) |hir_sink| {
            for (hir_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.verifySastMir(entry.def_id);
        if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        if (entry.kind == .const_decl or entry.kind == .extern_block) {
            _ = db.evalComptimeDef(entry.def_id) catch {};
            if (db.getComptimeDiagnostics(entry.def_id)) |ct_sink| {
                for (ct_sink.diagnostics.items) |diag_item| {
                    _ = try out_sink.emit(diag_item);
                }
            }
        }
    }
}

/// Collects parse, signature, body, HIR, `comptime`, and 4-pass SAST diagnostics across `root_fid` + active defs.
fn collectReachableAndActiveDiagnostics(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    root_fid: FileId,
    extra_files: []const FileId,
    out_sink: *DiagnosticSink,
) !void {
    const parsed = try db.parseCst(root_fid);
    for (parsed.diagnostics.diagnostics.items) |diag_item| {
        _ = try out_sink.emit(diag_item);
    }
    _ = try db.resolveSignatures(root_fid);
    if (db.getSignatureDiagnostics(root_fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| {
            _ = try out_sink.emit(diag_item);
        }
    }
    const tree = try db.extractItemTree(root_fid);
    const entry_copy = try db.allocator.dupe(corex.query_db.ItemTreeEntry, tree.entries);
    defer db.allocator.free(entry_copy);
    for (entry_copy) |entry| {
        _ = try db.typecheckBody(entry.def_id);
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.lowerDefHir(entry.def_id);
        if (db.hir_diagnostics.getPtr(entry.def_id.asInt())) |hir_sink| {
            for (hir_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.verifySastMir(entry.def_id);
        if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        if (entry.kind == .const_decl or entry.kind == .extern_block) {
            _ = db.evalComptimeDef(entry.def_id) catch {};
            if (db.getComptimeDiagnostics(entry.def_id)) |ct_sink| {
                for (ct_sink.diagnostics.items) |diag_item| {
                    _ = try out_sink.emit(diag_item);
                }
            }
        }
    }

    var reach_list: std.ArrayListUnmanaged(FileId) = .empty;
    defer reach_list.deinit(allocator);
    try db.collectReachableModuleFiles(root_fid, extra_files, &reach_list);

    var active_defs: std.ArrayListUnmanaged(corex.DefId) = .empty;
    defer active_defs.deinit(allocator);
    try db.collectActiveModuleDefIds(allocator, &.{root_fid}, reach_list.items, &active_defs);

    for (active_defs.items) |def_id| {
        if (def_id.fileId() == root_fid) continue;
        if (db.getFilePackageId(def_id.fileId()) == .std_core) continue;
        _ = try db.typecheckBody(def_id);
        if (db.getBodyDiagnostics(def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.lowerDefHir(def_id);
        if (db.hir_diagnostics.getPtr(def_id.asInt())) |hir_sink| {
            for (hir_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
        _ = try db.verifySastMir(def_id);
        if (db.getSastDiagnostics(def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| {
                _ = try out_sink.emit(diag_item);
            }
        }
    }
}

/// Returns `true` if `sink` contains at least one diagnostic matching `expected_code`.
fn sinkHasCode(sink: *const DiagnosticSink, expected_code: DiagnosticCode) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code == expected_code) return true;
    }
    return false;
}

/// Returns `true` if `sink` has `expected_code` whose message, labels, or notes contain `substr`.
fn sinkHasCodeWithSubstr(
    sink: *const DiagnosticSink,
    expected_code: DiagnosticCode,
    substr: []const u8,
) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code != expected_code) continue;
        if (std.mem.indexOf(u8, diag_item.message, substr) != null) return true;
        for (diag_item.labels) |lbl_item| {
            if (std.mem.indexOf(u8, lbl_item.label, substr) != null) return true;
        }
        for (diag_item.notes) |note_line| {
            if (std.mem.indexOf(u8, note_line, substr) != null) return true;
        }
    }
    return false;
}

/// Prints diagnostics in `sink` (including notes) to `stderr` for immediate failure triage.
fn dumpDiagnostics(label: []const u8, sink: *const DiagnosticSink) void {
    for (sink.diagnostics.items) |diag_item| {
        std.debug.print(
            "[{s}] fid={d} {d}..{d} {s}: {s}\n",
            .{
                label,
                diag_item.primary_span.file_id.asInt(),
                diag_item.primary_span.start_byte,
                diag_item.primary_span.end_byte,
                @tagName(diag_item.code),
                diag_item.message,
            },
        );
        for (diag_item.notes) |note_line| {
            std.debug.print("  note: {s}\n", .{note_line});
        }
    }
}

/// Asserts on `db` that `source_text` mounted at `app_fid` emits `spec.expected_code` (and optional substring).
fn assertCompileFailCaseOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    rel_path: []const u8,
    spec: CompileFailCase,
) !void {
    try mountUserSourceIntoDb(db, vfs_map, app_fid, rel_path, spec.source);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectSingleFileDiagnostics(db, app_fid, &sink);
    const has_match_already = if (spec.expected_note_or_msg_substr) |want_sub|
        sinkHasCodeWithSubstr(&sink, spec.expected_code, want_sub)
    else
        sinkHasCode(&sink, spec.expected_code);
    if (!has_match_already) {
        try db.setExplicitLintTargetFiles(&.{app_fid});
        const proj_sink = try db.projectFileDiagnostics(app_fid);
        for (proj_sink.diagnostics.items) |proj_diag| {
            _ = try sink.emit(proj_diag);
        }
    }

    if (!sinkHasCode(&sink, spec.expected_code)) {
        std.debug.print("[{s}] expected {s}, observed:\n", .{ spec.label, @tagName(spec.expected_code) });
        dumpDiagnostics(spec.label, &sink);
    }
    try std.testing.expect(sinkHasCode(&sink, spec.expected_code));

    if (spec.expected_note_or_msg_substr) |want_sub| {
        if (!sinkHasCodeWithSubstr(&sink, spec.expected_code, want_sub)) {
            std.debug.print(
                "[{s}] expected substring `{s}` on {s}, observed:\n",
                .{ spec.label, want_sub, @tagName(spec.expected_code) },
            );
            dumpDiagnostics(spec.label, &sink);
        }
        try std.testing.expect(sinkHasCodeWithSubstr(&sink, spec.expected_code, want_sub));
    }
}

/// Asserts on `db` that `source_text` mounted at `app_fid` has `0` errors and `0` warnings.
fn assertZeroErrorsAndZeroWarningsOnDb(
    allocator: std.mem.Allocator,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    rel_path: []const u8,
    label: []const u8,
    source_text: []const u8,
) !void {
    try mountUserSourceIntoDb(db, vfs_map, app_fid, rel_path, source_text);
    try db.setExplicitLintTargetFiles(&.{app_fid});

    const proj_sink = try db.projectFileDiagnostics(app_fid);
    if (proj_sink.countDiagnostics() != 0) {
        dumpDiagnostics(label, proj_sink);
    }
    try std.testing.expectEqual(@as(u32, 0), proj_sink.error_count);
    try std.testing.expectEqual(@as(usize, 0), proj_sink.countDiagnostics());

    var full_sink = DiagnosticSink.init(allocator);
    defer full_sink.deinit();
    try collectReachableAndActiveDiagnostics(allocator, db, app_fid, &.{}, &full_sink);
    if (full_sink.diagnostics.items.len != 0) {
        dumpDiagnostics(label, &full_sink);
    }
    try std.testing.expectEqual(@as(usize, 0), full_sink.diagnostics.items.len);
}

/// Creates a fresh isolated `.zig-cache/phase114g_tmp_<label>_<seq>` directory on disk.
fn createIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase114g_tmp_{s}_{d}",
        .{ label, next_tmp_seq.fetchAdd(1, .monotonic) },
    );
    errdefer allocator.free(dir_path);
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    try std.Io.Dir.cwd().createDirPath(io, dir_path);
    return dir_path;
}

/// Deletes `dir_path` recursively and frees its heap-allocated path slice.
fn cleanupIsolatedTmpDir(allocator: std.mem.Allocator, io: std.Io, dir_path: []u8) void {
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    allocator.free(dir_path);
}

/// Populates an isolated `Environ.Map` rooted under `<scratch_dir>/home` so runs never touch host `$HOME`.
fn initIsolatedEnvMap(
    allocator: std.mem.Allocator,
    io: std.Io,
    scratch_dir: []const u8,
) !std.process.Environ.Map {
    const home_dir = try std.fmt.allocPrint(allocator, "{s}/home", .{scratch_dir});
    defer allocator.free(home_dir);
    try std.Io.Dir.cwd().createDirPath(io, home_dir);

    var env_map = std.process.Environ.Map.init(allocator);
    errdefer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);
    try env_map.put("HOME", home_dir);
    try env_map.put("USERPROFILE", home_dir);
    try env_map.put("LOCALAPPDATA", home_dir);
    try env_map.put("APPDATA", home_dir);
    try env_map.put("XDG_CACHE_HOME", home_dir);
    try env_map.put("TMPDIR", home_dir);
    try env_map.put("TEMP", home_dir);
    try env_map.put("TMP", home_dir);
    if (builtin.os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
        try env_map.put("PATHEXT", ".COM;.EXE;.BAT;.CMD");
    }
    return env_map;
}

/// Verifies an already-mounted `app_fid` on `db` across all 6 backend/optimization combinations (`--dev` & `--release`).
fn runSixCombinationDifferentialCheckOnDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    app_fid: FileId,
    extra_files: []const FileId,
    label: []const u8,
) !void {
    // [1] 4-tier oracle (`Pre-Opt MirVm`, `Post-Opt MirVm`, `--ofmt=c --dev`, and `LLVM --release`):
    try db.setExplicitLintTargetFiles(&.{});
    var opt_sink = DiagnosticSink.init(allocator);
    defer opt_sink.deinit();
    var report = corex.runFourTierDiffOracleOnDb(allocator, db, app_fid, .{
        .io = io,
        .vfs_source_map = vfs_map,
        .extra_file_ids = extra_files,
        .comptime_step_limit = 500_000,
        .diagnostic_sink = &opt_sink,
    }) catch |oracle_err| {
        if (opt_sink.diagnostics.items.len > 0) dumpDiagnostics(label, &opt_sink);
        return oracle_err;
    };
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("[{s}] 4-tier divergence:\n{s}\n", .{ label, report.rendered_diff_table });
    }
    if (report.outcomes[0].has_trapped) {
        std.debug.print("[{s}] Tier-1 trap stderr:\n{s}\n", .{ label, report.outcomes[0].stderr_bytes });
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 0), report.outcomes[0].exit_code);
    try std.testing.expectEqual(@as(i64, 0), report.outcomes[0].return_scalar_i64);

    // [2] Compile and execute remaining 2 native modes (`--ofmt=c --release` and `LLVM --dev` `.debug_o0`):
    const tmp_dir = try createIsolatedTmpDir(allocator, io, label);
    defer cleanupIsolatedTmpDir(allocator, io, tmp_dir);
    var env_map = try initIsolatedEnvMap(allocator, io, tmp_dir);
    defer env_map.deinit();

    const exe_ext = if (builtin.os.tag == .windows) ".exe" else "";
    const c99_rel_exe = try std.fmt.allocPrint(allocator, "{s}/c99_rel{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(c99_rel_exe);
    const llvm_dev_exe = try std.fmt.allocPrint(allocator, "{s}/llvm_dev{s}", .{ tmp_dir, exe_ext });
    defer allocator.free(llvm_dev_exe);

    var native_sink = DiagnosticSink.init(allocator);
    defer native_sink.deinit();

    var c99_rel_art = db.compileModuleArtifact(
        app_fid,
        .{
            .tier_a_c99 = .{
                .target = TargetSpec.host(),
                .is_release_mode = true,
                .has_line_directives = false,
            },
        },
        .{
            .artifact_kind = .executable,
            .output_path = c99_rel_exe,
            .extra_file_ids = extra_files,
            .io = io,
            .diagnostic_sink = &native_sink,
        },
    ) catch |compile_err| {
        dumpDiagnostics(label, &native_sink);
        return compile_err;
    };
    defer c99_rel_art.deinit(allocator);

    var llvm_dev_art = db.compileModuleArtifact(
        app_fid,
        .{
            .tier_b_llvm = .{
                .target = TargetSpec.host(),
                .opt_level = .debug_o0,
                .is_release_mode = false,
            },
        },
        .{
            .artifact_kind = .executable,
            .output_path = llvm_dev_exe,
            .extra_file_ids = extra_files,
            .io = io,
            .diagnostic_sink = &native_sink,
        },
    ) catch |compile_err| {
        dumpDiagnostics(label, &native_sink);
        return compile_err;
    };
    defer llvm_dev_art.deinit(allocator);

    for ([_][]const u8{ c99_rel_exe, llvm_dev_exe }) |bin_path| {
        const run_res = try std.process.run(allocator, io, .{
            .argv = &.{bin_path},
            .environ_map = &env_map,
        });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        if (run_res.term != .exited or run_res.term.exited != 0) {
            std.debug.print(
                "[{s}] native bin `{s}` failed: term={any}\nstdout:\n{s}\nstderr:\n{s}\n",
                .{ label, bin_path, run_res.term, run_res.stdout, run_res.stderr },
            );
        }
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(@as(u8, 0), run_res.term.exited);
    }
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_phase114g_scoped_with_and_for_own_four_tier_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    try db.setInternalCore(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const core_files = try mountCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);

    const source =
        \\/# Scoped `with` Context Managers & `SW-050` `for … in own[?]` 4-Backend Verification
        \\/#
        \\/# Verifies reverse-LIFO finalization order across normal exit, `break`, `continue`,
        \\/# early `return`, `?` partial-acquisition unwind, and `for … in own` / `for … in own?`.
        \\
        \\use core/mem.UnsafeCell;
        \\use core/panic.panic;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Error variants exercised by fallible `with` guard acquisition and `for … in own?`.
        \\@derive(Copy, Equatable, Debug)
        \\enum GuardError {
        \\    /| Triggered when guard acquisition fails mid-`with` header.
        \\    AcquireFailed,
        \\    /| Triggered mid-stream by `FallibleLinearIter.next`.
        \\    IterBoom,
        \\}
        \\
        \\/| `@linear` scoped guard recording its `tag_id` in base-10 order on `close_scoped`.
        \\@linear
        \\struct ScopedTraceGuard {
        \\    /| Decimal digit (`1..=9`) appended onto `log_cell` upon finalization.
        \\    tag_id: u64,
        \\    /| Shared interior-mutable trace accumulator (`trace = trace * 10 + tag_id`).
        \\    log_cell: *mut u64,
        \\    /| Mutation counter incremented inside `with mut beta := …` bodies.
        \\    touches: u64,
        \\}
        \\
        \\/| `@linear` guard finalized via inherent `close(own self)` inside `with`.
        \\@linear
        \\struct InherentCloseGuard {
        \\    /| Decimal digit (`1..=9`) appended onto `log_cell` upon `close`.
        \\    tag_id: u64,
        \\    /| Shared interior-mutable trace accumulator.
        \\    log_cell: *mut u64,
        \\}
        \\
        \\/| Anonymous `AutoDrop` guard participating in multi-clause `with` reverse-LIFO order.
        \\struct AnonDropGuard {
        \\    /| Decimal digit (`1..=9`) appended onto `log_cell` upon `AutoDrop.drop`.
        \\    tag_id: u64,
        \\    /| Shared interior-mutable trace accumulator.
        \\    log_cell: *mut u64,
        \\}
        \\
        \\/| File-local `AutoDrop` guard with a private inherent `fn close_scoped(own self)` (`[B-T1-5]`).
        \\struct LocalAutoWithPrivClose {
        \\    /| Shared interior-mutable trace accumulator.
        \\    log_cell: *mut u64,
        \\}
        \\
        \\/| Submodule exposing an `AutoDrop` guard whose inherent `close_scoped` is module-private (`[B-T1-5]`).
        \\mod priv_close_mod {
        \\    /| Non-`Scoped` `AutoDrop` guard carrying a private inherent `close_scoped`.
        \\    pub(super) struct ModAutoWithPrivClose {
        \\        /| Shared interior-mutable trace accumulator.
        \\        pub(super) log_cell: *mut u64,
        \\    }
        \\
        \\    impl ModAutoWithPrivClose {
        \\        /| Private inherent method that `with` MUST NOT dispatch over `AutoDrop.drop`.
        \\        fn close_scoped(own self) {
        \\            let ModAutoWithPrivClose { log_cell } = self;
        \\            unsafe {
        \\                log_cell.write(999_u64);
        \\            }
        \\        }
        \\    }
        \\
        \\    impl AutoDrop for ModAutoWithPrivClose {
        \\        /| Appends `4` onto `self.log_cell` on `with` exit.
        \\        pub fn drop(&mut self) {
        \\            unsafe {
        \\                let prev: u64 = self.log_cell.read();
        \\                self.log_cell.write(prev *% 10_u64 +% 4_u64);
        \\            }
        \\        }
        \\    }
        \\}
        \\
        \\/| Infallible `@linear` iterator finalized automatically by `for item in own iter` (`SW-050`).
        \\@linear
        \\struct InfallibleLinearIter {
        \\    /| Next item cursor (`0..limit`).
        \\    cursor: u32,
        \\    /| Exclusive upper bound.
        \\    limit: u32,
        \\    /| Close-event counter incremented in `close_scoped`.
        \\    close_log: *mut u32,
        \\}
        \\
        \\/| Fallible `@linear` iterator finalized automatically by `for item in own? iter` (`SW-050`).
        \\@linear
        \\struct FallibleLinearIter {
        \\    /| Next item cursor (`0..limit`).
        \\    cursor: u32,
        \\    /| Exclusive upper bound.
        \\    limit: u32,
        \\    /| Step index at which `next` returns `.Err(.IterBoom)` (`u32.MAX` = never fail).
        \\    fail_at: u32,
        \\    /| Close-event counter incremented in `close_scoped`.
        \\    close_log: *mut u32,
        \\}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Traps via `core/panic.panic` when `cond` is `false` across all 4 backends.
        \\fn check(cond: bool, /) {
        \\    if not cond {
        \\        panic("scoped with / for own parity check failed");
        \\    }
        \\}
        \\
        \\impl ScopedTraceGuard {
        \\    /| Creates a `@linear` guard bound to `log_cell`.
        \\    fn new(tag_id: u64, log_cell: *mut u64, /): ScopedTraceGuard => ScopedTraceGuard {
        \\        tag_id,
        \\        log_cell,
        \\        touches: 0_u64,
        \\    };
        \\
        \\    /| Records a body mutation on a `with mut` guard binding.
        \\    fn bump(&mut self, delta: u64, /) {
        \\        self.touches +%= delta;
        \\    }
        \\}
        \\
        \\impl Scoped for ScopedTraceGuard {
        \\    /| Appends `self.tag_id + self.touches` in reverse-LIFO order at `with` scope exit.
        \\    pub fn close_scoped(own self) {
        \\        let ScopedTraceGuard { tag_id, log_cell, touches } = self;
        \\        unsafe {
        \\            let prev: u64 = log_cell.read();
        \\            log_cell.write(prev *% 10_u64 +% tag_id +% touches);
        \\        }
        \\    }
        \\}
        \\
        \\impl InherentCloseGuard {
        \\    /| Creates an inherent-`close` `@linear` guard bound to `log_cell`.
        \\    fn new(tag_id: u64, log_cell: *mut u64, /): InherentCloseGuard => InherentCloseGuard {
        \\        tag_id,
        \\        log_cell,
        \\    };
        \\
        \\    /| Appends `self.tag_id` in reverse-LIFO order at `with` scope exit.
        \\    fn close(own self) {
        \\        let InherentCloseGuard { tag_id, log_cell } = self;
        \\        unsafe {
        \\            let prev: u64 = log_cell.read();
        \\            log_cell.write(prev *% 10_u64 +% tag_id);
        \\        }
        \\    }
        \\}
        \\
        \\impl AnonDropGuard {
        \\    /| Creates an anonymous RAII guard bound to `log_cell`.
        \\    fn new(tag_id: u64, log_cell: *mut u64, /): AnonDropGuard => AnonDropGuard {
        \\        tag_id,
        \\        log_cell,
        \\    };
        \\}
        \\
        \\impl AutoDrop for AnonDropGuard {
        \\    /| Appends `self.tag_id` when the anonymous `with` guard drops.
        \\    pub fn drop(&mut self) {
        \\        unsafe {
        \\            let prev: u64 = self.log_cell.read();
        \\            self.log_cell.write(prev *% 10_u64 +% self.tag_id);
        \\        }
        \\    }
        \\}
        \\
        \\impl LocalAutoWithPrivClose {
        \\    /| Private inherent `close_scoped` that `with` MUST NOT invoke when `Scoped` is unimplemented (`[B-T1-5]`).
        \\    fn close_scoped(own self) {
        \\        let LocalAutoWithPrivClose { log_cell } = self;
        \\        unsafe {
        \\            log_cell.write(888_u64);
        \\        }
        \\    }
        \\}
        \\
        \\impl AutoDrop for LocalAutoWithPrivClose {
        \\    /| Appends `7` onto `self.log_cell` on `with` exit (`[B-T1-5]`).
        \\    pub fn drop(&mut self) {
        \\        unsafe {
        \\            let prev: u64 = self.log_cell.read();
        \\            self.log_cell.write(prev *% 10_u64 +% 7_u64);
        \\        }
        \\    }
        \\}
        \\
        \\/| Generic `[T: Scoped]` resource consumer finalized via `with r := own res` (`[B-T1-5]`).
        \\fn run_generic_scoped_guard[T: Scoped](res: own T, /) {
        \\    with active_res := own res {
        \\        _ = &active_res;
        \\    }
        \\}
        \\
        \\/| Fallibly acquires a `ScopedTraceGuard`, returning `.Err(.AcquireFailed)` when `should_fail` holds.
        \\fn acquire_guard(
        \\    tag_id: u64,
        \\    log_cell: *mut u64,
        \\    should_fail: bool,
        \\    /,
        \\): ScopedTraceGuard!GuardError {
        \\    if should_fail {
        \\        return .Err(.AcquireFailed);
        \\    }
        \\    return .Ok(ScopedTraceGuard.new(tag_id, log_cell));
        \\}
        \\
        \\/| Exercises early `return` from inside a multi-guard `with` block.
        \\fn run_early_return_with(log_cell: *mut u64, /): u64 {
        \\    with first_g := ScopedTraceGuard.new(4_u64, log_cell),
        \\        second_g := ScopedTraceGuard.new(5_u64, log_cell)
        \\    {
        \\        return first_g.tag_id +% second_g.tag_id;
        \\    }
        \\}
        \\
        \\/| Exercises `?` unwind when guard #2 fails after guard #1 succeeded (guard #1 closes once, #2 zero).
        \\fn run_partial_acquire_unwind(log_cell: *mut u64, /): u64!GuardError {
        \\    with first_ok := acquire_guard(7_u64, log_cell, false)?,
        \\        second_fail := acquire_guard(8_u64, log_cell, true)?
        \\    {
        \\        return .Ok(first_ok.tag_id +% second_fail.tag_id);
        \\    }
        \\}
        \\
        \\impl InfallibleLinearIter {
        \\    /| Constructs an infallible `@linear` iterator over `0..limit`.
        \\    fn new(limit: u32, close_log: *mut u32, /): InfallibleLinearIter => InfallibleLinearIter {
        \\        cursor: 0_u32,
        \\        limit,
        \\        close_log,
        \\    };
        \\
        \\    /| Yields the next element in `0..self.limit`, or `.None` when exhausted.
        \\    fn next(&mut self): u32? {
        \\        if self.cursor >= self.limit {
        \\            return .None;
        \\        }
        \\        let cur: u32 = self.cursor;
        \\        self.cursor +%= 1_u32;
        \\        return .Some(cur + 1_u32);
        \\    }
        \\}
        \\
        \\impl Scoped for InfallibleLinearIter {
        \\    /| Increments `*close_log` by `1` when `for … in own` exits.
        \\    pub fn close_scoped(own self) {
        \\        let InfallibleLinearIter { close_log, .. } = self;
        \\        unsafe {
        \\            close_log.write(close_log.read() +% 1_u32);
        \\        }
        \\    }
        \\}
        \\
        \\impl FallibleLinearIter {
        \\    /| Constructs a fallible `@linear` iterator failing when `cursor == fail_at`.
        \\    fn new(
        \\        limit: u32,
        \\        fail_at: u32,
        \\        close_log: *mut u32,
        \\        /,
        \\    ): FallibleLinearIter => FallibleLinearIter {
        \\        cursor: 0_u32,
        \\        limit,
        \\        fail_at,
        \\        close_log,
        \\    };
        \\
        \\    /| Yields `.Ok(.Some(v))`, `.Ok(.None)`, or `.Err(.IterBoom)`.
        \\    fn next(&mut self): u32?!GuardError {
        \\        if self.cursor == self.fail_at {
        \\            return .Err(.IterBoom);
        \\        }
        \\        if self.cursor >= self.limit {
        \\            return .Ok(.None);
        \\        }
        \\        let cur: u32 = self.cursor;
        \\        self.cursor +%= 1_u32;
        \\        return .Ok(.Some(cur + 10_u32));
        \\    }
        \\
        \\    /| Increments `*close_log` by `10` via inherent `close` when `for … in own?` exits on any edge.
        \\    fn close(own self) {
        \\        let FallibleLinearIter { close_log, .. } = self;
        \\        unsafe {
        \\            close_log.write(close_log.read() +% 10_u32);
        \\        }
        \\    }
        \\}
        \\
        \\/| Exercises `for item in own?` across normal exhaustion, `break`, and `?` error propagation.
        \\fn run_fallible_for_own(
        \\    limit: u32,
        \\    fail_at: u32,
        \\    stop_at: u32,
        \\    close_log: *mut u32,
        \\    /,
        \\): u32!GuardError {
        \\    var total = 0_u32;
        \\    for item in own? FallibleLinearIter.new(limit, fail_at, close_log) {
        \\        total +%= item;
        \\        if item == stop_at {
        \\            break;
        \\        }
        \\    }
        \\    return .Ok(total);
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\pub fn main(): i32 {
        \\    let trace_cell = UnsafeCell.new(0_u64);
        \\    let log_ptr: *mut u64 = trace_cell.get();
        \\
        \\    // [1] Multi-guard `with`: named `alpha`, mutable `mut beta`, and anonymous `ScopedTraceGuard`:
        \\    with alpha := ScopedTraceGuard.new(1_u64, log_ptr),
        \\        mut beta := ScopedTraceGuard.new(2_u64, log_ptr),
        \\        ScopedTraceGuard.new(6_u64, log_ptr)
        \\    {
        \\        check(alpha.tag_id == 1_u64);
        \\        beta.bump(1_u64);
        \\    }
        \\    // Reverse-LIFO closes `Anon(6)` -> `beta(2 + 1 = 3)` -> `alpha(1)` => `631`:
        \\    check(unsafe { log_ptr.read() } == 631_u64);
        \\
        \\    // Inherent `close(own self)` + anonymous `AutoDrop` multi-guard reverse-LIFO checks:
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    with g_one := InherentCloseGuard.new(3_u64, log_ptr),
        \\        InherentCloseGuard.new(8_u64, log_ptr)
        \\    {
        \\        check(g_one.tag_id == 3_u64);
        \\    }
        \\    check(unsafe { log_ptr.read() } == 83_u64);
        \\
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    with AnonDropGuard.new(4_u64, log_ptr),
        \\        AnonDropGuard.new(9_u64, log_ptr)
        \\    {
        \\        check(unsafe { log_ptr.read() } == 0_u64);
        \\    }
        \\    check(unsafe { log_ptr.read() } == 94_u64);
        \\
        \\    // Mixed named `Scoped` + named `AutoDrop` + named `Scoped` reverse-LIFO order (`3` -> `2` -> `1` => `321`):
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    with sc_first := ScopedTraceGuard.new(1_u64, log_ptr),
        \\        ad_mid := AnonDropGuard.new(2_u64, log_ptr),
        \\        sc_last := ScopedTraceGuard.new(3_u64, log_ptr)
        \\    {
        \\        check(sc_first.tag_id == 1_u64 and ad_mid.tag_id == 2_u64 and sc_last.tag_id == 3_u64);
        \\    }
        \\    check(unsafe { log_ptr.read() } == 321_u64);
        \\
        \\    // [2] Loop `continue` and `break` inside `with`:
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    var step = 0_u64;
        \\    while step < 3_u64 {
        \\        step +%= 1_u64;
        \\        with outer_g := ScopedTraceGuard.new(1_u64, log_ptr),
        \\            inner_g := ScopedTraceGuard.new(2_u64, log_ptr)
        \\        {
        \\            check(outer_g.tag_id < inner_g.tag_id);
        \\            if step == 1_u64 {
        \\                continue;
        \\            }
        \\            if step == 2_u64 {
        \\                break;
        \\            }
        \\        }
        \\    }
        \\    // Both `continue` (iter 1) and `break` (iter 2) close `2` then `1` => `2121`:
        \\    check(unsafe { log_ptr.read() } == 2_121_u64);
        \\
        \\    // [3] Early `return` + `?` partial-acquisition unwind:
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    let early_sum: u64 = run_early_return_with(log_ptr);
        \\    check(early_sum == 9_u64);
        \\    check(unsafe { log_ptr.read() } == 54_u64);
        \\
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    let unwind_res = run_partial_acquire_unwind(log_ptr);
        \\    check(unwind_res is .Err(.AcquireFailed));
        \\    // Guard #1 (`7`) closed exactly once; guard #2 (`8`) failed and never closed:
        \\    check(unsafe { log_ptr.read() } == 7_u64);
        \\
        \\    // [4] `SW-050` `for item in own iter` normal exhaustion & `break`:
        \\    let close_cell = UnsafeCell.new(0_u32);
        \\    let close_ptr: *mut u32 = close_cell.get();
        \\    var sum_inf = 0_u32;
        \\    for item in own InfallibleLinearIter.new(4_u32, close_ptr) {
        \\        sum_inf +%= item;
        \\    }
        \\    check(sum_inf == 10_u32);
        \\    check(unsafe { close_ptr.read() } == 1_u32);
        \\
        \\    for item in own InfallibleLinearIter.new(5_u32, close_ptr) {
        \\        sum_inf +%= item;
        \\        if item == 2_u32 {
        \\            break;
        \\        }
        \\    }
        \\    check(sum_inf == 13_u32);
        \\    check(unsafe { close_ptr.read() } == 2_u32);
        \\
        \\    // [5] `SW-050` `for item in own? iter` normal exhaustion, `break`, and `?` propagation:
        \\    let ok_all = run_fallible_for_own(3_u32, 99_u32, 99_u32, close_ptr);
        \\    check(ok_all == .Ok(33_u32));
        \\    check(unsafe { close_ptr.read() } == 12_u32);
        \\
        \\    let ok_break = run_fallible_for_own(4_u32, 99_u32, 11_u32, close_ptr);
        \\    check(ok_break == .Ok(21_u32));
        \\    check(unsafe { close_ptr.read() } == 22_u32);
        \\
        \\    let err_mid = run_fallible_for_own(4_u32, 2_u32, 99_u32, close_ptr);
        \\    check(err_mid == .Err(.IterBoom));
        \\    check(unsafe { close_ptr.read() } == 32_u32);
        \\
        \\    // [6] `[B-T1-5]` Non-`Scoped` `AutoDrop` structs with private inherent `close_scoped` run `AutoDrop.drop`,
        \\    //     plus generic `fn[T: Scoped]` `with r := own x {}`:
        \\    unsafe {
        \\        log_ptr.write(0_u64);
        \\    }
        \\    with mod_auto := (priv_close_mod.ModAutoWithPrivClose { log_cell: log_ptr }),
        \\        loc_auto := (LocalAutoWithPrivClose { log_cell: log_ptr })
        \\    {
        \\        _ = &mod_auto;
        \\        _ = &loc_auto;
        \\    }
        \\    check(unsafe { log_ptr.read() } == 74_u64);
        \\    run_generic_scoped_guard(ScopedTraceGuard.new(9_u64, log_ptr));
        \\    check(unsafe { log_ptr.read() } == 749_u64);
        \\    return 0;
        \\}
    ++ "\n";

    const app_fid = FileId.fromInt(200);
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &db,
        &vfs_map,
        app_fid,
        "src/main.cx",
        "phase114g_with_for_own",
        source,
    );
    try runSixCombinationDifferentialCheckOnDb(
        allocator,
        io,
        &db,
        &vfs_map,
        app_fid,
        &core_files,
        "phase114g_with_for_own",
    );
}

test "test_phase114g_core_wishlist_reborrow_match_and_regressions_four_tier_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] 6-combination (`Pre-Opt MirVm`, `Post-Opt MirVm`, `C99 --dev/--release`, `LLVM --dev/--release`)
    //     verification on the 14-file `core/` kernel covering reborrowing, two-phase calls, 2/3-level
    //     Maranget `match`, selective `@attribute_schema` `use`, `@cfg(false)` `0` `W0401`, `SW-029`–`SW-042`,
    //     `SW-045`–`SW-048`, and session bug regressions (`spliceSubscriptCall`, `&mut [u8]` Pentagon, `@cfg(,)`):
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    try db.setInternalCore(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const core_files = try mountCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);

    // Mount privileged `SW-041` `impl[T] [T]` slice inherent seam (`.contains`, `.starts_with`, `.ends_with`, `.fill`):
    const seam_fid = FileId.fromInt(189);
    const seam_slice_methods_src =
        \\/# Privileged `impl[T] [T]` Slice Inherent Seam Probe (`SW-041`)
        \\/#
        \\/# Verifies `generic_slice_inherent_scope` dispatch directly on `[T; N]` fixed-size arrays.
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\impl[T: Equatable] [T] {
        \\    /| Returns `true` when `self` contains an element equal to `needle.*`.
        \\    @must_use
        \\    pub fn contains(&self, needle: &T, /): bool {
        \\        var i = 0_usize;
        \\        while i < self.len() {
        \\            if self.get(i) is .Some(elem_ref) and elem_ref.* == needle.* {
        \\                return true;
        \\            }
        \\            i +%= 1_usize;
        \\        }
        \\        return false;
        \\    }
        \\
        \\    /| Returns `true` when `prefix` matches the leading elements of `self`.
        \\    @must_use
        \\    pub fn starts_with(&self, prefix: &[T], /): bool {
        \\        if prefix.len() > self.len() {
        \\            return false;
        \\        }
        \\        var i = 0_usize;
        \\        while i < prefix.len() {
        \\            if self.get(i) is .Some(lhs_ref) and prefix.get(i) is .Some(rhs_ref) {
        \\                if lhs_ref.* != rhs_ref.* {
        \\                    return false;
        \\                }
        \\            }
        \\            i +%= 1_usize;
        \\        }
        \\        return true;
        \\    }
        \\
        \\    /| Returns `true` when `suffix` matches the trailing elements of `self`.
        \\    @must_use
        \\    pub fn ends_with(&self, suffix: &[T], /): bool {
        \\        if suffix.len() > self.len() {
        \\            return false;
        \\        }
        \\        let base: usize = self.len() -% suffix.len();
        \\        var i = 0_usize;
        \\        while i < suffix.len() {
        \\            if self.get(base +% i) is .Some(lhs_ref) and suffix.get(i) is .Some(rhs_ref) {
        \\                if lhs_ref.* != rhs_ref.* {
        \\                    return false;
        \\                }
        \\            }
        \\            i +%= 1_usize;
        \\        }
        \\        return true;
        \\    }
        \\}
        \\
        \\impl[T: Copy] [T] {
        \\    /| Overwrites every element of `self` with `val`.
        \\    pub fn fill(&mut self, val: T, /) {
        \\        var i = 0_usize;
        \\        while i < self.len() {
        \\            _ = self.set(i, val);
        \\            i +%= 1_usize;
        \\        }
        \\    }
        \\}
    ++ "\n";
    try db.setFilePackageId(seam_fid, .std_core);
    try db.setFilePath(seam_fid, "core/slice_ext_probe.cx");
    _ = try db.setInput(seam_fid, seam_slice_methods_src, .high);
    _ = try db.parseCst(seam_fid);
    _ = try db.resolveSignatures(seam_fid);

    const schema_fid = FileId.fromInt(190);
    const schema_src =
        \\/# Custom Attribute Schemas Exported for Selective `use` Verification
        \\/#
        \\/# Exercises `use ./schema_defs.{route_meta, field_tag};` without module binding.
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Route metadata schema attached to functions.
        \\@attribute_schema(targets: [.Fn])
        \\pub struct RouteMetaAttr {
        \\    /| HTTP verb name.
        \\    pub verb: str = "GET",
        \\    /| Expected status code.
        \\    pub code: u16 = 200_u16,
        \\}
        \\
        \\/| Field tag schema attached to struct fields.
        \\@attribute_schema(targets: [.Field])
        \\pub struct FieldTag {
        \\    /| Wire slot index.
        \\    pub slot: u32 = 0_u32,
        \\}
    ++ "\n";
    try db.setFilePackageId(schema_fid, .root);
    try db.setFilePath(schema_fid, "src/schema_defs.cx");
    _ = try db.setInput(schema_fid, schema_src, .low);
    _ = try db.parseCst(schema_fid);
    _ = try db.resolveSignatures(schema_fid);

    const app_fid = FileId.fromInt(191);
    const app_src =
        \\/# Phase 11.4g Core Language, Wishlist (`SW-029`–`SW-048`) & Kernel Regressions Suite
        \\/#
        \\/# Executes identically across `Pre-Opt MirVm`, `Post-Opt MirVm`, `C99`, and `LLVM` (`--dev` & `--release`).
        \\
        \\use ./schema_defs.{FieldTag, route_meta};
        \\use core/atomic.{AtomicU32, MemoryOrder};
        \\use core/mem & .UnsafeCell;
        \\use core/panic.panic;
        \\use cx/meta.ComptimeStrBuilder;
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Pointer-sized unsigned alias selected via inline `if @cfg(…)` (`SW-029`).
        \\pub type WordSlot = if @cfg(target.ptr_width == 64) => u64 else u32;
        \\
        \\/| Inactive-branch conditional alias proving untaken branch does not trip errors (`SW-029`).
        \\pub type ActiveTag = if @cfg(false) => u16 else u32;
        \\
        \\/| Leaf tri-state enum nested inside 3-level `Result` + `Option` + tuple `match`.
        \\@derive(Copy, Equatable)
        \\enum LeafState {
        \\    /| Idle leaf variant.
        \\    Idle,
        \\    /| Active leaf variant carrying weight.
        \\    Active(u32),
        \\    /| Drained leaf variant.
        \\    Drained,
        \\}
        \\
        \\/| Mutable byte accumulator testing implicit `&mut T` reborrowing and two-phase evaluation.
        \\struct ByteAcc {
        \\    /| Running checksum.
        \\    sum: u32,
        \\    /| Appended element count.
        \\    count: u32,
        \\}
        \\
        \\/| Annotated payload exercising selective `use` of `@field_tag`.
        \\struct TaggedRecord {
        \\    /| Primary counter carrying `@field_tag`.
        \\    @field_tag(slot: 7_u32)
        \\    counter: u32,
        \\}
        \\
        \\/| `AutoDrop` element tracking drop order across `mem.drop` (`SW-042`) and `[T].set` (`SW-048`).
        \\struct TrackedElem {
        \\    /| Tag value appended to `drop_log` when `AutoDrop.drop` executes (`0` = moved/inert).
        \\    tag: u64,
        \\    /| Shared decimal trace accumulator (`log = log * 10 + tag`).
        \\    drop_log: *mut u64,
        \\}
        \\
        \\/| Composite `AutoDrop` wrapper without explicit `fn drop` (exercises `mem.drop` field-glue recursion).
        \\struct AutoWrapElem {
        \\    /| Inner `AutoDrop` payload dropped via synthesized field glue.
        \\    elem: TrackedElem,
        \\}
        \\
        \\/| Sibling `AutoDrop` struct with identical `(u64, *mut u64)` layout testing `D5`/`R6` destructor disambiguation.
        \\struct AltTrackedElem {
        \\    /| Tag value shifted by `+1` when `AltTrackedElem.drop` executes.
        \\    tag: u64,
        \\    /| Shared decimal trace accumulator (`log = log * 10 + tag + 1`).
        \\    drop_log: *mut u64,
        \\}
        \\
        \\/| Element record mutated via custom `subscript` `&mut` projection (`spliceSubscriptCall` regression).
        \\struct RegSlot {
        \\    /| Mutable payload field.
        \\    field: u32,
        \\    /| Secondary tag field.
        \\    tag: u32,
        \\}
        \\
        \\/| Backing table exposing custom `pub subscript(idx: usize, /): RegSlot`.
        \\struct RegSlotTable {
        \\    /| Fixed 4-slot storage.
        \\    entries: [RegSlot; 4],
        \\}
        \\
        \\/| Engine holding `slots: RegSlotTable` to exercise `self.slots[idx].field = val` while a local borrow is live.
        \\struct RegEngine {
        \\    /| Nested custom-subscriptable table.
        \\    slots: RegSlotTable,
        \\    /| Baseline bias.
        \\    bias: u32,
        \\}
        \\
        \\// --------------------------------------- CONSTS ----------------------------------------
        \\/| Pointer-width tag selected via inline `if @cfg(…)` (`SW-029`).
        \\pub const EXPECTED_WORD_BYTES: usize = if @cfg(target.ptr_width == 64) => 8_usize else 4_usize;
        \\
        \\/| `.rodata` string assembled via `ComptimeStrBuilder.push_utf8` & `push_ascii_repeat` (`SW-046`).
        \\const BUILT_BANNER: str = comptime build_comptime_banner();
        \\
        \\/| Trailing-comma `@cfg(…,)` constant on Windows (`0` `E0435`).
        \\@cfg(target.os == "windows",)
        \\const OS_COMMA_PROBE: u32 = 10_u32;
        \\
        \\/| Trailing-comma `@cfg(…,)` constant on non-Windows (`0` `E0435`).
        \\@cfg(target.os != "windows",)
        \\const OS_COMMA_PROBE: u32 = 10_u32;
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Traps immediately across all 4 backends if `cond` evaluates to `false`.
        \\fn check(cond: bool, msg: str = "phase114g core wishlist parity assertion failed", /) {
        \\    if not cond {
        \\        panic(msg);
        \\    }
        \\}
        \\
        \\/| Assembles UTF-8 bytes + repeated ASCII border at `comptime` (`SW-046`).
        \\comptime fn build_comptime_banner(): str {
        \\    var sb = ComptimeStrBuilder.with_capacity(32_usize);
        \\    sb.push_ascii_repeat(b'=', 3_usize);
        \\    let utf8_ok: bool = sb.push_utf8("λ-corex".as_bytes());
        \\    let bad_bytes = [0xFF_u8, 0xFE_u8];
        \\    let bad_ok: bool = sb.push_utf8(&bad_bytes);
        \\    if not utf8_ok or bad_ok {
        \\        return "FAIL";
        \\    }
        \\    sb.push_ascii_repeat(b'!', 2_usize);
        \\    return (own sb).finish();
        \\}
        \\
        \\/| Exercises `SW-045` `str` UTF-8 boundary methods inside `comptime fn` (`0` `E0325` `unsafe_op`!).
        \\comptime fn is_utf8_boundary_comptime_valid(): bool {
        \\    let sample = "Aλ─𐍈";
        \\    if sample.len() != 10_usize {
        \\        return false;
        \\    }
        \\    if not sample.is_char_boundary(0_usize) or not sample.is_char_boundary(1_usize) {
        \\        return false;
        \\    }
        \\    if sample.is_char_boundary(2_usize) or not sample.is_char_boundary(3_usize) {
        \\        return false;
        \\    }
        \\    if sample.is_char_boundary(4_usize) or sample.is_char_boundary(5_usize) {
        \\        return false;
        \\    }
        \\    if not sample.is_char_boundary(6_usize) or sample.is_char_boundary(8_usize) {
        \\        return false;
        \\    }
        \\    if not sample.is_char_boundary(10_usize) or sample.is_char_boundary(usize.MAX) {
        \\        return false;
        \\    }
        \\    if sample.floor_char_boundary(2_usize) != 1_usize or sample.ceil_char_boundary(2_usize) != 3_usize {
        \\        return false;
        \\    }
        \\    if sample.floor_char_boundary(5_usize) != 3_usize or sample.ceil_char_boundary(4_usize) != 6_usize {
        \\        return false;
        \\    }
        \\    if sample.floor_char_boundary(9_usize) != 6_usize or sample.ceil_char_boundary(7_usize) != 10_usize {
        \\        return false;
        \\    }
        \\    if sample.floor_char_boundary(usize.MAX) != 10_usize or sample.ceil_char_boundary(usize.MAX) != 10_usize {
        \\        return false;
        \\    }
        \\    if sample.get_range(1_usize, 6_usize) != .Some("λ─") {
        \\        return false;
        \\    }
        \\    if sample.get_range(2_usize, 6_usize) is .Some(_) or sample.get_range(0_usize, usize.MAX) is .Some(_) {
        \\        return false;
        \\    }
        \\    return sample.get_range(6_usize, 3_usize) is .None;
        \\}
        \\
        \\/| Private `snake_case` inline sub-module (`SW-047`).
        \\mod math_detail {
        \\    /| Internal multiplier visible to enclosing file (`pub(super)` avoids `W0406`).
        \\    pub(super) fn triple(val: u32, /): u32 => val *% 3_u32;
        \\}
        \\
        \\impl ByteAcc {
        \\    /| Returns the current element count (`&self` read during two-phase argument evaluation).
        \\    fn len(&self): u32 => self.count;
        \\
        \\    /| Appends `word` onto `self` (`&mut self` receiver).
        \\    fn write_u32(&mut self, word: u32, /) {
        \\        self.sum +%= word;
        \\        self.count +%= 1_u32;
        \\    }
        \\}
        \\
        \\/| Mutates `acc` across loop iterations without consuming caller's `&mut ByteAcc` parameter.
        \\fn feed_acc(acc: &mut ByteAcc, delta: u32, /) {
        \\    acc.write_u32(delta);
        \\}
        \\
        \\/| Writes `val` at `idx` on `&mut [u32]`.
        \\fn stamp_slice(slice_buf: &mut [u32], idx: usize, val: u32, /) {
        \\    _ = slice_buf.set(idx, val);
        \\}
        \\
        \\/| Exercises implicit `&mut T` and `&mut [T]` parameter reborrowing in loops/branches + two-phase calls.
        \\@route_meta(verb: "POST", code: 201_u16)
        \\fn run_reborrow_and_two_phase(acc: &mut ByteAcc, words: &mut [u32], /): u32 {
        \\    var idx = 0_usize;
        \\    while idx < words.len() {
        \\        acc.write_u32(acc.len() +% 10_u32);
        \\        stamp_slice(words, idx, (words.len() as% u32) +% (idx as% u32));
        \\        if (idx & 1_usize) == 0_usize {
        \\            feed_acc(acc, 3_u32);
        \\        } else {
        \\            feed_acc(acc, 5_u32);
        \\        }
        \\        idx += 1_usize;
        \\    }
        \\    return acc.sum +% (words.get_copy(0_usize) orelse 0_u32);
        \\}
        \\
        \\/| Exhaustive 2-level `Result[Option[u32], u8]` `match` (`0` `E0415`).
        \\fn classify_two_level(inp: u32?!u8, /): u32 => match inp {
        \\    .Ok(.Some(val)) => val +% 100_u32,
        \\    .Ok(.None) => 50_u32,
        \\    .Err(err_code) => err_code as u32,
        \\};
        \\
        \\/| Exhaustive 3-level `(LeafState?, bool)!u8` nested enum + tuple `match` (`0` `E0415`).
        \\fn classify_three_level(inp: (LeafState?, bool)!u8, /): u32 => match inp {
        \\    .Ok((.Some(.Idle), true)) => 1_u32,
        \\    .Ok((.Some(.Idle), false)) => 2_u32,
        \\    .Ok((.Some(.Active(weight)), true)) => 10_u32 +% weight,
        \\    .Ok((.Some(.Active(weight)), false)) => 20_u32 +% weight,
        \\    .Ok((.Some(.Drained), _)) => 30_u32,
        \\    .Ok((.None, true)) => 40_u32,
        \\    .Ok((.None, false)) => 41_u32,
        \\    .Err(code) => 100_u32 +% (code as u32),
        \\};
        \\
        \\/| Disabled `@cfg(false)` statement and disabled `@cfg(false)` block tail expression (`0` `W0401`).
        \\fn cfg_disabled_return_keeps_tail_reachable(seed: u32, /): u32 {
        \\    @cfg(false)
        \\    return 999_u32;
        \\    comptime if false {
        \\        return 888_u32;
        \\    }
        \\    return seed +% 1_u32;
        \\    @cfg(false)
        \\    return 777_u32;
        \\}
        \\
        \\/| Active `@cfg(target.ptr_width == …)` early `return` before fallback `return` (`0` `W0401`, `[B-T1-6]`).
        \\fn cfg_active_stmt_return_no_w0401(): u32 {
        \\    @cfg(target.ptr_width == 64)
        \\    return 1_u32;
        \\    return 2_u32;
        \\}
        \\
        \\/| `if @cfg(target.ptr_width == …)` single-branch `return` before fallback `return` (`0` `W0401`, `[B-T1-6]`).
        \\fn cfg_if_branch_return_no_w0401(): u32 {
        \\    if @cfg(target.ptr_width == 64) {
        \\        return 1_u32;
        \\    } else {
        \\        let _unused = 0_u32;
        \\    }
        \\    return 2_u32;
        \\}
        \\
        \\/| Mutates `32 B` (`> 16 B`) `UnsafeCell[[u64; 4]]` passed indirectly by value (`own`) via `UnsafeCell.raw_get` (`[B-T1-1]`).
        \\@noinline
        \\fn mutate_wide_cell_own_mode(cell: own UnsafeCell[[u64; 4]], delta: u64, /): u64 {
        \\    let before_words: [u64; 4] = unsafe { cell.get().cast_const().read() };
        \\    let raw_words_ptr: *mut [u64; 4] = unsafe { UnsafeCell.raw_get(&raw cell) };
        \\    unsafe {
        \\        var updated: [u64; 4] = raw_words_ptr.read();
        \\        updated[0_usize] +%= delta;
        \\        updated[3_usize] +%= delta *% 2_u64;
        \\        raw_words_ptr.write(updated);
        \\    }
        \\    let after_words: [u64; 4] = (own cell).into_inner();
        \\    return before_words[0_usize] +% after_words[0_usize] +% after_words[3_usize];
        \\}
        \\
        \\/| Exercises runtime `MemoryOrder` across `@atomic_fence` & `@atomic_rmw_{sub,and,nand,or,xor,min,max}` (`[C-HIGH-3]`).
        \\fn run_dynamic_atomic_fence_and_all_rmw_ops(selector: u32, /): u32 {
        \\    let fence_ord: MemoryOrder = match selector % 4_u32 {
        \\        0_u32 => .Acquire,
        \\        1_u32 => .Release,
        \\        2_u32 => .AcqRel,
        \\        _ => .SeqCst,
        \\    };
        \\    let rmw_ord: MemoryOrder = match selector % 5_u32 {
        \\        0_u32 => .Relaxed,
        \\        1_u32 => .Acquire,
        \\        2_u32 => .Release,
        \\        3_u32 => .AcqRel,
        \\        _ => .SeqCst,
        \\    };
        \\    let cell = UnsafeCell.new(30_u32);
        \\    let ptr: *mut u32 = cell.get();
        \\    unsafe {
        \\        @atomic_fence(fence_ord);
        \\        let p_sub: u32 = @atomic_rmw_sub(ptr, 6_u32, rmw_ord);
        \\        check(p_sub == 30_u32, "rmw_sub");
        \\        let p_and: u32 = @atomic_rmw_and(ptr, 0x1C_u32, rmw_ord);
        \\        check(p_and == 24_u32, "rmw_and");
        \\        let p_or: u32 = @atomic_rmw_or(ptr, 0x03_u32, rmw_ord);
        \\        check(p_or == 24_u32, "rmw_or");
        \\        let p_xor: u32 = @atomic_rmw_xor(ptr, 0x0F_u32, rmw_ord);
        \\        check(p_xor == 27_u32, "rmw_xor");
        \\        let p_min: u32 = @atomic_rmw_min(ptr, 12_u32, rmw_ord);
        \\        check(p_min == 20_u32, "rmw_min");
        \\        let p_max: u32 = @atomic_rmw_max(ptr, 19_u32, rmw_ord);
        \\        check(p_max == 12_u32, "rmw_max");
        \\        let p_nand: u32 = @atomic_rmw_nand(ptr, 0xFF_u32, rmw_ord);
        \\        check(p_nand == 19_u32, "rmw_nand");
        \\        @atomic_fence(fence_ord);
        \\        return @atomic_load(ptr.cast_const(), .SeqCst) & 0xFF_u32;
        \\    }
        \\}
        \\
        \\/| Accepts read-only `*opaque` via implicit `*T -> *opaque` and `*mut T -> *opaque` coercion (`SW-036`).
        \\fn read_first_byte_opaque(raw_ptr: *opaque, /): u8 => unsafe {
        \\    raw_ptr.cast_const[u8]().read()
        \\};
        \\
        \\/| Accepts mutable `*mut opaque` via implicit `*mut T -> *mut opaque` coercion (`SW-036`, `SW-038`).
        \\fn write_u32_opaque(raw_mut: *mut opaque, next_val: u32, /) {
        \\    unsafe {
        \\        raw_mut.cast_mut[u32]().write(next_val);
        \\    }
        \\}
        \\
        \\/| Mutates `UnsafeCell[u64]` through shared `&UnsafeCell[u64]` (`SW-037`).
        \\fn mutate_through_shared_cell(cell_ref: &UnsafeCell[u64], delta: u64, /): u64 {
        \\    let before: u64 = unsafe { cell_ref.get().cast_const().read() };
        \\    unsafe {
        \\        cell_ref.get().write(before +% delta);
        \\    }
        \\    return unsafe { cell_ref.get().cast_const().read() };
        \\}
        \\
        \\/| Exercises runtime `MemoryOrder` variables across `@atomic_load`, `@atomic_store`, `xchg`, `cmpxchg`, & `rmw` (`SW-039`).
        \\fn run_dynamic_memory_order_probe(pick_seq_cst: bool, /): u32 {
        \\    let cell = UnsafeCell.new(10_u32);
        \\    let ptr: *mut u32 = cell.get();
        \\    let load_ord: MemoryOrder = if pick_seq_cst => .SeqCst else .Acquire;
        \\    let store_ord: MemoryOrder = if pick_seq_cst => .SeqCst else .Release;
        \\    let rmw_ord: MemoryOrder = if pick_seq_cst => .SeqCst else .AcqRel;
        \\    let fail_ord: MemoryOrder = if pick_seq_cst => .Acquire else .Relaxed;
        \\
        \\    unsafe {
        \\        @atomic_store(ptr, 25_u32, store_ord);
        \\        let loaded: u32 = @atomic_load(ptr.cast_const(), load_ord);
        \\        check(loaded == 25_u32, "atom_load");
        \\        let prev_xchg: u32 = @atomic_rmw_xchg(ptr, 40_u32, rmw_ord);
        \\        check(prev_xchg == 25_u32, "atom_xchg");
        \\        let (old_ok, did_swap) = @atomic_cmpxchg(ptr, 40_u32, 55_u32, rmw_ord, fail_ord, false);
        \\        check(did_swap and old_ok == 40_u32, "atom_cmpxchg_ok");
        \\        let (old_fail, did_fail_swap) = @atomic_cmpxchg(ptr, 999_u32, 0_u32, rmw_ord, fail_ord, false);
        \\        check(not did_fail_swap and old_fail == 55_u32, "atom_cmpxchg_fail");
        \\        let prev_add: u32 = @atomic_rmw_add(ptr, 5_u32, rmw_ord);
        \\        check(prev_add == 55_u32, "atom_rmw_add");
        \\    }
        \\    let atom_cell = AtomicU32.new(0_u32);
        \\    atom_cell.store(unsafe { @atomic_load(ptr.cast_const(), load_ord) }, order: store_ord);
        \\    check(atom_cell.swap(58_u32, order: rmw_ord) == 60_u32, "atom_cell_swap");
        \\    check(atom_cell.compare_exchange(58_u32, 59_u32, success: rmw_ord, failure: fail_ord) == .Ok(58_u32), "atom_cell_cas");
        \\    check(atom_cell.fetch_add(1_u32, order: rmw_ord) == 59_u32, "atom_cell_fadd");
        \\    return atom_cell.load(order: load_ord);
        \\}
        \\
        \\impl TrackedElem {
        \\    /| Creates an active `TrackedElem` writing `tag` to `drop_log` on drop.
        \\    fn new(tag: u64, drop_log: *mut u64, /): TrackedElem => TrackedElem {
        \\        tag,
        \\        drop_log,
        \\    };
        \\}
        \\
        \\impl AutoDrop for TrackedElem {
        \\    /| Appends `self.tag` onto `*self.drop_log` when dropped.
        \\    pub fn drop(&mut self) {
        \\        if self.tag != 0_u64 and not self.drop_log.is_null() {
        \\            unsafe {
        \\                let prev: u64 = self.drop_log.read();
        \\                self.drop_log.write(prev *% 10_u64 +% self.tag);
        \\            }
        \\            self.tag = 0_u64;
        \\        }
        \\    }
        \\}
        \\
        \\impl AutoDrop for AltTrackedElem {
        \\    /| Appends `self.tag + 1` onto `*self.drop_log` to distinguish from `TrackedElem.drop`.
        \\    pub fn drop(&mut self) {
        \\        if self.tag != 0_u64 and not self.drop_log.is_null() {
        \\            unsafe {
        \\                let prev: u64 = self.drop_log.read();
        \\                self.drop_log.write(prev *% 10_u64 +% self.tag +% 1_u64);
        \\            }
        \\            self.tag = 0_u64;
        \\        }
        \\    }
        \\}
        \\
        \\/| Exercises `SW-042` `mem.drop(own val)` firing BEFORE scope-exit `defer` cleanup.
        \\fn verify_early_mem_drop(log_ptr: *mut u64, /) {
        \\    defer {
        \\        unsafe {
        \\            log_ptr.write(log_ptr.read() *% 10_u64 +% 9_u64);
        \\        }
        \\    }
        \\    let early_item = TrackedElem.new(4_u64, log_ptr);
        \\    mem.drop(own early_item);
        \\    let wrapped_item = AutoWrapElem { elem: TrackedElem.new(6_u64, log_ptr) };
        \\    mem.drop(own wrapped_item);
        \\    let sibling_item = AltTrackedElem { tag: 4_u64, drop_log: log_ptr };
        \\    mem.drop(own sibling_item);
        \\    mem.drop(77_u64);
        \\}
        \\
        \\impl RegSlotTable {
        \\    /| Custom `subscript` spliced inline by `MirLowerer.spliceSubscriptCall`.
        \\    subscript(idx: usize, /): RegSlot {
        \\        & => self.entries[idx % 4_usize],
        \\        &mut => &mut self.entries[idx % 4_usize],
        \\    }
        \\}
        \\
        \\impl RegEngine {
        \\    /| Mutates `self.slots[idx].field = val` while `live_local_borrow` remains live (`0` `V4UnbalancedGhostStack`!).
        \\    fn update_slot_with_live_borrow(&mut self, idx: usize, val: u32, anchor: &[u32], /): u32 {
        \\        let live_local_borrow: &[u32] = anchor;
        \\        let anchor_word: u32 = live_local_borrow.get_copy(0_usize) orelse 0_u32;
        \\        self.slots[idx].field = val +% anchor_word;
        \\        self.slots[idx].tag = (live_local_borrow.get_copy(0_usize) orelse 0_u32) +% 1_u32;
        \\        return self.slots[idx].field +% self.slots[idx].tag +% (live_local_borrow.get_copy(0_usize) orelse 0_u32);
        \\    }
        \\}
        \\
        \\/| Pointee-reborrowing helper taking `&mut [u8]` inside a `Pentagon`-bounded loop.
        \\fn observe_first_byte(buf: &mut [u8], /): u8 => buf.get_copy(0_usize) orelse 0_u8;
        \\
        \\/| Loops `i < buf.len()`, pointee-reborrowing `buf` AND indexing `buf[i]` (`0` `E0302`, `0` `W0314`).
        \\fn fill_loop_preserving_pentagon_bounds(buf: &mut [u8], seed: u8, /): u8 {
        \\    var i = 0_usize;
        \\    var acc = 0_u8;
        \\    while i < buf.len() {
        \\        let head: u8 = observe_first_byte(buf);
        \\        buf[i] = seed +% (i as% u8) +% (head & 1_u8);
        \\        acc +%= buf[i];
        \\        i += 1_usize;
        \\    }
        \\    return acc;
        \\}
        \\
        \\// ------------------------------------- PUBLIC API --------------------------------------
        \\/| Public `PascalCase` inline sub-module (`SW-047`).
        \\pub mod CodecBox {
        \\    /| Nominal value type carrying an inherent method for `Mod.CONST.method()` verification.
        \\    @derive(Copy, Equatable)
        \\    pub struct ScaleFactor {
        \\        /| Base multiplier.
        \\        pub mult: u32,
        \\    }
        \\
        \\    impl ScaleFactor {
        \\        /| Multiplies `input` by `self.mult`.
        \\        pub fn apply(self, input: u32, /): u32 => input *% self.mult;
        \\    }
        \\
        \\    @compile_assert(@size_of[ScaleFactor]() == 4_usize, "ScaleFactor must stay 4 bytes");
        \\
        \\    /| Applies `ScaleFactor`.
        \\    pub fn encode_val(raw: u32, /): u32 => (ScaleFactor { mult: 2_u32 }).apply(raw);
        \\}
        \\
        \\/| Public `SCREAMING_SNAKE_CASE` constant namespace inline sub-module (`SW-047`).
        \\pub mod PRESETS {
        \\    /| Exported `const_ns` constant exercising `classifyDotReceiver` on `PRESETS.DOUBLE.apply(…)`.
        \\    pub const DOUBLE: CodecBox.ScaleFactor = CodecBox.ScaleFactor { mult: 2_u32 };
        \\
        \\    /| Nested inline sub-module (`PRESETS.EXTRA.QUAD`).
        \\    pub mod EXTRA {
        \\        /| Nested `const_ns` constant.
        \\        pub const QUAD: CodecBox.ScaleFactor = CodecBox.ScaleFactor { mult: 4_u32 };
        \\    }
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\@compile_assert(@size_of[WordSlot]() == EXPECTED_WORD_BYTES, "WordSlot size matches target ptr_width");
        \\@compile_assert(@size_of[ActiveTag]() == 4_usize, "ActiveTag must resolve to u32");
        \\@compile_assert(is_utf8_boundary_comptime_valid(), "SW-045 str boundary helpers must run in comptime");
        \\
        \\pub fn main(): i32 {
        \\    // [1] Reborrow, two-phase, nested `match`, selective `@attribute_schema`, & `@cfg(false)`:
        \\    var acc = ByteAcc { sum: 0_u32, count: 0_u32 };
        \\    var buf = [0_u32, 0_u32, 0_u32];
        \\    check(run_reborrow_and_two_phase(&mut acc, &mut buf) == 50_u32, "1a_reborrow_two_phase");
        \\    let rec = TaggedRecord { counter: 7_u32 };
        \\    check(rec.counter == 7_u32, "1b_tagged_rec");
        \\    check(classify_two_level(.Ok(.Some(9_u32))) == 109_u32, "1c_m2_some");
        \\    check(classify_two_level(.Ok(.None)) == 50_u32, "1d_m2_none");
        \\    check(classify_two_level(.Err(4_u8)) == 4_u32, "1e_m2_err");
        \\    check(classify_three_level(.Ok((.Some(.Idle), true))) == 1_u32, "1f_m3_idle");
        \\    check(classify_three_level(.Ok((.Some(.Active(6_u32)), false))) == 26_u32, "1g_m3_act");
        \\    check(classify_three_level(.Ok((.Some(.Drained), false))) == 30_u32, "1h_m3_drn");
        \\    check(classify_three_level(.Ok((.None, false))) == 41_u32, "1i_m3_none");
        \\    check(classify_three_level(.Err(8_u8)) == 108_u32, "1j_m3_err");
        \\    check(cfg_disabled_return_keeps_tail_reachable(11_u32) == 12_u32, "1k_cfg_ret");
        \\
        \\    // [2] `SW-046` & `SW-047` (`Mod.CONST.method()` `.const_ns`):
        \\    check(BUILT_BANNER == "===λ-corex!!", "2a_banner");
        \\    check(math_detail.triple(7_u32) == 21_u32, "2b_mod_fn");
        \\    check(CodecBox.encode_val(9_u32) == 18_u32, "2c_codec");
        \\    check(PRESETS.DOUBLE.apply(11_u32) == 22_u32, "2d_const_ns");
        \\    check(PRESETS.EXTRA.QUAD.apply(5_u32) == 20_u32, "2e_nested_const_ns");
        \\
        \\    // [3] `SW-030` `u8`, `char`, `[u8]`, & `str` ASCII helpers:
        \\    check(b'a'.is_ascii() and b'a'.is_ascii_alphabetic() and b'a'.is_ascii_lowercase(), "3a");
        \\    check(not (0x80_u8).is_ascii(), "3b");
        \\    check(b'9'.is_ascii_digit() and b'9'.is_ascii_alphanumeric() and b'F'.is_ascii_hexdigit(), "3c");
        \\    check(b'\t'.is_ascii_whitespace() and (0x1F_u8).is_ascii_control(), "3d");
        \\    check(b'!'.is_ascii_punctuation() and b'!'.is_ascii_graphic(), "3e");
        \\    check(b'Z'.is_ascii_uppercase() and b'Z'.to_ascii_lowercase() == b'z' and b'm'.to_ascii_uppercase() == b'M', "3f");
        \\    check('G'.is_ascii() and 'G'.is_ascii_uppercase() and 'G'.to_ascii_lowercase() == 'g', "3g");
        \\    check('q'.to_ascii_uppercase() == 'Q' and not 'λ'.is_ascii(), "3h");
        \\    check('7'.is_ascii_digit() and 'd'.is_ascii_hexdigit() and ' '.is_ascii_whitespace(), "3i");
        \\    check('#'.is_ascii_punctuation() and '#'.is_ascii_graphic() and '\n'.is_ascii_control(), "3j");
        \\    check("CoReX-2026".eq_ignore_ascii_case("corex-2026") and not "corex-a".eq_ignore_ascii_case("corex-b"), "3k");
        \\    let lhs_bytes: &[u8] = b"HeLLo_7";
        \\    check(lhs_bytes.is_ascii() and lhs_bytes.eq_ignore_ascii_case(b"hello_7"), "3_ascii_end");
        \\
        \\    // [4] `SW-032` `checked_*`, `div_ceil`, & `checked_div_ceil` across all 4 sign quadrants & 128-bit:
        \\    check((250_u8).checked_add(5_u8) == .Some(255_u8) and (250_u8).checked_add(6_u8) is .None, "4_1");
        \\    check((3_u8).checked_sub(4_u8) is .None and (20_u8).checked_mul(13_u8) is .None, "4_2");
        \\    check((120_i8).checked_add(8_i8) is .None and (-120_i8).checked_sub(9_i8) is .None, "4_3");
        \\    check((-128_i8).checked_mul(-1_i8) is .None, "4_4");
        \\    check((0_u32).div_ceil(5_u32) == 0_u32 and (7_u32).div_ceil(4_u32) == 2_u32, "4_5");
        \\    check((8_u32).div_ceil(4_u32) == 2_u32 and u64.MAX.div_ceil(2_u64) == 9_223_372_036_854_775_808_u64, "4_6");
        \\    check((7_u32).checked_div_ceil(0_u32) is .None, "4_7");
        \\    check((7_i32).div_ceil(4_i32) == 2_i32 and (-7_i32).div_ceil(4_i32) == -1_i32, "4_8");
        \\    check((7_i32).div_ceil(-4_i32) == -1_i32 and (-7_i32).div_ceil(-4_i32) == 2_i32, "4_9");
        \\    check((7_i32).checked_div_ceil(4_i32) == .Some(2_i32), "4_10");
        \\    check((-7_i32).checked_div_ceil(4_i32) == .Some(-1_i32), "4_11");
        \\    check((7_i32).checked_div_ceil(-4_i32) == .Some(-1_i32), "4_12");
        \\    check((-7_i32).checked_div_ceil(-4_i32) == .Some(2_i32), "4_13");
        \\    check((-128_i8).checked_div_ceil(-1_i8) is .None and (-128_i8).checked_div_ceil(0_i8) is .None, "4_14");
        \\    let big_u128: u128 = (1_u128 << 100_u128) +% 3_u128;
        \\    check(big_u128.div_ceil(2_u128) == (1_u128 << 99_u128) +% 2_u128, "4_15");
        \\    check(u128.MAX.checked_add(1_u128) is .None and u128.MAX.checked_div_ceil(0_u128) is .None, "4_16");
        \\    check((-17_i128).div_ceil(5_i128) == -3_i128 and (-17_i128).div_ceil(-5_i128) == 4_i128, "4a_i128_div_ceil");
        \\    check(i128.MIN.checked_div_ceil(-1_i128) is .None, "4b_i128_min_div_ceil");
        \\
        \\    // [5] `SW-036`–`SW-039` `*opaque` FFI coercion, `.cast_mut`/`.cast_const`, `UnsafeCell`, & runtime `MemoryOrder`:
        \\    var word_slot = 0x4142_4344_u32;
        \\    let const_ptr: *u32 = &raw word_slot;
        \\    let mut_ptr: *mut u32 = &raw mut word_slot;
        \\    check(read_first_byte_opaque(const_ptr) == read_first_byte_opaque(mut_ptr), "5_1");
        \\    write_u32_opaque(mut_ptr, 91_u32);
        \\    let roundtrip_const: *u32 = mut_ptr.cast_const();
        \\    let roundtrip_mut: *mut u32 = unsafe { roundtrip_const.cast_mut() };
        \\    check(unsafe { roundtrip_mut.read() } == 91_u32, "5_2");
        \\    let shared_cell = UnsafeCell.new(100_u64);
        \\    check(mutate_through_shared_cell(&shared_cell, 25_u64) == 125_u64, "5_3");
        \\    check(mutate_through_shared_cell(&shared_cell, 50_u64) == 175_u64, "5_4");
        \\    check((own shared_cell).into_inner() == 175_u64, "5_5");
        \\    check(run_dynamic_memory_order_probe(true) == 60_u32, "5a_atomic_seqcst");
        \\    check(run_dynamic_memory_order_probe(false) == 60_u32, "5b_atomic_acqrel");
        \\
        \\    // [6] `SW-041` `[T; N]` inherent auto-slice methods (including `.contains`, `.starts_with`, `.ends_with`, `.fill`):
        \\    var nums = [10_u32, 20_u32, 30_u32, 40_u32];
        \\    check(nums.len() == 4_usize and not nums.is_empty(), "6_1");
        \\    check(nums.get_copy(1_usize) == .Some(20_u32) and nums.get_copy(9_usize) is .None, "6_2");
        \\    if nums.get(2_usize) is .Some(ref_elem) {
        \\        check(ref_elem.* == 30_u32, "6_3");
        \\    } else {
        \\        return 1;
        \\    }
        \\    if nums.get_range(1_usize, 3_usize) is .Some(sub_sl) {
        \\        check(sub_sl.len() == 2_usize and sub_sl.get_copy(0_usize) == .Some(20_u32), "6_4");
        \\    } else {
        \\        return 2;
        \\    }
        \\    let hit_val = 30_u32;
        \\    let miss_val = 99_u32;
        \\    check(nums.contains(&hit_val) and not nums.contains(&miss_val), "6_5_contains");
        \\    let pre_arr = [10_u32, 20_u32];
        \\    let suf_arr = [30_u32, 40_u32];
        \\    check(nums.starts_with(pre_arr.as_slice()) and nums.ends_with(suf_arr.as_slice()), "6_6_starts_ends");
        \\    check(nums.set(2_usize, 77_u32) and not nums.set(8_usize, 99_u32), "6a_nums_set");
        \\    nums.reverse();
        \\    check(nums.get_copy(0_usize) == .Some(40_u32) and nums.get_copy(1_usize) == .Some(77_u32), "6b_nums_reverse");
        \\    let ro_ptr: *u32 = nums.as_ptr();
        \\    let rw_ptr: *mut u32 = nums.as_mut_ptr();
        \\    check(not ro_ptr.is_null() and not rw_ptr.is_null(), "6_7_ptrs");
        \\    unsafe {
        \\        rw_ptr.write(55_u32);
        \\    }
        \\    check(nums.get_copy(0_usize) == .Some(55_u32), "6_8_ptr_write");
        \\    nums.fill(7_u32);
        \\    check(nums.get_copy(0_usize) == .Some(7_u32) and nums.get_copy(3_usize) == .Some(7_u32), "6_9_fill");
        \\    let tag_arr = [b'C', b'o', b'r', b'e', b'X'];
        \\    check(tag_arr.is_ascii() and tag_arr.eq_ignore_ascii_case(b"corex"), "6_10_tag_arr");
        \\
        \\    // [7] `SW-042` `mem.drop`, `SW-048` `[T].set` `AutoDrop`, & `SW-045` runtime `str` UTF-8 boundaries:
        \\    let drop_cell = UnsafeCell.new(0_u64);
        \\    let drop_ptr: *mut u64 = drop_cell.get();
        \\    verify_early_mem_drop(drop_ptr);
        \\    check(unsafe { drop_ptr.read() } == 4_659_u64, "7a_early_mem_drop");
        \\    unsafe {
        \\        drop_ptr.write(0_u64);
        \\    }
        \\    {
        \\        var slots = [
        \\            TrackedElem.new(1_u64, drop_ptr),
        \\            TrackedElem.new(2_u64, drop_ptr),
        \\        ];
        \\        check(slots.set(0_usize, TrackedElem.new(3_u64, drop_ptr)), "7b_set_in_bounds_ret");
        \\        check(unsafe { drop_ptr.read() } == 1_u64, "7c_set_in_bounds_old_drop");
        \\        check(not slots.set(5_usize, TrackedElem.new(7_u64, drop_ptr)), "7d_set_oob_ret");
        \\        check(unsafe { drop_ptr.read() } == 17_u64, "7e_set_oob_val_drop");
        \\    }
        \\    let final_log: u64 = unsafe { drop_ptr.read() };
        \\    check(final_log == 1_732_u64 or final_log == 1_723_u64, "7f_final_slots_drop");
        \\
        \\    let utf8_text = "Aλ─𐍈";
        \\    check(utf8_text.is_char_boundary(0_usize) and not utf8_text.is_char_boundary(2_usize), "7g_utf8_1");
        \\    check(utf8_text.is_char_boundary(6_usize) and not utf8_text.is_char_boundary(usize.MAX), "7h_utf8_2");
        \\    check(utf8_text.floor_char_boundary(8_usize) == 6_usize and utf8_text.ceil_char_boundary(8_usize) == 10_usize, "7i_utf8_3");
        \\    check(utf8_text.floor_char_boundary(usize.MAX) == 10_usize, "7j_utf8_4");
        \\    check(utf8_text.ceil_char_boundary(usize.MAX) == 10_usize, "7k_utf8_5");
        \\    check(utf8_text.get_range(6_usize, 10_usize) == .Some("𐍈"), "7l_utf8_6");
        \\    check(utf8_text.get_range(7_usize, 10_usize) is .None and utf8_text.get_range(0_usize, usize.MAX) is .None, "7m_utf8_7");
        \\
        \\    // [8] Session bug regressions (`spliceSubscriptCall`, `&mut [u8]` Pentagon loop, `@cfg(,)`):
        \\    let zero_slot = RegSlot { field: 0_u32, tag: 0_u32 };
        \\    var engine = RegEngine {
        \\        slots: RegSlotTable { entries: [zero_slot, zero_slot, zero_slot, zero_slot] },
        \\        bias: 3_u32,
        \\    };
        \\    let external_anchor = [7_u32];
        \\    check(engine.update_slot_with_live_borrow(2_usize, 20_u32, &external_anchor) == 42_u32, "8a_sub_ret");
        \\    check(engine.slots[2_usize].field == 27_u32, "8a_sub_fld");
        \\
        \\    var raw_bytes = [2_u8, 0_u8, 0_u8, 0_u8];
        \\    check(fill_loop_preserving_pentagon_bounds(&mut raw_bytes, 10_u8) == 46_u8, "8b_pentagon_loop");
        \\
        \\    let ptr_bonus: usize = if @cfg(target.ptr_width == 64,) => 8_usize else 4_usize;
        \\    check(ptr_bonus == @size_of[usize]() and OS_COMMA_PROBE == 10_u32, "8c_cfg_comma");
        \\
        \\    // [9] `[B-T1-1]`, `[B-T1-6]`, & `[C-HIGH-3]` 4-tier (`LLVM -O2` included) regressions:
        \\    let expected_cfg_ret: u32 = if @size_of[usize]() == 8_usize => 1_u32 else 2_u32;
        \\    check(cfg_active_stmt_return_no_w0401() == expected_cfg_ret, "9a_cfg_stmt_ret");
        \\    check(cfg_if_branch_return_no_w0401() == expected_cfg_ret, "9b_cfg_if_ret");
        \\    let wide_res: u64 = mutate_wide_cell_own_mode(
        \\        UnsafeCell.new([10_u64, 20_u64, 30_u64, 40_u64]),
        \\        7_u64,
        \\    );
        \\    check(wide_res == 81_u64, "9c_wide_unsafe_cell_own_mode");
        \\    var ord_sel = 0_u32;
        \\    while ord_sel < 5_u32 {
        \\        check(run_dynamic_atomic_fence_and_all_rmw_ops(ord_sel) == 0xEC_u32, "9d_dyn_rmw_nand_fence");
        \\        ord_sel += 1_u32;
        \\    }
        \\    return 0;
        \\}
    ++ "\n";

    var extra_ids: [CORE_MODULE_COUNT + 2]FileId = undefined;
    @memcpy(extra_ids[0..CORE_MODULE_COUNT], &core_files);
    extra_ids[CORE_MODULE_COUNT] = seam_fid;
    extra_ids[CORE_MODULE_COUNT + 1] = schema_fid;

    try db.setFilePackageId(app_fid, .root);
    try db.setFilePath(app_fid, "src/main.cx");
    _ = try db.setInput(app_fid, app_src, .low);
    try db.discoverAndMountReachableUseGraph(&.{ app_fid, schema_fid }, .{
        .io = null,
        .vfs_map = &vfs_map,
    });

    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &db,
        &vfs_map,
        app_fid,
        "src/main.cx",
        "phase114g_core_wishlist_and_regressions",
        app_src,
    );
    try runSixCombinationDifferentialCheckOnDb(
        allocator,
        io,
        &db,
        &vfs_map,
        app_fid,
        &extra_ids,
        "phase114g_core_wishlist_and_regressions",
    );
}

test "test_phase114g_stdlib_io_path_and_arena_four_tier_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);

    const std_bundle = try mountFocusedStdIoPathMemIntoDb(allocator, io, &db, &vfs_map, 1);

    const app_fid = FileId.fromInt(195);
    const std_app_src =
        \\/# Phase 11.4g `stdlib/cx/` `SW-049` (`Vec[u8].as_writer` & `ArenaWriter`), `Path | PathBuf` & `Arena` Regression
        \\/#
        \\/# Executes identically across `Pre-Opt MirVm`, `Post-Opt MirVm`, `C99`, and `LLVM` without `FmtArgs` bloat.
        \\
        \\use cx/col.Vec;
        \\use cx/io.{ArenaWriter, Writer};
        \\use cx/mem & .{AllocatorHandle, Arena, ArenaCheckpoint, Layout, UnsafeCell};
        \\use cx/path.{Path, PathBuf};
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Two-field element exercising cross-module `Vec[T].subscript` `&mut` compound field writes.
        \\@derive(Copy, Equatable)
        \\struct SliderOp {
        \\    /| Leading index updated via `work[idx].old_idx -%= delta`.
        \\    old_idx: u32,
        \\    /| Span length updated via `work[idx -% 1_usize].len -%= delta`.
        \\    len: u32,
        \\}
        \\
        \\/| `AutoDrop` guard created from `context.allocator` inside anonymous `with context.…` (`[A2]`).
        \\struct CtxDropGuard {
        \\    /| Decimal digit appended onto `log_ptr` when `AutoDrop.drop` fires.
        \\    tag: u64,
        \\    /| Shared interior-mutable decimal trace accumulator.
        \\    log_ptr: *mut u64,
        \\}
        \\
        \\/| Extension trait enabling `with context.allocator.into_ctx_guard(…)` anonymous `with` guards (`[A2]`).
        \\trait IntoCtxGuard {
        \\    /| Constructs a `CtxDropGuard` rooted at `context.allocator`.
        \\    fn into_ctx_guard(self, tag: u64, log_ptr: *mut u64, /): CtxDropGuard;
        \\}
        \\
        \\/| `0`-byte zero-sized `AutoDrop` guard verifying `mem.drop` & scope-exit destruction (`[C-HIGH-1]`).
        \\struct ZstGuard {}
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\impl AutoDrop for CtxDropGuard {
        \\    /| Appends `self.tag` onto `self.log_ptr` on `with` exit.
        \\    pub fn drop(&mut self) {
        \\        unsafe {
        \\            self.log_ptr.write(self.log_ptr.read() *% 10_u64 +% self.tag);
        \\        }
        \\    }
        \\}
        \\
        \\impl IntoCtxGuard for AllocatorHandle {
        \\    /| Projects `self` into a `CtxDropGuard` without consuming ambient `context`.
        \\    fn into_ctx_guard(self, tag: u64, log_ptr: *mut u64, /): CtxDropGuard => CtxDropGuard {
        \\        tag: if self.raw_tagged_ptr == usize.MAX => 0_u64 else tag,
        \\        log_ptr,
        \\    };
        \\}
        \\
        \\/| Helper constructing a `CtxDropGuard` from implicit `context.allocator` (`[A2]`).
        \\fn make_guard_via_ctx(tag: u64, log_ptr: *mut u64, /): CtxDropGuard =>
        \\    context.allocator.into_ctx_guard(tag, log_ptr);
        \\
        \\impl AutoDrop for ZstGuard {
        \\    /| Allocates an 8-byte marker in ambient `context.allocator` each time a `0 B` `ZstGuard` drops (`[C-HIGH-1]`).
        \\    pub fn drop(&mut self) {
        \\        _ = context.allocator.alloc(Layout.of[u64]()).ok();
        \\    }
        \\}
        \\/| Increments `*failures` when `cond` is `false` without `FmtArgs` or `--internal-core` imports.
        \\fn check(cond: bool, failures: &mut i32, /) {
        \\    if not cond {
        \\        failures.* +%= 1;
        \\    }
        \\}
        \\
        \\/| Regression helper for cross-`HirStore` `Vec.subscript` `&mut` compound assignment (`mir.zig` `HirStoreSlotKey`).
        \\fn slide_vec_ops_in_arena(scratch: &mut Arena, idx: usize, delta: u32, /): u32 {
        \\    var work = Vec[SliderOp].in_arena(scratch, 4_usize);
        \\    work.push(SliderOp { old_idx: 0_u32, len: 4_u32 });
        \\    work.push(SliderOp { old_idx: 4_u32, len: 4_u32 });
        \\    work.push(SliderOp { old_idx: 8_u32, len: 3_u32 });
        \\    work[idx -% 1_usize].len -%= delta;
        \\    work[idx].old_idx -%= delta;
        \\    work[idx +% 1_usize].len +%= delta;
        \\    return work[0_usize].len +% work[1_usize].old_idx *% 10_u32 +% work[2_usize].len *% 100_u32;
        \\}
        \\
        \\/| Frame-local `checkpoint` + `defer arena.restore(cp)` scratch helper (`0` false-positive `E0305`).
        \\fn frame_local_scratch_sum(arena: &mut Arena, count: usize, /): u32 {
        \\    let cp = arena.checkpoint();
        \\    defer arena.restore(cp);
        \\    let temp_sl: &mut [u32] = arena.alloc_slice[u32](count);
        \\    var i = 0_usize;
        \\    var sum = 0_u32;
        \\    while i < temp_sl.len() {
        \\        temp_sl[i] = (i as% u32) +% 5_u32;
        \\        sum +%= temp_sl[i];
        \\        i += 1_usize;
        \\    }
        \\    return sum;
        \\}
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\@compile_assert(@size_of[ZstGuard]() == 0_usize, "ZstGuard must remain a 0-byte ZST");
        \\
        \\pub fn main(): i32 {
        \\    var fail_count = 0_i32;
        \\
        \\    // [1] `SW-049` `Vec[u8].as_writer()` & `ArenaWriter`:
        \\    var byte_vec = Vec[u8].new();
        \\    var vec_w: Writer = byte_vec.as_writer();
        \\    check(vec_w.write_all(b"vec-") is .Ok(_), &mut fail_count);
        \\    check(vec_w.write_all("stream".as_bytes()) is .Ok(_), &mut fail_count);
        \\    check(byte_vec.as_slice() == b"vec-stream", &mut fail_count);
        \\
        \\    var arena = Arena.new();
        \\    defer arena.release();
        \\    {
        \\        var aw = ArenaWriter.with_capacity_in(&mut arena, 16_usize);
        \\        check(aw.is_empty(), &mut fail_count);
        \\        var out_w: Writer = aw.as_writer();
        \\        check(out_w.write_all("arena-λ-ok".as_bytes()) is .Ok(_), &mut fail_count);
        \\        check(aw.len() == 11_usize, &mut fail_count);
        \\        check(aw.as_str() == .Some("arena-λ-ok"), &mut fail_count);
        \\        check(aw.written() == "arena-λ-ok".as_bytes(), &mut fail_count);
        \\        check((own aw).into_str() == .Some("arena-λ-ok"), &mut fail_count);
        \\    }
        \\
        \\    // [2] `stdlib/cx/path.cx` `impl Path | PathBuf` shared inherent methods:
        \\    let p_view = Path("workspace/src/archive.tar.gz");
        \\    let p_buf: PathBuf = p_view.to_path_buf();
        \\    check(p_view.parent() == p_buf.parent(), &mut fail_count);
        \\    check(p_view.name() == .Some("archive.tar.gz") and p_view.name() == p_buf.name(), &mut fail_count);
        \\    check(p_view.stem() == .Some("archive.tar") and p_view.stem() == p_buf.stem(), &mut fail_count);
        \\    check(p_view.suffix() == ".gz" and p_view.suffix() == p_buf.suffix(), &mut fail_count);
        \\    check(p_view.with_suffix(".zst") == p_buf.with_suffix(".zst"), &mut fail_count);
        \\    check(p_view.with_added_suffix(".sig") == p_buf.with_added_suffix(".sig"), &mut fail_count);
        \\    check(p_view.with_stem("bundle") == p_buf.with_stem("bundle"), &mut fail_count);
        \\    check(p_view.with_name("manifest.toml") == p_buf.with_name("manifest.toml"), &mut fail_count);
        \\    check(
        \\        p_view.is_relative_to(Path("workspace/src")) and p_buf.is_relative_to(Path("workspace/src")),
        \\        &mut fail_count,
        \\    );
        \\    check(p_view.relative_to(Path("workspace")) == p_buf.relative_to(Path("workspace")), &mut fail_count);
        \\    let messy_p = Path("workspace/./src/../lib/mod.cx");
        \\    let messy_pb: PathBuf = messy_p.to_path_buf();
        \\    check(messy_p.normalize_lexical() == messy_pb.normalize_lexical(), &mut fail_count);
        \\
        \\    // [3] Frame-local `Arena.checkpoint()` + `defer arena.restore(cp)` regression (`0` `E0305`):
        \\    let kept_ref: &mut u32 = arena.create(100_u32);
        \\    let scratch_res: u32 = frame_local_scratch_sum(&mut arena, 4_usize);
        \\    check(kept_ref.* == 100_u32 and scratch_res == 26_u32, &mut fail_count);
        \\
        \\    // [4] User-package (`is_internal_core == false`) `with` on `Arena` + `stdlib/cx/col.cx` `[T; N]` inherent methods:
        \\    with mut sub_arena := Arena.new() {
        \\        let boxed: &mut u32 = sub_arena.create(77_u32);
        \\        check(boxed.* == 77_u32, &mut fail_count);
        \\    }
        \\    var fixed_arr = [10_u32, 20_u32, 30_u32];
        \\    let probe_val = 20_u32;
        \\    check(fixed_arr.contains(&probe_val), &mut fail_count);
        \\    check(fixed_arr.starts_with(&[10_u32, 20_u32]), &mut fail_count);
        \\    check(fixed_arr.ends_with(&[20_u32, 30_u32]), &mut fail_count);
        \\    fixed_arr.fill(9_u32);
        \\    check(fixed_arr.get_copy(0_usize) == .Some(9_u32) and fixed_arr.get_copy(2_usize) == .Some(9_u32), &mut fail_count);
        \\    check(slide_vec_ops_in_arena(&mut arena, 1_usize, 1_u32) == 433_u32, &mut fail_count);
        \\
        \\    // [5] `[A2]` Anonymous `with` resource expressions rooted at `context.allocator` & `make_guard_via_ctx`:
        \\    let ctx_log_cell = UnsafeCell.new(0_u64);
        \\    let ctx_log_ptr: *mut u64 = ctx_log_cell.get();
        \\    with make_guard_via_ctx(2_u64, ctx_log_ptr),
        \\        context.allocator.into_ctx_guard(5_u64, ctx_log_ptr)
        \\    {
        \\        check(unsafe { ctx_log_ptr.read() } == 0_u64, &mut fail_count);
        \\    }
        \\    check(unsafe { ctx_log_ptr.read() } == 52_u64, &mut fail_count);
        \\    with mut scoped_arena := Arena.new(),
        \\        context.allocator = scoped_arena.as_handle(),
        \\        context.allocator.into_ctx_guard(8_u64, ctx_log_ptr)
        \\    {
        \\        check(unsafe { ctx_log_ptr.read() } == 52_u64, &mut fail_count);
        \\    }
        \\    check(unsafe { ctx_log_ptr.read() } == 528_u64, &mut fail_count);
        \\
        \\    // [6] `[C-HIGH-1]` `0`-byte `ZstGuard` `AutoDrop` parity across `mem.drop(own g)` and scope exit:
        \\    with mut zst_arena := Arena.new() {
        \\        let cp_init: ArenaCheckpoint = zst_arena.checkpoint();
        \\        with context.allocator = zst_arena.as_handle() {
        \\            let early_zst = ZstGuard {};
        \\            mem.drop(own early_zst);
        \\        }
        \\        let cp_after_drop: ArenaCheckpoint = zst_arena.checkpoint();
        \\        check(cp_after_drop != cp_init, &mut fail_count);
        \\        with context.allocator = zst_arena.as_handle() {
        \\            let scope_zst = ZstGuard {};
        \\            _ = &scope_zst;
        \\        }
        \\        let cp_after_scope: ArenaCheckpoint = zst_arena.checkpoint();
        \\        check(cp_after_scope != cp_after_drop, &mut fail_count);
        \\    }
        \\
        \\    // [7] `[C-HIGH-4]` Interleaved `Vec[u8].as_writer()` and `ArenaWriter.as_writer()` streams:
        \\    var inter_vec_a = Vec[u8].new();
        \\    var inter_vec_b = Vec[u8].new();
        \\    var inter_arena_a = Arena.new();
        \\    defer inter_arena_a.release();
        \\    var inter_arena_b = Arena.new();
        \\    defer inter_arena_b.release();
        \\    var inter_aw_a = ArenaWriter.with_capacity_in(&mut inter_arena_a, 4_usize);
        \\    var inter_aw_b = ArenaWriter.with_capacity_in(&mut inter_arena_b, 4_usize);
        \\    {
        \\        var w_va: Writer = inter_vec_a.as_writer();
        \\        var w_aa: Writer = inter_aw_a.as_writer();
        \\        var w_vb: Writer = inter_vec_b.as_writer();
        \\        var w_ab: Writer = inter_aw_b.as_writer();
        \\        check(w_va.write_all(b"vA1:") is .Ok(_), &mut fail_count);
        \\        check(w_aa.write_all(b"aA1:") is .Ok(_), &mut fail_count);
        \\        check(w_vb.write_all(b"vB1:") is .Ok(_), &mut fail_count);
        \\        check(w_ab.write_all(b"aB1:") is .Ok(_), &mut fail_count);
        \\        check(w_va.write_all(b"grow-vec-alpha") is .Ok(_), &mut fail_count);
        \\        check(w_aa.write_all(b"grow-arena-alpha") is .Ok(_), &mut fail_count);
        \\        check(w_vb.write_all(b"grow-vec-beta") is .Ok(_), &mut fail_count);
        \\        check(w_ab.write_all(b"grow-arena-beta") is .Ok(_), &mut fail_count);
        \\    }
        \\    check(inter_vec_a.as_slice() == b"vA1:grow-vec-alpha", &mut fail_count);
        \\    check(inter_vec_b.as_slice() == b"vB1:grow-vec-beta", &mut fail_count);
        \\    check((own inter_aw_a).into_bytes() == b"aA1:grow-arena-alpha", &mut fail_count);
        \\    check((own inter_aw_b).into_bytes() == b"aB1:grow-arena-beta", &mut fail_count);
        \\    return fail_count;
        \\}
    ++ "\n";

    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &db,
        &vfs_map,
        app_fid,
        "src/main.cx",
        "phase114g_stdlib_io_path_arena",
        std_app_src,
    );
    try runSixCombinationDifferentialCheckOnDb(
        allocator,
        io,
        &db,
        &vfs_map,
        app_fid,
        std_bundle.asSlice(),
        "phase114g_stdlib_io_path_arena",
    );
}

test "test_phase114g_compile_fail_w0401_sw028_and_negative_safety_matrix" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Fast 14-file `core/` kernel `CompilerDb` for all 19 pure-language negative cases:
    {
        var core_db = try CompilerDb.init(allocator);
        defer core_db.deinit();
        core_db.setTargetSpec(TargetSpec.host());
        core_db.setSastStrict(true);

        var core_vfs = VfsSourceMap.init(allocator, &core_db.interner);
        defer core_vfs.deinit(io);
        core_db.setVfsSourceMap(&core_vfs);
        _ = try mountCoreTreeIntoDb(allocator, io, &core_db, &core_vfs, 1);

        const core_neg_cases = [_]CompileFailCase{
            .{
                .label = "with_borrow_escape_return_e0306",
                .expected_code = .e0306_region_escape_violation,
                .source =
                \\struct DropBox {
                \\    payload: u32,
                \\}
                \\impl AutoDrop for DropBox {
                \\    pub fn drop(&mut self) {
                \\        self.payload = 0_u32;
                \\    }
                \\}
                \\pub fn escape_with_borrow_ret(): &u32 {
                \\    with guard := (DropBox { payload: 77_u32 }) {
                \\        return &guard.payload;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "with_borrow_escape_holder_e0306",
                .expected_code = .e0306_region_escape_violation,
                .source =
                \\struct DropBox {
                \\    payload: u32,
                \\}
                \\impl AutoDrop for DropBox {
                \\    pub fn drop(&mut self) {
                \\        self.payload = 0_u32;
                \\    }
                \\}
                \\fn stash_with_ref(holder: &mut &u32, /) {
                \\    with guard := (DropBox { payload: 77_u32 }) {
                \\        holder.* = &guard.payload;
                \\    }
                \\}
                \\pub fn trigger_with_holder_escape(): u32 {
                \\    let anchor = 1_u32;
                \\    var slot: &u32 = &anchor;
                \\    stash_with_ref(&mut slot);
                \\    return slot.*;
                \\}
                ++ "\n",
            },
            .{
                .label = "with_non_scoped_scalar_e0402",
                .expected_code = .e0402_unsatisfied_trait_bound,
                .expected_note_or_msg_substr = "does not implement `Scoped`",
                .source =
                \\pub fn bad_scalar_with(): u32 {
                \\    with plain_num := 42_u32 {
                \\        return plain_num;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "with_non_scoped_linear_e0402",
                .expected_code = .e0402_unsatisfied_trait_bound,
                .expected_note_or_msg_substr = "implement `Scoped`",
                .source =
                \\@linear
                \\struct UnscopedHandle {
                \\    raw_fd: i32,
                \\}
                \\impl UnscopedHandle {
                \\    pub fn release_manual(own self) {
                \\        let UnscopedHandle { raw_fd } = self;
                \\        _ = raw_fd;
                \\    }
                \\}
                \\pub fn bad_linear_with(): i32 {
                \\    with handle := (UnscopedHandle { raw_fd: 3 }) {
                \\        return handle.raw_fd;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "for_fallible_missing_own_try_e0459",
                .expected_code = .e0459_invalid_error_capture_or_for_own,
                .source =
                \\@linear
                \\struct StepIter {
                \\    rem: u32,
                \\}
                \\impl StepIter {
                \\    pub fn next(&mut self): u32?!u32 {
                \\        if self.rem == 0_u32 {
                \\            return .Ok(.None);
                \\        }
                \\        self.rem -%= 1_u32;
                \\        return .Ok(.Some(self.rem));
                \\    }
                \\    pub fn close(own self) {
                \\        let StepIter { rem } = self;
                \\        _ = rem;
                \\    }
                \\}
                \\pub fn missing_own_try(): u32!u32 {
                \\    var sum = 0_u32;
                \\    for val in own (StepIter { rem: 2_u32 }) {
                \\        sum +%= val;
                \\    }
                \\    return .Ok(sum);
                \\}
                ++ "\n",
            },
            .{
                .label = "overlapping_both_mut_e0305",
                .expected_code = .e0305_exclusivity_violation,
                .source =
                \\fn both_mut(left: &mut u32, right: &mut u32, /): u32 {
                \\    left.* +%= 1_u32;
                \\    right.* +%= 2_u32;
                \\    return left.* +% right.*;
                \\}
                \\pub fn alias_reborrow(slot: &mut u32, /): u32 => both_mut(slot, slot);
                ++ "\n",
            },
            .{
                .label = "short_lived_ref_into_mut_ref_e0306",
                .expected_code = .e0306_region_escape_violation,
                .source =
                \\fn store_short_ref(holder: &mut &u32, /) {
                \\    let local_val: u32 = 123_u32;
                \\    holder.* = &local_val;
                \\}
                \\pub fn trigger_escape(): u32 {
                \\    let anchor: u32 = 1_u32;
                \\    var slot: &u32 = &anchor;
                \\    store_short_ref(&mut slot);
                \\    return slot.*;
                \\}
                ++ "\n",
            },
            .{
                .label = "guarded_nested_arm_non_exhaustive_e0415",
                .expected_code = .e0415_non_exhaustive_match,
                .source =
                \\pub fn guarded_not_exhaustive(inp: u32?!u8, /): u32 => match inp {
                \\    .Ok(.Some(val)) where val > 10_u32 => val,
                \\    .Ok(.None) => 0_u32,
                \\    .Err(_) => 1_u32,
                \\};
                ++ "\n",
            },
            .{
                .label = "missing_nested_variant_names_witness_e0415",
                .expected_code = .e0415_non_exhaustive_match,
                .expected_note_or_msg_substr = ".Ok(.None)",
                .source =
                \\pub fn missing_ok_none(inp: u32?!u8, /): u32 => match inp {
                \\    .Ok(.Some(val)) => val,
                \\    .Err(_) => 0_u32,
                \\};
                ++ "\n",
            },
            .{
                .label = "unreachable_after_user_never_fn_w0401",
                .expected_code = .w0401_unreachable_pattern_arm,
                .source =
                \\fn halt_forever(): never {
                \\    loop {}
                \\}
                \\pub fn caller_of_never(): u32 {
                \\    halt_forever();
                \\    return 42_u32;
                \\}
                ++ "\n",
            },
            .{
                .label = "unreachable_after_return_w0401",
                .expected_code = .w0401_unreachable_pattern_arm,
                .source =
                \\pub fn after_return(flag: bool, /): u32 {
                \\    if flag {
                \\        return 1_u32;
                \\        let dead_after_ret = 2_u32;
                \\        _ = dead_after_ret;
                \\    }
                \\    return 0_u32;
                \\}
                ++ "\n",
            },
            .{
                .label = "unreachable_after_break_and_continue_w0401",
                .expected_code = .w0401_unreachable_pattern_arm,
                .source =
                \\pub fn after_loop_jump(): u32 {
                \\    var count = 0_u32;
                \\    while count < 4_u32 {
                \\        count +%= 1_u32;
                \\        if count == 2_u32 {
                \\            continue;
                \\            count +%= 10_u32;
                \\        }
                \\        break;
                \\        count +%= 20_u32;
                \\    }
                \\    return count;
                \\}
                ++ "\n",
            },
            .{
                .label = "sw031_top_level_compile_assert_false_e0510",
                .expected_code = .e0510_compile_assertion_failed,
                .expected_note_or_msg_substr = "top-level invariant broken",
                .source =
                \\@compile_assert(2_usize + 2_usize == 5_usize, "top-level invariant broken");
                \\pub fn placeholder(): i32 => 0;
                ++ "\n",
            },
            .{
                .label = "sw031_top_level_compile_assert_overflow_e0502",
                .expected_code = .e0502_integer_constant_overflow,
                .source =
                \\@compile_assert(300_u8 == 44_u8, "comptime literal overflow in top-level assert");
                \\pub fn placeholder(): i32 => 0;
                ++ "\n",
            },
            .{
                .label = "sw040_walrus_in_final_and_conjunct_e0215",
                .expected_code = .e0215_invalid_walrus_position,
                .expected_note_or_msg_substr = "`:=` in the final operand of a standalone `and` expression",
                .source =
                \\pub fn bad_trailing_walrus(gate: bool, /): bool {
                \\    let res: bool = gate and (captured := 5_i32) > 0_i32;
                \\    return res;
                \\}
                ++ "\n",
            },
            .{
                .label = "sw047_private_mod_item_encapsulation_e0409",
                .expected_code = .e0409_private_symbol_access,
                .source =
                \\pub mod Vault {
                \\    fn secret_key(): u32 => 99_u32;
                \\}
                \\pub fn leak_secret(): u32 => Vault.secret_key();
                ++ "\n",
            },
            .{
                .label = "sw047_out_of_line_mod_semi_rejected_e0250",
                .expected_code = .e0250_retired_mod_declaration,
                .source =
                \\mod external_sub;
                \\pub fn entry(): i32 => 0;
                ++ "\n",
            },
            .{
                .label = "with_option_wrapped_borrow_escape_e0306",
                .expected_code = .e0306_region_escape_violation,
                .source =
                \\struct DropBox {
                \\    payload: u32,
                \\}
                \\impl AutoDrop for DropBox {
                \\    pub fn drop(&mut self) {
                \\        self.payload = 0_u32;
                \\    }
                \\}
                \\pub fn escape_with_option_borrow(): u32 {
                \\    var leaked: (&u32)? = .None;
                \\    with guard := (DropBox { payload: 77_u32 }) {
                \\        leaked = .Some(&guard.payload);
                \\    }
                \\    if leaked is .Some(ptr_ref) {
                \\        return ptr_ref.*;
                \\    }
                \\    return 0_u32;
                \\}
                ++ "\n",
            },
            .{
                .label = "sw031_top_level_compile_assert_typed_expr_overflow_e0502",
                .expected_code = .e0502_integer_constant_overflow,
                .source =
                \\@compile_assert(127_i8 + 1_i8 > 0_i8, "typed i8 addition overflow");
                \\pub fn placeholder(): i32 => 0;
                ++ "\n",
            },
            .{
                .label = "wide_array_match_does_not_fail_open_e0415",
                .expected_code = .e0415_non_exhaustive_match,
                .source =
                \\pub fn non_exhaustive_wide_array(arr: [u8; 32], /): u32 => match arr {
                \\    [0_u8, ..] => 1_u32,
                \\};
                ++ "\n",
            },
            .{
                .label = "mutable_ref_var_reassigned_in_sibling_arg_e0305",
                .expected_code = .e0305_exclusivity_violation,
                .source =
                \\fn write_target(dst: &mut u32, val: u32, /) {
                \\    dst.* = val;
                \\}
                \\pub fn reassign_mut_ref_during_call(): u32 {
                \\    var first_slot = 1_u32;
                \\    var second_slot = 2_u32;
                \\    var cur_ref: &mut u32 = &mut first_slot;
                \\    write_target(cur_ref, {
                \\        cur_ref = &mut second_slot;
                \\        99_u32
                \\    });
                \\    return first_slot +% second_slot;
                \\}
                ++ "\n",
            },
            .{
                .label = "sw036_const_ptr_to_mut_opaque_rejected_e0401",
                .expected_code = .e0401_type_mismatch,
                .source =
                \\fn takes_mut_opaque(ptr: *mut opaque, /) {
                \\    _ = ptr;
                \\}
                \\pub fn reject_const_to_mut_opaque(val: &u32, /) {
                \\    let raw_ro: *u32 = &raw val.*;
                \\    takes_mut_opaque(raw_ro);
                \\}
                ++ "\n",
            },
            .{
                .label = "bt1_4_for_own_try_on_borrowed_mut_ref_e0459",
                .expected_code = .e0459_invalid_error_capture_or_for_own,
                .source =
                \\@linear
                \\struct StepIter {
                \\    rem: u32,
                \\}
                \\impl StepIter {
                \\    pub fn next(&mut self): u32?!u32 => .Ok(.None);
                \\    pub fn close(own self) {
                \\        let StepIter { rem } = self;
                \\        _ = rem;
                \\    }
                \\}
                \\pub fn borrowed_mut_for_own_try(iter_ref: &mut StepIter, /): u32!u32 {
                \\    for item in own? iter_ref {
                \\        _ = item;
                \\    }
                \\    return .Ok(0_u32);
                \\}
                ++ "\n",
            },
            .{
                .label = "bt1_4_for_own_try_on_infallible_iter_e0459",
                .expected_code = .e0459_invalid_error_capture_or_for_own,
                .source =
                \\@linear
                \\struct InfallibleIter {
                \\    rem: u32,
                \\}
                \\impl InfallibleIter {
                \\    pub fn next(&mut self): u32? => .None;
                \\    pub fn close(own self) {
                \\        let InfallibleIter { rem } = self;
                \\        _ = rem;
                \\    }
                \\}
                \\pub fn infallible_for_own_try(): u32!u32 {
                \\    for item in own? (InfallibleIter { rem: 1_u32 }) {
                \\        _ = item;
                \\    }
                \\    return .Ok(0_u32);
                \\}
                ++ "\n",
            },
            .{
                .label = "bt1_5_unconstrained_generic_in_with_e0402",
                .expected_code = .e0402_unsatisfied_trait_bound,
                .source =
                \\pub fn bad_unconstrained_with[T](item: T, /) {
                \\    with res := item {
                \\        _ = &res;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "c_crit_1_drop_in_place_mut_ref_outside_unsafe_e0324",
                .expected_code = .e0324_package_capability_violation,
                .source =
                \\struct PlainSlot {
                \\    val: u32,
                \\}
                \\pub fn call_drop_in_place_safe() {
                \\    var slot = PlainSlot { val: 3_u32 };
                \\    @drop_in_place(&mut slot);
                \\}
                ++ "\n",
            },
            .{
                .label = "sw029_runtime_bool_in_type_alias_if_e0435",
                .expected_code = .e0435_invalid_cfg_predicate,
                .source =
                \\const runtime_b: bool = true;
                \\pub type Bad = if runtime_b => u32 else u64;
                \\pub fn entry(): u32 => 0_u32;
                ++ "\n",
            },
            .{
                .label = "sw047_use_inside_inline_mod_rejected_e0252",
                .expected_code = .e0252_invalid_use_placement_or_alias,
                .source =
                \\mod Sub {
                \\    use core/mem.UnsafeCell;
                \\}
                \\pub fn entry(): u32 => 0_u32;
                ++ "\n",
            },
            .{
                .label = "sw047_function_local_mod_rejected_e0250",
                .expected_code = .e0250_retired_mod_declaration,
                .source =
                \\pub fn host_fn(): u32 {
                \\    mod Inner {}
                \\    return 0_u32;
                \\}
                ++ "\n",
            },
            .{
                .label = "sw050_with_var_keyword_rejected_e0221",
                .expected_code = .e0221_retired_mutability_or_param_mode,
                .source =
                \\struct BoxGuard {
                \\    val: u32,
                \\}
                \\impl AutoDrop for BoxGuard {
                \\    pub fn drop(&mut self) {
                \\        self.val = 0_u32;
                \\    }
                \\}
                \\pub fn bad_with_var(): u32 {
                \\    with var guard := (BoxGuard { val: 1_u32 }) {
                \\        return guard.val;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "sw050_mutate_immutable_with_binding_e0305",
                .expected_code = .e0305_exclusivity_violation,
                .source =
                \\struct BoxGuard {
                \\    val: u32,
                \\}
                \\impl AutoDrop for BoxGuard {
                \\    pub fn drop(&mut self) {
                \\        self.val = 0_u32;
                \\    }
                \\}
                \\pub fn mutate_imm_with_guard(): u32 {
                \\    with guard := (BoxGuard { val: 1_u32 }) {
                \\        guard.val = 9_u32;
                \\        return guard.val;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "sw041_immutable_array_set_rejected_e0305",
                .expected_code = .e0305_exclusivity_violation,
                .source =
                \\pub fn imm_array_set(): bool {
                \\    let arr = [1_u32, 2_u32];
                \\    return arr.set(0_usize, 9_u32);
                \\}
                ++ "\n",
            },
        };

        for (core_neg_cases, 0..) |case_spec, i| {
            const fid = FileId.fromInt(220 + @as(u32, @intCast(i)));
            try assertCompileFailCaseOnDb(allocator, &core_db, &core_vfs, fid, "src/core_neg_case.cx", case_spec);
        }

        // Verify `E0313` rejects manual consumption of a `with`-managed `@linear` binding
        // with the dedicated ``with` automatically finalizes` diagnostic note, plus `--internal-core`
        // `[C-CRIT-2]` `core/mem.drop` `@linear` rejection and `[C-HIGH-3]` `core/atomic` `E0448` checks:
        try core_db.setInternalCore(true);
        const internal_core_neg_cases = [_]CompileFailCase{
            .{
                .label = "with_manual_consume_e0313",
                .expected_code = .e0313_double_free_or_close,
                .expected_note_or_msg_substr = "`with` automatically finalizes",
                .source =
                \\@linear
                \\struct LinGuard {
                \\    token: u32,
                \\}
                \\impl Scoped for LinGuard {
                \\    pub fn close_scoped(own self) {
                \\        let LinGuard { token } = self;
                \\        _ = token;
                \\    }
                \\}
                \\pub fn manual_consume_inside_with(): u32 {
                \\    with guard := (LinGuard { token: 9_u32 }) {
                \\        (own guard).close_scoped();
                \\        return 1_u32;
                \\    }
                \\}
                ++ "\n",
            },
            .{
                .label = "c_crit_2_mem_drop_fn_item_reification_on_linear_e0304",
                .expected_code = .e0304_resource_or_memory_leak,
                .source =
                \\use core/mem;
                \\@linear
                \\struct LinearRes {
                \\    fd: i32,
                \\}
                \\pub fn reify_linear_drop() {
                \\    let drop_fn = mem.drop[LinearRes];
                \\    _ = drop_fn;
                \\}
                ++ "\n",
            },
            .{
                .label = "c_crit_2_generic_unconstrained_mem_drop_e0304",
                .expected_code = .e0304_resource_or_memory_leak,
                .source =
                \\use core/mem;
                \\pub fn leak_unconstrained[U](val: own U, /) {
                \\    mem.drop(own val);
                \\}
                ++ "\n",
            },
            .{
                .label = "c_high_3_atomic_load_release_rejected_e0448",
                .expected_code = .e0448_invalid_memory_order,
                .source =
                \\use core/atomic.AtomicU32;
                \\pub fn bad_atomic_load_release(): u32 {
                \\    let atom = AtomicU32.new(1_u32);
                \\    return atom.load(order: .Release);
                \\}
                ++ "\n",
            },
            .{
                .label = "c_high_3_atomic_store_acquire_rejected_e0448",
                .expected_code = .e0448_invalid_memory_order,
                .source =
                \\use core/atomic.AtomicU32;
                \\pub fn bad_atomic_store_acquire() {
                \\    let atom = AtomicU32.new(0_u32);
                \\    atom.store(1_u32, order: .Acquire);
                \\}
                ++ "\n",
            },
        };
        for (internal_core_neg_cases, 0..) |ic_spec, ic_idx| {
            try assertCompileFailCaseOnDb(
                allocator,
                &core_db,
                &core_vfs,
                FileId.fromInt(300 + @as(u32, @intCast(ic_idx))),
                "src/internal_core_neg.cx",
                ic_spec,
            );
        }

        // `[A1]` Private inline `mod internal { struct Helper {} pub fn run(h: Helper) {} }` inside an exported
        // package module (`src/lib.cx`) incurs `0` false-positive public-signature-leak errors, and two sibling
        // structs with `pub fn new()` inside `pub mod Outer` produce distinct `.cxi` `symbol_path_hash` records:
        {
            try core_db.setInternalCore(false);
            try core_db.setPackageSourceRoot(.root, "src");
            const a1_lib_fid = FileId.fromInt(305);
            const a1_lib_src =
                \\/# `[A1]` Exported Package Module Inline `mod` Encapsulation & `.cxi` Path Hash Probe
                \\/#
                \\/# Verifies private inline `mod` `pub fn` encapsulation and distinct `Outer::*::new` `.cxi` hashes.
                \\
                \\// -------------------------------------- INTERNALS --------------------------------------
                \\/| Private inline sub-module whose `pub fn run` uses private `Helper` without leaking externally.
                \\mod internal {
                \\    /| Private helper confined to `internal`.
                \\    struct Helper {
                \\        /| Stored weight.
                \\        weight: u32,
                \\    }
                \\
                \\    /| Callable from enclosing file (`internal.run`) without entering `.cxi`.
                \\    @expect(unused-pkg-visibility, reason: "verifies pub fn inside private inline mod triggers W0406 without E0410")
                \\    pub fn run(helper: Helper, /): u32 => helper.weight;
                \\
                \\    /| Exercises `Helper` + `run` internally so `0` unused-item lints fire.
                \\    pub(super) fn invoke_default(): u32 => run(Helper { weight: 11_u32 });
                \\}
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Exported inline sub-module containing two sibling structs each exposing `pub fn new()`.
                \\pub mod Outer {
                \\    /| First exported struct inside `Outer`.
                \\    pub struct AlphaWidget {
                \\        /| Identifier payload.
                \\        pub id: u32,
                \\    }
                \\
                \\    /| Second exported struct inside `Outer`.
                \\    pub struct BetaWidget {
                \\        /| Identifier payload.
                \\        pub id: u32,
                \\    }
                \\
                \\    impl AlphaWidget {
                \\        /| Constructs an `AlphaWidget`.
                \\        pub fn new(): AlphaWidget => AlphaWidget { id: 1_u32 };
                \\    }
                \\
                \\    impl BetaWidget {
                \\        /| Constructs a `BetaWidget`.
                \\        pub fn new(): BetaWidget => BetaWidget { id: 2_u32 };
                \\    }
                \\}
                \\
                \\/| Uses `internal.invoke_default` from the enclosing exported module.
                \\pub fn exported_entry(): u32 => internal.invoke_default();
            ++ "\n";
            try assertZeroErrorsAndZeroWarningsOnDb(
                allocator,
                &core_db,
                &core_vfs,
                a1_lib_fid,
                "src/lib.cx",
                "a1_private_inline_mod_and_cxi_hashes",
                a1_lib_src,
            );

            var cxi_art = try core_db.computePackageCxiSummary(allocator, .root, &.{a1_lib_fid});
            defer cxi_art.deinit(allocator);
            try std.testing.expect(cxi_art.bytes.len >= @sizeOf(corex.pkg_cxi_seam.CxiHeader));
            const cxi_hdr = std.mem.bytesAsValue(corex.pkg_cxi_seam.CxiHeader, cxi_art.bytes[0..64]);
            try std.testing.expectEqual(@as(u32, 3), cxi_hdr.pub_fn_count);
            const fn_bytes = cxi_art.bytes[64 .. 64 + @as(usize, cxi_hdr.pub_fn_count) * 64];
            const fn_recs = std.mem.bytesAsSlice(corex.pkg_cxi_seam.CxiFnRecord, fn_bytes);
            try std.testing.expect(fn_recs[0].symbol_path_hash < fn_recs[1].symbol_path_hash);
            try std.testing.expect(fn_recs[1].symbol_path_hash < fn_recs[2].symbol_path_hash);
        }

        // `[A3]` Selective `use ./a3_schemas.my_attr;` used solely on `@cfg(target.os == "nonexistent_os")`
        // produces `0` `W0404` unused-import warnings:
        {
            const a3_schema_fid = FileId.fromInt(306);
            const a3_schema_src =
                \\/# `[A3]` Attribute Schema Exported for Inactive-`@cfg` Usage Probe
                \\/#
                \\/# Supplies `MyAttr` imported selectively via `use ./a3_schemas.my_attr;`.
                \\
                \\// ---------------------------------------- TYPES ----------------------------------------
                \\/| Function annotation schema.
                \\@attribute_schema(targets: [.Fn])
                \\pub struct MyAttr {
                \\    /| Tag code.
                \\    pub code: u32 = 1_u32,
                \\}
            ++ "\n";
            try core_db.setFilePackageId(a3_schema_fid, .root);
            try core_db.setFilePath(a3_schema_fid, "src/a3_schemas.cx");
            _ = try core_db.setInput(a3_schema_fid, a3_schema_src, .low);
            _ = try core_db.parseCst(a3_schema_fid);
            _ = try core_db.resolveSignatures(a3_schema_fid);

            const a3_user_fid = FileId.fromInt(307);
            const a3_user_src =
                \\/# `[A3]` Selective `@attribute_schema` `use` Solely on Inactive `@cfg` Item
                \\/#
                \\/# Must emit `0` `W0404` warnings even though `dormant_fn` is `@cfg`-pruned on native hosts.
                \\
                \\use ./a3_schemas.my_attr;
                \\
                \\// ------------------------------------- PUBLIC API --------------------------------------
                \\/| Pruned on every native x86_64/aarch64 host while still referencing `@my_attr`.
                \\@cfg(target.arch == "wasm32")
                \\@my_attr(code: 9_u32)
                \\pub fn dormant_fn(): u32 => 9_u32;
                \\
                \\/| Active sibling item.
                \\pub fn active_fn(): u32 => 4_u32;
            ++ "\n";
            try assertZeroErrorsAndZeroWarningsOnDb(
                allocator,
                &core_db,
                &core_vfs,
                a3_user_fid,
                "src/a3_user.cx",
                "a3_selective_attr_on_inactive_cfg_item",
                a3_user_src,
            );
        }
    }

    // [2] Full `stdlib/cx/` `CompilerDb` strictly for `SW-028` and `cx/*`-importing negative safety cases:
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);

    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    db.setVfsSourceMap(&vfs_map);
    const std_bundle = try mountStdCoreAndCxIntoDb(allocator, io, &db, &vfs_map, 1);

    // `SW-028`: test-only header `use` incurs `0` `W0404` when `setIncludeTests(false)`, while unused `use` emits `W0404`:
    db.setIncludeTests(false);
    {
        const test_only_use_src =
            \\/# `SW-028` Skipped-Test `use` Hygiene Fixture
            \\/#
            \\/# Imports `Path` and `Hex` exclusively for `test` and `bench` bodies.
            \\
            \\use cx/encoding.Hex;
            \\use cx/path.Path;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Production entrypoint not referencing `Path` or `Hex`.
            \\pub fn prod_add(lhs: u32, rhs: u32, /): u32 => lhs +% rhs;
            \\
            \\// ---------------------------------------- TESTS ----------------------------------------
            \\test "test body references Path" {
            \\    let sample = Path("alpha/beta.cx");
            \\    assert(sample.len() > 0_usize);
            \\}
            \\
            \\bench "bench body references Hex" (bencher: &mut Bencher) {
            \\    bencher.iter(|| Hex.encoded_len(16_usize));
            \\}
        ++ "\n";
        const clean_fid = FileId.fromInt(210);
        try mountUserSourceIntoDb(&db, &vfs_map, clean_fid, "src/sw028_clean.cx", test_only_use_src);
        try db.setExplicitLintTargetFiles(&.{clean_fid});
        const clean_proj = try db.projectFileDiagnostics(clean_fid);
        if (clean_proj.countDiagnostics() != 0) {
            dumpDiagnostics("sw028_clean_skip_tests", clean_proj);
        }
        try std.testing.expectEqual(@as(usize, 0), clean_proj.countDiagnostics());

        const unused_use_src =
            \\/# `SW-028` Genuinely Unused Header `use` Fixture
            \\/#
            \\/# Leaves `Hex` unreferenced in both production and `test` items (`W0404`).
            \\
            \\use cx/encoding.Hex;
            \\use cx/path.Path;
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Production function.
            \\pub fn prod_id(val: u32, /): u32 => val;
            \\
            \\// ---------------------------------------- TESTS ----------------------------------------
            \\test "uses only Path" {
            \\    let rel = Path("src/lib.cx");
            \\    assert(rel.len() == 10_usize);
            \\}
        ++ "\n";
        const warn_fid = FileId.fromInt(211);
        try mountUserSourceIntoDb(&db, &vfs_map, warn_fid, "src/sw028_warn.cx", unused_use_src);
        try db.setExplicitLintTargetFiles(&.{warn_fid});
        const warn_proj = try db.projectFileDiagnostics(warn_fid);
        if (!sinkHasCode(warn_proj, .w0404_unused_import)) {
            dumpDiagnostics("sw028_genuinely_unused", warn_proj);
        }
        try std.testing.expect(sinkHasCode(warn_proj, .w0404_unused_import));
    }
    db.setIncludeTests(true);

    const std_neg_cases = [_]CompileFailCase{
        .{
            .label = "unreachable_after_panic_w0401",
            .expected_code = .w0401_unreachable_pattern_arm,
            .source =
            \\pub fn after_panic(): u32 {
            \\    panic("fatal");
            \\    let dead_val = 9_u32;
            \\    return dead_val;
            \\}
            ++ "\n",
        },
        .{
            .label = "sw037_unsafe_cell_not_sync_across_task_group_e0309",
            .expected_code = .e0309_concurrent_exclusivity_or_escape,
            .source =
            \\use cx/async.task_group;
            \\use cx/mem.UnsafeCell;
            \\pub async fn share_unsafe_cell_across_tasks(): u32 {
            \\    let cell = UnsafeCell.new(1_u32);
            \\    return task_group(|grp| {
            \\        let first_task = grp.spawn(async {
            \\            unsafe { cell.get().write(2_u32); }
            \\        });
            \\        let second_task = grp.spawn(async {
            \\            unsafe { cell.get().write(3_u32); }
            \\        });
            \\        first_task.join().await;
            \\        second_task.join().await;
            \\        0_u32
            \\    }).await;
            \\}
            ++ "\n",
        },
        .{
            .label = "sw049_arena_writer_slice_escapes_local_arena_e0306",
            .expected_code = .e0306_region_escape_violation,
            .source =
            \\use cx/io.ArenaWriter;
            \\use cx/mem.Arena;
            \\pub fn escape_arena_writer_bytes(): &[u8] {
            \\    var local_arena = Arena.new();
            \\    defer local_arena.release();
            \\    var aw = ArenaWriter.new(&mut local_arena);
            \\    aw.as_writer().write_all(b"escaped") catch {};
            \\    return (own aw).into_bytes();
            \\}
            ++ "\n",
        },
        .{
            .label = "sw049_arena_writer_struct_escapes_local_arena_e0306",
            .expected_code = .e0306_region_escape_violation,
            .source =
            \\use cx/io.ArenaWriter;
            \\use cx/mem.Arena;
            \\pub fn escape_arena_writer_val(): ArenaWriter {
            \\    var local_arena = Arena.new();
            \\    defer local_arena.release();
            \\    var aw = ArenaWriter.new(&mut local_arena);
            \\    aw.as_writer().write_all(b"escaped") catch {};
            \\    return own aw;
            \\}
            ++ "\n",
        },
        .{
            .label = "sw042_mem_drop_rejects_linear_e0304",
            .expected_code = .e0304_resource_or_memory_leak,
            .source =
            \\use cx/mem;
            \\@linear
            \\struct MustCloseToken {
            \\    id: u32,
            \\}
            \\pub fn drop_linear_rejected() {
            \\    let tok = MustCloseToken { id: 1_u32 };
            \\    mem.drop(own tok);
            \\}
            ++ "\n",
        },
        .{
            .label = "helper_arena_reset_invalidates_caller_live_alloc_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/mem.Arena;
            \\fn wipe_arena_in_helper(arena: &mut Arena, /) {
            \\    arena.reset();
            \\}
            \\pub fn use_after_helper_reset(): u32 {
            \\    var arena = Arena.new();
            \\    defer arena.release();
            \\    let live_val: &mut u32 = arena.create(55_u32);
            \\    wipe_arena_in_helper(&mut arena);
            \\    return live_val.*;
            \\}
            ++ "\n",
        },
        .{
            .label = "deserializer_zero_copy_backing_string_clear_uaf_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/serde.{Deserializer, DeserializerVTable};
            \\use cx/str.String;
            \\struct BorrowedCodecCtx {
            \\    input: str,
            \\}
            \\fn open_borrowed_de(state: &mut BorrowedCodecCtx, vtab: &DeserializerVTable, /): Deserializer => unsafe {
            \\    Deserializer {
            \\        ctx: &raw mut state.*,
            \\        vtable: &raw vtab.*,
            \\    }
            \\};
            \\pub fn clear_backing_while_borrowed_str_live(vtab: &DeserializerVTable, /): usize {
            \\    var raw = String.from_str("\"hello\"");
            \\    var state = BorrowedCodecCtx { input: raw.as_str() };
            \\    var de = open_borrowed_de(&mut state, vtab);
            \\    let borrowed: str = de.read_str() catch "";
            \\    raw.clear();
            \\    return borrowed.len();
            \\}
            ++ "\n",
        },
        .{
            .label = "arena_writer_passthrough_helper_reset_uaf_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/io.ArenaWriter;
            \\use cx/mem.Arena;
            \\fn passthrough_aw(aw: own ArenaWriter, /): ArenaWriter => own aw;
            \\pub fn reset_arena_before_consuming_passthrough_aw(): usize {
            \\    var arena = Arena.new();
            \\    defer arena.release();
            \\    var wrapped = passthrough_aw(ArenaWriter.new(&mut arena));
            \\    wrapped.as_writer().write_all(b"hi") catch {};
            \\    arena.reset();
            \\    return (own wrapped).into_bytes().len();
            \\}
            ++ "\n",
        },
        .{
            .label = "reassigned_local_mut_arena_ref_restore_invalidates_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/mem.{Arena, ArenaCheckpoint};
            \\pub fn reassigned_arena_ref_restore_uaf(): u32 {
            \\    var first_arena = Arena.new();
            \\    defer first_arena.release();
            \\    var second_arena = Arena.new();
            \\    defer second_arena.release();
            \\    var cur: &mut Arena = &mut first_arena;
            \\    let cp: ArenaCheckpoint = cur.checkpoint();
            \\    cur = &mut second_arena;
            \\    let live_ref: &mut u32 = second_arena.create(7_u32);
            \\    cur.restore(cp);
            \\    return live_ref.*;
            \\}
            ++ "\n",
        },
        .{
            .label = "helper_arena_restore_caller_cp_invalidates_live_alloc_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\use cx/mem.{Arena, ArenaCheckpoint};
            \\fn rewind_to_caller_cp(arena: &mut Arena, caller_cp: ArenaCheckpoint, /) {
            \\    arena.restore(caller_cp);
            \\}
            \\pub fn use_after_caller_cp_restore(): u32 {
            \\    var arena = Arena.new();
            \\    defer arena.release();
            \\    let early_cp: ArenaCheckpoint = arena.checkpoint();
            \\    let live_val: &mut u32 = arena.create(88_u32);
            \\    rewind_to_caller_cp(&mut arena, early_cp);
            \\    return live_val.*;
            \\}
            ++ "\n",
        },
        .{
            .label = "sw041_immutable_array_fill_rejected_e0305",
            .expected_code = .e0305_exclusivity_violation,
            .source =
            \\pub fn imm_array_fill() {
            \\    let arr = [1_u32, 2_u32];
            \\    arr.fill(9_u32);
            \\}
            ++ "\n",
        },
        .{
            .label = "bt1_3_cond_vtable_fn_ptr_param_rejects_no_panic_e0321",
            .expected_code = .e0321_no_panic_contract_violation,
            .source =
            \\use cx/mem.{AllocError, AllocatorHeader, Layout};
            \\@no_panic
            \\pub fn cond_vtable_no_panic(
            \\    var callback: fn(*mut opaque, Layout): *mut u8!AllocError,
            \\    hdr: &AllocatorHeader,
            \\    use_vtable: bool,
            \\    ctx: *mut opaque,
            \\    lay: Layout,
            \\    /,
            \\): *mut u8!AllocError {
            \\    if use_vtable {
            \\        callback = hdr.alloc_fn;
            \\    }
            \\    return callback(ctx, lay);
            \\}
            ++ "\n",
        },
        .{
            .label = "bt1_3_cond_vtable_fn_ptr_param_rejects_no_block_e0322",
            .expected_code = .e0322_no_block_contract_violation,
            .source =
            \\use cx/mem.{AllocError, AllocatorHeader, Layout};
            \\@no_block
            \\pub fn cond_vtable_no_block(
            \\    var callback: fn(*mut opaque, Layout): *mut u8!AllocError,
            \\    hdr: &AllocatorHeader,
            \\    use_vtable: bool,
            \\    ctx: *mut opaque,
            \\    lay: Layout,
            \\    /,
            \\): *mut u8!AllocError {
            \\    if use_vtable {
            \\        callback = hdr.alloc_fn;
            \\    }
            \\    return callback(ctx, lay);
            \\}
            ++ "\n",
        },
    };

    for (std_neg_cases, 0..) |case_spec, i| {
        const fid = FileId.fromInt(260 + @as(u32, @intCast(i)));
        try assertCompileFailCaseOnDb(allocator, &db, &vfs_map, fid, "src/std_neg_case.cx", case_spec);
    }

    // [3] `SW-043`: `cx/test` `(left, right)` symmetry on `assert_eq`, `assert_ne`, `assert_str_eq`,
    //     `assert_bytes_eq`, and `(actual, expected)` on `assert_approx_eq`:
    {
        const sw043_fid = FileId.fromInt(290);
        const sw043_src =
            \\/# `SW-043` `cx/test` `(left, right)` vs. `(actual, expected)` Symmetry Probe
            \\/#
            \\/# Verifies clean type-checking and `--sast-strict` verification across all five `assert_*` helpers.
            \\
            \\use cx/test.{assert_approx_eq, assert_bytes_eq, assert_eq, assert_ne, assert_str_eq};
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Exercises all five `SW-043` `cx/test` assertion helpers cleanly.
            \\pub fn verify_sw043_assertions() {
            \\    assert_eq(77_u32, 77_u32);
            \\    assert_ne(42_u32, 43_u32);
            \\    assert_str_eq("corex-sw043", "corex-sw043");
            \\    assert_bytes_eq(b"ABCD", b"ABCD");
            \\    assert_approx_eq(3.1415926535_f64, 3.1415926536_f64, abs_tol: 1.0e-6);
            \\}
        ++ "\n";

        try mountUserSourceIntoDb(&db, &vfs_map, sw043_fid, "src/sw043_probe.cx", sw043_src);
        try db.setExplicitLintTargetFiles(&.{sw043_fid});
        const sw043_proj = try db.projectFileDiagnostics(sw043_fid);
        if (sw043_proj.countDiagnostics() != 0) {
            dumpDiagnostics("sw043_clean_check", sw043_proj);
        }
        try std.testing.expectEqual(@as(usize, 0), sw043_proj.countDiagnostics());

        // Inspect `stdlib/cx/test.cx` `DefSignature` `param_specs` directly to assert `(left, right)` vs. `(actual, expected)`:
        var test_mod_fid: ?FileId = null;
        for (STD_CORE_MODULES, 0..) |mod_path, idx| {
            if (std.mem.eql(u8, mod_path, "stdlib/cx/test.cx")) {
                test_mod_fid = std_bundle.storage[idx];
                break;
            }
        }
        const cx_test_fid = test_mod_fid orelse return error.TestUnexpectedResult;
        _ = try db.parseCst(cx_test_fid);
        _ = try db.resolveSignatures(cx_test_fid);
        const test_tree = try db.extractItemTree(cx_test_fid);

        const ParamPairExpect = struct {
            fn_name: []const u8,
            first_param: []const u8,
            second_param: []const u8,
        };
        const expected_sigs = [_]ParamPairExpect{
            .{ .fn_name = "assert_eq", .first_param = "left", .second_param = "right" },
            .{ .fn_name = "assert_ne", .first_param = "left", .second_param = "right" },
            .{ .fn_name = "assert_str_eq", .first_param = "left", .second_param = "right" },
            .{ .fn_name = "assert_bytes_eq", .first_param = "left", .second_param = "right" },
            .{ .fn_name = "assert_approx_eq", .first_param = "actual", .second_param = "expected" },
        };
        for (expected_sigs) |exp_sig| {
            var found_fn = false;
            for (test_tree.entries) |ent| {
                if (ent.kind != .fn_decl or !std.mem.eql(u8, ent.name_text, exp_sig.fn_name)) continue;
                const def_sig = try db.getDefSignature(ent.def_id);
                try std.testing.expect(def_sig.param_specs.len >= 2);
                try std.testing.expect(def_sig.param_specs[0].is_positional_only);
                try std.testing.expect(def_sig.param_specs[1].is_positional_only);
                try std.testing.expectEqualStrings(exp_sig.first_param, db.interner.get(def_sig.param_specs[0].name));
                try std.testing.expectEqualStrings(exp_sig.second_param, db.interner.get(def_sig.param_specs[1].name));
                found_fn = true;
                break;
            }
            try std.testing.expect(found_fn);
        }
    }

    // [4] `[B-T1-3]`: Indirect function-pointer parameter `var callback: fn(*mut u8)` / `AllocatorHeader`
    //     conditionally assigned an allocator vtable pointer on only one branch MUST still infer
    //     `may_panic`, `blocking_sync`, and `STACK_UNBOUNDED`:
    {
        const bt13_fid = FileId.fromInt(295);
        const bt13_src =
            \\/# `[B-T1-3]` Conditional Branch VTable Assignment to Function-Pointer Parameter Probe
            \\/#
            \\/# Ensures `FnRegionSummary` retains conservative `may_panic`, `blocking_sync`, & `STACK_UNBOUNDED`.
            \\
            \\use cx/mem.{AllocError, AllocatorHeader, Layout};
            \\
            \\// -------------------------------------- INTERNALS --------------------------------------
            \\/| Adapter matching `fn(*mut u8)` forwarding through an `AllocatorHeader.dealloc_fn` style no-op.
            \\fn vtable_byte_noop(raw_ptr: *mut u8, /) {
            \\    _ = raw_ptr;
            \\}
            \\
            \\// ------------------------------------- PUBLIC API --------------------------------------
            \\/| Conditionally overwrites `callback: fn(*mut opaque, Layout): *mut u8!AllocError` with `hdr.alloc_fn`.
            \\pub fn dispatch_cond_alloc_vtable(
            \\    var callback: fn(*mut opaque, Layout): *mut u8!AllocError,
            \\    hdr: &AllocatorHeader,
            \\    take_vtable: bool,
            \\    ctx: *mut opaque,
            \\    lay: Layout,
            \\    /,
            \\): *mut u8!AllocError {
            \\    if take_vtable {
            \\        callback = hdr.alloc_fn;
            \\    }
            \\    return callback(ctx, lay);
            \\}
            \\
            \\/| Conditionally overwrites `callback: fn(*mut u8)` on one branch only.
            \\pub fn dispatch_cond_raw_fn_ptr(
            \\    var callback: fn(*mut u8),
            \\    take_local: bool,
            \\    ptr: *mut u8,
            \\    /,
            \\) {
            \\    if take_local {
            \\        callback = vtable_byte_noop;
            \\    }
            \\    callback(ptr);
            \\}
        ++ "\n";
        try mountUserSourceIntoDb(&db, &vfs_map, bt13_fid, "src/bt13_probe.cx", bt13_src);
        _ = try db.parseCst(bt13_fid);
        _ = try db.resolveSignatures(bt13_fid);
        const bt13_tree = try db.extractItemTree(bt13_fid);

        const may_panic_bit = (corex.mir_sast.EffectCapabilityMask{ .may_panic = true }).asBits();
        const blocking_bit = (corex.mir_sast.EffectCapabilityMask{ .blocking_sync = true }).asBits();
        var checked_fn_count: usize = 0;
        for (bt13_tree.entries) |ent| {
            if (ent.kind != .fn_decl or !std.mem.startsWith(u8, ent.name_text, "dispatch_cond_")) continue;
            _ = try db.typecheckBody(ent.def_id);
            const sast_out = try db.verifySastMir(ent.def_id);
            const eff_bits = sast_out.summary.inferred_effects_bits | sast_out.summary.direct_effects_bits;
            try std.testing.expect((eff_bits & may_panic_bit) != 0);
            try std.testing.expect((eff_bits & blocking_bit) != 0);
            try std.testing.expectEqual(
                corex.mir_sast.FnRegionSummary.STACK_UNBOUNDED,
                sast_out.summary.max_subtree_bytes,
            );
            checked_fn_count += 1;
        }
        try std.testing.expectEqual(@as(usize, 2), checked_fn_count);
    }
}

test "test_phase114g_shared_db_unused_rodata_fn_table_four_tier_dce" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // Evaluating a module-level `.rodata` function-pointer table (`VEC_WRITER_VTABLE` or user `[DispatchVTable; 1]`)
    // on a shared `CompilerDb` must never leak dead-stripped non-`extern` function relocations into subsequent
    // `--dev` or `--release` compilations that do not reference that `.rodata` table:
    var ro_db = try CompilerDb.init(allocator);
    defer ro_db.deinit();
    ro_db.setTargetSpec(TargetSpec.host());
    ro_db.setSastStrict(true);
    try ro_db.setInternalCore(true);

    var ro_vfs = VfsSourceMap.init(allocator, &ro_db.interner);
    defer ro_vfs.deinit(io);
    ro_db.setVfsSourceMap(&ro_vfs);
    const ro_core = try mountCoreTreeIntoDb(allocator, io, &ro_db, &ro_vfs, 1);

    const mod_a_fid = FileId.fromInt(310);
    const mod_a_src =
        \\/# Module A: Static `.rodata` Function-Pointer Table Producer
        \\/#
        \\/# Populates `CompilerDb.rodata_pool` with a relocated function-pointer table.
        \\
        \\// ---------------------------------------- TYPES ----------------------------------------
        \\/| Single-callback dispatch table.
        \\pub struct DispatchVTable {
        \\    /| Callback computing an adjusted u32 result.
        \\    pub apply: fn(u32): u32,
        \\}
        \\
        \\// --------------------------------------- CONSTS ----------------------------------------
        \\/| Static `.rodata` dispatch table holding a relocation to `internal_apply_cb`.
        \\pub const SHARED_DISPATCH_VTABLE: [DispatchVTable; 1] = [
        \\    DispatchVTable { apply: internal_apply_cb },
        \\];
        \\
        \\// -------------------------------------- INTERNALS --------------------------------------
        \\/| Private callback referenced exclusively via `SHARED_DISPATCH_VTABLE`.
        \\fn internal_apply_cb(seed: u32, /): u32 => seed +% 41_u32;
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\/| Exercises `SHARED_DISPATCH_VTABLE` across all 4 execution tiers.
        \\pub fn main(): i32 {
        \\    let vt_ptr: *DispatchVTable = SHARED_DISPATCH_VTABLE.as_slice().as_ptr();
        \\    if vt_ptr.is_null() {
        \\        return 2;
        \\    }
        \\    let out_val: u32 = (unsafe { vt_ptr.* }).apply(1_u32);
        \\    return if out_val == 42_u32 => 0 else 1;
        \\}
    ++ "\n";
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &ro_db,
        &ro_vfs,
        mod_a_fid,
        "src/rodata_mod_a.cx",
        "rodata_mod_a",
        mod_a_src,
    );
    try runSixCombinationDifferentialCheckOnDb(
        allocator,
        io,
        &ro_db,
        &ro_vfs,
        mod_a_fid,
        &ro_core,
        "rodata_mod_a",
    );

    const mod_b_fid = FileId.fromInt(311);
    const mod_b_src =
        \\/# Module B: Independent Entrypoint on the Same `CompilerDb` (`0` `.rodata` Table References)
        \\/#
        \\/# Verifies `codegen_c` and `codegen_llvm` prune `SHARED_DISPATCH_VTABLE` from `rodata_pool`.
        \\
        \\// ---------------------------------------- MAIN -----------------------------------------
        \\/| Standalone entrypoint that does not reference `rodata_mod_a`.
        \\pub fn main(): i32 => 0;
    ++ "\n";
    try assertZeroErrorsAndZeroWarningsOnDb(
        allocator,
        &ro_db,
        &ro_vfs,
        mod_b_fid,
        "src/rodata_mod_b.cx",
        "rodata_mod_b",
        mod_b_src,
    );
    try runSixCombinationDifferentialCheckOnDb(
        allocator,
        io,
        &ro_db,
        &ro_vfs,
        mod_b_fid,
        &ro_core,
        "rodata_mod_b",
    );
}
