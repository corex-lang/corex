//! Phase 11.3 (`STD-04` Mandatory Step 1B) OS Console Shims, `get_var_buf`, `AllocTelemetryTls` & CLI Seams Suite
//!
//! Verifies all Phase 11.3 Mandatory Step 1B deliverables across host, cross-targets, and 4-tier
//! (`Pre-Opt MirVm`, `Post-Opt MirVm`, `-ofmt=c`, `LLVM`) differential execution:
//! - OS TTY/width descriptors (`PosixWinsize`, `TIOCGWINSZ`, variadic `darwin_ioctl` + `darwin_ioctl_ptr`,
//!   `Win32Coord`, `Win32SmallRect`, `Win32ConsoleScreenBufferInfo`, `win32_set_console_mode`,
//!   `win32_get_console_screen_buffer_info`) and deterministic `MirVm` virtual stdio console shims,
//! - `@no_alloc` stack-buffered `cx.env.get_var_buf` (`VarError.BufferTooSmall`, `0` heap allocations,
//!   `SimReactor` `SIM_OP_ENV_OP` integration, and static `E0306` stack-buffer escape rejection),
//! - `AllocTelemetryTls` at `@tls_alloc_state() + 256..384` (`System` + `Arena` + `Pool` live/peak/cumulative
//!   metering, `SimFault` countdown OOM injection across both `System` and `Arena` slabs, and `exempt_depth`
//!   isolation around lazy TLS scratch arenas and `StdioSlab`),
//! - `corex test` (`13` alphabetical `TEST_FLAGS`) and `corex bench` (`8` alphabetical `BENCH_FLAGS`,
//!   default `--release`, bare Stage-0 harness preservation, and synthesized VFS `.cx` test/bench runners).

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const DiagnosticCode = corex.DiagnosticCode;
const TargetSpec = corex.TargetSpec;
const router = corex.router;

// ---------------------------------------- TYPES ----------------------------------------

/// Mounted `FileId` handles for `core/**/*.cx` and `stdlib/cx/*.cx`.
const MountedStdBundle = struct {
    /// Fixed storage for all mounted `core` and `stdlib/cx` `FileId`s.
    storage: [CORE_MODULE_PATHS.len + CX_STDLIB_PATHS.len]FileId = undefined,
    /// Active mounted file count.
    count: usize = 0,

    /// Returns the active slice of mounted `FileId`s for `extra_file_ids`.
    fn asSlice(self: *const MountedStdBundle) []const FileId {
        return self.storage[0..self.count];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core` source file paths in deterministic module order (`14` files).
const CORE_MODULE_PATHS = [_][]const u8{
    "core/root.cx",
    "core/primitives.cx",
    "core/mem.cx",
    "core/atomic.cx",
    "core/simd.cx",
    "core/panic.cx",
    "core/runtime.cx",
    "core/sys/mod.cx",
    "core/sys/linux.cx",
    "core/sys/macos.cx",
    "core/sys/windows.cx",
    "core/sys/wasi.cx",
    "core/ffi.cx",
    "core/async.cx",
};

/// Canonical mounted `stdlib/cx/` source file paths (`20` files).
const CX_STDLIB_PATHS = [_][]const u8{
    "stdlib/cx/mod.cx",
    "stdlib/cx/async.cx",
    "stdlib/cx/bench.cx",
    "stdlib/cx/cli.cx",
    "stdlib/cx/col.cx",
    "stdlib/cx/crypto.cx",
    "stdlib/cx/env.cx",
    "stdlib/cx/fs.cx",
    "stdlib/cx/http.cx",
    "stdlib/cx/io.cx",
    "stdlib/cx/math.cx",
    "stdlib/cx/mem.cx",
    "stdlib/cx/net.cx",
    "stdlib/cx/path.cx",
    "stdlib/cx/process.cx",
    "stdlib/cx/serde.cx",
    "stdlib/cx/str.cx",
    "stdlib/cx/sync.cx",
    "stdlib/cx/test.cx",
    "stdlib/cx/time.cx",
};

/// Atomic scratch directory sequence counter for parallel test isolation.
var next_tmp_seq: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

/// Returns `true` if `sink` contains at least one diagnostic matching `code`.
fn hasDiagnosticCode(sink: *const DiagnosticSink, code: DiagnosticCode) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (diag_item.code == code) return true;
    }
    return false;
}

/// Normalizes CRLF line endings to LF so in-memory `CompilerDb` inputs stay OS-agnostic.
fn normalizeLfAlloc(allocator: std.mem.Allocator, raw_bytes: []const u8) ![]u8 {
    var out_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    errdefer out_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') out_buf.appendAssumeCapacity(byte_val);
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Collects all parse, signature, body, comptime, and SAST diagnostics for `fid` into `out_sink`.
fn collectAllDiagnostics(db: *CompilerDb, fid: FileId, out_sink: *DiagnosticSink) !void {
    const parsed = try db.parseCst(fid);
    for (parsed.diagnostics.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
    _ = try db.resolveSignatures(fid);
    if (db.getSignatureDiagnostics(fid)) |sig_sink| {
        for (sig_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
    }
    for ((try db.extractItemTree(fid)).entries) |entry| {
        _ = try db.typecheckBody(entry.def_id);
        if (db.getBodyDiagnostics(entry.def_id)) |body_sink| {
            for (body_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
        }
        _ = try db.verifySastMir(entry.def_id);
        if (db.getSastDiagnostics(entry.def_id)) |sast_sink| {
            for (sast_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
        }
        if (entry.kind == .const_decl or entry.kind == .extern_block) {
            _ = db.evalComptimeDef(entry.def_id) catch {};
            if (db.getComptimeDiagnostics(entry.def_id)) |ct_sink| {
                for (ct_sink.diagnostics.items) |diag_item| _ = try out_sink.emit(diag_item);
            }
        }
    }
}

/// Mounts all 14 `core/**/*.cx` and (optionally) 16 `stdlib/cx/*.cx` files into `db`.
fn mountStdBundleIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    include_cx_stdlib: bool,
) !MountedStdBundle {
    var bundle = MountedStdBundle{};
    for (CORE_MODULE_PATHS, 0..) |rel_path, idx| {
        const fid = FileId.fromInt(@intCast(1 + idx));
        const raw = try std.Io.Dir.cwd().readFileAlloc(io, rel_path, allocator, .limited(1024 * 1024));
        defer allocator.free(raw);
        const src = try normalizeLfAlloc(allocator, raw);
        defer allocator.free(src);
        _ = try db.setInput(fid, src, .high);
        try db.setFilePath(fid, rel_path);
        try db.setFilePackageId(fid, .std_core);
        try db.symbol_table.markCoreKernelFile(fid);
        bundle.storage[bundle.count] = fid;
        bundle.count += 1;
    }

    const core_root_fid = bundle.storage[0];
    try db.bindExternalModule(core_root_fid, "primitives", bundle.storage[1]);
    try db.bindExternalModule(core_root_fid, "mem", bundle.storage[2]);
    try db.bindExternalModule(core_root_fid, "atomic", bundle.storage[3]);
    try db.bindExternalModule(core_root_fid, "simd", bundle.storage[4]);
    try db.bindExternalModule(core_root_fid, "panic", bundle.storage[5]);
    try db.bindExternalModule(core_root_fid, "runtime", bundle.storage[6]);
    const sys_mod_fid = bundle.storage[7];
    try db.bindExternalModule(core_root_fid, "sys", sys_mod_fid);
    try db.bindExternalModule(sys_mod_fid, "linux", bundle.storage[8]);
    try db.bindExternalModule(sys_mod_fid, "macos", bundle.storage[9]);
    try db.bindExternalModule(sys_mod_fid, "windows", bundle.storage[10]);
    try db.bindExternalModule(sys_mod_fid, "wasi", bundle.storage[11]);
    try db.bindExternalModule(core_root_fid, "ffi", bundle.storage[12]);
    try db.bindExternalModule(core_root_fid, "async", bundle.storage[13]);
    try db.registerRootModule("core", core_root_fid);

    if (!include_cx_stdlib) {
        try db.registerRootModule("cx", core_root_fid);
        return bundle;
    }

    const cx_base = bundle.count;
    for (CX_STDLIB_PATHS, 0..) |rel_path, idx| {
        const fid = FileId.fromInt(@intCast(30 + idx));
        const raw = try std.Io.Dir.cwd().readFileAlloc(io, rel_path, allocator, .limited(2 * 1024 * 1024));
        defer allocator.free(raw);
        const src = try normalizeLfAlloc(allocator, raw);
        defer allocator.free(src);
        _ = try db.setInput(fid, src, .high);
        try db.setFilePath(fid, rel_path);
        try db.setFilePackageId(fid, .std_core);
        bundle.storage[bundle.count] = fid;
        bundle.count += 1;
    }

    const cx_mod_fid = bundle.storage[cx_base];
    const submod_names = [_][]const u8{
        "async", "bench", "cli",  "col",     "crypto", "env", "fs",   "http", "io",   "math",
        "mem",   "net",   "path", "process", "serde",  "str", "sync", "test", "time",
    };
    for (submod_names, 0..) |sub_name, sub_i| {
        try db.bindExternalModule(cx_mod_fid, sub_name, bundle.storage[cx_base + 1 + sub_i]);
    }
    try db.registerCxStdlibPreludeRoot(cx_mod_fid);
    return bundle;
}

/// Runs `user_source` through `diff_oracle.runFourTierDiffOracleOnDb` and asserts 4-tier parity + exit `0`.
fn expectFourTierZeroExit(
    allocator: std.mem.Allocator,
    io: std.Io,
    environ_map: ?*const std.process.Environ.Map,
    is_internal_core: bool,
    user_source: []const u8,
) !void {
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setEmbedIo(io);
    if (is_internal_core) {
        try db.setInternalCore(true);
    }
    const mounted = try mountStdBundleIntoDb(allocator, io, &db, true);

    const user_fid = FileId.fromInt(200);
    _ = try db.setInput(user_fid, user_source, .low);
    try db.setFilePath(user_fid, "step1b_harness.cx");
    try db.setFilePackageId(user_fid, .root);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, user_fid, &sink);
    if (sink.hasErrors()) {
        for (sink.diagnostics.items) |diag_item| {
            std.debug.print("[step1b diag] {s}: {s}\n", .{ @tagName(diag_item.code), diag_item.message });
        }
        return error.TestExpectedEqual;
    }

    var report = try corex.diff_oracle.runFourTierDiffOracleOnDb(allocator, &db, user_fid, .{
        .io = io,
        .environ_map = environ_map,
        .extra_file_ids = mounted.asSlice(),
        .comptime_step_limit = 50_000_000,
        .diagnostic_sink = &sink,
    });
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("4-Tier Diff Mismatch:\n{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i32, 0), report.outcomes[0].exit_code);
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_step1b_os_tty_winsize_layouts_and_mir_vm_console_shims" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Cross-target `comptime` layout & ABI verification across Linux, macOS, and Windows:
    const cross_checks = [_]struct {
        target: TargetSpec,
        source: []const u8,
    }{
        .{
            .target = TargetSpec.X86_64_LINUX_GNU,
            .source =
            \\use core.sys.linux.{PosixWinsize, TIOCGWINSZ, linux_ioctl_ptr};
            \\comptime {
            \\    @compile_assert(@size_of[PosixWinsize]() == 8_usize, "Linux PosixWinsize must be 8 B");
            \\    @compile_assert(@align_of[PosixWinsize]() == 2_usize, "Linux PosixWinsize align must be 2 B");
            \\    @compile_assert(TIOCGWINSZ == 0x5413_u64, "Linux TIOCGWINSZ must be 0x5413");
            \\}
            \\pub fn probe_linux(fd: i32) -> i32 {
            \\    var ws = PosixWinsize.default();
            \\    unsafe { linux_ioctl_ptr(fd, TIOCGWINSZ, &raw mut ws as *mut opaque) }
            \\}
            ++ "\n",
        },
        .{
            .target = TargetSpec.AARCH64_APPLE_DARWIN,
            .source =
            \\use core.sys.macos.{PosixWinsize, TIOCGWINSZ, darwin_ioctl, darwin_ioctl_ptr};
            \\comptime {
            \\    @compile_assert(@size_of[PosixWinsize]() == 8_usize, "macOS PosixWinsize must be 8 B");
            \\    @compile_assert(@align_of[PosixWinsize]() == 2_usize, "macOS PosixWinsize align must be 2 B");
            \\    @compile_assert(TIOCGWINSZ == 0x4008_7468_u64, "macOS TIOCGWINSZ must be 0x40087468");
            \\}
            \\pub fn probe_macos(fd: i32) -> i32 {
            \\    var ws = PosixWinsize.default();
            \\    let rc_ptr = unsafe { darwin_ioctl_ptr(fd, TIOCGWINSZ, &raw mut ws as *mut opaque) };
            \\    let rc_var = unsafe { darwin_ioctl(fd, TIOCGWINSZ, &raw mut ws as *mut opaque) };
            \\    rc_ptr + rc_var
            \\}
            ++ "\n",
        },
        .{
            .target = TargetSpec.X86_64_WINDOWS_MSVC,
            .source =
            \\use core.sys.windows.{
            \\    DISABLE_NEWLINE_AUTO_RETURN, ENABLE_VIRTUAL_TERMINAL_PROCESSING, STD_OUTPUT_HANDLE,
            \\    Win32ConsoleScreenBufferInfo, Win32Coord, Win32SmallRect, win32_get_console_screen_buffer_info,
            \\    win32_get_std_handle, win32_set_console_mode,
            \\};
            \\comptime {
            \\    @compile_assert(@size_of[Win32Coord]() == 4_usize, "Win32Coord must be 4 B");
            \\    @compile_assert(@size_of[Win32SmallRect]() == 8_usize, "Win32SmallRect must be 8 B");
            \\    @compile_assert(@size_of[Win32ConsoleScreenBufferInfo]() == 22_usize, "CSBI must be 22 B");
            \\    @compile_assert(@align_of[Win32ConsoleScreenBufferInfo]() == 2_usize, "CSBI align must be 2 B");
            \\    @compile_assert(ENABLE_VIRTUAL_TERMINAL_PROCESSING == 0x0004_u32, "VT flag must be 0x0004");
            \\    @compile_assert(DISABLE_NEWLINE_AUTO_RETURN == 0x0008_u32, "Auto-return flag must be 0x0008");
            \\}
            \\pub fn probe_win() -> i32 {
            \\    var csbi = Win32ConsoleScreenBufferInfo.default();
            \\    let out_h = unsafe { win32_get_std_handle(STD_OUTPUT_HANDLE) };
            \\    let ok_mode = unsafe { win32_set_console_mode(out_h, ENABLE_VIRTUAL_TERMINAL_PROCESSING) };
            \\    let ok_csbi = unsafe { win32_get_console_screen_buffer_info(out_h, &raw mut csbi) };
            \\    ok_mode + ok_csbi
            \\}
            ++ "\n",
        },
    };

    for (cross_checks) |chk| {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(chk.target);
        try db.setInternalCore(true);
        db.setSastStrict(true);
        _ = try mountStdBundleIntoDb(allocator, io, &db, false);

        const fid = FileId.fromInt(210);
        _ = try db.setInput(fid, chk.source, .low);
        try db.setFilePath(fid, "tty_target_probe.cx");
        try db.setFilePackageId(fid, .root);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, fid, &sink);
        for (sink.diagnostics.items) |diag_item| {
            std.debug.print("[tty cross diag] {s}: {s}\n", .{ @tagName(diag_item.code), diag_item.message });
        }
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);
    }

    // [2] 4-tier `MirVm` vs C99 vs LLVM virtual-stdio console determinism on host OS:
    const host_console_prog =
        \\@cfg(os == "windows")
        \\use core.sys.windows.{
        \\    ENABLE_VIRTUAL_TERMINAL_PROCESSING, STD_OUTPUT_HANDLE, Win32ConsoleScreenBufferInfo,
        \\    win32_get_console_screen_buffer_info, win32_get_last_error, win32_get_std_handle,
        \\    win32_set_console_mode,
        \\};
        \\@cfg(os == "linux")
        \\use core.sys.linux.{PosixWinsize, TIOCGWINSZ, linux_errno_value, linux_ioctl_ptr};
        \\@cfg(os == "macos")
        \\use core.sys.macos.{PosixWinsize, TIOCGWINSZ, darwin_errno_value, darwin_ioctl_ptr};
        \\
        \\@cfg(os == "windows")
        \\fn verify_virtual_stdio() -> i32 {
        \\    let out_h = unsafe { win32_get_std_handle(STD_OUTPUT_HANDLE) };
        \\    var csbi = Win32ConsoleScreenBufferInfo.default();
        \\    let rc_csbi = unsafe { win32_get_console_screen_buffer_info(out_h, &raw mut csbi) };
        \\    let err_csbi = unsafe { win32_get_last_error() };
        \\    let rc_mode = unsafe { win32_set_console_mode(out_h, ENABLE_VIRTUAL_TERMINAL_PROCESSING) };
        \\    let err_mode = unsafe { win32_get_last_error() };
        \\    if rc_csbi != 0 or rc_mode != 0 { return 10; }
        \\    if err_csbi != 6_u32 or err_mode != 6_u32 { return 11; }
        \\    0
        \\}
        \\
        \\@cfg(os == "linux")
        \\fn verify_virtual_stdio() -> i32 {
        \\    var ws = PosixWinsize.default();
        \\    let rc = unsafe { linux_ioctl_ptr(1, TIOCGWINSZ, &raw mut ws as *mut opaque) };
        \\    let err_no = unsafe { linux_errno_value() };
        \\    if rc != -1 or err_no != 25 { return 20; }
        \\    0
        \\}
        \\
        \\@cfg(os == "macos")
        \\fn verify_virtual_stdio() -> i32 {
        \\    var ws = PosixWinsize.default();
        \\    let rc = unsafe { darwin_ioctl_ptr(1, TIOCGWINSZ, &raw mut ws as *mut opaque) };
        \\    let err_no = unsafe { darwin_errno_value() };
        \\    if rc != -1 or err_no != 25 { return 30; }
        \\    0
        \\}
        \\
        \\pub fn main() -> i32 {
        \\    verify_virtual_stdio()
        \\}
    ++ "\n";
    try expectFourTierZeroExit(allocator, io, null, true, host_console_prog);
}

test "test_step1b_env_get_var_buf_zero_alloc_sim_and_e0306_escape_guard" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const seq = next_tmp_seq.fetchAdd(1, .monotonic);
    const tmp_dir = try std.fmt.allocPrint(allocator, ".zig-cache/step1b_env_tmp_{d}", .{seq});
    defer allocator.free(tmp_dir);
    std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};
    defer std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};
    try std.Io.Dir.cwd().createDirPath(io, tmp_dir);

    // [1] 4-tier `get_var_buf` verification with `alloc_seq == 0` (`0` heap allocations):
    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("HOME", tmp_dir);
    try env_map.put("USERPROFILE", tmp_dir);
    try env_map.put("LOCALAPPDATA", tmp_dir);
    try env_map.put("APPDATA", tmp_dir);
    try env_map.put("TMPDIR", tmp_dir);
    try env_map.put("TEMP", tmp_dir);
    try env_map.put("TMP", tmp_dir);
    if (builtin.os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
    }
    try env_map.put("COREX_STEP1B_TOKEN", "monochrome_42");

    const env_prog =
        \\use cx.env.{VarError, get_var_buf, remove_var, set_var};
        \\use cx.mem.{disable_alloc_telemetry, enable_alloc_telemetry, reset_alloc_telemetry, snapshot_alloc_telemetry};
        \\use cx.str.format_into;
        \\
        \\pub fn main() -> i32 {
        \\    _ = unsafe { set_var("COREX_STEP1B_TOKEN", "monochrome_42") }.ok();
        \\    defer { _ = unsafe { remove_var("COREX_STEP1B_TOKEN") }.ok(); };
        \\
        \\    reset_alloc_telemetry();
        \\    enable_alloc_telemetry();
        \\    defer disable_alloc_telemetry();
        \\
        \\    var buf: [u8; 64] = [0_u8; 64];
        \\    match get_var_buf("COREX_STEP1B_TOKEN", &mut buf) {
        \\        .Ok(val) => {
        \\            if val != "monochrome_42" { return 1; }
        \\        },
        \\        .Err(_) => return 2,
        \\    }
        \\
        \\    var tiny: [u8; 4] = [0_u8; 4];
        \\    match get_var_buf("COREX_STEP1B_TOKEN", &mut tiny) {
        \\        .Err(.BufferTooSmall) => {},
        \\        _ => return 3,
        \\    }
        \\
        \\    var disp_buf: [u8; 64] = [0_u8; 64];
        \\    let err_val = VarError.BufferTooSmall;
        \\    match format_into(&mut disp_buf, f"{err_val}") {
        \\        .Ok(msg) => {
        \\            if msg != "environment variable buffer too small" { return 4; }
        \\        },
        \\        .Err(_) => return 5,
        \\    }
        \\
        \\    match get_var_buf("COREX_STEP1B_MISSING_KEY_9999", &mut buf) {
        \\        .Err(.NotPresent) => {},
        \\        _ => return 6,
        \\    }
        \\    match get_var_buf("", &mut buf) {
        \\        .Err(.InvalidName) => {},
        \\        _ => return 7,
        \\    }
        \\    match get_var_buf("BAD=KEY", &mut buf) {
        \\        .Err(.InvalidName) => {},
        \\        _ => return 8,
        \\    }
        \\
        \\    let stats = snapshot_alloc_telemetry();
        \\    if stats.alloc_seq != 0_u64 or stats.cumulative_allocs != 0_u64 {
        \\        return 9;
        \\    }
        \\    0
        \\}
    ++ "\n";
    try expectFourTierZeroExit(allocator, io, &env_map, false, env_prog);

    // [2] Negative compile-fail regression ensuring stack-borrowed `get_var_buf` slice escape triggers `E0306`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        _ = try mountStdBundleIntoDb(allocator, io, &db, true);

        const bad_escape_src =
            \\use cx.env.{VarError, get_var_buf};
            \\
            \\pub fn leak_stack_env() -> str!VarError {
            \\    var local_buf: [u8; 64] = [0_u8; 64];
            \\    get_var_buf("PATH", &mut local_buf)
            \\}
        ++ "\n";
        const bad_fid = FileId.fromInt(220);
        _ = try db.setInput(bad_fid, bad_escape_src, .low);
        try db.setFilePath(bad_fid, "bad_env_escape.cx");
        try db.setFilePackageId(bad_fid, .root);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, bad_fid, &sink);
        try std.testing.expect(sink.hasErrors());
        try std.testing.expect(hasDiagnosticCode(&sink, .e0306_region_escape_violation));
    }
}

test "test_step1b_alloc_telemetry_tls_bench_meter_sim_fault_and_exemptions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const telemetry_prog =
        \\use cx.col.Vec;
        \\use cx.io.print;
        \\use cx.mem.{
        \\    ALLOC_SOURCE_ARENA_SLAB, ALLOC_SOURCE_SYSTEM, Arena, Layout, Pool, System,
        \\    configure_sim_fault_allocator, disable_alloc_telemetry, enable_alloc_telemetry,
        \\    reset_alloc_telemetry, snapshot_alloc_telemetry, with_scratch,
        \\};
        \\
        \\@repr(C)
        \\struct HookCapture {
        \\    calls: u64 = 0,
        \\    sys_events: u64 = 0,
        \\    slab_events: u64 = 0,
        \\    last_size: usize = 0,
        \\}
        \\
        \\fn record_alloc_hook(ctx_ptr: *mut opaque, source: u8, _seq: u64, byte_len: usize) -> bool {
        \\    let cap_ptr = ctx_ptr as *mut HookCapture;
        \\    if cap_ptr.is_null() { return false; }
        \\    unsafe {
        \\        let cap = &mut cap_ptr.*;
        \\        cap.calls = cap.calls +% 1_u64;
        \\        cap.last_size = byte_len;
        \\        if source == ALLOC_SOURCE_SYSTEM {
        \\            cap.sys_events = cap.sys_events +% 1_u64;
        \\        } else if source == ALLOC_SOURCE_ARENA_SLAB {
        \\            cap.slab_events = cap.slab_events +% 1_u64;
        \\        }
        \\    }
        \\    false
        \\}
        \\
        \\pub fn main() -> i32 {
        \\    // [A] Off mode fast-path does not advance `alloc_seq`:
        \\    reset_alloc_telemetry();
        \\    {
        \\        var pre_vec = Vec[u64].new();
        \\        pre_vec.push(11_u64);
        \\    }
        \\    if snapshot_alloc_telemetry().alloc_seq != 0_u64 { return 10; }
        \\
        \\    // [B] `BenchMeter` mode; lazy TLS `with_scratch` & `StdioSlab` are exempt:
        \\    enable_alloc_telemetry();
        \\    let scratch_val = with_scratch(|scratch| -> usize {
        \\        let slice = scratch.alloc_slice[u64](8);
        \\        slice.len()
        \\    });
        \\    if scratch_val != 8_usize { return 11; }
        \\    print("");
        \\    let after_exempt = snapshot_alloc_telemetry();
        \\    if after_exempt.alloc_seq != 0_u64 or after_exempt.live_arena_slabs != 0_u64 {
        \\        return 12;
        \\    }
        \\
        \\    // [C] `System` heap (`Vec[u64]`) + `Arena` slab/bypass + `Pool` live/peak accounting:
        \\    {
        \\        var nums = Vec[u64].with_capacity(16);
        \\        nums.push(1_u64);
        \\        nums.push(2_u64);
        \\        nums.reserve(128);
        \\        let mid = snapshot_alloc_telemetry();
        \\        if mid.live_system_blocks == 0_u64 or mid.live_bytes == 0_u64 { return 13; }
        \\    }
        \\    let post_vec = snapshot_alloc_telemetry();
        \\    if post_vec.live_system_blocks != 0_u64 or post_vec.live_bytes != 0_u64 { return 14; }
        \\    if post_vec.peak_live_bytes == 0_u64 or post_vec.cumulative_allocs == 0_u64 { return 15; }
        \\
        \\    {
        \\        var arena = Arena.with_capacity(4096) catch return 16;
        \\        let _s1 = arena.alloc_slice[u8](2048);
        \\        let _s2 = arena.alloc_slice[u8](8192);
        \\        let _bypass = arena.alloc_slice[u8](2 * 1024 * 1024);
        \\        let mid_a = snapshot_alloc_telemetry();
        \\        if mid_a.live_arena_slabs < 2_u64 {
        \\            own arena.release();
        \\            return 16;
        \\        }
        \\        own arena.release();
        \\    }
        \\    if snapshot_alloc_telemetry().live_arena_slabs != 0_u64 { return 17; }
        \\
        \\    {
        \\        var pool = Pool[u64].new();
        \\        let slot_ptr = pool.alloc(99_u64);
        \\        if snapshot_alloc_telemetry().live_arena_slabs != 1_u64 {
        \\            pool.free(own slot_ptr);
        \\            own pool.release();
        \\            return 18;
        \\        }
        \\        pool.free(own slot_ptr);
        \\        own pool.release();
        \\    }
        \\    if snapshot_alloc_telemetry().live_arena_slabs != 0_u64 { return 19; }
        \\    disable_alloc_telemetry();
        \\
        \\    // [D] `SimFault` countdown OOM injection across BOTH `System` and `Arena` slabs:
        \\    var cap = HookCapture { .. };
        \\    reset_alloc_telemetry();
        \\    configure_sim_fault_allocator(
        \\        0_u64,
        \\        hook_ctx: &raw mut cap as *mut opaque,
        \\        on_alloc_event: .Some(record_alloc_hook),
        \\    );
        \\    let blk_layout = Layout.of[[u64; 8]]();
        \\    match System.handle().alloc(blk_layout) {
        \\        .Err(.OutOfMemory) => {},
        \\        .Ok(leaked) => {
        \\            System.handle().dealloc(leaked, blk_layout);
        \\            return 20;
        \\        },
        \\        .Err(_) => return 20,
        \\    }
        \\    if cap.sys_events != 1_u64 { return 21; }
        \\
        \\    reset_alloc_telemetry();
        \\    configure_sim_fault_allocator(
        \\        1_u64,
        \\        hook_ctx: &raw mut cap as *mut opaque,
        \\        on_alloc_event: .Some(record_alloc_hook),
        \\    );
        \\    configure_sim_fault_allocator(1_u64);
        \\    match Arena.with_capacity(4096_usize) {
        \\        .Ok(var ok_arena) => {
        \\            // Allocation #0 (`64 KiB` initial slab) succeeded; two `24 KB` slices fit, 3rd overflows to slab #1 -> OOM:
        \\            let _f1 = ok_arena.alloc_slice[u8](24_000);
        \\            let _f2 = ok_arena.alloc_slice[u8](24_000);
        \\            match ok_arena.try_alloc_slice[u8](24_000) {
        \\                .Err(.OutOfMemory) => {},
        \\                .Ok(_) => {
        \\                    own ok_arena.release();
        \\                    return 22;
        \\                },
        \\                .Err(_) => {
        \\                    own ok_arena.release();
        \\                    return 22;
        \\                },
        \\            }
        \\            own ok_arena.release();
        \\        },
        \\        .Err(_) => return 23,
        \\    }
        \\    // [E] `[M-02]` Unmetered `Arena` (`is_metered == 0`) bypass rewind & `release` never underflow live metered slabs:
        \\    reset_alloc_telemetry();
        \\    disable_alloc_telemetry();
        \\    var unmetered_arena = Arena.with_capacity(4096_usize) catch return 26;
        \\    let pre_cp = unmetered_arena.checkpoint();
        \\    let _unmetered_bypass = unmetered_arena.alloc_slice[u8](128_000);
        \\    enable_alloc_telemetry();
        \\    var metered_arena = Arena.with_capacity(4096_usize) catch {
        \\        own unmetered_arena.release();
        \\        return 27;
        \\    };
        \\    let _metered_slice = metered_arena.alloc_slice[u8](512);
        \\    unmetered_arena.restore(pre_cp);
        \\    own unmetered_arena.release();
        \\    if snapshot_alloc_telemetry().live_arena_slabs != 1_u64 {
        \\        own metered_arena.release();
        \\        return 28;
        \\    }
        \\    own metered_arena.release();
        \\    disable_alloc_telemetry();
        \\    if snapshot_alloc_telemetry().live_arena_slabs != 0_u64 { return 29; }
        \\    0
        \\}
    ++ "\n";
    try expectFourTierZeroExit(allocator, io, null, false, telemetry_prog);
}

test "test_step1b_cli_test_and_bench_flags_help_and_synthesized_runners" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `parseArgs`, typo hints, and default `--release` mode on `corex bench`:
    {
        try std.testing.expectEqual(@as(usize, 13), router.TEST_FLAGS.len);
        try std.testing.expectEqual(@as(usize, 8), router.BENCH_FLAGS.len);
        try std.testing.expectEqualStrings("--check-determinism", router.suggestFlagForSubcommand("--check-determinsm", .@"test").?);
        try std.testing.expectEqualStrings("--update-snapshots", router.suggestFlagForSubcommand("--update-snapshot", .@"test").?);
        try std.testing.expectEqualStrings("-u", router.suggestFlagForSubcommand("-u", .@"test").?);
        try std.testing.expectEqualStrings("--warmup-ms", router.suggestFlagForSubcommand("--warmup-m", .bench).?);
        try std.testing.expectEqualStrings("--save-baseline", router.suggestFlagForSubcommand("--save-baselin", .bench).?);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        const parsed_test = try router.parseArgs(&.{
            "test",
            "--check-determinism",
            "--filter=env",
            "--fuzz-max-len=2048",
            "--fuzz-runs=500",
            "--fuzz-shrink-time=1500",
            "--fuzz-time=3000",
            "--fuzz-timeout=250",
            "-j",
            "4",
            "--seed=0x1234",
            "--sim-seeds=10",
            "--sim-strict",
            "-u",
            "suite.cx",
        }, &sink);
        try std.testing.expect(!sink.hasErrors());
        const t_exec = parsed_test.action.execute_subcommand;
        try std.testing.expect(!t_exec.is_release_mode);
        try std.testing.expect(t_exec.is_fuzz_enabled);
        try std.testing.expect(t_exec.is_check_determinism);
        try std.testing.expect(t_exec.is_sim_mode);
        try std.testing.expect(t_exec.is_sim_strict);
        try std.testing.expect(t_exec.is_update_snapshots);
        try std.testing.expectEqualStrings("env", t_exec.test_filter.?);
        try std.testing.expectEqual(@as(u32, 4), t_exec.test_jobs.?);
        try std.testing.expectEqual(@as(u64, 0x1234), t_exec.sim_seed.?);
        try std.testing.expectEqual(@as(u32, 10), t_exec.sim_seeds.?);
        try std.testing.expectEqual(@as(usize, 2048), t_exec.fuzz_max_len.?);
        try std.testing.expectEqual(@as(u64, 500), t_exec.fuzz_runs.?);
        try std.testing.expectEqual(@as(u64, 1500), t_exec.fuzz_shrink_time_ms.?);
        try std.testing.expectEqual(@as(u64, 3000), t_exec.fuzz_time_ms.?);
        try std.testing.expectEqual(@as(u64, 250), t_exec.fuzz_timeout_ms.?);

        const parsed_bench_default = try router.parseArgs(&.{
            "bench",
            "--baseline=v1",
            "--filter=hash",
            "--format=json",
            "--measurement-ms=400",
            "--min-iters=8",
            "--sample-count=50",
            "--save-baseline=v2",
            "--warmup-ms=100",
            "perf.cx",
        }, &sink);
        try std.testing.expect(!sink.hasErrors());
        const b_exec = parsed_bench_default.action.execute_subcommand;
        try std.testing.expect(b_exec.is_release_mode);
        try std.testing.expectEqualStrings("v1", b_exec.bench_baseline.?);
        try std.testing.expectEqualStrings("hash", b_exec.bench_filter.?);
        try std.testing.expectEqual(router.BenchReportFormat.json, b_exec.bench_format);
        try std.testing.expectEqual(@as(u64, 400), b_exec.bench_measurement_ms.?);
        try std.testing.expectEqual(@as(u64, 8), b_exec.bench_min_iters.?);
        try std.testing.expectEqual(@as(u32, 50), b_exec.bench_sample_count.?);
        try std.testing.expectEqualStrings("v2", b_exec.bench_save_baseline.?);
        try std.testing.expectEqual(@as(u64, 100), b_exec.bench_warmup_ms.?);

        const parsed_bench_dev = try router.parseArgs(&.{ "bench", "--dev", "perf.cx" }, &sink);
        try std.testing.expect(!sink.hasErrors());
        try std.testing.expect(!parsed_bench_dev.is_release_mode);
    }

    // [2] Bare `corex bench` (outside any `corex.toml` project) preserves Stage-0 `runDefaultPhase0Suite`:
    {
        var out_buf: [16384]u8 = undefined;
        var err_buf: [4096]u8 = undefined;
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const bare_bench_rc = try router.runCli(allocator, io, null, &.{ "--color=never", "bench" }, &out_w, &err_w);
        try std.testing.expectEqual(@as(u8, 0), bare_bench_rc);
        try std.testing.expect(out_w.buffered().len > 0);
    }

    // [3] Synthesized `__corex_test_runner.cx` & `__corex_bench_runner.cx` E2E execution (without `fn main`):
    const seq = next_tmp_seq.fetchAdd(1, .monotonic);
    const scratch_dir = try std.fmt.allocPrint(allocator, ".zig-cache/step1b_cli_runner_{d}", .{seq});
    defer allocator.free(scratch_dir);
    std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};
    defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};
    try std.Io.Dir.cwd().createDirPath(io, scratch_dir);

    const home_dir = try std.fmt.allocPrint(allocator, "{s}/home", .{scratch_dir});
    defer allocator.free(home_dir);
    try std.Io.Dir.cwd().createDirPath(io, home_dir);

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);
    try env_map.put("HOME", home_dir);
    try env_map.put("USERPROFILE", home_dir);
    try env_map.put("LOCALAPPDATA", home_dir);
    try env_map.put("APPDATA", home_dir);
    try env_map.put("TMPDIR", home_dir);
    try env_map.put("TEMP", home_dir);
    try env_map.put("TMP", home_dir);
    if (builtin.os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
    }

    const lib_test_path = try std.fmt.allocPrint(allocator, "{s}/lib_tests.cx", .{scratch_dir});
    defer allocator.free(lib_test_path);
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = lib_test_path,
        .data =
        \\@derive(Copy, Default, Arbitrary)
        \\struct SampleInput {
        \\    a: i32 = 7,
        \\    b: i32 = 35,
        \\}
        \\
        \\test "sync addition" {
        \\    if 19 + 23 != 42 { unreachable }
        \\}
        \\
        \\test "fallible check" -> unit!i32 {
        \\    if 6 * 7 != 42 { return .Err(1); }
        \\    .Ok({})
        \\}
        \\
        \\async test "async yield check" -> unit!i32 {
        \\    cx.async.yield_now().await;
        \\    .Ok({})
        \\}
        \\
        \\test "raw fuzz bytes seed" (data: &[u8]) {
        \\    if data.len() > 1024_usize { unreachable }
        \\}
        \\
        \\test "typed property input" (inp: SampleInput) {
        \\    if inp.a *% 1_i32 != inp.a or inp.b *% 1_i32 != inp.b { unreachable }
        \\}
        \\
        \\test r#"raw "quoted" name"# {
        \\    if 21 * 2 != 42 { unreachable }
        \\}
        \\
        \\@cfg(test)
        \\@test(ignore: true)
        \\test "cfg_and_ignored_trap_test" {
        \\    unreachable
        \\}
        \\
        \\@test(ignore: true)
        \\test "ignored trap test" {
        \\    unreachable
        \\}
        ++ "\n",
    });

    // Host native execution + `--filter` + `--sim --check-determinism` + `--diff-backends`:
    var out_buf: [8192]u8 = undefined;
    var err_buf: [8192]u8 = undefined;
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_host = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", lib_test_path },
            &out_w,
            &err_w,
        );
        if (rc_host != 0) std.debug.print("host test stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_host);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "(6 passed)") != null);
    }
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_filt = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", "--filter=raw \"quoted\" name", lib_test_path },
            &out_w,
            &err_w,
        );
        try std.testing.expectEqual(@as(u8, 0), rc_filt);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "(1 passed)") != null);
    }
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_sim = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", "--sim", "--seed=0xBEEF", "--sim-seeds=3", "--check-determinism", lib_test_path },
            &out_w,
            &err_w,
        );
        if (rc_sim != 0) std.debug.print("sim test stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_sim);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "(6 passed)") != null);
    }
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_diff = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", "--diff-backends", lib_test_path },
            &out_w,
            &err_w,
        );
        if (rc_diff != 0) std.debug.print("diff test stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_diff);
    }

    // Failing fallible `test` returns non-zero exit code:
    const fail_test_path = try std.fmt.allocPrint(allocator, "{s}/failing_test.cx", .{scratch_dir});
    defer allocator.free(fail_test_path);
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = fail_test_path,
        .data = "test \"must fail\" -> unit!i32 {\n    .Err(9)\n}\n",
    });
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_fail = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "test", "--sim", fail_test_path },
            &out_w,
            &err_w,
        );
        try std.testing.expect(rc_fail != 0);
    }

    // Synthesized `__corex_bench_runner.cx` execution (`--format=json` & `--diff-backends`):
    const bench_file_path = try std.fmt.allocPrint(allocator, "{s}/micro_bench.cx", .{scratch_dir});
    defer allocator.free(bench_file_path);
    try std.Io.Dir.cwd().writeFile(io, .{
        .sub_path = bench_file_path,
        .data =
        \\bench "xor fold" (bencher: &mut Bencher) {
        \\    _ = bencher;
        \\    var acc: u64 = 0_u64;
        \\    var i: u64 = 0_u64;
        \\    while i < 16_u64 {
        \\        acc ^= i *% 0x9E37_79B9_7F4A_7C15_u64;
        \\        i += 1_u64;
        \\    }
        \\    if acc == 1_u64 { unreachable }
        \\}
        ++ "\n",
    });
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_bench = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "bench", "--min-iters=4", "--format=json", bench_file_path },
            &out_w,
            &err_w,
        );
        if (rc_bench != 0) std.debug.print("bench stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_bench);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "\"benchmarks\":1") != null);
    }
    {
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const rc_bdiff = try router.runCli(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "bench", "--diff-backends", bench_file_path },
            &out_w,
            &err_w,
        );
        if (rc_bdiff != 0) std.debug.print("bench diff stderr:\n{s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), rc_bdiff);
    }
}

test "test_step1b_mounted_cx_test_and_cx_bench_hooks_attr_forwarding_and_sim_env" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const seq = next_tmp_seq.fetchAdd(1, .monotonic);
    const scratch_dir = try std.fmt.allocPrint(allocator, ".zig-cache/step1b_mounted_hooks_{d}", .{seq});
    defer allocator.free(scratch_dir);
    std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};
    defer std.Io.Dir.cwd().deleteTree(io, scratch_dir) catch {};
    try std.Io.Dir.cwd().createDirPath(io, scratch_dir);

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("HOME", scratch_dir);
    try env_map.put("USERPROFILE", scratch_dir);
    try env_map.put("LOCALAPPDATA", scratch_dir);
    try env_map.put("APPDATA", scratch_dir);
    try env_map.put("TMPDIR", scratch_dir);
    try env_map.put("TEMP", scratch_dir);
    try env_map.put("TMP", scratch_dir);
    if (builtin.os.tag == .windows) {
        try env_map.put("SystemRoot", "C:\\Windows");
    }

    const mock_cx_test_src =
        \\@derive(Copy)
        \\pub enum ArbitraryError { Exhausted }
        \\pub struct ChoiceCursor { pub seed: i32 }
        \\pub trait Arbitrary {
        \\    fn arbitrary(cursor: &mut ChoiceCursor, /) -> Self!ArbitraryError;
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_unit_test(
        \\    name: str,
        \\    test_fn: fn(),
        \\    /,
        \\    *,
        \\    should_panic: bool = false,
        \\    expected_panic_msg: str = "",
        \\    timeout_ms: u64 = 5_000,
        \\    sim_liveness: bool = false,
        \\) -> bool {
        \\    _ = should_panic;
        \\    _ = expected_panic_msg;
        \\    if name.is_empty() or timeout_ms == 0_u64 { return false; }
        \\    _ = sim_liveness;
        \\    test_fn();
        \\    true
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_unit_test_fallible[E](
        \\    name: str,
        \\    test_fn: fn() -> unit!E,
        \\    /,
        \\    *,
        \\    should_panic: bool = false,
        \\    expected_panic_msg: str = "",
        \\    timeout_ms: u64 = 5_000,
        \\    sim_liveness: bool = false,
        \\) -> bool {
        \\    _ = should_panic;
        \\    _ = expected_panic_msg;
        \\    _ = sim_liveness;
        \\    if name.is_empty() or timeout_ms == 0_u64 { return false; }
        \\    match test_fn() {
        \\        .Ok(_) => true,
        \\        .Err(_) => false,
        \\    }
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_fuzz_bytes(name: str, target_fn: fn(&[u8]), /) -> bool {
        \\    if name.is_empty() { return false; }
        \\    let sample: [u8; 3] = [1_u8, 2_u8, 3_u8];
        \\    target_fn(&sample);
        \\    true
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_fuzz_bytes_fallible[E](name: str, target_fn: fn(&[u8]) -> unit!E, /) -> bool {
        \\    if name.is_empty() { return false; }
        \\    let sample: [u8; 2] = [9_u8, 8_u8];
        \\    match target_fn(&sample) {
        \\        .Ok(_) => true,
        \\        .Err(_) => false,
        \\    }
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_prop_test[T: Arbitrary](name: str, target_fn: fn(T), /, *, prop_runs: u32 = 64) -> bool {
        \\    if name.is_empty() or prop_runs == 0_u32 { return false; }
        \\    var cur = ChoiceCursor { seed: 11 };
        \\    let gen_res: T!ArbitraryError = Arbitrary.arbitrary(&mut cur);
        \\    match gen_res {
        \\        .Ok(val) => {
        \\            target_fn(val);
        \\            true
        \\        },
        \\        .Err(_) => false,
        \\    }
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_prop_test_fallible[T: Arbitrary, E](name: str, target_fn: fn(T) -> unit!E, /, *, prop_runs: u32 = 64) -> bool {
        \\    if name.is_empty() or prop_runs == 0_u32 { return false; }
        \\    var cur = ChoiceCursor { seed: 22 };
        \\    let gen_res: T!ArbitraryError = Arbitrary.arbitrary(&mut cur);
        \\    match gen_res {
        \\        .Ok(val) => match target_fn(val) {
        \\            .Ok(_) => true,
        \\            .Err(_) => false,
        \\        },
        \\        .Err(_) => false,
        \\    }
        \\}
        \\pub fn finish_test_suite() -> i32 {
        \\    0
        \\}
    ;

    const mock_cx_bench_src =
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_bench_item(
        \\    name: str,
        \\    bench_fn: fn(&mut Bencher),
        \\    /,
        \\    *,
        \\    warmup_ms: u64 = 0,
        \\    measurement_ms: u64 = 0,
        \\    sample_count: u32 = 0,
        \\    min_iters: u64 = 0,
        \\    outlier_z_threshold: f64 = 0.0,
        \\) -> bool {
        \\    if name.is_empty() or outlier_z_threshold < 0.0 { return false; }
        \\    _ = warmup_ms;
        \\    _ = measurement_ms;
        \\    _ = sample_count;
        \\    let iters: usize = if min_iters > 0_u64 => min_iters as usize else 1_usize;
        \\    var raw_state: [usize; 8] = [0_usize, iters, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize];
        \\    let bench_ptr = &raw mut raw_state as *mut Bencher;
        \\    if not bench_ptr.is_null() {
        \\        let bench_ref: &mut Bencher = unsafe { &mut bench_ptr.* };
        \\        bench_fn(bench_ref);
        \\    }
        \\    true
        \\}
        \\@expect(W0205, reason: "locked runner hook")
        \\pub fn run_bench_item_fallible[E](
        \\    name: str,
        \\    bench_fn: fn(&mut Bencher) -> unit!E,
        \\    /,
        \\    *,
        \\    warmup_ms: u64 = 0,
        \\    measurement_ms: u64 = 0,
        \\    sample_count: u32 = 0,
        \\    min_iters: u64 = 0,
        \\    outlier_z_threshold: f64 = 0.0,
        \\) -> bool {
        \\    if name.is_empty() or outlier_z_threshold < 0.0 { return false; }
        \\    _ = warmup_ms;
        \\    _ = measurement_ms;
        \\    _ = sample_count;
        \\    let iters: usize = if min_iters > 0_u64 => min_iters as usize else 1_usize;
        \\    var raw_state: [usize; 8] = [0_usize, iters, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize];
        \\    let bench_ptr = &raw mut raw_state as *mut Bencher;
        \\    if bench_ptr.is_null() { return false; }
        \\    let bench_ref: &mut Bencher = unsafe { &mut bench_ptr.* };
        \\    match bench_fn(bench_ref) {
        \\        .Ok(_) => true,
        \\        .Err(_) => false,
        \\    }
        \\}
        \\pub fn finish_bench_suite() -> i32 {
        \\    0
        \\}
    ;

    const suite_src =
        \\use cx.env.get_var_buf;
        \\use cx.test.{Arbitrary, ArbitraryError, ChoiceCursor};
        \\
        \\@derive(Copy)
        \\pub struct PropPair {
        \\    pub left: i32,
        \\    pub right: i32,
        \\}
        \\impl Arbitrary for PropPair {
        \\    fn arbitrary(cursor: &mut ChoiceCursor, /) -> PropPair!ArbitraryError {
        \\        .Ok(PropPair { left: cursor.seed, right: cursor.seed * 2 })
        \\    }
        \\}
        \\
        \\@test(should_panic: false, timeout_ms: 2_500, sim_liveness: true)
        \\test r#"raw "quoted" unit & env"# {
        \\    var env_buf: [u8; 16] = [0_u8; 16];
        \\    match get_var_buf("COREX_UPDATE_SNAPSHOTS", &mut env_buf) {
        \\        .Ok(val) => {
        \\            if val != "1" { unreachable }
        \\        },
        \\        .Err(_) => unreachable,
        \\    }
        \\}
        \\
        \\@test(timeout_ms: 1_500)
        \\test "escaped \"quote\" fallible" -> unit!i32 {
        \\    .Ok(())
        \\}
        \\
        \\async test "async unit via shim" -> unit!i32 {
        \\    cx.async.yield_now().await;
        \\    .Ok(())
        \\}
        \\
        \\test "fuzz bytes hook" (bytes: &[u8]) {
        \\    if bytes.len() != 3_usize { unreachable }
        \\}
        \\
        \\test "fuzz bytes fallible hook" (bytes: &[u8]) -> unit!i32 {
        \\    if bytes.len() != 2_usize { return .Err(4); }
        \\    .Ok(())
        \\}
        \\
        \\test "prop test hook" (pair: PropPair) {
        \\    if pair.right != pair.left * 2 { unreachable }
        \\}
        \\
        \\test "prop test fallible hook" (pair: PropPair) -> unit!i32 {
        \\    if pair.left != 22 { return .Err(5); }
        \\    .Ok(())
        \\}
        \\
        \\@cfg(test)
        \\@test(ignore: true)
        \\test "cfg_test_ignored" {
        \\    unreachable
        \\}
        \\
        \\@bench(warmup_ms: 10, measurement_ms: 20, sample_count: 8, min_iters: 3, outlier_z_threshold: 2.5)
        \\bench r#"raw "quoted" bench"# (bencher: &mut Bencher) {
        \\    if bencher.batch_iters != 3_usize { unreachable }
        \\}
        \\
        \\@bench(min_iters: 5)
        \\bench "fallible bench item" (bencher: &mut Bencher) -> unit!i32 {
        \\    if bencher.batch_iters != 5_usize { return .Err(7); }
        \\    .Ok(())
        \\}
    ;

    const runMountedCheck = struct {
        fn run(
            alloc: std.mem.Allocator,
            io_h: std.Io,
            base_env: *const std.process.Environ.Map,
            ws_dir: []const u8,
            test_mod_src: []const u8,
            bench_mod_src: []const u8,
            user_suite_src: []const u8,
            action: router.ExecuteSubcommandAction,
        ) !void {
            var db = try CompilerDb.init(alloc);
            defer db.deinit();
            var source_map = corex.VfsSourceMap.init(alloc, &db.interner);
            defer source_map.deinit(io_h);
            source_map.setIo(io_h);
            db.setEmbedIo(io_h);
            db.setTargetSpec(TargetSpec.host());
            db.setIncludeTests(true);
            db.is_package_graph_mounted = true;

            var all_fids: std.ArrayListUnmanaged(FileId) = .empty;
            defer all_fids.deinit(alloc);

            var core_fids: [CORE_MODULE_PATHS.len]FileId = undefined;
            for (CORE_MODULE_PATHS, 0..) |rel_path, idx| {
                const raw = try std.Io.Dir.cwd().readFileAlloc(io_h, rel_path, alloc, .limited(1024 * 1024));
                defer alloc.free(raw);
                const src = try normalizeLfAlloc(alloc, raw);
                defer alloc.free(src);
                const fid = try source_map.setOverlay(rel_path, src, .std_core);
                _ = try source_map.getLineIndex(fid);
                _ = try db.setInput(fid, src, .high);
                try db.setFilePath(fid, rel_path);
                try db.setFilePackageId(fid, .std_core);
                try db.symbol_table.markCoreKernelFile(fid);
                core_fids[idx] = fid;
                try all_fids.append(alloc, fid);
            }
            const core_root_fid = core_fids[0];
            try db.bindExternalModule(core_root_fid, "primitives", core_fids[1]);
            try db.bindExternalModule(core_root_fid, "mem", core_fids[2]);
            try db.bindExternalModule(core_root_fid, "atomic", core_fids[3]);
            try db.bindExternalModule(core_root_fid, "simd", core_fids[4]);
            try db.bindExternalModule(core_root_fid, "panic", core_fids[5]);
            try db.bindExternalModule(core_root_fid, "runtime", core_fids[6]);
            try db.bindExternalModule(core_root_fid, "sys", core_fids[7]);
            try db.bindExternalModule(core_fids[7], "linux", core_fids[8]);
            try db.bindExternalModule(core_fids[7], "macos", core_fids[9]);
            try db.bindExternalModule(core_fids[7], "windows", core_fids[10]);
            try db.bindExternalModule(core_fids[7], "wasi", core_fids[11]);
            try db.bindExternalModule(core_root_fid, "ffi", core_fids[12]);
            try db.bindExternalModule(core_root_fid, "async", core_fids[13]);
            try db.registerRootModule("core", core_root_fid);

            var cx_fids: [CX_STDLIB_PATHS.len]FileId = undefined;
            const submod_names = [_][]const u8{
                "async", "bench", "cli",  "col",     "crypto", "env", "fs",   "http", "io",   "math",
                "mem",   "net",   "path", "process", "serde",  "str", "sync", "test", "time",
            };
            for (CX_STDLIB_PATHS, 0..) |rel_path, idx| {
                const eff_src = if (idx > 0 and std.mem.eql(u8, submod_names[idx - 1], "test"))
                    try alloc.dupe(u8, test_mod_src)
                else if (idx > 0 and std.mem.eql(u8, submod_names[idx - 1], "bench"))
                    try alloc.dupe(u8, bench_mod_src)
                else blk_disk: {
                    const raw = try std.Io.Dir.cwd().readFileAlloc(io_h, rel_path, alloc, .limited(2 * 1024 * 1024));
                    defer alloc.free(raw);
                    break :blk_disk try normalizeLfAlloc(alloc, raw);
                };
                defer alloc.free(eff_src);
                const fid = try source_map.setOverlay(rel_path, eff_src, .std_core);
                _ = try source_map.getLineIndex(fid);
                _ = try db.setInput(fid, eff_src, .high);
                try db.setFilePath(fid, rel_path);
                try db.setFilePackageId(fid, .std_core);
                cx_fids[idx] = fid;
                try all_fids.append(alloc, fid);
            }
            const cx_mod_fid = cx_fids[0];
            for (submod_names, 0..) |sub_name, sub_i| {
                try db.bindExternalModule(cx_mod_fid, sub_name, cx_fids[1 + sub_i]);
            }
            try db.registerCxStdlibPreludeRoot(cx_mod_fid);

            const user_path = try std.fs.path.join(alloc, &.{ ws_dir, "mounted_suite.cx" });
            defer alloc.free(user_path);
            const user_fid = try source_map.setOverlay(user_path, user_suite_src, .root);
            _ = try source_map.getLineIndex(user_fid);
            _ = try db.setInput(user_fid, user_suite_src, .low);
            try db.setFilePath(user_fid, user_path);
            try db.setFilePackageId(user_fid, .root);
            try all_fids.insert(alloc, 0, user_fid);
            for (all_fids.items) |fid| {
                _ = try db.parseCst(fid);
            }
            for (all_fids.items) |fid| {
                _ = try db.resolveSignatures(fid);
            }

            var out_buf: [8192]u8 = undefined;
            var err_buf: [8192]u8 = undefined;
            var out_w = std.Io.Writer.fixed(&out_buf);
            var err_w = std.Io.Writer.fixed(&err_buf);
            const target_only = [_]FileId{user_fid};
            const rc = try router.runSuiteOnMountedDb(
                alloc,
                io_h,
                base_env,
                &source_map,
                &db,
                action,
                &target_only,
                "mounted_suite",
                ws_dir,
                &out_w,
                &err_w,
            );
            if (rc != 0) {
                std.debug.print("[mounted runner stderr]:\n{s}\n", .{err_w.buffered()});
            }
            try std.testing.expectEqual(@as(u8, 0), rc);
        }
    }.run;

    // [1] Mounted `cx.test` hooks in `--sim` + `-u` (`COREX_UPDATE_SNAPSHOTS=1` propagated to `SimReactor`!):
    var sink_sim = DiagnosticSink.init(allocator);
    defer sink_sim.deinit();
    const test_sim_act = (try router.parseArgs(
        &.{ "test", "--sim", "-u", "mounted_suite.cx" },
        &sink_sim,
    )).action.execute_subcommand;
    try runMountedCheck(
        allocator,
        io,
        &env_map,
        scratch_dir,
        mock_cx_test_src,
        mock_cx_bench_src,
        suite_src,
        test_sim_act,
    );

    // [2] Mounted `cx.test` hooks across `--diff-backends` + `-u` (all 4 tiers!):
    var sink_diff = DiagnosticSink.init(allocator);
    defer sink_diff.deinit();
    const test_diff_act = (try router.parseArgs(
        &.{ "test", "--diff-backends", "-u", "mounted_suite.cx" },
        &sink_diff,
    )).action.execute_subcommand;
    try runMountedCheck(
        allocator,
        io,
        &env_map,
        scratch_dir,
        mock_cx_test_src,
        mock_cx_bench_src,
        suite_src,
        test_diff_act,
    );

    // [3] Mounted `cx.bench` hooks (`run_bench_item`, `run_bench_item_fallible`, `finish_bench_suite`) across `--diff-backends`:
    const bench_diff_act = (try router.parseArgs(
        &.{ "bench", "--diff-backends", "mounted_suite.cx" },
        &sink_diff,
    )).action.execute_subcommand;
    try runMountedCheck(
        allocator,
        io,
        &env_map,
        scratch_dir,
        mock_cx_test_src,
        mock_cx_bench_src,
        suite_src,
        bench_diff_act,
    );
}

test "test_step1b_privileged_vs_user_with_context_rng_seed" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Negative check ensuring ordinary user code (`PackageId.root`) cannot override `context.rng_seed`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setEmbedIo(io);
        _ = try mountStdBundleIntoDb(allocator, io, &db, false);

        const user_src =
            \\fn main() -> i32 {
            \\    with context.rng_seed = 7_u64 { 0 }
            \\}
        ++ "\n";
        const user_fid = FileId.fromInt(210);
        _ = try db.setInput(user_fid, user_src, .low);
        try db.setFilePath(user_fid, "user_rng_override_neg.cx");
        try db.setFilePackageId(user_fid, .root);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, user_fid, &sink);
        try std.testing.expect(hasDiagnosticCode(&sink, .e0401_type_mismatch));
    }

    // [2] Positive check ensuring `.std_core` / `--internal-core` overrides and restores `context.rng_seed` across 4 tiers:
    const priv_src =
        \\fn main() -> i32 {
        \\    let outer_a = with context.rng_seed = 0x1111_2222_3333_4444_u64 {
        \\        let first = @ctx_next_rng_seed();
        \\        let inner = with context.rng_seed = 0xAAAA_BBBB_CCCC_DDDD_u64 {
        \\            @ctx_next_rng_seed()
        \\        };
        \\        let second = @ctx_next_rng_seed();
        \\        if inner == first or inner == second { return 11; }
        \\        first ^ second
        \\    };
        \\    let outer_b = with context.rng_seed = 0x1111_2222_3333_4444_u64 {
        \\        let first = @ctx_next_rng_seed();
        \\        let second = @ctx_next_rng_seed();
        \\        first ^ second
        \\    };
        \\    if outer_a != outer_b { return 12; }
        \\    0
        \\}
    ++ "\n";
    try expectFourTierZeroExit(allocator, io, null, true, priv_src);
}

test "test_step1b_f01_black_box_pointer_and_mut_ref_memory_clobber_four_tier" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const bb_prog =
        \\pub fn main() -> i32 {
        \\    var stack_buf: [u8; 4] = [1_u8, 2_u8, 3_u8, 4_u8];
        \\    stack_buf[0] = 91_u8;
        \\    _ = @black_box(&mut stack_buf);
        \\    let alias_ptr: *u8 = &raw stack_buf[0];
        \\    let observed_a: u8 = unsafe { alias_ptr.* };
        \\    stack_buf[0] = 37_u8;
        \\    _ = @black_box(&raw stack_buf[0]);
        \\    let observed_b: u8 = unsafe { (&raw stack_buf[0]).* };
        \\    stack_buf[0] = 0_u8;
        \\    _ = @black_box(&stack_buf);
        \\    if observed_a != 91_u8 or observed_b != 37_u8 { return 1; }
        \\    0
        \\}
    ++ "\n";

    try expectFourTierZeroExit(allocator, io, null, false, bb_prog);

    // Inspect emitted LLVM IR and C99 source across `--dev` & `--release` for explicit memory clobbers:
    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setEmbedIo(io);
    const mounted = try mountStdBundleIntoDb(allocator, io, &db, false);
    const bb_fid = FileId.fromInt(240);
    _ = try db.setInput(bb_fid, bb_prog, .low);
    try db.setFilePath(bb_fid, "bb_ptr_clobber.cx");
    try db.setFilePackageId(bb_fid, .root);

    for ([_]bool{ false, true }) |is_rel| {
        var llvm_art = try db.compileModuleArtifact(
            bb_fid,
            .{ .tier_b_llvm = .{ .target = TargetSpec.host(), .is_release_mode = is_rel } },
            .{ .extra_file_ids = mounted.asSlice(), .artifact_kind = .source_text },
        );
        defer llvm_art.deinit(allocator);
        try std.testing.expect(
            std.mem.indexOf(u8, llvm_art.emitted_text, "call ptr asm sideeffect \"\", \"=r,0,~{memory}\"") != null,
        );

        var c_art = try db.compileModuleArtifact(
            bb_fid,
            .{ .tier_a_c99 = .{ .target = TargetSpec.host(), .is_release_mode = is_rel, .has_line_directives = false } },
            .{ .extra_file_ids = mounted.asSlice(), .artifact_kind = .source_text },
        );
        defer c_art.deinit(allocator);
        try std.testing.expect(
            std.mem.indexOf(u8, c_art.emitted_text, ": \"+r\"(_v_") != null and
                std.mem.indexOf(u8, c_art.emitted_text, ": \"memory\")") != null,
        );
    }
}

test "test_step1b_f03_w0332_link_name_ptr_to_int_and_t2_01_generic_return_e0306" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `[F-03]` `W0332` on `@link(name: "clock_gettime")` & `@link(name: "clock_gettime_nsec_np")`, cleared by `@std_cap_boundary`:
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        _ = try mountStdBundleIntoDb(allocator, io, &db, false);
        db.setIncludeTests(true);
        db.setSimMode(true);

        const ffi_bypass_src =
            \\extern "C" {
            \\    @link(name: "clock_gettime")
            \\    fn hidden_posix_clock(clk_id: i32, out_ts: *mut u8) -> i32;
            \\    @link(name: "clock_gettime_nsec_np")
            \\    fn hidden_darwin_nsec(clk_id: i32) -> u64;
            \\}
            \\test "sim_ffi_link_name_bypass" {
            \\    _ = unsafe { hidden_darwin_nsec(0) };
            \\    _ = unsafe { hidden_posix_clock(0, 0_usize as *mut u8) };
            \\}
        ++ "\n";
        const bypass_fid = FileId.fromInt(241);
        _ = try db.setInput(bypass_fid, ffi_bypass_src, .low);
        try db.setFilePath(bypass_fid, "sim_ffi_bypass.cx");
        try db.setFilePackageId(bypass_fid, .root);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, bypass_fid, &sink);
        try std.testing.expect(hasDiagnosticCode(&sink, .w0332_nondeterministic_sim_source));

        const boundary_cleared_src =
            \\extern "C" {
            \\    @link(name: "clock_gettime_nsec_np")
            \\    fn raw_darwin_nsec(clk_id: i32) -> u64;
            \\}
            \\@std_cap_boundary(clears: [ffi, unsafe_op])
            \\fn routed_clock() -> u64 {
            \\    unsafe { raw_darwin_nsec(0) }
            \\}
            \\test "sim_routed_boundary_clean" {
            \\    _ = routed_clock();
            \\}
        ++ "\n";
        try db.setInternalCore(true);
        const clean_fid = FileId.fromInt(242);
        _ = try db.setInput(clean_fid, boundary_cleared_src, .low);
        try db.setFilePath(clean_fid, "sim_boundary_clean.cx");
        try db.setFilePackageId(clean_fid, .root);

        var clean_sink = DiagnosticSink.init(allocator);
        defer clean_sink.deinit();
        try collectAllDiagnostics(&db, clean_fid, &clean_sink);
        try std.testing.expect(!hasDiagnosticCode(&clean_sink, .w0332_nondeterministic_sim_source));
    }

    // [2] `[F-03]` `W0332` on `&local_x as usize` in safe `--sim` test code (and `deny_warnings` error promotion; `0 as *u8 as usize` clean):
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        _ = try mountStdBundleIntoDb(allocator, io, &db, false);
        db.setIncludeTests(true);
        db.setSimMode(true);

        const aslr_leak_src =
            \\test "sim_stack_addr_cast_leaks_aslr" {
            \\    let local_x: i32 = 42;
            \\    let addr_bits: usize = (&local_x) as usize;
            \\    if addr_bits == 0_usize { unreachable }
            \\}
        ++ "\n";
        const leak_fid = FileId.fromInt(243);
        _ = try db.setInput(leak_fid, aslr_leak_src, .low);
        try db.setFilePath(leak_fid, "sim_aslr_leak.cx");
        try db.setFilePackageId(leak_fid, .root);

        var strict_sink = DiagnosticSink.init(allocator);
        defer strict_sink.deinit();
        try collectAllDiagnostics(&db, leak_fid, &strict_sink);
        try std.testing.expect(hasDiagnosticCode(&strict_sink, .w0332_nondeterministic_sim_source));
        try std.testing.expect(strict_sink.warning_count > 0);

        const null_roundtrip_src =
            \\test "sim_null_ptr_roundtrip_clean" {
            \\    let null_bits: usize = (0_usize as *u8) as usize;
            \\    if null_bits != 0_usize { unreachable }
            \\}
        ++ "\n";
        const null_fid = FileId.fromInt(244);
        _ = try db.setInput(null_fid, null_roundtrip_src, .low);
        try db.setFilePath(null_fid, "sim_null_clean.cx");
        try db.setFilePackageId(null_fid, .root);

        var null_sink = DiagnosticSink.init(allocator);
        defer null_sink.deinit();
        try collectAllDiagnostics(&db, null_fid, &null_sink);
        try std.testing.expect(!hasDiagnosticCode(&null_sink, .w0332_nondeterministic_sim_source));
    }

    // [3] `[T2-01]` `E0306` on returning generic `fn decode[T](buf: &[u8]) -> T!i32` as `str!i32` over `&local_stack_buf` (`Vec[str].pop` clean):
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        _ = try mountStdBundleIntoDb(allocator, io, &db, true);

        const generic_escape_src =
            \\fn decode_view[T: Default](buf: &[u8]) -> T!i32 {
            \\    if buf.is_empty() { return .Err(1); }
            \\    .Ok(T.default())
            \\}
            \\pub fn leak_decoded_str() -> str!i32 {
            \\    let local_stack_buf: [u8; 4] = [b'a', b'b', b'c', b'd'];
            \\    decode_view[str](&local_stack_buf)
            \\}
        ++ "\n";
        const esc_fid = FileId.fromInt(245);
        _ = try db.setInput(esc_fid, generic_escape_src, .low);
        try db.setFilePath(esc_fid, "generic_ret_escape.cx");
        try db.setFilePackageId(esc_fid, .root);

        var esc_sink = DiagnosticSink.init(allocator);
        defer esc_sink.deinit();
        try collectAllDiagnostics(&db, esc_fid, &esc_sink);
        try std.testing.expect(hasDiagnosticCode(&esc_sink, .e0306_region_escape_violation));

        const vec_pop_clean_src =
            \\use cx.col.Vec;
            \\pub fn pop_static_label() -> str? {
            \\    var local_vec = Vec[str].new();
            \\    local_vec.push("alpha");
            \\    local_vec.pop()
            \\}
        ++ "\n";
        const vec_fid = FileId.fromInt(246);
        _ = try db.setInput(vec_fid, vec_pop_clean_src, .low);
        try db.setFilePath(vec_fid, "vec_pop_clean.cx");
        try db.setFilePackageId(vec_fid, .root);

        var vec_sink = DiagnosticSink.init(allocator);
        defer vec_sink.deinit();
        try collectAllDiagnostics(&db, vec_fid, &vec_sink);
        try std.testing.expect(!vec_sink.hasErrors());
        try std.testing.expect(!hasDiagnosticCode(&vec_sink, .e0306_region_escape_violation));
    }
}

test "test_step1b_f04_bench_csv_update_snapshots_guard_inline_mod_sigs_and_const_attrs" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `BenchReportFormat.csv` (`--format=csv`) & JSON-escaped `primary_stem`:
    {
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        const parsed_csv = try router.parseArgs(&.{ "bench", "--format=csv", "perf.cx" }, &sink);
        try std.testing.expect(!sink.hasErrors());
        try std.testing.expectEqual(router.BenchReportFormat.csv, parsed_csv.action.execute_subcommand.bench_format);
        try std.testing.expectEqualStrings("csv", router.BenchReportFormat.csv.asStr());
    }

    // [2] Reject `--update-snapshots` (`-u`) under `--locked`, `--frozen`, `COREX_HERMETIC=1`, and `CI=true`:
    {
        const seq = next_tmp_seq.fetchAdd(1, .monotonic);
        const snap_dir = try std.fmt.allocPrint(allocator, ".zig-cache/step1b_snap_guard_{d}", .{seq});
        defer allocator.free(snap_dir);
        std.Io.Dir.cwd().deleteTree(io, snap_dir) catch {};
        defer std.Io.Dir.cwd().deleteTree(io, snap_dir) catch {};
        try std.Io.Dir.cwd().createDirPath(io, snap_dir);

        const dummy_cx = try std.fmt.allocPrint(allocator, "{s}/suite.cx", .{snap_dir});
        defer allocator.free(dummy_cx);
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = dummy_cx, .data = "test \"ok\" {}\n" });

        var out_buf: [2048]u8 = undefined;
        var err_buf: [4096]u8 = undefined;
        for ([_][]const []const u8{
            &.{ "--color=never", "test", "-u", "--locked", dummy_cx },
            &.{ "--color=never", "test", "--update-snapshots", "--frozen", dummy_cx },
        }) |cli_argv| {
            var out_w = std.Io.Writer.fixed(&out_buf);
            var err_w = std.Io.Writer.fixed(&err_buf);
            const rc = try router.runCli(allocator, io, null, cli_argv, &out_w, &err_w);
            try std.testing.expectEqual(@as(u8, 1), rc);
            try std.testing.expect(std.mem.indexOf(u8, err_w.buffered(), "--update-snapshots") != null);
        }

        for ([_]struct { key: []const u8, val: []const u8 }{
            .{ .key = "COREX_HERMETIC", .val = "1" },
            .{ .key = "CI", .val = "true" },
        }) |env_case| {
            var gated_env = std.process.Environ.Map.init(allocator);
            defer gated_env.deinit();
            try gated_env.put("COREX_HOME", snap_dir);
            try gated_env.put(env_case.key, env_case.val);
            var out_w = std.Io.Writer.fixed(&out_buf);
            var err_w = std.Io.Writer.fixed(&err_buf);
            const rc = try router.runCli(
                allocator,
                io,
                &gated_env,
                &.{ "--color=never", "test", "-u", dummy_cx },
                &out_w,
                &err_w,
            );
            try std.testing.expectEqual(@as(u8, 1), rc);
            try std.testing.expect(std.mem.indexOf(u8, err_w.buffered(), "--update-snapshots") != null);
        }
    }

    // [3] Invalid `test` / `bench` signature diagnostics (`> 1` params, `async bench`, `1`-param `async test`):
    {
        const bad_sigs = [_][]const u8{
            "test \"too_many_params\" (first: i32, second: i32) {}\n",
            "async bench \"async_bench_invalid\" (bencher: &mut Bencher) { _ = bencher; }\n",
            "async test \"async_fuzz_invalid\" (bytes: &[u8]) { _ = bytes; }\n",
        };
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        _ = try mountStdBundleIntoDb(allocator, io, &db, false);
        db.setIncludeTests(true);

        for (bad_sigs, 0..) |bad_src, case_i| {
            const fid = FileId.fromInt(@intCast(250 + case_i));
            _ = try db.setInput(fid, bad_src, .low);
            try db.setFilePackageId(fid, .root);
            var sink = DiagnosticSink.init(allocator);
            defer sink.deinit();
            try collectAllDiagnostics(&db, fid, &sink);
            try std.testing.expect(hasDiagnosticCode(&sink, .e0401_type_mismatch));
        }
    }

    // [4] Inline `mod` test discovery, `const` `@test` options, `expected_panic_msg`, `prop_runs`, & JSON/CSV suite formatting:
    {
        const seq = next_tmp_seq.fetchAdd(1, .monotonic);
        const ws_dir = try std.fmt.allocPrint(allocator, ".zig-cache/step1b_inline_const_{d}", .{seq});
        defer allocator.free(ws_dir);
        std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        defer std.Io.Dir.cwd().deleteTree(io, ws_dir) catch {};
        try std.Io.Dir.cwd().createDirPath(io, ws_dir);

        var env_map = std.process.Environ.Map.init(allocator);
        defer env_map.deinit();
        try env_map.put("COREX_HOME", ws_dir);

        const mock_test_mod =
            \\pub enum ArbitraryError { Exhausted }
            \\pub struct ChoiceCursor { pub seed: i32 }
            \\pub trait Arbitrary {
            \\    fn arbitrary(cursor: &mut ChoiceCursor, /) -> Self!ArbitraryError;
            \\}
            \\impl Arbitrary for i32 {
            \\    fn arbitrary(cursor: &mut ChoiceCursor, /) -> i32!ArbitraryError {
            \\        .Ok(cursor.seed)
            \\    }
            \\}
            \\pub fn run_unit_test(
            \\    name: str,
            \\    test_fn: fn(),
            \\    /,
            \\    *,
            \\    should_panic: bool = false,
            \\    expected_panic_msg: str = "",
            \\    timeout_ms: u64 = 5_000,
            \\    sim_liveness: bool = false,
            \\) -> bool {
            \\    if name.is_empty() { return false; }
            \\    if should_panic {
            \\        return expected_panic_msg == "boom_expected" and timeout_ms == 3_210_u64 and sim_liveness;
            \\    }
            \\    test_fn();
            \\    true
            \\}
            \\pub fn run_unit_test_fallible[E](
            \\    name: str,
            \\    test_fn: fn() -> unit!E,
            \\    /,
            \\    *,
            \\    should_panic: bool = false,
            \\    expected_panic_msg: str = "",
            \\    timeout_ms: u64 = 5_000,
            \\    sim_liveness: bool = false,
            \\) -> bool {
            \\    _ = name; _ = should_panic; _ = expected_panic_msg; _ = timeout_ms; _ = sim_liveness;
            \\    match test_fn() { .Ok(_) => true, .Err(_) => false }
            \\}
            \\pub fn run_prop_test[T: Arbitrary](name: str, target_fn: fn(T), /, *, prop_runs: u32 = 64) -> bool {
            \\    if name.is_empty() or prop_runs != 19_u32 { return false; }
            \\    var cur = ChoiceCursor { seed: 7 };
            \\    let gen_res: T!ArbitraryError = Arbitrary.arbitrary(&mut cur);
            \\    if gen_res is .Ok(val) {
            \\        target_fn(val);
            \\        return true;
            \\    }
            \\    false
            \\}
            \\pub fn run_prop_test_fallible[T: Arbitrary, E](
            \\    name: str,
            \\    target_fn: fn(T) -> unit!E,
            \\    /,
            \\    *,
            \\    prop_runs: u32 = 64,
            \\) -> bool {
            \\    if name.is_empty() or prop_runs != 23_u32 { return false; }
            \\    var cur = ChoiceCursor { seed: 9 };
            \\    let gen_res: T!ArbitraryError = Arbitrary.arbitrary(&mut cur);
            \\    if gen_res is .Ok(val) {
            \\        return match target_fn(val) { .Ok(_) => true, .Err(_) => false };
            \\    }
            \\    false
            \\}
            \\pub fn finish_test_suite() -> i32 { 0 }
        ;
        const mock_bench_mod =
            \\pub fn run_bench_item(
            \\    name: str,
            \\    bench_fn: fn(&mut Bencher),
            \\    /,
            \\    *,
            \\    warmup_ms: u64 = 0,
            \\    measurement_ms: u64 = 0,
            \\    sample_count: u32 = 0,
            \\    min_iters: u64 = 0,
            \\    outlier_z_threshold: f64 = 0.0,
            \\) -> bool {
            \\    _ = name; _ = warmup_ms; _ = measurement_ms; _ = sample_count; _ = min_iters; _ = outlier_z_threshold;
            \\    var raw_state: [usize; 8] = [0_usize, 1_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize, 0_usize];
            \\    let bench_ptr = &raw mut raw_state as *mut Bencher;
            \\    if not bench_ptr.is_null() {
            \\        let bench_ref: &mut Bencher = unsafe { &mut bench_ptr.* };
            \\        bench_fn(bench_ref);
            \\    }
            \\    true
            \\}
            \\pub fn finish_bench_suite() -> i32 { 0 }
        ;
        const inline_suite_src =
            \\const EXP_PANIC: str = "boom_expected";
            \\const CUSTOM_TIMEOUT: u64 = 3_210;
            \\const LIVE_FLAG: bool = true;
            \\const SKIP_IT: bool = true;
            \\const PROP_ITERS: u32 = 19;
            \\const PROP_FALLIBLE_ITERS: u32 = 23;
            \\
            \\mod outer_mod {
            \\    mod inner_mod {
            \\        test "nested_inline_passes" {
            \\            if 2 + 2 != 4 { unreachable }
            \\        }
            \\    }
            \\}
            \\
            \\@cfg(false)
            \\mod disabled_mod {
            \\    test "must_not_run" { unreachable }
            \\}
            \\
            \\@test(ignore: SKIP_IT)
            \\test "const_ignored" { unreachable }
            \\
            \\@test(should_panic: EXP_PANIC, timeout_ms: CUSTOM_TIMEOUT, sim_liveness: LIVE_FLAG)
            \\test "const_should_panic_meta" { unreachable }
            \\
            \\@test(prop_runs: PROP_ITERS)
            \\test "const_prop_runs" (sample: i32) {
            \\    if sample != 7 { unreachable }
            \\}
            \\
            \\@test(prop_runs: PROP_FALLIBLE_ITERS)
            \\test "const_prop_runs_fallible" (sample: i32) -> unit!i32 {
            \\    if sample != 9 { return .Err(1); }
            \\    .Ok(())
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var source_map = corex.VfsSourceMap.init(allocator, &db.interner);
        defer source_map.deinit(io);
        source_map.setIo(io);
        db.setEmbedIo(io);
        db.setTargetSpec(TargetSpec.host());
        db.setIncludeTests(true);
        db.is_package_graph_mounted = true;

        for (CORE_MODULE_PATHS, 0..) |rel_path, idx| {
            const raw = try std.Io.Dir.cwd().readFileAlloc(io, rel_path, allocator, .limited(1024 * 1024));
            defer allocator.free(raw);
            const src = try normalizeLfAlloc(allocator, raw);
            defer allocator.free(src);
            const fid = try source_map.setOverlay(rel_path, src, .std_core);
            _ = try source_map.getLineIndex(fid);
            _ = try db.setInput(fid, src, .high);
            try db.setFilePath(fid, rel_path);
            try db.setFilePackageId(fid, .std_core);
            try db.symbol_table.markCoreKernelFile(fid);
            if (idx == 0) try db.registerRootModule("core", fid);
        }
        try db.bindExternalModule(FileId.fromInt(0), "primitives", FileId.fromInt(1));
        try db.bindExternalModule(FileId.fromInt(0), "mem", FileId.fromInt(2));
        try db.bindExternalModule(FileId.fromInt(0), "atomic", FileId.fromInt(3));
        try db.bindExternalModule(FileId.fromInt(0), "simd", FileId.fromInt(4));
        try db.bindExternalModule(FileId.fromInt(0), "panic", FileId.fromInt(5));
        try db.bindExternalModule(FileId.fromInt(0), "runtime", FileId.fromInt(6));
        try db.bindExternalModule(FileId.fromInt(0), "sys", FileId.fromInt(7));
        try db.bindExternalModule(FileId.fromInt(7), "linux", FileId.fromInt(8));
        try db.bindExternalModule(FileId.fromInt(7), "macos", FileId.fromInt(9));
        try db.bindExternalModule(FileId.fromInt(7), "windows", FileId.fromInt(10));
        try db.bindExternalModule(FileId.fromInt(7), "wasi", FileId.fromInt(11));
        try db.bindExternalModule(FileId.fromInt(0), "ffi", FileId.fromInt(12));
        try db.bindExternalModule(FileId.fromInt(0), "async", FileId.fromInt(13));

        const cx_mod_src = "pub mod test;\npub mod bench;\n";
        const cx_mod_fid = try source_map.setOverlay("stdlib/cx/mod.cx", cx_mod_src, .std_core);
        _ = try db.setInput(cx_mod_fid, cx_mod_src, .high);
        try db.setFilePackageId(cx_mod_fid, .std_core);
        const cx_test_fid = try source_map.setOverlay("stdlib/cx/test.cx", mock_test_mod, .std_core);
        _ = try db.setInput(cx_test_fid, mock_test_mod, .high);
        try db.setFilePackageId(cx_test_fid, .std_core);
        const cx_bench_fid = try source_map.setOverlay("stdlib/cx/bench.cx", mock_bench_mod, .std_core);
        _ = try db.setInput(cx_bench_fid, mock_bench_mod, .high);
        try db.setFilePackageId(cx_bench_fid, .std_core);
        try db.bindExternalModule(cx_mod_fid, "test", cx_test_fid);
        try db.bindExternalModule(cx_mod_fid, "bench", cx_bench_fid);
        try db.registerCxStdlibPreludeRoot(cx_mod_fid);

        const suite_path = try std.fs.path.join(allocator, &.{ ws_dir, "inline_const_suite.cx" });
        defer allocator.free(suite_path);
        const suite_fid = try source_map.setOverlay(suite_path, inline_suite_src, .root);
        _ = try source_map.getLineIndex(suite_fid);
        _ = try db.setInput(suite_fid, inline_suite_src, .low);
        try db.setFilePath(suite_fid, suite_path);
        try db.setFilePackageId(suite_fid, .root);
        for ([_]FileId{ cx_mod_fid, cx_test_fid, cx_bench_fid, suite_fid }) |fid| {
            _ = try db.parseCst(fid);
            _ = try db.resolveSignatures(fid);
        }

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        const sim_act = (try router.parseArgs(&.{ "test", "--sim", "inline_const_suite.cx" }, &sink)).action.execute_subcommand;
        var out_buf: [8192]u8 = undefined;
        var err_buf: [8192]u8 = undefined;
        var out_w = std.Io.Writer.fixed(&out_buf);
        var err_w = std.Io.Writer.fixed(&err_buf);
        const target_fids = [_]FileId{suite_fid};
        const sim_rc = try router.runSuiteOnMountedDb(
            allocator,
            io,
            &env_map,
            &source_map,
            &db,
            sim_act,
            &target_fids,
            "inline_const_suite",
            ws_dir,
            &out_w,
            &err_w,
        );
        if (sim_rc != 0) std.debug.print("[inline_const stderr]: {s}\n", .{err_w.buffered()});
        try std.testing.expectEqual(@as(u8, 0), sim_rc);
        try std.testing.expect(std.mem.indexOf(u8, out_w.buffered(), "(4 passed)") != null);

        // Verify empty benchmark suite `--format=json` escapes `"` and `\` and `--format=csv` omits banner:
        const bench_json_act = (try router.parseArgs(&.{ "bench", "--format=json", "inline_const_suite.cx" }, &sink)).action.execute_subcommand;
        var json_out = std.Io.Writer.fixed(&out_buf);
        var json_err = std.Io.Writer.fixed(&err_buf);
        const json_rc = try router.runSuiteOnMountedDb(
            allocator,
            io,
            &env_map,
            &source_map,
            &db,
            bench_json_act,
            &target_fids,
            "stem\"with\\slash",
            ws_dir,
            &json_out,
            &json_err,
        );
        try std.testing.expectEqual(@as(u8, 0), json_rc);
        try std.testing.expectEqualStrings("{\"suite\":\"stem\\\"with\\\\slash\",\"benchmarks\":0}\n", json_out.buffered());

        const bench_csv_act = (try router.parseArgs(&.{ "bench", "--format=csv", "inline_const_suite.cx" }, &sink)).action.execute_subcommand;
        var csv_out = std.Io.Writer.fixed(&out_buf);
        var csv_err = std.Io.Writer.fixed(&err_buf);
        const csv_rc = try router.runSuiteOnMountedDb(
            allocator,
            io,
            &env_map,
            &source_map,
            &db,
            bench_csv_act,
            &target_fids,
            "csv_suite",
            ws_dir,
            &csv_out,
            &csv_err,
        );
        try std.testing.expectEqual(@as(u8, 0), csv_rc);
        try std.testing.expect(std.mem.startsWith(u8, csv_out.buffered(), "name,batch_iters,sample_count,"));
        try std.testing.expect(std.mem.indexOf(u8, csv_out.buffered(), "benchmarked") == null);
    }
}
