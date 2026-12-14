//! CoreX Stage 0 CLI Entrypoint (`corex`)
//!
//! Bootstraps the `corex` command-line interface using Zig `0.17.0` `std.process.Init`, forwarding
//! process arguments, environment variables, and buffered standard I/O streams to `cli/router.zig`.
//!
//! Performs zero heavy setup at startup; all arenas, string interners, and source maps are initialized
//! lazily inside the command router per `AGENTS.md` Section 2.

const std = @import("std");
const builtin = @import("builtin");
const corex = @import("corex");

// -------------------------------------- INTERNALS --------------------------------------

/// Configures Windows console codepages to UTF-8 (`CP_UTF8 = 65001`) and enables VT100 processing on attached TTY streams.
fn configureWindowsUtf8Console() void {
    if (builtin.os.tag != .windows) return;
    const win_kernel32 = struct {
        const CP_UTF8: c_uint = 65001;
        const STD_OUTPUT_HANDLE: u32 = @bitCast(@as(i32, -11));
        const STD_ERROR_HANDLE: u32 = @bitCast(@as(i32, -12));
        const ENABLE_VIRTUAL_TERMINAL_PROCESSING: u32 = 0x0004;
        const INVALID_HANDLE_ADDR: usize = @bitCast(@as(isize, -1));

        extern "kernel32" fn SetConsoleOutputCP(wCodePageID: c_uint) callconv(.winapi) c_int;
        extern "kernel32" fn SetConsoleCP(wCodePageID: c_uint) callconv(.winapi) c_int;
        extern "kernel32" fn GetStdHandle(nStdHandle: u32) callconv(.winapi) ?*anyopaque;
        extern "kernel32" fn GetConsoleMode(hConsoleHandle: *anyopaque, lpMode: *u32) callconv(.winapi) c_int;
        extern "kernel32" fn SetConsoleMode(hConsoleHandle: *anyopaque, dwMode: u32) callconv(.winapi) c_int;
    };

    _ = win_kernel32.SetConsoleOutputCP(win_kernel32.CP_UTF8);
    _ = win_kernel32.SetConsoleCP(win_kernel32.CP_UTF8);

    const std_ids = [2]u32{ win_kernel32.STD_OUTPUT_HANDLE, win_kernel32.STD_ERROR_HANDLE };
    for (std_ids) |std_id| {
        if (win_kernel32.GetStdHandle(std_id)) |console_handle| {
            if (@intFromPtr(console_handle) == win_kernel32.INVALID_HANDLE_ADDR) continue;
            var console_mode: u32 = 0;
            if (win_kernel32.GetConsoleMode(console_handle, &console_mode) != 0 and
                (console_mode & win_kernel32.ENABLE_VIRTUAL_TERMINAL_PROCESSING) == 0)
            {
                _ = win_kernel32.SetConsoleMode(
                    console_handle,
                    console_mode | win_kernel32.ENABLE_VIRTUAL_TERMINAL_PROCESSING,
                );
            }
        }
    }
}

// ---------------------------------------- MAIN -----------------------------------------

/// Process entrypoint for the Stage 0 `corex` compiler and toolchain binary.
pub fn main(init: std.process.Init) !u8 {
    // [1] Collect command-line arguments after `argv[0]` into the process arena:
    const proc_arena = init.arena.allocator();
    var arg_iter = try std.process.Args.Iterator.initAllocator(init.minimal.args, proc_arena);
    defer arg_iter.deinit();

    _ = arg_iter.skip();
    var cli_args: std.ArrayList([]const u8) = .empty;
    while (arg_iter.next()) |arg_slice| {
        try cli_args.append(proc_arena, arg_slice);
    }

    // [2] Configure UTF-8 console output on Windows CLI invocations and buffered writers for `stdout` / `stderr`:
    const is_lsp_daemon = cli_args.items.len > 0 and std.mem.eql(u8, cli_args.items[0], "lsp");
    if (!is_lsp_daemon) {
        configureWindowsUtf8Console();
    }
    var stdout_buf: [4096]u8 = undefined;
    var stderr_buf: [4096]u8 = undefined;
    var stdout_file_writer = std.Io.File.stdout().writerStreaming(init.io, &stdout_buf);
    var stderr_file_writer = std.Io.File.stderr().writerStreaming(init.io, &stderr_buf);

    // [3] Dispatch CLI command (`smp_allocator` for long-running `lsp` daemon to avoid debug backtrace locks):
    const cli_alloc = if (is_lsp_daemon) std.heap.smp_allocator else init.gpa;
    const exit_code = try corex.router.runCli(
        cli_alloc,
        init.io,
        init.environ_map,
        cli_args.items,
        &stdout_file_writer.interface,
        &stderr_file_writer.interface,
    );
    try stdout_file_writer.interface.flush();
    try stderr_file_writer.interface.flush();
    return exit_code;
}
