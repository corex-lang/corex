//! Module-Grouped Parallel Shard Test Runner (`tests/shard_test_runner.zig`)
//!
//! Implements Zig's `--listen=-` (`std.zig.Server`) and direct terminal test execution protocols
//! with deterministic `--shard=<idx>/<count>` suite partitioning so `zig build test-fast` and
//! `zig build test` link a single test binary once while executing disjoint module groups in
//! parallel across host CPU cores without intra-suite scratch-directory contention.

const builtin = @import("builtin");
const std = @import("std");

// ---------------------------------------- TYPES ----------------------------------------

/// Parsed `--shard=<shard_idx>/<shard_count>` partition selector.
const ShardSpec = struct {
    /// Zero-based index of the active shard (`0 .. shard_count - 1`).
    shard_idx: usize = 0,
    /// Total number of disjoint shards (`>= 1`).
    shard_count: usize = 1,
};

// --------------------------------------- CONSTS ----------------------------------------

/// CLI argument prefix selecting a zero-based `<idx>/<count>` module shard.
const SHARD_ARG_PREFIX: []const u8 = "--shard=";
/// CLI argument prefix overriding `std.testing.random_seed`.
const SEED_ARG_PREFIX: []const u8 = "--seed=";
/// CLI argument prefix passing Zig's fuzzer cache directory.
const CACHE_DIR_ARG_PREFIX: []const u8 = "--cache-dir";

/// Global `std.Options` routing `std.log` calls through the per-test error counter.
pub const std_options: std.Options = .{
    .logFn = log,
};

// -------------------------------------- INTERNALS --------------------------------------

/// Count of `std.log.err` messages emitted during the active test function.
var active_log_err_count: usize = 0;
/// Scratch buffer backing `arg_fba` during CLI flag parsing.
var arg_fba_buf: [8192]u8 = undefined;
/// Fixed-buffer allocator used to materialize CLI argument slices without heap leaks.
var arg_fba: std.heap.FixedBufferAllocator = .init(&arg_fba_buf);
/// Read buffer backing the `std.zig.Server` `stdin` stream.
var server_stdin_buf: [4096]u8 = undefined;
/// Write buffer backing the `std.zig.Server` `stdout` stream.
var server_stdout_buf: [4096]u8 = undefined;
/// Streaming `stdin` reader used in `--listen=-` server mode.
var server_stdin_reader: std.Io.File.Reader = undefined;
/// Streaming `stdout` writer used in `--listen=-` server mode.
var server_stdout_writer: std.Io.File.Writer = undefined;

/// Parses `<idx>/<count>` from `--shard=<idx>/<count>`, panicking on malformed bounds.
fn parseShardSpec(raw_value: []const u8) ShardSpec {
    const slash_pos = std.mem.indexOfScalar(u8, raw_value, '/') orelse
        std.debug.panic("expected --shard=<idx>/<count>, got: {s}", .{raw_value});
    const parsed_idx = std.fmt.parseUnsigned(usize, raw_value[0..slash_pos], 10) catch
        std.debug.panic("invalid shard index in --shard={s}", .{raw_value});
    const parsed_count = std.fmt.parseUnsigned(usize, raw_value[slash_pos + 1 ..], 10) catch
        std.debug.panic("invalid shard count in --shard={s}", .{raw_value});
    if (parsed_count == 0 or parsed_idx >= parsed_count) {
        std.debug.panic("out-of-range shard spec --shard={s}", .{raw_value});
    }
    return .{
        .shard_idx = parsed_idx,
        .shard_count = parsed_count,
    };
}

/// Extracts the module prefix preceding `".test."` so all tests in one `.zig` file share a shard.
fn extractSuitePrefix(full_test_name: []const u8) []const u8 {
    if (std.mem.indexOf(u8, full_test_name, ".test.")) |sep_idx| {
        return full_test_name[0..sep_idx];
    }
    return full_test_name;
}

/// Collects indices into `builtin.test_functions` assigned to `shard_spec` in deterministic order.
fn collectShardTestIndices(allocator: std.mem.Allocator, shard_spec: ShardSpec) ![]u32 {
    const all_tests = builtin.test_functions;
    var selected: std.ArrayList(u32) = .empty;
    errdefer selected.deinit(allocator);

    if (shard_spec.shard_count <= 1) {
        try selected.ensureTotalCapacity(allocator, all_tests.len);
        for (0..all_tests.len) |i| {
            selected.appendAssumeCapacity(@intCast(i));
        }
        return selected.toOwnedSlice(allocator);
    }

    var suite_ordinals: std.StringArrayHashMapUnmanaged(usize) = .empty;
    defer suite_ordinals.deinit(allocator);

    for (all_tests, 0..) |test_fn, i| {
        const suite_prefix = extractSuitePrefix(test_fn.name);
        const entry = try suite_ordinals.getOrPut(allocator, suite_prefix);
        if (!entry.found_existing) {
            entry.value_ptr.* = suite_ordinals.count() - 1;
        }
        if (entry.value_ptr.* % shard_spec.shard_count == shard_spec.shard_idx) {
            try selected.append(allocator, @intCast(i));
        }
    }
    return selected.toOwnedSlice(allocator);
}

/// Runs Zig's `--listen=-` (`std.zig.Server`) IPC test protocol over `shard_indices`.
fn runServerMode(init: std.process.Init.Minimal, shard_spec: ShardSpec) !void {
    @disableInstrumentation();
    const runner_io = std.Io.Threaded.global_single_threaded.io();
    const page_alloc = std.heap.page_allocator;
    const shard_indices = try collectShardTestIndices(page_alloc, shard_spec);
    defer page_alloc.free(shard_indices);

    server_stdin_reader = .initStreaming(.stdin(), runner_io, &server_stdin_buf);
    server_stdout_writer = .initStreaming(.stdout(), runner_io, &server_stdout_buf);
    var server: std.zig.Server = .{
        .in = &server_stdin_reader.interface,
        .out = &server_stdout_writer.interface,
    };
    try server.serveStringMessage(.zig_version, builtin.zig_version_string);

    while (true) {
        const header = try server.receiveMessage();
        switch (header.tag) {
            .exit => {
                page_alloc.free(shard_indices);
                std.process.exit(0);
            },
            .query_test_metadata => {
                var safe_alloc: std.heap.SafeAllocator = .init(page_alloc, .{});
                defer if (safe_alloc.deinit() != 0) @panic("internal test runner memory leak");
                const meta_alloc = safe_alloc.allocator();

                var string_bytes: std.ArrayList(u8) = .empty;
                defer string_bytes.deinit(meta_alloc);
                try string_bytes.append(meta_alloc, 0);

                const name_offsets = try meta_alloc.alloc(u32, shard_indices.len);
                defer meta_alloc.free(name_offsets);
                const expected_panics = try meta_alloc.alloc(u32, shard_indices.len);
                defer meta_alloc.free(expected_panics);

                for (shard_indices, name_offsets, expected_panics) |real_idx, *name_off, *panic_off| {
                    const test_fn = builtin.test_functions[real_idx];
                    name_off.* = @intCast(string_bytes.items.len);
                    try string_bytes.ensureUnusedCapacity(meta_alloc, test_fn.name.len + 1);
                    string_bytes.appendSliceAssumeCapacity(test_fn.name);
                    string_bytes.appendAssumeCapacity(0);
                    panic_off.* = 0;
                }

                try server.serveTestMetadata(.{
                    .names = name_offsets,
                    .expected_panic_msgs = expected_panics,
                    .string_bytes = string_bytes.items,
                });
            },
            .run_test => {
                std.testing.environ = init.environ;
                std.testing.allocator_instance = .init(page_alloc, .{
                    .canary = 0xc3a701ba,
                    .check_write_after_free = true,
                });
                std.testing.io_instance = .init(std.testing.allocator, .{
                    .argv0 = .init(init.args),
                    .environ = init.environ,
                });
                std.testing.log_level = .warn;
                active_log_err_count = 0;

                const local_idx = try server.receiveBody_u32();
                const test_fn = builtin.test_functions[shard_indices[local_idx]];
                try server.serveStringMessage(.test_started, &.{});

                const TestResults = std.zig.Server.Message.TestResults;
                const status: TestResults.Status = if (test_fn.func()) |_|
                    .pass
                else |err| switch (err) {
                    error.SkipZigTest => .skip,
                    else => blk_fail: {
                        if (@errorReturnTrace()) |trace| {
                            std.debug.dumpErrorReturnTrace(trace);
                        }
                        break :blk_fail .fail;
                    },
                };

                std.testing.io_instance.deinit();
                const leak_count = std.testing.allocator_instance.deinit();
                try server.serveTestResults(.{
                    .index = local_idx,
                    .flags = .{
                        .status = status,
                        .fuzz = false,
                        .log_err_count = std.math.lossyCast(
                            @FieldType(TestResults.Flags, "log_err_count"),
                            active_log_err_count,
                        ),
                        .leak_count = std.math.lossyCast(
                            @FieldType(TestResults.Flags, "leak_count"),
                            leak_count,
                        ),
                    },
                });
            },
            else => {
                std.debug.print("unsupported zig test server tag: {x}\n", .{@backingInt(header.tag)});
                std.process.exit(1);
            },
        }
    }
}

/// Runs tests assigned to `shard_spec` directly in terminal mode without `--listen=-`.
fn runTerminalMode(init: std.process.Init.Minimal, shard_spec: ShardSpec) void {
    @disableInstrumentation();
    const page_alloc = std.heap.page_allocator;
    const shard_indices = collectShardTestIndices(page_alloc, shard_spec) catch |err|
        std.debug.panic("failed to partition test shard: {t}", .{err});
    defer page_alloc.free(shard_indices);

    var ok_count: usize = 0;
    var skip_count: usize = 0;
    var fail_count: usize = 0;
    var leak_total: usize = 0;
    var total_log_err_count: usize = 0;

    for (shard_indices, 0..) |real_idx, i| {
        const test_fn = builtin.test_functions[real_idx];
        std.testing.environ = init.environ;
        std.testing.allocator_instance = .init(page_alloc, .{
            .canary = 0xc3a701ba,
            .check_write_after_free = true,
        });
        std.testing.io_instance = .init(std.testing.allocator, .{
            .argv0 = .init(init.args),
            .environ = init.environ,
        });
        std.testing.log_level = .warn;
        active_log_err_count = 0;

        std.debug.print("{d}/{d} {s}...", .{ i + 1, shard_indices.len, test_fn.name });
        if (test_fn.func()) |_| {
            ok_count += 1;
            std.debug.print("OK\n", .{});
        } else |err| switch (err) {
            error.SkipZigTest => {
                skip_count += 1;
                std.debug.print("SKIP\n", .{});
            },
            else => {
                fail_count += 1;
                std.debug.print("FAIL ({t})\n", .{err});
                if (@errorReturnTrace()) |trace| {
                    std.debug.dumpErrorReturnTrace(trace);
                }
            },
        }

        std.testing.io_instance.deinit();
        if (std.testing.allocator_instance.deinit() != 0) {
            leak_total += 1;
        }
        total_log_err_count +|= active_log_err_count;
    }

    if (ok_count == shard_indices.len and leak_total == 0 and total_log_err_count == 0) {
        std.debug.print("All {d} tests passed.\n", .{ok_count});
    } else {
        std.debug.print("{d} passed; {d} skipped; {d} failed.\n", .{ ok_count, skip_count, fail_count });
        if (leak_total != 0 or total_log_err_count != 0) {
            std.debug.print(
                "{d} tests leaked memory; {d} unexpected error logs.\n",
                .{ leak_total, total_log_err_count },
            );
        }
    }
    if (leak_total != 0 or total_log_err_count != 0 or fail_count != 0) {
        std.process.exit(1);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Forwards `std.log` messages while tracking unexpected error-level logs per test execution.
pub fn log(
    comptime message_level: std.log.Level,
    comptime scope: @EnumLiteral(),
    comptime format: []const u8,
    args: anytype,
) void {
    @disableInstrumentation();
    if (@backingInt(message_level) <= @backingInt(std.log.Level.err)) {
        active_log_err_count +|= 1;
    }
    if (@backingInt(message_level) <= @backingInt(std.testing.log_level)) {
        std.debug.print(
            "[" ++ @tagName(scope) ++ "] (" ++ @tagName(message_level) ++ "): " ++ format ++ "\n",
            args,
        );
    }
}

/// Entry point invoked by Zig's unit-test executable startup wrapper.
pub fn main(init: std.process.Init.Minimal) void {
    @disableInstrumentation();
    const cli_args = init.args.toSlice(arg_fba.allocator()) catch |err|
        std.debug.panic("unable to parse test runner CLI args: {t}", .{err});

    var is_listen_server = false;
    var shard_spec = ShardSpec{};

    for (cli_args[1..]) |arg_text| {
        if (std.mem.eql(u8, arg_text, "--listen=-")) {
            is_listen_server = true;
        } else if (std.mem.startsWith(u8, arg_text, SHARD_ARG_PREFIX)) {
            shard_spec = parseShardSpec(arg_text[SHARD_ARG_PREFIX.len..]);
        } else if (std.mem.startsWith(u8, arg_text, SEED_ARG_PREFIX)) {
            std.testing.random_seed = std.fmt.parseUnsigned(
                u32,
                arg_text[SEED_ARG_PREFIX.len..],
                0,
            ) catch @panic("unable to parse --seed CLI argument");
        } else if (std.mem.startsWith(u8, arg_text, CACHE_DIR_ARG_PREFIX)) {
            // Accepted for compatibility with Zig's standard test runner flags.
        } else {
            std.debug.panic("unrecognized test runner argument: {s}", .{arg_text});
        }
    }

    if (is_listen_server) {
        runServerMode(init, shard_spec) catch |err|
            std.debug.panic("internal shard test server failure: {t}", .{err});
    } else {
        runTerminalMode(init, shard_spec);
    }
}
