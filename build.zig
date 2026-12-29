//! CoreX Stage 0 Build Graph (`build.zig`)
//!
//! Configures the Stage 0 Zig bootstrap compiler (`corex`), installing the unified binary into both
//! `build/stage0/` and the standard `zig-out/bin/` prefix per `.agents/skills/build/SKILL.md`.
//!
//! Provides `zig build`, `zig build run`, `zig build test-fast` (fast `ReleaseSafe` inner-loop unit/drift
//! runner), `zig build test` (full end-of-phase unit + 19-fuzzer gate), `zig build bench-quick`, and
//! `zig build bench` (executing `phase0_bench` through `phase10_bench`).

const std = @import("std");

// ---------------------------------------- TYPES ----------------------------------------

/// Candidate library filename in `<llvm-prefix>/lib` paired with its canonical `-l<name>` stem.
const LibCandidate = struct {
    /// Exact filename probed inside `<llvm-prefix>/lib`.
    file_name: []const u8,
    /// Linker stem passed to `Module.linkSystemLibrary`.
    link_name: []const u8,
};

/// Metadata for a single `.zig-cache/o/<hash>` subdirectory tracked during bounded LRU eviction.
const CacheObjectDir = struct {
    /// Direct subdirectory name (`<hash>`) under `.zig-cache/o/`.
    name: []const u8,
    /// Total byte size of all files inside `.zig-cache/o/<hash>/`.
    total_bytes: u64,
    /// Newest file modification timestamp (nanoseconds since Unix epoch) inside `<hash>/`.
    newest_mtime_ns: i96,
    /// True when `<hash>/` contains a linked `.exe` or `.pdb` binary (evicted before `.o`/`.obj` dirs).
    has_linked_binary: bool,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Candidate filenames for `lldCommon` probed inside `<llvm-prefix>/lib`.
const LLD_COMMON_CANDIDATES = [_][]const u8{
    "liblldCommon.a",
    "lldCommon.lib",
    "liblldCommon.so",
    "liblldCommon.dylib",
};

/// Embedded `lld` driver libraries linked when `lldCommon` is present in `<llvm-prefix>/lib`.
const LLD_DRIVER_LIBS = [_][]const u8{
    "lldCommon",
    "lldELF",
    "lldMachO",
    "lldCOFF",
    "lldMinGW",
    "lldWasm",
};

/// Monolithic shared/import `LLVM` library candidates exporting full `llvm::*` C++ symbols.
const LLVM_DYLIB_CANDIDATES = [_]LibCandidate{
    .{ .file_name = "libLLVM.so", .link_name = "LLVM" },
    .{ .file_name = "libLLVM.dylib", .link_name = "LLVM" },
    .{ .file_name = "libLLVM-23.so", .link_name = "LLVM-23" },
    .{ .file_name = "libLLVM-22.so", .link_name = "LLVM-22" },
    .{ .file_name = "libLLVM-21.so", .link_name = "LLVM-21" },
    .{ .file_name = "libLLVM-20.so", .link_name = "LLVM-20" },
    .{ .file_name = "libLLVM.dll.a", .link_name = "LLVM" },
    .{ .file_name = "LLVM.lib", .link_name = "LLVM" },
};

/// Fallback `LLVM-C` shared/import library candidates when neither monolithic `LLVM` nor static `LLVM*` archives exist.
const LLVM_C_FALLBACK_CANDIDATES = [_]LibCandidate{
    .{ .file_name = "LLVM-C.lib", .link_name = "LLVM-C" },
    .{ .file_name = "libLLVM-C.so", .link_name = "LLVM-C" },
    .{ .file_name = "libLLVM-C.dylib", .link_name = "LLVM-C" },
    .{ .file_name = "libLLVM-C.dll.a", .link_name = "LLVM-C" },
};

/// Optional `zlib` compression library candidates probed in `<llvm-prefix>/lib`.
const ZLIB_CANDIDATES = [_]LibCandidate{
    .{ .file_name = "libz.a", .link_name = "z" },
    .{ .file_name = "libz.so", .link_name = "z" },
    .{ .file_name = "libz.dylib", .link_name = "z" },
    .{ .file_name = "zlibstatic.lib", .link_name = "zlibstatic" },
    .{ .file_name = "zlib.lib", .link_name = "zlib" },
    .{ .file_name = "z.lib", .link_name = "z" },
};

/// Optional `zstd` compression library candidates probed in `<llvm-prefix>/lib`.
const ZSTD_CANDIDATES = [_]LibCandidate{
    .{ .file_name = "libzstd.a", .link_name = "zstd" },
    .{ .file_name = "libzstd.so", .link_name = "zstd" },
    .{ .file_name = "libzstd.dylib", .link_name = "zstd" },
    .{ .file_name = "zstd_static.lib", .link_name = "zstd_static" },
    .{ .file_name = "zstd.lib", .link_name = "zstd" },
};

/// Windows Win32 import libraries required by static `LLVMSupport` / `lld`.
const WINDOWS_LLVM_SYSTEM_LIBS = [_][]const u8{
    "advapi32",
    "ntdll",
    "ole32",
    "psapi",
    "shell32",
    "uuid",
    "version",
    "ws2_32",
};

/// Hard entry-count cap on `.zig-cache/o/<hash>` directories before oldest-first LRU pruning (`AGENTS.md` §2).
const MAX_ZIG_CACHE_OBJECT_DIRS: usize = 192;
/// Target entry count retained after `.zig-cache/o/<hash>` LRU pruning so eviction does not thrash every build.
const TARGET_ZIG_CACHE_OBJECT_DIRS: usize = 144;
/// Hard byte-size cap (`4 GiB`) on `.zig-cache/o/` artifacts before oldest-first LRU pruning (`AGENTS.md` §2).
const MAX_ZIG_CACHE_BYTES: u64 = 4 * 1024 * 1024 * 1024;
/// Target byte footprint (`3 GiB`) retained after `.zig-cache/o/` LRU pruning.
const TARGET_ZIG_CACHE_BYTES: u64 = 3 * 1024 * 1024 * 1024;
/// Canonical `.gitignore` marker written into `.zig-cache/`.
const CACHE_GITIGNORE_CONTENT: []const u8 = "# Automatically created by CoreX.\n*\n";
/// Standard Bryan Ford `CACHEDIR.TAG` marker written into `.zig-cache/`.
const CACHE_TAG_CONTENT: []const u8 =
    "Signature: 8a477f597d28d172789f06886806bc55\n" ++
    "# This file is a cache directory tag created by CoreX.\n";
/// Number of module-grouped parallel test shards spawned for unfiltered `test` / `test-fast` runs.
const PARALLEL_TEST_SHARD_COUNT: usize = 26;

// -------------------------------------- INTERNALS --------------------------------------

/// Orders `.zig-cache/o/<hash>` entries for eviction: bulky `.exe`/`.pdb` outputs first, then oldest `mtime`.
fn isEvictedBefore(_: void, lhs: CacheObjectDir, rhs: CacheObjectDir) bool {
    if (lhs.has_linked_binary != rhs.has_linked_binary) {
        return lhs.has_linked_binary;
    }
    return lhs.newest_mtime_ns < rhs.newest_mtime_ns;
}

/// Looks up or inserts the `CacheObjectDir` record for `top_name` inside `entries`.
fn getOrPutCacheObjectDir(
    allocator: std.mem.Allocator,
    entries: *std.ArrayListUnmanaged(CacheObjectDir),
    index_by_name: *std.StringHashMapUnmanaged(usize),
    top_name: []const u8,
) ?*CacheObjectDir {
    if (index_by_name.get(top_name)) |existing_idx| {
        return &entries.items[existing_idx];
    }
    const owned_name = allocator.dupe(u8, top_name) catch return null;
    const new_idx = entries.items.len;
    entries.append(allocator, .{
        .name = owned_name,
        .total_bytes = 0,
        .newest_mtime_ns = 0,
        .has_linked_binary = false,
    }) catch return null;
    index_by_name.put(allocator, owned_name, new_idx) catch return null;
    return &entries.items[new_idx];
}

/// Stamps `.zig-cache/{.gitignore,CACHEDIR.TAG}` and LRU-evicts excess `.zig-cache/o/<hash>` subdirs.
///
/// Never deletes `.zig-cache/{o,h,z}` root directories themselves while `zig build` holds open handles
/// (preventing Windows `STATUS_DELETE_PENDING` / `manifest_create FileBusy` errors) and retains compiled
/// `.o`/`.obj` C++ bridge artifacts warm across inner-loop test runs.
fn ensureZigCacheHygiene(allocator: std.mem.Allocator, io: std.Io) void {
    std.Io.Dir.cwd().createDirPath(io, ".zig-cache") catch return;
    if (std.Io.Dir.cwd().createFile(io, ".zig-cache/.gitignore", .{ .exclusive = true })) |git_file| {
        defer git_file.close(io);
        git_file.writeStreamingAll(io, CACHE_GITIGNORE_CONTENT) catch {};
    } else |_| {}
    if (std.Io.Dir.cwd().createFile(io, ".zig-cache/CACHEDIR.TAG", .{ .exclusive = true })) |tag_file| {
        defer tag_file.close(io);
        tag_file.writeStreamingAll(io, CACHE_TAG_CONTENT) catch {};
    } else |_| {}

    var obj_dir = std.Io.Dir.cwd().openDir(io, ".zig-cache/o", .{ .iterate = true }) catch return;
    defer obj_dir.close(io);

    var entries: std.ArrayListUnmanaged(CacheObjectDir) = .empty;
    var index_by_name: std.StringHashMapUnmanaged(usize) = .empty;
    var grand_total_bytes: u64 = 0;

    if (obj_dir.walk(allocator)) |walker_val| {
        var walker = walker_val;
        defer walker.deinit();
        while (walker.next(io) catch null) |entry| {
            if (entry.kind == .directory) {
                if (std.mem.indexOfAny(u8, entry.path, "/\\") == null) {
                    _ = getOrPutCacheObjectDir(allocator, &entries, &index_by_name, entry.path);
                }
            } else if (entry.kind == .file) {
                const sep_idx = std.mem.indexOfAny(u8, entry.path, "/\\") orelse continue;
                const record = getOrPutCacheObjectDir(
                    allocator,
                    &entries,
                    &index_by_name,
                    entry.path[0..sep_idx],
                ) orelse continue;
                if ((std.mem.endsWith(u8, entry.path, ".exe") or std.mem.endsWith(u8, entry.path, ".pdb")) and
                    std.mem.indexOf(u8, entry.path, "gen_llm_guide_deflate") == null)
                {
                    record.has_linked_binary = true;
                }
                if (obj_dir.openFile(io, entry.path, .{ .mode = .read_only })) |opened| {
                    defer opened.close(io);
                    if (opened.stat(io)) |file_stat| {
                        record.total_bytes +|= file_stat.size;
                        grand_total_bytes +|= file_stat.size;
                        if (file_stat.mtime.nanoseconds > record.newest_mtime_ns) {
                            record.newest_mtime_ns = file_stat.mtime.nanoseconds;
                        }
                    } else |_| {}
                } else |_| {}
            }
        }
    } else |_| {}

    if (entries.items.len <= MAX_ZIG_CACHE_OBJECT_DIRS and grand_total_bytes <= MAX_ZIG_CACHE_BYTES) {
        return;
    }

    std.mem.sort(CacheObjectDir, entries.items, {}, isEvictedBefore);
    var remaining_dirs = entries.items.len;
    var remaining_bytes = grand_total_bytes;
    var did_evict_any = false;
    for (entries.items) |victim| {
        if (remaining_dirs <= TARGET_ZIG_CACHE_OBJECT_DIRS and remaining_bytes <= TARGET_ZIG_CACHE_BYTES) {
            break;
        }
        if (obj_dir.deleteTree(io, victim.name)) |_| {
            remaining_dirs -= 1;
            remaining_bytes -|= victim.total_bytes;
            did_evict_any = true;
        } else |_| {}
    }
    if (did_evict_any) {
        if (std.Io.Dir.cwd().openDir(io, ".zig-cache/h", .{ .iterate = true })) |h_val| {
            var h_dir = h_val;
            defer h_dir.close(io);
            var h_it = h_dir.iterate();
            while (h_it.next(io) catch null) |h_ent| {
                if (h_ent.kind == .file) {
                    h_dir.deleteFile(io, h_ent.name) catch {};
                }
            }
        } else |_| {}
    }
}

/// Splits a comma-separated `-Dtest-filter="a,b,c"` option into individual Zig test filter substrings.
fn parseCommaSeparatedTestFilters(
    allocator: std.mem.Allocator,
    raw_filter_opt: ?[]const u8,
    ref_anchor_opt: ?[]const u8,
) []const []const u8 {
    const raw_filter = raw_filter_opt orelse return &.{};
    var list: std.ArrayListUnmanaged([]const u8) = .empty;
    var iter = std.mem.splitScalar(u8, raw_filter, ',');
    while (iter.next()) |piece| {
        const trimmed = std.mem.trim(u8, piece, " \t");
        if (trimmed.len > 0) {
            list.append(allocator, trimmed) catch @panic("OOM");
        }
    }
    if (list.items.len == 0) return &.{};
    if (ref_anchor_opt) |anchor| {
        list.append(allocator, anchor) catch @panic("OOM");
    }
    return list.items;
}

/// Returns `true` when `<lib_dir>/<file_name>` exists and can be opened for reading.
fn hasFileInDir(builder: *std.Build, lib_dir: []const u8, file_name: []const u8) bool {
    const candidate_path = std.fs.path.join(builder.allocator, &.{ lib_dir, file_name }) catch return false;
    if (std.Io.Dir.cwd().openFile(builder.graph.io, candidate_path, .{ .mode = .read_only })) |opened| {
        opened.close(builder.graph.io);
        return true;
    } else |_| {
        return false;
    }
}

/// Returns `true` when `<lib_dir>` contains `liblldCommon.a`, `lldCommon.lib`, or an equivalent `lldCommon` binary.
fn hasLldCommonInDir(builder: *std.Build, lib_dir: []const u8) bool {
    for (LLD_COMMON_CANDIDATES) |file_name| {
        if (hasFileInDir(builder, lib_dir, file_name)) return true;
    }
    return false;
}

/// Returns the first matching `LibCandidate.link_name` present in `lib_dir`, or `null`.
fn findFirstLibCandidate(builder: *std.Build, lib_dir: []const u8, candidates: []const LibCandidate) ?[]const u8 {
    for (candidates) |cand| {
        if (hasFileInDir(builder, lib_dir, cand.file_name)) return cand.link_name;
    }
    return null;
}

/// Extracts the `-l<stem>` name for a static `libLLVM*.a` or `LLVM*.lib` component archive (`null` if non-component).
fn extractLlvmStaticArchiveStem(file_name: []const u8) ?[]const u8 {
    if (std.mem.startsWith(u8, file_name, "libLLVM") and std.mem.endsWith(u8, file_name, ".a")) {
        const stem = file_name["lib".len .. file_name.len - ".a".len];
        if (std.mem.eql(u8, stem, "LLVM-C") or
            std.mem.startsWith(u8, stem, "LLVMTesting") or
            std.mem.startsWith(u8, stem, "LLVMExegesis"))
        {
            return null;
        }
        return stem;
    } else if (std.mem.startsWith(u8, file_name, "LLVM") and std.mem.endsWith(u8, file_name, ".lib")) {
        const stem = file_name[0 .. file_name.len - ".lib".len];
        if (std.mem.eql(u8, stem, "LLVM") or
            std.mem.eql(u8, stem, "LLVM-C") or
            std.mem.startsWith(u8, stem, "LLVMTesting") or
            std.mem.startsWith(u8, stem, "LLVMExegesis"))
        {
            return null;
        }
        return stem;
    }
    return null;
}

/// Discovers and links monolithic shared `LLVM` or all static `LLVM*` archives in `lib_dir` plus host system libraries.
fn linkLlvmAndSystemLibraries(builder: *std.Build, mod: *std.Build.Module, lib_dir: []const u8) void {
    if (findFirstLibCandidate(builder, lib_dir, &LLVM_DYLIB_CANDIDATES)) |shared_llvm| {
        mod.linkSystemLibrary(shared_llvm, .{ .use_pkg_config = .no });
        return;
    }

    var static_stems: std.ArrayListUnmanaged([]const u8) = .empty;
    if (std.Io.Dir.cwd().openDir(builder.graph.io, lib_dir, .{ .iterate = true })) |opened_dir_val| {
        var opened_dir = opened_dir_val;
        defer opened_dir.close(builder.graph.io);
        if (opened_dir.walk(builder.allocator)) |walker_val| {
            var walker = walker_val;
            defer walker.deinit();
            while (walker.next(builder.graph.io) catch null) |entry| {
                if (entry.kind != .file or std.mem.indexOfAny(u8, entry.path, "/\\") != null) continue;
                if (extractLlvmStaticArchiveStem(entry.path)) |raw_stem| {
                    const owned_stem = builder.allocator.dupe(u8, raw_stem) catch @panic("OOM");
                    static_stems.append(builder.allocator, owned_stem) catch @panic("OOM");
                }
            }
        } else |_| {}
    } else |_| {}

    if (static_stems.items.len > 0) {
        std.mem.sort([]const u8, static_stems.items, {}, struct {
            /// Orders discovered `LLVM*` library stems lexicographically for deterministic link lines.
            fn lessThan(_: void, lhs: []const u8, rhs: []const u8) bool {
                return std.mem.order(u8, lhs, rhs) == .lt;
            }
        }.lessThan);
        for (static_stems.items) |llvm_stem| {
            mod.linkSystemLibrary(llvm_stem, .{ .use_pkg_config = .no });
        }
        if (findFirstLibCandidate(builder, lib_dir, &ZLIB_CANDIDATES)) |zlib_name| {
            mod.linkSystemLibrary(zlib_name, .{ .use_pkg_config = .no });
        }
        if (findFirstLibCandidate(builder, lib_dir, &ZSTD_CANDIDATES)) |zstd_name| {
            mod.linkSystemLibrary(zstd_name, .{ .use_pkg_config = .no });
        }
        const os_tag = if (mod.resolved_target) |rt| rt.result.os.tag else @import("builtin").os.tag;
        if (os_tag == .windows) {
            for (WINDOWS_LLVM_SYSTEM_LIBS) |win_lib| {
                mod.linkSystemLibrary(win_lib, .{ .use_pkg_config = .no });
            }
        } else {
            mod.linkSystemLibrary("pthread", .{ .use_pkg_config = .no });
            mod.linkSystemLibrary("m", .{ .use_pkg_config = .no });
            if (os_tag != .macos) {
                mod.linkSystemLibrary("dl", .{ .use_pkg_config = .no });
            }
        }
    } else if (findFirstLibCandidate(builder, lib_dir, &LLVM_C_FALLBACK_CANDIDATES)) |llvm_c_name| {
        mod.linkSystemLibrary(llvm_c_name, .{ .use_pkg_config = .no });
    }
}

/// Wires the optional `-Dllvm-prefix=<path>` C++20 `corex_llvm` static bridge (and `lld` if installed) into `mod`.
fn configureLlvmBridgeForModule(
    builder: *std.Build,
    mod: *std.Build.Module,
    llvm_prefix_opt: ?[]const u8,
) void {
    mod.addIncludePath(builder.path("stage0/src"));
    if (llvm_prefix_opt) |llvm_prefix| {
        const inc_dir = std.fmt.allocPrint(builder.allocator, "{s}/include", .{llvm_prefix}) catch @panic("OOM");
        const lib_dir = std.fmt.allocPrint(builder.allocator, "{s}/lib", .{llvm_prefix}) catch @panic("OOM");
        const has_lld = hasLldCommonInDir(builder, lib_dir);
        mod.addSystemIncludePath(.{ .cwd_relative = inc_dir });
        mod.addLibraryPath(.{ .cwd_relative = lib_dir });
        mod.link_libcpp = true;
        const base_flags: []const []const u8 = if (has_lld)
            &.{
                "-std=c++20",
                "-fno-exceptions",
                "-fno-rtti",
                "-D__STDC_CONSTANT_MACROS",
                "-D__STDC_FORMAT_MACROS",
                "-D__STDC_LIMIT_MACROS",
                "-DCOREX_HAS_LLD=1",
            }
        else
            &.{
                "-std=c++20",
                "-fno-exceptions",
                "-fno-rtti",
                "-D__STDC_CONSTANT_MACROS",
                "-D__STDC_FORMAT_MACROS",
                "-D__STDC_LIMIT_MACROS",
            };
        mod.addCSourceFile(.{
            .file = builder.path("stage0/src/corex_llvm.cpp"),
            .flags = base_flags,
        });
        if (has_lld) {
            for (LLD_DRIVER_LIBS) |lld_lib| {
                mod.linkSystemLibrary(lld_lib, .{ .use_pkg_config = .no });
            }
        }
        linkLlvmAndSystemLibraries(builder, mod, lib_dir);
    }
}

/// Compiles and runs `tools/gen_llm_guide_deflate.zig` to produce the build-time `llm_guide.deflate` asset.
fn buildEmbeddedLlmGuideDeflate(builder: *std.Build) std.Build.LazyPath {
    const deflate_tool_mod = builder.createModule(.{
        .root_source_file = builder.path("tools/gen_llm_guide_deflate.zig"),
        .target = builder.graph.host,
        .optimize = .safe,
    });
    const deflate_tool_exe = builder.addExecutable(.{
        .name = "gen_llm_guide_deflate",
        .root_module = deflate_tool_mod,
    });
    const run_deflate = builder.addRunArtifact(deflate_tool_exe);
    run_deflate.addFileArg(builder.path("docs/llm_guide.md"));
    return run_deflate.addOutputFileArg("llm_guide.deflate");
}

/// Wires shared build options, embedded raw-DEFLATE assets, and optional LLVM bridge into a `corex` `root.zig` module.
fn configureCorexRootModule(
    builder: *std.Build,
    mod: *std.Build.Module,
    build_options: *std.Build.Step.Options,
    llm_guide_deflate: std.Build.LazyPath,
    llvm_prefix_opt: ?[]const u8,
) void {
    mod.addOptions("build_options", build_options);
    mod.addAnonymousImport("llm_guide.deflate", .{ .root_source_file = llm_guide_deflate });
    configureLlvmBridgeForModule(builder, mod, llvm_prefix_opt);
}

/// Unlocks running Windows `corex.exe` images (e.g., an active VS Code `corex lsp` daemon) via atomic
/// `.old` rename + unlocked inode copy so `InstallArtifact` never fails with Win32 `AccessDenied`.
fn unlockRunningWindowsToolchainBinaries(io: std.Io) void {
    if (@import("builtin").os.tag != .windows) return;
    const cwd = std.Io.Dir.cwd();
    const bin_dirs = [_][]const u8{
        "build\\stage0",
        "zig-out\\bin",
    };
    const old_names = [_][]const u8{
        "corex.exe.old",
        "corex.exe.old.1",
        "corex.exe.old.2",
        "corex.exe.old.3",
    };
    for (bin_dirs) |dir_rel| {
        var bin_dir = cwd.openDir(io, dir_rel, .{}) catch continue;
        defer bin_dir.close(io);
        for (old_names) |old_name| {
            bin_dir.deleteFile(io, old_name) catch {};
        }
        if (bin_dir.openFile(io, "corex.exe", .{ .mode = .read_write })) |writable| {
            writable.close(io);
            continue;
        } else |err| switch (err) {
            error.FileNotFound => continue,
            else => {},
        }
        for (old_names) |old_name| {
            if (bin_dir.rename("corex.exe", bin_dir, old_name, io)) |_| {
                bin_dir.copyFile(old_name, bin_dir, "corex.exe", io, .{}) catch {};
                break;
            } else |_| {}
        }
    }
}

/// Attaches either a single surgical `Step.Run` or `PARALLEL_TEST_SHARD_COUNT` parallel shard runs.
fn attachParallelTestRuns(
    builder: *std.Build,
    target_step: *std.Build.Step,
    test_exe: *std.Build.Step.Compile,
    is_surgical: bool,
) void {
    if (is_surgical) {
        target_step.dependOn(&builder.addRunArtifact(test_exe).step);
        return;
    }
    var shard_idx: usize = 0;
    while (shard_idx < PARALLEL_TEST_SHARD_COUNT) : (shard_idx += 1) {
        const shard_run = builder.addRunArtifact(test_exe);
        shard_run.addArg(builder.fmt("--shard={d}/{d}", .{ shard_idx, PARALLEL_TEST_SHARD_COUNT }));
        target_step.dependOn(&shard_run.step);
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Configures the CoreX Stage 0 build graph, artifacts, verification suites, and benchmark steps.
pub fn build(builder: *std.Build) void {
    ensureZigCacheHygiene(builder.allocator, builder.graph.io);
    unlockRunningWindowsToolchainBinaries(builder.graph.io);

    const target = builder.standardTargetOptions(.{});
    const optimize = builder.standardOptimizeOption(.{});
    const llvm_prefix_opt = builder.option(
        []const u8,
        "llvm-prefix",
        "Optional LLVM 20–23 installation prefix enabling the static C++20 corex_llvm bridge",
    );
    const test_filter_opt = builder.option(
        []const u8,
        "test-filter",
        "Optional comma-separated test name substring filter(s) for zig build test / test-fast",
    );
    const test_file_opt = builder.option(
        []const u8,
        "test-file",
        "Optional single test file path (e.g., tests/unit/cli_router_test.zig) for fast surgical runs",
    );
    const test_filters = parseCommaSeparatedTestFilters(
        builder.allocator,
        test_filter_opt,
        "test_root_module_references_all_phase0_submodules",
    );
    const ext_test_filters = parseCommaSeparatedTestFilters(
        builder.allocator,
        test_filter_opt,
        if (test_file_opt == null) "test_runner_references_all" else null,
    );

    const build_options = builder.addOptions();
    build_options.addOption(bool, "has_llvm_cpp_bridge", llvm_prefix_opt != null);
    const llm_guide_deflate = buildEmbeddedLlmGuideDeflate(builder);

    // [1] Define the canonical `corex` Stage 0 library module rooted at `stage0/src/root.zig`:
    const corex_mod = builder.addModule("corex", .{
        .root_source_file = builder.path("stage0/src/root.zig"),
        .target = target,
        .optimize = optimize,
    });
    configureCorexRootModule(builder, corex_mod, build_options, llm_guide_deflate, llvm_prefix_opt);

    // [2] Build the `corex` CLI executable and install into `build/stage0/` and `zig-out/bin/`:
    const exe_mod = builder.createModule(.{
        .root_source_file = builder.path("stage0/src/main.zig"),
        .target = target,
        .optimize = optimize,
        .imports = &.{
            .{ .name = "corex", .module = corex_mod },
        },
    });
    const corex_exe = builder.addExecutable(.{
        .name = "corex",
        .root_module = exe_mod,
    });
    builder.installArtifact(corex_exe);

    const install_stage0 = builder.addInstallArtifact(corex_exe, .{
        .dest_dir = .{ .override = .{ .custom = "../build/stage0" } },
    });
    builder.getInstallStep().dependOn(&install_stage0.step);

    // [3] Configure `zig build run -- <args>`:
    const run_cmd = builder.addRunArtifact(corex_exe);
    run_cmd.step.dependOn(builder.getInstallStep());
    run_cmd.addPassthruArgs();
    builder.step("run", "Run the CoreX Stage 0 compiler CLI").dependOn(&run_cmd.step);

    // [4] Configure `zig build test` (full gate) and `zig build test-fast` (fast `ReleaseSafe` inner-loop suite):
    const test_step = builder.step("test", "Run all CoreX Stage 0 unit, snapshot, fuzz, and drift tests");
    const is_surgical_test = test_file_opt != null or test_filter_opt != null;
    const is_root_inline_test = test_file_opt != null and std.mem.eql(u8, test_file_opt.?, "stage0/src/root.zig");
    const shard_runner_opt: ?std.Build.Step.Compile.TestRunner = if (is_surgical_test)
        null
    else
        .{
            .path = builder.path("tests/shard_test_runner.zig"),
            .mode = .server,
        };

    const external_test_mod = builder.createModule(.{
        .root_source_file = builder.path(test_file_opt orelse "tests/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .imports = &.{
            .{ .name = "corex", .module = corex_mod },
        },
    });
    const external_tests = builder.addTest(.{
        .name = "corex-test-runner",
        .root_module = external_test_mod,
        .filters = ext_test_filters,
        .test_runner = shard_runner_opt,
    });
    if (test_file_opt == null) {
        const root_unit_tests = builder.addTest(.{
            .name = "corex-stage0-unit",
            .root_module = corex_mod,
            .filters = test_filters,
        });
        // Serialize the two monolithic `Step.Compile` steps to prevent concurrent multi-GB `zig.exe` RAM thrashing:
        external_tests.step.dependOn(&root_unit_tests.step);
        test_step.dependOn(&builder.addRunArtifact(root_unit_tests).step);
    }
    attachParallelTestRuns(builder, test_step, external_tests, is_surgical_test);

    const fast_test_optimize: std.builtin.Optimize = if (optimize == .debug and !is_surgical_test)
        .safe
    else
        optimize;
    const fast_corex_mod = if (fast_test_optimize == optimize)
        corex_mod
    else blk_fast: {
        const created_mod = builder.createModule(.{
            .root_source_file = builder.path("stage0/src/root.zig"),
            .target = target,
            .optimize = fast_test_optimize,
        });
        configureCorexRootModule(builder, created_mod, build_options, llm_guide_deflate, llvm_prefix_opt);
        break :blk_fast created_mod;
    };
    const fast_test_mod = if (is_root_inline_test)
        corex_mod
    else
        builder.createModule(.{
            .root_source_file = builder.path(test_file_opt orelse "tests/test_runner_fast.zig"),
            .target = target,
            .optimize = fast_test_optimize,
            .imports = &.{
                .{ .name = "corex", .module = fast_corex_mod },
            },
        });
    const fast_tests = builder.addTest(.{
        .name = "corex-test-fast",
        .root_module = fast_test_mod,
        .filters = if (is_root_inline_test) test_filters else ext_test_filters,
        .test_runner = shard_runner_opt,
    });
    const test_fast_step = builder.step(
        "test-fast",
        "Run fast ReleaseSafe unit, compile-fail, snapshot, and drift tests (skipping 19 heavy fuzzers)",
    );
    if (test_file_opt == null) {
        // Keep `corex-stage0-unit-fast` (324 sub-ms inline Zig unit tests) on `corex_mod` and serialize its compile
        // before `corex-test-fast` so `zig build test-fast` never runs two concurrent multi-GB monolithic `zig.exe` compiles:
        const fast_root_unit_tests = builder.addTest(.{
            .name = "corex-stage0-unit-fast",
            .root_module = corex_mod,
            .filters = test_filters,
        });
        fast_tests.step.dependOn(&fast_root_unit_tests.step);
        test_fast_step.dependOn(&builder.addRunArtifact(fast_root_unit_tests).step);
    }
    attachParallelTestRuns(builder, test_fast_step, fast_tests, is_surgical_test);

    // [5] Configure `zig build bench` (executing all phase benchmark suites in `.fast`; omit COFF `-fstrip` on Windows):
    const bench_optimize: std.builtin.Optimize = if (optimize == .debug) .fast else optimize;
    const is_windows_target = target.result.os.tag == .windows;
    const bench_corex_mod = if (bench_optimize == optimize and is_windows_target)
        corex_mod
    else blk_bench: {
        const created_bench_mod = builder.createModule(.{
            .root_source_file = builder.path("stage0/src/root.zig"),
            .target = target,
            .optimize = bench_optimize,
            .strip = !is_windows_target,
        });
        configureCorexRootModule(builder, created_bench_mod, build_options, llm_guide_deflate, llvm_prefix_opt);
        break :blk_bench created_bench_mod;
    };
    const bench0_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase0_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench0_exe = builder.addExecutable(.{
        .name = "phase0_bench",
        .root_module = bench0_exe_mod,
    });
    const run_bench0 = builder.addRunArtifact(bench0_exe);

    const bench1_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase1_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench1_exe = builder.addExecutable(.{
        .name = "phase1_bench",
        .root_module = bench1_exe_mod,
    });
    const run_bench1 = builder.addRunArtifact(bench1_exe);
    run_bench1.step.dependOn(&run_bench0.step);

    const bench2_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase2_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench2_exe = builder.addExecutable(.{
        .name = "phase2_bench",
        .root_module = bench2_exe_mod,
    });
    const run_bench2 = builder.addRunArtifact(bench2_exe);
    run_bench2.step.dependOn(&run_bench1.step);

    const bench3_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase3_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench3_exe = builder.addExecutable(.{
        .name = "phase3_bench",
        .root_module = bench3_exe_mod,
    });
    const run_bench3 = builder.addRunArtifact(bench3_exe);
    run_bench3.step.dependOn(&run_bench2.step);

    const bench4_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase4_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench4_exe = builder.addExecutable(.{
        .name = "phase4_bench",
        .root_module = bench4_exe_mod,
    });
    const run_bench4 = builder.addRunArtifact(bench4_exe);
    run_bench4.step.dependOn(&run_bench3.step);

    const bench5_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase5_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench5_exe = builder.addExecutable(.{
        .name = "phase5_bench",
        .root_module = bench5_exe_mod,
    });
    const run_bench5 = builder.addRunArtifact(bench5_exe);
    run_bench5.step.dependOn(&run_bench4.step);

    const bench6_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase6_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench6_exe = builder.addExecutable(.{
        .name = "phase6_bench",
        .root_module = bench6_exe_mod,
    });
    const run_bench6 = builder.addRunArtifact(bench6_exe);
    run_bench6.step.dependOn(&run_bench5.step);

    const bench7_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase7_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench7_exe = builder.addExecutable(.{
        .name = "phase7_bench",
        .root_module = bench7_exe_mod,
    });
    const run_bench7 = builder.addRunArtifact(bench7_exe);
    run_bench7.step.dependOn(&run_bench6.step);

    const bench8_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase8_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench8_exe = builder.addExecutable(.{
        .name = "phase8_bench",
        .root_module = bench8_exe_mod,
    });
    const run_bench8 = builder.addRunArtifact(bench8_exe);
    run_bench8.step.dependOn(&run_bench7.step);

    const bench9_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase9_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench9_exe = builder.addExecutable(.{
        .name = "phase9_bench",
        .root_module = bench9_exe_mod,
    });
    const run_bench9 = builder.addRunArtifact(bench9_exe);
    run_bench9.step.dependOn(&run_bench8.step);

    const bench10_exe_mod = builder.createModule(.{
        .root_source_file = builder.path("bench/suites/phase10_bench.zig"),
        .target = target,
        .optimize = bench_optimize,
        .imports = &.{
            .{ .name = "corex", .module = bench_corex_mod },
        },
    });
    const bench10_exe = builder.addExecutable(.{
        .name = "phase10_bench",
        .root_module = bench10_exe_mod,
    });
    const run_bench10 = builder.addRunArtifact(bench10_exe);
    run_bench10.step.dependOn(&run_bench9.step);

    const bench_step = builder.step(
        "bench",
        "Run Phase 0 through Phase 10 statistical performance benchmarks",
    );
    bench_step.dependOn(&run_bench0.step);
    bench_step.dependOn(&run_bench1.step);
    bench_step.dependOn(&run_bench2.step);
    bench_step.dependOn(&run_bench3.step);
    bench_step.dependOn(&run_bench4.step);
    bench_step.dependOn(&run_bench5.step);
    bench_step.dependOn(&run_bench6.step);
    bench_step.dependOn(&run_bench7.step);
    bench_step.dependOn(&run_bench8.step);
    bench_step.dependOn(&run_bench9.step);
    bench_step.dependOn(&run_bench10.step);

    builder.step("bench-phase1", "Run Phase 1 lexer performance benchmarks").dependOn(
        &builder.addRunArtifact(bench1_exe).step,
    );
    builder.step("bench-phase2", "Run Phase 2 parser performance benchmarks").dependOn(
        &builder.addRunArtifact(bench2_exe).step,
    );
    builder.step("bench-phase3", "Run Phase 3 query engine & formatter performance benchmarks").dependOn(
        &builder.addRunArtifact(bench3_exe).step,
    );
    builder.step("bench-phase4", "Run Phase 4 name resolution & type checker performance benchmarks").dependOn(
        &builder.addRunArtifact(bench4_exe).step,
    );
    builder.step("bench-phase5", "Run Phase 5 HIR, MIR, optimizer & MirVm performance benchmarks").dependOn(
        &builder.addRunArtifact(bench5_exe).step,
    );
    builder.step("bench-phase6", "Run Phase 6 MIR SAST, drop elaboration & Pentagon BCE benchmarks").dependOn(
        &builder.addRunArtifact(bench6_exe).step,
    );
    builder.step("bench-phase7", "Run Phase 7 ABI, Tier A C99, Tier B LLVM & C-baseline benchmarks").dependOn(
        &builder.addRunArtifact(bench7_exe).step,
    );
    builder.step("bench-phase8", "Run Phase 8 translate-c, mir_async & C FFI baseline benchmarks").dependOn(
        &builder.addRunArtifact(bench8_exe).step,
    );
    builder.step("bench-phase9", "Run Phase 9 Bounded-MVS, warm VFS mount & CAS crypto benchmarks").dependOn(
        &builder.addRunArtifact(bench9_exe).step,
    );
    builder.step("bench-phase10", "Run Phase 10 100K-LOC incremental LSP & upgrade benchmarks").dependOn(
        &builder.addRunArtifact(bench10_exe).step,
    );

    const bench_exes = [_]*std.Build.Step.Compile{
        bench0_exe,
        bench1_exe,
        bench2_exe,
        bench3_exe,
        bench4_exe,
        bench5_exe,
        bench6_exe,
        bench7_exe,
        bench8_exe,
        bench9_exe,
        bench10_exe,
    };
    const bench_quick_step = builder.step(
        "bench-quick",
        "Run fast inner-loop verification across Phase 0–10 benchmarks (1 warmup, 5 samples)",
    );
    var prev_quick_run: ?*std.Build.Step.Run = null;
    for (bench_exes) |bench_bin| {
        const quick_run = builder.addRunArtifact(bench_bin);
        quick_run.setEnvironmentVariable("COREX_BENCH_QUICK", "1");
        if (prev_quick_run) |prev_step| {
            quick_run.step.dependOn(&prev_step.step);
        }
        bench_quick_step.dependOn(&quick_run.step);
        prev_quick_run = quick_run;
    }
}
