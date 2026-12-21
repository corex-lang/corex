//! Unit Tests for Module & Lexical Scope Name Resolution (`tests/unit/symbol_resolver_test.zig`)
//!
//! Exercises `ScopeArena`, `SymbolTable`, module-level item collection (`resolveModuleSignatures`),
//! `1 File == 1 Module` VFS `use` import resolution (path, alias, group), `pub` visibility hygiene (`E0409`),
//! disjoint `Type` / `Value` / `Const` namespaces, duplicate definitions (`E0408`), explicit
//! `@overload` sets (`DR-02`), unused binding warnings (`W0402`), and bounded Damerau-Levenshtein /
//! Jaro-Winkler "did you mean?" typo suggestions (`E0403`).

const std = @import("std");
const corex = @import("corex");

const symbol_resolver = corex.symbol_resolver;
const type_system = corex.type_system;
const FileId = corex.FileId;
const Span = corex.Span;
const ScopeId = corex.ScopeId;
const TypeId = corex.TypeId;
const StringInterner = corex.StringInterner;
const TokenBuffer = corex.TokenBuffer;
const LosslessCstArena = corex.LosslessCstArena;
const AstArena = corex.AstArena;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const DiagnosticCode = corex.DiagnosticCode;
const ScopeKind = symbol_resolver.ScopeKind;
const Namespace = symbol_resolver.Namespace;
const NamespaceMask = symbol_resolver.NamespaceMask;
const Visibility = symbol_resolver.Visibility;
const SymbolKind = symbol_resolver.SymbolKind;
const SymbolIndex = symbol_resolver.SymbolIndex;
const SymbolTable = symbol_resolver.SymbolTable;
const InternPool = type_system.InternPool;

// -------------------------------------- INTERNALS --------------------------------------

/// Virtual `.cx` file entry for multi-file `1 File == 1 Module` VFS resolution tests.
const VfsTestFile = struct {
    file_id: FileId,
    path: []const u8,
    source: []const u8,
};

/// Helper that runs `typecheckSource` on `source` and returns its `TypecheckResult`.
fn runResolveAndTypecheck(
    allocator: std.mem.Allocator,
    source: []const u8,
) !type_system.TypecheckResult {
    return type_system.typecheckSource(allocator, FileId.fromInt(1), source);
}

/// Mounts `files` in a fresh `CompilerDb` under `src/` (`1 File == 1 Module`) and projects `entry_fid` diagnostics.
fn mountVfsPackageFiles(
    db: *CompilerDb,
    vfs_map: *corex.VfsSourceMap,
    files: []const VfsTestFile,
) !void {
    try db.setPackageSourceRoot(.root, "src");
    var fids_buf: [16]FileId = undefined;
    try std.testing.expect(files.len <= fids_buf.len);
    for (files, 0..) |entry, idx| {
        fids_buf[idx] = entry.file_id;
        try db.setFilePackageId(entry.file_id, .root);
        try db.setFilePath(entry.file_id, entry.path);
        _ = try db.setInput(entry.file_id, entry.source, .low);
    }
    try db.setExplicitLintTargetFiles(fids_buf[0..files.len]);
    try db.discoverAndMountReachableUseGraph(fids_buf[0..files.len], .{ .vfs_map = vfs_map });
}

/// Returns `true` if `sink` contains at least one diagnostic with `expected_code`.
fn hasDiagnosticCode(sink: *const DiagnosticSink, expected_code: DiagnosticCode) bool {
    for (sink.diagnostics.items) |diag| {
        if (diag.code == expected_code) return true;
    }
    return false;
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------- ScopeArena & Namespace Primitives --------------

test "test_symbol_resolver_scope_arena_and_namespace_mask_invariants" {
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();
    var sym_table = try SymbolTable.init(std.testing.allocator, &interner);
    defer sym_table.deinit();

    // [1] `NamespaceMask` membership checks:
    try std.testing.expect(NamespaceMask.TYPE_ONLY.contains(.type_ns));
    try std.testing.expect(!NamespaceMask.TYPE_ONLY.contains(.value_ns));
    try std.testing.expect(NamespaceMask.VALUE_OR_CONST.contains(.value_ns));
    try std.testing.expect(NamespaceMask.VALUE_OR_CONST.contains(.const_ns));
    try std.testing.expect(!NamespaceMask.VALUE_OR_CONST.contains(.type_ns));
    try std.testing.expect(NamespaceMask.ALL.contains(.type_ns));
    try std.testing.expect(NamespaceMask.ALL.contains(.value_ns));
    try std.testing.expect(NamespaceMask.ALL.contains(.const_ns));

    // [2] `ScopeArena` hierarchical allocation and parent chain:
    const base_scopes = sym_table.scope_arena.countScopes();
    const mod_scope = try sym_table.scope_arena.allocScope(
        .module_scope,
        .none,
        .NONE,
        FileId.fromInt(1),
        .{},
    );
    const fn_scope = try sym_table.scope_arena.allocScope(
        .fn_scope,
        mod_scope,
        .NONE,
        FileId.fromInt(1),
        .{ .is_inside_fallible_fn = true },
    );
    const loop_scope = try sym_table.scope_arena.allocScope(
        .loop_scope,
        fn_scope,
        .NONE,
        FileId.fromInt(1),
        .{ .is_inside_loop = true },
    );

    try std.testing.expectEqual(base_scopes + 3, sym_table.scope_arena.countScopes());
    try std.testing.expectEqual(ScopeKind.module_scope, sym_table.scope_arena.getScope(mod_scope).kind);
    try std.testing.expectEqual(mod_scope, sym_table.scope_arena.getScope(fn_scope).parent);
    try std.testing.expectEqual(fn_scope, sym_table.scope_arena.getScope(loop_scope).parent);
    try std.testing.expect(sym_table.scope_arena.getScope(loop_scope).flags.is_inside_loop);
    try std.testing.expect(sym_table.scope_arena.isWithinModule(loop_scope, mod_scope));

    try sym_table.reset(&interner);
    try std.testing.expectEqual(base_scopes, sym_table.scope_arena.countScopes());
}

// -------- Disjoint Namespaces, E0408 & @overload Sets ---------

test "test_symbol_resolver_disjoint_namespaces_duplicate_e0408_and_overload_sets" {
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();
    var sym_table = try SymbolTable.init(std.testing.allocator, &interner);
    defer sym_table.deinit();
    var sink = DiagnosticSink.init(std.testing.allocator);
    defer sink.deinit();

    const root_scope = try sym_table.scope_arena.allocScope(
        .module_scope,
        .none,
        .NONE,
        FileId.fromInt(1),
        .{},
    );

    const widget_name = try interner.intern("Widget");
    const span_a = Span.init(FileId.fromInt(1), 0, 6);
    const span_b = Span.init(FileId.fromInt(1), 10, 16);

    // [1] Defining `Widget` in `.type_ns` and `.value_ns` succeeds without conflict:
    const type_idx = try sym_table.defineSymbol(.{
        .name = widget_name,
        .name_text = interner.get(widget_name),
        .kind = .struct_sym,
        .namespace = .type_ns,
        .visibility = .public,
        .flags = .{},
        .scope_id = root_scope,
        .decl_span = span_a,
    }, &sink);
    const val_idx = try sym_table.defineSymbol(.{
        .name = widget_name,
        .name_text = interner.get(widget_name),
        .kind = .fn_sym,
        .namespace = .value_ns,
        .visibility = .public,
        .flags = .{},
        .scope_id = root_scope,
        .decl_span = span_b,
    }, &sink);

    try std.testing.expect(!type_idx.isNone());
    try std.testing.expect(!val_idx.isNone());
    try std.testing.expect(type_idx != val_idx);
    try std.testing.expect(!sink.hasErrors());

    try std.testing.expectEqual(
        type_idx,
        sym_table.lookupInScopeDirect(root_scope, widget_name, NamespaceMask.TYPE_ONLY),
    );
    try std.testing.expectEqual(
        val_idx,
        sym_table.lookupInScopeDirect(root_scope, widget_name, NamespaceMask.VALUE_ONLY),
    );

    // [2] Duplicate definition in `.type_ns` emits `E0408`:
    _ = try sym_table.defineSymbol(.{
        .name = widget_name,
        .name_text = interner.get(widget_name),
        .kind = .enum_sym,
        .namespace = .type_ns,
        .visibility = .public,
        .flags = .{},
        .scope_id = root_scope,
        .decl_span = Span.init(FileId.fromInt(1), 20, 26),
    }, &sink);
    try std.testing.expect(hasDiagnosticCode(&sink, .e0408_duplicate_definition));

    // [3] `@overload` functions with the same name group cleanly into an `OverloadSet`:
    var ov_sink = DiagnosticSink.init(std.testing.allocator);
    defer ov_sink.deinit();
    const hash_name = try interner.intern("hash_val");
    const ov_first = try sym_table.defineSymbol(.{
        .name = hash_name,
        .name_text = interner.get(hash_name),
        .kind = .fn_sym,
        .namespace = .value_ns,
        .visibility = .public,
        .flags = .{ .is_overload = true },
        .scope_id = root_scope,
        .decl_span = Span.init(FileId.fromInt(1), 30, 38),
    }, &ov_sink);
    const ov_second = try sym_table.defineSymbol(.{
        .name = hash_name,
        .name_text = interner.get(hash_name),
        .kind = .fn_sym,
        .namespace = .value_ns,
        .visibility = .public,
        .flags = .{ .is_overload = true },
        .scope_id = root_scope,
        .decl_span = Span.init(FileId.fromInt(1), 50, 58),
    }, &ov_sink);
    try std.testing.expect(!ov_sink.hasErrors());
    try std.testing.expect(ov_first != ov_second);

    const ov_set = sym_table.getOverloadSet(root_scope, hash_name).?;
    try std.testing.expectEqual(@as(usize, 2), ov_set.members.items.len);
}

// ------------- VFS Use Imports & Visibility E0409 -------------

test "test_symbol_resolver_vfs_use_imports_and_private_visibility_e0409" {
    // [1] Valid `1 File == 1 Module` VFS `use` path, `use` alias, and `use` braced group resolution:
    {
        var db = try CompilerDb.init(std.testing.allocator);
        defer db.deinit();
        var vfs_map = corex.VfsSourceMap.init(std.testing.allocator, &db.interner);
        defer vfs_map.deinit(std.testing.io);

        try mountVfsPackageFiles(&db, &vfs_map, &.{
            .{
                .file_id = FileId.fromInt(1),
                .path = "src/lib.cx",
                .source =
                \\use ./extra.BONUS;
                \\use ./math.{double_val, triple_val as mul3};
                \\pub fn entry(seed: i32): i32 => double_val(seed) + mul3(seed) + BONUS;
                ,
            },
            .{
                .file_id = FileId.fromInt(2),
                .path = "src/math.cx",
                .source =
                \\pub const BASE_OFFSET: i32 = 10;
                \\pub fn double_val(input_val: i32): i32 => input_val + BASE_OFFSET;
                \\pub fn triple_val(input_val: i32): i32 => input_val * 3;
                ,
            },
            .{
                .file_id = FileId.fromInt(3),
                .path = "src/extra.cx",
                .source = "pub const BONUS: i32 = 5;\n",
            },
        });
        const sink = try db.projectFileDiagnostics(FileId.fromInt(1));
        try std.testing.expect(!sink.hasErrors());
        try std.testing.expectEqual(@as(u32, 0), sink.warning_count);
    }

    // [2] Accessing a private function across a module boundary emits `E0409`:
    {
        var db = try CompilerDb.init(std.testing.allocator);
        defer db.deinit();
        var vfs_map = corex.VfsSourceMap.init(std.testing.allocator, &db.interner);
        defer vfs_map.deinit(std.testing.io);

        try mountVfsPackageFiles(&db, &vfs_map, &.{
            .{
                .file_id = FileId.fromInt(1),
                .path = "src/lib.cx",
                .source =
                \\use ./internal_mod.secret_helper;
                \\pub fn caller(val: i32): i32 {
                \\    return secret_helper(val);
                \\}
                ,
            },
            .{
                .file_id = FileId.fromInt(2),
                .path = "src/internal_mod.cx",
                .source =
                \\fn secret_helper(val: i32): i32 {
                \\    return val + 1;
                \\}
                ,
            },
        });
        const sink = try db.projectFileDiagnostics(FileId.fromInt(1));
        try std.testing.expect(hasDiagnosticCode(sink, .e0409_private_symbol_access));
    }

    // [3] Accessing a private struct field from outside its defining module emits `E0409`:
    {
        var db = try CompilerDb.init(std.testing.allocator);
        defer db.deinit();
        var vfs_map = corex.VfsSourceMap.init(std.testing.allocator, &db.interner);
        defer vfs_map.deinit(std.testing.io);

        try mountVfsPackageFiles(&db, &vfs_map, &.{
            .{
                .file_id = FileId.fromInt(1),
                .path = "src/lib.cx",
                .source =
                \\use ./vault.Account;
                \\pub fn inspect_balance(acc: Account): i64 {
                \\    return acc.balance;
                \\}
                ,
            },
            .{
                .file_id = FileId.fromInt(2),
                .path = "src/vault.cx",
                .source =
                \\pub struct Account {
                \\    pub id: u32,
                \\    balance: i64,
                \\}
                ,
            },
        });
        const sink = try db.projectFileDiagnostics(FileId.fromInt(1));
        try std.testing.expect(hasDiagnosticCode(sink, .e0409_private_symbol_access));
    }
}

// ------- Unused Bindings W0402 & Typo Suggestions E0403 -------

test "test_symbol_resolver_unused_binding_w0402_and_typo_suggestion_e0403" {
    // [1] Unresolved identifier with close lexical match emits `E0403` with `did you mean` label & suggestion:
    {
        const typo_src =
            "pub fn calculate(packet_length: i32): i32 {\n" ++
            "    return packet_lenght + 1;\n" ++
            "}\n";

        var res = try runResolveAndTypecheck(std.testing.allocator, typo_src);
        defer res.deinit();
        try std.testing.expect(hasDiagnosticCode(&res.diagnostics, .e0403_unresolved_symbol));
        var has_found_suggestion = false;
        for (res.diagnostics.diagnostics.items) |diag| {
            if (diag.code == .e0403_unresolved_symbol) {
                for (diag.labels) |lbl| {
                    if (std.mem.indexOf(u8, lbl.label, "packet_length") != null) {
                        has_found_suggestion = true;
                    }
                }
                for (diag.suggestions) |sug| {
                    if (std.mem.indexOf(u8, sug.message, "packet_length") != null) {
                        has_found_suggestion = true;
                    }
                }
                for (diag.notes) |note| {
                    if (std.mem.indexOf(u8, note, "packet_length") != null) {
                        has_found_suggestion = true;
                    }
                }
            }
        }
        try std.testing.expect(has_found_suggestion);
    }

    // [2] Unused local variable emits `W0402`, whereas `_`-prefixed local is silent:
    {
        const unused_src =
            "pub fn process(used_param: i32, _ignored_param: i32): i32 {\n" ++
            "    let unused_local: i32 = 42;\n" ++
            "    let _intentionally_unused: i32 = 99;\n" ++
            "    return used_param;\n" ++
            "}\n";

        var res = try runResolveAndTypecheck(std.testing.allocator, unused_src);
        defer res.deinit();
        try std.testing.expect(!res.diagnostics.hasErrors());
        try std.testing.expectEqual(@as(u32, 1), res.diagnostics.warning_count);
        try std.testing.expect(hasDiagnosticCode(&res.diagnostics, .w0402_unused_binding));
    }
}

// -------- Internal Core Gate (E0218) Bypass Hardening ---------

test "test_symbol_resolver_internal_core_gate_blocks_direct_core_and_non_root_bypasses" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();
    var vfs_map = corex.VfsSourceMap.init(std.testing.allocator, &db.interner);
    defer vfs_map.deinit(std.testing.io);

    const core_lib_fid = FileId.fromInt(10);
    const core_mem_fid = FileId.fromInt(12);
    const user_fid = FileId.fromInt(11);
    try db.setFilePackageId(core_lib_fid, .std_core);
    try db.setFilePackageId(core_mem_fid, .std_core);
    try db.setFilePath(core_lib_fid, "core/lib.cx");
    try db.setFilePath(core_mem_fid, "core/mem.cx");
    _ = try db.setInput(core_lib_fid, "pub fn size_of_type[T](): usize => 8;\n", .high);
    _ = try db.setInput(core_mem_fid, "pub fn size_of_type[T](): usize => 8;\n", .high);
    try db.registerRootModule("core", core_lib_fid);
    try db.registerRootModule("cx", core_lib_fid);
    try db.setFilePath(user_fid, "src/main.cx");

    // [1] `use core/mem;`, `use core.size_of_type;`, and `use core.{size_of_type};` emit `E0218` with zero `E0403`:
    const blocked_imports = [_][]const u8{
        "use core/mem;\npub fn entry(): i32 => 0;\n",
        "use core.size_of_type;\npub fn entry(): i32 => 0;\n",
        "use core.{size_of_type};\npub fn entry(): i32 => 0;\n",
    };
    for (blocked_imports) |user_src| {
        _ = try db.setInput(user_fid, user_src, .low);
        try db.discoverAndMountReachableUseGraph(&.{user_fid}, .{ .vfs_map = &vfs_map });
        _ = try db.resolveSignatures(user_fid);
        const sig_sink = db.getSignatureDiagnostics(user_fid).?;
        const has_e0218 = hasDiagnosticCode(sig_sink, .e0218_direct_core_import_forbidden) or
            (if (db.discovery_diagnostics.get(user_fid.asInt())) |disc_sink|
                hasDiagnosticCode(&disc_sink, .e0218_direct_core_import_forbidden)
            else
                false);
        try std.testing.expect(has_e0218);
        try std.testing.expect(!hasDiagnosticCode(sig_sink, .e0403_unresolved_symbol));
    }

    // [2] Non-root segment (`use ./dummy/core;`) never falls back to global `core` (`E0023`):
    _ = try db.setInput(user_fid, "use ./dummy/core;\npub fn entry(): i32 => 0;\n", .low);
    try db.discoverAndMountReachableUseGraph(&.{user_fid}, .{ .vfs_map = &vfs_map });
    const proj_dummy = try db.projectFileDiagnostics(user_fid);
    try std.testing.expect(hasDiagnosticCode(proj_dummy, .e0023_invalid_or_missing_module_file));

    // [3] Enabling `--internal-core` allows `use core/mem;` cleanly:
    try db.setInternalCore(true);
    _ = try db.setInput(user_fid, "use core/mem;\npub fn entry(): usize => mem.size_of_type[u64]();\n", .low);
    try db.discoverAndMountReachableUseGraph(&.{ core_lib_fid, core_mem_fid, user_fid }, .{ .vfs_map = &vfs_map });
    _ = try db.resolveSignatures(user_fid);
    const allowed_sink = db.getSignatureDiagnostics(user_fid).?;
    try std.testing.expect(!allowed_sink.hasErrors());
}

// ----------- Retired std Namespace & cx/meta Scopes -----------

test "test_symbol_resolver_retired_std_namespace_and_cx_meta_atomic_scopes" {
    // [1] `ensureCxMetaScope` parents `meta` and `atomic` under `cx_root_scope` without synthesizing `"std"`:
    {
        var interner = try StringInterner.init(std.testing.allocator);
        defer interner.deinit();
        var sym_table = try SymbolTable.init(std.testing.allocator, &interner);
        defer sym_table.deinit();

        const meta_scope = try sym_table.ensureCxMetaScope(&interner);
        try std.testing.expect(!meta_scope.isNone());
        try std.testing.expectEqual(meta_scope, sym_table.cx_meta_scope);
        try std.testing.expect(!sym_table.cx_root_scope.isNone());
        try std.testing.expect(!sym_table.cx_atomic_scope.isNone());
        try std.testing.expectEqual(
            sym_table.cx_root_scope,
            sym_table.scope_arena.getScope(meta_scope).parent,
        );

        const std_id = try interner.intern("std");
        try std.testing.expect(
            sym_table.lookupInScopeDirect(sym_table.prelude_scope, std_id, NamespaceMask.ALL).isNone(),
        );
    }

    // [2] `use std/meta.TypeInfo;` emits `E0403`, whereas `use cx/meta.TypeInfo;` and `use cx/atomic.Ordering;` resolve cleanly:
    {
        var retired_std_res = try runResolveAndTypecheck(
            std.testing.allocator,
            "use std/meta.TypeInfo;\npub fn entry(): i32 => 0;\n",
        );
        defer retired_std_res.deinit();
        try std.testing.expect(hasDiagnosticCode(&retired_std_res.diagnostics, .e0403_unresolved_symbol));

        var cx_meta_res = try runResolveAndTypecheck(
            std.testing.allocator,
            "use cx/meta.TypeInfo;\nuse cx/atomic.Ordering;\npub fn entry(_ord: Ordering, _ti: TypeInfo): i32 => 0;\n",
        );
        defer cx_meta_res.deinit();
        try std.testing.expect(!cx_meta_res.diagnostics.hasErrors());
    }

    // [3] `BUILTIN_TYPE_AND_GROUP_MAP` provides $O(1)$ lookup across primitive types and groups:
    try std.testing.expectEqual(TypeId.f32_ty, symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("f32").?);
    try std.testing.expectEqual(TypeId.f64_ty, symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("f64").?);
    try std.testing.expectEqual(TypeId.usize_ty, symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("usize").?);
    try std.testing.expectEqual(TypeId.opaque_ty, symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("opaque").?);
    try std.testing.expectEqual(TypeId.group_number, symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("Number").?);
    try std.testing.expect(symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("Numeric") == null);
    try std.testing.expect(symbol_resolver.BUILTIN_TYPE_AND_GROUP_MAP.get("NotABuiltin") == null);
}

// ------------- 4-Tier Visibility & DR-22 Builtins -------------

test "test_symbol_resolver_dr22_four_tier_visibility_pub_super_and_pub_pkg" {
    try std.testing.expect(!Visibility.private.isPublicOutsidePkg());
    try std.testing.expect(!Visibility.pub_super.isPublicOutsidePkg());
    try std.testing.expect(!Visibility.pub_pkg.isPublicOutsidePkg());
    try std.testing.expect(Visibility.public.isPublicOutsidePkg());

    // [1] `pub(super)` in `src/parent_mod/child_mod.cx` is visible in `src/parent_mod.cx`, and `pub(pkg)` across siblings:
    {
        var ok_db = try CompilerDb.init(std.testing.allocator);
        defer ok_db.deinit();
        var ok_vfs = corex.VfsSourceMap.init(std.testing.allocator, &ok_db.interner);
        defer ok_vfs.deinit(std.testing.io);

        try mountVfsPackageFiles(&ok_db, &ok_vfs, &.{
            .{
                .file_id = FileId.fromInt(1),
                .path = "src/lib.cx",
                .source =
                \\use ./pkg_sibling;
                \\use ./parent_mod;
                \\pub fn entry(): i32 => pkg_sibling.pkg_shared() + parent_mod.call_child();
                ,
            },
            .{
                .file_id = FileId.fromInt(2),
                .path = "src/pkg_sibling.cx",
                .source = "pub(pkg) fn pkg_shared(): i32 => 10;\n",
            },
            .{
                .file_id = FileId.fromInt(3),
                .path = "src/parent_mod.cx",
                .source =
                \\use ./parent_mod/child_mod;
                \\pub fn call_child(): i32 => child_mod.up_one();
                ,
            },
            .{
                .file_id = FileId.fromInt(4),
                .path = "src/parent_mod/child_mod.cx",
                .source = "pub(super) fn up_one(): i32 => 20;\n",
            },
        });
        try std.testing.expect(!(try ok_db.projectFileDiagnostics(FileId.fromInt(1))).hasErrors());
        try std.testing.expect(!(try ok_db.projectFileDiagnostics(FileId.fromInt(3))).hasErrors());
    }

    // [2] Accessing `pub(super)` in `src/outer_mod/inner_mod/leaf.cx` from root `src/lib.cx` is rejected:
    {
        var bad_db = try CompilerDb.init(std.testing.allocator);
        defer bad_db.deinit();
        var bad_vfs = corex.VfsSourceMap.init(std.testing.allocator, &bad_db.interner);
        defer bad_vfs.deinit(std.testing.io);

        try mountVfsPackageFiles(&bad_db, &bad_vfs, &.{
            .{
                .file_id = FileId.fromInt(1),
                .path = "src/lib.cx",
                .source =
                \\use ./outer_mod/inner_mod/leaf.only_inner;
                \\pub fn forbidden_grandparent(): i32 => only_inner();
                ,
            },
            .{
                .file_id = FileId.fromInt(2),
                .path = "src/outer_mod/inner_mod/leaf.cx",
                .source = "pub(super) fn only_inner(): i32 => 5;\n",
            },
        });
        const bad_sink = try bad_db.projectFileDiagnostics(FileId.fromInt(1));
        try std.testing.expect(
            hasDiagnosticCode(bad_sink, .e0433_inaccessible_field_or_visibility) or
                hasDiagnosticCode(bad_sink, .e0409_private_symbol_access),
        );
    }
}

// ----------- DR-24 Consolidated @repr/@link & E0239 -----------

test "test_symbol_resolver_dr24_repr_link_allow_masks_and_retired_e0239" {
    try std.testing.expect(
        symbol_resolver.AllowLintMask.fromLintName("W0119").?.isCodeAllowed(.w0119_useless_format_string),
    );
    try std.testing.expect(
        symbol_resolver.AllowLintMask.fromLintName("W0120").?.isCodeAllowed(.w0120_uninterpolated_fmt_placeholder),
    );
    try std.testing.expect(
        symbol_resolver.AllowLintMask.fromLintName("W0333").?.isCodeAllowed(.w0333_redundant_private_contract),
    );

    // [1] Positive `@repr` (`C`, `packed`, `.CacheLine`, `zero_pad`, `transparent`) and `@link(name: …, section: …)`:
    const valid_dr24_attrs_src =
        \\@repr(C, packed: 4, align: .CacheLine, zero_pad: true)
        \\pub struct SlabDescriptor {
        \\    pub dma_addr: u64,
        \\}
        \\@repr(transparent)
        \\pub struct RawHandle {
        \\    pub raw_bits: u32,
        \\}
        \\@inline(always) @link(name: "cx_fast_dispatch", section: ".text.hot")
        \\pub fn fast_dispatch(): i32 {
        \\    return 1;
        \\}
    ;
    var ok_res = try runResolveAndTypecheck(std.testing.allocator, valid_dr24_attrs_src);
    defer ok_res.deinit();
    try std.testing.expect(!ok_res.diagnostics.hasErrors());

    const mod_scope = ok_res.symbol_table.file_module_scopes.get(1).?;
    const slab_sym = ok_res.symbol_table.getSymbol(
        ok_res.symbol_table.lookupInScopeDirect(
            mod_scope,
            try ok_res.interner.intern("SlabDescriptor"),
            NamespaceMask.TYPE_ONLY,
        ),
    );
    try std.testing.expect(slab_sym.contract_flags.is_repr_c);
    try std.testing.expect(slab_sym.contract_flags.is_packed);
    try std.testing.expectEqual(@as(u32, 4), slab_sym.packedCapBytes());
    try std.testing.expect(slab_sym.contract_flags.is_cache_aligned);
    try std.testing.expect(slab_sym.contract_flags.is_zero_pad);

    const wrap_sym = ok_res.symbol_table.getSymbol(
        ok_res.symbol_table.lookupInScopeDirect(
            mod_scope,
            try ok_res.interner.intern("RawHandle"),
            NamespaceMask.TYPE_ONLY,
        ),
    );
    try std.testing.expect(wrap_sym.isReprTransparent());

    const dispatch_sym = ok_res.symbol_table.getSymbol(
        ok_res.symbol_table.lookupInScopeDirect(
            mod_scope,
            try ok_res.interner.intern("fast_dispatch"),
            NamespaceMask.VALUE_ONLY,
        ),
    );
    try std.testing.expectEqual(symbol_resolver.InlineAttrMode.always, dispatch_sym.inlineMode());
    try std.testing.expectEqualStrings("cx_fast_dispatch", dispatch_sym.link_name_text);
    try std.testing.expectEqualStrings(".text.hot", dispatch_sym.link_section_name);

    // [2] Retired `@repr_c`, `@packed`, `@align(N)`, `@cache_aligned`, `@zero_pad`, `@link_name`, `@link_section` -> `E0239`:
    const retired_attrs_src =
        \\@repr_c
        \\@packed
        \\@align(16)
        \\@zero_pad
        \\pub struct LegacyWire {
        \\    pub tag: u8,
        \\}
        \\@cache_aligned
        \\pub struct LegacyCache {
        \\    pub slot: u64,
        \\}
        \\@link_name("cx_legacy_fn")
        \\@link_section(".text.legacy")
        \\pub fn legacy_hook(): i32 {
        \\    return 0;
        \\}
    ;
    var retired_res = try runResolveAndTypecheck(std.testing.allocator, retired_attrs_src);
    defer retired_res.deinit();
    try std.testing.expect(hasDiagnosticCode(&retired_res.diagnostics, .e0239_retired_layout_or_link_attribute));

    var e0239_hits: usize = 0;
    for (retired_res.diagnostics.diagnostics.items) |diag_item| {
        if (diag_item.code == .e0239_retired_layout_or_link_attribute) {
            e0239_hits += 1;
            try std.testing.expect(diag_item.suggestions.len >= 1);
        }
    }
    try std.testing.expectEqual(@as(usize, 3), e0239_hits);
}

test "test_phase111c_w0402_exempts_positional_trait_impl_params_and_flags_locals" {
    const trait_src =
        \\pub struct FmtSpec {
        \\    pub width: u32,
        \\}
        \\pub trait CustomFmt {
        \\    fn render(&self, spec: FmtSpec): u32;
        \\}
        \\pub struct Metric {
        \\    pub count: u32,
        \\}
        \\impl CustomFmt for Metric {
        \\    pub fn render(&self, spec: FmtSpec): u32 {
        \\        let unused_local = 7_u32;
        \\        return self.count;
        \\    }
        \\}
        \\impl Metric {
        \\    pub fn inherent_render(&self, unused_param: FmtSpec): u32 {
        \\        return self.count;
        \\    }
        \\}
    ;
    var check_res = try runResolveAndTypecheck(std.testing.allocator, trait_src);
    defer check_res.deinit();
    try std.testing.expect(!check_res.diagnostics.hasErrors());

    var flagged_spec = false;
    var flagged_unused_local = false;
    var flagged_unused_param = false;
    for (check_res.diagnostics.diagnostics.items) |diag_item| {
        if (diag_item.code != .w0402_unused_binding) continue;
        if (std.mem.indexOf(u8, diag_item.message, "`spec`") != null) flagged_spec = true;
        if (std.mem.indexOf(u8, diag_item.message, "`unused_local`") != null) flagged_unused_local = true;
        if (std.mem.indexOf(u8, diag_item.message, "`unused_param`") != null) flagged_unused_param = true;
    }
    try std.testing.expect(!flagged_spec);
    try std.testing.expect(flagged_unused_local);
    try std.testing.expect(flagged_unused_param);

    // [2] `pub trait` methods without explicit `pub` inherit enclosing trait visibility across modules:
    {
        var trait_db = try CompilerDb.init(std.testing.allocator);
        defer trait_db.deinit();
        var trait_vfs = corex.VfsSourceMap.init(std.testing.allocator, &trait_db.interner);
        defer trait_vfs.deinit(std.testing.io);

        try mountVfsPackageFiles(&trait_db, &trait_vfs, &.{
            .{
                .file_id = FileId.fromInt(1),
                .path = "src/lib.cx",
                .source =
                \\use ./traits;
                \\pub fn hash_once[D: traits.Digest](state: &mut D, value: u64): u64 {
                \\    state.write_word(value);
                \\    return state.finish();
                \\}
                ,
            },
            .{
                .file_id = FileId.fromInt(2),
                .path = "src/traits.cx",
                .source =
                \\pub trait Digest {
                \\    fn write_word(&mut self, word: u64);
                \\    fn finish(&self): u64 {
                \\        return 0_u64;
                \\    }
                \\}
                ,
            },
        });
        const cross_sink = try trait_db.projectFileDiagnostics(FileId.fromInt(1));
        try std.testing.expect(!cross_sink.hasErrors());
        try std.testing.expect(!hasDiagnosticCode(cross_sink, .e0409_private_symbol_access));
    }
}

// ------- Forward Const Array Lengths & Multi-Leaf W0404 -------

test "test_symbol_resolver_forward_const_array_length_and_braced_use_w0404" {
    // [1] Struct array fields in `TYPES` referencing `const` items declared below in `CONSTS`:
    const forward_const_src =
        \\@repr(C)
        \\pub struct TlsBinState {
        \\    pub free_heads: [*mut u8; BIN_COUNT],
        \\    pub bump_rem: [u16; BIN_COUNT],
        \\}
        \\
        \\const BIN_COUNT: usize = 12_usize;
        \\
        \\pub fn tls_state_bytes(): usize {
        \\    return @size_of[TlsBinState]();
        \\}
    ;
    var fwd_res = try runResolveAndTypecheck(std.testing.allocator, forward_const_src);
    defer fwd_res.deinit();
    try std.testing.expect(!fwd_res.diagnostics.hasErrors());
    try std.testing.expectEqual(@as(u32, 0), fwd_res.diagnostics.warning_count);

    const root_scope = fwd_res.symbol_table.file_module_scopes.get(FileId.fromInt(1).asInt()).?;
    const tls_sym_idx = fwd_res.symbol_table.lookupInScopeDirect(
        root_scope,
        try fwd_res.interner.intern("TlsBinState"),
        NamespaceMask.TYPE_ONLY,
    );
    const tls_scope = fwd_res.symbol_table.getSymbol(tls_sym_idx).target_scope;
    const heads_sym_idx = fwd_res.symbol_table.lookupInScopeDirect(
        tls_scope,
        try fwd_res.interner.intern("free_heads"),
        NamespaceMask.VALUE_ONLY,
    );
    const heads_ty = fwd_res.symbol_table.getSymbol(heads_sym_idx).type_id;
    try std.testing.expect(!heads_ty.isError());
    try std.testing.expectEqual(@as(u32, 12), fwd_res.type_pool.getNode(heads_ty).rhs);

    // [2] `CompilerDb` braced `use ./extra.{BONUS};` keeps `leaf_tree_cst` intact across `typecheckBody` (`0` `W0404`):
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();
    var vfs_map = corex.VfsSourceMap.init(std.testing.allocator, &db.interner);
    defer vfs_map.deinit(std.testing.io);
    try mountVfsPackageFiles(&db, &vfs_map, &.{
        .{
            .file_id = FileId.fromInt(77),
            .path = "src/lib.cx",
            .source =
            \\use ./extra.{BONUS};
            \\pub fn compute_bonus(seed: i32): i32 {
            \\    return seed + BONUS;
            \\}
            ,
        },
        .{
            .file_id = FileId.fromInt(78),
            .path = "src/extra.cx",
            .source = "pub const BONUS: i32 = 5;\n",
        },
    });
    const proj_sink = try db.projectFileDiagnostics(FileId.fromInt(77));
    try std.testing.expect(!hasDiagnosticCode(proj_sink, .w0404_unused_import));
    try std.testing.expect(!proj_sink.hasErrors());
}

// ------- Phase 11.4b Tuple Structs, bit_field & cx.meta -------

test "test_phase114b_tuple_struct_ctor_visibility_bit_field_padding_and_cx_meta_stubs" {
    const phase114b_sym_src =
        \\use cx/meta.{MetaTypeId, VariantKind, ComptimeStrBuilder};
        \\
        \\@repr(transparent)
        \\pub struct PublicId(pub u64);
        \\
        \\pub struct MixedPair(pub u32, pub(pkg) u16);
        \\
        \\@repr(transparent)
        \\pub struct LockedId(u64);
        \\
        \\pub bit_field WireHdr: u8 {
        \\    pub fin: bool,
        \\    _: 3 = 0b101,
        \\    pub(pkg) opcode: u8[4],
        \\}
        \\
        \\pub comptime fn use_meta_imports(id_val: MetaTypeId, kind_val: VariantKind, bld_ref: &ComptimeStrBuilder): usize {
        \\    _ = (id_val, kind_val);
        \\    return bld_ref.len();
        \\}
    ;
    var check_res = try runResolveAndTypecheck(std.testing.allocator, phase114b_sym_src);
    defer check_res.deinit();
    try std.testing.expect(!check_res.diagnostics.hasErrors());
    try std.testing.expect(!hasDiagnosticCode(&check_res.diagnostics, .w0404_unused_import));

    const root_scope = check_res.symbol_table.file_module_scopes.get(FileId.fromInt(1).asInt()).?;

    // [1] `PublicId(pub u64)` -> constructor visibility is `.public`:
    const pub_id_idx = check_res.symbol_table.lookupInScopeDirect(
        root_scope,
        try check_res.interner.intern("PublicId"),
        NamespaceMask.TYPE_ONLY,
    );
    const pub_id_sym = check_res.symbol_table.getSymbol(pub_id_idx).*;
    try std.testing.expect(pub_id_sym.sym_extra_flags.is_tuple_struct);
    const pub_id_ctor = check_res.symbol_table.lookupInScopeDirect(
        pub_id_sym.target_scope,
        try check_res.interner.intern("PublicId"),
        NamespaceMask.VALUE_ONLY,
    );
    try std.testing.expect(!pub_id_ctor.isNone());
    try std.testing.expect(check_res.symbol_table.getSymbol(pub_id_ctor).extra_flags.is_constructor);
    try std.testing.expect(check_res.symbol_table.getSymbol(pub_id_ctor).sym_extra_flags.is_tuple_struct_ctor);
    try std.testing.expectEqual(Visibility.public, check_res.symbol_table.getSymbol(pub_id_ctor).visibility);

    // [2] `MixedPair(pub u32, pub(pkg) u16)` -> constructor visibility clamps to `.pub_pkg`, fields `"0"` & `"1"` registered:
    const mixed_idx = check_res.symbol_table.lookupInScopeDirect(
        root_scope,
        try check_res.interner.intern("MixedPair"),
        NamespaceMask.TYPE_ONLY,
    );
    const mixed_scope = check_res.symbol_table.getSymbol(mixed_idx).target_scope;
    const mixed_f0 = check_res.symbol_table.lookupInScopeDirect(
        mixed_scope,
        try check_res.interner.intern("0"),
        NamespaceMask.VALUE_ONLY,
    );
    const mixed_f1 = check_res.symbol_table.lookupInScopeDirect(
        mixed_scope,
        try check_res.interner.intern("1"),
        NamespaceMask.VALUE_ONLY,
    );
    const mixed_ctor = check_res.symbol_table.lookupInScopeDirect(
        mixed_scope,
        try check_res.interner.intern("MixedPair"),
        NamespaceMask.VALUE_ONLY,
    );
    try std.testing.expectEqual(Visibility.public, check_res.symbol_table.getSymbol(mixed_f0).visibility);
    try std.testing.expectEqual(Visibility.pub_pkg, check_res.symbol_table.getSymbol(mixed_f1).visibility);
    try std.testing.expectEqual(Visibility.pub_pkg, check_res.symbol_table.getSymbol(mixed_ctor).visibility);

    // [3] `LockedId(u64)` -> omitted field visibility defaults to `.private`, clamping constructor to `.private`:
    const locked_idx = check_res.symbol_table.lookupInScopeDirect(
        root_scope,
        try check_res.interner.intern("LockedId"),
        NamespaceMask.TYPE_ONLY,
    );
    const locked_ctor = check_res.symbol_table.lookupInScopeDirect(
        check_res.symbol_table.getSymbol(locked_idx).target_scope,
        try check_res.interner.intern("LockedId"),
        NamespaceMask.VALUE_ONLY,
    );
    try std.testing.expectEqual(Visibility.private, check_res.symbol_table.getSymbol(locked_ctor).visibility);

    // [4] `WireHdr` `bit_field` skips `_` in `member_scope` while recording `fin` and `opcode`:
    const wire_idx = check_res.symbol_table.lookupInScopeDirect(
        root_scope,
        try check_res.interner.intern("WireHdr"),
        NamespaceMask.TYPE_ONLY,
    );
    const wire_scope = check_res.symbol_table.getSymbol(wire_idx).target_scope;
    try std.testing.expect(
        check_res.symbol_table.lookupInScopeDirect(
            wire_scope,
            try check_res.interner.intern("_"),
            NamespaceMask.VALUE_ONLY,
        ).isNone(),
    );
    const opcode_idx = check_res.symbol_table.lookupInScopeDirect(
        wire_scope,
        try check_res.interner.intern("opcode"),
        NamespaceMask.VALUE_ONLY,
    );
    try std.testing.expect(!opcode_idx.isNone());
    try std.testing.expectEqual(Visibility.pub_pkg, check_res.symbol_table.getSymbol(opcode_idx).visibility);

    // [5] Cross-module multi-trait `dyn (tr.ReadTrait & tr.WriteTrait)` marks both imported traits used (`0` `W0404`),
    // while calling `tr.SecretId(9)` from outside `tr` emits `E0433`:
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();
    var vfs_map = corex.VfsSourceMap.init(std.testing.allocator, &db.interner);
    defer vfs_map.deinit(std.testing.io);
    try mountVfsPackageFiles(&db, &vfs_map, &.{
        .{
            .file_id = FileId.fromInt(90),
            .path = "src/lib.cx",
            .source =
            \\use ./tr.{ReadTrait, WriteTrait, SecretId};
            \\pub fn use_dyn(handle: &(dyn (ReadTrait & WriteTrait))): u32 {
            \\    _ = SecretId(9_u64);
            \\    return handle.read_u32();
            \\}
            ,
        },
        .{
            .file_id = FileId.fromInt(91),
            .path = "src/tr.cx",
            .source =
            \\pub trait ReadTrait {
            \\    fn read_u32(&self): u32;
            \\}
            \\pub trait WriteTrait {
            \\    fn write_u32(&mut self, val: u32);
            \\}
            \\pub struct SecretId(u64);
            ,
        },
    });
    const cross_sink = try db.projectFileDiagnostics(FileId.fromInt(90));
    try std.testing.expect(!hasDiagnosticCode(cross_sink, .w0404_unused_import));
    try std.testing.expect(
        hasDiagnosticCode(cross_sink, .e0433_inaccessible_field_or_visibility) or
            hasDiagnosticCode(cross_sink, .e0409_private_symbol_access),
    );
}
