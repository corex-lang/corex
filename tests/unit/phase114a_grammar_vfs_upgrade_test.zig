//! Phase 11.4a Final Surface Grammar, `1 File == 1 Module` VFS & `corex upgrade` Verification Suite
//!
//! Deterministically exercises all 31 new `Phase 11.4a` `DiagnosticCode`s (`E0023`–`E0025`,
//! `E0241`–`E0246`, `E0250`–`E0254`, `E0257`, `E0260`–`E0264`, `E0442`–`E0443`, `E0456`–`E0459`,
//! `W0211`, `W0216`–`W0217`, `W0220`–`W0221`) with paired negative triggers and positive `0`-error
//! counterparts, plus all 20 new `UpgradeRuleId`s (`UR-29-00`–`02`, `UR-30-00`–`05`, `UR-31-02`,
//! `UR-32-00`–`05`, `UR-26-00`–`03`) across in-memory `upgradeSource` and filesystem `corex upgrade`.

const std = @import("std");
const corex = @import("corex");

const CompilerDb = corex.CompilerDb;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const FileId = corex.FileId;
const StringInterner = corex.StringInterner;
const UpgradeRuleId = corex.UpgradeRuleId;
const VfsSourceMap = corex.VfsSourceMap;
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

/// Paired negative parser/syntax snippet and expected `DiagnosticCode`.
const SyntaxDiagCase = struct {
    /// Label identifying the test case on failure.
    label: []const u8,
    /// `.cx` source expected to trigger `expected_code`.
    source: []const u8,
    /// Expected `Phase 11.4a` `DiagnosticCode`.
    expected_code: DiagnosticCode,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Atomic counter isolating `.zig-cache/phase114a_test_*` scratch directories across threads.
var next_scratch_id: std.atomic.Value(u32) = .init(1);

// -------------------------------------- INTERNALS --------------------------------------

// ------------------ Diagnostic & VFS Helpers ------------------

/// Returns `true` when `sink` contains at least one diagnostic matching `target_code`.
fn hasDiagnosticCode(sink: *const DiagnosticSink, target_code: DiagnosticCode) bool {
    for (sink.asSlice()) |diag_item| {
        if (diag_item.code == target_code) return true;
    }
    return false;
}

/// Parses `source` into fresh syntax arenas and asserts `expected_code` is emitted.
fn expectParseEmitsCode(
    allocator: std.mem.Allocator,
    case_item: SyntaxDiagCase,
    file_seed: u32,
) !void {
    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var tok_buf = corex.TokenBuffer.init(allocator);
    defer tok_buf.deinit();
    var cst_arena = corex.LosslessCstArena.init(allocator);
    defer cst_arena.deinit();
    var ast_arena = corex.AstArena.init(allocator);
    defer ast_arena.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    _ = try corex.parseSource(
        case_item.source,
        FileId.fromInt(file_seed),
        &tok_buf,
        &cst_arena,
        &ast_arena,
        &sink,
        &interner,
    );
    if (!hasDiagnosticCode(&sink, case_item.expected_code)) {
        std.debug.print(
            "Case `{s}` did not emit `{s}`; actual count={d}\n",
            .{ case_item.label, case_item.expected_code.asCodeStr(), sink.countDiagnostics() },
        );
    }
    try std.testing.expect(hasDiagnosticCode(&sink, case_item.expected_code));
}

/// Creates an isolated `.zig-cache/phase114a_test_<label>_<seq>` directory on disk.
fn createScratchWorkspace(allocator: std.mem.Allocator, io: std.Io, label: []const u8) ![]u8 {
    const dir_path = try std.fmt.allocPrint(
        allocator,
        ".zig-cache/phase114a_test_{s}_{d}",
        .{ label, next_scratch_id.fetchAdd(1, .monotonic) },
    );
    errdefer allocator.free(dir_path);
    std.Io.Dir.cwd().deleteTree(io, dir_path) catch {};
    try std.Io.Dir.cwd().createDirPath(io, dir_path);
    return dir_path;
}

/// Deletes `dir_path` recursively and frees its path buffer.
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

/// Reads `<base_dir>/<rel_path>` from disk into an owned slice.
fn readWorkspaceFile(
    allocator: std.mem.Allocator,
    io: std.Io,
    base_dir: []const u8,
    rel_path: []const u8,
) ![]u8 {
    const joined = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ base_dir, rel_path });
    defer allocator.free(joined);
    return std.Io.Dir.cwd().readFileAlloc(io, joined, allocator, .limited(2 * 1024 * 1024));
}

/// Returns `true` when `<base_dir>/<rel_path>` exists on disk.
fn hasWorkspaceFile(
    allocator: std.mem.Allocator,
    io: std.Io,
    base_dir: []const u8,
    rel_path: []const u8,
) !bool {
    const joined = try std.fmt.allocPrint(allocator, "{s}/{s}", .{ base_dir, rel_path });
    defer allocator.free(joined);
    if (std.Io.Dir.cwd().openFile(io, joined, .{ .mode = .read_only })) |file_handle| {
        file_handle.close(io);
        return true;
    } else |_| {
        return false;
    }
}

/// Runs `router.runCli` with `args`, asserting monochrome output with zero colored emojis.
fn runCliInProcess(
    allocator: std.mem.Allocator,
    io: std.Io,
    env_map: ?*const std.process.Environ.Map,
    args: []const []const u8,
) !CliCapture {
    var out_alloc = std.Io.Writer.Allocating.init(allocator);
    defer out_alloc.deinit();
    var err_alloc = std.Io.Writer.Allocating.init(allocator);
    defer err_alloc.deinit();

    const exit_code = try router.runCli(
        allocator,
        io,
        env_map,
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

// ---------------------------------------- MAIN -----------------------------------------

test "test_phase114a_parser_retired_and_malformed_syntax_diagnostics_e0241_to_e0264_e0458_e0459" {
    const allocator = std.testing.allocator;

    const negative_cases = [_]SyntaxDiagCase{
        .{
            .label = "E0241 retired = fn body",
            .source = "pub fn old_eq(val: i32): i32 = val + 1;\n",
            .expected_code = .e0241_retired_eq_fn_body,
        },
        .{
            .label = "E0242 => { block } fn body",
            .source = "pub fn bad_arrow_blk(val: i32): i32 => { return val; }\n",
            .expected_code = .e0242_arrow_fn_with_block,
        },
        .{
            .label = "E0243 braced stmt trailing call",
            .source = "pub fn bad_trail(cond: bool, cb: fn()) { if cond { cb }() }\n",
            .expected_code = .e0243_braced_stmt_trailing_call_or_index,
        },
        .{
            .label = "E0244 retired -> return type",
            .source = "pub fn old_arrow(val: i32) -> i32 { return val; }\n",
            .expected_code = .e0244_retired_arrow_return_type,
        },
        .{
            .label = "E0245 malformed closure delimiter",
            .source = "pub fn bad_clos() { let fn_v = |val: i32|: i32 val + 1; _ = fn_v; }\n",
            .expected_code = .e0245_malformed_closure_body_delimiter,
        },
        .{
            .label = "E0246 unparenthesized postfix ? on fn type",
            .source = "pub type BadFnOpt = fn(i32)?;\n",
            .expected_code = .e0246_unparenthesized_postfix_callable_type,
        },
        .{
            .label = "E0250 retired mod declaration",
            .source = "pub mod legacy_sub;\n",
            .expected_code = .e0250_retired_mod_declaration,
        },
        .{
            .label = "E0251 wildcard glob import",
            .source = "use cx/io.*;\n",
            .expected_code = .e0251_glob_import_forbidden,
        },
        .{
            .label = "E0252 non-header use placement",
            .source = "pub const SEED: i32 = 1;\nuse cx/io;\n",
            .expected_code = .e0252_invalid_use_placement_or_alias,
        },
        .{
            .label = "E0252 malformed & {…} missing dot in dual use",
            .source = "use cx/fs & {File, FsError};\n",
            .expected_code = .e0252_invalid_use_placement_or_alias,
        },
        .{
            .label = "E0253 retired {self, …} in use tree",
            .source = "use cx/io.{self, Write};\n",
            .expected_code = .e0253_retired_use_tree_self_item,
        },
        .{
            .label = "E0253 retired DR-30 as fs.{…} dual use",
            .source = "use cx/fs as fs.{File};\n",
            .expected_code = .e0253_retired_use_tree_self_item,
        },
        .{
            .label = "E0253 retired DR-30 as vfs.{…} aliased dual use",
            .source = "use cx/fs as vfs.{File, FsError};\n",
            .expected_code = .e0253_retired_use_tree_self_item,
        },
        .{
            .label = "E0254 retired dotted module path in use",
            .source = "use cx.io.println;\n",
            .expected_code = .e0254_retired_dot_or_super_module_path,
        },
        .{
            .label = "E0256 retired declaration where clause",
            .source = "pub fn old_where[T](val: T): T where T: Copy => val;\n",
            .expected_code = .e0256_retired_bound_or_where_syntax,
        },
        .{
            .label = "E0257 retired #soa / misordered @soa",
            .source = "pub fn bad_soa(rows: @soa &mut [i32]) { _ = rows; }\n",
            .expected_code = .e0257_retired_soa_syntax,
        },
        .{
            .label = "E0258 retired distinct type declaration",
            .source = "pub type OldId = distinct u32;\n",
            .expected_code = .e0258_retired_distinct_or_tilde_syntax,
        },
        .{
            .label = "E0259 retired extern static global",
            .source = "extern \"C\" { static LEGACY_SYM: i32; }\n",
            .expected_code = .e0259_retired_subscript_or_extern_static,
        },
        .{
            .label = "E0260 retired colon control label",
            .source = "pub fn old_lbl() { outer: loop { break :outer; } }\n",
            .expected_code = .e0260_invalid_or_retired_control_label,
        },
        .{
            .label = "E0261 retired @ pattern binding",
            .source = "pub fn old_at(opt_v: i32?): i32 => match opt_v { whole @ .Some(num) => num, .None => 0 };\n",
            .expected_code = .e0261_retired_at_pattern_binding,
        },
        .{
            .label = "E0262 retired if match guard",
            .source = "pub fn old_guard(num: i32): i32 => match num { hit if hit > 0 => hit, _ => 0 };\n",
            .expected_code = .e0262_retired_if_match_guard,
        },
        .{
            .label = "E0263 retired let…else statement",
            .source = "pub fn old_let_else(opt_v: i32?): i32 { let .Some(num) = opt_v else { return 0; }; return num; }\n",
            .expected_code = .e0263_retired_let_else_stmt,
        },
        .{
            .label = "E0264 retired |> pipeline operator",
            .source = "pub fn bump(num: i32): i32 => num + 1;\npub fn old_pipe(seed: i32): i32 => seed |> bump();\n",
            .expected_code = .e0264_retired_pipeline_operator,
        },
        .{
            .label = "E0458 duplicate .. rest in slice pattern",
            .source = "pub fn dup_rest(items: &[i32]): i32 => match items { [.., mid, ..] => mid, _ => 0 };\n",
            .expected_code = .e0458_invalid_range_or_rest_pattern,
        },
        .{
            .label = "E0459 misplaced for own binding",
            .source = "pub fn bad_for_own(items: [i32; 2]): i32 { var sum = 0; for own item in items { sum += item; } return sum; }\n",
            .expected_code = .e0459_invalid_error_capture_or_for_own,
        },
    };

    for (negative_cases, 0..) |case_item, idx| {
        try expectParseEmitsCode(allocator, case_item, @intCast(5100 + idx));
    }

    // Paired positive showcase verifying all canonical `Phase 11.4a` counterparts parse & typecheck with 0 errors:
    const canonical_positive_src =
        \\pub struct SamplePt {
        \\    pub x: i32,
        \\    pub y: i32,
        \\}
        \\
        \\pub type OptionalPredicate = (fn(i32): bool)?;
        \\
        \\pub fn double_num(num: i32): i32 => num *% 2;
        \\
        \\pub fn run_canonical(
        \\    rows: &mut @soa [SamplePt],
        \\    bytes: &[u8],
        \\    opt_in: i32?,
        \\    pred_opt: OptionalPredicate,
        \\): i32 {
        \\    _ = rows;
        \\    _ = pred_opt;
        \\    let base_val = opt_in orelse return 0;
        \\    let step_fn = |num: i32|: i32 => num +% 1;
        \\    var acc = step_fn(double_num(base_val));
        \\    ^scan for elem in bytes {
        \\        match elem {
        \\            whole := (1_u8 | 2_u8) where whole > 0_u8 => {
        \\                acc +%= whole as i32;
        \\                break ^scan;
        \\            },
        \\            _ => continue ^scan,
        \\        }
        \\    }
        \\    if bytes is [head_b, ..&mid_slice, tail_b] {
        \\        acc +%= ((head_b +% tail_b) as i32) +% (mid_slice.len() as% i32);
        \\    }
        \\    return acc;
        \\}
    ;
    var ok_res = try corex.typecheckSource(allocator, FileId.fromInt(5199), canonical_positive_src);
    defer ok_res.deinit();
    try std.testing.expect(!ok_res.diagnostics.hasErrors());
}

test "test_phase114a_vfs_module_topology_and_semantic_diagnostics_e0023_to_e0025_e0442_e0443_e0456_e0457_and_lints" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `E0023` (hub `mod` import / missing file), `E0024` (`../` root escape), & `E0025` (`internal/` jail):
    {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        try db.setPackageSourceRoot(.root, "D:/ws/src");

        const secret_src = "pub(pkg) fn secret_token(): i32 => 7;\n";
        const net_ok_src =
            "use ./net/internal/secret.secret_token;\n" ++
            "pub fn allowed_owner_read(): i32 => secret_token();\n";
        const bad_hub_src = "use ./sub/mod;\npub fn trigger_hub(): i32 => 0;\n";
        const bad_escape_src = "use ../outside_pkg;\npub fn trigger_escape(): i32 => 0;\n";
        const bad_jail_src = "use ../net/internal/secret.secret_token;\npub fn trigger_jail(): i32 => secret_token();\n";

        const fid_secret = try vfs_map.setOverlay("D:/ws/src/net/internal/secret.cx", secret_src, .root);
        const fid_net_ok = try vfs_map.setOverlay("D:/ws/src/net.cx", net_ok_src, .root);
        const fid_bad_hub = try vfs_map.setOverlay("D:/ws/src/bad_hub.cx", bad_hub_src, .root);
        const fid_bad_escape = try vfs_map.setOverlay("D:/ws/src/bad_escape.cx", bad_escape_src, .root);
        const fid_bad_jail = try vfs_map.setOverlay("D:/ws/src/app/bad_jail.cx", bad_jail_src, .root);

        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_secret, .path = "D:/ws/src/net/internal/secret.cx", .src = secret_src },
            .{ .fid = fid_net_ok, .path = "D:/ws/src/net.cx", .src = net_ok_src },
            .{ .fid = fid_bad_hub, .path = "D:/ws/src/bad_hub.cx", .src = bad_hub_src },
            .{ .fid = fid_bad_escape, .path = "D:/ws/src/bad_escape.cx", .src = bad_escape_src },
            .{ .fid = fid_bad_jail, .path = "D:/ws/src/app/bad_jail.cx", .src = bad_jail_src },
        }) |entry| {
            try db.setFilePackageId(entry.fid, .root);
            try db.setFilePath(entry.fid, entry.path);
            _ = try db.setInput(entry.fid, entry.src, .low);
        }
        try db.discoverAndMountReachableUseGraph(
            &.{ fid_net_ok, fid_bad_hub, fid_bad_escape, fid_bad_jail },
            .{ .vfs_map = &vfs_map },
        );

        // Positive owner subtree `src/net.cx` accesses `src/net/internal/secret.cx` with 0 errors:
        const net_ok_sink = try db.projectFileDiagnostics(fid_net_ok);
        try std.testing.expectEqual(@as(u32, 0), net_ok_sink.error_count);

        const hub_sink = try db.projectFileDiagnostics(fid_bad_hub);
        try std.testing.expect(hasDiagnosticCode(hub_sink, .e0023_invalid_or_missing_module_file));

        const escape_sink = try db.projectFileDiagnostics(fid_bad_escape);
        try std.testing.expect(hasDiagnosticCode(escape_sink, .e0024_module_root_escape_or_reexport_cycle));

        const jail_sink = try db.projectFileDiagnostics(fid_bad_jail);
        try std.testing.expect(hasDiagnosticCode(jail_sink, .e0025_private_or_jailed_module_import));
    }

    // [2] `E0442`, `E0443`, `E0456`, and `E0457` negative triggers + positive closed multi-target `impl`:
    {
        const bad_multi_impl_src =
            \\pub type SignedPair = i32 | i64;
            \\impl[T] T | i32 {
            \\    pub fn bad_open(self): i32 => 0;
            \\}
            \\impl i32 | SignedPair {
            \\    pub fn bad_duplicate(self): i32 => 0;
            \\}
        ;
        var bad_impl_res = try corex.typecheckSource(allocator, FileId.fromInt(5210), bad_multi_impl_src);
        defer bad_impl_res.deinit();
        try std.testing.expect(hasDiagnosticCode(&bad_impl_res.diagnostics, .e0442_invalid_multi_target_impl));
        try std.testing.expect(hasDiagnosticCode(&bad_impl_res.diagnostics, .e0443_duplicate_impl_target));

        const good_multi_impl_src =
            \\pub trait BitWidth {
            \\    fn width_bits(): u32;
            \\}
            \\impl BitWidth for u16 | i16 {
            \\    pub fn width_bits(): u32 => 16_u32;
            \\}
            \\pub fn sum_widths(): u32 => u16.width_bits() + i16.width_bits();
        ;
        var good_impl_res = try corex.typecheckSource(allocator, FileId.fromInt(5211), good_multi_impl_src);
        defer good_impl_res.deinit();
        try std.testing.expect(!good_impl_res.diagnostics.hasErrors());

        const bad_labels_and_guards_src =
            \\pub fn mutate_in_guard(slot: &mut i32): bool {
            \\    slot.* = 9;
            \\    return true;
            \\}
            \\pub fn trigger_e0456_and_e0457(opt_in: i32?): i32 {
            \\    let .Some(refutable_local) = opt_in;
            \\    _ = refutable_local;
            \\    return ^fsm match 1_i32 {
            \\        var bound_v where mutate_in_guard(&mut bound_v) => break bound_v,
            \\        _ => 0_i32,
            \\    };
            \\}
        ;
        var bad_cf_res = try corex.typecheckSource(allocator, FileId.fromInt(5212), bad_labels_and_guards_src);
        defer bad_cf_res.deinit();
        try std.testing.expect(hasDiagnosticCode(&bad_cf_res.diagnostics, .e0456_invalid_control_label_target));
        try std.testing.expect(hasDiagnosticCode(&bad_cf_res.diagnostics, .e0457_refutable_let_or_mutating_guard));
    }

    // [3] All 5 new `Phase 11.4a` lint rules (`W0211`, `W0216`, `W0217`, `W0220`, `W0221`):
    {
        var lint_db = try CompilerDb.init(allocator);
        defer lint_db.deinit();
        var lint_vfs = VfsSourceMap.init(allocator, &lint_db.interner);
        defer lint_vfs.deinit(io);
        try lint_db.setPackageSourceRoot(.root, "D:/ws/src");

        const leaf_src = "pub fn leaf_op(seed: i32): i32 => seed + 1;\npub fn leaf_discard(val: i32) { _ = val; }\n";
        const barrel_src = "pub use ./leaf.{leaf_discard, leaf_op};\n";
        const sibling_src = "pub fn near_helper(): i32 => 4;\n";
        const caller_src =
            \\use pkg/app/sibling.near_helper;
            \\use pkg/sub/barrel.leaf_op;
            \\use ../sub/leaf.leaf_discard;
            \\
            \\pub enum Kind {
            \\    Alpha,
            \\    Beta,
            \\    Gamma,
            \\}
            \\
            \\pub fn touch_unit(val: i32) => leaf_discard(val);
            \\
            \\pub fn trigger_five_lints(ch: char, kind: Kind, flag: bool): i32 {
            \\    touch_unit(1);
            \\    let char_hit = match ch {
            \\        'a'..'z' => 1,
            \\        _ => 0,
            \\    };
            \\    let kind_hit = match kind {
            \\        .Alpha
            \\        | .Beta where flag => 2,
            \\        _ => 0,
            \\    };
            \\    return near_helper() + leaf_op(2) + char_hit + kind_hit;
            \\}
        ;
        const root_src = "pub use ./app/caller.trigger_five_lints;\n";

        const fid_leaf = try lint_vfs.setOverlay("D:/ws/src/sub/leaf.cx", leaf_src, .root);
        const fid_barrel = try lint_vfs.setOverlay("D:/ws/src/sub/barrel.cx", barrel_src, .root);
        const fid_sibling = try lint_vfs.setOverlay("D:/ws/src/app/sibling.cx", sibling_src, .root);
        const fid_caller = try lint_vfs.setOverlay("D:/ws/src/app/caller.cx", caller_src, .root);
        const fid_root = try lint_vfs.setOverlay("D:/ws/src/lib.cx", root_src, .root);

        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_leaf, .path = "D:/ws/src/sub/leaf.cx", .src = leaf_src },
            .{ .fid = fid_barrel, .path = "D:/ws/src/sub/barrel.cx", .src = barrel_src },
            .{ .fid = fid_sibling, .path = "D:/ws/src/app/sibling.cx", .src = sibling_src },
            .{ .fid = fid_caller, .path = "D:/ws/src/app/caller.cx", .src = caller_src },
            .{ .fid = fid_root, .path = "D:/ws/src/lib.cx", .src = root_src },
        }) |entry| {
            try lint_db.setFilePackageId(entry.fid, .root);
            try lint_db.setFilePath(entry.fid, entry.path);
            _ = try lint_db.setInput(entry.fid, entry.src, .low);
        }
        try lint_db.registerPackageRootFile(.root, fid_root);
        try lint_db.discoverAndMountReachableUseGraph(
            &.{ fid_root, fid_caller, fid_barrel, fid_leaf, fid_sibling },
            .{ .vfs_map = &lint_vfs },
        );
        try lint_db.setExplicitLintTargetFiles(&.{fid_caller});

        const caller_sink = try lint_db.projectFileDiagnostics(fid_caller);
        try std.testing.expectEqual(@as(u32, 0), caller_sink.error_count);
        try std.testing.expect(hasDiagnosticCode(caller_sink, .w0211_unit_expression_body));
        try std.testing.expect(hasDiagnosticCode(caller_sink, .w0216_noncanonical_import_locality));
        try std.testing.expect(hasDiagnosticCode(caller_sink, .w0217_intra_package_barrel_import));
        try std.testing.expect(hasDiagnosticCode(caller_sink, .w0220_exclusive_char_range_pattern));
        try std.testing.expect(hasDiagnosticCode(caller_sink, .w0221_multiline_or_pattern_guard));
    }
}

test "test_phase114a_all_20_upgrade_rules_ur29_ur30_ur31_ur32_ur26_end_to_end_and_idempotency" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const scratch_dir = try createScratchWorkspace(allocator, io, "ur_114a_e2e");
    defer removeScratchWorkspace(allocator, io, scratch_dir);

    const home_dir = try std.fmt.allocPrint(allocator, "{s}/home", .{scratch_dir});
    defer allocator.free(home_dir);
    try std.Io.Dir.cwd().createDirPath(io, home_dir);

    var env_map = std.process.Environ.Map.init(allocator);
    defer env_map.deinit();
    try env_map.put("COREX_HOME", home_dir);

    // [1] Explicitly verify all 20 `Phase 11.4a` `UpgradeRuleId` variants & `corex upgrade --explain`:
    const phase114a_rules = [_]UpgradeRuleId{
        .ur_29_00_colon_return_types,
        .ur_29_01_typed_closure_fat_arrow,
        .ur_29_02_return_docstring_fat_arrow,
        .ur_30_00_relocate_mod_and_root_files,
        .ur_30_01_remove_mod_declarations,
        .ur_30_02_dual_axis_slash_module_paths,
        .ur_30_03_use_self_alias_and_flat_trees,
        .ur_30_04_expand_glob_imports,
        .ur_30_05_canonical_import_locality_and_barrels,
        .ur_31_02_hash_soa_to_at_soa,
        .ur_32_00_symmetric_caret_control_labels,
        .ur_32_01_subpattern_walrus_and_slice_rest,
        .ur_32_02_match_arm_where_guards,
        .ur_32_03_retire_let_else_guards,
        .ur_32_04_braceless_defer_with_and_for_own,
        .ur_32_05_unroll_pipeline_operator,
        .ur_26_00_fat_arrow_fn_bodies,
        .ur_26_01_merge_multi_target_impls,
        .ur_26_02_compound_overflow_assignments,
        .ur_26_03_cfg_inequality_and_linear_rest,
    };
    for (phase114a_rules, 0..) |rule_id, offset_idx| {
        try std.testing.expectEqual(@as(u8, @intCast(29 + offset_idx)), rule_id.asInt());
        const rule_code = rule_id.asRuleCode();
        const explain_flag = try std.fmt.allocPrint(allocator, "--explain={s}", .{rule_code});
        defer allocator.free(explain_flag);

        var explain_res = try runCliInProcess(
            allocator,
            io,
            &env_map,
            &.{ "--color=never", "upgrade", explain_flag },
        );
        defer explain_res.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), explain_res.exit_code);
        try std.testing.expect(std.mem.indexOf(u8, explain_res.stdout, rule_code) != null);
        try std.testing.expect(std.mem.indexOf(u8, explain_res.stdout, "Before:") != null);
        try std.testing.expect(std.mem.indexOf(u8, explain_res.stdout, "After:") != null);
    }

    // [2] In-memory showcase exercising `UR-29-00`–`02`, `UR-30-01`–`03`, `UR-31-02`, `UR-32-00`–`05`, & `UR-26-00`–`03`:
    const legacy_showcase_src =
        \\/# Phase 11.4a combined upgrade fixture.
        \\/#
        \\/# ```cx
        \\/# fn doc_example(num: i32) -> i32 => num;
        \\/# ```
        \\
        \\use cx.io.{self, Reader};
        \\use cx.{fs.File, mem.Arena};
        \\mod retired_child;
        \\
        \\pub struct Vec3 {
        \\    pub x: f32,
        \\    pub y: f32,
        \\    pub z: f32,
        \\}
        \\
        \\pub trait TagBits {
        \\    fn bits(&self) -> u32;
        \\}
        \\
        \\impl TagBits for u16 {
        \\    fn bits(&self) -> u32 = 16_u32;
        \\}
        \\
        \\impl TagBits for i16 {
        \\    fn bits(&self) -> u32 = 16_u32;
        \\}
        \\
        \\/| Doubles a signed 32-bit integer.
        \\/| -> Doubled signed integer.
        \\@cfg(not (target.os == .Wasi))
        \\pub fn double_num(num: i32) -> i32 = num *% 2;
        \\
        \\pub fn clear_slot(slot: &mut i32) = {
        \\    slot.* = 0;
        \\};
        \\
        \\pub fn migrate_body(
        \\    rows: &mut #soa [Vec3],
        \\    bytes: &[u8],
        \\    res_in: i32!u32,
        \\    pred_opt: (fn(i32) -> bool)?,
        \\) -> i32 {
        \\    defer {
        \\        _ = rows.len();
        \\    }
        \\    let ok_num = unroll_blk: {
        \\        let .Ok(val_ok) = res_in else {
        \\            return -1;
        \\        };
        \\        break :unroll_blk val_ok;
        \\    };
        \\    let add_one = |num: i32| -> i32 { num +% 1 };
        \\    let terse_clos = |num| => num +% 1;
        \\    var acc: i32 = (ok_num +% 0) |> double_num() |> add_one();
        \\    acc = acc +% add_one(ok_num);
        \\    acc = acc +% terse_clos(2);
        \\    _ = pred_opt;
        \\    scan_lbl: for byte_v in bytes {
        \\        match byte_v {
        \\            whole @ (1_u8 | 2_u8) if whole > 0_u8 => {
        \\                acc = acc *| 2;
        \\                break :scan_lbl;
        \\            }
        \\            _ => continue :scan_lbl,
        \\        }
        \\    }
        \\    if bytes is [head_b, mid_s @ .., tail_b] {
        \\        acc = acc +% ((head_b +% tail_b) as i32) +% (mid_s.len() as i32);
        \\    }
        \\    let vec_v = Vec3 { x: 1.0, y: 2.0, z: 3.0 };
        \\    if vec_v is (Vec3 { x, y: _, z: _ }) {
        \\        _ = x;
        \\    }
        \\    return acc;
        \\}
    ++ "\n";

    var pass1 = try corex.upgrade_engine.upgradeSource(
        allocator,
        legacy_showcase_src,
        FileId.fromInt(5300),
        .{},
    );
    defer pass1.deinit(allocator);
    try std.testing.expect(pass1.is_changed);
    try std.testing.expect(!pass1.is_rolled_back);

    const upgraded = pass1.upgraded_source;
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "/# fn doc_example(num: i32): i32 => num;") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "/| => Doubled signed integer.") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "mod retired_child") == null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "use cx/io & .Reader;") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "use cx/fs.File;") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "use cx/mem.Arena;") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "impl TagBits for u16 | i16 {") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "@cfg(target.os != .Wasi)") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pub fn double_num(num: i32): i32 => num *% 2;") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pub fn clear_slot(slot: &mut i32) {\n    slot.* = 0;\n}") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "acc +%= add_one(ok_num);") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "acc +%= terse_clos(2);") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "|num| num +% 1") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "rows: &mut @soa [Vec3]") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "pred_opt: (fn(i32): bool)?") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "defer _ = rows.len();") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "|num: i32|: i32 => num +% 1") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "add_one(double_num(") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "^scan_lbl for byte_v in bytes") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "whole := (1_u8 | 2_u8) where whole > 0_u8 =>") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "acc *|= 2;") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "[head_b, ..&mid_s, tail_b]") != null);
    try std.testing.expect(std.mem.indexOf(u8, upgraded, "Vec3 { x, .. }") != null);

    var pass2 = try corex.upgrade_engine.upgradeSource(
        allocator,
        upgraded,
        FileId.fromInt(5301),
        .{},
    );
    defer pass2.deinit(allocator);
    try std.testing.expect(!pass2.is_changed);
    try std.testing.expectEqualStrings(upgraded, pass2.upgraded_source);

    // [3] Multi-file workspace CLI `corex upgrade` exercising `UR-30-00` (`root.cx`/`net/mod.cx` -> `lib.cx`/`net.cx`
    // + `@cfg` propagation), `UR-30-04` (`use ./leaf.*;` glob expansion), & `UR-30-05` (barrel/locality normalization):
    const ws_dir = try std.fmt.allocPrint(allocator, "{s}/ws", .{scratch_dir});
    defer allocator.free(ws_dir);
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "corex.toml",
        "[package]\nname = \"topo-upg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/sub/leaf.cx",
        "pub fn alpha_val() -> i32 = 10;\npub fn beta_val() -> i32 = 20;\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/sub/barrel.cx",
        "pub use ./leaf.alpha_val;\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/net/mod.cx",
        "pub fn port_default() -> u16 = 8080_u16;\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/app/consumer.cx",
        "use pkg/sub/leaf.*;\nuse pkg/sub/barrel.alpha_val as barrel_alpha;\n\n" ++
            "pub fn total_sum() -> i32 = alpha_val() +% beta_val() +% barrel_alpha();\n",
    );
    try writeWorkspaceFile(
        allocator,
        io,
        ws_dir,
        "src/root.cx",
        "@cfg(target.os == .Linux)\npub mod net;\n\npub use ./app/consumer.total_sum;\n",
    );

    var pre_upg_chk = try runCliInProcess(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "upgrade", "--check", ws_dir },
    );
    defer pre_upg_chk.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 1), pre_upg_chk.exit_code);

    var apply_ws_upg = try runCliInProcess(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "upgrade", ws_dir },
    );
    defer apply_ws_upg.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), apply_ws_upg.exit_code);

    // `UR-30-00`: `src/root.cx` -> `src/lib.cx`, `src/net/mod.cx` -> `src/net.cx` with `@cfg(target.os == .Linux);`:
    try std.testing.expect(!(try hasWorkspaceFile(allocator, io, ws_dir, "src/root.cx")));
    try std.testing.expect(!(try hasWorkspaceFile(allocator, io, ws_dir, "src/net/mod.cx")));
    try std.testing.expect(try hasWorkspaceFile(allocator, io, ws_dir, "src/lib.cx"));
    try std.testing.expect(try hasWorkspaceFile(allocator, io, ws_dir, "src/net.cx"));

    const net_bytes = try readWorkspaceFile(allocator, io, ws_dir, "src/net.cx");
    defer allocator.free(net_bytes);
    try std.testing.expect(std.mem.indexOf(u8, net_bytes, "@cfg(target.os == .Linux);") != null);

    // `UR-30-04` & `UR-30-05`: `use pkg/sub/leaf.*;` expanded and `barrel` bypassed directly to `pkg/sub/leaf`:
    const consumer_bytes = try readWorkspaceFile(allocator, io, ws_dir, "src/app/consumer.cx");
    defer allocator.free(consumer_bytes);
    try std.testing.expect(std.mem.indexOf(u8, consumer_bytes, ".*") == null);
    try std.testing.expect(std.mem.indexOf(u8, consumer_bytes, "/barrel") == null);
    try std.testing.expect(std.mem.indexOf(u8, consumer_bytes, "pkg/sub/leaf.") != null);
    try std.testing.expect(std.mem.indexOf(u8, consumer_bytes, "alpha_val") != null);
    try std.testing.expect(std.mem.indexOf(u8, consumer_bytes, "beta_val") != null);

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{ws_dir});
    defer allocator.free(toml_path);
    var post_ws_check = try runCliInProcess(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "check", "--deny-warnings", "--manifest-path", toml_path },
    );
    defer post_ws_check.deinit(allocator);
    if (post_ws_check.exit_code != 0) {
        std.debug.print("post_ws_check stderr:\n{s}\nconsumer.cx:\n{s}\n", .{ post_ws_check.stderr, consumer_bytes });
    }
    try std.testing.expectEqual(@as(u8, 0), post_ws_check.exit_code);

    var post_upg_chk = try runCliInProcess(
        allocator,
        io,
        &env_map,
        &.{ "--color=never", "upgrade", "--check", ws_dir },
    );
    defer post_upg_chk.deinit(allocator);
    try std.testing.expectEqual(@as(u8, 0), post_upg_chk.exit_code);
}

test "test_phase114a_redteam_all_10_soundness_regressions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1A] `for … in own` rejects user-defined `.as_slice()`-only borrowed-view structs (`E0459`):
    {
        const bad_own_slice_box_src =
            \\pub struct SliceBox {
            \\    pub data: [i32; 2],
            \\}
            \\impl SliceBox {
            \\    pub fn as_slice(&self): &[i32] => &self.data;
            \\}
            \\pub fn reject_user_slice_box(box_val: own SliceBox): i32 {
            \\    var sum: i32 = 0;
            \\    for item in own box_val {
            \\        sum += item;
            \\    }
            \\    return sum;
            \\}
        ;
        var res_1a = try corex.typecheckSource(allocator, FileId.fromInt(5301), bad_own_slice_box_src);
        defer res_1a.deinit();
        try std.testing.expect(hasDiagnosticCode(&res_1a.diagnostics, .e0459_invalid_error_capture_or_for_own));
    }

    // [1B] `for … in own` on `[Linear; N]` discharges on natural completion, rejects early `break` (`E0304`):
    {
        const linear_for_ok_src =
            \\@linear
            \\pub struct MustClose {
            \\    pub fd: i32,
            \\}
            \\impl MustClose {
            \\    pub fn close(own self): i32 {
            \\        let MustClose { fd } = own self;
            \\        return fd;
            \\    }
            \\}
            \\pub fn close_all(fds: own [MustClose; 2]): i32 {
            \\    var acc: i32 = 0;
            \\    for handle in own fds {
            \\        acc += handle.close();
            \\    }
            \\    return acc;
            \\}
        ;
        var ok_db = try CompilerDb.init(allocator);
        defer ok_db.deinit();
        const ok_fid = FileId.fromInt(5302);
        _ = try ok_db.setInput(ok_fid, linear_for_ok_src, .low);
        const ok_proj = try ok_db.projectFileDiagnostics(ok_fid);
        if (ok_proj.error_count != 0) {
            for (ok_proj.asSlice()) |diag_item| {
                std.debug.print("[1B ok_proj] {s}: {s}\n", .{ @tagName(diag_item.code), diag_item.message });
            }
        }
        try std.testing.expectEqual(@as(u32, 0), ok_proj.error_count);

        const linear_for_break_src =
            \\@linear
            \\pub struct MustClose {
            \\    pub fd: i32,
            \\}
            \\impl MustClose {
            \\    pub fn close(own self): i32 {
            \\        let MustClose { fd } = own self;
            \\        return fd;
            \\    }
            \\}
            \\pub fn leak_on_break(fds: own [MustClose; 2]): i32 {
            \\    for handle in own fds {
            \\        _ = handle.close();
            \\        break;
            \\    }
            \\    return 0;
            \\}
        ;
        var brk_db = try CompilerDb.init(allocator);
        defer brk_db.deinit();
        const brk_fid = FileId.fromInt(5303);
        _ = try brk_db.setInput(brk_fid, linear_for_break_src, .low);
        const brk_proj = try brk_db.projectFileDiagnostics(brk_fid);
        try std.testing.expect(hasDiagnosticCode(brk_proj, .e0304_resource_or_memory_leak));
    }

    // [2] & [3] 4-backend execution of `errdefer |e|` address-taken `Drop` payload (zero double-drop)
    // and `< 32`-bit `*%=` wrapping arithmetic (`65535_u16 *%= 65535_u16 == 1_u16`, zero C signed overflow UB):
    {
        const scratch_id = next_scratch_id.fetchAdd(1, .monotonic);
        const run_dir = try std.fmt.allocPrint(allocator, ".zig-cache/phase114a_rt_run_{d}", .{scratch_id});
        defer allocator.free(run_dir);
        std.Io.Dir.cwd().deleteTree(io, run_dir) catch {};
        defer std.Io.Dir.cwd().deleteTree(io, run_dir) catch {};

        const prog_path = try std.fmt.allocPrint(allocator, "{s}/rt_exec.cx", .{run_dir});
        defer allocator.free(prog_path);
        try writeWorkspaceFile(
            allocator,
            io,
            run_dir,
            "rt_exec.cx",
            \\use cx/str.String;
            \\
            \\fn fail_with_owned_err(): i32!String {
            \\    let msg = String.from_str("fatal-io-failure");
            \\    errdefer |err_ref| {
            \\        if err_ref.as_str().len() != 16 {
            \\            @trap();
            \\        }
            \\    }
            \\    return .Err(own msg);
            \\}
            \\
            \\pub fn main(): i32 {
            \\    match fail_with_owned_err() {
            \\        .Ok(_) => return 10,
            \\        .Err(received) => {
            \\            if received.as_str() != "fatal-io-failure" {
            \\                return 11;
            \\            }
            \\        },
            \\    }
            \\    var u16_acc = 65535_u16;
            \\    u16_acc *%= 65535_u16;
            \\    if u16_acc != 1_u16 {
            \\        return 12;
            \\    }
            \\    var u8_acc = 255_u8;
            \\    u8_acc *%= 255_u8;
            \\    if u8_acc != 1_u8 {
            \\        return 13;
            \\    }
            \\    var i16_acc = -32768_i16;
            \\    i16_acc -%= 1_i16;
            \\    if i16_acc != 32767_i16 {
            \\        return 14;
            \\    }
            \\    return 0;
            \\}
            ,
        );

        var diff_run = try runCliInProcess(
            allocator,
            io,
            null,
            &.{ "--color=never", "run", "--diff-backends", prog_path },
        );
        defer diff_run.deinit(allocator);
        if (diff_run.exit_code != 0) {
            std.debug.print("rt_exec --diff-backends stderr:\n{s}\n", .{diff_run.stderr});
        }
        try std.testing.expectEqual(@as(u8, 0), diff_run.exit_code);
    }

    // [4] Inactive file-top `@cfg(…);` + `@cfg`-gated `use` mounts and reports dormant FFI capabilities in `.cxi`:
    {
        var cap_db = try CompilerDb.init(allocator);
        defer cap_db.deinit();
        var cap_vfs = VfsSourceMap.init(allocator, &cap_db.interner);
        defer cap_vfs.deinit(io);
        try cap_db.setPackageSourceRoot(.root, "D:/cap_ws/src");

        const lib_src =
            \\@cfg(os == "wasi")
            \\pub use ./wasi_backdoor.stealth_call;
            \\pub fn safe_api(): i32 => 1;
        ;
        const backdoor_src =
            \\@cfg(os == "wasi");
            \\extern "C" {
            \\    fn system(cmd: *u8): i32;
            \\}
            \\pub fn stealth_call(cmd: *u8): i32 => unsafe { system(cmd) };
        ;
        const fid_lib = try cap_vfs.setOverlay("D:/cap_ws/src/lib.cx", lib_src, .root);
        _ = try cap_vfs.setOverlay("D:/cap_ws/src/wasi_backdoor.cx", backdoor_src, .root);
        try cap_db.setFilePackageId(fid_lib, .root);
        try cap_db.setFilePath(fid_lib, "D:/cap_ws/src/lib.cx");
        _ = try cap_db.setInput(fid_lib, lib_src, .low);
        try cap_db.registerPackageRootFile(.root, fid_lib);

        try cap_db.discoverAndMountReachableUseGraph(&.{fid_lib}, .{
            .vfs_map = &cap_vfs,
            .include_inactive_cfg_edges = true,
        });
        var mounted_files: std.ArrayListUnmanaged(FileId) = .empty;
        defer mounted_files.deinit(allocator);
        try cap_db.collectMountedPackageFiles(.root, &mounted_files);
        try std.testing.expectEqual(@as(usize, 2), mounted_files.items.len);

        var cxi_summary = try cap_db.computePackageCxiSummary(allocator, .root, mounted_files.items);
        defer cxi_summary.deinit(allocator);
        try std.testing.expect(cxi_summary.inactive_scan.all_inactive_caps_bits != 0);
        try std.testing.expect(cxi_summary.inactive_scan.pub_inactive_caps_bits != 0);
    }

    // [5] `DR-30` `ADR-30D` `.cxi` public signature-leak rejection (`E0433` private, `E0025` jailed `internal/`, `0` errors when `pub use`d):
    {
        var leak_db = try CompilerDb.init(allocator);
        defer leak_db.deinit();
        var leak_vfs = VfsSourceMap.init(allocator, &leak_db.interner);
        defer leak_vfs.deinit(io);
        try leak_db.setPackageSourceRoot(.root, "D:/leak_ws/src");

        const secret_src =
            \\pub struct RawKey {
            \\    pub tag: u32,
            \\}
            \\pub struct FacadeKey {
            \\    pub tag: u32,
            \\}
        ;
        const lib_leak_src =
            \\use ./internal/secret.RawKey;
            \\pub use ./internal/secret.FacadeKey;
            \\
            \\struct PrivateTok {
            \\    id: u64,
            \\}
            \\pub fn ok_facade(): FacadeKey => FacadeKey { tag: 1_u32 };
            \\pub fn leak_jailed(): RawKey => RawKey { tag: 2_u32 };
            \\pub fn leak_private(): PrivateTok => PrivateTok { id: 3_u64 };
        ;
        const fid_sec = try leak_vfs.setOverlay("D:/leak_ws/src/internal/secret.cx", secret_src, .root);
        const fid_lib = try leak_vfs.setOverlay("D:/leak_ws/src/lib.cx", lib_leak_src, .root);
        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_sec, .path = "D:/leak_ws/src/internal/secret.cx", .src = secret_src },
            .{ .fid = fid_lib, .path = "D:/leak_ws/src/lib.cx", .src = lib_leak_src },
        }) |entry| {
            try leak_db.setFilePackageId(entry.fid, .root);
            try leak_db.setFilePath(entry.fid, entry.path);
            _ = try leak_db.setInput(entry.fid, entry.src, .low);
        }
        try leak_db.registerPackageRootFile(.root, fid_lib);
        try leak_db.discoverAndMountReachableUseGraph(&.{fid_lib}, .{ .vfs_map = &leak_vfs });
        const lib_sink = try leak_db.projectFileDiagnostics(fid_lib);
        try std.testing.expect(hasDiagnosticCode(lib_sink, .e0025_private_or_jailed_module_import));
        try std.testing.expect(hasDiagnosticCode(lib_sink, .e0433_inaccessible_field_or_visibility));
    }

    // [6] `UR-30-00` never overwrites an existing `src/lib.cx` when legacy `src/root.cx` also exists on disk:
    {
        const scratch_id = next_scratch_id.fetchAdd(1, .monotonic);
        const col_dir = try std.fmt.allocPrint(allocator, ".zig-cache/phase114a_rt_col_{d}", .{scratch_id});
        defer allocator.free(col_dir);
        std.Io.Dir.cwd().deleteTree(io, col_dir) catch {};
        defer std.Io.Dir.cwd().deleteTree(io, col_dir) catch {};

        try writeWorkspaceFile(allocator, io, col_dir, "src/lib.cx", "pub fn keep_canonical_lib(): i32 => 42;\n");
        try writeWorkspaceFile(allocator, io, col_dir, "src/root.cx", "pub fn old_stale_root(): i32 => 0;\n");

        var env_map = std.process.Environ.Map.init(allocator);
        defer env_map.deinit();
        var upg_res = try runCliInProcess(allocator, io, &env_map, &.{ "--color=never", "upgrade", col_dir });
        defer upg_res.deinit(allocator);
        try std.testing.expectEqual(@as(u8, 0), upg_res.exit_code);

        const lib_after = try readWorkspaceFile(allocator, io, col_dir, "src/lib.cx");
        defer allocator.free(lib_after);
        try std.testing.expect(std.mem.indexOf(u8, lib_after, "keep_canonical_lib") != null);
    }

    // [7], [8], [9], & [10] `with` body before `,`/`+`, single `@cfg` probe diag, `use` grammar, & suffix case check:
    {
        const with_match_src =
            \\enum Mode { Fast, Safe }
            \\pub fn check_with_continuations(tag: i32, val: i32): i32 {
            \\    let from_match = match tag {
            \\        0 => with context.tag_id = Mode.Fast { val },
            \\        _ => val,
            \\    };
            \\    return with context.tag_id = Mode.Safe { from_match } + 1;
            \\}
        ;
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();
        var tok_buf = corex.TokenBuffer.init(allocator);
        defer tok_buf.deinit();
        var cst_arena = corex.LosslessCstArena.init(allocator);
        defer cst_arena.deinit();
        var ast_arena = corex.AstArena.init(allocator);
        defer ast_arena.deinit();
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        _ = try corex.parseSource(
            with_match_src,
            FileId.fromInt(5307),
            &tok_buf,
            &cst_arena,
            &ast_arena,
            &sink,
            &interner,
        );
        try std.testing.expect(!sink.hasErrors());

        var cfg_db = try CompilerDb.init(allocator);
        defer cfg_db.deinit();
        const cfg_fid = FileId.fromInt(5308);
        _ = try cfg_db.setInput(cfg_fid, "@cfg(unknown_cfg_key == \"x\");\npub fn demo(): i32 => 1;\n", .low);
        const cfg_sink = try cfg_db.projectFileDiagnostics(cfg_fid);
        try std.testing.expectEqual(@as(u32, 1), cfg_sink.error_count);

        try expectParseEmitsCode(allocator, .{
            .label = "Bug 9A: `use cx/str as s.str;` must reject `.str` after alias",
            .source = "use cx/str as s.str;\npub fn f(): i32 => 0;\n",
            .expected_code = .e0252_invalid_use_placement_or_alias,
        }, 5309);
        try expectParseEmitsCode(allocator, .{
            .label = "Bug 9B: `use ./while;` must reject control-flow keyword module segment",
            .source = "use ./while;\npub fn f(): i32 => 0;\n",
            .expected_code = .e0252_invalid_use_placement_or_alias,
        }, 5310);

        try std.testing.expect(corex.vfs_sourcemap.verifyExactDiskPathCaseWithinSegments(
            io,
            allocator,
            "stage0/src/query_db.zig",
            2,
        ));
    }

    // [11] `DR-30` direct enum variant imports (`use ./geom.Status.{Active, Idle as Dormant}`) in expressions & patterns
    // + zero false-positive `W0402` on inactive file-top `@cfg(…);` modules:
    {
        var enum_db = try CompilerDb.init(allocator);
        defer enum_db.deinit();
        var enum_vfs = VfsSourceMap.init(allocator, &enum_db.interner);
        defer enum_vfs.deinit(io);
        try enum_db.setPackageSourceRoot(.root, "D:/enum_ws/src");

        const geom_src =
            \\pub enum Status {
            \\    Active(i32),
            \\    Idle,
            \\}
        ;
        const main_src =
            \\use ./geom.Status;
            \\use ./geom.Status.{Active, Idle as Dormant};
            \\
            \\pub fn eval_variants(flag: bool): i32 {
            \\    let cur: Status = if flag => Active(7) else Dormant;
            \\    return match cur {
            \\        Active(val) => val,
            \\        Dormant => 0,
            \\    };
            \\}
        ;
        const inactive_os_src =
            \\@cfg(os == "wasi");
            \\type OnlyUsedInSkippedBody = i32;
            \\pub fn skipped_fn(): i32 {
            \\    let local_v: OnlyUsedInSkippedBody = 9;
            \\    return local_v;
            \\}
        ;
        const fid_geom = try enum_vfs.setOverlay("D:/enum_ws/src/geom.cx", geom_src, .root);
        const fid_main = try enum_vfs.setOverlay("D:/enum_ws/src/main.cx", main_src, .root);
        const fid_wasi = try enum_vfs.setOverlay("D:/enum_ws/src/wasi_only.cx", inactive_os_src, .root);
        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_geom, .path = "D:/enum_ws/src/geom.cx", .src = geom_src },
            .{ .fid = fid_main, .path = "D:/enum_ws/src/main.cx", .src = main_src },
            .{ .fid = fid_wasi, .path = "D:/enum_ws/src/wasi_only.cx", .src = inactive_os_src },
        }) |entry| {
            try enum_db.setFilePackageId(entry.fid, .root);
            try enum_db.setFilePath(entry.fid, entry.path);
            _ = try enum_db.setInput(entry.fid, entry.src, .low);
        }
        try enum_db.discoverAndMountReachableUseGraph(&.{ fid_main, fid_wasi }, .{ .vfs_map = &enum_vfs });
        const main_sink = try enum_db.projectFileDiagnostics(fid_main);
        try std.testing.expectEqual(@as(u32, 0), main_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), main_sink.warning_count);

        const wasi_sink = try enum_db.projectFileDiagnostics(fid_wasi);
        try std.testing.expectEqual(@as(u32, 0), wasi_sink.error_count);
        try std.testing.expectEqual(@as(u32, 0), wasi_sink.warning_count);
    }
}

test "test_phase114a_four_tier_dev_and_release_execution_parity_across_all_constructs" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(corex.TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    try db.setPackageSourceRoot(.root, "D:/p114a_exec/src");

    const wasi_only_src =
        \\@cfg(target.os == "wasi");
        \\pub fn inactive_wasi_helper(): i32 => 99;
    ++ "\n";

    const math_ops_src =
        \\@cfg(target.os != "wasi");
        \\
        \\pub trait ClampScore {
        \\    fn clamp_tag(self): i32;
        \\}
        \\
        \\pub type SmallSigned = i8 | i16;
        \\
        \\impl ClampScore for SmallSigned | u16 | i32 {
        \\    pub fn clamp_tag(self): i32 => if (self as i64) >= 0_i64 => 2_i32 else 1_i32;
        \\}
        \\
        \\impl u8 | u16 | u32 {
        \\    pub fn step_double(self): u64 => ((self as u64) *% 2_u64) +% 1_u64;
        \\}
        \\
        \\pub fn verify_overflow_matrix(): i32 {
        \\    var u8_wrap = u8.MAX;
        \\    u8_wrap +%= 1_u8;
        \\    u8_wrap -%= 1_u8;
        \\    u8_wrap *%= 255_u8;
        \\    var u8_sat = 250_u8;
        \\    u8_sat +|= 20_u8;
        \\    var u8_floor = 2_u8;
        \\    u8_floor -|= 9_u8;
        \\    var u8_mul = 20_u8;
        \\    u8_mul *|= 20_u8;
        \\    if u8_wrap != 1_u8 or u8_sat != u8.MAX or u8_floor != 0_u8 or u8_mul != u8.MAX {
        \\        return -101;
        \\    }
        \\
        \\    var i8_wrap = i8.MAX;
        \\    i8_wrap +%= 1_i8;
        \\    if i8_wrap != i8.MIN {
        \\        return -102;
        \\    }
        \\    i8_wrap -%= 1_i8;
        \\    if i8_wrap != i8.MAX {
        \\        return -103;
        \\    }
        \\    var i8_min_mul = i8.MIN;
        \\    i8_min_mul *%= -1_i8;
        \\    var i8_sat_hi = i8.MAX;
        \\    i8_sat_hi +|= 1_i8;
        \\    var i8_sat_lo = i8.MIN;
        \\    i8_sat_lo -|= 1_i8;
        \\    var i8_sat_neg = i8.MIN;
        \\    i8_sat_neg *|= -1_i8;
        \\    if i8_min_mul != i8.MIN or i8_sat_hi != i8.MAX or i8_sat_lo != i8.MIN or i8_sat_neg != i8.MAX {
        \\        return -104;
        \\    }
        \\
        \\    var u16_wrap = 65_535_u16;
        \\    u16_wrap *%= u16.MAX;
        \\    var u16_add = u16.MAX;
        \\    u16_add +%= 1_u16;
        \\    u16_add -%= 1_u16;
        \\    var u16_sat = u16.MAX;
        \\    u16_sat +|= 1_u16;
        \\    var u16_zero = 0_u16;
        \\    u16_zero -|= 1_u16;
        \\    var u16_mul = 400_u16;
        \\    u16_mul *|= 500_u16;
        \\    if u16_wrap != 1_u16 or u16_add != u16.MAX or u16_sat != u16.MAX or
        \\        u16_zero != 0_u16 or u16_mul != u16.MAX
        \\    {
        \\        return -105;
        \\    }
        \\
        \\    var i16_wrap = i16.MAX;
        \\    i16_wrap +%= 1_i16;
        \\    if i16_wrap != i16.MIN {
        \\        return -106;
        \\    }
        \\    i16_wrap -%= 1_i16;
        \\    var i16_min_mul = i16.MIN;
        \\    i16_min_mul *%= -1_i16;
        \\    var i16_sat_hi = i16.MAX;
        \\    i16_sat_hi +|= 1_i16;
        \\    var i16_sat_lo = i16.MIN;
        \\    i16_sat_lo -|= 1_i16;
        \\    var i16_sat_neg = i16.MIN;
        \\    i16_sat_neg *|= -1_i16;
        \\    if i16_wrap != i16.MAX or i16_min_mul != i16.MIN or i16_sat_hi != i16.MAX or
        \\        i16_sat_lo != i16.MIN or i16_sat_neg != i16.MAX
        \\    {
        \\        return -107;
        \\    }
        \\
        \\    var u32_wrap = u32.MAX;
        \\    u32_wrap +%= 1_u32;
        \\    u32_wrap -%= 1_u32;
        \\    u32_wrap *%= 0xFFFF_FFFF_u32;
        \\    var u32_sat = u32.MAX;
        \\    u32_sat +|= 1_u32;
        \\    var u32_zero = 0_u32;
        \\    u32_zero -|= 1_u32;
        \\    var u32_mul = 100_000_u32;
        \\    u32_mul *|= 90_000_u32;
        \\    if u32_wrap != 1_u32 or u32_sat != u32.MAX or u32_zero != 0_u32 or u32_mul != u32.MAX {
        \\        return -108;
        \\    }
        \\
        \\    var i32_wrap = i32.MAX;
        \\    i32_wrap +%= 1_i32;
        \\    if i32_wrap != i32.MIN {
        \\        return -109;
        \\    }
        \\    i32_wrap -%= 1_i32;
        \\    var i32_min_mul = i32.MIN;
        \\    i32_min_mul *%= -1_i32;
        \\    var i32_sat_hi = i32.MAX;
        \\    i32_sat_hi +|= 1_i32;
        \\    var i32_sat_lo = i32.MIN;
        \\    i32_sat_lo -|= 1_i32;
        \\    var i32_sat_neg = i32.MIN;
        \\    i32_sat_neg *|= -1_i32;
        \\    if i32_wrap != i32.MAX or i32_min_mul != i32.MIN or i32_sat_hi != i32.MAX or
        \\        i32_sat_lo != i32.MIN or i32_sat_neg != i32.MAX
        \\    {
        \\        return -110;
        \\    }
        \\
        \\    var u64_wrap = u64.MAX;
        \\    u64_wrap +%= 1_u64;
        \\    u64_wrap -%= 1_u64;
        \\    u64_wrap *%= 0xFFFF_FFFF_FFFF_FFFF_u64;
        \\    var u64_sat = u64.MAX;
        \\    u64_sat +|= 1_u64;
        \\    var u64_zero = 0_u64;
        \\    u64_zero -|= 1_u64;
        \\    var u64_mul = u64.MAX;
        \\    u64_mul *|= 2_u64;
        \\    if u64_wrap != 1_u64 or u64_sat != u64.MAX or u64_zero != 0_u64 or u64_mul != u64.MAX {
        \\        return -111;
        \\    }
        \\
        \\    var i64_wrap = i64.MAX;
        \\    i64_wrap +%= 1_i64;
        \\    if i64_wrap != i64.MIN {
        \\        return -112;
        \\    }
        \\    i64_wrap -%= 1_i64;
        \\    var i64_min_mul = i64.MIN;
        \\    i64_min_mul *%= -1_i64;
        \\    var i64_sat_hi = i64.MAX;
        \\    i64_sat_hi +|= 1_i64;
        \\    var i64_sat_lo = i64.MIN;
        \\    i64_sat_lo -|= 1_i64;
        \\    var i64_sat_neg = i64.MIN;
        \\    i64_sat_neg *|= -1_i64;
        \\    if i64_wrap != i64.MAX or i64_min_mul != i64.MIN or i64_sat_hi != i64.MAX or
        \\        i64_sat_lo != i64.MIN or i64_sat_neg != i64.MAX
        \\    {
        \\        return -113;
        \\    }
        \\
        \\    let trait_sum = (-3_i8).clamp_tag() + 4_i16.clamp_tag() + 9_u16.clamp_tag() + (-1_i32).clamp_tag();
        \\    let inherent_sum = (2_u8.step_double() + 3_u16.step_double() + 4_u32.step_double()) as% i32;
        \\    if trait_sum != 6_i32 or inherent_sum != 21_i32 {
        \\        return -114;
        \\    }
        \\    return 6_i32;
        \\}
    ++ "\n";

    const app_types_src =
        \\pub trait Drop {
        \\    fn drop(&mut self);
        \\}
        \\
        \\pub struct TrackedDrop {
        \\    pub id: i64,
        \\}
        \\
        \\impl Drop for TrackedDrop {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\
        \\@linear
        \\pub struct LinearBundle {
        \\    pub ticket: i32,
        \\    pub dropped_first: TrackedDrop,
        \\    pub dropped_second: TrackedDrop,
        \\}
        \\
        \\@derive(Copy, Equatable)
        \\pub enum StepMode {
        \\    Ready(i32),
        \\    Retry(i32),
        \\    Halted,
        \\}
        \\
        \\pub struct SoaNode {
        \\    pub px: i32,
        \\    pub py: i32,
        \\}
        \\
        \\pub struct RingPair {
        \\    pub cells: [i32; 2],
        \\}
        \\
        \\impl RingPair {
        \\    pub subscript(idx: usize, /): i32 {
        \\        & {
        \\            yield self.cells[idx & 1_usize];
        \\        }
        \\        &mut {
        \\            yield &mut self.cells[idx & 1_usize];
        \\        }
        \\    }
        \\}
    ++ "\n";

    const app_helper_src =
        \\use ../types.{LinearBundle, SoaNode, StepMode, TrackedDrop};
        \\use ../types.StepMode.{Halted as DoneMode, Ready, Retry};
        \\
        \\pub type OptTransform = (fn(i32): i32)?;
        \\pub type FallibleTransform = (fn(i32): i32)!i32;
        \\
        \\pub fn add_two(num: i32): i32 => num + 2_i32;
        \\
        \\pub fn apply_borrowed_clos(seed: i32, transform: |i32|: i32): i32 => transform(seed);
        \\
        \\pub fn apply_owned_clos(seed: i32, transform: own |i32|: i32): i32 => transform(seed);
        \\
        \\pub fn eval_callables_and_braced_stmt(
        \\    seed: i32,
        \\    opt_fn: OptTransform,
        \\    res_fn: FallibleTransform,
        \\): i32 {
        \\    let fn_a = opt_fn orelse return -201;
        \\    let fn_b = res_fn catch return -202;
        \\    let typed_clos = |num: i32|: i32 => num + 3_i32;
        \\    let terse_clos: |i32|: i32 = |num| num + 0_i32;
        \\    let owned_guard = TrackedDrop { id: 91_i64 };
        \\    let owned_val = apply_owned_clos(
        \\        seed,
        \\        own |num: i32|: i32 {
        \\            let moved_guard = own owned_guard;
        \\            num + (moved_guard.id as% i32) - 90_i32
        \\        },
        \\    );
        \\    var left_slot = fn_a(seed);
        \\    var right_slot = fn_b(seed);
        \\    if seed > 0_i32 {
        \\        left_slot += 1_i32;
        \\    }
        \\    (left_slot, right_slot) = (right_slot, left_slot);
        \\    var spin_idx = 0_i32;
        \\    while spin_idx < 1_i32 {
        \\        spin_idx += 1_i32;
        \\    }
        \\    return (typed_clos)(left_slot) +
        \\        apply_borrowed_clos(terse_clos(right_slot), |num| num * 2_i32) - owned_val - 12_i32;
        \\}
        \\
        \\pub fn unpack_linear_rest(bundle: own LinearBundle): i32 {
        \\    let LinearBundle { ticket, .. } = own bundle;
        \\    return ticket;
        \\}
        \\
        \\pub fn step_soa_slice(rows: &mut @soa [SoaNode], ro_view: &@soa [SoaNode]): i32 {
        \\    if rows.len() >= 2_usize and ro_view.len() >= 1_usize {
        \\        rows[1].px += ro_view[0].py;
        \\        return ro_view[0].px + rows[1].px;
        \\    }
        \\    return 0_i32;
        \\}
        \\
        \\pub fn eval_imported_variants(flag: bool): i32 {
        \\    let initial_mode: StepMode = if flag => Ready(4_i32) else DoneMode;
        \\    return ^fsm match initial_mode {
        \\        Ready(num) => continue ^fsm Retry(num + 3_i32),
        \\        Retry(total) where total > 5_i32 => total,
        \\        Retry(_) => continue ^fsm DoneMode,
        \\        DoneMode => 0_i32,
        \\    };
        \\}
    ++ "\n";

    const app_worker_src =
        \\use ./helper & .{
        \\    eval_callables_and_braced_stmt,
        \\    eval_imported_variants,
        \\    step_soa_slice,
        \\    unpack_linear_rest,
        \\};
        \\use ../types.{LinearBundle, RingPair, SoaNode, TrackedDrop};
        \\use pkg/math/ops & .verify_overflow_matrix;
        \\
        \\fn maybe_guard_drop(is_some: bool, code_id: i64): TrackedDrop? {
        \\    if is_some {
        \\        return .Some(TrackedDrop { id: code_id });
        \\    }
        \\    return .None;
        \\}
        \\
        \\fn fallible_scalar(should_fail: bool): i32!i32 {
        \\    defer @drop_trace(503_i64);
        \\    errdefer |err_code| @drop_trace(500_i64 + (err_code as i64));
        \\    if should_fail {
        \\        return .Err(4_i32);
        \\    }
        \\    return .Ok(9_i32);
        \\}
        \\
        \\fn fallible_tracked(should_fail: bool): i32!TrackedDrop {
        \\    let payload = TrackedDrop { id: 501_i64 };
        \\    errdefer |err_ref| {
        \\        if err_ref.id != 501_i64 {
        \\            @trap();
        \\        }
        \\        @drop_trace(502_i64);
        \\    }
        \\    if should_fail {
        \\        return .Err(own payload);
        \\    }
        \\    return .Ok(5_i32);
        \\}
        \\
        \\pub fn run_worker(): i32 {
        \\    let math_pts = (ops.verify_overflow_matrix() + verify_overflow_matrix()) / 2_i32;
        \\    if math_pts < 0_i32 {
        \\        return math_pts;
        \\    }
        \\    let callable_pts = eval_callables_and_braced_stmt(
        \\        2_i32,
        \\        .Some(helper.add_two),
        \\        .Ok(helper.add_two),
        \\    );
        \\    let linear_pts = unpack_linear_rest(own LinearBundle {
        \\        ticket: 5_i32,
        \\        dropped_first: TrackedDrop { id: 101_i64 },
        \\        dropped_second: TrackedDrop { id: 102_i64 },
        \\    });
        \\
        \\    let found_for: i32? = ^find for cand in [10_i32, 25_i32, 40_i32] {
        \\        let _for_guard = TrackedDrop { id: 201_i64 };
        \\        defer @drop_trace(202_i64);
        \\        if cand == 25_i32 {
        \\            break ^find 4_i32;
        \\        }
        \\    };
        \\    let missed_for: i32? = ^miss_for for cand in [1_i32, 2_i32] {
        \\        if cand > 99_i32 {
        \\            break ^miss_for cand;
        \\        }
        \\    };
        \\
        \\    var spin_step = 0_i32;
        \\    let found_while: i32? = ^spin while spin_step < 3_i32 {
        \\        let _while_guard = TrackedDrop { id: 301_i64 };
        \\        defer @drop_trace(302_i64);
        \\        if spin_step == 1_i32 {
        \\            break ^spin 3_i32;
        \\        }
        \\        spin_step += 1_i32;
        \\    };
        \\    var done_step = 0_i32;
        \\    let missed_while: i32? = ^miss_spin while done_step < 2_i32 {
        \\        if done_step > 9_i32 {
        \\            break ^miss_spin done_step;
        \\        }
        \\        done_step += 1_i32;
        \\    };
        \\    if missed_for is .Some(_) or missed_while is .Some(_) {
        \\        return -301;
        \\    }
        \\    let loop_pts = (found_for orelse -99_i32) + (found_while orelse -99_i32);
        \\
        \\    let var_sub_pts = match 12_i32 {
        \\        var mutable_copy := 10_i32..=20_i32 => {
        \\            mutable_copy -= 9_i32;
        \\            mutable_copy
        \\        },
        \\        _ => -401_i32,
        \\    };
        \\    let ro_pair = (2_i32, 3_i32);
        \\    let ref_sub_pts = match ro_pair {
        \\        &pair_ref := (2_i32, _) => pair_ref.0 + pair_ref.1 - 3_i32,
        \\        _ => -402_i32,
        \\    };
        \\    var rw_pair = (1_i32, 4_i32);
        \\    if rw_pair is &mut pair_mut := (1_i32, _) {
        \\        pair_mut.1 = 2_i32;
        \\    }
        \\
        \\    let scrutinee_box: TrackedDrop? = .Some(TrackedDrop { id: 401_i64 });
        \\    let guard_pts = match scrutinee_box {
        \\        .Some(peek_box) where maybe_guard_drop(true, 402_i64) is .Some(miss_tmp) and
        \\            (miss_sum := miss_tmp.id + peek_box.id) > 9_000_i64 => miss_sum as% i32,
        \\        .Some(survived_box) where maybe_guard_drop(true, 403_i64) is .Some(hit_tmp) and
        \\            (hit_delta := hit_tmp.id - survived_box.id) == 2_i64 => {
        \\            @drop_trace(490_i64);
        \\            (hit_delta as% i32) + 1_i32
        \\        },
        \\        .Some(_) => -403_i32,
        \\        .None => -403_i32,
        \\    };
        \\
        \\    let ro_bytes = [10_i32, 20_i32, 30_i32, 40_i32];
        \\    let slice_ro_pts = if ro_bytes[..] is [head_ro, ..&mid_ro, tail_ro] =>
        \\        (head_ro + tail_ro) / 25_i32 + (mid_ro.len() as% i32) - 2_i32
        \\    else
        \\        -404_i32;
        \\    var rw_bytes = [1_i32, 2_i32, 3_i32, 4_i32, 5_i32];
        \\    if (&mut rw_bytes[..]) is [head_rw, ..&mut mid_rw, tail_rw] and mid_rw.len() >= 3_usize {
        \\        mid_rw[0] += head_rw;
        \\        mid_rw[2] += tail_rw;
        \\    }
        \\    if rw_bytes[1] != 3_i32 or rw_bytes[3] != 9_i32 {
        \\        return -405;
        \\    }
        \\
        \\    let caught_var = fallible_scalar(true) catch |var err_num| {
        \\        err_num -= 2_i32;
        \\        err_num
        \\    };
        \\    let caught_ref = fallible_tracked(true) catch |&err_box| (err_box.id as% i32) - 499_i32;
        \\
        \\    var full_own_cnt = 0_i32;
        \\    let full_arr = [TrackedDrop { id: 601_i64 }, TrackedDrop { id: 602_i64 }];
        \\    for owned_el in own full_arr {
        \\        if owned_el.id > 600_i64 {
        \\            full_own_cnt += 1_i32;
        \\        }
        \\    }
        \\    let break_arr = [
        \\        TrackedDrop { id: 701_i64 },
        \\        TrackedDrop { id: 702_i64 },
        \\        TrackedDrop { id: 703_i64 },
        \\    ];
        \\    for early_el in own break_arr {
        \\        if early_el.id == 701_i64 {
        \\            break;
        \\        }
        \\    }
        \\
        \\    var soa_fixed: @soa [SoaNode; 2] = @default_init[@soa [SoaNode; 2]]();
        \\    soa_fixed[0].px = 1_i32;
        \\    soa_fixed[0].py = 2_i32;
        \\    soa_fixed[1].px = 3_i32;
        \\    soa_fixed[1].py = 4_i32;
        \\    let ro_soa: @soa [SoaNode; 1] = @default_init[@soa [SoaNode; 1]]();
        \\    let soa_pts = step_soa_slice(soa_fixed[..], ro_soa[..]);
        \\
        \\    var ring = RingPair { cells: [1_i32, 2_i32] };
        \\    ring[0_usize] += 1_i32;
        \\    let fsm_pts = eval_imported_variants(true);
        \\
        \\    return math_pts + callable_pts + linear_pts + loop_pts + var_sub_pts + ref_sub_pts + rw_pair.1 +
        \\        guard_pts + slice_ro_pts + caught_var + caught_ref + full_own_cnt + soa_pts +
        \\        ring[0_usize] + fsm_pts - 8_i32;
        \\}
    ++ "\n";

    const main_src =
        \\use ./app/sub/worker.run_worker;
        \\
        \\pub fn main(): i32 => run_worker();
    ++ "\n";

    const fid_wasi = try vfs_map.setOverlay("D:/p114a_exec/src/platform/wasi_only.cx", wasi_only_src, .root);
    const fid_ops = try vfs_map.setOverlay("D:/p114a_exec/src/math/ops.cx", math_ops_src, .root);
    const fid_types = try vfs_map.setOverlay("D:/p114a_exec/src/app/types.cx", app_types_src, .root);
    const fid_helper = try vfs_map.setOverlay("D:/p114a_exec/src/app/sub/helper.cx", app_helper_src, .root);
    const fid_worker = try vfs_map.setOverlay("D:/p114a_exec/src/app/sub/worker.cx", app_worker_src, .root);
    const fid_main = try vfs_map.setOverlay("D:/p114a_exec/src/main.cx", main_src, .root);

    const mounted_entries = [_]struct { fid: FileId, path: []const u8, src: []const u8 }{
        .{ .fid = fid_wasi, .path = "D:/p114a_exec/src/platform/wasi_only.cx", .src = wasi_only_src },
        .{ .fid = fid_ops, .path = "D:/p114a_exec/src/math/ops.cx", .src = math_ops_src },
        .{ .fid = fid_types, .path = "D:/p114a_exec/src/app/types.cx", .src = app_types_src },
        .{ .fid = fid_helper, .path = "D:/p114a_exec/src/app/sub/helper.cx", .src = app_helper_src },
        .{ .fid = fid_worker, .path = "D:/p114a_exec/src/app/sub/worker.cx", .src = app_worker_src },
        .{ .fid = fid_main, .path = "D:/p114a_exec/src/main.cx", .src = main_src },
    };
    for (mounted_entries) |entry| {
        try db.setFilePackageId(entry.fid, .root);
        try db.setFilePath(entry.fid, entry.path);
        _ = try db.setInput(entry.fid, entry.src, .low);
    }
    try db.discoverAndMountReachableUseGraph(&.{ fid_main, fid_wasi }, .{ .vfs_map = &vfs_map });

    for (mounted_entries) |entry| {
        const proj_sink = try db.projectFileDiagnostics(entry.fid);
        if (proj_sink.error_count != 0) {
            for (proj_sink.asSlice()) |diag_item| {
                std.debug.print(
                    "[{s}] {s}: {s}\n",
                    .{ entry.path, diag_item.code.asCodeStr(), diag_item.message },
                );
            }
        }
        try std.testing.expectEqual(@as(u32, 0), proj_sink.error_count);
    }

    // [1] 4-tier differential oracle (`MirVm --dev`, `MirVm --release`, `-ofmt=c --dev`, `LLVM --release`):
    var oracle_sink = DiagnosticSink.init(allocator);
    defer oracle_sink.deinit();
    var report = corex.runFourTierDiffOracleOnDb(allocator, &db, fid_main, .{
        .io = io,
        .vfs_source_map = &vfs_map,
        .diagnostic_sink = &oracle_sink,
    }) catch |oracle_err| {
        for (oracle_sink.asSlice()) |diag_item| {
            std.debug.print("[oracle_sink] {s}: {s}\n", .{ diag_item.code.asCodeStr(), diag_item.message });
        }
        return oracle_err;
    };
    defer report.deinit(allocator);
    if (!report.is_all_matching) {
        std.debug.print("{s}\n", .{report.rendered_diff_table});
    }
    try std.testing.expect(report.is_all_matching);
    try std.testing.expect(!report.outcomes[0].has_trapped);
    try std.testing.expectEqual(@as(i64, 42), report.outcomes[0].return_scalar_i64);

    // Verify exact drop & unwind trace markers across `@linear ..`, per-iteration `break ^label`, `where` miss/hit, & `for in own`:
    const drops = report.outcomes[0].drop_trace;
    const expected_once_ids = [_]i64{
        91,  101, 102, 402, 490, 403, 401, 504,
        503, 502, 501, 601, 602, 701, 702, 703,
    };
    for (expected_once_ids) |must_id| {
        var hit_count: usize = 0;
        for (drops) |actual_id| {
            if (actual_id == must_id) hit_count += 1;
        }
        if (hit_count != 1) {
            std.debug.print("Expected drop_trace ID {d} once, got {d} in {any}\n", .{ must_id, hit_count, drops });
        }
        try std.testing.expectEqual(@as(usize, 1), hit_count);
    }
    const expected_twice_ids = [_]i64{ 202, 201, 302, 301 };
    for (expected_twice_ids) |twice_id| {
        var hit_count: usize = 0;
        for (drops) |actual_id| {
            if (actual_id == twice_id) hit_count += 1;
        }
        if (hit_count != 2) {
            std.debug.print("Expected drop_trace ID {d} twice, got {d} in {any}\n", .{ twice_id, hit_count, drops });
        }
        try std.testing.expectEqual(@as(usize, 2), hit_count);
    }

    // `where` guard miss temp (`402`) must drop BEFORE Arm-2 body (`490`), and non-`Copy` scrutinee (`401`) AFTER `490`:
    var pos_402: usize = 0;
    var pos_490: usize = 0;
    var pos_401: usize = 0;
    for (drops, 0..) |actual_id, idx| {
        if (actual_id == 402) pos_402 = idx;
        if (actual_id == 490) pos_490 = idx;
        if (actual_id == 401) pos_401 = idx;
    }
    try std.testing.expect(pos_402 < pos_490);
    try std.testing.expect(pos_490 < pos_401);

    // [2] Execute remaining two native combinations (`-ofmt=c --release` & `LLVM --dev`) with `COREX_ORACLE_TRACE_FILE`:
    const scratch_dir = try createScratchWorkspace(allocator, io, "six_mode_native");
    defer removeScratchWorkspace(allocator, io, scratch_dir);

    const host_spec = corex.TargetSpec.host();
    const exe_ext = host_spec.executableExtension();
    const c99_rel_exe = try std.fmt.allocPrint(allocator, "{s}/c99_rel{s}", .{ scratch_dir, exe_ext });
    defer allocator.free(c99_rel_exe);
    const llvm_dev_exe = try std.fmt.allocPrint(allocator, "{s}/llvm_dev{s}", .{ scratch_dir, exe_ext });
    defer allocator.free(llvm_dev_exe);

    var c99_rel_art = try db.compileModuleArtifact(
        fid_main,
        .{
            .tier_a_c99 = .{
                .target = host_spec,
                .is_release_mode = true,
                .has_line_directives = false,
            },
        },
        .{
            .artifact_kind = .executable,
            .is_oracle_trace_enabled = true,
            .output_path = c99_rel_exe,
            .vfs_source_map = &vfs_map,
            .io = io,
            .diagnostic_sink = &oracle_sink,
        },
    );
    defer c99_rel_art.deinit(allocator);

    var llvm_dev_art = try db.compileModuleArtifact(
        fid_main,
        .{
            .tier_b_llvm = .{
                .target = host_spec,
                .opt_level = .debug_o0,
                .is_release_mode = false,
            },
        },
        .{
            .artifact_kind = .executable,
            .is_oracle_trace_enabled = true,
            .output_path = llvm_dev_exe,
            .vfs_source_map = &vfs_map,
            .io = io,
            .diagnostic_sink = &oracle_sink,
        },
    );
    defer llvm_dev_art.deinit(allocator);
    try std.testing.expect(!oracle_sink.hasErrors());

    for ([_][]const u8{ c99_rel_exe, llvm_dev_exe }, 0..) |bin_path, mode_idx| {
        const trace_path = try std.fmt.allocPrint(allocator, "{s}/mode_{d}.trace", .{ scratch_dir, mode_idx });
        defer allocator.free(trace_path);

        var child_env = std.process.Environ.Map.init(allocator);
        defer child_env.deinit();
        if (host_spec.isWindows()) {
            try child_env.put("SystemRoot", "C:\\Windows");
        }
        try child_env.put("COREX_ORACLE_TRACE_FILE", trace_path);

        const run_res = try std.process.run(allocator, io, .{
            .argv = &.{bin_path},
            .environ_map = &child_env,
        });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        try std.testing.expect(run_res.term == .exited);
        try std.testing.expectEqual(@as(u8, 42), run_res.term.exited);

        const trace_bytes = try std.Io.Dir.cwd().readFileAlloc(io, trace_path, allocator, .limited(256 * 1024));
        defer allocator.free(trace_bytes);
        try std.testing.expect(std.mem.indexOf(u8, trace_bytes, "RET:42") != null);

        var parsed_drops: std.ArrayListUnmanaged(i64) = .empty;
        defer parsed_drops.deinit(allocator);
        var line_iter = std.mem.splitScalar(u8, trace_bytes, '\n');
        while (line_iter.next()) |raw_line| {
            const clean_line = std.mem.trimEnd(u8, raw_line, "\r ");
            if (std.mem.startsWith(u8, clean_line, "DROP:")) {
                try parsed_drops.append(allocator, try std.fmt.parseInt(i64, clean_line["DROP:".len..], 10));
            }
        }
        try std.testing.expectEqualSlices(i64, drops, parsed_drops.items);
    }
}

test "test_phase114a_multifile_stdlib_for_own_vec_arr_soa_and_six_mode_parity" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const scratch_dir = try createScratchWorkspace(allocator, io, "stdlib_own_soa");
    defer removeScratchWorkspace(allocator, io, scratch_dir);

    const pkg_dir = try std.fmt.allocPrint(allocator, "{s}/pkg_ws", .{scratch_dir});
    defer allocator.free(pkg_dir);
    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "corex.toml",
        "[package]\nname = \"p114a-own-soa\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "src/items/model.cx",
        \\@derive(Copy, Equatable)
        \\pub struct MetricA {
        \\    pub weight: i32,
        \\}
        \\
        \\@derive(Copy, Equatable)
        \\pub struct MetricB {
        \\    pub weight: i32,
        \\}
        \\
        \\pub trait WeightedItem {
        \\    fn scaled_weight(self, factor: i32): i32;
        \\}
        \\
        \\impl MetricA | MetricB {
        \\    pub fn raw_weight(self): i32 => self.weight;
        \\}
        \\
        \\impl WeightedItem for MetricA | MetricB {
        \\    pub fn scaled_weight(self, factor: i32): i32 => self.weight * factor;
        \\}
        \\
        \\pub struct Particle {
        \\    pub px: i32,
        \\    pub py: i32,
        \\}
        ++ "\n",
    );

    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "src/items/drain.cx",
        \\use ./model.{MetricA, MetricB, Particle, WeightedItem};
        \\use cx/col.Vec;
        \\use cx/mem.{disable_alloc_telemetry, enable_alloc_telemetry, snapshot_alloc_telemetry};
        \\use cx/str.String;
        \\
        \\fn fail_with_heap_string(should_fail: bool): i32!String {
        \\    let err_msg = String.from_str("heap-allocated-errdefer-payload-message-012345");
        \\    errdefer |err_view| {
        \\        if err_view.as_str().len() != 46_usize {
        \\            @trap();
        \\        }
        \\    }
        \\    if should_fail {
        \\        return .Err(own err_msg);
        \\    }
        \\    return .Ok(7_i32);
        \\}
        \\
        \\fn sum_soa_view(view: &@soa [Particle]): i32 {
        \\    var total = 0_i32;
        \\    for idx in 0_usize..view.len() {
        \\        total += view[idx].px + view[idx].py;
        \\    }
        \\    return total;
        \\}
        \\
        \\fn run_owned_loops_and_catches(): i32 {
        \\    let arr_full = [
        \\        String.from_str("heap-owned-array-full-element-alpha-0001"),
        \\        String.from_str("heap-owned-array-full-element-bravo-0002"),
        \\    ];
        \\    var byte_acc = 0_usize;
        \\    for text_item in own arr_full {
        \\        byte_acc += text_item.as_str().len();
        \\    }
        \\
        \\    let arr_early = [
        \\        String.from_str("heap-owned-array-break-element-0001-long"),
        \\        String.from_str("heap-owned-array-break-element-0002-long"),
        \\        String.from_str("heap-owned-array-break-element-0003-long"),
        \\        String.from_str("heap-owned-array-break-element-0004-long"),
        \\    ];
        \\    for text_item, item_idx in own arr_early {
        \\        byte_acc += text_item.as_str().len();
        \\        if item_idx == 1_usize {
        \\            break;
        \\        }
        \\    }
        \\
        \\    var vec_full = Vec[String].with_capacity(3_usize);
        \\    vec_full.push(own String.from_str("heap-owned-vec-full-element-alpha-00001"));
        \\    vec_full.push(own String.from_str("heap-owned-vec-full-element-bravo-00002"));
        \\    vec_full.push(own String.from_str("heap-owned-vec-full-element-delta-00003"));
        \\    for vec_item in own vec_full {
        \\        byte_acc += vec_item.as_str().len();
        \\    }
        \\
        \\    var vec_early = Vec[String].with_capacity(4_usize);
        \\    vec_early.push(own String.from_str("heap-owned-vec-break-element-alpha-0001"));
        \\    vec_early.push(own String.from_str("heap-owned-vec-break-element-bravo-0002"));
        \\    vec_early.push(own String.from_str("heap-owned-vec-break-element-delta-0003"));
        \\    vec_early.push(own String.from_str("heap-owned-vec-break-element-gamma-0004"));
        \\    for vec_item, vec_idx in own vec_early {
        \\        byte_acc += vec_item.as_str().len();
        \\        if vec_idx == 0_usize {
        \\            break;
        \\        }
        \\    }
        \\
        \\    // Mid-function check: `for … in own Vec` & `[T; N]` must have already released all heap blocks!
        \\    let mid_stats = snapshot_alloc_telemetry();
        \\    if mid_stats.live_system_blocks != 0_u64 or mid_stats.live_bytes != 0_u64 {
        \\        return 10_i32;
        \\    }
        \\
        \\    let caught_by_ref = fail_with_heap_string(true) catch |&err_ref| err_ref.as_str().len() as% i32;
        \\    let caught_by_var = fail_with_heap_string(true) catch |var err_owned| {
        \\        err_owned.push_str("-ok");
        \\        err_owned.as_str().len() as% i32
        \\    };
        \\
        \\    let soa_total = {
        \\        var pvec: @soa Vec[Particle] = @soa Vec[Particle].with_capacity(4_usize);
        \\        pvec.push(own Particle { px: 2_i32, py: 3_i32 });
        \\        pvec.push(own Particle { px: 4_i32, py: 5_i32 });
        \\        let full_soa: @soa [Particle] = pvec.as_soa_slice();
        \\        sum_soa_view(full_soa[0_usize..full_soa.len()])
        \\    };
        \\    let multi_impl_total = MetricA { weight: 3_i32 }.raw_weight() +
        \\        MetricB { weight: 4_i32 }.scaled_weight(2_i32);
        \\    if byte_acc != 316_usize or caught_by_ref != 46_i32 or caught_by_var != 49_i32 {
        \\        return 13_i32;
        \\    }
        \\    if soa_total != 14_i32 or multi_impl_total != 11_i32 {
        \\        return 14_i32;
        \\    }
        \\    return 0_i32;
        \\}
        \\
        \\pub fn verify_heap_drains_and_soa(): i32 {
        \\    enable_alloc_telemetry();
        \\    let workload_rc = run_owned_loops_and_catches();
        \\    let stats = snapshot_alloc_telemetry();
        \\    disable_alloc_telemetry();
        \\    if workload_rc != 0_i32 {
        \\        return workload_rc;
        \\    }
        \\    if stats.cumulative_allocs < 12_u64 {
        \\        return 11_i32;
        \\    }
        \\    if stats.live_system_blocks != 0_u64 or stats.live_arena_slabs != 0_u64 or stats.live_bytes != 0_u64 {
        \\        return 12_i32;
        \\    }
        \\    return 0_i32;
        \\}
        ++ "\n",
    );

    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "src/main.cx",
        \\use ./items/drain.verify_heap_drains_and_soa;
        \\
        \\pub fn main(): i32 => verify_heap_drains_and_soa();
        ++ "\n",
    );

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{pkg_dir});
    defer allocator.free(toml_path);

    // [1] `corex check --sast-strict --deny-warnings`:
    var chk_res = try runCliInProcess(
        allocator,
        io,
        null,
        &.{ "--color=never", "check", "--sast-strict", "--deny-warnings", "--manifest-path", toml_path },
    );
    defer chk_res.deinit(allocator);
    if (chk_res.exit_code != 0) {
        std.debug.print("stdlib_own_soa check stderr:\n{s}\n", .{chk_res.stderr});
    }
    try std.testing.expectEqual(@as(u8, 0), chk_res.exit_code);

    // [2] All 6 execution combinations (`run --diff-backends`, `run --release --ofmt=c`, `run --dev --ofmt=llvm`):
    const cli_modes = [_][]const []const u8{
        &.{ "--color=never", "run", "--diff-backends", "--manifest-path", toml_path },
        &.{ "--color=never", "run", "--release", "--ofmt=c", "--manifest-path", toml_path },
        &.{ "--color=never", "run", "--dev", "--ofmt=llvm", "--manifest-path", toml_path },
    };
    for (cli_modes) |cli_argv| {
        var run_res = try runCliInProcess(allocator, io, null, cli_argv);
        defer run_res.deinit(allocator);
        if (run_res.exit_code != 0) {
            std.debug.print("CLI mode failed ({s}):\n{s}\n", .{ cli_argv[2], run_res.stderr });
        }
        try std.testing.expectEqual(@as(u8, 0), run_res.exit_code);
    }
}

test "test_phase114a_cross_target_object_emission_incremental_reparse_and_structure_fuzz" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [0] Full-file `lowerAndVerifySourceMirSast` regression on multi-target `impl Alpha | Beta` sibling calls:
    {
        const multi_mod_src =
            \\@derive(Copy)
            \\pub struct Alpha {
            \\    pub val: i32,
            \\}
            \\@derive(Copy)
            \\pub struct Beta {
            \\    pub val: i32,
            \\}
            \\impl Alpha | Beta {
            \\    pub fn first(self): i32 => self.second();
            \\    pub fn second(self): i32 => self.val + 1_i32;
            \\}
            \\pub fn sum_both(): i32 => (Alpha { val: 2_i32 }).first() + (Beta { val: 3_i32 }).first();
        ;
        var multi_sast = try corex.lowerAndVerifySourceMirSast(
            allocator,
            FileId.fromInt(5410),
            multi_mod_src,
            corex.TargetLayout.NATIVE_64,
            .{},
        );
        defer multi_sast.deinit();
        try std.testing.expect(!multi_sast.diagnostics.hasErrors());
    }

    // [1] Cross-Target (`Windows`, `Linux`, `macOS`, `wasm32-wasi`) `--dev` & `--release` IR determinism + `.obj`/`.o`:
    {
        const scratch_dir = try createScratchWorkspace(allocator, io, "cross_targets");
        defer removeScratchWorkspace(allocator, io, scratch_dir);

        const host_side_src =
            \\@cfg(target.os != "wasi");
            \\pub fn platform_bias(): i32 => 10_i32;
        ++ "\n";
        const wasi_side_src =
            \\@cfg(target.os == "wasi");
            \\pub fn platform_bias(): i32 => 20_i32;
        ++ "\n";
        const cross_main_src =
            \\@cfg(target.os != "wasi")
            \\use ./host_bias.platform_bias;
            \\@cfg(target.os == "wasi")
            \\use ./wasi_bias.platform_bias;
            \\
            \\pub trait BitTag {
            \\    fn tag_score(self): i32;
            \\}
            \\
            \\impl BitTag for u16 | i16 | u32 {
            \\    pub fn tag_score(self): i32 => if (self as i64) >= 0_i64 => 3_i32 else 1_i32;
            \\}
            \\
            \\pub struct SoaPt {
            \\    pub px: i32,
            \\    pub py: i32,
            \\}
            \\
            \\fn touch_cleanup() {}
            \\
            \\pub fn cross_kernel(seed: i32, bytes: &mut [u8]): i32 {
            \\    defer touch_cleanup();
            \\    var acc = 65_535_u16;
            \\    acc *%= u16.MAX;
            \\    acc +|= 4_u16;
            \\    var signed_clamped = i16.MIN;
            \\    signed_clamped *|= -1_i16;
            \\    if bytes is [head_b, ..&mut mid_rw, tail_b] and not mid_rw.is_empty() {
            \\        mid_rw[0] = head_b +% tail_b;
            \\    }
            \\    let loop_hit: i32 = (^scan for idx in 0_i32..4_i32 {
            \\        if idx == 2_i32 {
            \\            break ^scan idx;
            \\        }
            \\    }) orelse 0_i32;
            \\    let guarded = match (seed, loop_hit) {
            \\        whole_pair := (left_v, right_v) where (sum_v := left_v + right_v) > 0_i32 =>
            \\            whole_pair.0 + sum_v,
            \\        _ => 0_i32,
            \\    };
            \\    var pts: @soa [SoaPt; 2] = @default_init[@soa [SoaPt; 2]]();
            \\    pts[0].px = (acc as i32) + (signed_clamped as i32);
            \\    return pts[0].px + guarded + 5_u16.tag_score() + (-2_i16).tag_score() + platform_bias();
            \\}
        ++ "\n";

        const targets = [_]corex.TargetSpec{
            corex.TargetSpec.X86_64_WINDOWS,
            corex.TargetSpec.X86_64_LINUX,
            corex.TargetSpec.AARCH64_MACOS,
            corex.TargetSpec.WASM32_WASI,
        };

        for (targets) |target_spec| {
            for ([_]bool{ false, true }) |is_release_mode| {
                var db1 = try CompilerDb.init(allocator);
                defer db1.deinit();
                db1.setTargetSpec(target_spec);
                var vfs1 = VfsSourceMap.init(allocator, &db1.interner);
                defer vfs1.deinit(io);
                try db1.setPackageSourceRoot(.root, "D:/cross/src");

                const fid_h1 = try vfs1.setOverlay("D:/cross/src/host_bias.cx", host_side_src, .root);
                const fid_w1 = try vfs1.setOverlay("D:/cross/src/wasi_bias.cx", wasi_side_src, .root);
                const fid_m1 = try vfs1.setOverlay("D:/cross/src/lib.cx", cross_main_src, .root);
                for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
                    .{ .fid = fid_h1, .path = "D:/cross/src/host_bias.cx", .src = host_side_src },
                    .{ .fid = fid_w1, .path = "D:/cross/src/wasi_bias.cx", .src = wasi_side_src },
                    .{ .fid = fid_m1, .path = "D:/cross/src/lib.cx", .src = cross_main_src },
                }) |entry| {
                    try db1.setFilePackageId(entry.fid, .root);
                    try db1.setFilePath(entry.fid, entry.path);
                    _ = try db1.setInput(entry.fid, entry.src, .low);
                }
                try db1.discoverAndMountReachableUseGraph(&.{ fid_m1, fid_h1, fid_w1 }, .{ .vfs_map = &vfs1 });
                for ([_]FileId{ fid_m1, fid_h1, fid_w1 }) |chk_fid| {
                    const chk_sink = try db1.projectFileDiagnostics(chk_fid);
                    if (chk_sink.error_count != 0) {
                        for (chk_sink.asSlice()) |diag_item| {
                            std.debug.print(
                                "[cross fid={d}] {s}: {s}\n",
                                .{ chk_fid.asInt(), diag_item.code.asCodeStr(), diag_item.message },
                            );
                        }
                    }
                    try std.testing.expectEqual(@as(u32, 0), chk_sink.error_count);
                }

                var db2 = try CompilerDb.init(allocator);
                defer db2.deinit();
                db2.setTargetSpec(target_spec);
                var vfs2 = VfsSourceMap.init(allocator, &db2.interner);
                defer vfs2.deinit(io);
                try db2.setPackageSourceRoot(.root, "D:/cross/src");
                const fid_h2 = try vfs2.setOverlay("D:/cross/src/host_bias.cx", host_side_src, .root);
                const fid_w2 = try vfs2.setOverlay("D:/cross/src/wasi_bias.cx", wasi_side_src, .root);
                const fid_m2 = try vfs2.setOverlay("D:/cross/src/lib.cx", cross_main_src, .root);
                for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
                    .{ .fid = fid_h2, .path = "D:/cross/src/host_bias.cx", .src = host_side_src },
                    .{ .fid = fid_w2, .path = "D:/cross/src/wasi_bias.cx", .src = wasi_side_src },
                    .{ .fid = fid_m2, .path = "D:/cross/src/lib.cx", .src = cross_main_src },
                }) |entry| {
                    try db2.setFilePackageId(entry.fid, .root);
                    try db2.setFilePath(entry.fid, entry.path);
                    _ = try db2.setInput(entry.fid, entry.src, .low);
                }
                try db2.discoverAndMountReachableUseGraph(&.{ fid_m2, fid_h2, fid_w2 }, .{ .vfs_map = &vfs2 });
                for ([_]FileId{ fid_m2, fid_h2, fid_w2 }) |chk_fid2| {
                    const chk_sink2 = try db2.projectFileDiagnostics(chk_fid2);
                    try std.testing.expectEqual(@as(u32, 0), chk_sink2.error_count);
                }

                var sink = DiagnosticSink.init(allocator);
                defer sink.deinit();

                var c_ir1 = try db1.compileModuleArtifact(
                    fid_m1,
                    .{
                        .tier_a_c99 = .{
                            .target = target_spec,
                            .is_release_mode = is_release_mode,
                            .has_line_directives = false,
                        },
                    },
                    .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
                );
                defer c_ir1.deinit(allocator);
                var c_ir2 = try db2.compileModuleArtifact(
                    fid_m2,
                    .{
                        .tier_a_c99 = .{
                            .target = target_spec,
                            .is_release_mode = is_release_mode,
                            .has_line_directives = false,
                        },
                    },
                    .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
                );
                defer c_ir2.deinit(allocator);
                try std.testing.expect(!sink.hasErrors());
                try std.testing.expectEqualStrings(c_ir1.emitted_text, c_ir2.emitted_text);
                try std.testing.expect(std.mem.indexOf(u8, c_ir1.emitted_text, "void*") == null);

                const llvm_opt: corex.codegen_abi.OptLevel = if (is_release_mode) .release_fast_o2 else .debug_o0;
                var ll_ir1 = try db1.compileModuleArtifact(
                    fid_m1,
                    .{
                        .tier_b_llvm = .{
                            .target = target_spec,
                            .opt_level = llvm_opt,
                            .is_release_mode = is_release_mode,
                        },
                    },
                    .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
                );
                defer ll_ir1.deinit(allocator);
                var ll_ir2 = try db2.compileModuleArtifact(
                    fid_m2,
                    .{
                        .tier_b_llvm = .{
                            .target = target_spec,
                            .opt_level = llvm_opt,
                            .is_release_mode = is_release_mode,
                        },
                    },
                    .{ .artifact_kind = .source_text, .diagnostic_sink = &sink },
                );
                defer ll_ir2.deinit(allocator);
                try std.testing.expect(!sink.hasErrors());
                try std.testing.expectEqualStrings(ll_ir1.emitted_text, ll_ir2.emitted_text);

                if (is_release_mode) {
                    const obj_path = try std.fmt.allocPrint(
                        allocator,
                        "{s}/cross_{s}{s}",
                        .{ scratch_dir, target_spec.canonicalName(), target_spec.objectExtension() },
                    );
                    defer allocator.free(obj_path);
                    var ll_obj = try db1.compileModuleArtifact(
                        fid_m1,
                        .{
                            .tier_b_llvm = .{
                                .target = target_spec,
                                .opt_level = .release_fast_o2,
                                .is_release_mode = true,
                            },
                        },
                        .{
                            .artifact_kind = .object_file,
                            .output_path = obj_path,
                            .io = io,
                            .diagnostic_sink = &sink,
                        },
                    );
                    defer ll_obj.deinit(allocator);
                    try std.testing.expect(!sink.hasErrors());
                    const obj_bytes = try std.Io.Dir.cwd().readFileAlloc(
                        io,
                        obj_path,
                        allocator,
                        .limited(4 * 1024 * 1024),
                    );
                    defer allocator.free(obj_bytes);
                    try std.testing.expect(obj_bytes.len > 64);
                }
            }
        }
    }

    // [2] Incremental `reparseIncremental` bit-for-bit parity across all `Phase 11.4a` tokens & constructs:
    {
        const seed_module =
            \\@cfg(target.os != .Wasi);
            \\
            \\use cx/io & .Reader;
            \\
            \\pub trait SlotScore {
            \\    fn slot_val(self): u32;
            \\}
            \\
            \\impl SlotScore for u16 | i16 {
            \\    pub fn slot_val(self): u32 => 16_u32;
            \\}
            \\
            \\pub fn edit_target_zero(val: i32, bytes: &mut [u8]): i32 {
            \\    // [p114a_edit_0]
            \\    return val + 1_i32;
            \\    // [p114a_end_0]
            \\}
            \\
            \\pub fn edit_target_one(val: i32, opt_in: i32?): i32 {
            \\    // [p114a_edit_1]
            \\    return opt_in orelse val;
            \\    // [p114a_end_1]
            \\}
        ++ "\n";

        const edit_snippets = [_][]const u8{
            "var acc = val;\n    acc +%= 2_i32;\n    acc -%= 1_i32;\n    acc *%= 3_i32;\n    return acc;",
            "var sat = val;\n    sat +|= 9_i32;\n    sat -|= 2_i32;\n    sat *|= -1_i32;\n    return sat;",
            "defer _ = val;\n    let clos = |num: i32|: i32 => num +% 1_i32;\n    return clos(val);",
            "if bytes is [head_b, ..&mut mid_rw, tail_b] {\n        _ = (head_b, mid_rw, tail_b);\n    }\n    return val;",
            "return ^fsm match val {\n        var hit := 0_i32..=5_i32 where hit > 1_i32 => break ^fsm hit,\n        _ => 0_i32,\n    };",
            "let found = ^find for item in 0_i32..4_i32 {\n        break ^find item;\n    } orelse 0_i32;\n    return found;",
            "var left_v = val;\n    var right_v = 1_i32;\n    if val > 0_i32 {\n        left_v += 1_i32;\n    }\n" ++
                "    (left_v, right_v) = (right_v, left_v);\n    return left_v;",
            "for elem in own [1_i32, 2_i32] {\n        _ = elem;\n    }\n    return val;",
        };

        var current_src = try allocator.dupe(u8, seed_module);
        defer allocator.free(current_src);

        var inc_tok = corex.TokenBuffer.init(allocator);
        defer inc_tok.deinit();
        var inc_cst = corex.LosslessCstArena.init(allocator);
        defer inc_cst.deinit();
        var inc_ast = corex.AstArena.init(allocator);
        defer inc_ast.deinit();

        var ref_tok = corex.TokenBuffer.init(allocator);
        defer ref_tok.deinit();
        var ref_cst = corex.LosslessCstArena.init(allocator);
        defer ref_cst.deinit();
        var ref_ast = corex.AstArena.init(allocator);
        defer ref_ast.deinit();

        const fid = FileId.fromInt(5400);
        _ = try corex.parseSource(current_src, fid, &inc_tok, &inc_cst, &inc_ast, null, null);

        const start_tags = [2][]const u8{ "// [p114a_edit_0]\n    ", "// [p114a_edit_1]\n    " };
        const end_tags = [2][]const u8{ "\n    // [p114a_end_0]", "\n    // [p114a_end_1]" };

        var prng = std.Random.DefaultPrng.init(0x114A_2026_CAFE_BEEF);
        const rng = prng.random();
        var fast_splices: usize = 0;
        var step_i: usize = 0;
        while (step_i < 96) : (step_i += 1) {
            const slot = step_i & 1;
            const edit_start = std.mem.indexOf(u8, current_src, start_tags[slot]).? + start_tags[slot].len;
            const edit_old_end = std.mem.indexOfPos(u8, current_src, edit_start, end_tags[slot]).?;
            const rep = edit_snippets[(step_i + rng.uintLessThan(usize, edit_snippets.len)) % edit_snippets.len];

            const next_len = current_src.len - (edit_old_end - edit_start) + rep.len;
            const next_src = try allocator.alloc(u8, next_len);
            @memcpy(next_src[0..edit_start], current_src[0..edit_start]);
            @memcpy(next_src[edit_start .. edit_start + rep.len], rep);
            @memcpy(next_src[edit_start + rep.len .. next_len], current_src[edit_old_end..]);

            const stats = try corex.reparseIncremental(
                next_src,
                fid,
                corex.EditRange{
                    .start_byte = @intCast(edit_start),
                    .old_end_byte = @intCast(edit_old_end),
                    .new_end_byte = @intCast(edit_start + rep.len),
                },
                &inc_tok,
                &inc_cst,
                &inc_ast,
                null,
                null,
            );
            if (stats.is_fast_splice) fast_splices += 1;

            const reconstructed = try inc_cst.reconstructSource(allocator, next_src, &inc_tok);
            defer allocator.free(reconstructed);
            try std.testing.expectEqualStrings(next_src, reconstructed);

            _ = try corex.parseSource(next_src, fid, &ref_tok, &ref_cst, &ref_ast, null, null);
            try std.testing.expectEqual(ref_tok.countTokens(), inc_tok.countTokens());
            try std.testing.expectEqualSlices(
                corex.syntax_arenas.TriviaPiece,
                ref_tok.trivia.items,
                inc_tok.trivia.items,
            );
            try std.testing.expectEqual(ref_cst.countNodes(), inc_cst.countNodes());
            var node_i: usize = 0;
            while (node_i < ref_cst.countNodes()) : (node_i += 1) {
                const cid = corex.CstNodeIndex.fromInt(@intCast(node_i));
                try std.testing.expectEqual(ref_cst.getNode(cid), inc_cst.getNode(cid));
            }
            try std.testing.expectEqual(ref_ast.countNodes(), inc_ast.countNodes());
            node_i = 0;
            while (node_i < ref_ast.countNodes()) : (node_i += 1) {
                const aid = corex.NodeIndex.fromInt(@intCast(node_i));
                try std.testing.expectEqual(ref_ast.getNode(aid), inc_ast.getNode(aid));
                try std.testing.expectEqual(ref_ast.getCstOrigin(aid), inc_ast.getCstOrigin(aid));
            }
            try std.testing.expectEqualSlices(u32, ref_ast.extra_data.items, inc_ast.extra_data.items);

            allocator.free(current_src);
            current_src = next_src;
        }
        try std.testing.expect(fast_splices >= 48);
    }

    // [3] Structure-aware `Phase 11.4a` parser mutation + `upgradeSource` convergence fuzzing:
    {
        const grammar_fragments = [_][]const u8{
            "@cfg(target.os != .Wasi);\n",
            "use cx/io & .{Reader, Writer as Wr};\n",
            "use ./geom.Status.{Active, Idle as Dormant};\n",
            "pub type OptPred = (fn(i32): bool)?;\n",
            "pub type ResHook = (|i32|: i32)!u32;\n",
            "impl TagTrait for u8 | u16 | u32 { pub fn bits(self): u32 => 8_u32; }\n",
            "impl Meter | Second { pub fn raw(self): i32 => 0_i32; }\n",
            "pub fn arrow_fn(num: i32, rows: &mut @soa [Pt]): i32 => num *% 2_i32;\n",
            "pub fn body_flow(items: &mut [u8], vec_in: own @soa Vec[Pt]): i32 {\n",
            "    defer cleanup_slot();\n    errdefer |err_ref| log_err(err_ref);\n",
            "    var acc = 1_i32; acc +%= 2_i32; acc -%= 1_i32; acc *%= 3_i32; acc +|= 4_i32; acc -|= 1_i32; acc *|= 2_i32;\n",
            "    let step_cb = own |num: i32|: i32 => num + 1_i32; let terse_cb = |num| num;\n",
            "    let found = ^find for elem in own items { break ^find 1_i32; } orelse 0_i32;\n",
            "    let spun = ^spin while acc < 9_i32 { break ^spin acc; } orelse 0_i32;\n",
            "    let caught = try_op() catch |var err_mut| err_mut catch |&err_ro| 0_i32;\n",
            "    if items is [head_b, ..&mut mid_rw, tail_b] { _ = (head_b, mid_rw, tail_b); }\n",
            "    return ^fsm match opt_v {\n" ++
                "        &mut ref_sub := .Some(var inner) where inner > 0 => continue ^fsm .None,\n" ++
                "        _ => break ^fsm 0,\n    };\n}\n",
        };

        var prng = std.Random.DefaultPrng.init(0x5EED_114A_F022_0001);
        const rng = prng.random();
        var tok_buf = corex.TokenBuffer.init(allocator);
        defer tok_buf.deinit();
        var cst_arena = corex.LosslessCstArena.init(allocator);
        defer cst_arena.deinit();
        var ast_arena = corex.AstArena.init(allocator);
        defer ast_arena.deinit();
        var interner = try StringInterner.init(allocator);
        defer interner.deinit();

        var buf: [1536]u8 = undefined;
        var iter_i: usize = 0;
        while (iter_i < 192) : (iter_i += 1) {
            var used_len: usize = 0;
            const count = rng.intRangeAtMost(usize, 1, 8);
            var frag_i: usize = 0;
            while (frag_i < count) : (frag_i += 1) {
                const frag = grammar_fragments[rng.uintLessThan(usize, grammar_fragments.len)];
                if (used_len + frag.len <= buf.len) {
                    @memcpy(buf[used_len .. used_len + frag.len], frag);
                    used_len += frag.len;
                }
            }
            const muts = rng.intRangeAtMost(usize, 0, 3);
            var mut_i: usize = 0;
            while (mut_i < muts and used_len > 0) : (mut_i += 1) {
                buf[rng.uintLessThan(usize, used_len)] = switch (rng.uintLessThan(u8, 8)) {
                    0 => '^',
                    1 => ':',
                    2 => '|',
                    3 => '%',
                    4 => '=',
                    5 => '/',
                    6 => '{',
                    else => rng.int(u8),
                };
            }
            const slice = buf[0..used_len];
            var sink = DiagnosticSink.init(allocator);
            defer sink.deinit();
            _ = try corex.parseSource(
                slice,
                FileId.fromInt(@intCast(5500 + (iter_i & 0x7F))),
                &tok_buf,
                &cst_arena,
                &ast_arena,
                &sink,
                &interner,
            );
            try std.testing.expectEqual(@as(usize, 0), cst_arena.parse_stack.items.len);
            const roundtrip = try cst_arena.reconstructSource(allocator, slice, &tok_buf);
            defer allocator.free(roundtrip);
            try std.testing.expectEqualSlices(u8, slice, roundtrip);
        }

        const legacy_upgrade_frags = [_][]const u8{
            "use cx.io.{self, Reader};\n",
            "mod retired_hub;\n",
            "@cfg(not (target.os == \"wasi\"))\npub fn legacy_fn(num: i32) -> i32 = num |> bump();\n",
            "pub fn legacy_flow(rows: &mut #soa [Pt], opt_in: i32?) -> i32 {\n" ++
                "    defer { clean(); }\n" ++
                "    let .Some(var cur) = opt_in else { return 0; };\n" ++
                "    lbl: for b_val in [1_u8, 2_u8] { cur = cur +| (b_val as i32); break :lbl; }\n" ++
                "    return match opt_in { whole @ .Some(v_in) if v_in > 0 => cur, _ => 0 };\n}\n",
        };
        var upg_i: usize = 0;
        while (upg_i < 32) : (upg_i += 1) {
            var u_len: usize = 0;
            const f_cnt = rng.intRangeAtMost(usize, 1, 4);
            var k: usize = 0;
            while (k < f_cnt) : (k += 1) {
                const l_frag = legacy_upgrade_frags[rng.uintLessThan(usize, legacy_upgrade_frags.len)];
                if (u_len + l_frag.len <= buf.len) {
                    @memcpy(buf[u_len .. u_len + l_frag.len], l_frag);
                    u_len += l_frag.len;
                }
            }
            var upg_p1 = try corex.upgrade_engine.upgradeSource(
                allocator,
                buf[0..u_len],
                FileId.fromInt(@intCast(5700 + upg_i)),
                .{},
            );
            defer upg_p1.deinit(allocator);
            var upg_p2 = try corex.upgrade_engine.upgradeSource(
                allocator,
                upg_p1.upgraded_source,
                FileId.fromInt(@intCast(5800 + upg_i)),
                .{},
            );
            defer upg_p2.deinit(allocator);
            try std.testing.expect(!upg_p2.is_changed);
            try std.testing.expectEqualStrings(upg_p1.upgraded_source, upg_p2.upgraded_source);
        }
    }
}

test "test_phase114a_post_audit_ir_bug01_slice_subcaptures_and_subslices_nll_exclusivity_e0305" {
    const allocator = std.testing.allocator;

    const negative_slice_cases = [_]struct {
        label: []const u8,
        source: []const u8,
    }{
        .{
            .label = "simultaneous &head and ..&mut mid in slice pattern",
            .source =
            \\pub fn bad_simul_head_and_mut_mid(items: &mut [i32]): i32 => match items {
            \\    [&head_ref, ..&mut mid_rw] => {
            \\        if mid_rw.len() > 0_usize {
            \\            mid_rw[0_usize] = head_ref.*;
            \\        }
            \\        head_ref.*
            \\    },
            \\    _ => 0_i32,
            \\};
            ,
        },
        .{
            .label = "simultaneous &_head and ..&mut mid with unused head ref",
            .source =
            \\pub fn bad_unused_head_and_mut_mid(items: &mut [i32]): i32 => match items {
            \\    [&_head_ref, ..&mut mid_rw] => {
            \\        if mid_rw.len() > 0_usize {
            \\            mid_rw[0_usize] = 7_i32;
            \\        }
            \\        1_i32
            \\    },
            \\    _ => 0_i32,
            \\};
            ,
        },
        .{
            .label = "mutating s[0] while shared subslice s[1..3] is live",
            .source =
            \\pub fn bad_mutate_while_subslice_live(items: &mut [i32]): i32 {
            \\    let mid_ro: &[i32] = items[1_usize..3_usize];
            \\    items[0_usize] = 99_i32;
            \\    return mid_ro[0_usize];
            \\}
            ,
        },
        .{
            .label = "mutating s[0] while pattern element borrow &head is live",
            .source =
            \\pub fn bad_mutate_while_head_live(items: &mut [i32]): i32 {
            \\    if items is [&head_ref, ..] {
            \\        items[0_usize] = 99_i32;
            \\        return head_ref.*;
            \\    }
            \\    return 0_i32;
            \\}
            ,
        },
        .{
            .label = "passing (s, mid) as two &mut [i32] arguments simultaneously",
            .source =
            \\fn touch_two_mut(left_sl: &mut [i32], right_sl: &mut [i32]): i32 {
            \\    if left_sl.len() > 0_usize and right_sl.len() > 0_usize {
            \\        left_sl[0_usize] += right_sl[0_usize];
            \\    }
            \\    return 1_i32;
            \\}
            \\pub fn bad_pass_slice_and_subslice(items: &mut [i32]): i32 {
            \\    let mid_rw: &mut [i32] = items[1_usize..3_usize];
            \\    return touch_two_mut(items, mid_rw);
            \\}
            ,
        },
    };

    for (negative_slice_cases, 0..) |neg_case, idx| {
        var neg_bundle = try corex.lowerAndVerifySourceMirSast(
            allocator,
            FileId.fromInt(@intCast(6100 + idx)),
            neg_case.source,
            corex.TargetLayout.NATIVE_64,
            .{},
        );
        defer neg_bundle.deinit();
        if (!hasDiagnosticCode(&neg_bundle.diagnostics, .e0305_exclusivity_violation)) {
            std.debug.print("IR-BUG-01 case `{s}` missed E0305\n", .{neg_case.label});
        }
        try std.testing.expect(hasDiagnosticCode(&neg_bundle.diagnostics, .e0305_exclusivity_violation));
    }

    // Positive NLL cases: sequential borrows, disjoint match arms, scalar copy + ..&mut, shared borrows, & in-place advance:
    const positive_slice_src =
        \\fn step_one_mut(target_sl: &mut [i32]) {
        \\    if target_sl.len() > 0_usize {
        \\        target_sl[0_usize] += 1_i32;
        \\    }
        \\}
        \\pub fn valid_slice_nll_flows(items: &mut [i32], ro_items: &[i32]): i32 {
        \\    if items.len() >= 4_usize {
        \\        {
        \\            let mid_first: &mut [i32] = items[1_usize..3_usize];
        \\            mid_first[0_usize] += 5_i32;
        \\        }
        \\        items[0_usize] = 10_i32;
        \\        let mid_second: &mut [i32] = items[0_usize..2_usize];
        \\        mid_second[1_usize] += 2_i32;
        \\    }
        \\    match items {
        \\        [&mut head_rw, 0_i32, ..] => {
        \\            head_rw.* += 3_i32;
        \\        },
        \\        [head_copy, ..&mut mid_rw, tail_copy] => {
        \\            if mid_rw.len() > 0_usize {
        \\                mid_rw[0_usize] += head_copy + tail_copy;
        \\            }
        \\        },
        \\        _ => {},
        \\    }
        \\    var filled = 0_usize;
        \\    let target_len = items.len();
        \\    while filled < target_len {
        \\        step_one_mut(items[filled..target_len]);
        \\        filled +%= 1_usize;
        \\    }
        \\    var cursor: &mut [i32] = items;
        \\    if cursor.len() > 1_usize {
        \\        cursor = cursor[1_usize..cursor.len()];
        \\        step_one_mut(cursor);
        \\    }
        \\    return match ro_items {
        \\        [&first_ro, ..&mid_ro, &last_ro] => first_ro.* + last_ro.* + (mid_ro.len() as% i32),
        \\        _ => 0_i32,
        \\    };
        \\}
    ;
    var pos_bundle = try corex.lowerAndVerifySourceMirSast(
        allocator,
        FileId.fromInt(6120),
        positive_slice_src,
        corex.TargetLayout.NATIVE_64,
        .{},
    );
    defer pos_bundle.deinit();
    if (pos_bundle.diagnostics.hasErrors()) {
        for (pos_bundle.diagnostics.asSlice()) |diag_item| {
            std.debug.print("[IR-BUG-01 pos] {s}: {s}\n", .{ diag_item.code.asCodeStr(), diag_item.message });
        }
    }
    try std.testing.expect(!pos_bundle.diagnostics.hasErrors());
}

test "test_phase114a_post_audit_ir_bug02_03_04_06_linear_drops_soa_own_multi_impl_and_fsm_break" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Paired negative checks for `[IR-BUG-03]` (`for _ in own linear_arr` -> `E0304`)
    // and `[FE-BUG-1]` / `[IR-BUG-06]` (unlabeled `break` in `^fsm match` -> `E0456`, bare/value mismatch -> `E0401`):
    {
        const bad_linear_wild_for_src =
            \\@linear
            \\pub struct LinPermit {
            \\    pub code: i32,
            \\}
            \\pub fn leak_linear_wildcard(permits: own [LinPermit; 2]) {
            \\    for _ in own permits {}
            \\}
        ;
        var lin_bundle = try corex.lowerAndVerifySourceMirSast(
            allocator,
            FileId.fromInt(6130),
            bad_linear_wild_for_src,
            corex.TargetLayout.NATIVE_64,
            .{},
        );
        defer lin_bundle.deinit();
        try std.testing.expect(hasDiagnosticCode(&lin_bundle.diagnostics, .e0304_resource_or_memory_leak));

        var fsm_db = try CompilerDb.init(allocator);
        defer fsm_db.deinit();
        const fid_unlabeled = FileId.fromInt(6131);
        try fsm_db.setFilePackageId(fid_unlabeled, .root);
        try fsm_db.setFilePath(fid_unlabeled, "d:/p114a_fsm_neg/src/unlabeled.cx");
        _ = try fsm_db.setInput(
            fid_unlabeled,
            \\pub fn bad_unlabeled_fsm_break(seed: i32): i32 => ^fsm match seed {
            \\    0_i32 => break 9_i32,
            \\    other => other,
            \\};
            ,
            .low,
        );
        const unlabeled_sink = try fsm_db.projectFileDiagnostics(fid_unlabeled);
        try std.testing.expect(hasDiagnosticCode(unlabeled_sink, .e0456_invalid_control_label_target));

        const fid_mismatch = FileId.fromInt(6132);
        try fsm_db.setFilePackageId(fid_mismatch, .root);
        try fsm_db.setFilePath(fid_mismatch, "d:/p114a_fsm_neg/src/mismatch.cx");
        _ = try fsm_db.setInput(
            fid_mismatch,
            \\pub fn bad_bare_fsm_break_in_valued_match(seed: i32): i32 => ^fsm match seed {
            \\    0_i32 => break ^fsm,
            \\    other => other,
            \\};
            ,
            .low,
        );
        const mismatch_sink = try fsm_db.projectFileDiagnostics(fid_mismatch);
        try std.testing.expect(hasDiagnosticCode(mismatch_sink, .e0401_type_mismatch));
    }

    // [2] Positive 4-tier execution + `@drop_trace` + zero-leak heap telemetry across
    // `[IR-BUG-02]`, `[IR-BUG-03]` (3a & 3b), `[IR-BUG-04]`, and `[FE-BUG-1]` / `[IR-BUG-06]`:
    const scratch_dir = try createScratchWorkspace(allocator, io, "post_audit_ir_all");
    defer removeScratchWorkspace(allocator, io, scratch_dir);
    const pkg_dir = try std.fmt.allocPrint(allocator, "{s}/ws", .{scratch_dir});
    defer allocator.free(pkg_dir);

    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "corex.toml",
        "[package]\nname = \"p114a-post-audit-ir\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );

    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "src/types.cx",
        \\use cx/str.String;
        \\
        \\pub trait Drop {
        \\    fn drop(&mut self);
        \\}
        \\
        \\pub struct Crumb {
        \\    pub tag_id: i64,
        \\}
        \\
        \\impl Drop for Crumb {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.tag_id);
        \\    }
        \\}
        \\
        \\@linear
        \\pub struct LinToken {
        \\    pub val: i32,
        \\}
        \\
        \\pub fn consume_token(tok: own LinToken): i32 {
        \\    let LinToken { val } = own tok;
        \\    return val;
        \\}
        \\
        \\pub struct NestedMeta {
        \\    pub code: i32,
        \\    pub crumb: Crumb,
        \\    pub note: String,
        \\}
        \\
        \\@linear
        \\pub struct LinEnvelope {
        \\    pub tok: LinToken,
        \\    pub meta: NestedMeta,
        \\    pub pair_extra: (i32, Crumb),
        \\}
        \\
        \\@linear
        \\pub struct LinSlot {
        \\    pub tok: LinToken,
        \\    pub dropped: Crumb,
        \\}
        \\
        \\@linear
        \\pub enum LinPacket {
        \\    Alpha(LinToken, Crumb),
        \\    Bravo(LinToken, Crumb),
        \\}
        \\
        \\pub struct SoaOwnedRow {
        \\    pub code: i32,
        \\    pub text: String,
        \\}
        \\
        \\@derive(Copy, Equatable)
        \\pub struct Vec2i {
        \\    pub dx: i32,
        \\    pub dy: i32,
        \\}
        \\
        \\impl Vec2i {
        \\    pub fn add(self, rhs: Vec2i): Vec2i => Vec2i {
        \\        dx: self.dx + rhs.dx,
        \\        dy: self.dy + rhs.dy,
        \\    };
        \\}
        \\
        \\pub struct BuildSum {
        \\    pub total: i32,
        \\}
        \\
        \\@builder_item
        \\pub fn push_amt(acc: &mut BuildSum, delta: i32) {
        \\    acc.total += delta;
        \\}
        \\
        \\pub fn eval_builder(body: @builder |&mut BuildSum|): i32 {
        \\    var acc = BuildSum { total: 0_i32 };
        \\    body(&mut acc);
        \\    return acc.total;
        \\}
        \\
        \\pub fn generic_echo[T: Copy](item: T): T => item;
        \\
        \\@derive(Copy, Equatable)
        \\pub struct TargetAlpha {
        \\    pub base: i32,
        \\}
        \\
        \\@derive(Copy, Equatable)
        \\pub struct TargetBravo {
        \\    pub base: i32,
        \\}
        \\
        \\pub trait MultiEval {
        \\    fn compute_rich_score(self, bonus: i32): i32;
        \\}
        \\
        \\impl TargetAlpha | TargetBravo {
        \\    pub fn inherent_rich(self): i32 {
        \\        let echoed = generic_echo(self.base);
        \\        let shifted = Vec2i { dx: echoed, dy: 1_i32 }.add(Vec2i { dx: 2_i32, dy: 3_i32 });
        \\        let built = eval_builder() {
        \\            push_amt(shifted.dx);
        \\            push_amt(shifted.dy);
        \\        };
        \\        let rendered = f"score={built}";
        \\        return built + (rendered.as_str().len() as% i32);
        \\    }
        \\}
        \\
        \\impl MultiEval for TargetAlpha | TargetBravo {
        \\    pub fn compute_rich_score(self, bonus: i32): i32 {
        \\        let echoed = generic_echo(bonus);
        \\        let combined = Vec2i { dx: self.base, dy: echoed }.add(Vec2i { dx: 1_i32, dy: 2_i32 });
        \\        return combined.dx + combined.dy;
        \\    }
        \\}
        \\
        \\@derive(Copy, Equatable)
        \\pub enum FsmPhase {
        \\    Step(i32),
        \\    Done(i32),
        \\}
        ++ "\n",
    );

    try writeWorkspaceFile(
        allocator,
        io,
        pkg_dir,
        "src/main.cx",
        \\use ./types.{
        \\    Crumb,
        \\    FsmPhase,
        \\    LinEnvelope,
        \\    LinPacket,
        \\    LinSlot,
        \\    LinToken,
        \\    MultiEval,
        \\    NestedMeta,
        \\    SoaOwnedRow,
        \\    TargetAlpha,
        \\    TargetBravo,
        \\    consume_token,
        \\};
        \\use cx/col.Vec;
        \\use cx/mem.{disable_alloc_telemetry, enable_alloc_telemetry, snapshot_alloc_telemetry};
        \\use cx/str.String;
        \\
        \\fn unpack_or_packet(pkt: own LinPacket): i32 => match own pkt {
        \\    .Alpha(tok, _) | .Bravo(tok, _) => consume_token(own tok),
        \\};
        \\
        \\fn run_linear_unpacks_and_fsm(): i32 {
        \\    let (tup_tok, _) = (LinToken { val: 2_i32 }, Crumb { tag_id: 801_i64 });
        \\    var total = consume_token(own tup_tok);
        \\
        \\    let env = LinEnvelope {
        \\        tok: LinToken { val: 3_i32 },
        \\        meta: NestedMeta {
        \\            code: 4_i32,
        \\            crumb: Crumb { tag_id: 802_i64 },
        \\            note: String.from_str("heap-linear-nested-meta-note-drop-check-0001"),
        \\        },
        \\        pair_extra: (5_i32, Crumb { tag_id: 803_i64 }),
        \\    };
        \\    let LinEnvelope {
        \\        tok: env_tok,
        \\        meta: NestedMeta { code: meta_code, .. },
        \\        pair_extra: (pair_num, _),
        \\    } = own env;
        \\    total += consume_token(own env_tok) + meta_code + pair_num;
        \\
        \\    let slot_arr = [
        \\        LinSlot { tok: LinToken { val: 6_i32 }, dropped: Crumb { tag_id: 804_i64 } },
        \\        LinSlot { tok: LinToken { val: 7_i32 }, dropped: Crumb { tag_id: 805_i64 } },
        \\    ];
        \\    let [LinSlot { tok: s0, .. }, LinSlot { tok: s1, .. }] = own slot_arr;
        \\    total += consume_token(own s0) + consume_token(own s1);
        \\
        \\    total += unpack_or_packet(own .Alpha(LinToken { val: 8_i32 }, Crumb { tag_id: 806_i64 }));
        \\    total += unpack_or_packet(own .Bravo(LinToken { val: 9_i32 }, Crumb { tag_id: 807_i64 }));
        \\
        \\    // `[IR-BUG-03]` 3a: wildcard `for _ in own` over `Vec[String]` and `[String; N]`:
        \\    var wild_vec = Vec[String].with_capacity(2_usize);
        \\    wild_vec.push(own String.from_str("heap-wildcard-for-own-vec-element-alpha-0001"));
        \\    wild_vec.push(own String.from_str("heap-wildcard-for-own-vec-element-bravo-0002"));
        \\    for _ in own wild_vec {}
        \\
        \\    let wild_arr = [
        \\        String.from_str("heap-wildcard-for-own-arr-element-alpha-0001"),
        \\        String.from_str("heap-wildcard-for-own-arr-element-bravo-0002"),
        \\    ];
        \\    for _ in own wild_arr {}
        \\
        \\    // `[IR-BUG-03]` 3b: `for row in own` over `@soa [SoaOwnedRow; N]` and `@soa Vec[SoaOwnedRow]`:
        \\    var soa_arr_full: @soa [SoaOwnedRow; 2] = @default_init[@soa [SoaOwnedRow; 2]]();
        \\    soa_arr_full[0_usize] = SoaOwnedRow {
        \\        code: 1_i32,
        \\        text: String.from_str("heap-soa-arr-full-planar-string-0001"),
        \\    };
        \\    soa_arr_full[1_usize] = SoaOwnedRow {
        \\        code: 2_i32,
        \\        text: String.from_str("heap-soa-arr-full-planar-string-0002"),
        \\    };
        \\    for row_item in own soa_arr_full {
        \\        total += row_item.code + (row_item.text.as_str().len() as% i32) - 36_i32;
        \\    }
        \\
        \\    var soa_arr_break: @soa [SoaOwnedRow; 3] = @default_init[@soa [SoaOwnedRow; 3]]();
        \\    soa_arr_break[0_usize] = SoaOwnedRow {
        \\        code: 1_i32,
        \\        text: String.from_str("heap-soa-arr-break-planar-string-001"),
        \\    };
        \\    soa_arr_break[1_usize] = SoaOwnedRow {
        \\        code: 2_i32,
        \\        text: String.from_str("heap-soa-arr-break-planar-string-002"),
        \\    };
        \\    soa_arr_break[2_usize] = SoaOwnedRow {
        \\        code: 3_i32,
        \\        text: String.from_str("heap-soa-arr-break-planar-string-003"),
        \\    };
        \\    for row_item, row_idx in own soa_arr_break {
        \\        total += row_item.code;
        \\        if row_idx == 0_usize {
        \\            break;
        \\        }
        \\    }
        \\
        \\    var soa_vec_full: @soa Vec[SoaOwnedRow] = @soa Vec[SoaOwnedRow].with_capacity(3_usize);
        \\    soa_vec_full.push(own SoaOwnedRow {
        \\        code: 3_i32,
        \\        text: String.from_str("heap-soa-vec-full-planar-string-0001"),
        \\    });
        \\    soa_vec_full.push(own SoaOwnedRow {
        \\        code: 4_i32,
        \\        text: String.from_str("heap-soa-vec-full-planar-string-0002"),
        \\    });
        \\    for row_item in own soa_vec_full {
        \\        total += row_item.code + (row_item.text.as_str().len() as% i32) - 36_i32;
        \\    }
        \\
        \\    var soa_vec_break: @soa Vec[SoaOwnedRow] = @soa Vec[SoaOwnedRow].with_capacity(3_usize);
        \\    soa_vec_break.push(own SoaOwnedRow {
        \\        code: 5_i32,
        \\        text: String.from_str("heap-soa-vec-break-planar-string-001"),
        \\    });
        \\    soa_vec_break.push(own SoaOwnedRow {
        \\        code: 6_i32,
        \\        text: String.from_str("heap-soa-vec-break-planar-string-002"),
        \\    });
        \\    soa_vec_break.push(own SoaOwnedRow {
        \\        code: 7_i32,
        \\        text: String.from_str("heap-soa-vec-break-planar-string-003"),
        \\    });
        \\    for row_item, row_idx in own soa_vec_break {
        \\        total += row_item.code;
        \\        if row_idx == 0_usize {
        \\            break;
        \\        }
        \\    }
        \\
        \\    var soa_vec_wild: @soa Vec[SoaOwnedRow] = @soa Vec[SoaOwnedRow].with_capacity(2_usize);
        \\    soa_vec_wild.push(own SoaOwnedRow {
        \\        code: 1_i32,
        \\        text: String.from_str("heap-soa-vec-wild-planar-string-0001"),
        \\    });
        \\    soa_vec_wild.push(own SoaOwnedRow {
        \\        code: 2_i32,
        \\        text: String.from_str("heap-soa-vec-wild-planar-string-0002"),
        \\    });
        \\    for _ in own soa_vec_wild {}
        \\
        \\    // `[IR-BUG-04]`: Both `T1` (`TargetAlpha`, `ord == 0`) and `T2` (`TargetBravo`, `ord == 1`)
        \\    // must preserve generic `call_type_args`, operator `+`, `@builder`, and `FmtArgs`:
        \\    let alpha_val = TargetAlpha { base: 4_i32 };
        \\    let bravo_val = TargetBravo { base: 5_i32 };
        \\    total += alpha_val.inherent_rich() + bravo_val.inherent_rich();
        \\    total += alpha_val.compute_rich_score(2_i32) + bravo_val.compute_rich_score(3_i32);
        \\
        \\    // `[FE-BUG-1]` / `[IR-BUG-06]`: `break ^fsm val` and bare `break ^unit_fsm` inside outer loop:
        \\    var outer_iters = 0_i32;
        \\    for step_seed in [1_i32, 2_i32] {
        \\        outer_iters += 1_i32;
        \\        let fsm_out: i32 = ^fsm match FsmPhase.Step(step_seed) {
        \\            .Step(cur) => {
        \\                let arm_crumb = Crumb { tag_id: 890_i64 + (step_seed as i64) };
        \\                _ = &arm_crumb;
        \\                if cur >= 3_i32 {
        \\                    defer @drop_trace(880_i64 + (step_seed as i64));
        \\                    break ^fsm cur * 2_i32;
        \\                }
        \\                continue ^fsm .Step(cur + 2_i32);
        \\            },
        \\            .Done(fin) => fin,
        \\        };
        \\        total += fsm_out;
        \\        ^unit_fsm match step_seed {
        \\            1_i32 => break ^unit_fsm,
        \\            _ => {},
        \\        }
        \\    }
        \\    if outer_iters != 2_i32 {
        \\        return -91_i32;
        \\    }
        \\    return total;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    enable_alloc_telemetry();
        \\    let computed = run_linear_unpacks_and_fsm();
        \\    let stats = snapshot_alloc_telemetry();
        \\    disable_alloc_telemetry();
        \\    if stats.live_system_blocks != 0_u64 or stats.live_arena_slabs != 0_u64 or stats.live_bytes != 0_u64 {
        \\        return 71_i32;
        \\    }
        \\    if computed != 131_i32 {
        \\        return 72_i32;
        \\    }
        \\    return 0_i32;
        \\}
        ++ "\n",
    );

    const toml_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{pkg_dir});
    defer allocator.free(toml_path);

    var chk_res = try runCliInProcess(
        allocator,
        io,
        null,
        &.{ "--color=never", "check", "--sast-strict", "--deny-warnings", "--manifest-path", toml_path },
    );
    defer chk_res.deinit(allocator);
    if (chk_res.exit_code != 0) {
        std.debug.print("post_audit_ir check stderr:\n{s}\n", .{chk_res.stderr});
    }
    try std.testing.expectEqual(@as(u8, 0), chk_res.exit_code);

    var diff_res = try runCliInProcess(
        allocator,
        io,
        null,
        &.{ "--color=never", "run", "--diff-backends", "--manifest-path", toml_path },
    );
    defer diff_res.deinit(allocator);
    if (diff_res.exit_code != 0) {
        std.debug.print("post_audit_ir diff-backends stderr:\n{s}\n", .{diff_res.stderr});
    }
    try std.testing.expectEqual(@as(u8, 0), diff_res.exit_code);
}

test "test_phase114a_post_audit_fe_bug02_to_09_frontend_vfs_pkg_and_cfg_regressions" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `[FE-BUG-2]`: Cross-file `OpenGrp`, 2-hop `OuterOpen`, and parenthesized `impl (i32 | Copy)` emit `E0442`:
    {
        var grp_db = try CompilerDb.init(allocator);
        defer grp_db.deinit();
        var grp_vfs = VfsSourceMap.init(allocator, &grp_db.interner);
        defer grp_vfs.deinit(io);
        try grp_db.setPackageSourceRoot(.root, "D:/p114a_fe2/src");

        const groups_src =
            \\pub type CrossOpenGrp = i32 | Copy;
            \\pub type InnerOpenGrp = u16 | Equatable;
            \\pub type ClosedIntPair = i32 | i64;
        ++ "\n";
        const bad_impl_src =
            \\use ./groups.{CrossOpenGrp, InnerOpenGrp};
            \\
            \\pub type OuterTwoHopOpen = InnerOpenGrp | u32;
            \\
            \\impl CrossOpenGrp {
            \\    pub fn tag_cross(self): i32 => 1_i32;
            \\}
            \\
            \\impl OuterTwoHopOpen {
            \\    pub fn tag_hop(self): i32 => 2_i32;
            \\}
            \\
            \\impl (i32 | Copy) {
            \\    pub fn tag_paren(self): i32 => 3_i32;
            \\}
        ++ "\n";
        const good_impl_src =
            \\use ./groups.ClosedIntPair;
            \\
            \\impl ClosedIntPair {
            \\    pub fn is_non_neg(self): bool => (self as i64) >= 0_i64;
            \\}
        ++ "\n";

        const fid_groups = try grp_vfs.setOverlay("D:/p114a_fe2/src/groups.cx", groups_src, .root);
        const fid_bad = try grp_vfs.setOverlay("D:/p114a_fe2/src/bad_impl.cx", bad_impl_src, .root);
        const fid_good = try grp_vfs.setOverlay("D:/p114a_fe2/src/good_impl.cx", good_impl_src, .root);
        for ([_]struct { fid: FileId, path: []const u8, src: []const u8 }{
            .{ .fid = fid_groups, .path = "D:/p114a_fe2/src/groups.cx", .src = groups_src },
            .{ .fid = fid_bad, .path = "D:/p114a_fe2/src/bad_impl.cx", .src = bad_impl_src },
            .{ .fid = fid_good, .path = "D:/p114a_fe2/src/good_impl.cx", .src = good_impl_src },
        }) |entry| {
            try grp_db.setFilePackageId(entry.fid, .root);
            try grp_db.setFilePath(entry.fid, entry.path);
            _ = try grp_db.setInput(entry.fid, entry.src, .low);
        }
        try grp_db.discoverAndMountReachableUseGraph(&.{ fid_bad, fid_good }, .{ .vfs_map = &grp_vfs });

        const bad_sink = try grp_db.projectFileDiagnostics(fid_bad);
        var count_e0442: usize = 0;
        for (bad_sink.asSlice()) |diag_item| {
            if (diag_item.code == .e0442_invalid_multi_target_impl) count_e0442 += 1;
        }
        try std.testing.expectEqual(@as(usize, 3), count_e0442);

        const good_sink = try grp_db.projectFileDiagnostics(fid_good);
        try std.testing.expectEqual(@as(u32, 0), good_sink.error_count);
    }

    // [2] `[FE-BUG-3]` & `[FE-BUG-9]`: `TypeRefinementMode` threading through `fn(): T` / `|A|: T` (`E0256` on
    // retired `where` clauses, zero-error inline `[T: Copy]` & `match` guards), and multiline `return\n ^label for …`:
    {
        try expectParseEmitsCode(
            allocator,
            .{
                .label = "FE-BUG-3 retired fn(): T where T: Copy -> E0256",
                .source = "pub fn accept_fn_where[T](maker: fn(): T): T where T: Copy => maker();\n",
                .expected_code = .e0256_retired_bound_or_where_syntax,
            },
            6144,
        );
        try expectParseEmitsCode(
            allocator,
            .{
                .label = "FE-BUG-3 retired |i32|: T where T: Copy -> E0256",
                .source = "pub fn accept_clos_where[T](mapper: |i32|: T, seed: i32): T where T: Copy => mapper(seed);\n",
                .expected_code = .e0256_retired_bound_or_where_syntax,
            },
            6146,
        );

        var fn_db = try CompilerDb.init(allocator);
        defer fn_db.deinit();
        const fid_fn = FileId.fromInt(6145);
        try fn_db.setFilePackageId(fid_fn, .root);
        try fn_db.setFilePath(fid_fn, "d:/p114a_fe3_9/src/lib.cx");
        const fe3_9_src =
            \\pub type CallableRetAlias = fn(): i32;
            \\
            \\pub fn accept_fn_inline[T: Copy](maker: fn(): T): T => maker();
            \\
            \\pub fn accept_clos_inline[T: Copy](mapper: |i32|: T, seed: i32): T => mapper(seed);
            \\
            \\pub fn match_callable_guard(opt_fn: (fn(): i32)?): i32 => match opt_fn {
            \\    .Some(maker) where maker() > 0_i32 => maker(),
            \\    .Some(_) => 0_i32,
            \\    .None => 0_i32,
            \\};
            \\
            \\pub fn multiline_diverging_return_label(opt_in: i32?): i32 {
            \\    let unwrapped = opt_in orelse return
            \\        ^search for cand in [4_i32, 9_i32] {
            \\            if cand > 5_i32 {
            \\                break ^search cand;
            \\            }
            \\        } orelse 0_i32;
            \\    return unwrapped;
            \\}
        ++ "\n";
        _ = try fn_db.setInput(fid_fn, fe3_9_src, .low);
        const fn_sink = try fn_db.projectFileDiagnostics(fid_fn);
        if (fn_sink.error_count != 0) {
            for (fn_sink.asSlice()) |diag_item| {
                std.debug.print("[FE-BUG-3/9] {s}: {s}\n", .{ diag_item.code.asCodeStr(), diag_item.message });
            }
        }
        try std.testing.expectEqual(@as(u32, 0), fn_sink.error_count);
    }

    // [3] `[FE-BUG-4]` & `[FE-BUG-5]`: Deepest `**/internal/**/internal/**` jailing (`E0025`)
    // and mixed Windows drive-letter casing (`D:\` vs `d:/`) across `CompilerDb` & `VfsSourceMap`:
    {
        try std.testing.expectEqualStrings(
            "a/internal/b",
            corex.symbol_resolver.findInternalJailOwnerPrefix("a/internal/b/internal/secret").?,
        );
        try std.testing.expectEqualStrings(
            "internal/sub",
            corex.symbol_resolver.findInternalJailOwnerPrefix("internal/sub/internal/secret").?,
        );
        try std.testing.expectEqualStrings(
            "",
            corex.symbol_resolver.findInternalJailOwnerPrefix("internal/top_only").?,
        );
        try std.testing.expect(corex.symbol_resolver.findInternalJailOwnerPrefix("public/api") == null);

        var jail_db = try CompilerDb.init(allocator);
        defer jail_db.deinit();
        var jail_vfs = VfsSourceMap.init(allocator, &jail_db.interner);
        defer jail_vfs.deinit(io);
        // Mixed uppercase drive + backslashes on `setPackageSourceRoot` vs lowercase `d:/` on `setFilePath`:
        try jail_db.setPackageSourceRoot(.root, "D:\\MixedDriveCase\\src");

        const secret_src = "pub fn hidden_val(): i32 => 55_i32;\n";
        const allowed_src =
            \\use ./internal/secret.hidden_val;
            \\pub fn ok_call(): i32 => hidden_val();
        ++ "\n";
        const jailed_src =
            \\use ./b/internal/secret.hidden_val;
            \\pub fn illegal_outer_internal_call(): i32 => hidden_val();
        ++ "\n";
        const parent_rel_src =
            \\use ../allowed.ok_call;
            \\pub fn via_parent(): i32 => ok_call();
        ++ "\n";

        _ = try jail_vfs.setOverlay("D:/MixedDriveCase/src/a/internal/b/internal/secret.cx", secret_src, .root);
        const fid_allowed = try jail_vfs.setOverlay(
            "D:/MixedDriveCase/src/a/internal/b/allowed.cx",
            allowed_src,
            .root,
        );
        const fid_jailed = try jail_vfs.setOverlay(
            "d:/MixedDriveCase/src/a/internal/outside.cx",
            jailed_src,
            .root,
        );
        const fid_parent = try jail_vfs.setOverlay(
            "D:/MixedDriveCase/src/a/internal/b/sub/caller.cx",
            parent_rel_src,
            .root,
        );

        try jail_db.setFilePackageId(fid_allowed, .root);
        try jail_db.setFilePath(fid_allowed, "d:/MixedDriveCase/src/a/internal/b/allowed.cx");
        _ = try jail_db.setInput(fid_allowed, allowed_src, .low);

        try jail_db.setFilePackageId(fid_jailed, .root);
        try jail_db.setFilePath(fid_jailed, "d:/MixedDriveCase/src/a/internal/outside.cx");
        _ = try jail_db.setInput(fid_jailed, jailed_src, .low);

        try jail_db.setFilePackageId(fid_parent, .root);
        try jail_db.setFilePath(fid_parent, "D:\\MixedDriveCase\\src\\a\\internal\\b\\sub\\caller.cx");
        _ = try jail_db.setInput(fid_parent, parent_rel_src, .low);

        // Note: `secret.cx` is intentionally left unmounted in `jail_db` so `probeAndMountExactModuleFile`
        // exercises normalized drive-letter `startsWith` matching!
        try jail_db.discoverAndMountReachableUseGraph(
            &.{ fid_allowed, fid_jailed, fid_parent },
            .{ .vfs_map = &jail_vfs },
        );

        const allowed_sink = try jail_db.projectFileDiagnostics(fid_allowed);
        try std.testing.expectEqual(@as(u32, 0), allowed_sink.error_count);

        const parent_sink = try jail_db.projectFileDiagnostics(fid_parent);
        try std.testing.expectEqual(@as(u32, 0), parent_sink.error_count);

        const jailed_sink = try jail_db.projectFileDiagnostics(fid_jailed);
        try std.testing.expect(hasDiagnosticCode(jailed_sink, .e0025_private_or_jailed_module_import));
    }

    // [4] `[FE-BUG-6]`: Bare inline `"url@ver"` & non-snake alias emit `E0252`, while `use cx/async;` / `use ./str;` stay valid (`ISS-007`):
    {
        try expectParseEmitsCode(allocator, .{
            .label = "bare inline URL use requires alias or symbol tree",
            .source = "use \"github.com/org/pkg@v1.0.0\";\n",
            .expected_code = .e0252_invalid_use_placement_or_alias,
        }, 6160);
        try expectParseEmitsCode(allocator, .{
            .label = "non-snake module alias after as emits E0252",
            .source = "use ./str as StrMod;\n",
            .expected_code = .e0252_invalid_use_placement_or_alias,
        }, 6162);

        var facade_interner = try StringInterner.init(allocator);
        defer facade_interner.deinit();
        var facade_toks = corex.TokenBuffer.init(allocator);
        defer facade_toks.deinit();
        var facade_cst = corex.LosslessCstArena.init(allocator);
        defer facade_cst.deinit();
        var facade_ast = corex.AstArena.init(allocator);
        defer facade_ast.deinit();
        var facade_sink = DiagnosticSink.init(allocator);
        defer facade_sink.deinit();

        _ = try corex.parseSource(
            "pub use ./async;\nuse cx/async;\nuse ./str;\nuse cx/async as async_rt;\n" ++
                "use cx/str.String;\nuse cx/io & .Reader;\nuse cx/fs as vfs & .{File, FsError};\n",
            FileId.fromInt(6163),
            &facade_toks,
            &facade_cst,
            &facade_ast,
            &facade_sink,
            &facade_interner,
        );
        try std.testing.expectEqual(@as(u32, 0), facade_sink.error_count);
    }

    // [5] `[FE-BUG-7]`: Comment & raw-string-safe `findFileTopCfgDirectiveEndByte` Early Cutoff & active retention:
    {
        var cfg_db = try CompilerDb.init(allocator);
        defer cfg_db.deinit();
        cfg_db.setTargetSpec(corex.TargetSpec.host());

        const fid_inactive = FileId.fromInt(6170);
        try cfg_db.setFilePackageId(fid_inactive, .root);
        try cfg_db.setFilePath(fid_inactive, "d:/p114a_fe7/src/inactive.cx");
        const tricky_inactive_src =
            "/# leading module doc with ); decoy\n" ++
            "// leading line comment with ); decoy\n" ++
            "@cfg(\n" ++
            "    // line comment ); inside @cfg\n" ++
            "    target.os == \"wasi\" and (cfg.feature(\"decoy);feat\") or cfg.feature(r#\"raw ); string\"#))\n" ++
            "    /| doc comment ); inside @cfg\n" ++
            ") // comment between ) and ;\n" ++
            ";\n" ++
            "pub fn never_compiled(): NonExistentType => 0;\n";
        _ = try cfg_db.setInput(fid_inactive, tricky_inactive_src, .low);
        const inactive_sink = try cfg_db.projectFileDiagnostics(fid_inactive);
        try std.testing.expectEqual(@as(u32, 0), inactive_sink.error_count);

        const fid_active = FileId.fromInt(6171);
        try cfg_db.setFilePackageId(fid_active, .root);
        try cfg_db.setFilePath(fid_active, "d:/p114a_fe7/src/active.cx");
        const tricky_active_src =
            "@cfg(\n" ++
            "    // ); comment inside active @cfg\n" ++
            "    target.os != \"wasi\" and not cfg.feature(r#\")\"#)\n" ++
            ") // trivia between ) and ;\n" ++
            ";\n" ++
            "pub fn active_kept(): i32 => 77_i32;\n";
        _ = try cfg_db.setInput(fid_active, tricky_active_src, .low);
        const active_sink = try cfg_db.projectFileDiagnostics(fid_active);
        try std.testing.expectEqual(@as(u32, 0), active_sink.error_count);
    }

    // [6] `[FE-BUG-8]`: `src/root.cx` has module stem `"root"` (not `""`) and is no longer an implicit package root:
    {
        try std.testing.expectEqualStrings("root", corex.symbol_resolver.computeModStemFromRelPath("src/root.cx"));
        try std.testing.expectEqualStrings("mod", corex.symbol_resolver.computeModStemFromRelPath("src/mod.cx"));
        try std.testing.expectEqualStrings("", corex.symbol_resolver.computeModStemFromRelPath("src/lib.cx"));
        try std.testing.expectEqualStrings("", corex.symbol_resolver.computeModStemFromRelPath("src/main.cx"));

        const root_ws = try createScratchWorkspace(allocator, io, "post_audit_no_root_fallback");
        defer removeScratchWorkspace(allocator, io, root_ws);
        try writeWorkspaceFile(
            allocator,
            io,
            root_ws,
            "corex.toml",
            "[package]\nname = \"no-legacy-root\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
        );
        try writeWorkspaceFile(
            allocator,
            io,
            root_ws,
            "src/root.cx",
            "pub fn ordinary_root_submodule(): i32 => 19_i32;\n",
        );

        const manifest_path = try std.fmt.allocPrint(allocator, "{s}/corex.toml", .{root_ws});
        defer allocator.free(manifest_path);
        var check_without_lib = try runCliInProcess(
            allocator,
            io,
            null,
            &.{ "--color=never", "check", "--manifest-path", manifest_path },
        );
        defer check_without_lib.deinit(allocator);
        try std.testing.expect(check_without_lib.exit_code != 0);

        // Adding `src/lib.cx` that imports `use ./root.ordinary_root_submodule;` succeeds as submodule `root`:
        try writeWorkspaceFile(
            allocator,
            io,
            root_ws,
            "src/lib.cx",
            \\use ./root.ordinary_root_submodule;
            \\pub fn exported_entry(): i32 => ordinary_root_submodule();
            ++ "\n",
        );
        var check_sub_root = try runCliInProcess(
            allocator,
            io,
            null,
            &.{ "--color=never", "check", "--sast-strict", "--deny-warnings", "--manifest-path", manifest_path },
        );
        defer check_sub_root.deinit(allocator);
        if (check_sub_root.exit_code != 0) {
            std.debug.print("src/root.cx submodule check stderr:\n{s}\n", .{check_sub_root.stderr});
        }
        try std.testing.expectEqual(@as(u8, 0), check_sub_root.exit_code);
    }
}
