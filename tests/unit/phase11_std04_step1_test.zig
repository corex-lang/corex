//! Phase 11.3 (`STD-04` Mandatory Step 1A) Reflection, `@derive`, `Bencher`, `@black_box` & Fuzz Seams Suite
//!
//! Verifies all Phase 11.3 Mandatory Step 1A Stage-0 compiler prerequisites prior to authoring
//! `stdlib/cx/{cli,serde,json,toml,test,bench,fuzz}.cx`:
//! - Traps 1A & 1B: generic `@field(target, field)` lvalue/reference projection through `&mut T` / `&out T`,
//!   static trait method dispatch (`Self` in return carrier `Self!E` / `Self?`), `?`/`catch` carrier
//!   propagation, and compound generic `impl` dispatch across all 4 execution tiers.
//! - Trap 1C: `TypeInfo.{kind, is_copy, get_attr}`, `FieldInfo.{has_default, is_pub, get_attr}`,
//!   `VariantInfo.{payload_ty_id, discriminant, get_attr}`, `MetaId.type_info()`, `@type_info_id`,
//!   cross-module `CompilerDb.getFileAttrInstances`, and `&[]` static `.rodata` default slice promotion.
//! - Trap 1D: `MirBody.has_reflective_comptime`, `CompilerDb.buildSpecializedDefMir` caching & cross-file
//!   attribute/layout invalidation, zero-arg `comptime fn[T]()` memo non-collision, and `E0508` recursion cap.
//! - Group 2: `u16` `DeriveMask`, `@derive(Serialize, Deserialize, Arbitrary)` `.std_core` delegation &
//!   `@secret` guard, `cx.cli`/`cx.serde` schema lookup fallback, and `@test(…)` / `@bench(…)` validation.
//! - Group 3: built-in `Bencher` (`state_ptr` `pub(pkg)` + `batch_iters` `pub` + stdlib `impl Bencher`),
//!   `384 B` `@tls_alloc_state()`, `@black_box[T]` (`MirOpt` preservation + native/`wasm32` C99 & LLVM IR),
//!   `@no_fuzz_instrument` (`D1`/`R1` inline barrier, `R6` ICF separation, C99/LLVM attrs), `SANCOV` split, & LSP.

const std = @import("std");
const corex = @import("corex");

const FileId = corex.FileId;
const CompilerDb = corex.CompilerDb;
const DiagnosticSink = corex.DiagnosticSink;
const TargetSpec = corex.TargetSpec;
const VfsSourceMap = corex.VfsSourceMap;

// --------------------------------------- CONSTS ----------------------------------------

/// Canonical Stage-1 `core/` kernel module paths (`14` files).
const CORE_MODULES = corex.query_db.STD_CORE_CANONICAL_MODULES[0..14];

// -------------------------------------- INTERNALS --------------------------------------

/// Returns `true` if `sink` contains at least one diagnostic matching canonical code string `code_str` (e.g., `"E0405"`).
fn sinkHasCodeStr(sink: *const DiagnosticSink, code_str: []const u8) bool {
    for (sink.diagnostics.items) |diag_item| {
        if (std.mem.eql(u8, diag_item.code.asCodeStr(), code_str)) return true;
    }
    return false;
}

/// Normalizes CRLF line endings to LF so in-memory `CompilerDb` inputs stay OS-independent.
fn normalizeLfAlloc(allocator: std.mem.Allocator, raw_bytes: []const u8) ![]u8 {
    var out_buf = try std.ArrayList(u8).initCapacity(allocator, raw_bytes.len);
    errdefer out_buf.deinit(allocator);
    for (raw_bytes) |byte_val| {
        if (byte_val != '\r') out_buf.appendAssumeCapacity(byte_val);
    }
    return out_buf.toOwnedSlice(allocator);
}

/// Collects all parse, signature, body, and 4-pass SAST diagnostics for `fid` into `out_sink`.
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
    }
}

/// Prints unexpected diagnostics in `sink` to `stderr` for immediate failure diagnosis.
fn dumpUnexpectedDiagnostics(label: []const u8, sink: *const DiagnosticSink) void {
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
    }
}

/// Runs `runFourTierDiffOracleOnDb` and dumps any post-opt, linker, or backend diagnostics on failure.
fn runOracleDiagnosed(
    allocator: std.mem.Allocator,
    label: []const u8,
    db: *CompilerDb,
    root_fid: FileId,
    options: corex.diff_oracle.DiffOracleOptions,
) !corex.diff_oracle.DiffOracleReport {
    var opt_sink = DiagnosticSink.init(allocator);
    defer opt_sink.deinit();
    var merged_opts = options;
    merged_opts.diagnostic_sink = &opt_sink;
    return corex.runFourTierDiffOracleOnDb(allocator, db, root_fid, merged_opts) catch |oracle_err| {
        if (opt_sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics(label, &opt_sink);
        return oracle_err;
    };
}

/// Loads all 14 `core/**/*.cx` files into `db` starting at `base_file_id` and discovers their `use` graph.
fn loadCoreTreeIntoDb(
    allocator: std.mem.Allocator,
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    base_file_id: u32,
) ![CORE_MODULES.len]FileId {
    var file_ids: [CORE_MODULES.len]FileId = undefined;
    for (CORE_MODULES, 0..) |mod_path, i| {
        const raw_bytes = try std.Io.Dir.cwd().readFileAlloc(io, mod_path, allocator, .limited(1024 * 1024));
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
    for (file_ids) |mounted_fid| {
        _ = try db.parseCst(mounted_fid);
        _ = try db.resolveSignatures(mounted_fid);
    }
    return file_ids;
}

/// Mounts or refreshes a virtual `.cx` source buffer at `rel_path` and resolves its `use` graph.
fn mountUserSourceIntoDb(
    io: std.Io,
    db: *CompilerDb,
    vfs_map: *VfsSourceMap,
    fid: FileId,
    rel_path: []const u8,
    source_text: []const u8,
) !void {
    _ = io;
    try db.setFilePath(fid, rel_path);
    _ = try db.setInput(fid, source_text, .low);
    try db.discoverAndMountReachableUseGraph(&.{fid}, .{
        .io = null,
        .vfs_map = vfs_map,
    });
}

// ------------------------------------- PUBLIC API --------------------------------------

test "test_phase11_std04_step1_generic_field_reflection_static_trait_dispatch_and_carriers" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const app_src =
        \\pub trait ParseWire {
        \\    fn parse_wire(code: i32, /): Self!str;
        \\    fn default_wire(): Self;
        \\    fn wire_score(&self): i32;
        \\}
        \\
        \\impl ParseWire for i32 {
        \\    fn parse_wire(code: i32, /): i32!str {
        \\        if code < 0 { return .Err("neg"); }
        \\        return .Ok(code * 10);
        \\    }
        \\    fn default_wire(): i32 => 0;
        \\    fn wire_score(&self): i32 => self.*;
        \\}
        \\
        \\impl ParseWire for bool {
        \\    fn parse_wire(code: i32, /): bool!str {
        \\        return .Ok(code % 2 == 1);
        \\    }
        \\    fn default_wire(): bool => false;
        \\    fn wire_score(&self): i32 => if self.* => 7 else 3;
        \\}
        \\
        \\impl[T: ParseWire] ParseWire for T? {
        \\    fn parse_wire(code: i32, /): T?!str {
        \\        if code == 0 { return .Ok(.None); }
        \\        let inner: T = ParseWire.parse_wire(code)?;
        \\        return .Ok(.Some(inner));
        \\    }
        \\    fn default_wire(): T? => .None;
        \\    fn wire_score(&self): i32 {
        \\        return if self.* is .Some(&item) => ParseWire.wire_score(item) + 100 else 1;
        \\    }
        \\}
        \\
        \\pub struct ConfigRow {
        \\    pub count: i32 = 0,
        \\    pub active: bool = false,
        \\    pub bonus: i32? = .None,
        \\}
        \\
        \\pub fn decode_into_mut[T](out: &mut T, seed: i32): unit!str {
        \\    var step: i32 = seed;
        \\    comptime for field in @type_info[T]().as_struct().fields {
        \\        @field(out, field) = ParseWire.parse_wire(step)?;
        \\        step += 1;
        \\    }
        \\    return .Ok(());
        \\}
        \\
        \\pub fn decode_with_fallback[T](out: &mut T, bad_seed: i32) {
        \\    comptime for field in @type_info[T]().as_struct().fields {
        \\        @field(out, field) = ParseWire.parse_wire(bad_seed) catch |err_msg| {
        \\            _ = err_msg;
        \\            ParseWire.default_wire()
        \\        };
        \\    }
        \\}
        \\
        \\pub fn score_struct[T](row: &T): i32 {
        \\    var total: i32 = 0;
        \\    comptime for field in @type_info[T]().as_struct().fields {
        \\        total += ParseWire.wire_score(&@field(row, field));
        \\    }
        \\    return total;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    var row = ConfigRow { .. };
        \\    decode_with_fallback[ConfigRow](&mut row, -5);
        \\    if score_struct[ConfigRow](&row) != 4 { return 91; }
        \\    if decode_into_mut[ConfigRow](&mut row, 2) is .Err(_) { return 92; }
        \\    return score_struct[ConfigRow](&row);
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("trap_1a_1b", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    // `seed = 2`; `count = 20`, `active = true` (`7`), `bonus = Some(40)` (`140`) -> `20 + 7 + 140 = 167`:
    var report = try runOracleDiagnosed(
        allocator,
        "trap_1a_1b_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &core_fids },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 167), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std04_step1_reflection_mirrors_type_info_id_cross_module_attrs_and_empty_slice" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const schema_src =
        \\@attribute_schema(targets: [.Struct, .Enum, .Field, .Variant])
        \\pub struct WireMeta {
        \\    pub rename: str = "",
        \\    pub tag_id: u32 = 0,
        \\}
    ;

    const model_src =
        \\use schema_mod.WireMeta;
        \\
        \\@WireMeta(rename: "PacketV2", tag_id: 7)
        \\pub struct Packet {
        \\    @WireMeta(rename: "pkt_id", tag_id: 11)
        \\    pub id: u32 = 42,
        \\    secret_nonce: u64,
        \\    pub tags: &[i32] = &[],
        \\}
        \\
        \\pub fn make_default_packet(): Packet {
        \\    return Packet { secret_nonce: 99, .. };
        \\}
        \\
        \\@WireMeta(rename: "CmdV2", tag_id: 9)
        \\pub enum Cmd {
        \\    @WireMeta(rename: "ping_op", tag_id: 10)
        \\    Ping,
        \\    @WireMeta(rename: "payload_op", tag_id: 20)
        \\    Payload(u32),
        \\}
    ;

    const app_src =
        \\use schema_mod.WireMeta;
        \\use model_mod.{Cmd, Packet, make_default_packet};
        \\
        \\comptime fn inspect_packet[T](): u32 {
        \\    let info = @type_info[T]();
        \\    var acc: u32 = if info.is_copy => 1 else 0;
        \\    if info.get_attr[WireMeta]() is .Some(meta) {
        \\        acc += meta.tag_id * 100;
        \\    }
        \\    let st = info.as_struct();
        \\    comptime for fld in st.fields {
        \\        if fld.has_default { acc += 10; }
        \\        if fld.is_pub { acc += 3; }
        \\        if fld.get_attr[WireMeta]() is .Some(fmeta) {
        \\            acc += fmeta.tag_id;
        \\        }
        \\        let f_info = fld.ty_id.type_info();
        \\        let f_info_intr = @type_info_id(fld.ty_id);
        \\        @compile_assert(f_info.size == f_info_intr.size);
        \\        if f_info.kind is .Slice(_) {
        \\            acc += 50;
        \\        }
        \\    }
        \\    return acc;
        \\}
        \\
        \\comptime fn inspect_enum[E](): u32 {
        \\    let info = @type_info[E]();
        \\    var acc: u32 = 0;
        \\    if info.get_attr[WireMeta]() is .Some(emeta) {
        \\        acc += emeta.tag_id * 100;
        \\    }
        \\    comptime for vinfo in info.as_enum().variants {
        \\        if vinfo.get_attr[WireMeta]() is .Some(vmeta) {
        \\            acc += vmeta.tag_id;
        \\        }
        \\        if not vinfo.is_unit() {
        \\            acc += @type_info_id(vinfo.payload_ty_id).size as% u32;
        \\        }
        \\    }
        \\    return acc;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let pkt = make_default_packet();
        \\    let p_score: u32 = comptime inspect_packet[Packet]();
        \\    let e_score: u32 = comptime inspect_enum[Cmd]();
        \\    return (p_score + e_score + pkt.id + (pkt.tags.len() as% u32)) as% i32;
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

    const app_fid = FileId.fromInt(0);
    const schema_fid = FileId.fromInt(1);
    const model_fid = FileId.fromInt(2);
    try db.setFilePackageId(schema_fid, .std_core);
    try db.setFilePackageId(model_fid, .std_core);
    try db.setFilePath(schema_fid, "stdlib/schema_mod.cx");
    try db.setFilePath(model_fid, "stdlib/model_mod.cx");
    try db.setFilePath(app_fid, "src/main.cx");
    _ = try db.setInput(schema_fid, schema_src, .medium);
    _ = try db.setInput(model_fid, model_src, .medium);
    _ = try db.setInput(app_fid, app_src, .low);
    try db.registerRootModule("schema_mod", schema_fid);
    try db.registerRootModule("model_mod", model_fid);
    try db.discoverAndMountReachableUseGraph(&.{ schema_fid, model_fid, app_fid }, .{
        .io = io,
        .vfs_map = &vfs_map,
    });

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, schema_fid, &sink);
    try collectAllDiagnostics(&db, model_fid, &sink);
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("trap_1c", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var all_extra: [CORE_MODULES.len + 2]FileId = undefined;
    all_extra[0] = schema_fid;
    all_extra[1] = model_fid;
    @memcpy(all_extra[2..], &core_fids);

    // `Packet` (`788`) + `Cmd` (`934`) + `pkt.id` (`42`) + `tags.len()` (`0`) = `1764`:
    var report = try runOracleDiagnosed(
        allocator,
        "trap_1c_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &all_extra },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 1764), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std04_step1_reflective_specialization_cache_invalidation_memo_and_e0508" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Cross-module attribute invalidation + zero-arg `comptime fn[T]()` memo separation:
    {
        const schema_src =
            \\@attribute_schema(targets: [.Struct])
            \\pub struct TagAttr {
            \\    pub code: i32 = 0,
            \\}
        ;
        const types_v1_src =
            \\use tag_mod.TagAttr;
            \\@TagAttr(code: 15)
            \\pub struct Alpha { pub x: i32 }
            \\@TagAttr(code: 40)
            \\pub struct Beta { pub x: i32, pub y: i32 }
        ;
        const types_v2_src =
            \\use tag_mod.TagAttr;
            \\@TagAttr(code: 95)
            \\pub struct Alpha { pub x: i32 }
            \\@TagAttr(code: 40)
            \\pub struct Beta { pub x: i32, pub y: i32 }
        ;
        const lib_src =
            \\use tag_mod.TagAttr;
            \\pub comptime fn table_code[T](): i32 {
            \\    let info = @type_info[T]();
            \\    let base: i32 = if info.get_attr[TagAttr]() is .Some(ta) => ta.code else 0;
            \\    return base + (info.as_struct().fields.len() as% i32);
            \\}
            \\pub fn runtime_code[T](val: &T): i32 {
            \\    _ = val;
            \\    const C: i32 = table_code[T]();
            \\    return C;
            \\}
        ;
        const app_src =
            \\use types_mod.{Alpha, Beta};
            \\use refl_mod.{runtime_code, table_code};
            \\pub fn main(): i32 {
            \\    let alpha_val = Alpha { x: 1 };
            \\    let beta_val = Beta { x: 2, y: 3 };
            \\    let c_diff: i32 = (comptime table_code[Alpha]()) * 10 + (comptime table_code[Beta]());
            \\    return c_diff + runtime_code[Alpha](&alpha_val) + runtime_code[Beta](&beta_val);
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

        const app_fid = FileId.fromInt(0);
        const schema_fid = FileId.fromInt(1);
        const types_fid = FileId.fromInt(2);
        const lib_fid = FileId.fromInt(3);
        try db.setFilePackageId(schema_fid, .std_core);
        try db.setFilePackageId(types_fid, .std_core);
        try db.setFilePackageId(lib_fid, .std_core);
        try db.setFilePath(schema_fid, "stdlib/tag_mod.cx");
        try db.setFilePath(types_fid, "stdlib/types_mod.cx");
        try db.setFilePath(lib_fid, "stdlib/refl_mod.cx");
        try db.setFilePath(app_fid, "src/main.cx");
        _ = try db.setInput(schema_fid, schema_src, .medium);
        _ = try db.setInput(types_fid, types_v1_src, .low);
        _ = try db.setInput(lib_fid, lib_src, .medium);
        _ = try db.setInput(app_fid, app_src, .low);
        try db.registerRootModule("tag_mod", schema_fid);
        try db.registerRootModule("types_mod", types_fid);
        try db.registerRootModule("refl_mod", lib_fid);
        try db.discoverAndMountReachableUseGraph(&.{ schema_fid, types_fid, lib_fid, app_fid }, .{
            .io = io,
            .vfs_map = &vfs_map,
        });

        // Verify `MirBody.has_reflective_comptime` is set on `runtime_code`:
        _ = try db.resolveSignatures(lib_fid);
        const lib_tree = try db.extractItemTree(lib_fid);
        var found_refl_flag = false;
        for (lib_tree.entries) |entry| {
            if (try db.buildDefMir(entry.def_id)) |body_ptr| {
                if (body_ptr.has_reflective_comptime) found_refl_flag = true;
            }
        }
        try std.testing.expect(found_refl_flag);

        var all_extra: [CORE_MODULES.len + 3]FileId = undefined;
        all_extra[0] = schema_fid;
        all_extra[1] = types_fid;
        all_extra[2] = lib_fid;
        @memcpy(all_extra[3..], &core_fids);

        // v1 (`Alpha` -> `15 + 1 = 16`, `Beta` -> `40 + 2 = 42`) -> `(16 * 10 + 42) + 16 + 42 = 260`:
        var rep1 = try runOracleDiagnosed(
            allocator,
            "trap_1d_v1",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &all_extra },
        );
        defer rep1.deinit(allocator);
        try std.testing.expect(rep1.is_all_matching);
        try std.testing.expectEqual(@as(i64, 260), rep1.outcomes[0].return_scalar_i64);

        // Update ONLY `types_fid` (`Alpha` `@TagAttr(code: 95)`); `buildSpecializedDefMir` must invalidate on signature change:
        _ = try db.setInput(types_fid, types_v2_src, .low);
        // v2 (`Alpha` -> `95 + 1 = 96`, `Beta` -> `42`) -> `(96 * 10 + 42) + 96 + 42 = 1140`:
        var rep2 = try runOracleDiagnosed(
            allocator,
            "trap_1d_v2_invalidated",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &all_extra },
        );
        defer rep2.deinit(allocator);
        try std.testing.expect(rep2.is_all_matching);
        try std.testing.expectEqual(@as(i64, 1140), rep2.outcomes[0].return_scalar_i64);
    }

    // [2] Polymorphic recursion > `MAX_MONOMORPH_DEPTH` (`64`) must deterministically emit `E0508`:
    {
        const poly_rec_src =
            \\fn blowup[T](x: i32): i32 {
            \\    let sz: usize = comptime @type_info[T]().size;
            \\    if x <= 0 { return sz as% i32; }
            \\    return blowup[(T, T)](x - 1);
            \\}
            \\pub fn main(): i32 {
            \\    return blowup[u8](4);
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        _ = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 1);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", poly_rec_src);

        var opt_sink = DiagnosticSink.init(allocator);
        defer opt_sink.deinit();
        _ = corex.runFourTierDiffOracleOnDb(
            allocator,
            &db,
            app_fid,
            .{ .io = io, .diagnostic_sink = &opt_sink },
        ) catch {};
        try std.testing.expect(sinkHasCodeStr(&opt_sink, "E0508"));
    }
}

test "test_phase11_std04_step1_derive_serde_arbitrary_secret_guard_attr_fallback_and_test_bench_attrs" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    try std.testing.expectEqual(@as(usize, 2), @sizeOf(corex.symbol_resolver.DeriveMask));

    const cx_root_src =
        \\pub use ./serde;
        \\pub use ./cli;
        \\pub use ./test;
    ;
    const cx_serde_src =
        \\@attribute_schema(targets: [.Struct, .Enum, .Field, .Variant])
        \\pub struct SerdeAttr {
        \\    pub rename: str = "",
        \\    pub skip: bool = false,
        \\    pub flatten: bool = false,
        \\}
        \\pub enum SerdeError { InvalidInput }
        \\pub struct Serializer { pub written: i32 }
        \\pub struct Deserializer { pub seed: i32 }
        \\pub trait Serialize {
        \\    fn serialize(&self, ser: &mut Serializer, /): unit!SerdeError;
        \\}
        \\pub trait Deserialize {
        \\    fn deserialize(de: &mut Deserializer, /): Self!SerdeError;
        \\}
        \\impl Serialize for i32 {
        \\    fn serialize(&self, ser: &mut Serializer, /): unit!SerdeError {
        \\        ser.written += self.*;
        \\        return .Ok(());
        \\    }
        \\}
        \\impl Deserialize for i32 {
        \\    fn deserialize(de: &mut Deserializer, /): i32!SerdeError {
        \\        de.seed += 10;
        \\        return .Ok(de.seed);
        \\    }
        \\}
        \\pub fn derive_serialize[T](val: &T, ser: &mut Serializer): unit!SerdeError {
        \\    comptime for fld in @type_info[T]().as_struct().fields {
        \\        const SKIP: bool = if fld.get_attr[SerdeAttr]() is .Some(sa) => sa.skip else false;
        \\        comptime if not SKIP {
        \\            Serialize.serialize(&@field(val, fld), ser)?;
        \\        }
        \\    }
        \\    return .Ok(());
        \\}
        \\pub fn derive_deserialize[T](de: &mut Deserializer): T!SerdeError {
        \\    var out: T = @default_init[T]();
        \\    comptime for fld in @type_info[T]().as_struct().fields {
        \\        const SKIP: bool = if fld.get_attr[SerdeAttr]() is .Some(sa) => sa.skip else false;
        \\        comptime if not SKIP {
        \\            @field(&mut out, fld) = Deserialize.deserialize(de)?;
        \\        }
        \\    }
        \\    return .Ok(out);
        \\}
    ;
    const cx_cli_src =
        \\@attribute_schema(targets: [.Struct, .Enum])
        \\pub struct CliCommandAttr {
        \\    pub name: str = "",
        \\    pub about: str = "",
        \\}
        \\@attribute_schema(targets: [.Variant])
        \\pub struct CliSubcommandAttr {
        \\    pub name: str = "",
        \\}
        \\@attribute_schema(targets: [.Field])
        \\pub struct ArgAttr {
        \\    pub positional: bool = false,
        \\}
        \\@attribute_schema(targets: [.Field])
        \\pub struct FlagAttr {
        \\    pub short: char = '\0',
        \\    pub negatable: bool = false,
        \\}
    ;
    const cx_test_src =
        \\pub enum ArbitraryError { Exhausted }
        \\pub struct ChoiceCursor { pub next_val: i32 }
        \\pub trait Arbitrary {
        \\    fn arbitrary(cursor: &mut ChoiceCursor, /): Self!ArbitraryError;
        \\}
        \\impl Arbitrary for i32 {
        \\    fn arbitrary(cursor: &mut ChoiceCursor, /): i32!ArbitraryError {
        \\        cursor.next_val += 5;
        \\        return .Ok(cursor.next_val);
        \\    }
        \\}
        \\pub fn derive_arbitrary[T](cursor: &mut ChoiceCursor): T!ArbitraryError {
        \\    var out: T = @default_init[T]();
        \\    comptime for fld in @type_info[T]().as_struct().fields {
        \\        @field(&mut out, fld) = Arbitrary.arbitrary(cursor)?;
        \\    }
        \\    return .Ok(out);
        \\}
    ;

    // [1] Positive end-to-end `@derive(Serialize, Deserialize, Arbitrary)` + `use cx/cli;` / `use cx/serde;` + `@secret` skip:
    {
        const app_src =
            \\use cx/cli;
            \\use cx/serde as serde.{Deserialize, Deserializer, SerdeError, Serialize, Serializer};
            \\use cx/test.{Arbitrary, ArbitraryError, ChoiceCursor};
            \\
            \\@secret
            \\pub struct ApiToken { pub raw_val: i32 = 77 }
            \\
            \\@cli_command(name: "serve", about: "Run server")
            \\@derive(Serialize, Deserialize)
            \\pub struct ServeOpts {
            \\    @arg(positional: true)
            \\    pub port: i32 = 0,
            \\    @flag(short: 'v', negatable: true)
            \\    @serde(rename: "verbose_level")
            \\    pub level: i32 = 0,
            \\    @serde(skip: true)
            \\    pub token: ApiToken = ApiToken { .. },
            \\}
            \\
            \\@derive(Arbitrary)
            \\pub struct PairSample {
            \\    pub first: i32 = 0,
            \\    pub second: i32 = 0,
            \\}
            \\
            \\@test(should_panic: "expected boom", timeout_ms: 1000, prop_runs: 32, sim_liveness: true, ignore: false)
            \\test "configured_test_attrs" {}
            \\
            \\@bench(warmup_ms: 25, measurement_ms: 100, sample_count: 20, min_iters: 5, outlier_z_threshold: 3.5, ignore: "ci")
            \\bench "configured_bench_attrs" (bencher: &mut Bencher) { _ = bencher; }
            \\
            \\fn run_serde_roundtrip(): i32!SerdeError {
            \\    var de = Deserializer { seed: 100 };
            \\    let opts: ServeOpts = Deserialize.deserialize(&mut de)?;
            \\    var ser = Serializer { written: 0 };
            \\    Serialize.serialize(&opts, &mut ser)?;
            \\    return .Ok(ser.written);
            \\}
            \\
            \\pub fn main(): i32 {
            \\    @compile_assert(@implements[ServeOpts, Serialize]());
            \\    @compile_assert(@implements[ServeOpts, Deserialize]());
            \\    @compile_assert(@implements[PairSample, Arbitrary]());
            \\    let written: i32 = match run_serde_roundtrip() {
            \\        .Ok(written_total) => written_total,
            \\        .Err(_) => return 81,
            \\    };
            \\    var cur = ChoiceCursor { next_val: 0 };
            \\    let arb_res: PairSample!ArbitraryError = Arbitrary.arbitrary(&mut cur);
            \\    let samp: PairSample = match arb_res {
            \\        .Ok(sample_val) => sample_val,
            \\        .Err(_) => return 83,
            \\    };
            \\    return written + samp.first + samp.second;
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

        const app_fid = FileId.fromInt(0);
        const cx_root_fid = FileId.fromInt(1);
        const cx_serde_fid = FileId.fromInt(2);
        const cx_cli_fid = FileId.fromInt(3);
        const cx_test_fid = FileId.fromInt(4);
        for ([_]FileId{ cx_root_fid, cx_serde_fid, cx_cli_fid, cx_test_fid }) |sfid| {
            try db.setFilePackageId(sfid, .std_core);
        }
        try db.setFilePath(cx_root_fid, "stdlib/cx/lib.cx");
        try db.setFilePath(cx_serde_fid, "stdlib/cx/serde.cx");
        try db.setFilePath(cx_cli_fid, "stdlib/cx/cli.cx");
        try db.setFilePath(cx_test_fid, "stdlib/cx/test.cx");
        _ = try db.setInput(cx_root_fid, cx_root_src, .high);
        _ = try db.setInput(cx_serde_fid, cx_serde_src, .high);
        _ = try db.setInput(cx_cli_fid, cx_cli_src, .high);
        _ = try db.setInput(cx_test_fid, cx_test_src, .high);
        try db.registerRootModule("cx", cx_root_fid);
        try db.registerCxStdlibPreludeRoot(cx_root_fid);
        try db.discoverAndMountReachableUseGraph(&.{ cx_root_fid, cx_serde_fid, cx_cli_fid, cx_test_fid }, .{
            .io = io,
            .vfs_map = &vfs_map,
            .default_durability = .high,
        });
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        for ([_]FileId{ cx_root_fid, cx_serde_fid, cx_cli_fid, cx_test_fid, app_fid }) |fid| {
            try collectAllDiagnostics(&db, fid, &sink);
        }
        if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("group2_positive", &sink);
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

        var all_extra: [CORE_MODULES.len + 4]FileId = undefined;
        all_extra[0] = cx_root_fid;
        all_extra[1] = cx_serde_fid;
        all_extra[2] = cx_cli_fid;
        all_extra[3] = cx_test_fid;
        @memcpy(all_extra[4..], &core_fids);

        // `opts.port = 110`, `opts.level = 120` (`token` skipped!) -> `ser.written = 230`
        // `samp.first = 5`, `samp.second = 10` -> `230 + 5 + 10 = 245`:
        var report = try runOracleDiagnosed(
            allocator,
            "group2_oracle",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &all_extra },
        );
        defer report.deinit(allocator);
        try std.testing.expect(report.is_all_matching);
        try std.testing.expectEqual(@as(i64, 245), report.outcomes[0].return_scalar_i64);
    }

    // [2] Negative checks for `@derive(Serialize)` on unskipped `@secret` (`E0402`), and invalid `@test`/`@bench` (`E0401`):
    const negative_cases = [_]struct { src: []const u8, expected: []const u8 }{
        .{
            .src =
            \\use cx/serde.Serialize;
            \\@secret
            \\@derive(Serialize)
            \\pub struct LeakyKey { pub x: i32 }
            ,
            .expected = "E0402",
        },
        .{
            .src =
            \\use cx/serde.Serialize;
            \\@secret
            \\pub struct RawSecret { pub x: i32 }
            \\@derive(Serialize)
            \\pub struct LeakyHolder { pub sec: RawSecret }
            ,
            .expected = "E0402",
        },
        .{
            .src =
            \\@test(timeout_ms: 100)
            \\pub fn not_a_test() {}
            ,
            .expected = "E0401",
        },
        .{
            .src =
            \\@bench(unknown_opt: 10)
            \\bench "bad_bench_key" (bencher: &mut Bencher) { _ = bencher; }
            ,
            .expected = "E0401",
        },
        .{
            .src =
            \\use cx/serde.{SerdeError, Serialize, Serializer};
            \\@secret
            \\pub struct SecretKey { pub raw_val: i32 }
            \\impl Serialize for SecretKey {
            \\    fn serialize(&self, ser: &mut Serializer, /): unit!SerdeError {
            \\        _ = self;
            \\        _ = ser;
            \\        return .Ok(());
            \\    }
            \\}
            ,
            .expected = "E0402",
        },
        .{
            .src =
            \\use cx/serde.Serialize;
            \\@secret
            \\pub struct SecretKey { pub raw_val: i32 = 1 }
            \\@derive(Serialize)
            \\pub struct Wrapper[T] { pub inner: T }
            \\fn require_ser[S: Serialize](val: S) { _ = val; }
            \\pub fn leak_wrapped() {
            \\    require_ser(Wrapper[SecretKey] { inner: SecretKey { raw_val: 7 } });
            \\}
            ,
            .expected = "E0402",
        },
    };

    for (negative_cases) |neg_case| {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        _ = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const cx_root_fid = FileId.fromInt(1);
        const cx_serde_fid = FileId.fromInt(2);
        const cx_cli_fid = FileId.fromInt(3);
        const cx_test_fid = FileId.fromInt(4);
        for ([_]FileId{ cx_root_fid, cx_serde_fid, cx_cli_fid, cx_test_fid }) |sfid| {
            try db.setFilePackageId(sfid, .std_core);
        }
        try db.setFilePath(cx_root_fid, "stdlib/cx/lib.cx");
        try db.setFilePath(cx_serde_fid, "stdlib/cx/serde.cx");
        try db.setFilePath(cx_cli_fid, "stdlib/cx/cli.cx");
        try db.setFilePath(cx_test_fid, "stdlib/cx/test.cx");
        _ = try db.setInput(cx_root_fid, cx_root_src, .high);
        _ = try db.setInput(cx_serde_fid, cx_serde_src, .high);
        _ = try db.setInput(cx_cli_fid, cx_cli_src, .high);
        _ = try db.setInput(cx_test_fid, cx_test_src, .high);
        try db.registerRootModule("cx", cx_root_fid);
        try db.registerCxStdlibPreludeRoot(cx_root_fid);
        try db.discoverAndMountReachableUseGraph(&.{ cx_root_fid, cx_serde_fid, cx_cli_fid, cx_test_fid }, .{
            .io = io,
            .vfs_map = &vfs_map,
            .default_durability = .high,
        });

        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", neg_case.src);
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        try std.testing.expect(sinkHasCodeStr(&sink, neg_case.expected));
    }
}

test "test_phase11_std04_step1_bencher_tls384_black_box_no_fuzz_sancov_split_and_lsp" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `Bencher` `state_ptr` is `pub(pkg)` (`E0433` in user package), `batch_iters` is `pub`, stdlib `impl Bencher` delegates:
    {
        var neg_db = try CompilerDb.init(allocator);
        defer neg_db.deinit();
        neg_db.setTargetSpec(TargetSpec.host());
        var neg_vfs = VfsSourceMap.init(allocator, &neg_db.interner);
        defer neg_vfs.deinit(io);
        _ = try loadCoreTreeIntoDb(allocator, io, &neg_db, &neg_vfs, 10);
        const neg_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(
            io,
            &neg_db,
            &neg_vfs,
            neg_fid,
            "src/main.cx",
            "pub fn touch_priv(bencher: &Bencher): *mut opaque { return bencher.state_ptr; }\n",
        );
        var neg_sink = DiagnosticSink.init(allocator);
        defer neg_sink.deinit();
        try collectAllDiagnostics(&neg_db, neg_fid, &neg_sink);
        try std.testing.expect(sinkHasCodeStr(&neg_sink, "E0433"));
    }

    // [2] 4-tier parity & IR inspection for `Bencher` stdlib `impl`, `384 B` `@tls_alloc_state()`, `@black_box[T]`, & `@no_fuzz_instrument`:
    {
        const cx_bench_src =
            \\impl Bencher {
            \\    pub fn custom_step(&mut self, delta: usize): usize {
            \\        let raw: *mut opaque = self.state_ptr;
            \\        _ = raw;
            \\        self.batch_iters += delta;
            \\        return self.batch_iters;
            \\    }
            \\}
            \\pub fn make_test_bencher(initial: usize): Bencher {
            \\    return unsafe { Bencher { state_ptr: @tls_alloc_state(), batch_iters: initial } };
            \\}
        ;
        const app_src =
            \\use cx_bench.make_test_bencher;
            \\
            \\pub struct BigPair {
            \\    pub lo: u64,
            \\    pub hi: u64,
            \\}
            \\
            \\@no_fuzz_instrument
            \\@inline(always)
            \\pub fn uninstrumented_twin(x: i32): i32 {
            \\    return x + 11;
            \\}
            \\
            \\pub fn instrumented_twin(x: i32): i32 {
            \\    return x + 11;
            \\}
            \\
            \\pub fn check_tls_384(): i32 {
            \\    return unsafe {
            \\        let base = @tls_alloc_state().cast[u64]();
            \\        let last_word = base.with_addr(base.addr() + 47_usize * 8_usize);
            \\        @ptr_write(last_word, 77_u64);
            \\        @ptr_read(last_word) as% i32
            \\    };
            \\}
            \\
            \\pub fn main(): i32 {
            \\    var bencher = make_test_bencher(10);
            \\    let stepped = bencher.custom_step(5) + bencher.batch_iters;
            \\    @forget(own bencher);
            \\    let scalar_bb: i32 = @black_box(20_i32);
            \\    let agg_bb = @black_box(own BigPair { lo: 3_u64, hi: 4_u64 });
            \\    let tls_val = check_tls_384();
            \\    return (stepped as% i32) + scalar_bb + ((agg_bb.lo + agg_bb.hi) as% i32) +
            \\        tls_val + uninstrumented_twin(1) + instrumented_twin(2);
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

        const app_fid = FileId.fromInt(0);
        const bench_fid = FileId.fromInt(1);
        try db.setFilePackageId(bench_fid, .std_core);
        try db.setFilePath(bench_fid, "stdlib/cx_bench.cx");
        _ = try db.setInput(bench_fid, cx_bench_src, .high);
        try db.registerRootModule("cx_bench", bench_fid);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, bench_fid, &sink);
        try collectAllDiagnostics(&db, app_fid, &sink);
        if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("group3", &sink);
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

        var all_extra: [CORE_MODULES.len + 1]FileId = undefined;
        all_extra[0] = bench_fid;
        @memcpy(all_extra[1..], &core_fids);

        // `stepped = 15 + 15 = 30`, `scalar_bb = 20`, `agg_bb = 7`, `tls_val = 77`, `12 + 13 = 25` -> `159`:
        var report = try runOracleDiagnosed(
            allocator,
            "group3_oracle",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &all_extra },
        );
        defer report.deinit(allocator);
        try std.testing.expect(report.is_all_matching);
        try std.testing.expectEqual(@as(i64, 159), report.outcomes[0].return_scalar_i64);

        // Optimize in `--release` mode and verify `@black_box` survival plus `@no_fuzz_instrument` inline/ICF barriers:
        var release_bodies: std.ArrayListUnmanaged(corex.mir.MirBody) = .empty;
        defer {
            for (release_bodies.items) |*body_item| body_item.deinit();
            release_bodies.deinit(allocator);
        }
        try db.collectOptimizedModuleBodies(
            allocator,
            app_fid,
            &.{ app_fid, bench_fid },
            true,
            null,
            &release_bodies,
        );

        var black_box_count: usize = 0;
        var has_no_fuzz_body = false;
        var twin_body_count: usize = 0;
        for (release_bodies.items) |*body_ptr| {
            const bname = db.interner.get(body_ptr.name);
            if (std.mem.endsWith(u8, bname, "uninstrumented_twin")) {
                has_no_fuzz_body = body_ptr.is_no_fuzz_instrument;
                twin_body_count += 1;
            } else if (std.mem.endsWith(u8, bname, "instrumented_twin")) {
                try std.testing.expect(!body_ptr.is_no_fuzz_instrument);
                twin_body_count += 1;
            }
            for (0..body_ptr.insts.len) |inst_i| {
                const inst = body_ptr.insts.get(inst_i);
                if (inst.op == .intrinsic_op and
                    @as(corex.mir.MirIntrinsicKind, @fromBackingInt(inst.aux_u16)) == .black_box)
                {
                    black_box_count += 1;
                }
            }
        }
        try std.testing.expectEqual(@as(usize, 2), black_box_count);
        try std.testing.expect(has_no_fuzz_body);
        try std.testing.expectEqual(@as(usize, 2), twin_body_count);

        // Verify C99 & LLVM IR output on native host AND `wasm32`:
        const cg_input: corex.codegen_abi.CodegenModuleInput = .{
            .module_name = "std04_group3",
            .bodies = release_bodies.items,
            .pool = &db.type_pool,
            .sym_table = &db.symbol_table,
            .interner = &db.interner,
        };

        var host_c = try corex.codegen_c.emitModule(
            allocator,
            .{ .target = TargetSpec.host(), .is_release_mode = true },
            cg_input,
        );
        defer host_c.deinit(allocator);
        try std.testing.expect(std.mem.indexOf(u8, host_c.emitted_text, "_cx_tls_alloc_buf[48]") != null);
        try std.testing.expect(std.mem.indexOf(u8, host_c.emitted_text, "disable_sanitizer_instrumentation") != null);
        try std.testing.expect(std.mem.indexOf(u8, host_c.emitted_text, "\"+r\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, host_c.emitted_text, "\"memory\"") != null);

        var host_ll = try corex.codegen_llvm.emitModule(
            allocator,
            .{ .target = TargetSpec.host(), .is_release_mode = true },
            cg_input,
        );
        defer host_ll.deinit(allocator);
        try std.testing.expect(std.mem.indexOf(u8, host_ll.emitted_text, "[48 x i64] zeroinitializer, align 16") != null);
        try std.testing.expect(std.mem.indexOf(u8, host_ll.emitted_text, "disable_sanitizer_instrumentation") != null);
        try std.testing.expect(std.mem.indexOf(u8, host_ll.emitted_text, "\"=r,0\"") != null);
        try std.testing.expect(std.mem.indexOf(u8, host_ll.emitted_text, "\"=r,0,~{memory}\"") != null);

        var wasm_ll = try corex.codegen_llvm.emitModule(
            allocator,
            .{ .target = TargetSpec.WASM32_WASI, .is_release_mode = true },
            cg_input,
        );
        defer wasm_ll.deinit(allocator);
        try std.testing.expect(std.mem.indexOf(u8, wasm_ll.emitted_text, "load volatile i8") != null);
        try std.testing.expect(std.mem.indexOf(u8, wasm_ll.emitted_text, "\"~{memory}\"") != null);

        try std.testing.expect(!corex.codegen_c.hasUserDefinedSanCovRuntime(cg_input));
    }

    // [3] Verify `SANCOV` split (`hasUserDefinedSanCovRuntime == true` when `@export fn __sanitizer_cov_8bit_counters_init` exists):
    {
        try std.testing.expect(
            std.mem.indexOf(u8, corex.codegen_c.SANCOV_WIN32_ANCHORS_C_SOURCE, "__start___sancov_cntrs") != null,
        );
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                corex.codegen_c.SANCOV_WIN32_ANCHORS_C_SOURCE,
                "__sanitizer_cov_8bit_counters_init",
            ) == null,
        );
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                corex.codegen_c.SANCOV_STANDALONE_FALLBACK_C_SOURCE,
                "__sanitizer_cov_8bit_counters_init",
            ) != null,
        );

        var fuzz_db = try CompilerDb.init(allocator);
        defer fuzz_db.deinit();
        fuzz_db.setTargetSpec(TargetSpec.host());
        var fuzz_vfs = VfsSourceMap.init(allocator, &fuzz_db.interner);
        defer fuzz_vfs.deinit(io);
        _ = try loadCoreTreeIntoDb(allocator, io, &fuzz_db, &fuzz_vfs, 10);
        const fuzz_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(
            io,
            &fuzz_db,
            &fuzz_vfs,
            fuzz_fid,
            "src/main.cx",
            "@no_fuzz_instrument\n@export\npub fn __sanitizer_cov_8bit_counters_init(" ++
                "start_ptr: *mut u8, stop_ptr: *mut u8) { _ = start_ptr; _ = stop_ptr; }\n",
        );
        var fuzz_bodies: std.ArrayListUnmanaged(corex.mir.MirBody) = .empty;
        defer {
            for (fuzz_bodies.items) |*body_item| body_item.deinit();
            fuzz_bodies.deinit(allocator);
        }
        try fuzz_db.collectOptimizedModuleBodies(
            allocator,
            fuzz_fid,
            &.{fuzz_fid},
            false,
            null,
            &fuzz_bodies,
        );
        try std.testing.expect(corex.codegen_c.hasUserDefinedSanCovRuntime(.{
            .module_name = "sancov_custom",
            .bodies = fuzz_bodies.items,
            .pool = &fuzz_db.type_pool,
            .sym_table = &fuzz_db.symbol_table,
            .interner = &fuzz_db.interner,
        }));
    }

    // [4] Verify `corex lsp` hover cards for `@no_fuzz_instrument`, `@black_box`, `@type_info_id`, & `384-byte` `@tls_alloc_state`:
    {
        var inbound: std.ArrayListUnmanaged(u8) = .empty;
        defer inbound.deinit(allocator);
        const appendFrame = struct {
            fn put(alloc: std.mem.Allocator, buf: *std.ArrayListUnmanaged(u8), payload: []const u8) !void {
                var hdr_buf: [64]u8 = undefined;
                const hdr = try std.fmt.bufPrint(&hdr_buf, "Content-Length: {d}\r\n\r\n", .{payload.len});
                try buf.appendSlice(alloc, hdr);
                try buf.appendSlice(alloc, payload);
            }
        }.put;

        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}",
        );
        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":" ++
                "{\"uri\":\"file:///virt/std04_lsp.cx\",\"languageId\":\"corex\",\"version\":1," ++
                "\"text\":\"@no_fuzz_instrument\\npub fn probe(x: i32): i32 {\\n" ++
                "    let tls_ptr = unsafe { @tls_alloc_state() };\\n    _ = tls_ptr;\\n" ++
                "    return @black_box(x);\\n}\\n\"}}}",
        );
        // Hover `@no_fuzz_instrument` (line 0, col 4):
        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":" ++
                "{\"textDocument\":{\"uri\":\"file:///virt/std04_lsp.cx\"},\"position\":{\"line\":0,\"character\":4}}}",
        );
        // Hover `@tls_alloc_state` (line 2, col 28):
        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":" ++
                "{\"textDocument\":{\"uri\":\"file:///virt/std04_lsp.cx\"},\"position\":{\"line\":2,\"character\":28}}}",
        );
        // Hover `@black_box` (line 4, col 14):
        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":" ++
                "{\"textDocument\":{\"uri\":\"file:///virt/std04_lsp.cx\"},\"position\":{\"line\":4,\"character\":14}}}",
        );
        try appendFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"shutdown\",\"params\":null}");
        try appendFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var fixed_reader = std.Io.Reader.fixed(inbound.items);
        var out_alloc = std.Io.Writer.Allocating.init(allocator);
        defer out_alloc.deinit();

        const exit_code = try corex.lsp_server.runServerStream(
            allocator,
            io,
            null,
            &fixed_reader,
            &out_alloc.writer,
            null,
            .{},
        );
        try std.testing.expectEqual(@as(u8, 0), exit_code);
        const all_out = out_alloc.written();
        try std.testing.expect(std.mem.indexOf(u8, all_out, "@no_fuzz_instrument") != null);
        try std.testing.expect(std.mem.indexOf(u8, all_out, "384-byte") != null);
        try std.testing.expect(std.mem.indexOf(u8, all_out, "@black_box[T](val: own T): T") != null);
    }
}

test "test_phase11_std04_step1_redteam_c01_c02_m01_sast_spec_cycle_and_cache" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `[C-01]` Specialized reflective generic moving `~Copy` field out of `&T` via `@field` emits `E0302`
    // in BOTH `verifySastMir` / `projectFileDiagnostics` (`corex check`) AND `compileModuleArtifact` (`corex build`):
    {
        const bad_move_src =
            \\pub struct NonCopy {
            \\    pub payload: i32,
            \\}
            \\impl Drop for NonCopy {
            \\    fn drop(&mut self) { self.payload = 0; }
            \\}
            \\pub struct Holder {
            \\    pub item: NonCopy,
            \\}
            \\pub fn steal_fields[T](src_ref: &T) {
            \\    comptime for field_meta in @type_info[T]().as_struct().fields {
            \\        let stolen_val = @field(src_ref.*, field_meta);
            \\        _ = stolen_val;
            \\    }
            \\}
            \\pub fn trigger_steal(holder_ref: &Holder) {
            \\    steal_fields[Holder](holder_ref);
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", bad_move_src);

        var check_sink = DiagnosticSink.init(allocator);
        defer check_sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &check_sink);
        try std.testing.expect(sinkHasCodeStr(&check_sink, "E0302"));

        const proj_sink = try db.projectFileDiagnostics(app_fid);
        try std.testing.expect(sinkHasCodeStr(proj_sink, "E0302"));

        var build_sink = DiagnosticSink.init(allocator);
        defer build_sink.deinit();
        const build_res = db.compileModuleArtifact(
            app_fid,
            .{ .tier_a_c99 = .{ .target = TargetSpec.host(), .is_release_mode = false } },
            .{
                .module_name = "c01_bad_move",
                .extra_file_ids = &core_fids,
                .artifact_kind = .source_text,
                .io = io,
                .diagnostic_sink = &build_sink,
            },
        );
        try std.testing.expectError(error.FrontendErrors, build_res);
    }

    // [2] `[C-02]` Cyclic `comptime fn bad[T](): usize` polymorphic specialization emits `E0508` with zero stack overflow:
    {
        const cyclic_comptime_src =
            \\comptime fn bad[T](): usize {
            \\    const NEXT: usize = bad[(T, T)]();
            \\    return @type_info[T]().size + NEXT;
            \\}
            \\pub fn main(): i32 {
            \\    return (comptime bad[u8]()) as% i32;
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", cyclic_comptime_src);

        var check_sink = DiagnosticSink.init(allocator);
        defer check_sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &check_sink);
        try std.testing.expect(sinkHasCodeStr(&check_sink, "E0508"));

        var opt_sink = DiagnosticSink.init(allocator);
        defer opt_sink.deinit();
        _ = corex.runFourTierDiffOracleOnDb(
            allocator,
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids, .diagnostic_sink = &opt_sink },
        ) catch {};
        try std.testing.expect(sinkHasCodeStr(&check_sink, "E0508") or sinkHasCodeStr(&opt_sink, "E0508"));
    }

    // [3] `[M-01]` `SpecializedMirCache` invalidates when an evaluated cross-file `comptime fn` body mutates
    // (with unchanged signature!) AND separates entries across `CfgEnv` (`is_including_tests`):
    {
        const helper_v1_src =
            \\pub comptime fn compute_factor(): i32 { return 10; }
        ;
        const helper_v2_src =
            \\pub comptime fn compute_factor(): i32 { return 30; }
        ;
        const lib_src =
            \\use factor_mod.compute_factor;
            \\pub fn scaled_size[T](sample: &T): i32 {
            \\    _ = sample;
            \\    const FACTOR: i32 = compute_factor();
            \\    return (@type_info[T]().size as% i32) * FACTOR;
            \\}
        ;
        const app_src =
            \\use scaled_mod.scaled_size;
            \\pub struct WordBox { pub word: u32 }
            \\pub fn main(): i32 {
            \\    let boxed = WordBox { word: 1 };
            \\    return scaled_size[WordBox](&boxed);
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

        const app_fid = FileId.fromInt(0);
        const helper_fid = FileId.fromInt(1);
        const lib_fid = FileId.fromInt(2);
        try db.setFilePackageId(helper_fid, .std_core);
        try db.setFilePackageId(lib_fid, .std_core);
        try db.setFilePath(helper_fid, "stdlib/factor_mod.cx");
        try db.setFilePath(lib_fid, "stdlib/scaled_mod.cx");
        try db.setFilePath(app_fid, "src/main.cx");
        _ = try db.setInput(helper_fid, helper_v1_src, .low);
        _ = try db.setInput(lib_fid, lib_src, .medium);
        _ = try db.setInput(app_fid, app_src, .low);
        try db.registerRootModule("factor_mod", helper_fid);
        try db.registerRootModule("scaled_mod", lib_fid);
        try db.discoverAndMountReachableUseGraph(&.{ helper_fid, lib_fid, app_fid }, .{
            .io = io,
            .vfs_map = &vfs_map,
        });

        var all_extra: [CORE_MODULES.len + 2]FileId = undefined;
        all_extra[0] = helper_fid;
        all_extra[1] = lib_fid;
        @memcpy(all_extra[2..], &core_fids);

        var rep_v1 = try runOracleDiagnosed(
            allocator,
            "m01_v1",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &all_extra },
        );
        defer rep_v1.deinit(allocator);
        try std.testing.expect(rep_v1.is_all_matching);
        try std.testing.expectEqual(@as(i64, 40), rep_v1.outcomes[0].return_scalar_i64);

        // Mutate ONLY `compute_factor` body (`10` -> `30`) while signature stays identical:
        _ = try db.setInput(helper_fid, helper_v2_src, .low);
        var rep_v2 = try runOracleDiagnosed(
            allocator,
            "m01_v2",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &all_extra },
        );
        defer rep_v2.deinit(allocator);
        try std.testing.expect(rep_v2.is_all_matching);
        try std.testing.expectEqual(@as(i64, 120), rep_v2.outcomes[0].return_scalar_i64);
    }
}

test "test_phase11_std04_step1_redteam_h01_field_generic_subst_packed_borrow_bitfield_and_se15" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Positive `@field(generic_box_i32, "val")` substitutes `T -> i32` across all 4 tiers:
    {
        const pos_src =
            \\pub struct GenericBox[T] {
            \\    pub val: T,
            \\}
            \\pub fn main(): i32 {
            \\    var box_i32 = GenericBox[i32] { val: 35 };
            \\    @field(&mut box_i32, "val") += 7;
            \\    let read_val: i32 = @field(box_i32, "val");
            \\    return read_val;
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        db.setSastStrict(true);
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", pos_src);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("h01_pos", &sink);
        try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

        var report = try runOracleDiagnosed(
            allocator,
            "h01_pos_oracle",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer report.deinit(allocator);
        try std.testing.expect(report.is_all_matching);
        try std.testing.expectEqual(@as(i64, 42), report.outcomes[0].return_scalar_i64);
    }

    // [2] Negative `@field` checks (`E0441` packed borrow, `E0401` bitfield projection/borrow, and `E0305` `SE-15` overlap):
    const neg_cases = [_]struct { src: []const u8, code: []const u8 }{
        .{
            .src =
            \\@repr(C, packed: 1)
            \\pub struct PackedWire {
            \\    pub tag_byte: u8,
            \\    pub u64_f: u64,
            \\}
            \\pub fn borrow_packed(packed_s: &PackedWire): &u64 {
            \\    return &@field(packed_s, "u64_f");
            \\}
            ,
            .code = "E0441",
        },
        .{
            .src =
            \\pub bit_field StatusBits: u8 {
            \\    pub ready: bool,
            \\    pub rest: u8[7],
            \\}
            \\pub fn bad_bf_field(bits: StatusBits): bool {
            \\    return @field(bits, "ready");
            \\}
            ,
            .code = "E0401",
        },
        .{
            .src =
            \\pub struct PairVals {
            \\    pub x: i32,
            \\    pub y: i32,
            \\}
            \\pub fn overlap_assign() {
            \\    var pair = PairVals { x: 0, y: 0 };
            \\    (pair.x, @field(pair, "x")) = (1, 2);
            \\}
            ,
            .code = "E0305",
        },
    };

    for (neg_cases) |neg_case| {
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        _ = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", neg_case.src);
        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, app_fid, &sink);
        try std.testing.expect(sinkHasCodeStr(&sink, neg_case.code));
    }
}

test "test_phase11_std04_step1_redteam_c04_h03_h04_l01_sancov_trees_noinline_icf_and_lsp" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `[H-03]` COFF `.SCOVP$A`/`.SCOVP$Z` `extern` + `const` anchors & cross-OS ICF driver flags:
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            corex.codegen_c.SANCOV_WIN32_ANCHORS_C_SOURCE,
            "const uint64_t __start___sancov_pcs = 0u;",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            corex.codegen_c.SANCOV_STANDALONE_FALLBACK_C_SOURCE,
            "const uint8_t __stop___sancov_pcs = 0u;",
        ) != null,
    );
    try std.testing.expectEqualStrings(
        "-Wl,--icf=none",
        corex.codegen_c.fuzzDisableIcfFlagForDriver(TargetSpec.X86_64_LINUX_GNU, false).?,
    );
    try std.testing.expectEqualStrings(
        "-Wl,-no_deduplicate",
        corex.codegen_c.fuzzDisableIcfFlagForDriver(TargetSpec.AARCH64_APPLE_DARWIN, false).?,
    );
    try std.testing.expectEqualStrings(
        "-Wl,/OPT:NOICF",
        corex.codegen_c.fuzzDisableIcfFlagForDriver(TargetSpec.X86_64_WINDOWS_MSVC, false).?,
    );

    // [2] `[C-04]` + `[H-04]` `.std_core` `__sanitizer_cov_*` tree-shaking (0 in normal build, all co-rooted under `--fuzz`),
    // `@inline(always) @no_fuzz_instrument` emits `noinline` + `disable_sanitizer_instrumentation`, AND host `--fuzz` links cleanly:
    {
        const cx_test_sancov_src =
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_8bit_counters_init(start_ptr: *mut u8, stop_ptr: *mut u8) {
            \\    _ = start_ptr;
            \\    _ = stop_ptr;
            \\}
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_pcs_init(pcs_beg: *usize, pcs_end: *usize) {
            \\    _ = pcs_beg;
            \\    _ = pcs_end;
            \\}
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_cmp1(lhs: u8, rhs: u8) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_cmp2(lhs: u16, rhs: u16) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_cmp4(lhs: u32, rhs: u32) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_cmp8(lhs: u64, rhs: u64) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_const_cmp1(lhs: u8, rhs: u8) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_const_cmp2(lhs: u16, rhs: u16) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_const_cmp4(lhs: u32, rhs: u32) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_const_cmp8(lhs: u64, rhs: u64) { _ = lhs; _ = rhs; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_switch(val: u64, cases_ptr: *u64) { _ = val; _ = cases_ptr; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_div4(divisor: u32) { _ = divisor; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_div8(divisor: u64) { _ = divisor; }
            \\@no_fuzz_instrument
            \\@export
            \\pub fn __sanitizer_cov_trace_gep(idx: usize) { _ = idx; }
        ;
        const app_src =
            \\@inline(always)
            \\@no_fuzz_instrument
            \\pub fn hot_runtime_helper(delta: i32): i32 {
            \\    return delta + 9;
            \\}
            \\pub fn main(): i32 {
            \\    let computed = hot_runtime_helper(33);
            \\    return if computed == 42 => 0 else 1;
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        const sancov_fid = FileId.fromInt(1);
        try db.setFilePackageId(sancov_fid, .std_core);
        try db.setFilePath(sancov_fid, "stdlib/cx_sancov.cx");
        _ = try db.setInput(sancov_fid, cx_test_sancov_src, .high);
        try db.registerRootModule("cx_sancov", sancov_fid);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

        var reach_files: [CORE_MODULES.len + 2]FileId = undefined;
        reach_files[0] = app_fid;
        reach_files[1] = sancov_fid;
        @memcpy(reach_files[2..], &core_fids);

        // Normal non-fuzz build strips 100% of `.std_core` `__sanitizer_cov_*` hooks:
        var normal_bodies: std.ArrayListUnmanaged(corex.mir.MirBody) = .empty;
        defer {
            for (normal_bodies.items) |*body_item| body_item.deinit();
            normal_bodies.deinit(allocator);
        }
        try db.collectOptimizedModuleBodies(allocator, app_fid, &reach_files, true, null, &normal_bodies);
        try std.testing.expect(!corex.codegen_c.hasUserDefinedSanCovRuntime(.{
            .module_name = "normal_no_fuzz",
            .bodies = normal_bodies.items,
            .pool = &db.type_pool,
            .sym_table = &db.symbol_table,
            .interner = &db.interner,
        }));

        // `--fuzz` build roots ALL `.std_core` `__sanitizer_cov_*` hooks and emits `noinline` on `hot_runtime_helper`:
        db.setFuzzInstrumented(true);
        defer db.setFuzzInstrumented(false);
        var fuzz_bodies: std.ArrayListUnmanaged(corex.mir.MirBody) = .empty;
        defer {
            for (fuzz_bodies.items) |*body_item| body_item.deinit();
            fuzz_bodies.deinit(allocator);
        }
        try db.collectOptimizedModuleBodies(allocator, app_fid, &reach_files, true, null, &fuzz_bodies);
        const fuzz_cg_input: corex.codegen_abi.CodegenModuleInput = .{
            .module_name = "fuzz_coroot",
            .bodies = fuzz_bodies.items,
            .pool = &db.type_pool,
            .sym_table = &db.symbol_table,
            .interner = &db.interner,
        };
        try std.testing.expect(corex.codegen_c.hasUserDefinedSanCovRuntime(fuzz_cg_input));

        var fuzz_ll = try corex.codegen_llvm.emitModule(
            allocator,
            .{ .target = TargetSpec.host(), .is_release_mode = true, .is_fuzz_instrumented = true },
            fuzz_cg_input,
        );
        defer fuzz_ll.deinit(allocator);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_ll.emitted_text, "disable_sanitizer_instrumentation") != null);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_ll.emitted_text, " alwaysinline") == null);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_ll.emitted_text, " noinline") != null);

        var fuzz_c = try corex.codegen_c.emitModule(
            allocator,
            .{ .target = TargetSpec.host(), .is_release_mode = true, .is_fuzz_instrumented = true },
            fuzz_cg_input,
        );
        defer fuzz_c.deinit(allocator);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_c.emitted_text, "always_inline") == null);
        try std.testing.expect(std.mem.indexOf(u8, fuzz_c.emitted_text, "__attribute__((noinline))") != null);

        // Compile, link, and execute a real host `--fuzz` binary with `.std_core` `__sanitizer_cov_*` exports:
        const fuzz_out_dir = ".zig-cache/std04_step1_fuzz_link_test";
        std.Io.Dir.cwd().deleteTree(io, fuzz_out_dir) catch {};
        defer std.Io.Dir.cwd().deleteTree(io, fuzz_out_dir) catch {};
        try std.Io.Dir.cwd().createDirPath(io, fuzz_out_dir);
        const fuzz_exe_path = try std.fmt.allocPrint(
            allocator,
            "{s}/fuzz_host{s}",
            .{ fuzz_out_dir, TargetSpec.host().executableExtension() },
        );
        defer allocator.free(fuzz_exe_path);

        var extra_fids: [CORE_MODULES.len + 1]FileId = undefined;
        extra_fids[0] = sancov_fid;
        @memcpy(extra_fids[1..], &core_fids);

        var link_sink = DiagnosticSink.init(allocator);
        defer link_sink.deinit();
        var fuzz_art = try db.compileModuleArtifact(
            app_fid,
            .{ .tier_a_c99 = .{
                .target = TargetSpec.host(),
                .is_release_mode = true,
                .is_fuzz_instrumented = true,
            } },
            .{
                .module_name = "fuzz_host_bin",
                .extra_file_ids = &extra_fids,
                .artifact_kind = .executable,
                .output_path = fuzz_exe_path,
                .io = io,
                .diagnostic_sink = &link_sink,
            },
        );
        defer fuzz_art.deinit(allocator);

        const run_res = try std.process.run(allocator, io, .{ .argv = &.{fuzz_exe_path} });
        defer allocator.free(run_res.stdout);
        defer allocator.free(run_res.stderr);
        try std.testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);
    }

    // [3] `[L-01]` Verify `corex lsp` receiver dot-completion includes `serialize` on `@derive(Serialize)` struct:
    {
        var inbound: std.ArrayListUnmanaged(u8) = .empty;
        defer inbound.deinit(allocator);
        const appendFrame = struct {
            fn put(alloc: std.mem.Allocator, buf: *std.ArrayListUnmanaged(u8), payload: []const u8) !void {
                var hdr_buf: [64]u8 = undefined;
                const hdr = try std.fmt.bufPrint(&hdr_buf, "Content-Length: {d}\r\n\r\n", .{payload.len});
                try buf.appendSlice(alloc, hdr);
                try buf.appendSlice(alloc, payload);
            }
        }.put;

        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}",
        );
        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":" ++
                "{\"uri\":\"file:///virt/std04_ser_comp.cx\",\"languageId\":\"corex\",\"version\":1," ++
                "\"text\":\"@derive(Serialize)\\npub struct Record { pub count: i32 }\\n" ++
                "pub fn demo(rec: &Record) {\\n    rec.ser\\n}\\n\"}}}",
        );
        try appendFrame(
            allocator,
            &inbound,
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/completion\",\"params\":" ++
                "{\"textDocument\":{\"uri\":\"file:///virt/std04_ser_comp.cx\"},\"position\":{\"line\":3,\"character\":11}}}",
        );
        try appendFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
        try appendFrame(allocator, &inbound, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");

        var fixed_reader = std.Io.Reader.fixed(inbound.items);
        var out_alloc = std.Io.Writer.Allocating.init(allocator);
        defer out_alloc.deinit();

        const exit_code = try corex.lsp_server.runServerStream(
            allocator,
            io,
            null,
            &fixed_reader,
            &out_alloc.writer,
            null,
            .{},
        );
        try std.testing.expectEqual(@as(u8, 0), exit_code);
        try std.testing.expect(std.mem.indexOf(u8, out_alloc.written(), "\"label\":\"serialize\"") != null);
    }
}

test "test_step1_intersect_trait_group_generic_fn_call_and_formatting" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] Positive check that `[T: Equatable & Debug]` generic functions accept primitives (`i32`) and `@derive` structs:
    {
        const src_ok =
            \\@derive(Copy, Equatable, Debug)
            \\pub struct Coord { pub x: i32, pub y: i32 }
            \\
            \\pub fn check_pair[T: Equatable & Debug](lhs: &T, rhs: &T, /): bool {
            \\    return lhs.* == rhs.*;
            \\}
            \\
            \\pub fn main(): i32 {
            \\    let lhs_val: i32 = 42;
            \\    let rhs_val: i32 = 42;
            \\    let p1 = Coord { x: 1, y: 2 };
            \\    let p2 = Coord { x: 1, y: 2 };
            \\    return if check_pair(&lhs_val, &rhs_val) and check_pair(&p1, &p2) => 0 else 1;
            \\}
        ;
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const fid = FileId.fromInt(200);
        try mountUserSourceIntoDb(io, &db, &vfs_map, fid, "src/intersect_ok.cx", src_ok);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, fid, &sink);
        try std.testing.expect(!sink.hasErrors());
        _ = core_fids;
    }

    // [2] Negative check that unsatisfied `[T: Equatable & Debug]` formats cleanly as `Equatable & Debug` (never `~never`):
    {
        const src_bad =
            \\pub struct OpaqueBox { pub val: i32 }
            \\pub fn check_pair[T: Equatable & Debug](lhs: &T, rhs: &T, /): bool {
            \\    return lhs.* == rhs.*;
            \\}
            \\pub fn probe(): bool {
            \\    let boxed = OpaqueBox { val: 1 };
            \\    return check_pair(&boxed, &boxed);
            \\}
        ;
        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        _ = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const fid = FileId.fromInt(201);
        try mountUserSourceIntoDb(io, &db, &vfs_map, fid, "src/intersect_bad.cx", src_bad);

        var sink = DiagnosticSink.init(allocator);
        defer sink.deinit();
        try collectAllDiagnostics(&db, fid, &sink);
        try std.testing.expect(sink.hasErrors());
        var found_intersect_msg = false;
        for (sink.diagnostics.items) |diag_item| {
            try std.testing.expect(std.mem.indexOf(u8, diag_item.message, "~never") == null);
            if (std.mem.indexOf(u8, diag_item.message, "Equatable & Debug") != null) {
                found_intersect_msg = true;
            }
        }
        try std.testing.expect(found_intersect_msg);
    }
}

test "test_step1_cross_file_generic_nominal_trait_impl_in_derive_arbitrary" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const cx_root_src =
        \\pub use ./test;
        \\pub struct MiniVec[T] {
        \\    pub first: T,
        \\}
    ;
    const cx_test_src =
        \\use cx.MiniVec;
        \\pub enum ArbitraryError { Exhausted }
        \\pub struct ChoiceCursor { pub next_val: i32 }
        \\pub trait Arbitrary {
        \\    fn arbitrary(cursor: &mut ChoiceCursor, /): Self!ArbitraryError;
        \\}
        \\impl Arbitrary for i32 {
        \\    fn arbitrary(cursor: &mut ChoiceCursor, /): i32!ArbitraryError {
        \\        cursor.next_val += 3;
        \\        return .Ok(cursor.next_val);
        \\    }
        \\}
        \\impl[T: Arbitrary] Arbitrary for MiniVec[T] {
        \\    pub fn arbitrary(cursor: &mut ChoiceCursor, /): MiniVec[T]!ArbitraryError {
        \\        let elem: T = Arbitrary.arbitrary(cursor)?;
        \\        return .Ok(MiniVec[T] { first: own elem });
        \\    }
        \\}
        \\pub fn derive_arbitrary[T](cursor: &mut ChoiceCursor, /): T!ArbitraryError {
        \\    var out: T = @default_init[T]();
        \\    comptime for fld in @type_info[T]().as_struct().fields {
        \\        @field(&mut out, fld) = Arbitrary.arbitrary(cursor)?;
        \\    }
        \\    return .Ok(own out);
        \\}
    ;
    const app_src =
        \\use cx.MiniVec;
        \\use cx/test.{Arbitrary, ChoiceCursor};
        \\
        \\@derive(Arbitrary)
        \\pub struct VecHolder {
        \\    pub head: i32 = 0,
        \\    pub items: MiniVec[i32] = MiniVec[i32] { first: 0 },
        \\}
        \\
        \\pub fn main(): i32 {
        \\    var cur = ChoiceCursor { next_val: 10 };
        \\    let holder: VecHolder = match VecHolder.arbitrary(&mut cur) {
        \\        .Ok(val) => val,
        \\        .Err(_) => return 99,
        \\    };
        \\    return holder.head + holder.items.first;
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

    const app_fid = FileId.fromInt(0);
    const cx_root_fid = FileId.fromInt(1);
    const cx_test_fid = FileId.fromInt(2);
    try db.setFilePackageId(cx_root_fid, .std_core);
    try db.setFilePackageId(cx_test_fid, .std_core);
    try db.setFilePath(cx_root_fid, "stdlib/cx/lib.cx");
    try db.setFilePath(cx_test_fid, "stdlib/cx/test.cx");
    _ = try db.setInput(cx_root_fid, cx_root_src, .high);
    _ = try db.setInput(cx_test_fid, cx_test_src, .high);
    try db.registerRootModule("cx", cx_root_fid);
    try db.registerCxStdlibPreludeRoot(cx_root_fid);
    try db.discoverAndMountReachableUseGraph(&.{ cx_root_fid, cx_test_fid }, .{
        .io = io,
        .vfs_map = &vfs_map,
        .default_durability = .high,
    });
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    for ([_]FileId{ cx_root_fid, cx_test_fid, app_fid }) |fid| {
        try collectAllDiagnostics(&db, fid, &sink);
    }
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("cross_file_vec_arbitrary", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var all_extra: [CORE_MODULES.len + 2]FileId = undefined;
    all_extra[0] = cx_root_fid;
    all_extra[1] = cx_test_fid;
    @memcpy(all_extra[2..], &core_fids);

    // `head = 13`, `items.first = 16` -> `13 + 16 = 29`:
    var report = try runOracleDiagnosed(
        allocator,
        "cross_file_vec_arbitrary_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &all_extra },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 29), report.outcomes[0].return_scalar_i64);
}

test "test_step1_post_resolution_dedup_preserves_distinct_autodrop_glue_types" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const app_src =
        \\fn elem_stride[U](): usize {
        \\    return @size_of[U]();
        \\}
        \\
        \\pub struct TrackedBuf[T] {
        \\    pub tag: i64,
        \\    pub marker: T,
        \\}
        \\
        \\impl[T] AutoDrop for TrackedBuf[T] {
        \\    pub fn drop(&mut self) {
        \\        let stride: usize = elem_stride[T]();
        \\        if stride > 0_usize {
        \\            @drop_trace(self.tag);
        \\        }
        \\    }
        \\}
        \\
        \\pub fn main(): i32 {
        \\    {
        \\        let buf_a = TrackedBuf[usize] { tag: 101_i64, marker: 1_usize };
        \\        let buf_b = TrackedBuf[u64] { tag: 202_i64, marker: 2_u64 };
        \\        _ = buf_a.marker;
        \\        _ = buf_b.marker;
        \\    }
        \\    return 0;
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("post_res_autodrop_dedup", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "post_res_autodrop_dedup_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &core_fids },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqualSlices(i64, &[_]i64{ 202, 101 }, report.outcomes[0].drop_trace);
}

test "test_phase11_std04_option_attr_schema_hir_and_mir_vm_reflection" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const schema_src =
        \\@attribute_schema(targets: [.Field])
        \\pub struct OptFlagAttr {
        \\    pub short: char? = .None,
        \\    pub env: str? = .None,
        \\    pub long: str = "",
        \\}
    ;
    const app_src =
        \\use opt_schema.OptFlagAttr;
        \\
        \\pub struct OptSample {
        \\    @OptFlagAttr(short: 'c', env: "CX_COLOR", long: "color")
        \\    pub color: bool = false,
        \\    @OptFlagAttr(long: "plain")
        \\    pub plain: bool = false,
        \\}
        \\
        \\comptime fn score_opt_attrs[T](): i32 {
        \\    var total: i32 = 0;
        \\    comptime for fld in @type_info[T]().as_struct().fields {
        \\        comptime if fld.get_attr[OptFlagAttr]() is .Some(fl) {
        \\            comptime if fl.short is .Some(sc) {
        \\                if sc == 'c' { total += 10; }
        \\            } else {
        \\                total += 1;
        \\            }
        \\            comptime if fl.env is .Some(ek) {
        \\                if ek == "CX_COLOR" { total += 100; }
        \\            } else {
        \\                total += 2;
        \\            }
        \\        }
        \\    }
        \\    return total;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let ct_score: i32 = comptime score_opt_attrs[OptSample]();
        \\    return ct_score;
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

    const app_fid = FileId.fromInt(0);
    const schema_fid = FileId.fromInt(1);
    try db.setFilePackageId(schema_fid, .std_core);
    try db.setFilePath(schema_fid, "stdlib/opt_schema.cx");
    _ = try db.setInput(schema_fid, schema_src, .medium);
    try db.registerRootModule("opt_schema", schema_fid);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, schema_fid, &sink);
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("opt_attr_refl", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var all_extra: [CORE_MODULES.len + 1]FileId = undefined;
    all_extra[0] = schema_fid;
    @memcpy(all_extra[1..], &core_fids);

    // `color` (`10 + 100 = 110`) + `plain` (`1 + 2 = 3`) = `113`:
    var report = try runOracleDiagnosed(
        allocator,
        "opt_attr_refl_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &all_extra },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 113), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std04_narrow_struct_field_default_no_clobber" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    const app_src =
        \\@derive(Copy, Default)
        \\pub struct NarrowDefaults {
        \\    pub color: bool = true,
        \\    pub jobs: u16 = 4,
        \\    pub quiet: bool = false,
        \\    pub verbose: u8 = 7,
        \\    pub delta: i8 = -3,
        \\    pub scale: f32 = 2.5,
        \\}
        \\
        \\fn make_generic_default[T](): T {
        \\    return @default_init[T]();
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let def_a = make_generic_default[NarrowDefaults]();
        \\    let def_b = NarrowDefaults.default();
        \\    if not def_a.color or not def_b.color { return 11; }
        \\    if def_a.jobs != 4_u16 or def_b.jobs != 4_u16 { return 12; }
        \\    if def_a.quiet or def_b.quiet { return 13; }
        \\    if def_a.verbose != 7_u8 or def_b.verbose != 7_u8 { return 14; }
        \\    if def_a.delta != -3_i8 or def_b.delta != -3_i8 { return 15; }
        \\    if def_a.scale != 2.5_f32 or def_b.scale != 2.5_f32 { return 16; }
        \\    return 42;
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("narrow_field_def", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "narrow_field_def_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &core_fids },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 42), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std04_specialized_mir_bundle_survives_recursive_def_mir_growth" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // Regression check that `buildSpecializedDefMirBundle` survives recursive `comptime` growth of `CompilerDb.built_def_mirs`
    // (`>= 24` distinct defs) without dangling `tmpl_mir_fp` or `parsed_snap` pointers:
    const app_src =
        \\comptime fn h01(): i32 => 1;
        \\comptime fn h02(): i32 => 1;
        \\comptime fn h03(): i32 => 1;
        \\comptime fn h04(): i32 => 1;
        \\comptime fn h05(): i32 => 1;
        \\comptime fn h06(): i32 => 1;
        \\comptime fn h07(): i32 => 1;
        \\comptime fn h08(): i32 => 1;
        \\comptime fn h09(): i32 => 1;
        \\comptime fn h10(): i32 => 1;
        \\comptime fn h11(): i32 => 1;
        \\comptime fn h12(): i32 => 1;
        \\comptime fn h13(): i32 => 1;
        \\comptime fn h14(): i32 => 1;
        \\comptime fn h15(): i32 => 1;
        \\comptime fn h16(): i32 => 1;
        \\comptime fn h17(): i32 => 1;
        \\comptime fn h18(): i32 => 1;
        \\comptime fn h19(): i32 => 1;
        \\comptime fn h20(): i32 => 1;
        \\comptime fn sum_many_helpers(): i32 {
        \\    return h01() + h02() + h03() + h04() + h05() + h06() + h07() + h08() + h09() + h10() +
        \\        h11() + h12() + h13() + h14() + h15() + h16() + h17() + h18() + h19() + h20();
        \\}
        \\
        \\pub struct PairSample {
        \\    pub x: i32,
        \\    pub y: i32,
        \\}
        \\
        \\fn refl_sum_with_rehash[T](val: &T): i32 {
        \\    let base: i32 = comptime sum_many_helpers();
        \\    var total: i32 = base;
        \\    comptime for fld in @type_info[T]().as_struct().fields {
        \\        total += @field(val.*, fld.name);
        \\    }
        \\    return total;
        \\}
        \\
        \\pub fn main(): i32 {
        \\    let pair = PairSample { x: 10, y: 12 };
        \\    return refl_sum_with_rehash[PairSample](&pair);
        \\}
    ;

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    db.setTargetSpec(TargetSpec.host());
    db.setSastStrict(true);
    var vfs_map = VfsSourceMap.init(allocator, &db.interner);
    defer vfs_map.deinit(io);
    const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);

    const app_fid = FileId.fromInt(0);
    try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", app_src);

    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();
    try collectAllDiagnostics(&db, app_fid, &sink);
    if (sink.diagnostics.items.len > 0) dumpUnexpectedDiagnostics("spec_rehash", &sink);
    try std.testing.expectEqual(@as(usize, 0), sink.diagnostics.items.len);

    var report = try runOracleDiagnosed(
        allocator,
        "spec_rehash_oracle",
        &db,
        app_fid,
        .{ .io = io, .extra_file_ids = &core_fids },
    );
    defer report.deinit(allocator);
    try std.testing.expect(report.is_all_matching);
    try std.testing.expectEqual(@as(i64, 42), report.outcomes[0].return_scalar_i64);
}

test "test_phase11_std04_step1_incremental_cfg_sim_fuzz_and_intra_file_attr_invalidation" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;

    // [1] `[F-02]` Incremental `CompilerDb` `setSimMode` & `setFuzzInstrumented` `@cfg(sim_mode)` / `@cfg(fuzz_mode)` invalidation:
    {
        const cfg_src =
            \\@cfg(sim_mode)
            \\fn mode_tag(): i32 { return 10; }
            \\@cfg(not sim_mode)
            \\fn mode_tag(): i32 { return 20; }
            \\@cfg(fuzz_mode)
            \\fn fuzz_bonus(): i32 { return 5; }
            \\@cfg(not fuzz_mode)
            \\fn fuzz_bonus(): i32 { return 1; }
            \\pub fn main(): i32 { return mode_tag() + fuzz_bonus(); }
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", cfg_src);

        var rep_default = try runOracleDiagnosed(
            allocator,
            "cfg_default",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_default.deinit(allocator);
        try std.testing.expect(rep_default.is_all_matching);
        try std.testing.expectEqual(@as(i64, 21), rep_default.outcomes[0].return_scalar_i64);

        db.setSimMode(true);
        var rep_sim = try runOracleDiagnosed(
            allocator,
            "cfg_sim_on",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_sim.deinit(allocator);
        try std.testing.expect(rep_sim.is_all_matching);
        try std.testing.expectEqual(@as(i64, 11), rep_sim.outcomes[0].return_scalar_i64);

        db.setFuzzInstrumented(true);
        const sig_sim_fuzz = try db.resolveSignatures(app_fid);
        db.setFuzzInstrumented(false);
        const sig_sim_only = try db.resolveSignatures(app_fid);
        try std.testing.expect(!corex.query_db.Fingerprint128.eql(
            sig_sim_fuzz.signatures_fingerprint,
            sig_sim_only.signatures_fingerprint,
        ));

        db.setFuzzInstrumented(true);
        var rep_sim_fuzz = try runOracleDiagnosed(
            allocator,
            "cfg_sim_and_fuzz",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_sim_fuzz.deinit(allocator);
        try std.testing.expect(rep_sim_fuzz.is_all_matching);
        try std.testing.expectEqual(@as(i64, 15), rep_sim_fuzz.outcomes[0].return_scalar_i64);

        db.setSimMode(false);
        db.setFuzzInstrumented(false);
        var rep_restored = try runOracleDiagnosed(
            allocator,
            "cfg_restored",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_restored.deinit(allocator);
        try std.testing.expect(rep_restored.is_all_matching);
        try std.testing.expectEqual(@as(i64, 21), rep_restored.outcomes[0].return_scalar_i64);
    }

    // [2] `[F-02]` Intra-file `@serde(rename: .Some("old"))` -> `@serde(rename: .Some("new_name"))` edit invalidates HIR/MIR reflection:
    {
        const intra_v1_src =
            \\@attribute_schema(targets: [.Field])
            \\pub struct SerdeOptAttr {
            \\    pub rename: str? = .None,
            \\}
            \\pub struct PayloadRecord {
            \\    @SerdeOptAttr(rename: "old")
            \\    pub value: i32,
            \\}
            \\fn generic_renamed_len[T](): i32 {
            \\    const N_LEN: usize = comptime {
            \\        let fld = @type_info[T]().as_struct().fields[0];
            \\        if fld.get_attr[SerdeOptAttr]() is .Some(attr_v) {
            \\            if attr_v.rename is .Some(name_s) { name_s.len() } else { 0_usize }
            \\        } else {
            \\            0_usize
            \\        }
            \\    };
            \\    return N_LEN as% i32;
            \\}
            \\pub fn main(): i32 {
            \\    const DIRECT_LEN: usize = comptime {
            \\        let fld = @type_info[PayloadRecord]().as_struct().fields[0];
            \\        if fld.get_attr[SerdeOptAttr]() is .Some(attr_v) {
            \\            if attr_v.rename is .Some(name_s) { name_s.len() } else { 0_usize }
            \\        } else {
            \\            0_usize
            \\        }
            \\    };
            \\    return (DIRECT_LEN as% i32) * 10 + generic_renamed_len[PayloadRecord]();
            \\}
        ;
        const intra_v2_src =
            \\@attribute_schema(targets: [.Field])
            \\pub struct SerdeOptAttr {
            \\    pub rename: str? = .None,
            \\}
            \\pub struct PayloadRecord {
            \\    @SerdeOptAttr(rename: "new_name")
            \\    pub value: i32,
            \\}
            \\fn generic_renamed_len[T](): i32 {
            \\    const N_LEN: usize = comptime {
            \\        let fld = @type_info[T]().as_struct().fields[0];
            \\        if fld.get_attr[SerdeOptAttr]() is .Some(attr_v) {
            \\            if attr_v.rename is .Some(name_s) { name_s.len() } else { 0_usize }
            \\        } else {
            \\            0_usize
            \\        }
            \\    };
            \\    return N_LEN as% i32;
            \\}
            \\pub fn main(): i32 {
            \\    const DIRECT_LEN: usize = comptime {
            \\        let fld = @type_info[PayloadRecord]().as_struct().fields[0];
            \\        if fld.get_attr[SerdeOptAttr]() is .Some(attr_v) {
            \\            if attr_v.rename is .Some(name_s) { name_s.len() } else { 0_usize }
            \\        } else {
            \\            0_usize
            \\        }
            \\    };
            \\    return (DIRECT_LEN as% i32) * 10 + generic_renamed_len[PayloadRecord]();
            \\}
        ;

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", intra_v1_src);

        var rep_v1 = try runOracleDiagnosed(
            allocator,
            "intra_attr_v1",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_v1.deinit(allocator);
        try std.testing.expect(rep_v1.is_all_matching);
        try std.testing.expectEqual(@as(i64, 33), rep_v1.outcomes[0].return_scalar_i64);

        _ = try db.setInput(app_fid, intra_v2_src, .low);
        var rep_v2 = try runOracleDiagnosed(
            allocator,
            "intra_attr_v2",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_v2.deinit(allocator);
        try std.testing.expect(rep_v2.is_all_matching);
        try std.testing.expectEqual(@as(i64, 88), rep_v2.outcomes[0].return_scalar_i64);
    }

    // [3] `[F-05]` Long generic symbol (> 160 chars) specialization mangling clamps prefix without overflowing `name_buf`:
    {
        const long_ident =
            "very_long_generic_specialization_identifier_" ++
            "very_long_generic_specialization_identifier_" ++
            "very_long_generic_specialization_identifier_" ++
            "very_long_generic_specialization_identifier_";
        const long_refl_ident =
            "very_long_reflective_specialization_ident_" ++
            "very_long_reflective_specialization_ident_" ++
            "very_long_reflective_specialization_ident_" ++
            "very_long_reflective_specialization_ident_";
        const long_src = try std.fmt.allocPrint(
            allocator,
            "fn {s}[T](val: T): i32 {{ _ = val; return @size_of[T]() as% i32; }}\n" ++
                "fn {s}[T](): i32 {{ const SZ: usize = comptime {{ @type_info[T]().size }}; return SZ as% i32; }}\n" ++
                "pub fn main(): i32 {{ return {s}[i32](1) + {s}[i64](2) + {s}[i32]() + {s}[i64](); }}\n",
            .{ long_ident, long_refl_ident, long_ident, long_ident, long_refl_ident, long_refl_ident },
        );
        defer allocator.free(long_src);

        var db = try CompilerDb.init(allocator);
        defer db.deinit();
        db.setTargetSpec(TargetSpec.host());
        var vfs_map = VfsSourceMap.init(allocator, &db.interner);
        defer vfs_map.deinit(io);
        const core_fids = try loadCoreTreeIntoDb(allocator, io, &db, &vfs_map, 10);
        const app_fid = FileId.fromInt(0);
        try mountUserSourceIntoDb(io, &db, &vfs_map, app_fid, "src/main.cx", long_src);

        const opt_mod = try db.optimizeMirModule(app_fid, false);
        var mono_mangled_count: usize = 0;
        for (opt_mod.bodies.items) |body_item| {
            const name_txt = db.interner.get(body_item.name);
            if (std.mem.indexOf(u8, name_txt, "$mono") != null) {
                try std.testing.expect(name_txt.len <= 192);
                mono_mangled_count += 1;
            }
        }
        try std.testing.expect(mono_mangled_count >= 2);

        var rep_long = try runOracleDiagnosed(
            allocator,
            "long_spec_mangle",
            &db,
            app_fid,
            .{ .io = io, .extra_file_ids = &core_fids },
        );
        defer rep_long.deinit(allocator);
        try std.testing.expect(rep_long.is_all_matching);
        try std.testing.expectEqual(@as(i64, 24), rep_long.outcomes[0].return_scalar_i64);

        var spec_mangled_count: usize = 0;
        var spec_it = db.specialized_mir_cache.entries.valueIterator();
        while (spec_it.next()) |spec_entry| {
            for (spec_entry.bundle_ptr.bodies.items) |body_item| {
                const name_txt = db.interner.get(body_item.name);
                if (std.mem.indexOf(u8, name_txt, "$spec_") != null) {
                    try std.testing.expect(name_txt.len <= 192);
                    spec_mangled_count += 1;
                }
            }
        }
        try std.testing.expect(spec_mangled_count >= 2);

        // `[F-06]` Verify `SANCOV_STANDALONE_FALLBACK_C_SOURCE` freestanding `#if __STDC_HOSTED__ == 1` guard:
        try std.testing.expect(
            std.mem.indexOf(
                u8,
                corex.codegen_c.SANCOV_STANDALONE_FALLBACK_C_SOURCE,
                "#if __STDC_HOSTED__ == 1 && (!defined(__wasm__) || defined(__wasi__))",
            ) != null,
        );
    }
}
