//! Unit Tests for Demand-Driven Incremental Query Engine (`tests/unit/query_db_test.zig`)
//!
//! Exercises `Revision`, `Durability`, `Fingerprint128`, `StructuralHasher`, `DefId`, `QueryStage`,
//! `QueryKey`, `MemoHeader`, and the 14-stage `CompilerDb` pipeline (`DR-12` Section 3 & `DR-13`):
//!
//! - Verifies `setInput` same-value no-ops, durability promotion/demotion, and multi-file revisions.
//! - Verifies `lower_ast` Early Cutoff on comment/whitespace edits and `ItemTree` signature firewalls
//!   isolating sibling definitions shifted by 50+ lines.
//! - Verifies 3-tier `Durability` fast-paths, green-path `min_durability` recomputation, cycle
//!   detection (`error.DependencyCycle`), cooperative cancellation (`error.Canceled`), and all 11
//!   `ItemKind` variants in `extractItemTree`.
//! - Verifies Phase 5 Stages `10..13` (`lowerDefHir`, `buildDefMir`, `evalComptimeDef`, and
//!   `optimizeMirModule`), per-`DefId` HIR/MIR firewall preservation on sibling body edits, and
//!   `setTargetLayout` / `setComptimeStepLimit` / `setEmbedSandbox` incremental invalidation.

const std = @import("std");
const corex = @import("corex");

const query_db = corex.query_db;
const FileId = corex.FileId;
const Revision = corex.Revision;
const Durability = corex.Durability;
const Fingerprint128 = corex.Fingerprint128;
const StructuralHasher = corex.StructuralHasher;
const DefId = corex.DefId;
const QueryStage = corex.QueryStage;
const QueryKey = corex.QueryKey;
const MemoHeader = corex.MemoHeader;
const QueryError = corex.QueryError;
const ItemKind = corex.ItemKind;
const CompilerDb = corex.CompilerDb;

// -------------------------------------- INTERNALS --------------------------------------

/// Test hook that injects a synthetic 2-node dependency cycle on `.def_signature` queries.
fn injectDefSignatureCycleHook(db: *CompilerDb, key: QueryKey) QueryError!void {
    if (key.stage == .def_signature) {
        const current_def = DefId.fromInt(key.entity_index);
        const peer_ordinal: u12 = if (current_def.itemIndex() == 0) 1 else 0;
        _ = try db.getDefSignature(DefId.init(current_def.fileId(), peer_ordinal));
    }
}

/// Test hook that requests cooperative cancellation midway through `.typecheck_body`.
fn cancelDuringTypecheckHook(db: *CompilerDb, key: QueryKey) QueryError!void {
    if (key.stage == .typecheck_body) {
        db.requestCancellation();
        try db.unwindIfCanceled();
    }
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------ Revisions, Durability & Fingerprints ------------

test "test_query_db_revision_durability_fingerprint_and_def_id_invariants" {
    // [1] `Revision` monotonic operations:
    const rev_one = Revision.initial;
    const rev_two = rev_one.next();
    const rev_ten = Revision.fromInt(10);
    try std.testing.expectEqual(@as(u32, 1), rev_one.asInt());
    try std.testing.expectEqual(@as(u32, 2), rev_two.asInt());
    try std.testing.expect(rev_two.isAfter(rev_one));
    try std.testing.expect(!rev_one.isAfter(rev_two));
    try std.testing.expect(!rev_one.isAfter(rev_one));
    try std.testing.expect(rev_ten.isAfter(rev_two));

    // [2] `Durability.minTier` lattice laws:
    try std.testing.expectEqual(Durability.low, Durability.minTier(.low, .high));
    try std.testing.expectEqual(Durability.low, Durability.minTier(.medium, .low));
    try std.testing.expectEqual(Durability.medium, Durability.minTier(.medium, .high));
    try std.testing.expectEqual(Durability.high, Durability.minTier(.high, .high));

    // [3] `Fingerprint128` (`hashBytes`, `hashBlake3`, `ZERO`, `eql`) and `StructuralHasher`:
    const bytes_alpha = "pub fn compute(val: i64): i64 { return val + 1; }";
    const bytes_beta = "pub fn compute(val: i64): i64 { return val + 2; }";
    const wy_alpha_1 = Fingerprint128.hashBytes(bytes_alpha);
    const wy_alpha_2 = Fingerprint128.hashBytes(bytes_alpha);
    const wy_beta = Fingerprint128.hashBytes(bytes_beta);
    try std.testing.expect(Fingerprint128.eql(wy_alpha_1, wy_alpha_2));
    try std.testing.expect(!Fingerprint128.eql(wy_alpha_1, wy_beta));
    try std.testing.expect(!Fingerprint128.eql(wy_alpha_1, Fingerprint128.ZERO));

    const b3_alpha_1 = Fingerprint128.hashBlake3(bytes_alpha);
    const b3_alpha_2 = Fingerprint128.hashBlake3(bytes_alpha);
    const b3_beta = Fingerprint128.hashBlake3(bytes_beta);
    try std.testing.expect(Fingerprint128.eql(b3_alpha_1, b3_alpha_2));
    try std.testing.expect(!Fingerprint128.eql(b3_alpha_1, b3_beta));
    try std.testing.expect(!Fingerprint128.eql(wy_alpha_1, b3_alpha_1));

    var hasher_a = StructuralHasher.init();
    hasher_a.updateU8(0x7F);
    hasher_a.updateU16(0x1234);
    hasher_a.updateU32(0x89AB_CDEF);
    hasher_a.updateU64(0x0123_4567_89AB_CDEF);
    hasher_a.updateBytes("structural_payload");
    hasher_a.updateFingerprint(wy_alpha_1);

    var hasher_b = StructuralHasher.init();
    hasher_b.updateU8(0x7F);
    hasher_b.updateU16(0x1234);
    hasher_b.updateU32(0x89AB_CDEF);
    hasher_b.updateU64(0x0123_4567_89AB_CDEF);
    hasher_b.updateBytes("structural_payload");
    hasher_b.updateFingerprint(wy_alpha_2);

    const struct_fp_a = hasher_a.final();
    try std.testing.expect(Fingerprint128.eql(struct_fp_a, hasher_b.final()));

    hasher_b.updateU8(0x01);
    try std.testing.expect(!Fingerprint128.eql(struct_fp_a, hasher_b.final()));

    // [4] `DefId` packing, `asU64`, `NONE` sentinel, and boundary clamping:
    try std.testing.expect(DefId.NONE.isNone());
    try std.testing.expectEqual(FileId.none, DefId.NONE.fileId());
    try std.testing.expectEqual(@as(u64, std.math.maxInt(u32)), DefId.NONE.asU64());

    const normal_def = DefId.init(FileId.fromInt(77), 19);
    try std.testing.expect(!normal_def.isNone());
    try std.testing.expectEqual(FileId.fromInt(77), normal_def.fileId());
    try std.testing.expectEqual(@as(u12, 19), normal_def.itemIndex());
    try std.testing.expectEqual(normal_def, DefId.fromInt(normal_def.asInt()));
    try std.testing.expectEqual(@as(u64, normal_def.asInt()), normal_def.asU64());

    const clamped_def = DefId.init(FileId.fromInt(0xF_FFFF), 0xFFF);
    try std.testing.expect(!clamped_def.isNone());
    try std.testing.expectEqual(FileId.fromInt(0xF_FFFF), clamped_def.fileId());
    try std.testing.expectEqual(@as(u12, 0xFFE), clamped_def.itemIndex());

    // [5] `QueryKey` and `MemoHeader` size and key uniqueness:
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(QueryKey));
    try std.testing.expectEqual(@as(usize, 40), @sizeOf(MemoHeader));
    const file_key = QueryKey.forFile(.lower_ast, FileId.fromInt(5));
    const def_key = QueryKey.forDef(.typecheck_body, normal_def);
    try std.testing.expect(file_key.asU64() != def_key.asU64());
}

// ---------- 10-Stage Pipeline & Input Mutation Rules ----------

test "test_query_db_full_10_stage_pipeline_and_input_mutation_semantics" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const missing_file = FileId.fromInt(999);
    try std.testing.expectError(error.MissingSourceInput, db.getSourceText(missing_file));
    try std.testing.expectError(error.InvalidDefId, db.getItemTreeSigProj(DefId.NONE));
    try std.testing.expectError(error.InvalidDefId, db.getBodyAstProj(DefId.NONE));
    try std.testing.expectError(error.InvalidDefId, db.getDefSignature(DefId.NONE));
    try std.testing.expectError(error.InvalidDefId, db.typecheckBody(DefId.NONE));
    try std.testing.expectError(error.InvalidDefId, db.verifySastMir(DefId.NONE));

    const file_id = FileId.fromInt(1);
    const source_v1 =
        "pub const SCALE_FACTOR: i64 = 10;\n" ++
        "pub fn scale_value(input_val: i64): i64 {\n" ++
        "    return input_val * SCALE_FACTOR;\n" ++
        "}\n";

    // [1] Initial registration stays at `Revision.initial` (`1`):
    const rev1 = try db.setInput(file_id, source_v1, .low);
    try std.testing.expectEqual(Revision.initial, rev1);

    // [2] Calling `setInput` with identical text and durability is a no-op:
    try std.testing.expectEqual(rev1, try db.setInput(file_id, source_v1, .low));

    // [3] Execute all 10 query stages on `file_id` and its definitions:
    const fetched_text = try db.getSourceText(file_id);
    try std.testing.expectEqualStrings(source_v1, fetched_text);

    const parsed_cst = try db.parseCst(file_id);
    try std.testing.expect(!parsed_cst.has_parse_errors);
    try std.testing.expect(parsed_cst.cst_arena.countNodes() > 0);

    const lowered_ast = try db.lowerAst(file_id);
    try std.testing.expectEqual(file_id, lowered_ast.file_id);
    try std.testing.expect(!lowered_ast.has_parse_errors);
    try std.testing.expect(Fingerprint128.eql(parsed_cst.ast_fingerprint, lowered_ast.ast_fingerprint));

    const item_tree = try db.extractItemTree(file_id);
    try std.testing.expectEqual(@as(usize, 2), item_tree.entries.len);
    const const_def = item_tree.entries[0].def_id;
    const fn_def = item_tree.entries[1].def_id;

    // Out-of-bounds `DefId` ordinal for `file_id` returns `error.InvalidDefId`:
    try std.testing.expectError(error.InvalidDefId, db.getDefSignature(DefId.init(file_id, 99)));

    const fn_sig_proj = try db.getItemTreeSigProj(fn_def);
    try std.testing.expect(Fingerprint128.eql(item_tree.entries[1].signature_fingerprint, fn_sig_proj));

    const fn_body_proj = try db.getBodyAstProj(fn_def);
    try std.testing.expectEqual(fn_def, fn_body_proj.def_id);
    try std.testing.expect(Fingerprint128.eql(item_tree.entries[1].body_fingerprint, fn_body_proj.body_fingerprint));

    const resolved_sigs = try db.resolveSignatures(file_id);
    try std.testing.expectEqual(@as(u32, 2), resolved_sigs.item_count);
    try std.testing.expectEqual(@as(u32, 2), resolved_sigs.public_item_count);

    const def_sig = try db.getDefSignature(fn_def);
    try std.testing.expectEqual(ItemKind.fn_decl, def_sig.kind);
    try std.testing.expectEqual(corex.symbol_resolver.Visibility.public, def_sig.visibility);
    try std.testing.expect(def_sig.isPublicOutsidePkg());

    const typed_body = try db.typecheckBody(fn_def);
    try std.testing.expectEqual(fn_def, typed_body.def_id);
    try std.testing.expect(Fingerprint128.eql(def_sig.signature_fingerprint, typed_body.signature_fingerprint));

    const sast_res = try db.verifySastMir(fn_def);
    try std.testing.expect(sast_res.is_verified_sound);

    const const_sast = try db.verifySastMir(const_def);
    try std.testing.expect(const_sast.is_verified_sound);
}

// --------- Early Cutoff on Whitespace & Comment Edits ---------

test "test_query_db_early_cutoff_at_lower_ast_on_whitespace_and_comment_edits" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(3);
    const source_clean =
        "pub fn add_pair(lhs: i32, rhs: i32): i32 {\n" ++
        "    return lhs + rhs;\n" ++
        "}\n";

    const rev1 = try db.setInput(file_id, source_clean, .low);
    const tree_r1 = try db.extractItemTree(file_id);
    const fn_def = tree_r1.entries[0].def_id;
    _ = try db.verifySastMir(fn_def);

    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.parse_cst));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.lower_ast));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.item_tree));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.typecheck_body));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.verify_sast_mir));

    // Inject ordinary `//` line comments and extra blank lines (non-doc trivia preserves `ItemTree`):
    const source_commented =
        "// File header banner comment\n\n" ++
        "// Implementation note on add_pair\n" ++
        "pub fn add_pair(\n    lhs: i32, // first operand\n    rhs: i32 // second operand\n): i32 {\n\n\n" ++
        "    // Explaining addition step:\n" ++
        "    return lhs + rhs; // trailing comment\n" ++
        "}\n";

    const rev2 = try db.setInput(file_id, source_commented, .low);
    try std.testing.expect(rev2.isAfter(rev1));

    _ = try db.verifySastMir(fn_def);

    // `parse_cst` and `lower_ast` re-ran, `lower_ast` backdated `changed_at` to `rev1`,
    // so `item_tree`, `resolve_signatures`, `def_signature`, `body_ast_proj`, `typecheck_body`,
    // and `verify_sast_mir` all verified green without re-executing!
    try std.testing.expectEqual(@as(u64, 2), db.telemetry.countExecutions(.parse_cst));
    try std.testing.expectEqual(@as(u64, 2), db.telemetry.countExecutions(.lower_ast));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.item_tree));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.resolve_signatures));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.def_signature));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.body_ast_proj));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.typecheck_body));
    try std.testing.expectEqual(@as(u64, 1), db.telemetry.countExecutions(.verify_sast_mir));

    const lower_memo = db.getMemoHeader(QueryKey.forFile(.lower_ast, file_id)).?;
    try std.testing.expectEqual(rev1, lower_memo.changed_at);
    try std.testing.expectEqual(rev2, lower_memo.verified_at);
}

// ---- ItemTree Firewall & 50-Line Sibling Shift Isolation -----

test "test_query_db_item_tree_firewall_and_50_line_sibling_shift_isolation" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(4);
    const source_r1 =
        "pub fn first_fn(alpha: i64): i64 {\n" ++
        "    let base = alpha + 1;\n" ++
        "    return base;\n" ++
        "}\n\n" ++
        "pub fn second_fn(beta: i64): i64 {\n" ++
        "    let doubled = beta * 2;\n" ++
        "    return doubled - 1;\n" ++
        "}\n\n" ++
        "impl Counter {\n" ++
        "    pub fn step(&mut self): i64 {\n" ++
        "        return 1;\n" ++
        "    }\n" ++
        "}\n";

    const rev1 = try db.setInput(file_id, source_r1, .low);
    const tree_r1 = try db.extractItemTree(file_id);
    try std.testing.expectEqual(@as(usize, 3), tree_r1.entries.len);

    const def_first = tree_r1.entries[0].def_id;
    const def_second = tree_r1.entries[1].def_id;
    const def_impl = tree_r1.entries[2].def_id;

    _ = try db.verifySastMir(def_first);
    _ = try db.verifySastMir(def_second);
    _ = try db.verifySastMir(def_impl);
    try std.testing.expectEqual(@as(u64, 3), db.telemetry.countExecutions(.typecheck_body));

    // Edit `first_fn`'s body and `impl Counter`'s method body, plus insert 50 lines so `second_fn` shifts by 50 lines:
    const fifty_newlines: *const [50]u8 = &@splat('\n');
    const source_r2 =
        "pub fn first_fn(alpha: i64): i64 {\n" ++
        "    let base = alpha + 999;\n" ++
        "    let extra = base * 7;\n" ++
        fifty_newlines ++
        "    return extra;\n" ++
        "}\n\n" ++
        "pub fn second_fn(beta: i64): i64 {\n" ++
        "    let doubled = beta * 2;\n" ++
        "    return doubled - 1;\n" ++
        "}\n\n" ++
        "impl Counter {\n" ++
        "    pub fn step(&mut self): i64 {\n" ++
        "        return 42;\n" ++
        "    }\n" ++
        "}\n";

    const rev2 = try db.setInput(file_id, source_r2, .low);
    try std.testing.expect(rev2.isAfter(rev1));

    // [1] Query `second_fn`: despite shifting down by > 50 lines and `item_tree` changing,
    // `second_fn`'s `def_signature` and `body_ast_proj` both backdate to `rev1`, so `typecheckBody` does NOT run!
    _ = try db.verifySastMir(def_second);
    try std.testing.expectEqual(@as(u64, 3), db.telemetry.countExecutions(.typecheck_body));
    try std.testing.expectEqual(@as(u64, 3), db.telemetry.countExecutions(.verify_sast_mir));

    // [2] Query `first_fn`: `def_signature` backdates to `rev1`, while `body_ast_proj` changes at `rev2`,
    // triggering `typecheckBody(def_first)`:
    _ = try db.verifySastMir(def_first);
    try std.testing.expectEqual(@as(u64, 4), db.telemetry.countExecutions(.typecheck_body));
    try std.testing.expectEqual(@as(u64, 4), db.telemetry.countExecutions(.verify_sast_mir));

    // [3] Query `def_impl`: its method signature is unchanged (`item_tree_sig_proj` backdates to `rev1`),
    // while its method body changed (`body_ast_proj` changes at `rev2`):
    _ = try db.verifySastMir(def_impl);
    try std.testing.expectEqual(@as(u64, 5), db.telemetry.countExecutions(.typecheck_body));
    try std.testing.expectEqual(@as(u64, 5), db.telemetry.countExecutions(.verify_sast_mir));

    try std.testing.expectEqual(
        rev1,
        db.getMemoHeader(QueryKey.forDef(.def_signature, def_first)).?.changed_at,
    );
    try std.testing.expectEqual(
        rev1,
        db.getMemoHeader(QueryKey.forDef(.def_signature, def_second)).?.changed_at,
    );
    try std.testing.expectEqual(
        rev1,
        db.getMemoHeader(QueryKey.forDef(.def_signature, def_impl)).?.changed_at,
    );
    try std.testing.expectEqual(
        rev1,
        db.getMemoHeader(QueryKey.forDef(.body_ast_proj, def_second)).?.changed_at,
    );
    try std.testing.expectEqual(
        rev2,
        db.getMemoHeader(QueryKey.forDef(.body_ast_proj, def_first)).?.changed_at,
    );
    try std.testing.expectEqual(
        rev2,
        db.getMemoHeader(QueryKey.forDef(.body_ast_proj, def_impl)).?.changed_at,
    );
}

// ------- Durability Fast-Path & Demotion Recomputation --------

test "test_query_db_durability_fast_path_and_green_path_durability_demotion" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const stdlib_file = FileId.fromInt(10);
    const workspace_file = FileId.fromInt(11);
    const stdlib_src = "pub fn min_i32(first_val: i32, second_val: i32): i32 { _ = second_val; return first_val; }\n";

    try db.setFilePackageId(stdlib_file, .std_core);
    _ = try db.setInput(stdlib_file, stdlib_src, .high);
    _ = try db.setInput(workspace_file, "pub fn main_entry(): i32 { return 1; }\n", .low);

    const stdlib_tree = try db.extractItemTree(stdlib_file);
    const stdlib_def = stdlib_tree.entries[0].def_id;
    _ = try db.verifySastMir(stdlib_def);

    const memo_r2 = db.getMemoHeader(QueryKey.forDef(.verify_sast_mir, stdlib_def)).?;
    try std.testing.expectEqual(Durability.high, memo_r2.min_durability);
    try std.testing.expect(memo_r2.is_pure_high_durability);

    // [1] Mutating `.low` durability `workspace_file` allows `stdlib_def` to skip edge traversal via fast-path:
    _ = try db.setInput(workspace_file, "pub fn main_entry(): i32 { return 2; }\n", .low);
    const fast_hits_before = db.telemetry.durability_fast_path_hits;
    _ = try db.verifySastMir(stdlib_def);
    try std.testing.expectEqual(fast_hits_before + 1, db.telemetry.durability_fast_path_hits);

    // [2] Demoting `stdlib_file` from `.high` to `.low` (with identical source text) forces Green Path walk
    // and updates `stdlib_def`'s `min_durability` from `.high` down to `.low`!
    const rev_demoted = try db.setInput(stdlib_file, stdlib_src, .low);
    _ = try db.verifySastMir(stdlib_def);

    const memo_demoted = db.getMemoHeader(QueryKey.forDef(.verify_sast_mir, stdlib_def)).?;
    try std.testing.expectEqual(rev_demoted, memo_demoted.verified_at);
    try std.testing.expectEqual(Durability.low, memo_demoted.min_durability);
    try std.testing.expect(!memo_demoted.is_pure_high_durability);

    // [3] Resetting telemetry zeroes all counters:
    db.telemetry.reset();
    try std.testing.expectEqual(@as(u64, 0), db.telemetry.green_hits);
    try std.testing.expectEqual(@as(u64, 0), db.telemetry.durability_fast_path_hits);
    try std.testing.expectEqual(@as(u64, 0), db.telemetry.early_cutoff_hits);
}

// --------- Cycle Recovery & Cooperative Cancellation ----------

test "test_query_db_dependency_cycle_detection_and_cooperative_cancellation" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(20);
    _ = try db.setInput(
        file_id,
        "pub fn alpha(val: i32): i32 { return val; }\npub fn beta(val: i32): i32 { return val; }\n",
        .low,
    );
    const tree = try db.extractItemTree(file_id);
    const def_alpha = tree.entries[0].def_id;

    // [1] Inject a mutual `.def_signature` cycle and verify clean stack unwinding:
    db.setCustomStageHook(injectDefSignatureCycleHook);
    try std.testing.expectError(error.DependencyCycle, db.verifySastMir(def_alpha));
    try std.testing.expectEqual(@as(usize, 0), db.active_stack.items.len);
    try std.testing.expectEqual(@as(usize, 0), db.in_flight_keys.count());
    try std.testing.expectEqual(@as(usize, 0), db.scratch_dep_edges.items.len);
    db.setCustomStageHook(null);

    // [2] Inject mid-query cancellation via `cancelDuringTypecheckHook`:
    db.setCustomStageHook(cancelDuringTypecheckHook);
    try std.testing.expectError(error.Canceled, db.verifySastMir(def_alpha));
    try std.testing.expect(db.isCanceled());
    try std.testing.expectError(error.Canceled, db.unwindIfCanceled());
    try std.testing.expectEqual(@as(usize, 0), db.active_stack.items.len);
    db.setCustomStageHook(null);

    // [3] Clear cancellation and verify full query completion:
    db.clearCancellation();
    try std.testing.expect(!db.isCanceled());
    try db.unwindIfCanceled();
    const sast_res = try db.verifySastMir(def_alpha);
    try std.testing.expect(sast_res.is_verified_sound);
}

// --------- Comprehensive ItemTree Extraction Coverage ---------

test "test_query_db_extract_item_tree_all_item_kinds_and_lookup_helpers" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(30);
    const all_items_src =
        "@cfg(target.os != \"plan9\");\n" ++
        "use cx/io.{Read, Write};\n" ++
        "pub const MAX_RETRY: usize = (16 + 4);\n" ++
        "pub type PortNum = u16;\n" ++
        "pub struct PacketHeader {\n    pub length: u32,\n}\n" ++
        "pub enum ConnectionState {\n    Idle,\n    Active(u32),\n}\n" ++
        "pub union PayloadWord {\n    raw_u64: u64,\n    raw_f64: f64,\n}\n" ++
        "pub trait Serializable {\n    fn encode(&self): u32;\n}\n" ++
        "impl Serializable for PacketHeader {\n    fn encode(&self): u32 {\n        return self.length;\n    }\n}\n" ++
        "impl Serializable for PortNum {\n    fn encode(&self): u32 {\n        return 0;\n    }\n}\n" ++
        "pub fn dispatch_packet(hdr: PacketHeader): u32 {\n    return hdr.length;\n}\n" ++
        "comptime {\n    let check_size = 1;\n}\n";

    _ = try db.setInput(file_id, all_items_src, .medium);
    const tree = try db.extractItemTree(file_id);
    try std.testing.expectEqual(@as(usize, 12), tree.entries.len);

    // Verify `ItemKind` categories, 4-tier `Visibility`, and extracted symbol names:
    try std.testing.expectEqual(ItemKind.file_cfg_decl, tree.entries[0].kind);
    try std.testing.expectEqualStrings("@cfg", tree.entries[0].name_text);
    try std.testing.expectEqual(corex.symbol_resolver.Visibility.private, tree.entries[0].visibility);

    try std.testing.expectEqual(ItemKind.use_decl, tree.entries[1].kind);
    try std.testing.expectEqualStrings("Write", tree.entries[1].name_text);
    try std.testing.expectEqual(corex.symbol_resolver.Visibility.private, tree.entries[1].visibility);

    try std.testing.expectEqual(ItemKind.const_decl, tree.entries[2].kind);
    try std.testing.expectEqualStrings("MAX_RETRY", tree.entries[2].name_text);
    try std.testing.expectEqual(corex.symbol_resolver.Visibility.public, tree.entries[2].visibility);

    try std.testing.expectEqual(ItemKind.type_alias_decl, tree.entries[3].kind);
    try std.testing.expectEqualStrings("PortNum", tree.entries[3].name_text);

    try std.testing.expectEqual(ItemKind.struct_decl, tree.entries[4].kind);
    try std.testing.expectEqualStrings("PacketHeader", tree.entries[4].name_text);

    try std.testing.expectEqual(ItemKind.enum_decl, tree.entries[5].kind);
    try std.testing.expectEqualStrings("ConnectionState", tree.entries[5].name_text);

    try std.testing.expectEqual(ItemKind.union_decl, tree.entries[6].kind);
    try std.testing.expectEqualStrings("PayloadWord", tree.entries[6].name_text);

    try std.testing.expectEqual(ItemKind.trait_decl, tree.entries[7].kind);
    try std.testing.expectEqualStrings("Serializable", tree.entries[7].name_text);

    try std.testing.expectEqual(ItemKind.impl_decl, tree.entries[8].kind);
    try std.testing.expectEqualStrings("Serializable for PacketHeader", tree.entries[8].name_text);

    try std.testing.expectEqual(ItemKind.impl_decl, tree.entries[9].kind);
    try std.testing.expectEqualStrings("Serializable for PortNum", tree.entries[9].name_text);

    try std.testing.expectEqual(ItemKind.fn_decl, tree.entries[10].kind);
    try std.testing.expectEqualStrings("dispatch_packet", tree.entries[10].name_text);

    try std.testing.expectEqual(ItemKind.extern_block, tree.entries[11].kind);
    try std.testing.expectEqualStrings("comptime", tree.entries[11].name_text);

    // Verify `ItemTree.findByName` and `ItemTree.getEntry`:
    const found_fn = tree.findByName("dispatch_packet").?;
    try std.testing.expectEqual(tree.entries[10].def_id, found_fn.def_id);
    try std.testing.expect(tree.findByName("non_existent_symbol") == null);
    try std.testing.expect(tree.getEntry(DefId.init(FileId.fromInt(99), 0)) == null);
}

// -------- Phase 5 Stages 10..13 & Config Invalidation ---------

test "test_query_db_phase5_stages_10_to_13_and_sibling_body_hir_mir_firewall" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(50);
    const source_v1 =
        \\pub const BASE_OFFSET: i64 = 12 * 3;
        \\
        \\pub fn upstream_helper(val: i64): i64 {
        \\    return val + 1;
        \\}
        \\
        \\pub fn stable_worker(seed: i64): i64 {
        \\    return (seed * 2) + BASE_OFFSET;
        \\}
    ;

    _ = try db.setInput(file_id, source_v1, .low);
    const tree_v1 = try db.extractItemTree(file_id);
    const const_def = tree_v1.findByName("BASE_OFFSET").?.def_id;
    const helper_def = tree_v1.findByName("upstream_helper").?.def_id;
    const worker_def = tree_v1.findByName("stable_worker").?.def_id;

    // [1] Stage 10 (`lowerDefHir`), Stage 11 (`buildDefMir`), Stage 12 (`evalComptimeDef`),
    // and Stage 13 (`optimizeMirModule` in both `--dev` and `--release`):
    const worker_hir_v1 = try db.lowerDefHir(worker_def);
    try std.testing.expect(worker_hir_v1.nodes.len > 0);
    try std.testing.expect(!db.getHirDiagnostics(worker_def).?.hasErrors());

    const worker_mir_v1 = (try db.buildDefMir(worker_def)).?;
    try std.testing.expect(worker_mir_v1.blocks.items.len >= 1);
    try std.testing.expect(!db.getMirDiagnostics(worker_def).?.hasErrors());

    const const_eval = try db.evalComptimeDef(const_def);
    try std.testing.expect(!const_eval.has_errors);
    try std.testing.expectEqual(@as(i128, 36), const_eval.value.int_val);

    const dev_mod = try db.optimizeMirModule(file_id, false);
    const rel_mod = try db.optimizeMirModule(file_id, true);
    try std.testing.expect(dev_mod.findBodyByName(&db.interner, "stable_worker") != null);
    try std.testing.expect(rel_mod.findBodyByName(&db.interner, "stable_worker") != null);
    try std.testing.expect(!db.getOptimizedMirDiagnostics(file_id, false).?.hasErrors());
    try std.testing.expect(!db.getOptimizedMirDiagnostics(file_id, true).?.hasErrors());

    const hir_execs_before = db.telemetry.countExecutions(.lower_def_hir);
    const mir_execs_before = db.telemetry.countExecutions(.build_def_mir);

    // [2] Edit ONLY `upstream_helper`'s body (adding extra statements shifting file-level AST/token IDs)
    // while keeping all item signatures and `stable_worker`'s body unchanged:
    const source_v2 =
        \\pub const BASE_OFFSET: i64 = 12 * 3;
        \\
        \\pub fn upstream_helper(val: i64): i64 {
        \\    let step_one = val + 10;
        \\    let step_two = step_one * 2;
        \\    let step_three = step_two - 9;
        \\    return step_three;
        \\}
        \\
        \\pub fn stable_worker(seed: i64): i64 {
        \\    return (seed * 2) + BASE_OFFSET;
        \\}
    ;

    _ = try db.setInput(file_id, source_v2, .low);

    // Querying `stable_worker` at Stage 11 MUST hit the Green Path without re-running `lowerDefHir` or `buildDefMir`:
    const worker_mir_v2 = (try db.buildDefMir(worker_def)).?;
    try std.testing.expect(worker_mir_v2.blocks.items.len >= 1);
    try std.testing.expectEqual(hir_execs_before, db.telemetry.countExecutions(.lower_def_hir));
    try std.testing.expectEqual(mir_execs_before, db.telemetry.countExecutions(.build_def_mir));

    // Meanwhile, querying `upstream_helper` DOES lower its newly modified body cleanly:
    const helper_mir_v2 = (try db.buildDefMir(helper_def)).?;
    try std.testing.expect(helper_mir_v2.blocks.items.len >= 1);
    try std.testing.expectEqual(hir_execs_before + 1, db.telemetry.countExecutions(.lower_def_hir));
    try std.testing.expectEqual(mir_execs_before + 1, db.telemetry.countExecutions(.build_def_mir));
}

test "test_query_db_phase5_target_layout_step_limit_and_embed_sandbox_invalidation" {
    const allocator = std.testing.allocator;
    var db = try CompilerDb.init(allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(51);
    const source =
        \\pub const PTR_BYTES: usize = @size_of[&u8]();
        \\
        \\pub comptime fn spin_steps(limit: i64): i64 {
        \\    var idx: i64 = 0;
        \\    var acc: i64 = 0;
        \\    while idx < limit {
        \\        acc += 1;
        \\        idx += 1;
        \\    }
        \\    return acc;
        \\}
        \\
        \\pub const LOOP_WORK: i64 = spin_steps(40);
        \\pub const ASSET_LEN: usize = @embed_bytes("assets/version.bin").len();
    ;

    var vfs_v1: std.StringHashMapUnmanaged([]const u8) = .empty;
    defer vfs_v1.deinit(allocator);
    try vfs_v1.put(allocator, "assets/version.bin", "v10");

    db.setTargetLayout(corex.TargetLayout.NATIVE_64);
    db.setEmbedSandbox(null, &vfs_v1);
    _ = try db.setInput(file_id, source, .low);

    const tree = try db.extractItemTree(file_id);
    const ptr_def = tree.findByName("PTR_BYTES").?.def_id;
    const loop_def = tree.findByName("LOOP_WORK").?.def_id;
    const asset_def = tree.findByName("ASSET_LEN").?.def_id;

    // [1] Initial evaluation under `NATIVE_64`, generous step limit, and 3-byte VFS payload:
    const ptr_nat = try db.evalComptimeDef(ptr_def);
    try std.testing.expect(!ptr_nat.has_errors);
    try std.testing.expectEqual(@as(i128, 8), ptr_nat.value.int_val);

    const loop_ok = try db.evalComptimeDef(loop_def);
    try std.testing.expect(!loop_ok.has_errors);
    try std.testing.expectEqual(@as(i128, 40), loop_ok.value.int_val);

    const asset_v1 = try db.evalComptimeDef(asset_def);
    try std.testing.expect(!asset_v1.has_errors);
    try std.testing.expectEqual(@as(i128, 3), asset_v1.value.int_val);

    // [2] Switching `setTargetLayout(.WASM32)` invalidates `PTR_BYTES` (`8 -> 4`):
    db.setTargetLayout(corex.TargetLayout.WASM32);
    const ptr_wasm = try db.evalComptimeDef(ptr_def);
    try std.testing.expect(!ptr_wasm.has_errors);
    try std.testing.expectEqual(@as(i128, 4), ptr_wasm.value.int_val);

    // [3] Tightening `setComptimeStepLimit(12)` invalidates `LOOP_WORK` and triggers `E0501`:
    db.setComptimeStepLimit(12);
    const loop_trapped = try db.evalComptimeDef(loop_def);
    try std.testing.expect(loop_trapped.has_errors);
    const ct_sink = db.getComptimeDiagnostics(loop_def).?;
    try std.testing.expect(ct_sink.hasErrors());
    try std.testing.expectEqual(
        corex.DiagnosticCode.e0501_comptime_step_limit_exceeded,
        ct_sink.diagnostics.items[0].code,
    );

    // [4] Updating `setEmbedSandbox` with a 7-byte payload invalidates `ASSET_LEN` (`3 -> 7`):
    db.setComptimeStepLimit(100_000);
    var vfs_v2: std.StringHashMapUnmanaged([]const u8) = .empty;
    defer vfs_v2.deinit(allocator);
    try vfs_v2.put(allocator, "assets/version.bin", "v20-rc1");
    db.setEmbedSandbox(null, &vfs_v2);

    const asset_v2 = try db.evalComptimeDef(asset_def);
    try std.testing.expect(!asset_v2.has_errors);
    try std.testing.expectEqual(@as(i128, 7), asset_v2.value.int_val);
}

test "test_query_db_stages_10_to_13_pool_order_independent_fingerprints" {
    const allocator = std.testing.allocator;
    const file_id = FileId.fromInt(1);

    const rev1_src =
        "pub fn preamble(seed: i64): i64 { return seed; }\n" ++
        "pub const FACTOR: i64 = 12;\n" ++
        "pub fn helper(val: i64): i64 { return val + FACTOR; }\n" ++
        "pub fn entry_calc(seed: i64): i64 {\n" ++
        "    let transient_a: f64? = .Some(1.5);\n" ++
        "    _ = transient_a;\n" ++
        "    return helper(seed);\n" ++
        "}\n";
    const rev2_src =
        "pub fn preamble(seed: i64): i64 {\n" ++
        "    let bumped = (seed + 1) * 2;\n" ++
        "    return bumped - 1;\n" ++
        "}\n" ++
        "pub const FACTOR: i64 = 25;\n" ++
        "pub fn helper(val: i64): i64 { return val + FACTOR; }\n" ++
        "pub fn entry_calc(seed: i64): i64 {\n" ++
        "    let opt_seed: i64? = .Some(seed);\n" ++
        "    let unwrapped = opt_seed orelse return 0;\n" ++
        "    return helper(unwrapped);\n" ++
        "}\n";

    var inc_db = try CompilerDb.init(allocator);
    defer inc_db.deinit();
    _ = try inc_db.setInput(file_id, rev1_src, .low);
    _ = try inc_db.evalComptimeDef(DefId.init(file_id, 1));
    _ = try inc_db.optimizeMirModule(file_id, false);

    // Mutate `inc_db` to `rev2_src` after preceding `preamble` shifted AST node indices and pools interned `rev1_src`:
    _ = try inc_db.setInput(file_id, rev2_src, .low);

    var scratch_db = try CompilerDb.init(allocator);
    defer scratch_db.deinit();
    _ = try scratch_db.setInput(file_id, rev2_src, .low);

    const inc_eval = try inc_db.evalComptimeDef(DefId.init(file_id, 1));
    const scr_eval = try scratch_db.evalComptimeDef(DefId.init(file_id, 1));
    try std.testing.expect(
        Fingerprint128.eql(inc_eval.value_fingerprint, scr_eval.value_fingerprint),
    );
    try std.testing.expectEqual(@as(i128, 25), inc_eval.value.int_val);
    try std.testing.expectEqual(inc_eval.value.int_val, scr_eval.value.int_val);

    var item_ord: u12 = 0;
    while (item_ord < 4) : (item_ord += 1) {
        const def_id = DefId.init(file_id, item_ord);
        const inc_hir_hdr = try inc_db.fetchQuery(QueryKey.forDef(.lower_def_hir, def_id));
        const scr_hir_hdr = try scratch_db.fetchQuery(QueryKey.forDef(.lower_def_hir, def_id));
        try std.testing.expect(
            Fingerprint128.eql(inc_hir_hdr.output_fingerprint, scr_hir_hdr.output_fingerprint),
        );

        const inc_mir_art = try inc_db.buildDefMirArtifact(def_id);
        const scr_mir_art = try scratch_db.buildDefMirArtifact(def_id);
        try std.testing.expect(
            Fingerprint128.eql(inc_mir_art.mir_fingerprint, scr_mir_art.mir_fingerprint),
        );
    }

    for ([2]bool{ false, true }) |is_release| {
        const inc_opt = try inc_db.optimizeMirModule(file_id, is_release);
        const scr_opt = try scratch_db.optimizeMirModule(file_id, is_release);
        try std.testing.expectEqual(inc_opt.fingerprint, scr_opt.fingerprint);
        try std.testing.expectEqual(inc_opt.bodies.items.len, scr_opt.bodies.items.len);
    }
}

test "test_query_db_comptime_derive_impl_methods_memo_isolation_and_invalidation" {
    const allocator = std.testing.allocator;
    const file_id = FileId.fromInt(1);

    const rev1_src =
        "@derive(Equatable, Hash, Clone)\n" ++
        "pub struct Pt {\n" ++
        "    pub px: i64,\n" ++
        "    pub py: i64,\n" ++
        "}\n" ++
        "pub struct Counter {\n" ++
        "    pub count: i64,\n" ++
        "}\n" ++
        "impl Counter {\n" ++
        "    pub fn plus_one(&self): i64 {\n" ++
        "        return self.count + 1;\n" ++
        "    }\n" ++
        "    @inline(always)\n" ++
        "    pub fn plus_ten(&self): i64 {\n" ++
        "        return self.count + 10;\n" ++
        "    }\n" ++
        "    pub fn id_val[T](&self, item: T): T {\n" ++
        "        _ = self;\n" ++
        "        return item;\n" ++
        "    }\n" ++
        "}\n" ++
        "pub fn eval_impl_and_derive(): i64 {\n" ++
        "    let pa = Pt { px: 4, py: 8 };\n" ++
        "    let pb = pa.clone();\n" ++
        "    let eq_score: i64 = if pa == pb and pa.hash() == pb.hash() { 100 } else { 0 };\n" ++
        "    let ctr = Counter { count: 5 };\n" ++
        "    return eq_score + ctr.plus_one() + ctr.plus_one() + ctr.plus_ten();\n" ++
        "}\n" ++
        "pub const TOTAL: i64 = eval_impl_and_derive();\n" ++
        "pub fn runtime_entry(seed: i64): i64 {\n" ++
        "    let ctr = Counter { count: seed };\n" ++
        "    return ctr.plus_ten() + ctr.id_val(7);\n" ++
        "}\n";

    const rev2_src =
        "@derive(Equatable, Hash, Clone)\n" ++
        "pub struct Pt {\n" ++
        "    pub px: i64,\n" ++
        "    pub py: i64,\n" ++
        "}\n" ++
        "pub struct Counter {\n" ++
        "    pub count: i64,\n" ++
        "}\n" ++
        "impl Counter {\n" ++
        "    pub fn plus_one(&self): i64 {\n" ++
        "        return self.count + 2;\n" ++
        "    }\n" ++
        "    @inline(always)\n" ++
        "    pub fn plus_ten(&self): i64 {\n" ++
        "        return self.count + 10;\n" ++
        "    }\n" ++
        "    pub fn id_val[T](&self, item: T): T {\n" ++
        "        _ = self;\n" ++
        "        return item;\n" ++
        "    }\n" ++
        "}\n" ++
        "pub fn eval_impl_and_derive(): i64 {\n" ++
        "    let pa = Pt { px: 4, py: 8 };\n" ++
        "    let pb = pa.clone();\n" ++
        "    let eq_score: i64 = if pa == pb and pa.hash() == pb.hash() { 100 } else { 0 };\n" ++
        "    let ctr = Counter { count: 5 };\n" ++
        "    return eq_score + ctr.plus_one() + ctr.plus_one() + ctr.plus_ten();\n" ++
        "}\n" ++
        "pub const TOTAL: i64 = eval_impl_and_derive();\n" ++
        "pub fn runtime_entry(seed: i64): i64 {\n" ++
        "    let ctr = Counter { count: seed };\n" ++
        "    return ctr.plus_ten() + ctr.id_val(7);\n" ++
        "}\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();
    _ = try db.setInput(file_id, rev1_src, .low);

    // [1] Evaluate `TOTAL` (`DefId` ordinal 4): `100 + 6 + 6 + 15 = 127` with zero errors:
    const total_rev1 = try db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!total_rev1.has_errors);
    try std.testing.expectEqual(@as(i128, 127), total_rev1.value.int_val);

    // [2] Optimize module in `--dev` and `--release` (`D1` `@inline(always)` + `D5` generic `impl` method):
    const dev_opt = try db.optimizeMirModule(file_id, false);
    const rel_opt = try db.optimizeMirModule(file_id, true);
    try std.testing.expect(dev_opt.bodies.items.len > 0);
    try std.testing.expect(rel_opt.bodies.items.len > 0);
    try std.testing.expectEqual(@as(u32, 0), db.getOptimizedMirDiagnostics(file_id, false).?.error_count);
    try std.testing.expectEqual(@as(u32, 0), db.getOptimizedMirDiagnostics(file_id, true).?.error_count);

    // [3] Editing `Counter.plus_one` (`+ 1` -> `+ 2`) invalidates `PureCallMemoCache` (`127 -> 129`):
    _ = try db.setInput(file_id, rev2_src, .low);
    const total_rev2 = try db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!total_rev2.has_errors);
    try std.testing.expectEqual(@as(i128, 129), total_rev2.value.int_val);
}

test "test_query_db_incremental_default_and_named_arg_callee_signature_invalidation" {
    const allocator = std.testing.allocator;
    const file_id = FileId.fromInt(1);

    const rev1_src =
        "pub fn compute(first_arg: i32, second_arg: i32 = 5): i32 => first_arg * 10 + second_arg;\n" ++
        "pub fn caller_pos(): i32 => compute(2);\n" ++
        "pub fn caller_named(): i32 => compute(first_arg: 2, second_arg: 3);\n" ++
        "pub const POS_VAL: i32 = caller_pos();\n" ++
        "pub const NAMED_VAL: i32 = caller_named();\n";

    // Revision 2: only `second_arg`'s default expression changes (`5` -> `6`):
    const rev2_src =
        "pub fn compute(first_arg: i32, second_arg: i32 = 6): i32 => first_arg * 10 + second_arg;\n" ++
        "pub fn caller_pos(): i32 => compute(2);\n" ++
        "pub fn caller_named(): i32 => compute(first_arg: 2, second_arg: 3);\n" ++
        "pub const POS_VAL: i32 = caller_pos();\n" ++
        "pub const NAMED_VAL: i32 = caller_named();\n";

    // Revision 3: parameter order swaps `(first_arg, second_arg)` -> `(second_arg, first_arg = 6)`:
    const rev3_src =
        "pub fn compute(second_arg: i32, first_arg: i32 = 6): i32 => first_arg * 10 + second_arg;\n" ++
        "pub fn caller_pos(): i32 => compute(2);\n" ++
        "pub fn caller_named(): i32 => compute(first_arg: 2, second_arg: 3);\n" ++
        "pub const POS_VAL: i32 = caller_pos();\n" ++
        "pub const NAMED_VAL: i32 = caller_named();\n";

    var db = try CompilerDb.init(allocator);
    defer db.deinit();

    // [1] Revision 1 baseline (`compute(2) == 25`, `compute(first_arg: 2, second_arg: 3) == 23`):
    _ = try db.setInput(file_id, rev1_src, .low);
    const pos_r1 = try db.evalComptimeDef(DefId.init(file_id, 3));
    const named_r1 = try db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!pos_r1.has_errors);
    try std.testing.expect(!named_r1.has_errors);
    try std.testing.expectEqual(@as(i128, 25), pos_r1.value.int_val);
    try std.testing.expectEqual(@as(i128, 23), named_r1.value.int_val);

    const mir_pos_fp_r1 = (try db.buildDefMirArtifact(DefId.init(file_id, 1))).mir_fingerprint;
    const mir_named_fp_r1 = (try db.buildDefMirArtifact(DefId.init(file_id, 2))).mir_fingerprint;

    // [2] Revision 2 (`second_arg: i32 = 5` -> `6`) invalidates `caller_pos` MIR & `POS_VAL` (`25` -> `26`):
    _ = try db.setInput(file_id, rev2_src, .low);
    const pos_r2 = try db.evalComptimeDef(DefId.init(file_id, 3));
    const named_r2 = try db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!pos_r2.has_errors);
    try std.testing.expect(!named_r2.has_errors);
    try std.testing.expectEqual(@as(i128, 26), pos_r2.value.int_val);
    try std.testing.expectEqual(@as(i128, 23), named_r2.value.int_val);

    const mir_pos_fp_r2 = (try db.buildDefMirArtifact(DefId.init(file_id, 1))).mir_fingerprint;
    const mir_named_fp_r2 = (try db.buildDefMirArtifact(DefId.init(file_id, 2))).mir_fingerprint;
    try std.testing.expect(!Fingerprint128.eql(mir_pos_fp_r1, mir_pos_fp_r2));
    try std.testing.expect(Fingerprint128.eql(mir_named_fp_r1, mir_named_fp_r2));

    // [3] Revision 3 (`(first_arg, second_arg)` -> `(second_arg, first_arg = 6)`) reorders `caller_named` MIR & updates `POS_VAL` (`62`),
    // while `caller_pos` (`compute(2)` -> `compute(2, 6)`) hits early-cutoff (`mir_pos_fp_r2 == mir_pos_fp_r3`):
    _ = try db.setInput(file_id, rev3_src, .low);
    const pos_r3 = try db.evalComptimeDef(DefId.init(file_id, 3));
    const named_r3 = try db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!pos_r3.has_errors);
    try std.testing.expect(!named_r3.has_errors);
    try std.testing.expectEqual(@as(i128, 62), pos_r3.value.int_val);
    try std.testing.expectEqual(@as(i128, 23), named_r3.value.int_val);

    const mir_pos_fp_r3 = (try db.buildDefMirArtifact(DefId.init(file_id, 1))).mir_fingerprint;
    const mir_named_fp_r3 = (try db.buildDefMirArtifact(DefId.init(file_id, 2))).mir_fingerprint;
    try std.testing.expect(Fingerprint128.eql(mir_pos_fp_r2, mir_pos_fp_r3));
    try std.testing.expect(!Fingerprint128.eql(mir_named_fp_r2, mir_named_fp_r3));

    const rev4_src =
        \\pub fn compute(second_arg: i32, first_arg: i32 = second_arg + 5): i32 => first_arg * 10 + second_arg;
        \\pub fn caller_pos(): i32 => compute(2);
        \\pub fn caller_named(): i32 => compute(second_arg: 3, first_arg: 2);
        \\pub const POS_VAL: i32 = caller_pos();
        \\pub const NAMED_VAL: i32 = caller_named();
    ;
    _ = try db.setInput(file_id, rev4_src, .low);
    const pos_r4 = try db.evalComptimeDef(DefId.init(file_id, 3));
    try std.testing.expect(!pos_r4.has_errors);
    try std.testing.expectEqual(@as(i128, 72), pos_r4.value.int_val);
    const mir_pos_fp_r4 = (try db.buildDefMirArtifact(DefId.init(file_id, 1))).mir_fingerprint;
    try std.testing.expect(!Fingerprint128.eql(mir_pos_fp_r3, mir_pos_fp_r4));

    // [4] Cross-file `getExternalFileSyntaxView` records `parseCst(target_file)` and invalidates callers on default edit:
    const lib_fid = FileId.fromInt(10);
    const app_fid = FileId.fromInt(11);
    _ = try db.setInput(lib_fid, "pub fn remote_add(base: i32, delta: i32 = 5): i32 => base + delta;\n", .low);
    try db.registerRootModule("remote_lib", lib_fid);
    _ = try db.setInput(
        app_fid,
        "use remote_lib.remote_add;\npub const REMOTE_SUM: i32 = remote_add(10);\n",
        .low,
    );
    const remote_r1 = try db.evalComptimeDef(DefId.init(app_fid, 1));
    try std.testing.expect(!remote_r1.has_errors);
    try std.testing.expectEqual(@as(i128, 15), remote_r1.value.int_val);

    _ = try db.setInput(lib_fid, "pub fn remote_add(base: i32, delta: i32 = 9): i32 => base + delta;\n", .low);
    const remote_r2 = try db.evalComptimeDef(DefId.init(app_fid, 1));
    try std.testing.expect(!remote_r2.has_errors);
    try std.testing.expectEqual(@as(i128, 19), remote_r2.value.int_val);
}

test "test_query_db_incremental_body_edit_ast_rebase_on_named_and_default_calls" {
    const allocator = std.testing.allocator;
    const file_id = FileId.fromInt(21);

    const rev1_src =
        "pub const SCALE_FACTOR: i64 = 6 * 7;\n" ++
        "pub fn add_offset(val: i64, offset: i64 = val + 2): i64 => val + offset;\n" ++
        "pub fn self_step(flag: bool, bonus: i64 = 3 + 4): i64 {\n" ++
        "    if flag { return self_step(false); }\n" ++
        "    return bonus;\n" ++
        "}\n" ++
        "pub fn worker(input_val: i64): i64 {\n" ++
        "    return add_offset(offset: SCALE_FACTOR, val: input_val) + add_offset(input_val) + self_step(true);\n" ++
        "}\n" ++
        "pub const RESULT_VAL: i64 = worker(10);\n";

    // Body-only edit on `SCALE_FACTOR` shifts all downstream AST indices by `-2` while `resolveSignatures` hits Early Cutoff:
    const rev2_src =
        "pub const SCALE_FACTOR: i64 = 19;\n" ++
        "pub fn add_offset(val: i64, offset: i64 = val + 2): i64 => val + offset;\n" ++
        "pub fn self_step(flag: bool, bonus: i64 = 3 + 4): i64 {\n" ++
        "    if flag { return self_step(false); }\n" ++
        "    return bonus;\n" ++
        "}\n" ++
        "pub fn worker(input_val: i64): i64 {\n" ++
        "    return add_offset(offset: SCALE_FACTOR, val: input_val) + add_offset(input_val) + self_step(true);\n" ++
        "}\n" ++
        "pub const RESULT_VAL: i64 = worker(10);\n";

    var inc_db = try CompilerDb.init(allocator);
    defer inc_db.deinit();

    _ = try inc_db.setInput(file_id, rev1_src, .low);
    const r1_eval = try inc_db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!r1_eval.has_errors);
    try std.testing.expectEqual(@as(i128, (10 + 42) + (10 + 12) + 7), r1_eval.value.int_val);

    _ = try inc_db.setInput(file_id, rev2_src, .low);
    const inc_hir = try inc_db.lowerDefHir(DefId.init(file_id, 3));
    const inc_eval = try inc_db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expect(!inc_eval.has_errors);
    try std.testing.expectEqual(@as(i128, (10 + 19) + (10 + 12) + 7), inc_eval.value.int_val);

    var fresh_db = try CompilerDb.init(allocator);
    defer fresh_db.deinit();
    _ = try fresh_db.setInput(file_id, rev2_src, .low);
    const fresh_hir = try fresh_db.lowerDefHir(DefId.init(file_id, 3));
    const fresh_eval = try fresh_db.evalComptimeDef(DefId.init(file_id, 4));
    try std.testing.expectEqual(fresh_hir.nodes.len, inc_hir.nodes.len);
    try std.testing.expectEqual(fresh_eval.value.int_val, inc_eval.value.int_val);
}

test "test_query_db_incremental_builtin_nominal_struct_lit_typed_fingerprint_parity" {
    const allocator = std.testing.allocator;
    const file_id = FileId.fromInt(22);

    const rev1_src =
        "pub fn with_cancel(val: i64): i64 {\n" ++
        "    let active_flag: u64 = 11;\n" ++
        "    let active_tok = CancelToken { flag_ptr: &raw active_flag };\n" ++
        "    return with context.cancel_token = active_tok {\n" ++
        "        let fp = context.cancel_token.flag_ptr;\n" ++
        "        let tv: i64 = if fp.is_null() => 0_i64 else unsafe { fp.* as% i64 };\n" ++
        "        val + tv\n" ++
        "    };\n" ++
        "}\n";

    // Prepending an item shifts `with_cancel` from `DefId(22, 0)` to `DefId(22, 1)` after `CancelToken` is already cached in prelude:
    const rev2_src =
        "pub const EXTRA_CONST: i64 = 5;\n" ++
        "pub fn with_cancel(val: i64): i64 {\n" ++
        "    let active_flag: u64 = 11;\n" ++
        "    let active_tok = CancelToken { flag_ptr: &raw active_flag };\n" ++
        "    return with context.cancel_token = active_tok {\n" ++
        "        let fp = context.cancel_token.flag_ptr;\n" ++
        "        let tv: i64 = if fp.is_null() => 0_i64 else unsafe { fp.* as% i64 };\n" ++
        "        val + tv\n" ++
        "    };\n" ++
        "}\n";

    var inc_db = try CompilerDb.init(allocator);
    defer inc_db.deinit();
    _ = try inc_db.setInput(file_id, rev1_src, .low);
    _ = try inc_db.typecheckBody(DefId.init(file_id, 0));

    _ = try inc_db.setInput(file_id, rev2_src, .low);
    const inc_typed = try inc_db.typecheckBody(DefId.init(file_id, 1));

    var fresh_db = try CompilerDb.init(allocator);
    defer fresh_db.deinit();
    _ = try fresh_db.setInput(file_id, rev2_src, .low);
    const fresh_typed = try fresh_db.typecheckBody(DefId.init(file_id, 1));

    try std.testing.expect(Fingerprint128.eql(fresh_typed.typed_fingerprint, inc_typed.typed_fingerprint));
}

test "test_query_db_durability_transition_and_repeated_resolve_e0218_parity" {
    const allocator = std.testing.allocator;
    const core_fid = FileId.fromInt(23);
    const app_fid = FileId.fromInt(24);
    const core_stub = "pub fn word_bytes(): i32 => 8;\n";
    const src_v1 = "use core.word_bytes;\npub fn probe_a(): i32 => 1;\n";
    const src_v2 = "use core.word_bytes;\npub fn probe_b(): i32 => 2;\n";

    var inc_db = try CompilerDb.init(allocator);
    defer inc_db.deinit();
    _ = try inc_db.setInput(core_fid, core_stub, .high);
    try inc_db.registerRootModule("core", core_fid);
    try inc_db.registerRootModule("cx", core_fid);

    _ = try inc_db.setInput(app_fid, src_v1, .low);
    try std.testing.expectEqual(@as(u32, 1), (try inc_db.resolveSignatures(app_fid)).error_count);

    // Privilege upgrade to `.high` suppresses `E0218` on identical source text:
    _ = try inc_db.setInput(app_fid, src_v1, .high);
    try std.testing.expectEqual(@as(u32, 0), (try inc_db.resolveSignatures(app_fid)).error_count);

    // Downgrade back to `.low` and signature edit must emit exactly `1` `E0218` without accumulating stale imports:
    _ = try inc_db.setInput(app_fid, src_v1, .low);
    try std.testing.expectEqual(@as(u32, 1), (try inc_db.resolveSignatures(app_fid)).error_count);
    _ = try inc_db.setInput(app_fid, src_v2, .low);
    const inc_sigs = try inc_db.resolveSignatures(app_fid);
    try std.testing.expectEqual(@as(u32, 1), inc_sigs.error_count);

    var fresh_db = try CompilerDb.init(allocator);
    defer fresh_db.deinit();
    _ = try fresh_db.setInput(core_fid, core_stub, .high);
    try fresh_db.registerRootModule("core", core_fid);
    try fresh_db.registerRootModule("cx", core_fid);
    _ = try fresh_db.setInput(app_fid, src_v2, .low);
    const fresh_sigs = try fresh_db.resolveSignatures(app_fid);

    try std.testing.expectEqual(fresh_sigs.error_count, inc_sigs.error_count);
    try std.testing.expect(Fingerprint128.eql(fresh_sigs.signatures_fingerprint, inc_sigs.signatures_fingerprint));
}

test "test_query_db_root_cx_qualified_path_and_signature_rerun_default_sast_parity" {
    const allocator = std.testing.allocator;
    const core_fid = FileId.fromInt(25);
    const app_fid = FileId.fromInt(26);
    const core_stub = "pub fn word_bytes(): i64 => 8;\n";

    const rev1_src =
        "use cx.word_bytes;\n" ++
        "pub const SCALE_FACTOR: i64 = 6 * 7;\n" ++
        "pub fn leaf_helper(val: i64): i64 => val * 3 + 1;\n" ++
        "pub fn add_offset(val: i64, offset: i64 = val + 2): i64 => val + offset;\n" ++
        "pub fn worker(input_val: i64): i64 {\n" ++
        "    return cx.word_bytes() + leaf_helper(SCALE_FACTOR) + add_offset(input_val);\n" ++
        "}\n";

    const rev2_src =
        "pub const SCALE_FACTOR: i64 = 19;\n" ++
        "pub fn leaf_helper(val: i64): i64 => (val & 63) + 1;\n" ++
        "pub fn add_offset(val: i64, offset: i64 = val + 2): i64 => val + offset;\n" ++
        "pub fn worker(input_val: i64): i64 {\n" ++
        "    return cx.word_bytes() + leaf_helper(SCALE_FACTOR) + add_offset(input_val);\n" ++
        "}\n";

    var inc_db = try CompilerDb.init(allocator);
    defer inc_db.deinit();
    _ = try inc_db.setInput(core_fid, core_stub, .high);
    try inc_db.registerRootModule("core", core_fid);
    try inc_db.registerRootModule("cx", core_fid);

    _ = try inc_db.setInput(app_fid, rev1_src, .low);
    _ = try inc_db.lowerDefHir(DefId.init(app_fid, 3));
    _ = try inc_db.verifySastMir(DefId.init(app_fid, 3));

    // Toggle durability `.low` -> `.high` -> `.low` and switch to `rev2_src` (no `use cx.mem;`, shrunk `const`, updated callee):
    _ = try inc_db.setInput(app_fid, rev1_src, .high);
    _ = try inc_db.resolveSignatures(app_fid);
    _ = try inc_db.setInput(app_fid, rev2_src, .low);

    const inc_typed = try inc_db.typecheckBody(DefId.init(app_fid, 3));
    const inc_hir = try inc_db.lowerDefHir(DefId.init(app_fid, 3));
    const inc_sast = try inc_db.verifySastMir(DefId.init(app_fid, 3));

    var fresh_db = try CompilerDb.init(allocator);
    defer fresh_db.deinit();
    _ = try fresh_db.setInput(core_fid, core_stub, .high);
    try fresh_db.registerRootModule("core", core_fid);
    try fresh_db.registerRootModule("cx", core_fid);
    _ = try fresh_db.setInput(app_fid, rev2_src, .low);

    const fresh_typed = try fresh_db.typecheckBody(DefId.init(app_fid, 3));
    const fresh_hir = try fresh_db.lowerDefHir(DefId.init(app_fid, 3));
    const fresh_sast = try fresh_db.verifySastMir(DefId.init(app_fid, 3));

    try std.testing.expect(Fingerprint128.eql(fresh_typed.typed_fingerprint, inc_typed.typed_fingerprint));
    try std.testing.expectEqual(fresh_hir.countNodes(), inc_hir.countNodes());
    try std.testing.expect(Fingerprint128.eql(fresh_sast.sast_fingerprint, inc_sast.sast_fingerprint));

    // Re-inserting `use cx.mem;` shifts `DefId(app_fid, 0)` from `.const_decl` back to `.use_decl`;
    // verify stale `def_to_symbol` keys are pruned so all `DefSignatureArtifact` fingerprints match a fresh DB:
    _ = try inc_db.setInput(app_fid, rev1_src, .low);
    var fresh_rev1_db = try CompilerDb.init(allocator);
    defer fresh_rev1_db.deinit();
    _ = try fresh_rev1_db.setInput(core_fid, core_stub, .high);
    try fresh_rev1_db.registerRootModule("core", core_fid);
    try fresh_rev1_db.registerRootModule("cx", core_fid);
    _ = try fresh_rev1_db.setInput(app_fid, rev1_src, .low);

    const inc_items = try inc_db.extractItemTree(app_fid);
    const fresh_items = try fresh_rev1_db.extractItemTree(app_fid);
    try std.testing.expectEqual(fresh_items.entries.len, inc_items.entries.len);
    for (fresh_items.entries, 0..) |fresh_entry, i| {
        const inc_def_sig = try inc_db.getDefSignature(inc_items.entries[i].def_id);
        const fresh_def_sig = try fresh_rev1_db.getDefSignature(fresh_entry.def_id);
        try std.testing.expect(Fingerprint128.eql(
            fresh_def_sig.signature_fingerprint,
            inc_def_sig.signature_fingerprint,
        ));
    }
}

// ---------- DR-22 Visibility Firewall & Zone Cutoffs ----------

test "test_query_db_dr22_cxi_public_interface_firewall_positional_erasure_and_test_stripping" {
    var db = try CompilerDb.init(std.testing.allocator);
    defer db.deinit();

    const file_id = FileId.fromInt(70);
    const src_v1 =
        "pub fn exported_api(old_pos_name: i64, /): i64 {\n" ++
        "    return old_pos_name + 1;\n" ++
        "}\n" ++
        "pub(pkg) fn pkg_helper(val: i32): i32 {\n" ++
        "    return val;\n" ++
        "}\n" ++
        "test \"smoke check\" {\n" ++
        "    _ = exported_api(1);\n" ++
        "}\n" ++
        "bench \"api bench\" (bencher: &mut Bencher) {\n" ++
        "    _ = bencher;\n" ++
        "}\n";

    // [1] With `include_tests = true` (default), `extractItemTree` retains `test_decl` and `bench_decl`:
    _ = try db.setInput(file_id, src_v1, .low);
    const tree_with_tests = try db.extractItemTree(file_id);
    try std.testing.expectEqual(@as(usize, 4), tree_with_tests.entries.len);
    try std.testing.expectEqual(ItemKind.test_decl, tree_with_tests.entries[2].kind);
    try std.testing.expectEqual(ItemKind.bench_decl, tree_with_tests.entries[3].kind);
    try std.testing.expectEqual(corex.symbol_resolver.Visibility.pub_pkg, tree_with_tests.entries[1].visibility);
    try std.testing.expect(!tree_with_tests.entries[1].isPublicOutsidePkg());

    const sigs_v1 = try db.resolveSignatures(file_id);
    const pub_fn_sig_v1 = try db.getDefSignature(tree_with_tests.entries[0].def_id);

    // [2] Editing `pub(pkg)` signature AND renaming a `/` positional-only parameter keeps `.cxi`
    // `public_interface_fingerprint` and `exported_api`'s `signature_fingerprint` unchanged:
    const src_v2 =
        "pub fn exported_api(new_pos_name: i64, /): i64 {\n" ++
        "    return new_pos_name + 1;\n" ++
        "}\n" ++
        "pub(pkg) fn pkg_helper(val: i64): i64 {\n" ++
        "    return val;\n" ++
        "}\n" ++
        "test \"smoke check\" {\n" ++
        "    _ = exported_api(1);\n" ++
        "}\n" ++
        "bench \"api bench\" (bencher: &mut Bencher) {\n" ++
        "    _ = bencher;\n" ++
        "}\n";
    _ = try db.setInput(file_id, src_v2, .low);
    const sigs_v2 = try db.resolveSignatures(file_id);
    const pub_fn_sig_v2 = try db.getDefSignature(DefId.init(file_id, 0));

    try std.testing.expect(!Fingerprint128.eql(sigs_v1.signatures_fingerprint, sigs_v2.signatures_fingerprint));
    try std.testing.expect(Fingerprint128.eql(
        sigs_v1.public_interface_fingerprint,
        sigs_v2.public_interface_fingerprint,
    ));
    try std.testing.expect(Fingerprint128.eql(
        pub_fn_sig_v1.signature_fingerprint,
        pub_fn_sig_v2.signature_fingerprint,
    ));

    // [3] Setting `include_tests = false` strips `test_decl` and `bench_decl` from `ItemTree`:
    db.setIncludeTests(false);
    const tree_prod = try db.extractItemTree(file_id);
    try std.testing.expectEqual(@as(usize, 2), tree_prod.entries.len);
}

// ------------ Wyhash v4.3 KATs & Streaming Parity -------------

test "test_query_db_wyhash_v43_kats_and_streaming_equivalence" {
    const WyhashV43 = corex.query_db.WyhashV43;
    try std.testing.expectEqual(@as(u64, 0x9322_8A4D_E0EE_C5A2), WyhashV43.hash(0, ""));
    try std.testing.expectEqual(@as(u64, 0xC5BA_C3DB_1787_13C4), WyhashV43.hash(1, "a"));
    try std.testing.expectEqual(@as(u64, 0xA97F_2F7B_1D9B_3314), WyhashV43.hash(2, "abc"));
    try std.testing.expectEqual(@as(u64, 0x786D_1F1D_F380_1DF4), WyhashV43.hash(3, "message digest"));
    try std.testing.expectEqual(
        @as(u64, 0xB9E7_34F1_17CF_AF70),
        WyhashV43.hash(5, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"),
    );

    const fp_abc = Fingerprint128.hashBytes("abc");
    try std.testing.expectEqual(@as(u64, 0x989B_4A20_9C10_11C9), fp_abc.low);
    try std.testing.expectEqual(WyhashV43.hash(Fingerprint128.SEED_HIGH, "abc"), fp_abc.high);

    var sample: [257]u8 = undefined;
    for (&sample, 0..) |*byte_slot, i| {
        byte_slot.* = @intCast((i * 29 + 7) % 251);
    }
    for ([_]usize{ 0, 1, 3, 4, 8, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65, 96, 97, 144, 257 }) |len| {
        const expected_lo = WyhashV43.hash(0, sample[0..len]);
        const expected_hi = WyhashV43.hash(Fingerprint128.SEED_HIGH, sample[0..len]);
        for ([_]usize{ 1, 7, 19, 48, 64 }) |chunk_sz| {
            var stream_lo = WyhashV43.init(0);
            var stream_hi = WyhashV43.init(Fingerprint128.SEED_HIGH);
            var pos: usize = 0;
            while (pos < len) {
                const step = @min(chunk_sz, len - pos);
                stream_lo.update(sample[pos .. pos + step]);
                stream_hi.update(sample[pos .. pos + step]);
                pos += step;
            }
            try std.testing.expectEqual(expected_lo, stream_lo.final());
            try std.testing.expectEqual(expected_hi, stream_hi.final());
        }
    }
}

// --- Phase 11.4b MetaTypeId Fingerprints & Multi-Trait dyn ----

test "test_query_db_phase114b_meta_type_id_pool_order_independent_fingerprint_and_multi_trait_dyn" {
    const allocator = std.testing.allocator;
    const file_id = FileId.fromInt(85);

    const rev1_src =
        \\use cx/meta.MetaTypeId;
        \\pub struct ExtraAlpha { pub word: u64, pub pair: (u32, u16) }
        \\pub struct ExtraBeta { pub items: [ExtraAlpha; 4] }
        \\pub struct TargetRec { pub tag: u32 }
        \\pub fn warm_pool(alpha: ExtraAlpha, beta: &ExtraBeta): u64 => alpha.word + beta.items[0].word;
        \\pub const TARGET_META_ID: MetaTypeId = @type_info[TargetRec]().id;
    ;

    // `rev2_src` removes `ExtraAlpha`/`ExtraBeta`/`warm_pool`, shifting `TargetRec`'s raw `TypeId` index in a fresh DB:
    const rev2_src =
        \\use cx/meta.MetaTypeId;
        \\pub struct TargetRec { pub tag: u32 }
        \\pub const TARGET_META_ID: MetaTypeId = @type_info[TargetRec]().id;
    ;

    var inc_db = try CompilerDb.init(allocator);
    defer inc_db.deinit();
    _ = try inc_db.setInput(file_id, rev1_src, .low);
    _ = try inc_db.resolveSignatures(file_id);
    _ = try inc_db.typecheckBody(DefId.init(file_id, 3));
    _ = try inc_db.evalComptimeDef(DefId.init(file_id, 4));

    _ = try inc_db.setInput(file_id, rev2_src, .low);
    const inc_eval = try inc_db.evalComptimeDef(DefId.init(file_id, 1));
    const inc_hir_hdr = try inc_db.fetchQuery(QueryKey.forDef(.lower_def_hir, DefId.init(file_id, 1)));
    try std.testing.expect(!inc_eval.has_errors);

    var fresh_db = try CompilerDb.init(allocator);
    defer fresh_db.deinit();
    _ = try fresh_db.setInput(file_id, rev2_src, .low);
    const fresh_eval = try fresh_db.evalComptimeDef(DefId.init(file_id, 1));
    const fresh_hir_hdr = try fresh_db.fetchQuery(QueryKey.forDef(.lower_def_hir, DefId.init(file_id, 1)));
    try std.testing.expect(!fresh_eval.has_errors);

    // Raw `TypeId` pool indices differ (`inc_db` interned `ExtraAlpha`/`ExtraBeta` first), yet canonical
    // `MetaTypeId` fingerprints MUST match identically:
    try std.testing.expect(inc_db.type_pool.countTypes() > fresh_db.type_pool.countTypes());
    try std.testing.expect(Fingerprint128.eql(fresh_eval.value_fingerprint, inc_eval.value_fingerprint));
    try std.testing.expect(Fingerprint128.eql(fresh_hir_hdr.output_fingerprint, inc_hir_hdr.output_fingerprint));

    // [2] Multi-trait `dyn (ReadPort & WritePort)` replays usage on BOTH imported traits (`0` `W0404`):
    var dyn_db = try CompilerDb.init(allocator);
    defer dyn_db.deinit();
    var vfs_map = corex.VfsSourceMap.init(allocator, &dyn_db.interner);
    defer vfs_map.deinit(std.testing.io);
    try dyn_db.setPackageSourceRoot(.root, "src");
    const fid_main = FileId.fromInt(86);
    const fid_ports = FileId.fromInt(87);
    try dyn_db.setFilePackageId(fid_main, .root);
    try dyn_db.setFilePackageId(fid_ports, .root);
    try dyn_db.setFilePath(fid_main, "src/lib.cx");
    try dyn_db.setFilePath(fid_ports, "src/ports.cx");
    _ = try dyn_db.setInput(
        fid_ports,
        "pub trait ReadPort { fn read_byte(&self): u8; }\npub trait WritePort { fn write_byte(&mut self, byte_val: u8); }\n",
        .low,
    );
    _ = try dyn_db.setInput(
        fid_main,
        "use ./ports.{ReadPort, WritePort};\npub fn poll_port(port: &(dyn (ReadPort & WritePort))): u8 {\n    return port.read_byte();\n}\n",
        .low,
    );
    try dyn_db.discoverAndMountReachableUseGraph(&.{ fid_main, fid_ports }, .{ .vfs_map = &vfs_map });
    const dyn_sink = try dyn_db.projectFileDiagnostics(fid_main);
    try std.testing.expect(!dyn_sink.hasErrors());
    try std.testing.expectEqual(@as(u32, 0), dyn_sink.warning_count);
}
