//! Unit Tests for Diagnostic Catalog, Patcher & Renderer (`tests/unit/diagnostic_test.zig`)
//!
//! Verifies `DiagnosticCode` catalog lookups, `DiagnosticSink` 100-error cap and arena cloning,
//! `TransactionalPatcher` interval scheduling and byte splicing, and `DiagnosticRenderer` output.
//!
//! Covers single-line, multi-line elided (`┆`), cross-file stitched (`├─▸`), and diff-preview diagnostics.

const std = @import("std");
const corex = @import("corex");

const diag = corex.diagnostic;
const FileId = corex.FileId;
const Span = corex.Span;
const StringInterner = corex.StringInterner;
const VfsSourceMap = corex.VfsSourceMap;
const StyleConfig = corex.StyleConfig;
const Severity = corex.Severity;
const DiagnosticCode = corex.DiagnosticCode;
const DiagnosticSink = corex.DiagnosticSink;
const LabeledSpan = corex.LabeledSpan;
const SuggestedFix = corex.SuggestedFix;
const TextEdit = corex.TextEdit;
const TransactionalPatcher = corex.TransactionalPatcher;
const DiagnosticRenderer = corex.DiagnosticRenderer;

// ------------------------------------- PUBLIC API --------------------------------------

// -------------- Severity & Catalog Lookup Tests ---------------

test "test_diagnostic_severity_and_catalog_code_resolution" {
    try std.testing.expectEqualStrings("error", Severity.err.asLabel());
    try std.testing.expectEqualStrings("warning", Severity.warning.asLabel());
    try std.testing.expectEqualStrings("note", Severity.info.asLabel());
    try std.testing.expectEqualStrings("help", Severity.help.asLabel());

    try std.testing.expectEqual(@as(usize, 247), diag.DIAGNOSTIC_CATALOG.len);
    try std.testing.expectEqual(DiagnosticCode.e0021_unknown_doc_symbol, DiagnosticCode.fromCodeStr("E0021").?);
    try std.testing.expectEqual(DiagnosticCode.e0022_invalid_cli_output_format, DiagnosticCode.fromCodeStr("E0022").?);
    try std.testing.expectEqual(@as(usize, 64), diag.RuleId.COUNT);
    try std.testing.expectEqual(@as(usize, 64), diag.RuleId.ACTIVE_COUNT);
    try std.testing.expectEqual(@as(u64, 0), diag.RuleId.RESERVED_MASK);
    try std.testing.expectEqual(@as(u64, 0xFFFF_FFFF_FFFF_FFFF), diag.ALL_RULES_MASK);
    try std.testing.expectEqual(DiagnosticCode.w0124_line_too_long, DiagnosticCode.fromCodeStr("W0124").?);
    try std.testing.expectEqual(DiagnosticCode.w0213_duplicate_doc_entry, DiagnosticCode.fromCodeStr("W0213").?);
    try std.testing.expectEqual(DiagnosticCode.w0214_redundant_doc_type, DiagnosticCode.fromCodeStr("W0214").?);
    try std.testing.expectEqual(DiagnosticCode.w0215_non_canonical_doc_order, DiagnosticCode.fromCodeStr("W0215").?);
    try std.testing.expectEqual(DiagnosticCode.w0415_unknown_doc_param, DiagnosticCode.fromCodeStr("W0415").?);
    try std.testing.expectEqual(DiagnosticCode.w0416_partial_doc_params, DiagnosticCode.fromCodeStr("W0416").?);
    try std.testing.expectEqual(DiagnosticCode.w0417_invalid_doc_marker, DiagnosticCode.fromCodeStr("W0417").?);
    try std.testing.expectEqual(DiagnosticCode.w0418_unknown_doc_error_variant, DiagnosticCode.fromCodeStr("W0418").?);
    try std.testing.expectEqual(DiagnosticCode.w0419_unsorted_doc_error_variants, DiagnosticCode.fromCodeStr("W0419").?);
    try std.testing.expectEqual(DiagnosticCode.w0420_missing_unsafe_doc, DiagnosticCode.fromCodeStr("W0420").?);
    try std.testing.expectEqual(DiagnosticCode.w0421_broken_doc_link, DiagnosticCode.fromCodeStr("W0421").?);
    try std.testing.expectEqual(diag.RuleId.duplicate_doc_entry, DiagnosticCode.w0213_duplicate_doc_entry.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.redundant_doc_type, DiagnosticCode.w0214_redundant_doc_type.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.non_canonical_doc_order, DiagnosticCode.w0215_non_canonical_doc_order.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.unknown_doc_param, DiagnosticCode.w0415_unknown_doc_param.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.partial_doc_params, DiagnosticCode.w0416_partial_doc_params.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.invalid_doc_marker, DiagnosticCode.w0417_invalid_doc_marker.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.unknown_doc_error_variant, DiagnosticCode.w0418_unknown_doc_error_variant.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.unsorted_doc_error_variants, DiagnosticCode.w0419_unsorted_doc_error_variants.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.missing_unsafe_doc, DiagnosticCode.w0420_missing_unsafe_doc.asLintRuleId().?);
    try std.testing.expectEqual(diag.RuleId.broken_doc_link, DiagnosticCode.w0421_broken_doc_link.asLintRuleId().?);
    try std.testing.expectEqual(DiagnosticCode.e0023_invalid_or_missing_module_file, DiagnosticCode.fromCodeStr("E0023").?);
    try std.testing.expectEqual(DiagnosticCode.e0244_retired_arrow_return_type, DiagnosticCode.fromCodeStr("E0244").?);
    try std.testing.expectEqual(DiagnosticCode.e0250_retired_mod_declaration, DiagnosticCode.fromCodeStr("E0250").?);
    try std.testing.expectEqual(DiagnosticCode.w0211_unit_expression_body, DiagnosticCode.fromCodeStr("W0211").?);
    try std.testing.expectEqual(DiagnosticCode.w0221_multiline_or_pattern_guard, DiagnosticCode.fromCodeStr("W0221").?);
    try std.testing.expectEqual(DiagnosticCode.w0119_useless_format_string, DiagnosticCode.fromCodeStr("W0119").?);
    try std.testing.expectEqual(DiagnosticCode.w0120_uninterpolated_fmt_placeholder, DiagnosticCode.fromCodeStr("W0120").?);
    try std.testing.expectEqual(DiagnosticCode.w0202_non_idiomatic_construct, DiagnosticCode.fromCodeStr("W0202").?);
    try std.testing.expectEqual(DiagnosticCode.w0333_redundant_private_contract, DiagnosticCode.fromCodeStr("W0333").?);
    try std.testing.expectEqual(DiagnosticCode.w0403_deprecated_symbol, DiagnosticCode.fromCodeStr("W0403").?);
    try std.testing.expectEqual(DiagnosticCode.e0009_c_header_translation_failed, DiagnosticCode.fromCodeStr("E0009").?);
    try std.testing.expectEqual(DiagnosticCode.e0010_unsatisfiable_dependency_graph, DiagnosticCode.fromCodeStr("E0010").?);
    try std.testing.expectEqual(DiagnosticCode.e0016_offline_or_fetch_failed, DiagnosticCode.fromCodeStr("E0016").?);
    try std.testing.expectEqual(DiagnosticCode.e0112_retired_path_separator, DiagnosticCode.fromCodeStr("E0112").?);
    try std.testing.expectEqual(DiagnosticCode.e0113_retired_logical_and, DiagnosticCode.fromCodeStr("E0113").?);
    try std.testing.expectEqual(DiagnosticCode.e0117_non_ascii_byte_literal, DiagnosticCode.fromCodeStr("E0117").?);
    try std.testing.expectEqual(DiagnosticCode.e0118_block_doc_comment_forbidden, DiagnosticCode.fromCodeStr("E0118").?);
    try std.testing.expectEqual(DiagnosticCode.e0214_invalid_condition_binding, DiagnosticCode.fromCodeStr("E0214").?);
    try std.testing.expectEqual(DiagnosticCode.e0215_invalid_walrus_position, DiagnosticCode.fromCodeStr("E0215").?);
    try std.testing.expectEqual(DiagnosticCode.e0216_retired_if_while_let, DiagnosticCode.fromCodeStr("E0216").?);
    try std.testing.expectEqual(DiagnosticCode.e0218_direct_core_import_forbidden, DiagnosticCode.fromCodeStr("E0218").?);
    try std.testing.expectEqual(DiagnosticCode.e0219_retired_logical_or, DiagnosticCode.fromCodeStr("E0219").?);
    try std.testing.expectEqual(DiagnosticCode.e0228_invalid_param_zone_separator, DiagnosticCode.fromCodeStr("E0228").?);
    try std.testing.expectEqual(DiagnosticCode.e0229_misplaced_module_doc_comment, DiagnosticCode.fromCodeStr("E0229").?);
    try std.testing.expectEqual(DiagnosticCode.e0230_unattached_doc_comment, DiagnosticCode.fromCodeStr("E0230").?);
    try std.testing.expectEqual(DiagnosticCode.e0231_visibility_on_impl_block, DiagnosticCode.fromCodeStr("E0231").?);
    try std.testing.expectEqual(DiagnosticCode.e0232_inline_method_in_type_decl, DiagnosticCode.fromCodeStr("E0232").?);
    try std.testing.expectEqual(DiagnosticCode.e0233_invalid_elif_keyword, DiagnosticCode.fromCodeStr("E0233").?);
    try std.testing.expectEqual(DiagnosticCode.e0234_non_binding_wildcard_let_var, DiagnosticCode.fromCodeStr("E0234").?);
    try std.testing.expectEqual(DiagnosticCode.e0235_all_wildcard_destructuring_assign, DiagnosticCode.fromCodeStr("E0235").?);
    try std.testing.expectEqual(DiagnosticCode.e0236_missing_colon_before_type, DiagnosticCode.fromCodeStr("E0236").?);
    try std.testing.expectEqual(DiagnosticCode.e0237_inline_if_missing_else, DiagnosticCode.fromCodeStr("E0237").?);
    try std.testing.expectEqual(DiagnosticCode.e0238_mixed_if_arrow_and_block, DiagnosticCode.fromCodeStr("E0238").?);
    try std.testing.expectEqual(DiagnosticCode.e0239_retired_layout_or_link_attribute, DiagnosticCode.fromCodeStr("E0239").?);
    try std.testing.expectEqual(DiagnosticCode.e0302_use_after_move, DiagnosticCode.fromCodeStr("E0302").?);
    try std.testing.expectEqual(DiagnosticCode.e0308_unterminated_cstr_ffi, DiagnosticCode.fromCodeStr("E0308").?);
    try std.testing.expectEqual(DiagnosticCode.e0309_concurrent_exclusivity_or_escape, DiagnosticCode.fromCodeStr("E0309").?);
    try std.testing.expectEqual(DiagnosticCode.e0310_mismatched_ffi_deallocator, DiagnosticCode.fromCodeStr("E0310").?);
    try std.testing.expectEqual(DiagnosticCode.e0311_unchecked_nullable_ffi_ptr, DiagnosticCode.fromCodeStr("E0311").?);
    try std.testing.expectEqual(DiagnosticCode.e0312_unproven_ffi_slice_len, DiagnosticCode.fromCodeStr("E0312").?);
    try std.testing.expectEqual(DiagnosticCode.e0317_async_inline_frame_exceeded, DiagnosticCode.fromCodeStr("E0317").?);
    try std.testing.expectEqual(DiagnosticCode.e0416_invalid_dollar_length_expr, DiagnosticCode.fromCodeStr("E0416").?);
    try std.testing.expectEqual(DiagnosticCode.e0418_irrefutable_is_binding, DiagnosticCode.fromCodeStr("E0418").?);
    try std.testing.expectEqual(DiagnosticCode.e0419_invalid_call_arguments, DiagnosticCode.fromCodeStr("E0419").?);
    try std.testing.expectEqual(DiagnosticCode.e0420_missing_call_site_own, DiagnosticCode.fromCodeStr("E0420").?);
    try std.testing.expectEqual(DiagnosticCode.e0437_invalid_labeled_match_continue, DiagnosticCode.fromCodeStr("E0437").?);
    try std.testing.expectEqual(DiagnosticCode.e0438_await_outside_async_context, DiagnosticCode.fromCodeStr("E0438").?);
    try std.testing.expectEqual(DiagnosticCode.e0439_pointless_unit_or_used_discard, DiagnosticCode.fromCodeStr("E0439").?);
    try std.testing.expectEqual(DiagnosticCode.e0440_invalid_repr_or_inline_attribute, DiagnosticCode.fromCodeStr("E0440").?);
    try std.testing.expectEqual(DiagnosticCode.e0441_unaligned_packed_field_borrow, DiagnosticCode.fromCodeStr("E0441").?);
    try std.testing.expectEqual(DiagnosticCode.e0503_forbidden_comptime_operation, DiagnosticCode.fromCodeStr("E0503").?);
    try std.testing.expectEqual(DiagnosticCode.e0504_comptime_out_of_bounds, DiagnosticCode.fromCodeStr("E0504").?);
    try std.testing.expectEqual(DiagnosticCode.e0505_comptime_uninitialized_read, DiagnosticCode.fromCodeStr("E0505").?);
    try std.testing.expectEqual(DiagnosticCode.e0506_comptime_invalid_pointer, DiagnosticCode.fromCodeStr("E0506").?);
    try std.testing.expectEqual(DiagnosticCode.e0507_comptime_arithmetic_trap, DiagnosticCode.fromCodeStr("E0507").?);
    try std.testing.expectEqual(DiagnosticCode.e0508_comptime_resource_limit_exceeded, DiagnosticCode.fromCodeStr("E0508").?);
    try std.testing.expectEqual(DiagnosticCode.e0509_comptime_evaluation_cycle, DiagnosticCode.fromCodeStr("E0509").?);
    try std.testing.expectEqual(DiagnosticCode.e0510_compile_assertion_failed, DiagnosticCode.fromCodeStr("E0510").?);
    try std.testing.expectEqual(DiagnosticCode.w0308_unused_region_allocation, DiagnosticCode.fromCodeStr("W0308").?);
    try std.testing.expect(DiagnosticCode.fromCodeStr("E9999") == null);

    try std.testing.expectEqualStrings("E0009", DiagnosticCode.e0009_c_header_translation_failed.asCodeStr());
    try std.testing.expectEqualStrings("E0239", DiagnosticCode.e0239_retired_layout_or_link_attribute.asCodeStr());
    try std.testing.expectEqualStrings("E0302", DiagnosticCode.e0302_use_after_move.asCodeStr());
    try std.testing.expectEqualStrings("E0308", DiagnosticCode.e0308_unterminated_cstr_ffi.asCodeStr());
    try std.testing.expectEqualStrings("E0309", DiagnosticCode.e0309_concurrent_exclusivity_or_escape.asCodeStr());
    try std.testing.expectEqualStrings("E0310", DiagnosticCode.e0310_mismatched_ffi_deallocator.asCodeStr());
    try std.testing.expectEqualStrings("E0311", DiagnosticCode.e0311_unchecked_nullable_ffi_ptr.asCodeStr());
    try std.testing.expectEqualStrings("E0312", DiagnosticCode.e0312_unproven_ffi_slice_len.asCodeStr());
    try std.testing.expectEqualStrings("E0317", DiagnosticCode.e0317_async_inline_frame_exceeded.asCodeStr());
    try std.testing.expectEqualStrings("E0438", DiagnosticCode.e0438_await_outside_async_context.asCodeStr());
    try std.testing.expectEqualStrings("E0440", DiagnosticCode.e0440_invalid_repr_or_inline_attribute.asCodeStr());
    try std.testing.expectEqualStrings("W0119", DiagnosticCode.w0119_useless_format_string.asCodeStr());
    try std.testing.expectEqualStrings("W0333", DiagnosticCode.w0333_redundant_private_contract.asCodeStr());
    try std.testing.expectEqual(Severity.err, DiagnosticCode.e0302_use_after_move.defaultSeverity());
    try std.testing.expectEqual(Severity.warning, DiagnosticCode.w0201_non_canonical_identifier_case.defaultSeverity());
}

// -------------------- DiagnosticSink Tests --------------------

test "test_diagnostic_sink_arena_cloning_and_error_cap_enforcement" {
    var sink = DiagnosticSink.initWithLimit(std.testing.allocator, 3);
    defer sink.deinit();

    // [1] Emit diagnostics from stack buffers that are immediately overwritten:
    var stack_msg: [32]u8 = undefined;
    var i: usize = 0;
    while (i < 5) : (i += 1) {
        var msg_writer = std.Io.Writer.fixed(&stack_msg);
        try msg_writer.print("error number {d}", .{i});
        try sink.emit(.{
            .code = .e0201_unexpected_token,
            .severity = .err,
            .message = msg_writer.buffered(),
        });
    }

    // [2] Only the first 3 errors must be stored; `has_reached_limit` must be set:
    try std.testing.expect(sink.hasErrors());
    try std.testing.expect(sink.has_reached_limit);
    try std.testing.expectEqual(@as(u32, 3), sink.error_count);
    try std.testing.expectEqual(@as(usize, 3), sink.countDiagnostics());
    try std.testing.expectEqualStrings("error number 0", sink.asSlice()[0].message);
    try std.testing.expectEqualStrings("error number 2", sink.asSlice()[2].message);

    // [3] Warnings must still be accepted even after the error limit is reached:
    try sink.emit(.{
        .code = .w0101_redundant_escape_sequence,
        .severity = .warning,
        .message = "redundant escape",
    });
    try std.testing.expectEqual(@as(u32, 1), sink.warning_count);
    try std.testing.expectEqual(@as(usize, 4), sink.countDiagnostics());
}

// ----------------- TransactionalPatcher Tests -----------------

test "test_transactional_patcher_conflict_detection_and_priority_scheduling" {
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();

    const file_id = FileId.fromInt(0);
    const rep_alpha = try interner.intern("alpha");
    const rep_beta = try interner.intern("beta");

    // [1] Verify pairwise conflict algebra (including zero-width boundary touches and adjacent edits):
    const edit_0_4 = TextEdit{ .file_id = file_id, .start_byte = 0, .end_byte = 4, .replacement_id = rep_alpha };
    const edit_4_8 = TextEdit{ .file_id = file_id, .start_byte = 4, .end_byte = 8, .replacement_id = rep_beta };
    const insert_at_4 = TextEdit{ .file_id = file_id, .start_byte = 4, .end_byte = 4, .replacement_id = rep_alpha };

    try std.testing.expect(!TransactionalPatcher.hasEditConflict(edit_0_4, edit_4_8));
    try std.testing.expect(TransactionalPatcher.hasEditConflict(edit_0_4, insert_at_4));
    try std.testing.expect(TransactionalPatcher.hasEditConflict(insert_at_4, edit_4_8));
    try std.testing.expect(!TransactionalPatcher.hasEditConflict(
        edit_0_4,
        .{ .file_id = FileId.fromInt(1), .start_byte = 0, .end_byte = 4, .replacement_id = rep_alpha },
    ));

    // [2] Schedule competing fixes: `.memory_safety` must beat `.formatting` on overlap:
    const source_code = "let value = compute(old_arg);";
    const fmt_edits = [_]TextEdit{.{
        .file_id = file_id,
        .start_byte = 20,
        .end_byte = 27,
        .replacement_id = try interner.intern("formatted_arg"),
    }};
    const safety_edits = [_]TextEdit{.{
        .file_id = file_id,
        .start_byte = 20,
        .end_byte = 27,
        .replacement_id = try interner.intern("&mut old_arg"),
    }};
    const prefix_edits = [_]TextEdit{.{
        .file_id = file_id,
        .start_byte = 0,
        .end_byte = 3,
        .replacement_id = try interner.intern("var"),
    }};
    const self_overlapping_edits = [_]TextEdit{
        .{ .file_id = file_id, .start_byte = 4, .end_byte = 9, .replacement_id = rep_alpha },
        .{ .file_id = file_id, .start_byte = 6, .end_byte = 9, .replacement_id = rep_beta },
    };
    const inverted_second_edit_bundle = [_]TextEdit{
        .{ .file_id = file_id, .start_byte = 4, .end_byte = 4, .replacement_id = rep_alpha },
        .{ .file_id = file_id, .start_byte = 9, .end_byte = 4, .replacement_id = rep_beta },
    };

    const candidate_fixes = [_]SuggestedFix{
        .{
            .message = "cosmetic rename",
            .applicability = .machine_applicable,
            .priority = .formatting,
            .edits = &fmt_edits,
        },
        .{
            .message = "invalid self-overlapping bundle",
            .applicability = .machine_applicable,
            .priority = .memory_safety,
            .edits = &self_overlapping_edits,
        },
        .{
            .message = "regression: inverted second edit must be rejected without underflow",
            .applicability = .machine_applicable,
            .priority = .memory_safety,
            .edits = &inverted_second_edit_bundle,
        },
        .{
            .message = "borrow mutably for safety",
            .applicability = .machine_applicable,
            .priority = .memory_safety,
            .edits = &safety_edits,
        },
        .{
            .message = "use mutable binding keyword",
            .applicability = .machine_applicable,
            .priority = .syntax_canonicalization,
            .edits = &prefix_edits,
        },
    };

    const outcome = try TransactionalPatcher.apply(
        std.testing.allocator,
        source_code,
        file_id,
        &candidate_fixes,
        &interner,
    );
    defer std.testing.allocator.free(outcome.patched_source);

    try std.testing.expectEqual(@as(u32, 2), outcome.applied_count);
    try std.testing.expectEqual(@as(u32, 3), outcome.skipped_conflict_count);
    try std.testing.expectEqualStrings("var value = compute(&mut old_arg);", outcome.patched_source);

    // Verify out-of-range `replacement_id` handles are atomically rejected:
    const invalid_outcome = try TransactionalPatcher.apply(
        std.testing.allocator,
        source_code,
        file_id,
        &[_]SuggestedFix{.{
            .message = "unregistered replacement handle",
            .applicability = .machine_applicable,
            .priority = .memory_safety,
            .edits = &[_]TextEdit{.{
                .file_id = file_id,
                .start_byte = 0,
                .end_byte = 3,
                .replacement_id = corex.StringId.fromInt(9999),
            }},
        }},
        &interner,
    );
    defer std.testing.allocator.free(invalid_outcome.patched_source);
    try std.testing.expectEqual(@as(u32, 0), invalid_outcome.applied_count);
    try std.testing.expectEqual(@as(u32, 1), invalid_outcome.skipped_conflict_count);
}

// ------------------ DiagnosticRenderer Tests ------------------

test "test_diagnostic_renderer_multiline_elision_diff_and_colored_mode" {
    var interner = try StringInterner.init(std.testing.allocator);
    defer interner.deinit();
    var source_map = VfsSourceMap.init(std.testing.allocator, &interner);
    defer source_map.deinit(std.testing.io);

    // Build an 8-line source file so a span from line 1 to line 8 triggers `┆` elision (`> 5` lines):
    const multiline_src =
        "fn outer() {\n" ++
        "    let a = 1;\n" ++
        "    let b = 2;\n" ++
        "    let c = 3;\n" ++
        "    let d = 4;\n" ++
        "    let e = 5;\n" ++
        "    let f = 6;\n" ++
        "    return a;\n";
    const file_id = try source_map.setOverlay("src/parser/block.cx", multiline_src, .root);

    const span_all = Span.init(file_id, 0, @intCast(multiline_src.len - 1));
    var sink = DiagnosticSink.initWithLimit(std.testing.allocator, 1);
    defer sink.deinit();
    try sink.emit(.{
        .code = .e0202_unclosed_delimiter,
        .severity = .err,
        .primary_span = span_all,
        .message = "unclosed `{` delimiter in function body",
        .labels = &.{.{ .span = span_all, .label = "unclosed block body", .style = .primary }},
        .suggestions = &[_]SuggestedFix{.{
            .message = "close block with `}`",
            .edits = &[_]TextEdit{.{
                .file_id = file_id,
                .start_byte = @intCast(multiline_src.len - 10),
                .end_byte = @intCast(multiline_src.len - 1),
                .replacement_id = try interner.intern("return a; }"),
            }},
        }},
    });

    var mono_buf: [4096]u8 = undefined;
    var mono_writer = std.Io.Writer.fixed(&mono_buf);
    try DiagnosticRenderer.init(&source_map, &interner, StyleConfig.MONOCHROME).renderAll(&mono_writer, &sink);
    const mono_out = mono_writer.buffered();

    try std.testing.expect(std.mem.indexOf(u8, mono_out, "┆") != null);
    try std.testing.expect(std.mem.indexOf(u8, mono_out, "├╴ help: close block with `}`") != null);
    try std.testing.expect(std.mem.indexOf(u8, mono_out, "-     return a;") != null);
    try std.testing.expect(std.mem.indexOf(u8, mono_out, "+     return a; }") != null);
    try std.testing.expect(std.mem.indexOf(u8, mono_out, "aborting due to 1 previous errors") != null);

    // Verify colored rendering emits ANSI SGR sequences without altering visible structure:
    var color_buf: [4096]u8 = undefined;
    var color_writer = std.Io.Writer.fixed(&color_buf);
    try DiagnosticRenderer.init(&source_map, &interner, StyleConfig.COLORED).renderAll(&color_writer, &sink);
    try std.testing.expect(std.mem.indexOf(u8, color_writer.buffered(), "\x1b[") != null);
}

test "test_diagnostic_catalog_non_legacy_explanations_forbid_retired_syntax" {
    const banned_legacy_snippets = [_][]const u8{
        "#soa",
        "continue :",
        "@ subpat",
        "-> unit",
        "-> bool",
        "cx.*",
        "core.*",
    };

    for (diag.DIAGNOSTIC_CATALOG) |entry| {
        const tag_name = @tagName(entry.code);
        const is_retired_syntax_diag = std.mem.startsWith(u8, entry.title, "retired ") or
            std.mem.indexOf(u8, tag_name, "retired") != null;
        if (is_retired_syntax_diag) continue;

        for (banned_legacy_snippets) |banned| {
            try std.testing.expect(std.mem.indexOf(u8, entry.explanation, banned) == null);
        }
    }

    // Verify canonical post-11.4a explanations on updated diagnostic descriptors:
    const e0112_desc = DiagnosticCode.e0112_retired_path_separator.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, e0112_desc.explanation, "`/` for module paths") != null);

    const e0218_desc = DiagnosticCode.e0218_direct_core_import_forbidden.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, e0218_desc.explanation, "`cx/…`") != null);
    try std.testing.expect(std.mem.indexOf(u8, e0218_desc.explanation, "`core/…`") != null);

    const e0416_desc = DiagnosticCode.e0416_invalid_dollar_length_expr.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, e0416_desc.explanation, "`@soa` slice") != null);

    const e0418_desc = DiagnosticCode.e0418_irrefutable_is_binding.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, e0418_desc.explanation, "`y := subpat`") != null);

    const e0437_desc = DiagnosticCode.e0437_invalid_labeled_match_continue.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, e0437_desc.explanation, "`continue ^label state`") != null);

    const w0202_desc = DiagnosticCode.w0202_non_idiomatic_construct.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, w0202_desc.explanation, "`: unit`") != null);

    const w0205_desc = DiagnosticCode.w0205_bool_predicate_naming.asDescriptor();
    try std.testing.expect(std.mem.indexOf(u8, w0205_desc.explanation, "`: bool`") != null);
}
