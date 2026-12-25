//! Zero-Copy Binary Documentation Sidecar (`.cxd`) Paired With `.cxi`
//!
//! Defines the cache-line-aligned zero-padding `.cxd` documentation tables (`64 B` `CxdHeader`,
//! `64 B` `CxdSymbolRecord`, `16 B` `CxdSymbolMeta`, `16 B` `CxdChildIndex`, `16 B` `CxdDocEntry`,
//! and `40 B` `CxdErrorVariant`), deterministic `CxdBuilder` serializer, and hardened `CxdView`.
//!
//! Keeps `cxi_blake3` completely invariant under `/|` prose edits while serving `< 1 ms`
//! $O(\log N)$ `corex doc <symbol>`, $O(\log N + K)$ `--signatures`, and $O(N)$ `--search` queries.

const std = @import("std");
const mir_sast = @import("mir_sast.zig");

pub const EffectCapabilityMask = mir_sast.EffectCapabilityMask;
pub const FnContractScratchMask = mir_sast.FnContractScratchMask;

// ---------------------------------------- TYPES ----------------------------------------

// ------------ Binary Wire Records & Discriminants -------------

/// Errors returned when parsing or validating an untrusted `.cxd` binary sidecar buffer.
pub const CxdParseError = error{
    BufferTooSmall,
    BufferTooLarge,
    UnalignedBuffer,
    InvalidMagic,
    UnsupportedVersion,
    UnsupportedFlags,
    SizeOverflow,
    LengthMismatch,
    BodyDigestMismatch,
    InvalidEnumDiscriminant,
    InvalidEnumTag,
    InvalidReservedBytes,
    InvalidUtf8StringSlab,
    StringSpanOutOfBounds,
    Utf8CodepointSplit,
    EntrySpanOutOfBounds,
    ErrorVariantSpanOutOfBounds,
    UnsortedSymbolRecords,
    UnsortedChildIndex,
    ChildIndexOutOfBounds,
    ChildParentHashMismatch,
};

/// Exported or module-level symbol classification stored in `CxdSymbolRecord.kind` (`0..12`).
pub const CxdSymbolKind = enum(u8) {
    /// File-backed module (`1 File = 1 Module`, `0`).
    module = 0,
    /// Standalone or trait function (`fn`, `1`).
    function = 1,
    /// Inherent or trait `impl` method taking `self` or associated function (`2`).
    method = 2,
    /// Nominal `@constructor` function (`3`).
    constructor = 3,
    /// Zero-copy `subscript` declaration (`4`).
    subscript_decl = 4,
    /// Nominal `struct` declaration (`5`).
    struct_type = 5,
    /// Algebraic `enum` declaration (`6`).
    enum_type = 6,
    /// Untagged `union` declaration (`7`).
    union_type = 7,
    /// Packed integer-backed `bit_field` declaration (`8`).
    bit_field_type = 8,
    /// Nominal `trait` declaration (`9`).
    trait_type = 9,
    /// Transparent `type` alias declaration (`10`).
    type_alias = 10,
    /// Built-in or user Constrained Type Group (`11`).
    type_group = 11,
    /// Compile-time `const` declaration (`12`).
    constant = 12,

    /// Returns the canonical JSON `"kind"` wire token for `corex doc --format=json`.
    pub fn asJsonStr(self: CxdSymbolKind) []const u8 {
        return switch (self) {
            .module => "module",
            .function => "fn",
            .method => "method",
            .constructor => "constructor",
            .subscript_decl => "subscript",
            .struct_type => "struct",
            .enum_type => "enum",
            .union_type => "union",
            .bit_field_type => "bit_field",
            .trait_type => "trait",
            .type_alias => "type",
            .type_group => "type_group",
            .constant => "const",
        };
    }

    /// Returns `true` when `self` represents an invocable item with parameters and contracts.
    pub inline fn isCallable(self: CxdSymbolKind) bool {
        return switch (self) {
            .function, .method, .constructor, .subscript_decl => true,
            else => false,
        };
    }

    /// Returns `true` when `self` is a nominal container that may own inherent/trait child items.
    pub inline fn isContainer(self: CxdSymbolKind) bool {
        return switch (self) {
            .module, .struct_type, .enum_type, .union_type, .bit_field_type, .trait_type => true,
            else => false,
        };
    }
};

/// Structured `/|` contract entry classification stored in `CxdDocEntry.kind` (`0..5`).
pub const CxdDocEntryKind = enum(u8) {
    /// Generic type or `const` parameter entry (`/| : T: …`, `0`).
    type_param = 0,
    /// Formal value parameter metadata and optional `/| : param: …` prose (`1`).
    value_param = 1,
    /// Return type `(ok, err)` metadata and optional `/| => …` prose (`2`).
    returns = 2,
    /// Callable-specific `/| ! Variant: …` or `/| ! Outer.Inner: …` error condition (`3`).
    error_variant = 3,
    /// Optional `T?` / `T?!E` `.None` condition (`/| ? …`, `4`).
    option_none = 4,
    /// Caller safety precondition contract (`/| unsafe: …`, `5`).
    unsafe_contract = 5,
};

/// Call-site argument passing zone delimited by `/` and `*` in CoreX callable signatures.
pub const CxdParamZone = enum(u2) {
    /// Standard parameter callable either positionally or by keyword (`0`).
    pos_or_kw = 0,
    /// Positional-only parameter preceding `/` (`"pos"` in JSON, `1`).
    pos_only = 1,
    /// Keyword-only parameter following `*` (`"kw"` in JSON, `2`).
    kw_only = 2,

    /// Returns the compact JSON `"zone"` wire token (`"pos"`, `"pos_kw"`, or `"kw"`).
    pub fn asJsonStr(self: CxdParamZone) []const u8 {
        return switch (self) {
            .pos_only => "pos",
            .pos_or_kw => "pos_kw",
            .kw_only => "kw",
        };
    }
};

/// MVS parameter ownership and mutability mode encoded in `CxdParamMeta`.
pub const CxdParamPassMode = enum(u3) {
    /// Immutable by-value parameter (`x: T`, `"val"`, `0`).
    val = 0,
    /// Rebindable local by-value parameter (`var x: T`, `"var_val"`, `1`).
    var_val = 1,
    /// Shared immutable borrow (`x: &T`, `"borrow"`, `2`).
    borrow = 2,
    /// Exclusive mutable borrow (`x: &mut T`, `"mut_borrow"`, `3`).
    mut_borrow = 3,
    /// Ownership-consuming sink parameter (`x: own T`, `"own"`, `4`).
    own_val = 4,
    /// Mutable ownership-consuming sink parameter (`var x: own T`, `"var_own"`, `5`).
    var_own = 5,
    /// Uninitialized write-before-return out-parameter (`x: &out T`, `"out"`, `6`).
    out_param = 6,

    /// Returns the compact JSON `"mode"` wire token for `corex doc --format=json`.
    pub fn asJsonStr(self: CxdParamPassMode) []const u8 {
        return switch (self) {
            .val => "val",
            .var_val => "var_val",
            .borrow => "borrow",
            .mut_borrow => "mut_borrow",
            .own_val => "own",
            .var_own => "var_own",
            .out_param => "out",
        };
    }
};

/// 1-byte bit-packed parameter zone, MVS pass mode, and variadic metadata on `CxdDocEntry`.
pub const CxdParamMeta = packed struct(u8) {
    /// Call-site `/` and `*` parameter zone (`bits 0..1`).
    zone: CxdParamZone = .pos_or_kw,
    /// MVS parameter passing mode (`bits 2..4`).
    mode: CxdParamPassMode = .val,
    /// `true` for C FFI variadic `...` trailing parameter (`bit 5`).
    is_variadic: bool = false,
    /// Reserved zero bits (`bits 6..7`).
    _reserved: u2 = 0,
};

/// Exact 64-byte (`align(8)`, `0` padding) binary header at byte offset `+0` of a `.cxd` sidecar.
pub const CxdHeader = extern struct {
    /// Four-byte `.cxd` magic signature (`"CXD1"`).
    magic: [4]u8 = "CXD1".*,
    /// Binary `.cxd` schema version (`1`).
    version: u16 = CXD_SCHEMA_VERSION,
    /// Reserved header flags (`0` in v1).
    flags: u16 = 0,
    /// Number of sorted `CxdSymbolRecord` (and parallel `CxdSymbolMeta` / `CxdChildIndex`) rows.
    symbol_count: u32 = 0,
    /// Number of `CxdDocEntry` rows in the structured contract entry table.
    entry_count: u32 = 0,
    /// Number of `CxdErrorVariant` rows in the error-enum variant table.
    error_variant_count: u32 = 0,
    /// Total byte length of the trailing validated UTF-8 string slab.
    string_slab_bytes: u32 = 0,
    /// Paired `.cxi` interface digest binding `.cxd` contracts to `FnRegionSummary` metadata.
    cxi_blake3: [32]u8 = @splat(0),
    /// Low 64 bits (little-endian) of unkeyed `BLAKE3(bytes[64..])` verifying body integrity.
    body_blake3_lo64: u64 = 0,
};

/// Exact 64-byte (1 cache line, `align(8)`, `0` padding) symbol record sorted by `(symbol_path_hash, fqn)`.
pub const CxdSymbolRecord = extern struct {
    /// `Wyhash(0, fqn)` 64-bit lookup key (e.g., `Wyhash(0, "cx/fs.write_atomic")`).
    symbol_path_hash: u64 = 0,
    /// `Wyhash(0, parent_fqn)` (`0` for root modules; module hash for items; type hash for methods).
    parent_path_hash: u64 = 0,
    /// `0` if infallible; else `Wyhash(0, error_type_fqn)` for `E` in `T!E`, `T?!E`, or `Future[T!E]`.
    error_enum_path_hash: u64 = 0,
    /// Byte offset of canonical FQN (`"cx/fs.write_atomic"`) in the `.cxd` UTF-8 string slab.
    fqn_str_off: u32 = 0,
    /// Byte offset of canonical 100-column formatted `.cx` declaration signature in the string slab.
    sig_str_off: u32 = 0,
    /// Byte offset of stripped `/|` or `/#` Summary + Details prose in the string slab.
    summary_str_off: u32 = 0,
    /// Starting row index inside the `.cxd` `CxdDocEntry` table.
    doc_entry_start: u32 = 0,
    /// Worst-case call-subtree stack bytes (`0xFFFF_FFFF` when recursive or indirect-unbounded).
    max_subtree_bytes: u32 = 0,
    /// UTF-8 byte length of `fqn` at `fqn_str_off`.
    fqn_byte_len: u16 = 0,
    /// UTF-8 byte length of `sig` at `sig_str_off`.
    sig_byte_len: u16 = 0,
    /// UTF-8 byte length of `summary` at `summary_str_off`.
    summary_byte_len: u16 = 0,
    /// Transitive 16-bit `EffectCapabilityMask` inferred or declared on this symbol.
    inferred_effects: EffectCapabilityMask = .{},
    /// Explicit and verified `@no_alloc` / `@no_panic` / `@no_block` / scratch contract mask.
    contracts_scratch: FnContractScratchMask = .{},
    /// Number of consecutive `CxdDocEntry` rows belonging to this symbol (`0..255`).
    doc_entry_count: u8 = 0,
    /// Symbol classification discriminant (`0..12`).
    kind: CxdSymbolKind = .module,
    /// Low 8 bits of `FnRegionSummary.ret_provenance_mask` tracking return-borrow parameters.
    ret_borrow_param_mask: u8 = 0,
    /// Explicitly zeroed trailing bytes guaranteeing zero uninitialized stack padding (`64 B` total).
    _pad: [7]u8 = @splat(0),
};

/// Exact 16-byte (`align(4)`, `0` padding) source location & error-variant span parallel to `CxdSymbolRecord[i]`.
pub const CxdSymbolMeta = extern struct {
    /// Byte offset of workspace-relative forward-slash POSIX source path in the string slab.
    file_str_off: u32 = 0,
    /// 1-based declaration line number inside the source file.
    decl_line_1b: u32 = 1,
    /// Starting row index in `CxdErrorVariant` when this symbol defines an error `enum` or `struct`.
    err_var_start: u32 = 0,
    /// UTF-8 byte length of the source file path at `file_str_off`.
    file_byte_len: u16 = 0,
    /// Number of consecutive `CxdErrorVariant` rows owned by this error type (`0` for non-errors).
    err_var_count: u16 = 0,
};

/// Exact 16-byte (`align(8)`, `0` padding) child index sorted by `(parent_path_hash ASC, decl_ordinal ASC)`.
pub const CxdChildIndex = extern struct {
    /// `parent_path_hash` matching `CxdSymbolRecord.parent_path_hash` (`0` for package modules).
    parent_path_hash: u64 = 0,
    /// Source declaration ordinal within `parent_path_hash` preserving exact `.cx` item order.
    decl_ordinal: u32 = 0,
    /// Target index (`0 .. symbol_count - 1`) in `CxdSymbolRecord` and `CxdSymbolMeta`.
    symbol_index: u32 = 0,
};

/// Exact 16-byte (`align(4)`, `0` padding) structured `/|` contract and parameter/return entry.
///
/// Packs contiguous `(name || ty || default)` slices starting at `meta_str_off` so all three strings
/// require only one `u32` offset plus three `u8` lengths with zero NUL separators in the UTF-8 slab.
pub const CxdDocEntry = extern struct {
    /// Byte offset in the string slab of contiguous `name || ty || default` UTF-8 bytes.
    meta_str_off: u32 = 0,
    /// Byte offset in the string slab of stripped `/|` entry prose (`0` when `doc_byte_len == 0`).
    doc_str_off: u32 = 0,
    /// UTF-8 byte length of stripped `/|` entry prose at `doc_str_off`.
    doc_byte_len: u16 = 0,
    /// UTF-8 byte length of `name` at `meta_str_off` (or `ret.ok` type when `kind == .returns`).
    name_byte_len: u8 = 0,
    /// UTF-8 byte length of `ty` at `meta_str_off + name_byte_len` (or `ret.err` when `kind == .returns`).
    ty_byte_len: u8 = 0,
    /// UTF-8 byte length of default value expression at `meta_str_off + name_byte_len + ty_byte_len`.
    default_byte_len: u8 = 0,
    /// Structured entry discriminant (`0..5`).
    kind: CxdDocEntryKind = .value_param,
    /// Bit-packed parameter zone, MVS pass mode, and variadic flag.
    param_meta: CxdParamMeta = .{},
    /// Zeroed reserved byte preserving exact 16-byte alignment without padding holes.
    _reserved: u8 = 0,
};

/// Exact 40-byte (`align(8)`, `0` padding) error-enum variant descriptor for 1-turn `T!E` expansion.
pub const CxdErrorVariant = extern struct {
    /// `Wyhash(0, owner_error_fqn)` identifying the owning error `enum` or error `struct`.
    owner_enum_hash: u64 = 0,
    /// `Wyhash(0, inner_error_fqn)` when `@from` wraps another error type (`0` otherwise).
    from_enum_hash: u64 = 0,
    /// Byte offset of the variant identifier (e.g., `"PermissionDenied"`) in the string slab.
    name_str_off: u32 = 0,
    /// Byte offset of stripped outer `/|` variant docstring in the string slab.
    doc_str_off: u32 = 0,
    /// Byte offset of optional variant payload type text (e.g., `"i32"`) in the string slab.
    payload_ty_off: u32 = 0,
    /// UTF-8 byte length of the variant identifier at `name_str_off`.
    name_byte_len: u16 = 0,
    /// UTF-8 byte length of the variant docstring at `doc_str_off`.
    doc_byte_len: u16 = 0,
    /// UTF-8 byte length of the payload type text at `payload_ty_off` (`0` for unit variants).
    payload_ty_len: u16 = 0,
    /// Bitflags (`CXD_ERR_VAR_FROM_DELEGATE`, `CXD_ERR_VAR_STRUCT_SUMMARY`).
    flags: u16 = 0,
    /// Zeroed reserved word maintaining exact 40-byte `align(8)` record stride.
    _reserved: u32 = 0,
};

// --------------- Builder & Validated View Types ---------------

/// Unpacked structured entry passed to `CxdBuilder.addDocEntry`.
pub const CxdDocEntryInput = struct {
    /// Structured entry kind (`type_param`, `value_param`, `returns`, `error_variant`, etc.).
    kind: CxdDocEntryKind,
    /// Parameter, generic, or error-variant target name (or `ret.ok` type for `.returns`).
    name: []const u8 = "",
    /// Parameter type text (or `ret.err` type for `.returns`).
    ty_str: []const u8 = "",
    /// Optional parameter default expression text.
    default_str: []const u8 = "",
    /// Stripped `/|` entry description text.
    doc_str: []const u8 = "",
    /// Bit-packed parameter zone and MVS pass mode.
    param_meta: CxdParamMeta = .{},
};

/// Unpacked error variant passed to `CxdBuilder.addErrorVariant`.
pub const CxdErrorVariantInput = struct {
    /// `Wyhash(0, owner_error_fqn)` of the owning error type.
    owner_enum_hash: u64,
    /// `Wyhash(0, inner_error_fqn)` if `@from` delegates to an inner error type (`0` otherwise).
    from_enum_hash: u64 = 0,
    /// Variant name (e.g., `"NotFound"`).
    name: []const u8,
    /// Optional payload type string (e.g., `"i32"` or `"IoError"`).
    payload_ty: []const u8 = "",
    /// Stripped outer `/|` docstring on the variant declaration.
    doc_str: []const u8 = "",
    /// Variant flags (`CXD_ERR_VAR_FROM_DELEGATE`, `CXD_ERR_VAR_STRUCT_SUMMARY`).
    flags: u16 = 0,
};

/// Unpacked symbol descriptor passed to `CxdBuilder.addSymbol`.
pub const CxdSymbolInput = struct {
    /// Canonical slash+dot FQN (e.g., `"cx/fs"`, `"cx/fs.write_atomic"`, `"cx/fs.File.open"`).
    fqn: []const u8,
    /// Parent FQN (`""` for package modules, `"cx/fs"` for module items, `"cx/fs.File"` for methods).
    parent_fqn: []const u8 = "",
    /// Source declaration ordinal under `parent_fqn` (`0, 1, 2, …`).
    decl_ordinal: u32 = 0,
    /// Error type FQN (`""` if infallible; else e.g., `"cx/io.IoError"`).
    error_type_fqn: []const u8 = "",
    /// Canonical formatted `.cx` signature string.
    signature: []const u8,
    /// Stripped `/|` or `/#` Summary + Details prose.
    summary: []const u8 = "",
    /// Workspace-relative forward-slash POSIX source path.
    file_path: []const u8,
    /// 1-based declaration line number.
    decl_line_1b: u32 = 1,
    /// Symbol classification.
    kind: CxdSymbolKind,
    /// Worst-case call-subtree stack budget (`0xFFFF_FFFF` when recursive/unbounded).
    max_subtree_bytes: u32 = 0,
    /// Inferred or declared `EffectCapabilityMask`.
    inferred_effects: EffectCapabilityMask = .{},
    /// Explicit and verified `@no_alloc` / `@no_panic` / `@no_block` / scratch contract mask.
    contracts_scratch: FnContractScratchMask = .{},
    /// Low 8 bits of `ret_provenance_mask`.
    ret_borrow_param_mask: u8 = 0,
    /// Structured `/|` and parameter/return entries attached to this symbol.
    entries: []const CxdDocEntryInput = &.{},
    /// Owned error variants when `kind` is an error `enum` or error `struct`.
    error_variants: []const CxdErrorVariantInput = &.{},
};

/// Half-open index window `[start .. start + count)` into `CxdView.symbols`.
pub const CxdSymbolRange = struct {
    /// First matching symbol index in `CxdView.symbols`.
    start: u32 = 0,
    /// Number of consecutive symbols sharing the queried `symbol_path_hash`.
    count: u32 = 0,
};

/// Arena-friendly builder that interns strings, sorts tables canonically, and emits `.cxd` bytes.
pub const CxdBuilder = struct {
    /// Backing allocator used while accumulating pending tables and string slab bytes.
    allocator: std.mem.Allocator,
    /// Pending unsorted symbol descriptors paired with pre-interned offsets.
    pending_symbols: std.ArrayListUnmanaged(PendingSymbol) = .empty,
    /// Contiguous `CxdDocEntry` table accumulated across all added symbols.
    entries: std.ArrayListUnmanaged(CxdDocEntry) = .empty,
    /// Contiguous `CxdErrorVariant` table accumulated across all added error types.
    error_variants: std.ArrayListUnmanaged(CxdErrorVariant) = .empty,
    /// Deduplicated contiguous UTF-8 string slab.
    string_slab: std.ArrayListUnmanaged(u8) = .empty,
    /// $O(1)$ deduplication map from interned UTF-8 string content to slab byte offset.
    intern_map: std.StringHashMapUnmanaged(u32) = .empty,

    /// Internal pre-sorted symbol bundle retaining its source `decl_ordinal` before index remapping.
    const PendingSymbol = struct {
        /// Wire symbol record with slab offsets populated.
        record: CxdSymbolRecord,
        /// Parallel metadata record with file path and error-variant span populated.
        meta: CxdSymbolMeta,
        /// Source declaration ordinal within `record.parent_path_hash`.
        decl_ordinal: u32,
    };

    /// Initializes an empty `CxdBuilder` backed by `allocator`.
    pub fn init(allocator: std.mem.Allocator) CxdBuilder {
        return .{ .allocator = allocator };
    }

    /// Releases all intermediate builder buffers.
    pub fn deinit(self: *CxdBuilder) void {
        var key_it = self.intern_map.keyIterator();
        while (key_it.next()) |key_ptr| {
            self.allocator.free(key_ptr.*);
        }
        self.intern_map.deinit(self.allocator);
        self.pending_symbols.deinit(self.allocator);
        self.entries.deinit(self.allocator);
        self.error_variants.deinit(self.allocator);
        self.string_slab.deinit(self.allocator);
        self.* = undefined;
    }

    /// Interns `text` into `string_slab` (deduplicating identical UTF-8 slices in $O(1)$).
    pub fn internString(self: *CxdBuilder, text: []const u8) !struct { off: u32, len: u16 } {
        if (text.len == 0) return .{ .off = 0, .len = 0 };
        const clamped = clampValidUtf8Prefix(text, std.math.maxInt(u16));
        if (self.intern_map.get(clamped)) |existing_off| {
            return .{ .off = existing_off, .len = @intCast(clamped.len) };
        }
        if (self.string_slab.items.len + clamped.len > std.math.maxInt(u32)) {
            return error.Overflow;
        }
        const new_off: u32 = @intCast(self.string_slab.items.len);
        try self.string_slab.appendSlice(self.allocator, clamped);
        const owned_key = try self.allocator.dupe(u8, clamped);
        errdefer self.allocator.free(owned_key);
        try self.intern_map.put(self.allocator, owned_key, new_off);
        return .{ .off = new_off, .len = @intCast(clamped.len) };
    }

    /// Appends contiguous `(name || ty_str || default_str)` triple for a `CxdDocEntry`.
    fn internEntryTriple(
        self: *CxdBuilder,
        name: []const u8,
        ty_str: []const u8,
        default_str: []const u8,
    ) !struct { off: u32, name_len: u8, ty_len: u8, def_len: u8 } {
        const clamped_name = clampValidUtf8Prefix(name, std.math.maxInt(u8));
        const clamped_ty = clampValidUtf8Prefix(ty_str, std.math.maxInt(u8));
        const clamped_def = clampValidUtf8Prefix(default_str, std.math.maxInt(u8));
        const total_len = clamped_name.len + clamped_ty.len + clamped_def.len;
        if (total_len == 0) {
            return .{ .off = 0, .name_len = 0, .ty_len = 0, .def_len = 0 };
        }
        if (self.string_slab.items.len + total_len > std.math.maxInt(u32)) {
            return error.Overflow;
        }
        const start_off: u32 = @intCast(self.string_slab.items.len);
        try self.string_slab.appendSlice(self.allocator, clamped_name);
        try self.string_slab.appendSlice(self.allocator, clamped_ty);
        try self.string_slab.appendSlice(self.allocator, clamped_def);
        return .{
            .off = start_off,
            .name_len = @intCast(clamped_name.len),
            .ty_len = @intCast(clamped_ty.len),
            .def_len = @intCast(clamped_def.len),
        };
    }

    /// Adds a symbol together with its structured doc entries and optional error-enum variants.
    pub fn addSymbol(self: *CxdBuilder, input: CxdSymbolInput) !void {
        const fqn_span = try self.internString(input.fqn);
        const sig_span = try self.internString(input.signature);
        const sum_span = try self.internString(input.summary);
        const file_span = try self.internString(input.file_path);

        const entry_start: u32 = @intCast(self.entries.items.len);
        const max_entries = @min(input.entries.len, std.math.maxInt(u8));
        for (input.entries[0..max_entries]) |entry_in| {
            const triple = try self.internEntryTriple(
                entry_in.name,
                entry_in.ty_str,
                entry_in.default_str,
            );
            const doc_span = try self.internString(entry_in.doc_str);
            try self.entries.append(self.allocator, .{
                .meta_str_off = triple.off,
                .doc_str_off = doc_span.off,
                .doc_byte_len = doc_span.len,
                .name_byte_len = triple.name_len,
                .ty_byte_len = triple.ty_len,
                .default_byte_len = triple.def_len,
                .kind = entry_in.kind,
                .param_meta = entry_in.param_meta,
                ._reserved = 0,
            });
        }

        const err_start: u32 = @intCast(self.error_variants.items.len);
        const max_errs = @min(input.error_variants.len, std.math.maxInt(u16));
        for (input.error_variants[0..max_errs]) |err_in| {
            const name_span = try self.internString(err_in.name);
            const doc_span = try self.internString(err_in.doc_str);
            const pay_span = try self.internString(err_in.payload_ty);
            try self.error_variants.append(self.allocator, .{
                .owner_enum_hash = err_in.owner_enum_hash,
                .from_enum_hash = err_in.from_enum_hash,
                .name_str_off = name_span.off,
                .doc_str_off = doc_span.off,
                .payload_ty_off = pay_span.off,
                .name_byte_len = name_span.len,
                .doc_byte_len = doc_span.len,
                .payload_ty_len = pay_span.len,
                .flags = err_in.flags,
                ._reserved = 0,
            });
        }

        const sym_hash = computeSymbolPathHash(
            self.string_slab.items[fqn_span.off .. fqn_span.off + fqn_span.len],
        );
        const parent_hash: u64 = if (input.parent_fqn.len == 0)
            0
        else
            computeSymbolPathHash(input.parent_fqn);
        const err_hash: u64 = if (input.error_type_fqn.len == 0)
            0
        else
            computeSymbolPathHash(input.error_type_fqn);

        try self.pending_symbols.append(self.allocator, .{
            .record = .{
                .symbol_path_hash = sym_hash,
                .parent_path_hash = parent_hash,
                .error_enum_path_hash = err_hash,
                .fqn_str_off = fqn_span.off,
                .sig_str_off = sig_span.off,
                .summary_str_off = sum_span.off,
                .doc_entry_start = entry_start,
                .max_subtree_bytes = input.max_subtree_bytes,
                .fqn_byte_len = fqn_span.len,
                .sig_byte_len = sig_span.len,
                .summary_byte_len = sum_span.len,
                .inferred_effects = input.inferred_effects,
                .contracts_scratch = input.contracts_scratch,
                .doc_entry_count = @intCast(max_entries),
                .kind = input.kind,
                .ret_borrow_param_mask = input.ret_borrow_param_mask,
                ._pad = @splat(0),
            },
            .meta = .{
                .file_str_off = file_span.off,
                .decl_line_1b = @max(@as(u32, 1), input.decl_line_1b),
                .err_var_start = err_start,
                .file_byte_len = file_span.len,
                .err_var_count = @intCast(max_errs),
            },
            .decl_ordinal = input.decl_ordinal,
        });
    }

    /// Sorts accumulated tables, deduplicates exact FQN collisions, and serializes an `align(8)` `.cxd` buffer.
    pub fn finishAlloc(
        self: *CxdBuilder,
        out_allocator: std.mem.Allocator,
        cxi_blake3: [32]u8,
    ) ![]align(8) u8 {
        const slab = self.string_slab.items;
        std.mem.sort(PendingSymbol, self.pending_symbols.items, slab, struct {
            /// Orders symbols strictly by `(symbol_path_hash ASC, fqn_bytes ASC, decl_ordinal ASC)`.
            fn lessThan(slab_bytes: []const u8, lhs: PendingSymbol, rhs: PendingSymbol) bool {
                if (lhs.record.symbol_path_hash != rhs.record.symbol_path_hash) {
                    return lhs.record.symbol_path_hash < rhs.record.symbol_path_hash;
                }
                const lhs_fqn = slab_bytes[lhs.record.fqn_str_off .. lhs.record.fqn_str_off + lhs.record.fqn_byte_len];
                const rhs_fqn = slab_bytes[rhs.record.fqn_str_off .. rhs.record.fqn_str_off + rhs.record.fqn_byte_len];
                const cmp = std.mem.order(u8, lhs_fqn, rhs_fqn);
                if (cmp != .eq) return cmp == .lt;
                return lhs.decl_ordinal < rhs.decl_ordinal;
            }
        }.lessThan);

        // Deduplicate any identical FQN entries (e.g., re-exported aliases colliding on same FQN):
        var unique_count: usize = 0;
        for (self.pending_symbols.items) |item| {
            if (unique_count > 0) {
                const prev = self.pending_symbols.items[unique_count - 1];
                if (prev.record.symbol_path_hash == item.record.symbol_path_hash) {
                    const prev_fqn = slab[prev.record.fqn_str_off .. prev.record.fqn_str_off + prev.record.fqn_byte_len];
                    const cur_fqn = slab[item.record.fqn_str_off .. item.record.fqn_str_off + item.record.fqn_byte_len];
                    if (std.mem.eql(u8, prev_fqn, cur_fqn)) continue;
                }
            }
            self.pending_symbols.items[unique_count] = item;
            unique_count += 1;
        }
        self.pending_symbols.items.len = unique_count;

        const sorted_records = try self.allocator.alloc(CxdSymbolRecord, unique_count);
        defer self.allocator.free(sorted_records);
        const sorted_metas = try self.allocator.alloc(CxdSymbolMeta, unique_count);
        defer self.allocator.free(sorted_metas);
        const child_indices = try self.allocator.alloc(CxdChildIndex, unique_count);
        defer self.allocator.free(child_indices);

        for (self.pending_symbols.items, 0..) |pending, idx| {
            sorted_records[idx] = pending.record;
            sorted_metas[idx] = pending.meta;
            child_indices[idx] = .{
                .parent_path_hash = pending.record.parent_path_hash,
                .decl_ordinal = pending.decl_ordinal,
                .symbol_index = @intCast(idx),
            };
        }

        std.mem.sort(CxdChildIndex, child_indices, {}, struct {
            /// Orders child edges by `(parent_path_hash ASC, decl_ordinal ASC, symbol_index ASC)`.
            fn lessThan(_: void, lhs: CxdChildIndex, rhs: CxdChildIndex) bool {
                if (lhs.parent_path_hash != rhs.parent_path_hash) {
                    return lhs.parent_path_hash < rhs.parent_path_hash;
                }
                if (lhs.decl_ordinal != rhs.decl_ordinal) {
                    return lhs.decl_ordinal < rhs.decl_ordinal;
                }
                return lhs.symbol_index < rhs.symbol_index;
            }
        }.lessThan);

        return serializeCxdSidecar(out_allocator, .{
            .cxi_blake3 = cxi_blake3,
            .symbols = sorted_records,
            .metas = sorted_metas,
            .children = child_indices,
            .entries = self.entries.items,
            .error_variants = self.error_variants.items,
            .string_slab = slab,
        });
    }
};

/// Pre-sorted table slices passed to `serializeCxdSidecar`.
pub const CxdSerializeTables = struct {
    /// Paired `.cxi` digest stored in `CxdHeader.cxi_blake3`.
    cxi_blake3: [32]u8 = @splat(0),
    /// Sorted `CxdSymbolRecord` rows (`(symbol_path_hash ASC, fqn_bytes ASC)`).
    symbols: []const CxdSymbolRecord,
    /// Parallel `CxdSymbolMeta` rows (`metas.len == symbols.len`).
    metas: []const CxdSymbolMeta,
    /// Sorted `CxdChildIndex` rows (`children.len == symbols.len`, `(parent_path_hash, decl_ordinal)`).
    children: []const CxdChildIndex,
    /// Structured `CxdDocEntry` table.
    entries: []const CxdDocEntry,
    /// Structured `CxdErrorVariant` table.
    error_variants: []const CxdErrorVariant,
    /// Validated UTF-8 string slab referenced by all `(off, len)` fields.
    string_slab: []const u8,
};

/// Zero-copy, bounds-verified read-only view over an 8-byte-aligned `.cxd` binary sidecar buffer.
pub const CxdView = struct {
    /// Validated 64-byte header at `raw_bytes[0..64]`.
    header: *align(8) const CxdHeader,
    /// Sorted 64-byte symbol records (`symbol_count` items).
    symbols: []align(8) const CxdSymbolRecord,
    /// Parallel 16-byte symbol source/error metadata (`symbol_count` items).
    metas: []align(8) const CxdSymbolMeta,
    /// Sorted 16-byte parent-to-child declaration order index (`symbol_count` items).
    children: []align(8) const CxdChildIndex,
    /// 16-byte structured `/|` contract and parameter entries (`entry_count` items).
    entries: []align(8) const CxdDocEntry,
    /// 40-byte error-enum variant records (`error_variant_count` items).
    error_variants: []align(8) const CxdErrorVariant,
    /// Validated UTF-8 string slab (`string_slab_bytes` bytes).
    string_slab: []const u8,

    /// Projects an $O(1)$ `CxdView` over an already-verified 8-byte-aligned `.cxd` buffer (`BoundedMetadataLru` fast path).
    pub fn fromVerifiedAlignedBytes(aligned_bytes: []align(8) const u8) CxdParseError!CxdView {
        if (aligned_bytes.len < @sizeOf(CxdHeader)) return error.BufferTooSmall;
        if (aligned_bytes.len > MAX_CXD_BYTES) return error.BufferTooLarge;
        if ((@intFromPtr(aligned_bytes.ptr) & 7) != 0) return error.UnalignedBuffer;

        const hdr = std.mem.bytesAsValue(CxdHeader, aligned_bytes[0..64]);
        if (!std.mem.eql(u8, &hdr.magic, "CXD1")) return error.InvalidMagic;
        if (hdr.version != CXD_SCHEMA_VERSION) return error.UnsupportedVersion;
        if (hdr.flags != 0) return error.UnsupportedFlags;

        const sym_count: usize = hdr.symbol_count;
        const entry_count: usize = hdr.entry_count;
        const err_count: usize = hdr.error_variant_count;
        const slab_len: usize = hdr.string_slab_bytes;

        const sym_bytes = std.math.mul(usize, sym_count, @sizeOf(CxdSymbolRecord)) catch return error.SizeOverflow;
        const meta_bytes = std.math.mul(usize, sym_count, @sizeOf(CxdSymbolMeta)) catch return error.SizeOverflow;
        const child_bytes = std.math.mul(usize, sym_count, @sizeOf(CxdChildIndex)) catch return error.SizeOverflow;
        const entry_bytes = std.math.mul(usize, entry_count, @sizeOf(CxdDocEntry)) catch return error.SizeOverflow;
        const err_bytes = std.math.mul(usize, err_count, @sizeOf(CxdErrorVariant)) catch return error.SizeOverflow;

        const sym_off: usize = @sizeOf(CxdHeader);
        const meta_off = std.math.add(usize, sym_off, sym_bytes) catch return error.SizeOverflow;
        const child_off = std.math.add(usize, meta_off, meta_bytes) catch return error.SizeOverflow;
        const entry_off = std.math.add(usize, child_off, child_bytes) catch return error.SizeOverflow;
        const err_off = std.math.add(usize, entry_off, entry_bytes) catch return error.SizeOverflow;
        const slab_off = std.math.add(usize, err_off, err_bytes) catch return error.SizeOverflow;
        const total_expected = std.math.add(usize, slab_off, slab_len) catch return error.SizeOverflow;
        if (total_expected != aligned_bytes.len) return error.LengthMismatch;

        return .{
            .header = hdr,
            .symbols = @alignCast(std.mem.bytesAsSlice(CxdSymbolRecord, aligned_bytes[sym_off..meta_off])),
            .metas = @alignCast(std.mem.bytesAsSlice(CxdSymbolMeta, aligned_bytes[meta_off..child_off])),
            .children = @alignCast(std.mem.bytesAsSlice(CxdChildIndex, aligned_bytes[child_off..entry_off])),
            .entries = @alignCast(std.mem.bytesAsSlice(CxdDocEntry, aligned_bytes[entry_off..err_off])),
            .error_variants = @alignCast(std.mem.bytesAsSlice(CxdErrorVariant, aligned_bytes[err_off..slab_off])),
            .string_slab = aligned_bytes[slab_off..total_expected],
        };
    }

    /// Validates an untrusted `.cxd` byte buffer (`<= 32 MiB`, `align(8)`, `BLAKE3`, bounds, sort, UTF-8).
    pub fn parseAndValidate(bytes: []const u8) CxdParseError!CxdView {
        // [1] Enforce size bounds, 8-byte pointer alignment, magic, version, and zeroed flags:
        if (bytes.len < @sizeOf(CxdHeader)) return error.BufferTooSmall;
        if (bytes.len > MAX_CXD_BYTES) return error.BufferTooLarge;
        if ((@intFromPtr(bytes.ptr) & 7) != 0) return error.UnalignedBuffer;

        const aligned_bytes: []align(8) const u8 = @alignCast(bytes);
        const hdr = std.mem.bytesAsValue(CxdHeader, aligned_bytes[0..64]);
        if (!std.mem.eql(u8, &hdr.magic, "CXD1")) return error.InvalidMagic;
        if (hdr.version != CXD_SCHEMA_VERSION) return error.UnsupportedVersion;
        if (hdr.flags != 0) return error.UnsupportedFlags;

        // [2] Compute all table boundaries using checked overflow-safe arithmetic:
        const sym_count: usize = hdr.symbol_count;
        const entry_count: usize = hdr.entry_count;
        const err_count: usize = hdr.error_variant_count;
        const slab_len: usize = hdr.string_slab_bytes;

        const sym_bytes = std.math.mul(usize, sym_count, @sizeOf(CxdSymbolRecord)) catch return error.SizeOverflow;
        const meta_bytes = std.math.mul(usize, sym_count, @sizeOf(CxdSymbolMeta)) catch return error.SizeOverflow;
        const child_bytes = std.math.mul(usize, sym_count, @sizeOf(CxdChildIndex)) catch return error.SizeOverflow;
        const entry_bytes = std.math.mul(usize, entry_count, @sizeOf(CxdDocEntry)) catch return error.SizeOverflow;
        const err_bytes = std.math.mul(usize, err_count, @sizeOf(CxdErrorVariant)) catch return error.SizeOverflow;

        const sym_off: usize = @sizeOf(CxdHeader);
        const meta_off = std.math.add(usize, sym_off, sym_bytes) catch return error.SizeOverflow;
        const child_off = std.math.add(usize, meta_off, meta_bytes) catch return error.SizeOverflow;
        const entry_off = std.math.add(usize, child_off, child_bytes) catch return error.SizeOverflow;
        const err_off = std.math.add(usize, entry_off, entry_bytes) catch return error.SizeOverflow;
        const slab_off = std.math.add(usize, err_off, err_bytes) catch return error.SizeOverflow;
        const total_expected = std.math.add(usize, slab_off, slab_len) catch return error.SizeOverflow;
        if (total_expected != aligned_bytes.len) return error.LengthMismatch;

        // [3] Verify body integrity (`body_blake3_lo64`) before trusting any interior offset or tag:
        if (computeBodyBlake3Lo64(aligned_bytes[64..]) != hdr.body_blake3_lo64) {
            return error.BodyDigestMismatch;
        }

        // [4] Validate the entire UTF-8 string slab in one vectorized pass:
        const slab = aligned_bytes[slab_off..total_expected];
        if (!std.unicode.utf8ValidateSlice(slab)) {
            return error.InvalidUtf8StringSlab;
        }

        // [5] Validate raw enum discriminant and reserved bytes BEFORE casting untrusted bytes to typed structs:
        var i: usize = 0;
        while (i < sym_count) : (i += 1) {
            const rec_base = sym_off + i * @sizeOf(CxdSymbolRecord);
            if ((aligned_bytes[rec_base + 51] & 0xF0) != 0) {
                return error.InvalidEnumTag;
            }
            if (aligned_bytes[rec_base + 55] > @intFromEnum(CxdSymbolKind.constant)) {
                return error.InvalidEnumDiscriminant;
            }
            for (aligned_bytes[rec_base + 57 .. rec_base + 64]) |pad_byte| {
                if (pad_byte != 0) return error.InvalidReservedBytes;
            }
        }
        i = 0;
        while (i < entry_count) : (i += 1) {
            const ent_base = entry_off + i * @sizeOf(CxdDocEntry);
            if (aligned_bytes[ent_base + 13] > @intFromEnum(CxdDocEntryKind.unsafe_contract)) {
                return error.InvalidEnumDiscriminant;
            }
            const raw_param_meta = aligned_bytes[ent_base + 14];
            if ((raw_param_meta & 0x03) > @intFromEnum(CxdParamZone.kw_only)) {
                return error.InvalidEnumDiscriminant;
            }
            if (((raw_param_meta >> 2) & 0x07) > @intFromEnum(CxdParamPassMode.out_param)) {
                return error.InvalidEnumDiscriminant;
            }
            if ((raw_param_meta & 0xC0) != 0 or aligned_bytes[ent_base + 15] != 0) {
                return error.InvalidReservedBytes;
            }
        }

        const sym_slice: []align(8) const CxdSymbolRecord = @alignCast(
            std.mem.bytesAsSlice(CxdSymbolRecord, aligned_bytes[sym_off..meta_off]),
        );
        const meta_slice: []align(8) const CxdSymbolMeta = @alignCast(
            std.mem.bytesAsSlice(CxdSymbolMeta, aligned_bytes[meta_off..child_off]),
        );
        const child_slice: []align(8) const CxdChildIndex = @alignCast(
            std.mem.bytesAsSlice(CxdChildIndex, aligned_bytes[child_off..entry_off]),
        );
        const entry_slice: []align(8) const CxdDocEntry = @alignCast(
            std.mem.bytesAsSlice(CxdDocEntry, aligned_bytes[entry_off..err_off]),
        );
        const err_slice: []align(8) const CxdErrorVariant = @alignCast(
            std.mem.bytesAsSlice(CxdErrorVariant, aligned_bytes[err_off..slab_off]),
        );

        // [6] Validate every symbol's `(off, len)` spans, sub-ranges, and strict `(hash ASC, fqn ASC)` order:
        for (sym_slice, 0..) |rec, sym_idx| {
            try validateUtf8Subslice(slab, rec.fqn_str_off, rec.fqn_byte_len);
            try validateUtf8Subslice(slab, rec.sig_str_off, rec.sig_byte_len);
            try validateUtf8Subslice(slab, rec.summary_str_off, rec.summary_byte_len);

            const ent_end = std.math.add(usize, rec.doc_entry_start, rec.doc_entry_count) catch {
                return error.EntrySpanOutOfBounds;
            };
            if (ent_end > entry_count) return error.EntrySpanOutOfBounds;

            const meta = meta_slice[sym_idx];
            try validateUtf8Subslice(slab, meta.file_str_off, meta.file_byte_len);
            const err_end = std.math.add(usize, meta.err_var_start, meta.err_var_count) catch {
                return error.ErrorVariantSpanOutOfBounds;
            };
            if (err_end > err_count) return error.ErrorVariantSpanOutOfBounds;

            if (sym_idx > 0) {
                const prev = sym_slice[sym_idx - 1];
                if (prev.symbol_path_hash > rec.symbol_path_hash) {
                    return error.UnsortedSymbolRecords;
                }
                if (prev.symbol_path_hash == rec.symbol_path_hash) {
                    const prev_fqn = slab[prev.fqn_str_off .. prev.fqn_str_off + prev.fqn_byte_len];
                    const cur_fqn = slab[rec.fqn_str_off .. rec.fqn_str_off + rec.fqn_byte_len];
                    if (std.mem.order(u8, prev_fqn, cur_fqn) != .lt) {
                        return error.UnsortedSymbolRecords;
                    }
                }
            }
        }

        // [7] Validate `CxdChildIndex` bounds, parent-hash consistency, and strict `(parent_hash, decl_ordinal, symbol_index)` order:
        for (child_slice, 0..) |child, child_idx| {
            if (child.symbol_index >= sym_count) return error.ChildIndexOutOfBounds;
            if (sym_slice[child.symbol_index].parent_path_hash != child.parent_path_hash) {
                return error.ChildParentHashMismatch;
            }
            if (child_idx > 0) {
                const prev_child = child_slice[child_idx - 1];
                if (prev_child.parent_path_hash > child.parent_path_hash) {
                    return error.UnsortedChildIndex;
                }
                if (prev_child.parent_path_hash == child.parent_path_hash and
                    (prev_child.decl_ordinal > child.decl_ordinal or
                        (prev_child.decl_ordinal == child.decl_ordinal and
                            prev_child.symbol_index >= child.symbol_index)))
                {
                    return error.UnsortedChildIndex;
                }
            }
        }

        // [8] Validate `CxdDocEntry` and `CxdErrorVariant` string slab spans (`wasm32` overflow-safe):
        for (entry_slice) |ent| {
            const name_off: usize = ent.meta_str_off;
            try validateUtf8SubsliceUsize(slab, name_off, ent.name_byte_len);
            const ty_off = std.math.add(usize, name_off, ent.name_byte_len) catch {
                return error.StringSpanOutOfBounds;
            };
            try validateUtf8SubsliceUsize(slab, ty_off, ent.ty_byte_len);
            const def_off = std.math.add(usize, ty_off, ent.ty_byte_len) catch {
                return error.StringSpanOutOfBounds;
            };
            try validateUtf8SubsliceUsize(slab, def_off, ent.default_byte_len);
            try validateUtf8Subslice(slab, ent.doc_str_off, ent.doc_byte_len);
        }
        for (err_slice) |err_var| {
            if ((err_var.flags & ~(CXD_ERR_VAR_FROM_DELEGATE | CXD_ERR_VAR_STRUCT_SUMMARY)) != 0) {
                return error.InvalidEnumTag;
            }
            if (err_var._reserved != 0) return error.InvalidReservedBytes;
            try validateUtf8Subslice(slab, err_var.name_str_off, err_var.name_byte_len);
            try validateUtf8Subslice(slab, err_var.doc_str_off, err_var.doc_byte_len);
            try validateUtf8Subslice(slab, err_var.payload_ty_off, err_var.payload_ty_len);
        }

        return .{
            .header = hdr,
            .symbols = sym_slice,
            .metas = meta_slice,
            .children = child_slice,
            .entries = entry_slice,
            .error_variants = err_slice,
            .string_slab = slab,
        };
    }

    /// Looks up `fqn` in $O(\log N)$ via `lowerBound` + exact UTF-8 byte comparison (100% collision-safe).
    pub fn findSymbolIndex(self: CxdView, fqn: []const u8) ?u32 {
        const target_hash = computeSymbolPathHash(fqn);
        const range = self.findSymbolIndicesByHash(target_hash);
        var offset: u32 = 0;
        while (offset < range.count) : (offset += 1) {
            const cand_idx = range.start + offset;
            if (std.mem.eql(u8, self.symbolFqn(cand_idx), fqn)) {
                return cand_idx;
            }
        }
        return null;
    }

    /// Returns the contiguous `[start .. start + count)` symbol index range matching `path_hash` in $O(\log N)$.
    pub fn findSymbolIndicesByHash(self: CxdView, path_hash: u64) CxdSymbolRange {
        var low: usize = 0;
        var high: usize = self.symbols.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (self.symbols[mid].symbol_path_hash < path_hash) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        var end = low;
        while (end < self.symbols.len and self.symbols[end].symbol_path_hash == path_hash) : (end += 1) {}
        return .{
            .start = @intCast(low),
            .count = @intCast(end - low),
        };
    }

    /// Returns the slice of `CxdChildIndex` edges for `parent_hash` in exact declaration order ($O(\log N)$).
    pub fn childrenForParentHash(self: CxdView, parent_hash: u64) []const CxdChildIndex {
        var low: usize = 0;
        var high: usize = self.children.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (self.children[mid].parent_path_hash < parent_hash) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        var end = low;
        while (end < self.children.len and self.children[end].parent_path_hash == parent_hash) : (end += 1) {}
        return self.children[low..end];
    }

    /// Returns `true` when `symbol_idx` is a verified direct child of `parent_fqn` (`""` for root modules).
    pub fn isDirectChildOfParentFqn(self: CxdView, symbol_idx: u32, parent_fqn: []const u8) bool {
        if (symbol_idx >= self.symbols.len) return false;
        if (parent_fqn.len == 0) {
            return self.symbols[symbol_idx].kind == .module;
        }
        const child_fqn = self.symbolFqn(symbol_idx);
        return child_fqn.len > parent_fqn.len + 1 and
            std.mem.startsWith(u8, child_fqn, parent_fqn) and
            child_fqn[parent_fqn.len] == '.' and
            std.mem.indexOfScalar(u8, child_fqn[parent_fqn.len + 1 ..], '.') == null;
    }

    /// Returns the structured `CxdDocEntry` slice attached to `symbol_idx`.
    pub inline fn entriesForSymbol(self: CxdView, symbol_idx: u32) []const CxdDocEntry {
        const rec = self.symbols[symbol_idx];
        return self.entries[rec.doc_entry_start .. rec.doc_entry_start + rec.doc_entry_count];
    }

    /// Returns the `CxdErrorVariant` slice owned by `symbol_idx`.
    pub inline fn errorVariantsForSymbol(self: CxdView, symbol_idx: u32) []const CxdErrorVariant {
        const meta = self.metas[symbol_idx];
        return self.error_variants[meta.err_var_start .. meta.err_var_start + meta.err_var_count];
    }

    /// Borrows the canonical UTF-8 FQN of `symbol_idx` in $O(1)$.
    pub inline fn symbolFqn(self: CxdView, symbol_idx: u32) []const u8 {
        const rec = self.symbols[symbol_idx];
        return self.string_slab[rec.fqn_str_off .. rec.fqn_str_off + rec.fqn_byte_len];
    }

    /// Borrows the canonical `.cx` declaration signature of `symbol_idx` in $O(1)$.
    pub inline fn symbolSignature(self: CxdView, symbol_idx: u32) []const u8 {
        const rec = self.symbols[symbol_idx];
        return self.string_slab[rec.sig_str_off .. rec.sig_str_off + rec.sig_byte_len];
    }

    /// Borrows the stripped `/|` or `/#` Summary + Details text of `symbol_idx` in $O(1)$.
    pub inline fn symbolSummary(self: CxdView, symbol_idx: u32) []const u8 {
        const rec = self.symbols[symbol_idx];
        return self.string_slab[rec.summary_str_off .. rec.summary_str_off + rec.summary_byte_len];
    }

    /// Borrows the POSIX source file path of `symbol_idx` in $O(1)$.
    pub inline fn symbolFilePath(self: CxdView, symbol_idx: u32) []const u8 {
        const meta = self.metas[symbol_idx];
        return self.string_slab[meta.file_str_off .. meta.file_str_off + meta.file_byte_len];
    }

    /// Borrows the `name` slice (or `ret.ok` type when `entry.kind == .returns`) of `entry` in $O(1)$.
    pub inline fn entryName(self: CxdView, entry: CxdDocEntry) []const u8 {
        const start: usize = entry.meta_str_off;
        return self.string_slab[start .. start + entry.name_byte_len];
    }

    /// Borrows the parameter type slice (or `ret.err` type when `entry.kind == .returns`) of `entry` in $O(1)$.
    pub inline fn entryType(self: CxdView, entry: CxdDocEntry) []const u8 {
        const start: usize = @as(usize, entry.meta_str_off) + entry.name_byte_len;
        return self.string_slab[start .. start + entry.ty_byte_len];
    }

    /// Borrows the parameter default expression slice of `entry` in $O(1)`.
    pub inline fn entryDefault(self: CxdView, entry: CxdDocEntry) []const u8 {
        const start: usize = @as(usize, entry.meta_str_off) + entry.name_byte_len + entry.ty_byte_len;
        return self.string_slab[start .. start + entry.default_byte_len];
    }

    /// Borrows the stripped `/|` prose slice of `entry` in $O(1)`.
    pub inline fn entryDoc(self: CxdView, entry: CxdDocEntry) []const u8 {
        return self.string_slab[entry.doc_str_off .. entry.doc_str_off + entry.doc_byte_len];
    }

    /// Borrows the identifier slice of `err_var` in $O(1)`.
    pub inline fn errorVariantName(self: CxdView, err_var: CxdErrorVariant) []const u8 {
        return self.string_slab[err_var.name_str_off .. err_var.name_str_off + err_var.name_byte_len];
    }

    /// Borrows the optional payload type slice of `err_var` in $O(1)`.
    pub inline fn errorVariantPayloadType(self: CxdView, err_var: CxdErrorVariant) []const u8 {
        return self.string_slab[err_var.payload_ty_off .. err_var.payload_ty_off + err_var.payload_ty_len];
    }

    /// Borrows the stripped `/|` docstring slice of `err_var` in $O(1)`.
    pub inline fn errorVariantDoc(self: CxdView, err_var: CxdErrorVariant) []const u8 {
        return self.string_slab[err_var.doc_str_off .. err_var.doc_str_off + err_var.doc_byte_len];
    }
};

// --------------------------------------- CONSTS ----------------------------------------

/// Binary `.cxd` wire schema version (`1`).
pub const CXD_SCHEMA_VERSION: u16 = 1;
/// Hard upper bound (`32 MiB`) enforced on untrusted `.cxd` buffers before reading payloads.
pub const MAX_CXD_BYTES: usize = 32 * 1024 * 1024;
/// Flag bit on `CxdErrorVariant.flags` indicating `@from` delegation to `from_enum_hash`.
pub const CXD_ERR_VAR_FROM_DELEGATE: u16 = 1 << 0;
/// Flag bit on `CxdErrorVariant.flags` indicating a struct-backed error summary (e.g., `IoError` -> `IoErrorKind`).
pub const CXD_ERR_VAR_STRUCT_SUMMARY: u16 = 1 << 1;

comptime {
    std.debug.assert(@sizeOf(CxdHeader) == 64);
    std.debug.assert(@alignOf(CxdHeader) == 8);
    std.debug.assert(@sizeOf(CxdSymbolRecord) == 64);
    std.debug.assert(@alignOf(CxdSymbolRecord) == 8);
    std.debug.assert(@offsetOf(CxdSymbolRecord, "inferred_effects") == 50);
    std.debug.assert(@offsetOf(CxdSymbolRecord, "kind") == 55);
    std.debug.assert(@offsetOf(CxdSymbolRecord, "_pad") == 57);
    std.debug.assert(@sizeOf(CxdSymbolMeta) == 16);
    std.debug.assert(@alignOf(CxdSymbolMeta) == 4);
    std.debug.assert(@sizeOf(CxdChildIndex) == 16);
    std.debug.assert(@alignOf(CxdChildIndex) == 8);
    std.debug.assert(@sizeOf(CxdDocEntry) == 16);
    std.debug.assert(@alignOf(CxdDocEntry) == 4);
    std.debug.assert(@offsetOf(CxdDocEntry, "kind") == 13);
    std.debug.assert(@offsetOf(CxdDocEntry, "param_meta") == 14);
    std.debug.assert(@offsetOf(CxdDocEntry, "_reserved") == 15);
    std.debug.assert(@sizeOf(CxdErrorVariant) == 40);
    std.debug.assert(@alignOf(CxdErrorVariant) == 8);
}

// -------------------------------------- INTERNALS --------------------------------------

/// Validates `(off, len)` inside an already UTF-8-verified `slab`, rejecting split multi-byte codepoints.
fn validateUtf8Subslice(slab: []const u8, off: u32, len: u16) CxdParseError!void {
    return validateUtf8SubsliceUsize(slab, off, len);
}

/// Validates `(off, len)` (`usize`) inside an already UTF-8-verified `slab` in $O(1)$.
fn validateUtf8SubsliceUsize(slab: []const u8, off: usize, len: usize) CxdParseError!void {
    if (len == 0) {
        if (off > slab.len) return error.StringSpanOutOfBounds;
        return;
    }
    const end = std.math.add(usize, off, len) catch return error.StringSpanOutOfBounds;
    if (end > slab.len) return error.StringSpanOutOfBounds;
    if ((slab[off] & 0xC0) == 0x80) return error.Utf8CodepointSplit;
    if (end < slab.len and (slab[end] & 0xC0) == 0x80) return error.Utf8CodepointSplit;
}

/// Truncates `text` to at most `max_bytes` without splitting a multi-byte UTF-8 sequence.
fn clampValidUtf8Prefix(text: []const u8, max_bytes: usize) []const u8 {
    if (text.len <= max_bytes) return text;
    var cut = max_bytes;
    while (cut > 0 and (text[cut] & 0xC0) == 0x80) : (cut -= 1) {}
    return text[0..cut];
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Computes the canonical non-zero 64-bit `Wyhash(0, fqn)` lookup key (`0` reserved for root/infallible sentinels).
pub inline fn computeSymbolPathHash(fqn: []const u8) u64 {
    const digest = std.hash.Wyhash.hash(0, fqn);
    return if (digest == 0) 1 else digest;
}

/// Computes the little-endian low 64 bits of unkeyed `BLAKE3(body_bytes)` stored in `CxdHeader.body_blake3_lo64`.
pub fn computeBodyBlake3Lo64(body_bytes: []const u8) u64 {
    var digest: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(body_bytes, &digest, .{});
    return std.mem.readInt(u64, digest[0..8], .little);
}

/// Serializes pre-sorted `.cxd` tables into a contiguous 8-byte-aligned buffer stamped with `body_blake3_lo64`.
pub fn serializeCxdSidecar(
    allocator: std.mem.Allocator,
    tables: CxdSerializeTables,
) ![]align(8) u8 {
    if (tables.symbols.len != tables.metas.len or tables.symbols.len != tables.children.len) {
        return error.InvalidTableCardinality;
    }
    if (tables.symbols.len > std.math.maxInt(u32) or
        tables.entries.len > std.math.maxInt(u32) or
        tables.error_variants.len > std.math.maxInt(u32) or
        tables.string_slab.len > std.math.maxInt(u32))
    {
        return error.Overflow;
    }

    const sym_bytes = try std.math.mul(usize, tables.symbols.len, @sizeOf(CxdSymbolRecord));
    const meta_bytes = try std.math.mul(usize, tables.metas.len, @sizeOf(CxdSymbolMeta));
    const child_bytes = try std.math.mul(usize, tables.children.len, @sizeOf(CxdChildIndex));
    const entry_bytes = try std.math.mul(usize, tables.entries.len, @sizeOf(CxdDocEntry));
    const err_bytes = try std.math.mul(usize, tables.error_variants.len, @sizeOf(CxdErrorVariant));

    const sym_off: usize = @sizeOf(CxdHeader);
    const meta_off = try std.math.add(usize, sym_off, sym_bytes);
    const child_off = try std.math.add(usize, meta_off, meta_bytes);
    const entry_off = try std.math.add(usize, child_off, child_bytes);
    const err_off = try std.math.add(usize, entry_off, entry_bytes);
    const slab_off = try std.math.add(usize, err_off, err_bytes);
    const total_bytes = try std.math.add(usize, slab_off, tables.string_slab.len);
    if (total_bytes > MAX_CXD_BYTES) return error.FileTooLarge;

    const out_buf = try allocator.alignedAlloc(u8, .@"8", total_bytes);
    errdefer allocator.free(out_buf);

    @memcpy(out_buf[sym_off..meta_off], std.mem.sliceAsBytes(tables.symbols));
    @memcpy(out_buf[meta_off..child_off], std.mem.sliceAsBytes(tables.metas));
    @memcpy(out_buf[child_off..entry_off], std.mem.sliceAsBytes(tables.children));
    @memcpy(out_buf[entry_off..err_off], std.mem.sliceAsBytes(tables.entries));
    @memcpy(out_buf[err_off..slab_off], std.mem.sliceAsBytes(tables.error_variants));
    @memcpy(out_buf[slab_off..total_bytes], tables.string_slab);

    const hdr = std.mem.bytesAsValue(CxdHeader, out_buf[0..64]);
    hdr.* = .{
        .magic = "CXD1".*,
        .version = CXD_SCHEMA_VERSION,
        .flags = 0,
        .symbol_count = @intCast(tables.symbols.len),
        .entry_count = @intCast(tables.entries.len),
        .error_variant_count = @intCast(tables.error_variants.len),
        .string_slab_bytes = @intCast(tables.string_slab.len),
        .cxi_blake3 = tables.cxi_blake3,
        .body_blake3_lo64 = computeBodyBlake3Lo64(out_buf[64..]),
    };

    // Self-verify invariants in debug/safe builds:
    _ = try CxdView.parseAndValidate(out_buf);
    return out_buf;
}

// ---------------------------------------- TESTS ----------------------------------------

test "test_cxd_builder_round_trip_child_order_and_untrusted_corruption_hardening" {
    const allocator = std.testing.allocator;
    var builder = CxdBuilder.init(allocator);
    defer builder.deinit();

    const io_err_hash = computeSymbolPathHash("cx/io.IoErrorKind");
    try builder.addSymbol(.{
        .fqn = "cx/fs",
        .parent_fqn = "",
        .decl_ordinal = 0,
        .signature = "module cx/fs",
        .summary = "Filesystem primitives and atomic staging.",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 1,
        .kind = .module,
    });
    try builder.addSymbol(.{
        .fqn = "cx/io.IoErrorKind",
        .parent_fqn = "cx/io",
        .decl_ordinal = 0,
        .signature = "pub enum IoErrorKind: u8",
        .summary = "Categorized I/O failure classes.",
        .file_path = "stdlib/cx/io.cx",
        .decl_line_1b = 42,
        .kind = .enum_type,
        .error_variants = &.{
            .{
                .owner_enum_hash = io_err_hash,
                .name = "NotFound",
                .doc_str = "Target path does not exist.",
            },
            .{
                .owner_enum_hash = io_err_hash,
                .name = "PermissionDenied",
                .doc_str = "Insufficient permissions.",
            },
        },
    });
    try builder.addSymbol(.{
        .fqn = "cx/fs.write_atomic",
        .parent_fqn = "cx/fs",
        .decl_ordinal = 1,
        .error_type_fqn = "cx/io.IoErrorKind",
        .signature = "pub fn write_atomic(dest: Path, data: &[u8], /): unit!FsError",
        .summary = "Atomically writes `data` to `dest`.",
        .file_path = "stdlib/cx/fs.cx",
        .decl_line_1b = 120,
        .kind = .function,
        .max_subtree_bytes = 384,
        .inferred_effects = .{ .fs = true, .blocking_sync = true },
        .contracts_scratch = .{ .has_no_alloc = true, .has_no_panic = true },
        .entries = &.{
            .{
                .kind = .value_param,
                .name = "dest",
                .ty_str = "Path",
                .doc_str = "Destination path.",
                .param_meta = .{ .zone = .pos_only, .mode = .val },
            },
            .{
                .kind = .returns,
                .name = "unit",
                .ty_str = "cx/fs.FsError",
            },
        },
    });

    const cxd_bytes = try builder.finishAlloc(allocator, @splat(0xAB));
    defer allocator.free(cxd_bytes);

    try std.testing.expectError(error.UnalignedBuffer, CxdView.parseAndValidate(cxd_bytes[1..]));

    const view = try CxdView.parseAndValidate(cxd_bytes);
    try std.testing.expectEqual(@as(u32, 3), view.header.symbol_count);
    const mod_idx = view.findSymbolIndex("cx/fs") orelse return error.TestUnexpectedResult;
    const fn_idx = view.findSymbolIndex("cx/fs.write_atomic") orelse return error.TestUnexpectedResult;
    try std.testing.expect(view.isDirectChildOfParentFqn(mod_idx, ""));
    try std.testing.expect(!view.isDirectChildOfParentFqn(fn_idx, ""));
    try std.testing.expect(view.isDirectChildOfParentFqn(fn_idx, "cx/fs"));
    try std.testing.expect(!view.isDirectChildOfParentFqn(fn_idx, "cx/io"));
    try std.testing.expectEqualStrings("stdlib/cx/fs.cx", view.symbolFilePath(fn_idx));
    try std.testing.expectEqual(@as(u32, 120), view.metas[fn_idx].decl_line_1b);
    try std.testing.expectEqual(@as(usize, 2), view.entriesForSymbol(fn_idx).len);
    try std.testing.expect(view.findSymbolIndex("cx/fs.nonexistent") == null);

    const fs_children = view.childrenForParentHash(computeSymbolPathHash("cx/fs"));
    try std.testing.expectEqual(@as(usize, 1), fs_children.len);
    try std.testing.expectEqual(fn_idx, fs_children[0].symbol_index);

    // Verify tamper detection on body byte flip:
    const corrupted = try allocator.alignedAlloc(u8, .@"8", cxd_bytes.len);
    defer allocator.free(corrupted);
    @memcpy(corrupted, cxd_bytes);
    corrupted[corrupted.len - 1] ^= 0x01;
    try std.testing.expectError(error.BodyDigestMismatch, CxdView.parseAndValidate(corrupted));

    // Verify overflow-safe `meta_str_off = 0xFFFF_FFF0` bounds rejection in Step `[8]`:
    @memcpy(corrupted, cxd_bytes);
    const entry_off = @sizeOf(CxdHeader) +
        3 * (@sizeOf(CxdSymbolRecord) + @sizeOf(CxdSymbolMeta) + @sizeOf(CxdChildIndex));
    const mut_entries = std.mem.bytesAsSlice(
        CxdDocEntry,
        corrupted[entry_off .. entry_off + 2 * @sizeOf(CxdDocEntry)],
    );
    mut_entries[0].meta_str_off = 0xFFFF_FFF0;
    mut_entries[0].name_byte_len = 32;
    std.mem.bytesAsValue(CxdHeader, corrupted[0..64]).body_blake3_lo64 = computeBodyBlake3Lo64(corrupted[64..]);
    try std.testing.expectError(error.StringSpanOutOfBounds, CxdView.parseAndValidate(corrupted));

    // Verify reserved high nibble in `EffectCapabilityMask` (`rec_base + 51` `& 0xF0`) is rejected:
    @memcpy(corrupted, cxd_bytes);
    corrupted[@sizeOf(CxdHeader) + 51] |= 0x10;
    std.mem.bytesAsValue(CxdHeader, corrupted[0..64]).body_blake3_lo64 = computeBodyBlake3Lo64(corrupted[64..]);
    try std.testing.expectError(error.InvalidEnumTag, CxdView.parseAndValidate(corrupted));

    // Verify undefined `CxdErrorVariant.flags` bits are rejected:
    @memcpy(corrupted, cxd_bytes);
    const err_off = entry_off + 2 * @sizeOf(CxdDocEntry);
    const mut_errs = std.mem.bytesAsSlice(
        CxdErrorVariant,
        corrupted[err_off .. err_off + 2 * @sizeOf(CxdErrorVariant)],
    );
    mut_errs[0].flags = 0x0004;
    std.mem.bytesAsValue(CxdHeader, corrupted[0..64]).body_blake3_lo64 = computeBodyBlake3Lo64(corrupted[64..]);
    try std.testing.expectError(error.InvalidEnumTag, CxdView.parseAndValidate(corrupted));
}

test "test_cxd_collision_safe_lower_bound_disambiguates_identical_hashes_by_fqn" {
    const allocator = std.testing.allocator;
    const slab = "cx/a.Alpha" ++ "cx/a.Bravo" ++ "sig" ++ "src/a.cx";
    const shared_hash: u64 = 0x1234_5678_9ABC_DEF0;
    const symbols = [2]CxdSymbolRecord{
        .{
            .symbol_path_hash = shared_hash,
            .fqn_str_off = 0,
            .fqn_byte_len = 10,
            .sig_str_off = 20,
            .sig_byte_len = 3,
            .kind = .struct_type,
        },
        .{
            .symbol_path_hash = shared_hash,
            .fqn_str_off = 10,
            .fqn_byte_len = 10,
            .sig_str_off = 20,
            .sig_byte_len = 3,
            .kind = .struct_type,
        },
    };
    const metas = [2]CxdSymbolMeta{
        .{ .file_str_off = 23, .file_byte_len = 8, .decl_line_1b = 10 },
        .{ .file_str_off = 23, .file_byte_len = 8, .decl_line_1b = 20 },
    };
    const children = [2]CxdChildIndex{
        .{ .parent_path_hash = 0, .decl_ordinal = 0, .symbol_index = 0 },
        .{ .parent_path_hash = 0, .decl_ordinal = 1, .symbol_index = 1 },
    };
    const serialized = try serializeCxdSidecar(allocator, .{
        .symbols = &symbols,
        .metas = &metas,
        .children = &children,
        .entries = &.{},
        .error_variants = &.{},
        .string_slab = slab,
    });
    defer allocator.free(serialized);

    const view = try CxdView.parseAndValidate(serialized);
    const range = view.findSymbolIndicesByHash(shared_hash);
    try std.testing.expectEqual(@as(u32, 0), range.start);
    try std.testing.expectEqual(@as(u32, 2), range.count);
    try std.testing.expectEqualStrings("cx/a.Alpha", view.symbolFqn(range.start));
    try std.testing.expectEqualStrings("cx/a.Bravo", view.symbolFqn(range.start + 1));

    // Reject duplicate `(parent_path_hash, decl_ordinal, symbol_index)` rows in `CxdChildIndex`:
    const dup_buf = try allocator.alignedAlloc(u8, .@"8", serialized.len);
    defer allocator.free(dup_buf);
    @memcpy(dup_buf, serialized);
    const child_off = @sizeOf(CxdHeader) + 2 * (@sizeOf(CxdSymbolRecord) + @sizeOf(CxdSymbolMeta));
    const mut_children = std.mem.bytesAsSlice(
        CxdChildIndex,
        dup_buf[child_off .. child_off + 2 * @sizeOf(CxdChildIndex)],
    );
    mut_children[1] = mut_children[0];
    std.mem.bytesAsValue(CxdHeader, dup_buf[0..64]).body_blake3_lo64 = computeBodyBlake3Lo64(dup_buf[64..]);
    try std.testing.expectError(error.UnsortedChildIndex, CxdView.parseAndValidate(dup_buf));
}
