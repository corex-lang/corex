//! Sandboxed 64-Bit Register `MirVm`, Reflection Intrinsics, Memoization & `.rodata` Promotion
//!
//! Architectural Role:
//! - Executes target-independent Block-Argument SSA `MirBody` graphs at compile time (`DR-05`
//!   Deliverable 3) using fixed 8-byte `RegSlot` registers, 4-byte tagged `ComptimeAllocId`
//!   handles, out-of-band `init_mask` bitsets, and sorted `ProvenanceEntry` pointer provenance
//!   tables.
//! - Supports arbitrary scalar, pointer, and `> 8B` by-value SSA values (`i128`, `u128`, `str`,
//!   `[T]`, `#soa [T]`, structs, tuples, payload enums/`Option`/`Result`, `[T; N]`) via a 3-way
//!   `VmValueRepr` parameterized by `TargetLayout` (`NATIVE_64` vs `WASM32`).
//! - Enforces deterministic compile-time UB traps (`E0501`–`E0510`) with ordered call-stack
//!   `LabeledSpan` traces, canonical IEEE-754 quiet NaNs, all 9 `DR-05` reflection intrinsics
//!   (including VFS-sandboxed `@embed_bytes`), bounded `Wyhash(0)` pure-call memoization with
//!   `BumpArena` rewind, and deduplicated `.rodata` `RodataBlob` constant promotion.
//!
//! Key Design Choices:
//! - Host allocations inside `BumpArena` clamp alignment to `<= 16` bytes while checking exact
//!   virtual `align_log2` on `SymbolicPtr.byte_offset`.
//! - Pure `comptime` calls serialize canonical argument bytes + transitive provenance into a
//!   `Wyhash(0)` key and restore `BumpArena` checkpoints on completion when no mutable allocation
//!   escapes, bounding memory across recursive `comptime` metaprogramming.

const std = @import("std");
const builtin = @import("builtin");
const mem_foundation = @import("mem_foundation.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const diagnostic = @import("diag/diagnostic.zig");
const router = @import("cli/router.zig");
const lexer = @import("lexer.zig");
const symbol_resolver = @import("symbol_resolver.zig");
const type_system = @import("type_system.zig");
const query_db = @import("query_db.zig");
const vfs_sourcemap = @import("vfs_sourcemap.zig");
const hir = @import("hir.zig");
const mir = @import("mir.zig");
const mir_sast = @import("mir_sast.zig");
const mir_async = @import("mir_async.zig");
const sim_seam = @import("sim_seam.zig");
const mir_vm_sys_shim = @import("mir_vm_sys_shim.zig");

const FileId = mem_foundation.FileId;
const PackageId = vfs_sourcemap.PackageId;
const Span = mem_foundation.Span;
const SymbolId = mem_foundation.SymbolId;
const StringInterner = mem_foundation.StringInterner;
const BumpArena = mem_foundation.BumpArena;
const TokenIndex = mem_foundation.TokenIndex;
const MirBlockId = mem_foundation.MirBlockId;
const MirValueId = mem_foundation.MirValueId;
const TypeId = mem_foundation.TypeId;
const DefId = query_db.DefId;

const TokenBuffer = syntax_arenas.TokenBuffer;
const DiagnosticSink = diagnostic.DiagnosticSink;
const DiagnosticCode = diagnostic.DiagnosticCode;
const LabeledSpan = diagnostic.LabeledSpan;

const SymbolIndex = symbol_resolver.SymbolIndex;
const SymbolTable = symbol_resolver.SymbolTable;

const InternPool = type_system.InternPool;
const ParamMode = type_system.ParamMode;
const TargetLayout = type_system.TargetLayout;
const TypeLayout = type_system.TypeLayout;
const IntrinsicKind = type_system.IntrinsicKind;
const AttrArgValue = type_system.AttrArgValue;

const HirIndex = hir.HirIndex;
const HirStore = hir.HirStore;
const HirFnMeta = hir.HirFnMeta;
const ComptimeValue = hir.ComptimeValue;
const ComptimeEvalHook = hir.ComptimeEvalHook;
const BitSpec = hir.BitSpec;

const LocalId = mir.LocalId;
const PlaceId = mir.PlaceId;
const ProjKind = mir.ProjKind;
const MirOp = mir.MirOp;
const BinOpKind = mir.BinOpKind;
const UnaryOpKind = mir.UnaryOpKind;
const AggregateKind = mir.AggregateKind;
const MirIntrinsicKind = mir.MirIntrinsicKind;
const MirTrapReason = mir.MirTrapReason;
const MirBody = mir.MirBody;

// ---------------------------------------- TYPES ----------------------------------------

// ---------------- Comptime Allocation Handles -----------------

/// Disjoint 2-bit top tag partitioning the 32-bit `ComptimeAllocId` space.
pub const AllocDomain = enum(u2) {
    /// `0b00`: Mutable, stack-frame, or value-snapshot `MirVm` allocation (`0` = null pointer).
    vm_alloc = 0,
    /// `0b01`: Immutable promoted `.rodata` `RodataBlob` (`0x4000_0000 | blob_idx`).
    rodata_blob = 1,
    /// `0b10`: Immutable `StringInterner` UTF-8 / byte literal (`0x8000_0000 | sym_id`).
    string_lit = 2,
    /// `0b11`: Callable `fn_addr` handle (`0xC000_0000 | fn_idx`) or `.none` (`0xFFFF_FFFF`).
    fn_or_none = 3,
};

/// Strongly typed 4-byte allocation handle with disjoint 2-bit domain tags.
pub const ComptimeAllocId = enum(u32) {
    /// Null pointer sentinel (`0x0000_0000`, traps `E0506` on dereference).
    null_ptr = 0,
    /// Absent / uninitialized sentinel (`0xFFFF_FFFF`, traps `E0506` on dereference).
    none = std.math.maxInt(u32),
    _,

    /// Constructs a `ComptimeAllocId` from a raw `u32`.
    pub inline fn fromInt(raw_val: u32) ComptimeAllocId {
        return @fromBackingInt(@intCast(raw_val));
    }

    /// Extracts the raw `u32` backing integer.
    pub inline fn asInt(self: ComptimeAllocId) u32 {
        return @backingInt(self);
    }

    /// Decodes the top 2-bit `AllocDomain`.
    pub inline fn domain(self: ComptimeAllocId) AllocDomain {
        return @fromBackingInt(@intCast(@as(u2, @truncate(self.asInt() >> 30))));
    }

    /// Extracts the lower 30-bit payload index (`0 .. 0x3FFF_FFFF`).
    pub inline fn payloadIndex(self: ComptimeAllocId) u32 {
        return self.asInt() & ALLOC_PAYLOAD_MASK;
    }

    /// Returns `true` if `self` is `.none` (`0xFFFF_FFFF`).
    pub inline fn isNone(self: ComptimeAllocId) bool {
        return self == .none;
    }

    /// Returns `true` if `self` is `.null_ptr` (`0`) or `.none` (`0xFFFF_FFFF`).
    pub inline fn isNullOrNone(self: ComptimeAllocId) bool {
        return self == .null_ptr or self == .none;
    }

    /// Returns `true` if `self` encodes a `fn_addr` callable (`domain == .fn_or_none` and `self != .none`).
    pub inline fn isFnAddr(self: ComptimeAllocId) bool {
        return self.domain() == .fn_or_none and self != .none;
    }

    /// Encodes a 1-based `MirVm.allocations` slot (`1 .. 0x3FFF_FFFF`) in domain `0b00`.
    pub inline fn fromVmIndex(vm_slot: u32) ComptimeAllocId {
        std.debug.assert(vm_slot > 0 and vm_slot <= ALLOC_PAYLOAD_MASK);
        return fromInt(vm_slot);
    }

    /// Encodes a 0-based `RodataPool.blobs` index in domain `0b01` (`0x4000_0000 | blob_idx`).
    pub inline fn fromRodataIndex(blob_idx: u32) ComptimeAllocId {
        std.debug.assert(blob_idx <= ALLOC_PAYLOAD_MASK);
        return fromInt((@as(u32, @backingInt(AllocDomain.rodata_blob)) << 30) | blob_idx);
    }

    /// Encodes an interned `SymbolId` literal in domain `0b10` (`0x8000_0000 | sym_id`).
    pub inline fn fromStringId(sym_id: SymbolId) ComptimeAllocId {
        const clamped = sym_id.asInt() & ALLOC_PAYLOAD_MASK;
        return fromInt((@as(u32, @backingInt(AllocDomain.string_lit)) << 30) | clamped);
    }

    /// Encodes a callable function table index in domain `0b11` (`0xC000_0000 | fn_idx`, `< 0x3FFF_FFFF`).
    pub inline fn fromFnIndex(fn_idx: u32) ComptimeAllocId {
        std.debug.assert(fn_idx < ALLOC_PAYLOAD_MASK);
        return fromInt((@as(u32, @backingInt(AllocDomain.fn_or_none)) << 30) | fn_idx);
    }
};

/// 8-byte symbolic pointer pairing a `ComptimeAllocId` base with an exact byte offset (`DR-05` §3.1).
pub const SymbolicPtr = extern struct {
    /// Target allocation or callable domain handle (`4B`).
    alloc_id: ComptimeAllocId = .none,
    /// Byte offset inside `alloc_id` (`4B`).
    byte_offset: u32 = 0,

    /// Canonical null symbolic pointer (`alloc_id = .null_ptr, byte_offset = 0`).
    pub const NULL: SymbolicPtr = .{ .alloc_id = .null_ptr, .byte_offset = 0 };
};

/// Fixed 8-byte SSA virtual register slot in `MirVm` (`DR-05` §3.1).
pub const RegSlot = extern union {
    /// Unsigned 64-bit integer, boolean, `char`, or packed bitfield payload.
    scalar_u64: u64,
    /// Signed 64-bit two's-complement integer payload.
    scalar_i64: i64,
    /// Canonicalized IEEE-754 64-bit float (`f32` stored as `u32` bits in `scalar_u64`).
    scalar_f64: f64,
    /// Symbolic pointer (`inline_ptr`) or immutable aggregate snapshot handle (`by_value_snapshot`).
    sym_ptr: SymbolicPtr,
};

/// 8-byte out-of-band pointer provenance entry sorted by `byte_offset`.
pub const ProvenanceEntry = extern struct {
    /// Starting byte offset of the stored pointer within the owning allocation (`4B`).
    byte_offset: u32,
    /// Provenance `ComptimeAllocId` stored at `[byte_offset .. byte_offset + ptr_byte_size)` (`4B`).
    alloc_id: ComptimeAllocId,
};

/// 3-way runtime value representation inside `MirVm`.
pub const VmValueRepr = enum(u8) {
    /// Scalar `<= 8` bytes (`unit`, `bool`, `char`, `i8`..`i64`, `u8`..`u64`, `isize`, `usize`, `f32`, `f64`).
    inline_scalar = 0,
    /// Single pointer or function reference (`&T`, `&mut T`, `*T`, `*mut T`, `fn(…) -> R`).
    inline_ptr = 1,
    /// Composite or `16B` value (`i128`, `u128`, `str`, `[T]`, `#soa [T]`, structs, tuples, enums, arrays)
    /// stored as an immutable value-snapshot `ComptimeAllocation` pointed to by `RegSlot.sym_ptr`.
    by_value_snapshot = 2,
};

// ----------------- Memory Model & Rodata Pool -----------------

/// Tracked compile-time memory object in `MirVm`.
pub const ComptimeAllocation = struct {
    /// Raw backing byte slice in `MirVm.arena` (host alignment clamped to `<= 16`).
    bytes: []u8,
    /// Out-of-band initialization bitmask (`1` bit per byte; `(bytes.len + 63) / 64` `u64` words).
    init_mask: []u64,
    /// Sorted out-of-band pointer provenance table (`byte_offset` strictly ascending).
    provenance: std.ArrayListUnmanaged(ProvenanceEntry) = .empty,
    /// Virtual alignment exponent (`align_bytes = 1 << align_log2`) enforced on `SymbolicPtr`.
    align_log2: u8 = 0,
    /// `true` if writes (`place_store`, `place_set_discrim`) are permitted on this allocation.
    is_mutable: bool = false,
    /// `true` while the allocation is temporally live; `false` after frame exit (`E0506` UAF).
    is_live: bool = true,
    /// `true` if owned by an active `MirVm` stack frame (`E0506` if escaping to `.rodata` or return).
    is_stack_frame: bool = false,
    /// `true` if allocated via virtual heap/container allocation (`live_heap_allocs` leak/UAF ledger).
    is_heap_alloc: bool = false,
    /// `true` when this allocation backs a `.str_concat` (`f"…"`) buffer whose slices promote individually to `.rodata`.
    is_tail_str_backing: bool = false,
    /// Element capacity when this allocation backs a `#soa [S; N]` container (`0` otherwise).
    soa_elem_capacity: u32 = 0,
    /// Source span where this allocation originated (for UAF / OOB diagnostic notes).
    origin_span: Span = .{ .file_id = .none, .start_byte = 0, .end_byte = 0 },
};

/// Persistent function target stored in `RodataPool.fn_targets` for `.fn_or_none` relocations (`ADR-26D`).
pub const RodataFnTarget = struct {
    /// Target function `DefId` (`.none` for external prototype-only symbols).
    def_id: DefId,
    /// Target function `SymbolIndex` (`.none` for synthetic anonymous closures).
    sym_idx: SymbolIndex,
};

/// Symbolic relocation inside an immutable promoted `.rodata` `RodataBlob`.
pub const RodataReloc = extern struct {
    /// Byte offset inside `RodataBlob.bytes` where the pointer resides (`4B`).
    byte_offset: u32,
    /// Target `.rodata`, `StringInterner`, or `RodataPool.fn_targets` `ComptimeAllocId` (`4B`).
    target_alloc: ComptimeAllocId,
    /// Interior byte offset added to `target_alloc` base address (`4B`, `ADR-26D`).
    target_byte_offset: u32 = 0,
};

/// Maximum cumulative UTF-8 byte budget for `ComptimeStrBuilder` and `comptime` string formatting (`16 MiB`, `ADR-26D`).
pub const MAX_COMPTIME_STR_BYTES: usize = 16 * 1024 * 1024;

/// Deduplicated immutable constant data blob promoted out of `MirVm` (`DR-05` §3.6).
pub const RodataBlob = struct {
    /// Canonicalized byte payload (uninitialized padding bytes deterministically zeroed).
    bytes: []const u8,
    /// Sorted relocation entries for embedded pointers/slices (`str`, `&T`, `[T]`).
    relocs: []const RodataReloc,
    /// Virtual alignment exponent (`1 << align_log2`).
    align_log2: u8,
    /// `Wyhash(0)` content + relocation digest used for $O(1)$ deduplication.
    content_hash: u64,
};

/// Arena-backed `.rodata` constant pool with deterministic `Wyhash(0)` deduplication.
pub const RodataPool = struct {
    /// Backing allocator for `blobs` and `dedup_buckets`.
    allocator: std.mem.Allocator,
    /// Contiguous bump arena owning all promoted byte and relocation slices.
    arena: BumpArena,
    /// Indexed `RodataBlob` table (`ComptimeAllocId.fromRodataIndex(idx)`).
    blobs: std.ArrayListUnmanaged(RodataBlob) = .empty,
    /// Persistent function relocation targets (`ComptimeAllocId.fromFnIndex(idx)` inside `RodataReloc`, `ADR-26D`).
    fn_targets: std.ArrayListUnmanaged(RodataFnTarget) = .empty,
    /// Map `content_hash -> [blob_indices…]` for $O(1)$ structural deduplication.
    dedup_buckets: std.AutoHashMapUnmanaged(u64, std.ArrayListUnmanaged(u32)) = .empty,

    /// Initializes an empty `RodataPool`.
    pub fn init(allocator: std.mem.Allocator) RodataPool {
        return .{
            .allocator = allocator,
            .arena = BumpArena.init(allocator),
        };
    }

    /// Releases all promoted `.rodata` blobs and lookup tables.
    pub fn deinit(self: *RodataPool) void {
        var bucket_iter = self.dedup_buckets.valueIterator();
        while (bucket_iter.next()) |list_ptr| {
            list_ptr.deinit(self.allocator);
        }
        self.dedup_buckets.deinit(self.allocator);
        self.fn_targets.deinit(self.allocator);
        self.blobs.deinit(self.allocator);
        self.arena.deinit();
        self.* = undefined;
    }

    /// Interns `(def_id, sym_idx)` into `fn_targets`, returning its persistent 0-based `RodataFnTarget` index.
    pub fn internFnTarget(self: *RodataPool, def_id: DefId, sym_idx: SymbolIndex) !u32 {
        for (self.fn_targets.items, 0..) |existing, target_i| {
            if (existing.def_id == def_id and existing.sym_idx == sym_idx) {
                return @intCast(target_i);
            }
        }
        const next_idx: u32 = @intCast(self.fn_targets.items.len);
        try self.fn_targets.append(self.allocator, .{
            .def_id = def_id,
            .sym_idx = sym_idx,
        });
        return next_idx;
    }

    /// Interns `(bytes, relocs, align_log2)` into `blobs`, deduplicating identical `.rodata` constants.
    pub fn internBlob(
        self: *RodataPool,
        raw_bytes: []const u8,
        relocs: []const RodataReloc,
        align_log2: u8,
    ) !ComptimeAllocId {
        var hasher = std.hash.Wyhash.init(0);
        hasher.update(&[1]u8{align_log2});
        var len_buf: [4]u8 = undefined;
        std.mem.writeInt(u32, &len_buf, @intCast(raw_bytes.len), .little);
        hasher.update(&len_buf);
        hasher.update(raw_bytes);
        std.mem.writeInt(u32, &len_buf, @intCast(relocs.len), .little);
        hasher.update(&len_buf);
        for (relocs) |reloc| {
            var reloc_buf: [12]u8 = undefined;
            std.mem.writeInt(u32, reloc_buf[0..4], reloc.byte_offset, .little);
            std.mem.writeInt(u32, reloc_buf[4..8], reloc.target_alloc.asInt(), .little);
            std.mem.writeInt(u32, reloc_buf[8..12], reloc.target_byte_offset, .little);
            hasher.update(&reloc_buf);
        }
        const digest = hasher.final();

        const gop = try self.dedup_buckets.getOrPut(self.allocator, digest);
        if (!gop.found_existing) {
            gop.value_ptr.* = .empty;
        } else {
            for (gop.value_ptr.items) |cand_idx| {
                const cand = self.blobs.items[cand_idx];
                if (cand.align_log2 == align_log2 and
                    std.mem.eql(u8, cand.bytes, raw_bytes) and
                    isRelocSliceEqual(cand.relocs, relocs))
                {
                    return ComptimeAllocId.fromRodataIndex(cand_idx);
                }
            }
        }

        const owned_bytes = if (raw_bytes.len > 0)
            try self.arena.dupe(u8, raw_bytes)
        else
            &[_]u8{};
        const owned_relocs = if (relocs.len > 0)
            try self.arena.dupe(RodataReloc, relocs)
        else
            &[_]RodataReloc{};

        const new_idx: u32 = @intCast(self.blobs.items.len);
        try self.blobs.append(self.allocator, .{
            .bytes = owned_bytes,
            .relocs = owned_relocs,
            .align_log2 = align_log2,
            .content_hash = digest,
        });
        try gop.value_ptr.append(self.allocator, new_idx);
        return ComptimeAllocId.fromRodataIndex(new_idx);
    }

    /// Interns `raw_bytes` with a trailing `0x00` NUL byte (`raw_bytes.len + 1` bytes, align 1).
    pub fn internNullTerminated(self: *RodataPool, raw_bytes: []const u8) !ComptimeAllocId {
        var stack_buf: [256]u8 = undefined;
        if (raw_bytes.len < stack_buf.len) {
            if (raw_bytes.len > 0) @memcpy(stack_buf[0..raw_bytes.len], raw_bytes);
            stack_buf[raw_bytes.len] = 0;
            return self.internBlob(stack_buf[0 .. raw_bytes.len + 1], &.{}, 0);
        }
        const heap_buf = try self.allocator.alloc(u8, raw_bytes.len + 1);
        defer self.allocator.free(heap_buf);
        @memcpy(heap_buf[0..raw_bytes.len], raw_bytes);
        heap_buf[raw_bytes.len] = 0;
        return self.internBlob(heap_buf, &.{}, 0);
    }

    /// Fetches a `RodataBlob` by its 0-based pool index.
    pub inline fn getBlob(self: *const RodataPool, blob_idx: u32) ?RodataBlob {
        if (blob_idx >= self.blobs.items.len) return null;
        return self.blobs.items[blob_idx];
    }
};

// ---------------- Pure-Call Memoization Cache -----------------

/// Transitive `CompilerDb` dependency recorded during a memoized pure `MirVm` call.
const MemoQueryDep = struct {
    /// Observed `CompilerDb` `QueryKey` (`build_def_mir`, `eval_comptime_def`, or Stage-0 config/embed input).
    key: query_db.QueryKey,
    /// `MemoHeader.output_fingerprint` observed when the cached result was computed.
    output_fingerprint: query_db.Fingerprint128,
};

/// Serialized return value cached inside `PureCallMemoCache`.
const MemoCachedResult = struct {
    /// 64-bit `Wyhash(0)` lookup key.
    call_hash: u64,
    /// Callee `DefId` disambiguator.
    callee_id: u64,
    /// Return `TypeId`.
    ret_ty: TypeId,
    /// Value representation kind.
    repr: VmValueRepr,
    /// Inline `RegSlot` for `inline_scalar` or `inline_ptr`.
    inline_slot: RegSlot = .{ .scalar_u64 = 0 },
    /// Owned byte snapshot when `repr == .by_value_snapshot`.
    snapshot_bytes: []u8 = &.{},
    /// Owned `init_mask` words when `repr == .by_value_snapshot`.
    snapshot_init: []u64 = &.{},
    /// Owned `ProvenanceEntry` slice when `repr == .by_value_snapshot`.
    snapshot_prov: []ProvenanceEntry = &.{},
    /// Owned transitive `CompilerDb` query dependencies replayed on every cache hit.
    query_deps: []MemoQueryDep = &.{},
    /// Sub-slice byte offset inside `snapshot_bytes` when `repr == .by_value_snapshot`.
    snapshot_offset: u32 = 0,
    /// Alignment exponent of `snapshot_bytes`.
    align_log2: u8 = 0,
    /// Intrusive FIFO predecessor slot index (`maxInt(u32)` when head).
    prev_fifo: u32 = std.math.maxInt(u32),
    /// Intrusive FIFO successor slot index (`maxInt(u32)` when tail).
    next_fifo: u32 = std.math.maxInt(u32),
    /// Total heap bytes accounted for by this entry.
    accounted_bytes: usize = 0,
};

/// Bounded `Wyhash(0)` memoization cache for pure `comptime` calls (`AGENTS.md` §2).
///
/// Enforces both `MAX_MEMO_ENTRIES` (`4,096`) and `MAX_MEMO_BYTES` (`16 MiB`) with $O(1)$ FIFO
/// eviction and `free_slots` index reuse so `entries` never grows unboundedly.
pub const PureCallMemoCache = struct {
    /// Backing allocator for owned snapshot buffers and slot tables.
    allocator: std.mem.Allocator,
    /// Map `call_hash -> index in entries`.
    index_by_hash: std.AutoHashMapUnmanaged(u64, u32) = .empty,
    /// Bounded slot storage of active memo entries (`null` once evicted; `len <= MAX_MEMO_ENTRIES`).
    entries: std.ArrayListUnmanaged(?MemoCachedResult) = .empty,
    /// Reusable vacant indices inside `entries` reclaimed on eviction or hash overwrite.
    free_slots: std.ArrayListUnmanaged(u32) = .empty,
    /// Oldest live slot in the intrusive FIFO doubly-linked list (`maxInt(u32)` when empty).
    fifo_head: u32 = std.math.maxInt(u32),
    /// Newest live slot in the intrusive FIFO doubly-linked list (`maxInt(u32)` when empty).
    fifo_tail: u32 = std.math.maxInt(u32),
    /// Current live entry count (`<= MAX_MEMO_ENTRIES`).
    live_count: usize = 0,
    /// Current total accounted byte footprint (`<= MAX_MEMO_BYTES`).
    live_bytes: usize = 0,
    /// Telemetry counter of pure-call cache hits.
    hit_count: u64 = 0,
    /// Telemetry counter of pure-call cache insertions.
    insert_count: u64 = 0,

    /// Initializes an empty bounded `PureCallMemoCache`.
    pub fn init(allocator: std.mem.Allocator) PureCallMemoCache {
        return .{ .allocator = allocator };
    }

    /// Releases all cached snapshot buffers, free-slot lists, and hash maps.
    pub fn deinit(self: *PureCallMemoCache) void {
        self.clear();
        self.entries.deinit(self.allocator);
        self.free_slots.deinit(self.allocator);
        self.index_by_hash.deinit(self.allocator);
        self.* = undefined;
    }

    /// Evicts all cached entries while retaining underlying table capacity across revisions.
    pub fn clear(self: *PureCallMemoCache) void {
        for (self.entries.items) |maybe_item| {
            if (maybe_item) |item| {
                self.freeEntryBuffers(item);
            }
        }
        self.entries.clearRetainingCapacity();
        self.free_slots.clearRetainingCapacity();
        self.index_by_hash.clearRetainingCapacity();
        self.fifo_head = std.math.maxInt(u32);
        self.fifo_tail = std.math.maxInt(u32);
        self.live_count = 0;
        self.live_bytes = 0;
    }

    /// Frees heap slices owned by a single `MemoCachedResult`.
    fn freeEntryBuffers(self: *PureCallMemoCache, item: MemoCachedResult) void {
        if (item.snapshot_bytes.len > 0) self.allocator.free(item.snapshot_bytes);
        if (item.snapshot_init.len > 0) self.allocator.free(item.snapshot_init);
        if (item.snapshot_prov.len > 0) self.allocator.free(item.snapshot_prov);
        if (item.query_deps.len > 0) self.allocator.free(item.query_deps);
    }

    /// Appends `slot_idx` to the tail of the intrusive FIFO eviction list.
    fn appendFifoSlot(self: *PureCallMemoCache, slot_idx: u32) void {
        const sentinel = std.math.maxInt(u32);
        if (self.entries.items[slot_idx]) |*cur_entry| {
            cur_entry.prev_fifo = self.fifo_tail;
            cur_entry.next_fifo = sentinel;
        }
        if (self.fifo_tail != sentinel) {
            if (self.entries.items[self.fifo_tail]) |*tail_entry| {
                tail_entry.next_fifo = slot_idx;
            }
        } else {
            self.fifo_head = slot_idx;
        }
        self.fifo_tail = slot_idx;
    }

    /// Unlinks `slot_idx` (`entry`) from the intrusive FIFO eviction list in $O(1)$ time.
    fn unlinkFifoSlot(self: *PureCallMemoCache, slot_idx: u32, entry: MemoCachedResult) void {
        const sentinel = std.math.maxInt(u32);
        if (entry.prev_fifo != sentinel) {
            if (self.entries.items[entry.prev_fifo]) |*prev_entry| {
                prev_entry.next_fifo = entry.next_fifo;
            }
        } else if (self.fifo_head == slot_idx) {
            self.fifo_head = entry.next_fifo;
        }
        if (entry.next_fifo != sentinel) {
            if (self.entries.items[entry.next_fifo]) |*next_entry| {
                next_entry.prev_fifo = entry.prev_fifo;
            }
        } else if (self.fifo_tail == slot_idx) {
            self.fifo_tail = entry.prev_fifo;
        }
    }

    /// Evicts the oldest live entry in $O(1)$ time and recycles its slot into `free_slots`.
    fn evictOldest(self: *PureCallMemoCache) void {
        const sentinel = std.math.maxInt(u32);
        const cur_idx = self.fifo_head;
        if (cur_idx == sentinel or cur_idx >= self.entries.items.len) {
            self.fifo_head = sentinel;
            self.fifo_tail = sentinel;
            self.live_count = 0;
            self.live_bytes = 0;
            return;
        }
        if (self.entries.items[cur_idx]) |victim| {
            self.unlinkFifoSlot(cur_idx, victim);
            if (self.index_by_hash.get(victim.call_hash)) |mapped_idx| {
                if (mapped_idx == cur_idx) {
                    _ = self.index_by_hash.remove(victim.call_hash);
                }
            }
            self.live_bytes -|= victim.accounted_bytes;
            self.live_count -|= 1;
            self.freeEntryBuffers(victim);
            self.entries.items[cur_idx] = null;
            self.free_slots.appendAssumeCapacity(cur_idx);
        }
    }

    /// Looks up `(call_hash, callee_id, ret_ty)` in $O(1)$ time.
    fn lookup(
        self: *PureCallMemoCache,
        call_hash: u64,
        callee_id: u64,
        ret_ty: TypeId,
    ) ?MemoCachedResult {
        const slot_idx = self.index_by_hash.get(call_hash) orelse return null;
        if (slot_idx >= self.entries.items.len) return null;
        const entry = self.entries.items[slot_idx] orelse return null;
        if (entry.callee_id != callee_id or entry.ret_ty != ret_ty) return null;
        return entry;
    }

    /// Inserts a serialized pure return value, evicting oldest entries and recycling vacant slots.
    fn insert(self: *PureCallMemoCache, candidate: MemoCachedResult) !void {
        var is_transferred = false;
        errdefer if (!is_transferred) self.freeEntryBuffers(candidate);

        if (candidate.accounted_bytes > MAX_MEMO_BYTES) {
            self.freeEntryBuffers(candidate);
            is_transferred = true;
            return;
        }
        try self.free_slots.ensureUnusedCapacity(self.allocator, self.live_count + 1);
        while (self.live_count >= MAX_MEMO_ENTRIES or
            self.live_bytes + candidate.accounted_bytes > MAX_MEMO_BYTES)
        {
            if (self.live_count == 0) break;
            self.evictOldest();
        }
        if (self.index_by_hash.fetchRemove(candidate.call_hash)) |prev_kv| {
            if (prev_kv.value < self.entries.items.len) {
                if (self.entries.items[prev_kv.value]) |prev_entry| {
                    self.unlinkFifoSlot(prev_kv.value, prev_entry);
                    self.live_bytes -|= prev_entry.accounted_bytes;
                    self.live_count -|= 1;
                    self.freeEntryBuffers(prev_entry);
                    self.entries.items[prev_kv.value] = null;
                    self.free_slots.appendAssumeCapacity(prev_kv.value);
                }
            }
        }
        const target_slot: u32 = if (self.free_slots.pop()) |reused_slot| blk: {
            self.entries.items[reused_slot] = candidate;
            break :blk reused_slot;
        } else blk: {
            const next_slot: u32 = @intCast(self.entries.items.len);
            try self.entries.append(self.allocator, candidate);
            break :blk next_slot;
        };
        is_transferred = true;
        errdefer {
            if (self.entries.items[target_slot]) |rollback_item| {
                self.freeEntryBuffers(rollback_item);
                self.entries.items[target_slot] = null;
                self.free_slots.appendAssumeCapacity(target_slot);
            }
        }
        try self.index_by_hash.put(self.allocator, candidate.call_hash, target_slot);
        self.appendFifoSlot(target_slot);
        self.live_count += 1;
        self.live_bytes += candidate.accounted_bytes;
        self.insert_count += 1;
    }
};

// --------------- Execution State & Call Frames ----------------

/// Execution resource limits and target environment for `MirVm` (`DR-05` §3.4).
pub const VmExecOptions = struct {
    /// Maximum instruction/terminator step budget before `E0501` (`--comptime-limit`).
    step_budget: u64 = DEFAULT_STEP_BUDGET,
    /// Maximum live + arena byte cap before `E0508` (`64 MiB` default).
    mem_limit: u64 = DEFAULT_MEM_LIMIT,
    /// Maximum nested `MirVm` call depth before `E0508` (`512` default).
    max_call_depth: u32 = MAX_CALL_DEPTH,
    /// Target pointer size and alignment (`NATIVE_64` vs `WASM32`).
    target_layout: TargetLayout = TargetLayout.NATIVE_64,
    /// Optional workspace root directory path for VFS-sandboxed `@embed_bytes`.
    workspace_root: ?[]const u8 = null,
    /// Optional Zig `Io` handle for disk-backed `@embed_bytes` inside `workspace_root`.
    io: ?std.Io = null,
    /// Optional runner environment map exposed to oracle/simulation FFI environment queries (`STD-04`).
    environ_map: ?*const std.process.Environ.Map = null,
    /// Optional in-memory VFS file map (`relative_path -> bytes`) for sandboxed `@embed_bytes`.
    virtual_files: ?*const std.StringHashMapUnmanaged([]const u8) = null,
    /// Optional `TokenBuffer` map (`FileId.asInt() -> *const TokenBuffer`) for exact diagnostic spans.
    file_tokens: ?*const std.AutoHashMapUnmanaged(u32, *const TokenBuffer) = null,
    /// Optional `CompilerDb` for on-demand cross-definition `buildDefMir` / `evalComptimeDef` resolution.
    compiler_db: ?*query_db.CompilerDb = null,
    /// Optional pre-materialized `MirBlobStore` for `MirConst.raw_blob` (`@embed_bytes`).
    blob_store: ?*const mir.MirBlobStore = null,
    /// Optional `stdout` capture buffer when `is_oracle_runtime_mode` is `true` (`D-07A`).
    stdout_capture: ?*std.ArrayListUnmanaged(u8) = null,
    /// Optional `stderr` capture buffer when `is_oracle_runtime_mode` is `true` (`D-07A`).
    stderr_capture: ?*std.ArrayListUnmanaged(u8) = null,
    /// Enables differential-oracle runtime execution of `@sys_write` and `@sys_exit` (`D-07A`).
    is_oracle_runtime_mode: bool = false,
    /// Optional deterministic `--sim --seed=<u64>` override stored into `context.rng_seed` (`slot 2`).
    initial_rng_seed: u64 = 0,
    /// Optional `SymbolTable` override mapping lexical `origin_file_id -> PackageId`.
    sym_table: ?*const SymbolTable = null,
    /// Optional per-`PackageId` `@embed_bytes` sandbox jail policy table (`DR-17` §5).
    package_jails: ?*const std.AutoHashMapUnmanaged(PackageId, mir.EmbedPackageJail) = null,
    /// Optional `VfsSourceMap` resolving `.cxtree_only` assets without touching host disk.
    vfs_source_map: ?*const vfs_sourcemap.VfsSourceMap = null,
    /// Optional single-file `LosslessCstArena` for standalone `MirVm` enum variant arity reflection (`IR-04`).
    cst_arena: ?*const syntax_arenas.LosslessCstArena = null,
};

/// Re-exported canonical per-package `@embed_bytes` jail union (`DR-17` §5).
pub const EmbedPackageJail = mir.EmbedPackageJail;

/// Error set returned by `MirVm` when compile-time evaluation traps or runs out of host memory.
pub const VmEvalError = error{
    /// Step budget exceeded (`E0501`).
    StepLimitExceeded,
    /// Signed/unsigned integer arithmetic or shift overflow (`E0502`).
    IntegerOverflow,
    /// Forbidden operation (`ptr as usize`, `extern` FFI, provenance punning, escaping `@embed_bytes`, `E0503`).
    ForbiddenOperation,
    /// Spatial out-of-bounds memory or slice index (`E0504`).
    OutOfBounds,
    /// Read of uninitialized memory byte (`E0505`).
    UninitializedRead,
    /// Temporal UAF, null dereference, misaligned pointer, immutable write, or stack escape (`E0506`).
    InvalidPointer,
    /// Division/remainder by zero or out-of-range/NaN float-to-int cast (`E0507`).
    ArithmeticTrap,
    /// Call-stack depth (`> 512`) or memory cap (`> 64 MiB`) exceeded (`E0508`).
    ResourceLimitExceeded,
    /// Cyclic compile-time constant evaluation (`E0509`).
    EvaluationCycle,
    /// `@compile_assert(false, …)` or `@compile_error(…)` triggered (`E0510`).
    CompileAssertionFailed,
    /// Trap inside a vacated non-`Copy` `inout` `subscript` projection window triggered immediate abort.
    AbortedVacatedPanic,
    /// Explicit `@sys_exit(code)` terminated oracle execution cleanly (`MirVm.exited_with_code`).
    ProcessExited,
    /// Target callee `MirBody` could not be resolved.
    UnresolvedCallee,
    /// Cooperative query cancellation (`DR-12` §3.3).
    Canceled,
    /// Host allocator ran out of memory.
    OutOfMemory,
};

/// Result produced by `MirVm.evalBody`, supporting both `ComptimeValue` extraction and `.rodata` promotion.
pub const VmEvalResult = struct {
    /// Concrete `TypeId` of the evaluated return value.
    type_id: TypeId,
    /// 3-way register representation tag.
    repr: VmValueRepr,
    /// Evaluated 8-byte `RegSlot` register value.
    slot: RegSlot,
    /// Total instructions executed during evaluation.
    steps_executed: u64,
};

/// Active call-stack activation record inside `MirVm`.
const VmCallFrame = struct {
    /// Executing `MirBody`.
    body: *const MirBody,
    /// SSA register file indexed by `MirValueId.asInt()`.
    regs: []RegSlot,
    /// Local storage allocation or aliased caller `SymbolicPtr` per `LocalId.asInt()`.
    local_ptrs: []SymbolicPtr,
    /// Bitset marking which `local_ptrs` slots are owned stack allocations of this frame (invalidated on exit).
    owned_stack_allocs: []ComptimeAllocId,
    /// Dynamic frame-scoped stack allocations (e.g., `FmtArgs` buffers) invalidated on frame exit.
    extra_stack_allocs: std.ArrayListUnmanaged(ComptimeAllocId) = .empty,
    /// `MirVm.allocations.items.len` checkpoint captured before pushing this stack frame.
    alloc_cp: usize = 0,
    /// `true` if a pointer to an allocation `>= alloc_cp` was stored into an older allocation `< alloc_cp`.
    has_escaped_frame_alloc: bool = false,
    /// Currently executing basic block in this frame.
    cur_bb: MirBlockId = .fromInt(0),
    /// Call-site `Span` in caller that invoked this frame (for stack-trace `LabeledSpan` notes).
    call_site_span: Span,
};

/// Callable entry registered in `MirVm` (`ComptimeAllocId.fromFnIndex(idx)`).
pub const VmCallableEntry = struct {
    /// Lowered `MirBody` pointer (`null` if `is_extern`).
    body: ?*const MirBody,
    /// Optional owning `DefId`.
    def_id: DefId = .NONE,
    /// Optional `SymbolIndex` in `SymbolTable`.
    symbol_index: SymbolIndex = .none,
    /// `true` if declared `extern` FFI (traps `E0503` if called at `comptime`).
    is_extern: bool = false,
};

/// Captured field slot inside a closure environment requiring reverse-order `Drop` execution.
const CapDropSlot = struct {
    /// Byte offset of the captured field within the closure environment block.
    byte_offset: u64,
    /// Concrete `TypeId` of the captured field.
    cap_ty: TypeId,
};

/// Discriminant stored at word `1` (`offset ptr_byte_size`) of a `Future[T]` snapshot.
const VmFutureKind = enum(u64) {
    /// Consumed, empty, or already-dropped future (`0`).
    empty = 0,
    /// Unpolled or suspended `is_async` `MirBody` coroutine frame (`1`).
    coro_frame = 1,
    /// Single-step cooperative yield future returned by `yield_now()` (`2`).
    yield_once = 2,
    /// `TaskHandle[T].join()` future awaiting spawned task completion (`3`).
    join_task = 3,
    /// `TaskHandle[T].cancel()` future canceling a spawned task (`4`).
    cancel_task = 4,
    /// `with_timeout(dur_ns, fut)` deadline-bounded future (`5`).
    timeout_fut = 5,
    /// `park_if_eq(word, expected)` futex-style leaf awaitable (`6`).
    park_if_eq = 6,
};

/// State for an active `with_timeout` future stored in `MirVm.timeout_states`.
const VmTimeoutState = struct {
    /// Owned snapshot pointer holding the inner `Future[T]`.
    inner_fut_ptr: SymbolicPtr,
    /// Concrete `Future[T]` `TypeId` of `inner_fut_ptr`.
    inner_fut_ty: TypeId,
    /// Unwrapped inner output `TypeId` (`T`).
    inner_out_ty: TypeId,
    /// Outer `T!TimeoutError` result `TypeId`.
    res_ty: TypeId,
    /// Relative timeout duration in nanoseconds.
    dur_ns: u64,
    /// Absolute monotonic deadline in nanoseconds (set on first poll).
    deadline_ns: u64 = 0,
    /// Submitted `ReactorVTable.submit_io` timer token (`< 0` when none).
    timer_token: i64 = -1,
    /// Executor item (`0` = root, `task_id + 1` = spawned task) currently awaiting this timeout.
    waiter_item: u32 = std.math.maxInt(u32),
    /// `true` once the first poll has armed `deadline_ns`.
    has_started: bool = false,
    /// `true` once completed or canceled (prevents double-cancellation).
    is_done: bool = false,
};

/// State for a `park_if_eq(word, expected)` future stored in `MirVm.park_states`.
const VmParkIfEqState = struct {
    /// Target `u32` atomic word pointer inspected on first poll.
    word_ptr: SymbolicPtr,
    /// Expected `u32` value required to suspend.
    expected_u32: u32,
    /// `true` once the first poll has checked `*word == expected`.
    has_polled_once: bool = false,
};

/// Poll result returned by a single cooperative step in `MirVm`.
const VmPollOutcome = union(enum) {
    /// Task suspended cooperatively (`Poll.Pending`).
    pending,
    /// Task produced its final output `RegSlot` (`Poll.Ready`).
    ready: RegSlot,
};

/// Per-task 10-slot `Context` capability snapshot isolated across `TaskGroup` switches (`DR-08` §5.3).
const VmContextSnapshot = struct {
    /// Saved register values for `ContextFieldLayout.CANONICAL_FIELDS` (`0..9`).
    slots: [10]RegSlot = @splat(.{ .scalar_u64 = 0 }),
    /// Per-slot initialization flags.
    inits: [10]bool = @splat(false),
    /// Per-slot stored `TypeId`s.
    types: [10]TypeId = @splat(.unit_ty),
};

/// Persistent stackless coroutine activation record stored in `MirVm.coro_frames`.
const VmCoroFrame = struct {
    /// Target `is_async` `MirBody`.
    body: *const MirBody,
    /// Current `CoroStateTag` (`unpolled = 0`, `1..K`, `completed`, `canceled`).
    state: mir_async.CoroStateTag = .unpolled,
    /// Persistent SSA register file across suspensions.
    regs: []RegSlot = &.{},
    /// Persistent local variable pointers (`_0 .. _N`).
    local_ptrs: []SymbolicPtr = &.{},
    /// Owned local `ComptimeAllocId`s invalidated only when the coroutine frame terminates.
    owned_local_allocs: []ComptimeAllocId = &.{},
    /// Dynamic frame-scoped allocations (e.g., `FmtArgs` buffers) invalidated on coroutine exit.
    extra_allocs: std.ArrayListUnmanaged(ComptimeAllocId) = .empty,
    /// Pointer to snapshot holding the currently awaited child `Future[T]` while suspended.
    active_child_fut_ptr: SymbolicPtr = SymbolicPtr.NULL,
    /// Concrete `Future[T]` `TypeId` of `active_child_fut_ptr`.
    active_child_fut_ty: TypeId = .unit_ty,
    /// Concrete output `TypeId` expected by `active_resume_bb`.
    active_ready_ty: TypeId = .unit_ty,
    /// Target `resume_bb` receiving `%ready_val` when `active_child_fut_ptr` completes.
    active_resume_bb: MirBlockId = .none,
    /// Target `cancel_bb` cleanup pad executed if canceled at this suspension point.
    active_cancel_bb: MirBlockId = .none,
    /// `true` once frame buffers and owned local allocations have been released.
    is_released: bool = false,
};

/// Spawned child task state inside a `VmTaskGroup` (`DR-08` §2.1).
const VmTaskNode = struct {
    /// Owning `VmTaskGroup` index in `MirVm.task_groups`.
    group_id: u32,
    /// Snapshot pointer holding the spawned `Future[T]`.
    fut_ptr: SymbolicPtr,
    /// Concrete `Future[T]` `TypeId`.
    fut_ty: TypeId,
    /// Unwrapped task output `TypeId` (`T`).
    out_ty: TypeId,
    /// Evaluated output `RegSlot` populated when `is_completed` becomes `true`.
    result_slot: RegSlot = .{ .scalar_u64 = 0 },
    /// Task-isolated 10-slot `Context` state saved/restored across polls.
    ctx_snapshot: VmContextSnapshot = .{},
    /// `true` once the task has finished (`Ready` or `Canceled`).
    is_completed: bool = false,
    /// `true` if canceled before or during execution.
    is_canceled: bool = false,
    /// `true` while parked on another task's `join_waiter_item`.
    is_parked_on_join: bool = false,
    /// Waiting executor item (`0` = root `block_on` task, `task_idx + 1` = spawned task, `maxInt(u32)` = none).
    join_waiter_item: u32 = std.math.maxInt(u32),
};

/// Structured concurrency `TaskGroup` nursery state (`DR-08` §2.1).
const VmTaskGroup = struct {
    /// Spawned `VmTaskNode` indices in registration order (`LIFO` reverse order on cancellation).
    task_ids: std.ArrayListUnmanaged(u32) = .empty,
    /// Lazily allocated 8-byte `u64` backing flag for `group.token() -> CancelToken`.
    cancel_flag_alloc: ComptimeAllocId = .none,
    /// `true` once `cancel_all()`, sibling `Err`, or parent cancellation triggers group-wide cancellation.
    is_canceled: bool = false,
    /// `true` once `async_task_group_exit` has drained/reaped this group.
    is_exited: bool = false,
};

/// Monotonically assigned virtual address range for `.std_core` / oracle pointer-integer tagging.
const VmVirtualRange = struct {
    /// Aligned starting virtual address (`>= 0x0100_0000`).
    base_vaddr: u64,
    /// Addressable byte span (`bytes.len + 1`, minimum `16`).
    span_bytes: u64,
    /// Backing `MirVm` allocation handle.
    alloc_id: ComptimeAllocId,
};

/// Monotonic allocation-checkpoint entry tracking an interned `dyn` vtable key in `MirVm`.
const VmInternedDynVtableEntry = struct {
    /// Heap-owned serialized vtable key slice stored in `interned_dyn_vtables`.
    key: []u8,
    /// `MirVm.allocations` index of the backing vtable allocation for checkpoint rewind eviction.
    alloc_idx: usize,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Default `--comptime-limit` step budget (`10,000,000` instructions, `DR-05` §3.4).
pub const DEFAULT_STEP_BUDGET: u64 = router.DEFAULT_COMPTIME_STEP_LIMIT;
/// Default `MirVm` memory limit (`64 MiB`, `E0508`).
pub const DEFAULT_MEM_LIMIT: u64 = 64 * 1024 * 1024;
/// Maximum `MirVm` call-stack recursion depth (`512`, `E0508`).
pub const MAX_CALL_DEPTH: u32 = 512;
/// Maximum cached entries in `PureCallMemoCache` (`4,096`).
pub const MAX_MEMO_ENTRIES: usize = 4_096;
/// Maximum total byte footprint of `PureCallMemoCache` (`16 MiB`).
pub const MAX_MEMO_BYTES: usize = 16 * 1024 * 1024;
/// Canonical IEEE-754 quiet NaN bit pattern for `f64` (`0x7FF8_0000_0000_0000`).
pub const CANONICAL_F64_QNAN_BITS: u64 = 0x7FF8_0000_0000_0000;
/// Canonical IEEE-754 quiet NaN bit pattern for `f32` (`0x7FC0_0000`).
pub const CANONICAL_F32_QNAN_BITS: u32 = 0x7FC0_0000;

/// Lower 30-bit payload mask for `ComptimeAllocId`.
const ALLOC_PAYLOAD_MASK: u32 = 0x3FFF_FFFF;
/// Synthetic callable index used by `Waker.wake_fn` handles returned from `current_waker()`.
const VM_BUILTIN_WAKER_FN_IDX: u32 = ALLOC_PAYLOAD_MASK - 2;
/// Maximum host alignment supported by `BumpArena.allocAligned` (`16` bytes).
const MAX_HOST_ALIGN_BYTES: usize = 16;

comptime {
    // Enforce exact Phase 5 `MirVm` byte-size invariants (`DR-05` §3.1):
    std.debug.assert(@sizeOf(ComptimeAllocId) == 4);
    std.debug.assert(@sizeOf(SymbolicPtr) == 8);
    std.debug.assert(@sizeOf(RegSlot) == 8);
    std.debug.assert(@sizeOf(ProvenanceEntry) == 8);
    std.debug.assert(@sizeOf(RodataReloc) == 12);
}

// -------------------------------------- INTERNALS --------------------------------------

// ------------- Type Layout & Value Classification -------------

/// Compares two `RodataReloc` slices for exact structural equality.
fn isRelocSliceEqual(lhs_slice: []const RodataReloc, rhs_slice: []const RodataReloc) bool {
    if (lhs_slice.len != rhs_slice.len) return false;
    for (lhs_slice, rhs_slice) |lhs_item, rhs_item| {
        if (lhs_item.byte_offset != rhs_item.byte_offset or
            lhs_item.target_alloc != rhs_item.target_alloc or
            lhs_item.target_byte_offset != rhs_item.target_byte_offset)
        {
            return false;
        }
    }
    return true;
}

/// Returns `true` if `raw_id` is a valid reifiable `InternPool` `TypeId` for `@type_info_id` (`ADR-26C`, `E0523`).
fn isReifiablePoolTypeId(pool: *const InternPool, raw_id: u32) bool {
    if (raw_id < TypeId.first_dynamic.toU32()) {
        const static_ty = TypeId.fromInt(raw_id);
        if (static_ty.isSizedPrimitive()) return true;
        if (static_ty == .opaque_ty) return true;
        return switch (static_ty) {
            .source_loc_ty, .fmt_spec_ty, .fmt_args_ty, .bencher_ty => true,
            else => false,
        };
    }
    if (raw_id >= pool.nodes.len) return false;
    const cand_ty = TypeId.fromInt(raw_id);
    if (pool.isOutRef(cand_ty)) return false;
    const node = pool.getNode(cand_ty);
    if (node.flags.has_error or node.flags.has_type_vars) return false;
    return switch (node.tag) {
        .primitive => pool.isTaskGroupType(cand_ty) or pool.isTaskHandleType(cand_ty),
        .array_ty, .soa_array_ty => (node.rhs & type_system.SYMBOLIC_ARRAY_LEN_FLAG) == 0,
        .builtin_group,
        .user_group,
        .tilde_approx,
        .trait_ty,
        .type_param,
        .associated_ty,
        .bind_once_group_var,
        .bind_many_any_var,
        => false,
        else => true,
    };
}

/// Classifies `raw_ty` into its 3-way `VmValueRepr`.
pub fn classifyValueRepr(
    pool: *const InternPool,
    sym_table: *const SymbolTable,
    raw_ty: TypeId,
    target_layout: TargetLayout,
) VmValueRepr {
    const ty = pool.unwrapUnderlyingType(raw_ty);
    switch (ty) {
        .unit_ty,
        .never_ty,
        .opaque_ty,
        .bool_ty,
        .char_ty,
        .i8_ty,
        .i16_ty,
        .i32_ty,
        .i64_ty,
        .isize_ty,
        .u8_ty,
        .u16_ty,
        .u32_ty,
        .u64_ty,
        .usize_ty,
        .f32_ty,
        .f64_ty,
        .untyped_int_ty,
        .untyped_float_ty,
        => return .inline_scalar,
        .source_loc_ty,
        .task_group_base_ty,
        .task_handle_base_ty,
        => return .inline_ptr,
        .i128_ty,
        .u128_ty,
        .str_ty,
        .fmt_spec_ty,
        .fmt_args_ty,
        .bencher_ty,
        => return .by_value_snapshot,
        else => {},
    }
    if (pool.isTaskGroupType(ty) or pool.isTaskHandleType(ty)) return .inline_ptr;
    const node = pool.getNode(ty);
    return switch (node.tag) {
        .ref_ty, .mut_ref_ty => if (pool.isSliceRefType(ty) or pool.isDynTraitPointee(ty))
            .by_value_snapshot
        else
            .inline_ptr,
        .raw_ptr_ty => if (pool.isDynTraitPointee(ty)) .by_value_snapshot else .inline_ptr,
        .fn_ty => .inline_ptr,
        .bit_field_ty => classifyValueRepr(
            pool,
            sym_table,
            pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs)),
            target_layout,
        ),
        else => .by_value_snapshot,
    };
}

/// Returns the integer bit width and signedness of `raw_ty` under `target_layout`.
fn resolveIntInfo(
    pool: *const InternPool,
    raw_ty: TypeId,
    target_layout: TargetLayout,
) ?struct { bits: u16, is_signed: bool } {
    var ty = pool.unwrapUnderlyingType(raw_ty);
    const node = pool.getNode(ty);
    if (node.tag == .bit_field_ty) {
        ty = pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
    } else if (node.tag == .enum_ty) {
        if (pool.getEnumBackingIntType(ty)) |backing_int_ty| {
            ty = pool.unwrapUnderlyingType(backing_int_ty);
        }
    }
    const ptr_bits: u16 = @as(u16, target_layout.ptr_byte_size) * 8;
    return switch (ty) {
        .bool_ty => .{ .bits = 1, .is_signed = false },
        .i8_ty => .{ .bits = 8, .is_signed = true },
        .u8_ty => .{ .bits = 8, .is_signed = false },
        .i16_ty => .{ .bits = 16, .is_signed = true },
        .u16_ty => .{ .bits = 16, .is_signed = false },
        .i32_ty, .untyped_int_ty => .{ .bits = 32, .is_signed = true },
        .u32_ty, .char_ty => .{ .bits = 32, .is_signed = false },
        .i64_ty => .{ .bits = 64, .is_signed = true },
        .u64_ty => .{ .bits = 64, .is_signed = false },
        .i128_ty => .{ .bits = 128, .is_signed = true },
        .u128_ty => .{ .bits = 128, .is_signed = false },
        .isize_ty => .{ .bits = ptr_bits, .is_signed = true },
        .usize_ty => .{ .bits = ptr_bits, .is_signed = false },
        else => null,
    };
}

/// Resolves field byte offset and `TypeId` within a `SourceLocData` `.rodata` descriptor (`SE-17`).
fn computeSourceLocFieldOffsetAndType(
    ordinal: u32,
    ptr_byte_size: u8,
) ?struct { byte_offset: u32, field_ty: TypeId } {
    const ptr_bytes: u32 = ptr_byte_size;
    return switch (ordinal) {
        0 => .{ .byte_offset = 0, .field_ty = .str_ty },
        1 => .{ .byte_offset = ptr_bytes * 2, .field_ty = .str_ty },
        2 => .{ .byte_offset = ptr_bytes * 4, .field_ty = .u32_ty },
        3 => .{ .byte_offset = ptr_bytes * 4 + 4, .field_ty = .u32_ty },
        else => null,
    };
}

/// Returns `true` when `raw_ty` is a Tier-2 3-word `.closure_ty` (`SE-19`).
fn isThreeWordClosureInVm(pool: *const InternPool, raw_ty: TypeId) bool {
    const ty = pool.unwrapUnderlyingType(raw_ty);
    if (pool.getTag(ty) != .closure_ty) return false;
    if (pool.getFnSignatureView(ty)) |sig_view| {
        return sig_view.capture_tier != .copy_tier or sig_view.has_linear_capture;
    }
    return false;
}

/// Returns `true` when `order_code` is a valid `DR-22` `MemoryOrder` (`0..5`).
inline fn isValidMemoryOrderCode(order_code: u128) bool {
    return order_code <= 5;
}

/// Canonicalizes `f64` NaNs to deterministic `0x7FF8_0000_0000_0000` (`DR-05` §3.5).
inline fn canonicalizeF64(val: f64) f64 {
    if (std.math.isNan(val)) return @bitCast(CANONICAL_F64_QNAN_BITS);
    return val;
}

/// Canonicalizes `f32` NaNs to deterministic `0x7FC0_0000` (`DR-05` §3.5).
inline fn canonicalizeF32(val: f32) f32 {
    if (std.math.isNan(val)) return @bitCast(CANONICAL_F32_QNAN_BITS);
    return val;
}

/// Encodes an `f32` value into a `RegSlot` (canonicalizing quiet NaNs).
inline fn packF32Slot(val: f32) RegSlot {
    const clean = canonicalizeF32(val);
    const bits: u32 = @bitCast(clean);
    return .{ .scalar_u64 = bits };
}

/// Decodes an `f32` value from a `RegSlot`.
inline fn unpackF32Slot(slot: RegSlot) f32 {
    const bits: u32 = @truncate(slot.scalar_u64);
    return canonicalizeF32(@bitCast(bits));
}

/// Masks a `u128` to the lowest `bits` (`1..128`).
inline fn maskToBitsU128(val: u128, bits: u16) u128 {
    if (bits >= 128) return val;
    if (bits == 0) return 0;
    return val & ((@as(u128, 1) << @intCast(bits)) - 1);
}

/// Sign-extends the lowest `bits` (`1..128`) of `raw` into `i128`.
inline fn signExtendToI128(raw: u128, bits: u16) i128 {
    if (bits >= 128) return @bitCast(raw);
    if (bits == 0) return 0;
    const masked = maskToBitsU128(raw, bits);
    const sign_bit = @as(u128, 1) << @intCast(bits - 1);
    if ((masked & sign_bit) != 0) {
        const high_ones = ~((@as(u128, 1) << @intCast(bits)) - 1);
        return @bitCast(masked | high_ones);
    }
    return @bitCast(masked);
}

/// Computes tag width in bytes and payload byte offset for `.optional_ty`, `.result_ty`, or `.enum_ty`.
pub fn computeSumTypeTagAndPayloadLayout(
    pool: *const InternPool,
    sym_table: *const SymbolTable,
    raw_sum_ty: TypeId,
    target_layout: TargetLayout,
) struct { tag_bytes: u32, payload_offset: u32, total_layout: TypeLayout } {
    const sum_ty = pool.unwrapUnderlyingType(raw_sum_ty);
    const total_layout = type_system.computeTypeLayoutWithPool(pool, sym_table, sum_ty, target_layout);
    const node = pool.getNode(sum_ty);
    return switch (node.tag) {
        .optional_ty, .result_ty, .enum_ty => blk: {
            const sum_lay = type_system.computeSumMemoryLayout(pool, sym_table, sum_ty, target_layout);
            break :blk .{
                .tag_bytes = sum_lay.tag_bytes,
                .payload_offset = @intCast(sum_lay.payload_offset),
                .total_layout = total_layout,
            };
        },
        else => .{ .tag_bytes = 0, .payload_offset = 0, .total_layout = total_layout },
    };
}

/// Resolves the payload `TypeId` of variant `tag_ordinal` inside `raw_sum_ty`.
fn resolveVariantPayloadType(
    pool: *const InternPool,
    sym_table: *const SymbolTable,
    raw_sum_ty: TypeId,
    tag_ordinal: u32,
) TypeId {
    const sum_ty = pool.unwrapUnderlyingType(raw_sum_ty);
    const node = pool.getNode(sum_ty);
    return switch (node.tag) {
        .optional_ty => if (tag_ordinal == 1) TypeId.fromInt(node.lhs) else .unit_ty,
        .result_ty => if (tag_ordinal == 0) TypeId.fromInt(node.lhs) else TypeId.fromInt(node.rhs),
        .enum_ty => blk: {
            const sym_idx = SymbolIndex.fromInt(node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < sym_table.symbols.items.len) {
                const enum_sym = sym_table.getSymbol(sym_idx).*;
                if (!enum_sym.target_scope.isNone()) {
                    const subst = type_system.NominalTypeSubst.init(pool, sym_table, sum_ty);
                    var ord: u32 = 0;
                    for (sym_table.getScopeMembers(enum_sym.target_scope)) |mem_idx| {
                        const mem_sym = sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind != .enum_variant_sym) continue;
                        if (ord == tag_ordinal) break :blk subst.lookupExisting(pool, mem_sym.type_id);
                        ord += 1;
                    }
                }
            }
            break :blk .unit_ty;
        },
        else => .unit_ty,
    };
}

/// Returns `true` when `raw_ty` unwraps to a `@repr(C, packed: …)` `.struct_ty` with capped field alignment.
fn isPackedStructType(pool: *const InternPool, sym_table: *const SymbolTable, raw_ty: TypeId) bool {
    const ty = pool.unwrapUnderlyingType(raw_ty);
    const node = pool.getNode(ty);
    if (node.tag != .struct_ty) return false;
    const sym_idx = SymbolIndex.fromInt(node.rhs);
    if (sym_idx.isNone() or sym_idx.asInt() >= sym_table.symbols.items.len) return false;
    return sym_table.getSymbol(sym_idx).packedCapBytes() > 0;
}

/// Computes the byte offset and field `TypeId` of `field_ordinal` inside a `.struct_ty`, `.tuple_ty`, or `.union_ty`.
pub fn computeCompositeFieldOffsetAndType(
    pool: *const InternPool,
    sym_table: *const SymbolTable,
    raw_comp_ty: TypeId,
    field_ordinal: u32,
    target_layout: TargetLayout,
) ?struct { byte_offset: u32, field_ty: TypeId } {
    const comp_ty = pool.unwrapUnderlyingType(raw_comp_ty);
    if (comp_ty == .fmt_spec_ty) {
        return switch (field_ordinal) {
            0 => .{ .byte_offset = 0, .field_ty = .u32_ty },
            1 => .{ .byte_offset = 4, .field_ty = .u16_ty },
            2 => .{ .byte_offset = 6, .field_ty = .u16_ty },
            else => null,
        };
    }
    if (comp_ty == .bencher_ty) {
        const ptr_ty = pool.lookupSimpleExisting(
            .raw_ptr_ty,
            .{ .is_copy = true, .is_sized = true },
            TypeId.opaque_ty.toU32(),
            1,
        ) orelse .usize_ty;
        return switch (field_ordinal) {
            0 => .{ .byte_offset = 0, .field_ty = ptr_ty },
            1 => .{ .byte_offset = target_layout.ptr_byte_size, .field_ty = .usize_ty },
            else => null,
        };
    }
    const node = pool.getNode(comp_ty);
    switch (node.tag) {
        .tuple_ty => {
            const elems = pool.getTupleElements(comp_ty);
            if (field_ordinal >= elems.len) return null;
            const byte_off = type_system.computeTupleElemOffset(
                pool,
                sym_table,
                comp_ty,
                field_ordinal,
                target_layout,
            ) orelse return null;
            return .{ .byte_offset = @intCast(byte_off), .field_ty = TypeId.fromInt(elems[field_ordinal]) };
        },
        .struct_ty => {
            const byte_off = type_system.computeStructFieldOffset(
                pool,
                sym_table,
                comp_ty,
                field_ordinal,
                target_layout,
            ) orelse return null;
            const sym_idx = SymbolIndex.fromInt(node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < sym_table.symbols.items.len) {
                const st_sym = sym_table.getSymbol(sym_idx).*;
                if (!st_sym.target_scope.isNone()) {
                    const subst = type_system.NominalTypeSubst.init(pool, sym_table, comp_ty);
                    var ord: u32 = 0;
                    for (sym_table.getScopeMembers(st_sym.target_scope)) |mem_idx| {
                        const mem_sym = sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind != .field_sym) continue;
                        if (ord == field_ordinal) {
                            return .{
                                .byte_offset = @intCast(byte_off),
                                .field_ty = subst.lookupExisting(pool, mem_sym.type_id),
                            };
                        }
                        ord += 1;
                    }
                }
            }
            return null;
        },
        .union_ty => {
            const sym_idx = SymbolIndex.fromInt(node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < sym_table.symbols.items.len) {
                const un_sym = sym_table.getSymbol(sym_idx).*;
                if (!un_sym.target_scope.isNone()) {
                    const subst = type_system.NominalTypeSubst.init(pool, sym_table, comp_ty);
                    var ord: u32 = 0;
                    for (sym_table.getScopeMembers(un_sym.target_scope)) |mem_idx| {
                        const mem_sym = sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind != .field_sym) continue;
                        if (ord == field_ordinal) {
                            return .{ .byte_offset = 0, .field_ty = subst.lookupExisting(pool, mem_sym.type_id) };
                        }
                        ord += 1;
                    }
                }
            }
            return null;
        },
        else => return null,
    }
}

/// Computes the byte offset and column element `TypeId` of column `field_ordinal` inside `#soa [S; elem_capacity]`.
fn computeSoaColumnOffsetAndType(
    pool: *const InternPool,
    sym_table: *const SymbolTable,
    elem_struct_ty: TypeId,
    field_ordinal: u32,
    elem_capacity: u32,
    target_layout: TargetLayout,
) ?struct { column_byte_offset: u32, field_ty: TypeId } {
    const col_info = type_system.computeSoaColumnInfoReadOnly(
        pool,
        sym_table,
        elem_struct_ty,
        elem_capacity,
        field_ordinal,
        target_layout,
    ) orelse return null;
    return .{
        .column_byte_offset = @intCast(col_info.byte_offset),
        .field_ty = col_info.field_ty,
    };
}

// -------------- Reflection & VFS Sandbox Helpers --------------

/// Returns `true` if `stem` matches a reserved Windows DOS device name (`CON`, `PRN`, `AUX`, `NUL`,
/// `COM1`–`COM9`, `LPT1`–`LPT9`, case-insensitive).
fn isReservedWindowsDeviceStem(stem: []const u8) bool {
    if (stem.len == 3) {
        return std.ascii.eqlIgnoreCase(stem, "CON") or
            std.ascii.eqlIgnoreCase(stem, "PRN") or
            std.ascii.eqlIgnoreCase(stem, "AUX") or
            std.ascii.eqlIgnoreCase(stem, "NUL");
    }
    if (stem.len == 4 and stem[3] >= '1' and stem[3] <= '9') {
        return std.ascii.eqlIgnoreCase(stem[0..3], "COM") or
            std.ascii.eqlIgnoreCase(stem[0..3], "LPT");
    }
    return false;
}

/// Validates a relative `@embed_bytes(path)` string, rejecting empty paths, absolute paths, Windows
/// drive prefixes, NUL bytes, `.` or `..` segments, empty segments, and reserved Windows device stems
/// (`DR-05` §3.3, `DR-20` `Fix-17` Gate D -> `E0326`).
pub fn isValidSandboxedEmbedPath(rel_path: []const u8) bool {
    if (rel_path.len == 0) return false;
    if (rel_path[0] == '/' or rel_path[0] == '\\') return false;
    if (std.fs.path.isAbsolute(rel_path)) return false;
    for (rel_path) |byte_val| {
        if (byte_val == 0 or byte_val == ':') return false;
    }

    var start_pos: usize = 0;
    var idx: usize = 0;
    while (idx <= rel_path.len) : (idx += 1) {
        const is_sep = idx == rel_path.len or rel_path[idx] == '/' or rel_path[idx] == '\\';
        if (is_sep) {
            const segment = rel_path[start_pos..idx];
            if (segment.len == 0) return false;
            if (std.mem.eql(u8, segment, ".") or std.mem.eql(u8, segment, "..")) return false;
            const trimmed_seg = std.mem.trimEnd(u8, segment, " .");
            if (trimmed_seg.len == 0) return false;
            const dot_pos = std.mem.indexOfScalar(u8, trimmed_seg, '.') orelse trimmed_seg.len;
            const stem = std.mem.trimEnd(u8, trimmed_seg[0..dot_pos], " ");
            if (isReservedWindowsDeviceStem(stem)) return false;
            start_pos = idx + 1;
        }
    }
    return true;
}

/// Returns `true` if canonical file path `canon_target` is strictly nested inside canonical directory
/// `canon_root` on a path-component boundary.
pub fn isCanonicalPathWithinRoot(canon_root: []const u8, canon_target: []const u8) bool {
    if (canon_root.len == 0 or canon_target.len == 0) return false;
    const root_trimmed = std.mem.trimEnd(u8, canon_root, "/\\");
    if (canon_target.len <= root_trimmed.len) return false;

    for (0..root_trimmed.len) |idx| {
        const root_byte = root_trimmed[idx];
        const target_byte = canon_target[idx];
        const is_root_sep = root_byte == '/' or root_byte == '\\';
        const is_target_sep = target_byte == '/' or target_byte == '\\';
        if (is_root_sep and is_target_sep) continue;
        if (builtin.os.tag == .windows) {
            if (std.ascii.toLower(root_byte) != std.ascii.toLower(target_byte)) return false;
        } else {
            if (root_byte != target_byte) return false;
        }
    }

    const boundary_byte = canon_target[root_trimmed.len];
    return boundary_byte == '/' or boundary_byte == '\\';
}

/// Returns `true` if the suffix of `canon_target` beneath `canon_root` matches `rel_path` segment-for-segment
/// without traversing any intermediate symlink or NTFS junction/reparse point (`DR-20` `Fix-17` Gate D).
pub fn isDirectCanonicalSubpath(canon_root: []const u8, canon_target: []const u8, rel_path: []const u8) bool {
    if (!isCanonicalPathWithinRoot(canon_root, canon_target)) return false;
    const root_trimmed = std.mem.trimEnd(u8, canon_root, "/\\");
    const target_rel = canon_target[root_trimmed.len + 1 ..];
    if (target_rel.len != rel_path.len) return false;
    for (0..rel_path.len) |i| {
        const lhs_byte = target_rel[i];
        const rhs_byte = rel_path[i];
        const is_lhs_sep = lhs_byte == '/' or lhs_byte == '\\';
        const is_rhs_sep = rhs_byte == '/' or rhs_byte == '\\';
        if (is_lhs_sep and is_rhs_sep) continue;
        if (builtin.os.tag == .windows) {
            if (std.ascii.toLower(lhs_byte) != std.ascii.toLower(rhs_byte)) return false;
        } else {
            if (lhs_byte != rhs_byte) return false;
        }
    }
    return true;
}

/// Formats the canonical monochrome CoreX type name for `@type_name[T]()` (`DR-05` §3.3).
fn formatCanonicalTypeName(
    allocator: std.mem.Allocator,
    pool: *const InternPool,
    sym_table: *const SymbolTable,
    ty: TypeId,
) ![]u8 {
    var stack_buf: [512]u8 = undefined;
    const formatted = pool.formatType(ty, sym_table, &stack_buf);
    return allocator.dupe(u8, formatted);
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------- Sandboxed Register Virtual Machine -------------

/// Sandboxed 64-bit register virtual machine executing `MirBody` CFGs at compile time (`DR-05` §3).
pub const MirVm = struct {
    /// Backing host allocator for growable metadata tables.
    allocator: std.mem.Allocator,
    /// Shared string interner for string literals and `@type_name` / `Debug` output.
    interner: *StringInterner,
    /// Canonical `InternPool` for layout and type reflection queries.
    pool: *InternPool,
    /// Canonical `SymbolTable` for struct/enum/trait/attribute reflection queries.
    sym_table: *const SymbolTable,
    /// Optional `DiagnosticSink` receiving `E0501`–`E0510` diagnostics with stack traces.
    diagnostic_sink: ?*DiagnosticSink,
    /// Optional shared `.rodata` pool for constant promotion and `@embed_bytes` interning.
    rodata_pool: *RodataPool,
    /// Optional shared pure-call memoization cache.
    memo_cache: ?*PureCallMemoCache = null,
    /// Active execution limits and target layout configuration.
    options: VmExecOptions = .{},

    /// Bump arena backing `ComptimeAllocation.bytes` and `init_mask` slices (`<= 16B` host alignment).
    arena: BumpArena,
    /// LIFO scratch bump arena backing synchronous `VmCallFrame` registers, local slots, and snapshots.
    frame_arena: BumpArena,
    /// 1-based table of `ComptimeAllocation`s (`index 0` is reserved `.null_ptr`).
    allocations: std.ArrayListUnmanaged(ComptimeAllocation) = .empty,
    /// Registered callable functions (`ComptimeAllocId.fromFnIndex(idx)`).
    callables: std.ArrayListUnmanaged(VmCallableEntry) = .empty,
    /// Lookup map `DefId.asInt() -> callable_idx`.
    def_to_callable: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    /// Lookup map `SymbolIndex.asInt() -> callable_idx`.
    sym_to_callable: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    /// Set of `DefId.asInt()` callables loaded on demand from `CompilerDb.buildDefMir`.
    db_backed_defs: std.AutoHashMapUnmanaged(u32, void) = .empty,
    /// Transitive `CompilerDb` `QueryKey`s observed during frame execution.
    observed_query_deps: std.ArrayListUnmanaged(query_db.QueryKey) = .empty,
    /// Active `MirVm` call-stack frames (`len <= options.max_call_depth`).
    call_stack: std.ArrayListUnmanaged(VmCallFrame) = .empty,
    /// Active instruction span inside the top frame (for exact trap diagnostics).
    active_inst_span: Span = .{ .file_id = .none, .start_byte = 0, .end_byte = 0 },
    /// Total instructions executed so far (`<= options.step_budget`).
    steps_executed: u64 = 0,
    /// Total tracked allocation bytes currently consumed (`<= options.mem_limit`).
    bytes_used: u64 = 0,
    /// Ordered `@drop_trace(id)` ledger recorded during `MirVm` execution (`DR-20` Phase 6).
    drop_trace: std.ArrayListUnmanaged(i64) = .empty,
    /// Count of currently live virtual heap/container allocations (`0` on leak-free completion).
    live_heap_allocs: u32 = 0,
    /// Nesting depth of active `[abort_on_panic]` vacated projection windows.
    abort_on_panic_depth: u32 = 0,
    /// Set to `true` when a trap inside an `[abort_on_panic]` window triggered immediate abort.
    has_aborted_vacated_panic: bool = false,
    /// Non-null dangling `0`-byte sentinel allocation for empty slices.
    dangling_empty_alloc: ComptimeAllocId = .null_ptr,
    /// Dynamic 10-slot `Context` capability register bank (`DR-08` §5.3, `DR-21` `SE-08`).
    context_slots: [10]RegSlot = @splat(.{ .scalar_u64 = 0 }),
    /// Per-slot initialization flags for `context_slots` (`false` returns zero-initialized default).
    context_slots_init: [10]bool = @splat(false),
    /// Per-slot stored `TypeId` for `context_slots` (coerces synthetic capability handles across slots).
    context_slot_types: [10]TypeId = @splat(.unit_ty),
    /// Monotonic counter incremented on any `Context` read/write/region operation (`SE-08` memo guard).
    context_op_counter: u64 = 0,
    /// Monotonic counter incremented whenever a coroutine frame is created, polled, or canceled.
    coro_op_counter: u64 = 0,
    /// Process exit code recorded when `@sys_exit(code)` runs under `is_oracle_runtime_mode`.
    exited_with_code: ?i32 = null,
    /// Suspended/unpolled stackless coroutine frames indexed by `handle_id - 1`.
    coro_frames: std.ArrayListUnmanaged(VmCoroFrame) = .empty,
    /// Spawned `TaskGroup` task nodes indexed by `task_id`.
    task_nodes: std.ArrayListUnmanaged(VmTaskNode) = .empty,
    /// Structured concurrency `TaskGroup` nurseries indexed by `group_id`.
    task_groups: std.ArrayListUnmanaged(VmTaskGroup) = .empty,
    /// Active FIFO cooperative ready queue (`0` = root `block_on`, `task_id + 1` = spawned task).
    exec_ready_queue: std.ArrayListUnmanaged(u32) = .empty,
    /// Waker notification inbox drained into `exec_ready_queue` by `block_on` / `TaskGroup` exit.
    exec_waker_inbox: std.ArrayListUnmanaged(u32) = .empty,
    /// Deadline-bounded `with_timeout` states indexed by `handle_id - 1`.
    timeout_states: std.ArrayListUnmanaged(VmTimeoutState) = .empty,
    /// Leaf `park_if_eq` states indexed by `handle_id - 1`.
    park_states: std.ArrayListUnmanaged(VmParkIfEqState) = .empty,
    /// Currently polling executor item (`0` = root, `task_id + 1` = spawned task, `maxInt(u32)` = none).
    active_polling_item: u32 = std.math.maxInt(u32),
    /// `true` while executing a coroutine `cancel_bb` cleanup pad so `async_task_group_exit` cancels children.
    is_active_coro_canceling: bool = false,
    /// Lazily allocated `64 B` zero-initialized TLS backing block for `@tls_scratch_ptr()`.
    tls_scratch_alloc: ComptimeAllocId = .none,
    /// Lazily allocated `384 B` zero-initialized TLS backing block for `@tls_alloc_state()`.
    tls_alloc_state_alloc: ComptimeAllocId = .none,
    /// Heap-stable specialized `MirBody` clones materialized during generic `comptime` calls (`STD-04`).
    owned_spec_bodies: std.ArrayListUnmanaged(*MirBody) = .empty,
    /// Cache mapping mangled specialized `MirBody.name.asInt()` to `callables` table index (`STD-04`).
    spec_body_to_callable: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    /// Map `ComptimeAllocId.asInt() -> base_vaddr` for `.std_core` / oracle pointer tagging.
    vaddr_by_alloc: std.AutoHashMapUnmanaged(u32, u64) = .empty,
    /// Sorted virtual address ranges for `usize -> *mut T` pointer recovery.
    vaddr_spans: std.ArrayListUnmanaged(VmVirtualRange) = .empty,
    /// Next virtual base address (`16 MiB` base, fits cleanly in both `32-bit` and `64-bit` `usize`).
    next_vaddr: u64 = 0x0100_0000,
    /// Lazily initialized host OS descriptor/handle state for `is_oracle_runtime_mode` `core.sys` shims (`STD-02`).
    host_sys_state: ?mir_vm_sys_shim.VmHostSysState = null,
    /// Active `ComptimeStrBuilder` growable UTF-8 buffers indexed by `buf_handle - 1` (`ADR-26D`).
    comptime_str_builders: std.ArrayListUnmanaged(std.ArrayListUnmanaged(u8)) = .empty,
    /// Cumulative UTF-8 bytes allocated across `ComptimeStrBuilder` buffers (`<= MAX_COMPTIME_STR_BYTES`).
    total_comptime_str_bytes: usize = 0,
    /// Growable backing buffer for $O(N)$ amortized `out = f"{out}…"` unique-tail `comptime` string appends (`ADR-26D`).
    tail_str_buf: std.ArrayListUnmanaged(u8) = .empty,
    /// `init_mask` words backing `tail_str_alloc_id`.
    tail_str_init_mask: std.ArrayListUnmanaged(u64) = .empty,
    /// Dedicated `MirVm` allocation slot viewing `tail_str_buf.items` (`ADR-26D`).
    tail_str_alloc_id: ComptimeAllocId = .none,
    /// Active logical UTF-8 byte length (excluding trailing NUL) of `tail_str_buf`.
    tail_str_cur_len: usize = 0,
    /// Content-addressed `dyn` vtable descriptor cache (`key_bytes -> vt_ptr`) matching `.rodata` vtable deduplication.
    interned_dyn_vtables: std.StringHashMapUnmanaged(SymbolicPtr) = .empty,
    /// Monotonic vtable key log supporting $O(1)$ tail eviction across `restoreVmArenaCheckpoint`.
    interned_dyn_vtable_keys: std.ArrayListUnmanaged(VmInternedDynVtableEntry) = .empty,

    /// Initializes a `MirVm` instance with reserved slot `0` (`.null_ptr`) in `allocations`.
    pub fn init(
        allocator: std.mem.Allocator,
        interner: *StringInterner,
        pool: *InternPool,
        sym_table: *const SymbolTable,
        rodata_pool: *RodataPool,
        memo_cache: ?*PureCallMemoCache,
        diagnostic_sink: ?*DiagnosticSink,
        options: VmExecOptions,
    ) !MirVm {
        var vm = MirVm{
            .allocator = allocator,
            .interner = interner,
            .pool = pool,
            .sym_table = sym_table,
            .diagnostic_sink = diagnostic_sink,
            .rodata_pool = rodata_pool,
            .memo_cache = memo_cache,
            .options = options,
            .arena = BumpArena.init(allocator),
            .frame_arena = BumpArena.init(allocator),
        };
        errdefer vm.deinit();

        // Reserve index `0` as the unmapped `.null_ptr` sentinel (`is_live = false`):
        try vm.allocations.append(allocator, .{
            .bytes = &.{},
            .init_mask = &.{},
            .align_log2 = 0,
            .is_mutable = false,
            .is_live = false,
            .is_stack_frame = false,
        });
        // Reserve index `1` as the live, aligned, `0`-byte dangling slice sentinel:
        try vm.allocations.append(allocator, .{
            .bytes = &.{},
            .init_mask = &.{},
            .align_log2 = 16,
            .is_mutable = false,
            .is_live = true,
            .is_stack_frame = false,
        });
        vm.dangling_empty_alloc = ComptimeAllocId.fromVmIndex(1);
        if (options.initial_rng_seed != 0) {
            vm.context_slots[2] = .{ .scalar_u64 = options.initial_rng_seed };
            vm.context_slot_types[2] = .u64_ty;
            vm.context_slots_init[2] = true;
        }
        return vm;
    }

    /// Releases all `MirVm` arenas, provenance lists, callable maps, and frames.
    pub fn deinit(self: *MirVm) void {
        for (self.call_stack.items) |*frame| {
            frame.extra_stack_allocs.deinit(self.allocator);
        }
        self.call_stack.deinit(self.allocator);

        for (self.coro_frames.items) |*coro| {
            if (!coro.is_released) {
                if (coro.regs.len > 0) self.allocator.free(coro.regs);
                if (coro.local_ptrs.len > 0) self.allocator.free(coro.local_ptrs);
                if (coro.owned_local_allocs.len > 0) self.allocator.free(coro.owned_local_allocs);
                coro.extra_allocs.deinit(self.allocator);
                coro.is_released = true;
            }
        }
        self.coro_frames.deinit(self.allocator);
        for (self.task_groups.items) |*grp| {
            grp.task_ids.deinit(self.allocator);
        }
        self.task_groups.deinit(self.allocator);
        self.task_nodes.deinit(self.allocator);
        self.exec_ready_queue.deinit(self.allocator);
        self.exec_waker_inbox.deinit(self.allocator);
        self.timeout_states.deinit(self.allocator);
        self.park_states.deinit(self.allocator);

        if (self.host_sys_state) |*sys_st| {
            sys_st.deinit(self.allocator);
            self.host_sys_state = null;
        }
        for (self.allocations.items) |*alloc_rec| {
            alloc_rec.provenance.deinit(self.allocator);
        }
        self.allocations.deinit(self.allocator);
        for (self.owned_spec_bodies.items) |spec_ptr| {
            spec_ptr.deinit();
            self.allocator.destroy(spec_ptr);
        }
        self.owned_spec_bodies.deinit(self.allocator);
        self.spec_body_to_callable.deinit(self.allocator);
        self.callables.deinit(self.allocator);
        self.def_to_callable.deinit(self.allocator);
        self.sym_to_callable.deinit(self.allocator);
        self.db_backed_defs.deinit(self.allocator);
        self.observed_query_deps.deinit(self.allocator);
        self.drop_trace.deinit(self.allocator);
        self.vaddr_by_alloc.deinit(self.allocator);
        self.vaddr_spans.deinit(self.allocator);
        for (self.comptime_str_builders.items) |*sb_buf| {
            sb_buf.deinit(self.allocator);
        }
        self.comptime_str_builders.deinit(self.allocator);
        self.tail_str_buf.deinit(self.allocator);
        self.tail_str_init_mask.deinit(self.allocator);
        for (self.interned_dyn_vtable_keys.items) |vt_entry| {
            self.allocator.free(vt_entry.key);
        }
        self.interned_dyn_vtable_keys.deinit(self.allocator);
        self.interned_dyn_vtables.deinit(self.allocator);
        self.frame_arena.deinit();
        self.arena.deinit();
        self.* = undefined;
    }

    /// Returns the ordered slice of `@drop_trace(id)` integers recorded so far.
    pub fn asDropTraceSlice(self: *const MirVm) []const i64 {
        return self.drop_trace.items;
    }

    /// Returns the number of unfreed virtual heap/container allocations currently live in `self`.
    pub fn countUnfreedHeapAllocations(self: *const MirVm) u32 {
        return self.live_heap_allocs;
    }

    /// Allocates a mutable virtual heap/container block tracked in `live_heap_allocs`.
    pub fn allocHeapMemory(
        self: *MirVm,
        byte_size: u64,
        align_log2: u8,
        origin_span: Span,
    ) VmEvalError!SymbolicPtr {
        const alloc_id = try self.allocMemory(
            byte_size,
            align_log2,
            true,
            false,
            false,
            0,
            origin_span,
        );
        self.allocations.items[alloc_id.payloadIndex()].is_heap_alloc = true;
        self.live_heap_allocs += 1;
        return .{ .alloc_id = alloc_id, .byte_offset = 0 };
    }

    /// Frees a live virtual heap/container allocation at base offset `0`, trapping `E0506` on invalid/double-free.
    pub fn freeHeapMemory(self: *MirVm, ptr: SymbolicPtr) VmEvalError!void {
        if (ptr.alloc_id.isNullOrNone() or ptr.alloc_id.domain() != .vm_alloc) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "cannot deallocate null or non-heap pointer during `comptime` evaluation",
                "invalid deallocation pointer here",
                null,
            );
        }
        const slot_idx = ptr.alloc_id.payloadIndex();
        if (slot_idx == 0 or slot_idx >= self.allocations.items.len) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "invalid `ComptimeAllocId` handle deallocated during `comptime` evaluation",
                "invalid allocation handle",
                null,
            );
        }
        const alloc_rec = &self.allocations.items[slot_idx];
        if (!alloc_rec.is_live) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "double-free or deallocation of dead memory during `comptime` evaluation",
                "already-freed allocation deallocated here",
                null,
            );
        }
        if (ptr.byte_offset != 0 or !alloc_rec.is_heap_alloc or alloc_rec.is_stack_frame) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "cannot deallocate stack-local, snapshot, or interior pointer during `comptime` evaluation",
                "non-heap or interior pointer deallocated here",
                null,
            );
        }
        alloc_rec.is_live = false;
        self.bytes_used -|= alloc_rec.bytes.len;
        self.live_heap_allocs -= 1;
    }

    /// Marks `def_id` as backed by `CompilerDb` so pure-call memoization records `.build_def_mir` invalidation.
    pub fn markDbBackedDef(self: *MirVm, def_id: DefId) !void {
        if (!def_id.isNone()) {
            try self.db_backed_defs.put(self.allocator, def_id.asInt(), {});
        }
    }

    /// Registers a lowered `MirBody` so direct and indirect calls can invoke it.
    pub fn registerBody(
        self: *MirVm,
        body: *const MirBody,
        symbol_index: SymbolIndex,
    ) !ComptimeAllocId {
        const effective_sym = if (!symbol_index.isNone()) symbol_index else body.symbol_index;
        const idx: u32 = @intCast(self.callables.items.len);
        try self.callables.append(self.allocator, .{
            .body = body,
            .def_id = body.def_id,
            .symbol_index = effective_sym,
            .is_extern = false,
        });
        if (!body.def_id.isNone()) {
            try self.def_to_callable.put(self.allocator, body.def_id.asInt(), idx);
        }
        if (!effective_sym.isNone()) {
            try self.sym_to_callable.put(self.allocator, effective_sym.asInt(), idx);
        }
        return ComptimeAllocId.fromFnIndex(idx);
    }

    /// Registers an `extern` FFI prototype so calling it at `comptime` deterministically traps `E0503`.
    pub fn registerExternFn(
        self: *MirVm,
        def_id: DefId,
        symbol_index: SymbolIndex,
    ) !ComptimeAllocId {
        const idx: u32 = @intCast(self.callables.items.len);
        try self.callables.append(self.allocator, .{
            .body = null,
            .def_id = def_id,
            .symbol_index = symbol_index,
            .is_extern = true,
        });
        if (!def_id.isNone()) {
            try self.def_to_callable.put(self.allocator, def_id.asInt(), idx);
        }
        if (!symbol_index.isNone()) {
            try self.sym_to_callable.put(self.allocator, symbol_index.asInt(), idx);
        }
        return ComptimeAllocId.fromFnIndex(idx);
    }

    /// Evaluates a zero-argument `MirBody` (e.g., `const` initializer or `comptime { … }` block)
    /// or a `MirBody` with pre-populated `arg_slots`.
    pub fn evalBody(
        self: *MirVm,
        body: *const MirBody,
        arg_slots: []const RegSlot,
    ) VmEvalError!VmEvalResult {
        self.active_inst_span = Span.init(body.file_id, 0, 0);
        const ret_slot = if (body.is_async)
            try self.evalAsyncBodyBlocking(body, arg_slots)
        else
            try self.invokeBodyInternal(
                body,
                arg_slots,
                &.{},
                Span.init(body.file_id, 0, 0),
            );
        const ret_repr = classifyValueRepr(self.pool, self.sym_table, body.ret_ty, self.options.target_layout);
        // Verify no dangling stack pointer escaped in the top-level return value (`E0506`):
        try self.verifyNoEscapingStackPointers(body.ret_ty, ret_repr, ret_slot);
        return .{
            .type_id = body.ret_ty,
            .repr = ret_repr,
            .slot = ret_slot,
            .steps_executed = self.steps_executed,
        };
    }

    // ----------- Diagnostics & Stack-Trace Construction -----------

    /// Resolves `(file_id, tok_idx)` into a concrete `Span` using `options.file_tokens` when available.
    fn resolveTokenSpan(self: *const MirVm, file_id: FileId, tok_idx: TokenIndex) Span {
        if (!tok_idx.isNone()) {
            if (self.options.file_tokens) |tok_map| {
                if (tok_map.get(file_id.asInt())) |tok_buf| {
                    if (tok_idx.asInt() < tok_buf.countTokens()) {
                        return tok_buf.getTokenSpan(file_id, tok_idx);
                    }
                }
            }
        }
        return Span.init(file_id, 0, 0);
    }

    /// Formats and emits a trap diagnostic without leaking intermediate strings, then returns `err_tag`.
    pub fn failWithTrap(
        self: *MirVm,
        err_tag: VmEvalError,
        code: DiagnosticCode,
        message: []const u8,
        primary_label: []const u8,
        help_note: ?[]const u8,
    ) VmEvalError {
        if (self.diagnostic_sink) |sink| {
            const trap_span = self.active_inst_span;
            var labels: std.ArrayListUnmanaged(LabeledSpan) = .empty;
            defer labels.deinit(self.allocator);

            labels.append(self.allocator, .{
                .span = trap_span,
                .label = primary_label,
                .style = .primary,
            }) catch return error.OutOfMemory;

            var depth_idx = self.call_stack.items.len;
            while (depth_idx > 1) {
                depth_idx -= 1;
                const frame = self.call_stack.items[depth_idx];
                const caller_frame = self.call_stack.items[depth_idx - 1];
                const caller_name = if (caller_frame.body.name != .empty)
                    self.interner.get(caller_frame.body.name)
                else
                    "<comptime>";
                var stack_buf: [160]u8 = undefined;
                const formatted = std.fmt.bufPrint(
                    &stack_buf,
                    "called at `comptime` from `{s}`",
                    .{caller_name},
                ) catch "called at `comptime`";
                const owned_lbl = sink.arena.dupe(u8, formatted) catch return error.OutOfMemory;
                labels.append(self.allocator, .{
                    .span = frame.call_site_span,
                    .label = owned_lbl,
                    .style = .secondary,
                }) catch return error.OutOfMemory;
            }

            var note_arr: [1][]const u8 = undefined;
            const notes_slice: []const []const u8 = if (help_note) |note_str| blk: {
                note_arr[0] = note_str;
                break :blk note_arr[0..1];
            } else &.{};

            sink.emit(.{
                .code = code,
                .severity = .err,
                .primary_span = trap_span,
                .message = message,
                .labels = labels.items,
                .notes = notes_slice,
            }) catch return error.OutOfMemory;
        }
        if (self.abort_on_panic_depth > 0) {
            self.has_aborted_vacated_panic = true;
            return error.AbortedVacatedPanic;
        }
        return err_tag;
    }

    // ---------- Allocation, `init_mask` & Provenance API ----------

    /// Allocates a new `ComptimeAllocation` in `self.arena` (clamped `<= 16B` host align).
    pub fn allocMemory(
        self: *MirVm,
        byte_size: u64,
        align_log2: u8,
        is_mutable: bool,
        is_stack_frame: bool,
        is_zero_initialized: bool,
        soa_elem_capacity: u32,
        origin_span: Span,
    ) VmEvalError!ComptimeAllocId {
        if (self.allocations.items.len >= ALLOC_PAYLOAD_MASK) {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`comptime` allocation count exceeded 30-bit `ComptimeAllocId` capacity",
                "allocation limit exceeded here",
                null,
            );
        }
        const next_bytes = std.math.add(u64, self.bytes_used, byte_size) catch {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`comptime` memory usage overflowed 64-bit byte counter",
                "memory cap exceeded here",
                null,
            );
        };
        if (next_bytes > self.options.mem_limit or byte_size > std.math.maxInt(u32)) {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`comptime` memory limit (`64 MiB`) exceeded during evaluation",
                "allocation exceeded memory budget here",
                null,
            );
        }

        const size_usize: usize = @intCast(byte_size);
        const clamped_shift: u4 = @intCast(@min(align_log2, 4));
        const host_align: usize = @min(@as(usize, 1) << clamped_shift, MAX_HOST_ALIGN_BYTES);
        const raw_bytes: []u8 = if (size_usize > 0)
            self.arena.allocAligned(size_usize, host_align) catch return error.OutOfMemory
        else
            &.{};
        if (size_usize > 0) @memset(raw_bytes, 0);

        const mask_words = (size_usize + 63) / 64;
        const init_mask: []u64 = if (mask_words > 0)
            self.arena.allocSlice(u64, mask_words) catch return error.OutOfMemory
        else
            &.{};
        if (mask_words > 0) {
            @memset(init_mask, if (is_zero_initialized) std.math.maxInt(u64) else 0);
        }

        const slot_idx: u32 = @intCast(self.allocations.items.len);
        self.allocations.append(self.allocator, .{
            .bytes = raw_bytes,
            .init_mask = init_mask,
            .align_log2 = align_log2,
            .is_mutable = is_mutable,
            .is_live = true,
            .is_stack_frame = is_stack_frame,
            .soa_elem_capacity = soa_elem_capacity,
            .origin_span = origin_span,
        }) catch return error.OutOfMemory;

        self.bytes_used = next_bytes;
        return ComptimeAllocId.fromVmIndex(slot_idx);
    }

    /// Returns `true` if byte `byte_idx` is marked initialized inside `alloc_rec`.
    inline fn isByteInitialized(alloc_rec: *const ComptimeAllocation, byte_idx: usize) bool {
        const word_idx = byte_idx >> 6;
        const bit_idx: u6 = @intCast(byte_idx & 63);
        return ((alloc_rec.init_mask[word_idx] >> bit_idx) & 1) != 0;
    }

    /// Sets or clears byte `byte_idx` in `alloc_rec.init_mask`.
    inline fn setByteInitialized(
        alloc_rec: *ComptimeAllocation,
        byte_idx: usize,
        is_init: bool,
    ) void {
        const word_idx = byte_idx >> 6;
        const bit_idx: u6 = @intCast(byte_idx & 63);
        if (is_init) {
            alloc_rec.init_mask[word_idx] |= (@as(u64, 1) << bit_idx);
        } else {
            alloc_rec.init_mask[word_idx] &= ~(@as(u64, 1) << bit_idx);
        }
    }

    /// Marks `[offset .. offset + len)` initialized in `alloc_rec.init_mask`.
    fn markRangeInitialized(alloc_rec: *ComptimeAllocation, offset: usize, len: usize) void {
        var idx = offset;
        while (idx < offset + len) : (idx += 1) {
            setByteInitialized(alloc_rec, idx, true);
        }
    }

    /// Removes any `ProvenanceEntry` in `alloc_rec` overlapping `[offset .. offset + len)`.
    fn clearOverlappingProvenance(
        self: *const MirVm,
        alloc_rec: *ComptimeAllocation,
        offset: u32,
        len: u32,
    ) void {
        const items = alloc_rec.provenance.items;
        if (len == 0 or items.len == 0) return;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        // O(1) fast-path for sequential/monotonic tail writes:
        if (@as(u64, items[items.len - 1].byte_offset) + ptr_width <= @as(u64, offset)) return;

        var low: usize = 0;
        var high: usize = items.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (@as(u64, items[mid].byte_offset) + ptr_width <= @as(u64, offset)) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        const first_overlap = low;
        if (first_overlap >= items.len) return;

        const write_end: u64 = @as(u64, offset) + @as(u64, len);
        var end_low: usize = first_overlap;
        var end_high: usize = items.len;
        while (end_low < end_high) {
            const mid = end_low + (end_high - end_low) / 2;
            if (@as(u64, items[mid].byte_offset) < write_end) {
                end_low = mid + 1;
            } else {
                end_high = mid;
            }
        }
        const after_overlap = end_low;
        if (after_overlap > first_overlap) {
            const remove_count = after_overlap - first_overlap;
            std.mem.copyForwards(
                ProvenanceEntry,
                items[first_overlap .. items.len - remove_count],
                items[after_overlap..],
            );
            alloc_rec.provenance.items.len = items.len - remove_count;
        }
    }

    /// Returns `true` if any `ProvenanceEntry` in `alloc_rec` overlaps `[offset .. offset + len)`.
    fn hasOverlappingProvenance(
        self: *const MirVm,
        alloc_rec: *const ComptimeAllocation,
        offset: u32,
        len: u32,
    ) bool {
        const items = alloc_rec.provenance.items;
        if (len == 0 or items.len == 0) return false;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        if (@as(u64, items[items.len - 1].byte_offset) + ptr_width <= @as(u64, offset)) return false;

        var low: usize = 0;
        var high: usize = items.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (@as(u64, items[mid].byte_offset) + ptr_width <= @as(u64, offset)) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        if (low >= items.len) return false;
        const read_end: u64 = @as(u64, offset) + @as(u64, len);
        return @as(u64, items[low].byte_offset) < read_end;
    }

    /// Inserts `entry` into `alloc_rec.provenance` maintaining sorted `byte_offset` order.
    fn insertProvenanceSorted(
        self: *MirVm,
        alloc_rec: *ComptimeAllocation,
        entry: ProvenanceEntry,
    ) !void {
        const items = alloc_rec.provenance.items;
        // O(1) fast-path for monotonic tail writes (`[&X; 200_000]`):
        if (items.len == 0 or items[items.len - 1].byte_offset < entry.byte_offset) {
            try alloc_rec.provenance.append(self.allocator, entry);
            return;
        }
        var low: usize = 0;
        var high: usize = items.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (items[mid].byte_offset < entry.byte_offset) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        try alloc_rec.provenance.insert(self.allocator, low, entry);
    }

    /// Marks enclosing stack frames non-rewindable when a `.vm_alloc` pointer escapes into an older allocation.
    inline fn noteProvenanceStore(
        self: *MirVm,
        dest_alloc_id: ComptimeAllocId,
        target_alloc_id: ComptimeAllocId,
    ) void {
        if (dest_alloc_id.domain() != .vm_alloc or target_alloc_id.domain() != .vm_alloc) return;
        if (dest_alloc_id.isNullOrNone() or target_alloc_id.isNullOrNone()) return;
        const dest_idx = dest_alloc_id.payloadIndex();
        const target_idx = target_alloc_id.payloadIndex();
        if (dest_idx >= target_idx) return;
        var frame_cursor = self.call_stack.items.len;
        while (frame_cursor > 0) {
            frame_cursor -= 1;
            const frame_ptr = &self.call_stack.items[frame_cursor];
            if (frame_ptr.alloc_cp == 0) continue;
            if (frame_ptr.alloc_cp <= dest_idx) break;
            if (target_idx >= frame_ptr.alloc_cp) {
                frame_ptr.has_escaped_frame_alloc = true;
            }
        }
    }

    /// Looks up an exact `ProvenanceEntry` at `byte_offset` in $O(\log P)$ time.
    fn findExactProvenance(
        alloc_rec: *const ComptimeAllocation,
        byte_offset: u32,
    ) ?ComptimeAllocId {
        const items = alloc_rec.provenance.items;
        var low: usize = 0;
        var high: usize = items.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (items[mid].byte_offset < byte_offset) {
                low = mid + 1;
            } else if (items[mid].byte_offset > byte_offset) {
                high = mid;
            } else {
                return items[mid].alloc_id;
            }
        }
        return null;
    }

    /// Advances `base` by `delta` bytes, trapping with `E0506` on non-addressable handles and `E0504` on `u32` overflow.
    pub fn advanceSymbolicPtr(self: *MirVm, base: SymbolicPtr, delta: u64) VmEvalError!SymbolicPtr {
        if (delta == 0) return base;
        if (base.alloc_id.isNullOrNone() or base.alloc_id.isFnAddr()) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "cannot offset null or function pointer during `comptime` evaluation",
                "invalid base pointer for offset calculation",
                null,
            );
        }
        const next_off = std.math.add(u64, base.byte_offset, delta) catch {
            return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "pointer byte offset overflowed 64-bit bounds during `comptime` evaluation",
                "pointer offset overflow here",
                null,
            );
        };
        if (next_off > std.math.maxInt(u32)) {
            return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "pointer byte offset exceeded 32-bit `SymbolicPtr` range during `comptime` evaluation",
                "pointer offset exceeds `u32` limit here",
                null,
            );
        }
        return .{ .alloc_id = base.alloc_id, .byte_offset = @intCast(next_off) };
    }

    /// Multiplies `elem_index * elem_stride` with overflow checking (`E0504` on `u64` overflow).
    fn mulOffsetChecked(self: *MirVm, elem_index: u128, elem_stride: u64) VmEvalError!u64 {
        if (elem_stride == 0 or elem_index == 0) return 0;
        if (elem_index > std.math.maxInt(u64)) {
            return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "element byte offset overflowed 64-bit bounds during `comptime` evaluation",
                "element index overflow here",
                null,
            );
        }
        return std.math.mul(u64, @intCast(elem_index), elem_stride) catch {
            return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "element byte offset overflowed 64-bit bounds during `comptime` evaluation",
                "element byte offset overflow here",
                null,
            );
        };
    }

    /// Validates temporal liveness, virtual alignment, mutability, and spatial bounds on `ptr`.
    fn validateAccess(
        self: *MirVm,
        ptr: SymbolicPtr,
        access_size: u64,
        req_align_log2: u8,
        is_write: bool,
    ) VmEvalError!usize {
        if (ptr.alloc_id.isNullOrNone()) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "dereference of null or uninitialized pointer during `comptime` evaluation",
                "null pointer dereferenced here",
                null,
            );
        }
        if (ptr.alloc_id.isFnAddr()) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "cannot read or write memory through a function pointer at `comptime`",
                "function pointer dereferenced as data here",
                null,
            );
        }

        const req_align_bytes: u64 = @as(u64, 1) << @intCast(@min(req_align_log2, 30));
        if ((@as(u64, ptr.byte_offset) & (req_align_bytes - 1)) != 0) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "misaligned pointer dereference during `comptime` evaluation",
                "pointer offset violates required type alignment",
                null,
            );
        }

        const end_off = std.math.add(u64, ptr.byte_offset, access_size) catch {
            return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "pointer offset + access size overflowed 64-bit bounds at `comptime`",
                "out-of-bounds memory access here",
                null,
            );
        };

        switch (ptr.alloc_id.domain()) {
            .vm_alloc => {
                const idx = ptr.alloc_id.payloadIndex();
                if (idx == 0 or idx >= self.allocations.items.len) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "invalid `ComptimeAllocId` handle dereferenced during `comptime` evaluation",
                        "invalid allocation handle",
                        null,
                    );
                }
                const alloc_rec = &self.allocations.items[idx];
                if (!alloc_rec.is_live) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "use-after-free of dead stack or deallocated memory at `comptime`",
                        "dangling pointer dereferenced here",
                        null,
                    );
                }
                if (alloc_rec.align_log2 < req_align_log2) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "underlying allocation alignment is weaker than pointer dereference alignment",
                        "under-aligned base allocation dereferenced here",
                        null,
                    );
                }
                if (access_size == 0 and ptr.alloc_id == self.dangling_empty_alloc) {
                    return 0;
                }
                if (is_write and !alloc_rec.is_mutable) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "cannot mutate immutable allocation during `comptime` evaluation",
                        "attempted write to read-only memory",
                        null,
                    );
                }
                if (end_off > alloc_rec.bytes.len) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "spatial out-of-bounds memory access during `comptime` evaluation",
                        "access exceeds allocation byte length",
                        null,
                    );
                }
                return alloc_rec.bytes.len;
            },
            .rodata_blob => {
                if (is_write) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "cannot mutate promoted `.rodata` constant during `comptime` evaluation",
                        "attempted write to `.rodata` constant",
                        null,
                    );
                }
                const blob = self.rodata_pool.getBlob(ptr.alloc_id.payloadIndex()) orelse {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "invalid `.rodata` blob handle dereferenced at `comptime`",
                        "invalid `.rodata` handle",
                        null,
                    );
                };
                if (blob.align_log2 < req_align_log2) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "under-aligned `.rodata` blob dereferenced at `comptime`",
                        "misaligned `.rodata` dereference",
                        null,
                    );
                }
                if (end_off > blob.bytes.len) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "out-of-bounds read on `.rodata` constant at `comptime`",
                        "read exceeds `.rodata` byte length",
                        null,
                    );
                }
                return blob.bytes.len;
            },
            .string_lit => {
                if (is_write) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "cannot mutate immutable string literal bytes at `comptime`",
                        "attempted write to string literal",
                        null,
                    );
                }
                if (req_align_log2 > 0) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "string literal bytes only guarantee 1-byte alignment at `comptime`",
                        "over-aligned dereference of string literal",
                        null,
                    );
                }
                const str_slice = self.interner.get(SymbolId.fromInt(ptr.alloc_id.payloadIndex()));
                const cstr_cap = str_slice.len + 1;
                if (end_off > cstr_cap) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "out-of-bounds byte read on string literal at `comptime`",
                        "read exceeds string literal length",
                        null,
                    );
                }
                return cstr_cap;
            },
            .fn_or_none => unreachable,
        }
    }

    /// Reads `dest_buf.len` scalar bytes from `ptr`, enforcing `init_mask` (`E0505`) and zero provenance overlap (`E0503`).
    pub fn readScalarBytes(
        self: *MirVm,
        ptr: SymbolicPtr,
        req_align_log2: u8,
        dest_buf: []u8,
    ) VmEvalError!void {
        _ = try self.validateAccess(ptr, dest_buf.len, req_align_log2, false);
        if (dest_buf.len == 0) return;

        const start_off: usize = ptr.byte_offset;
        switch (ptr.alloc_id.domain()) {
            .vm_alloc => {
                const alloc_rec = &self.allocations.items[ptr.alloc_id.payloadIndex()];
                for (0..dest_buf.len) |off_i| {
                    if (!isByteInitialized(alloc_rec, start_off + off_i)) {
                        return self.failWithTrap(
                            error.UninitializedRead,
                            .e0505_comptime_uninitialized_read,
                            "read of uninitialized memory byte during `comptime` evaluation",
                            "uninitialized memory read here",
                            null,
                        );
                    }
                }
                if (self.hasOverlappingProvenance(alloc_rec, ptr.byte_offset, @intCast(dest_buf.len))) {
                    if (!self.isStdCoreOrOracleFrame(self.call_stack.items.len -| 1)) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "cannot reinterpret pointer provenance bytes as raw scalar data at `comptime`",
                            "scalar read overlaps pointer provenance here",
                            null,
                        );
                    }
                    @memcpy(dest_buf, alloc_rec.bytes[start_off .. start_off + dest_buf.len]);
                    const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                    const read_start: u64 = ptr.byte_offset;
                    const read_end: u64 = read_start + dest_buf.len;
                    for (alloc_rec.provenance.items) |prov| {
                        const prov_start: u64 = prov.byte_offset;
                        const prov_end: u64 = prov_start + ptr_width;
                        if (prov_start >= read_start and prov_end <= read_end) {
                            const stored_off: u64 = if (ptr_width == 8)
                                std.mem.readInt(u64, alloc_rec.bytes[@intCast(prov_start)..][0..8], .little)
                            else
                                std.mem.readInt(u32, alloc_rec.bytes[@intCast(prov_start)..][0..4], .little);
                            const vaddr = try self.ptrToVirtualAddr(
                                .{ .alloc_id = prov.alloc_id, .byte_offset = @truncate(stored_off) },
                                4,
                            );
                            const rel_off: usize = @intCast(prov_start - read_start);
                            if (ptr_width == 8) {
                                std.mem.writeInt(u64, dest_buf[rel_off..][0..8], vaddr, .little);
                            } else {
                                std.mem.writeInt(u32, dest_buf[rel_off..][0..4], @truncate(vaddr), .little);
                            }
                        }
                    }
                    return;
                }
                @memcpy(dest_buf, alloc_rec.bytes[start_off .. start_off + dest_buf.len]);
            },
            .rodata_blob => {
                const blob = self.rodata_pool.getBlob(ptr.alloc_id.payloadIndex()).?;
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const read_end: u64 = @as(u64, ptr.byte_offset) + dest_buf.len;
                for (blob.relocs) |reloc| {
                    const rel_start: u64 = reloc.byte_offset;
                    const rel_end: u64 = rel_start + ptr_width;
                    if (rel_start < read_end and @as(u64, ptr.byte_offset) < rel_end) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "cannot reinterpret `.rodata` relocation pointer as scalar bytes at `comptime`",
                            "scalar read overlaps `.rodata` pointer relocation",
                            null,
                        );
                    }
                }
                @memcpy(dest_buf, blob.bytes[start_off .. start_off + dest_buf.len]);
            },
            .string_lit => {
                const str_slice = self.interner.get(SymbolId.fromInt(ptr.alloc_id.payloadIndex()));
                const copy_end = @min(start_off + dest_buf.len, str_slice.len);
                if (start_off < copy_end) {
                    @memcpy(dest_buf[0 .. copy_end - start_off], str_slice[start_off..copy_end]);
                }
                if (start_off + dest_buf.len > copy_end) {
                    @memset(dest_buf[copy_end - start_off ..], 0);
                }
            },
            .fn_or_none => unreachable,
        }
    }

    /// Writes `src_bytes` into `ptr`, setting `init_mask` bits and erasing overlapping provenance.
    pub fn writeScalarBytes(
        self: *MirVm,
        ptr: SymbolicPtr,
        req_align_log2: u8,
        src_bytes: []const u8,
    ) VmEvalError!void {
        _ = try self.validateAccess(ptr, src_bytes.len, req_align_log2, true);
        if (src_bytes.len == 0) return;

        const alloc_rec = &self.allocations.items[ptr.alloc_id.payloadIndex()];
        const start_off: usize = ptr.byte_offset;
        @memcpy(alloc_rec.bytes[start_off .. start_off + src_bytes.len], src_bytes);
        markRangeInitialized(alloc_rec, start_off, src_bytes.len);
        self.clearOverlappingProvenance(alloc_rec, ptr.byte_offset, @intCast(src_bytes.len));
    }

    /// Stores `sym_ptr` at `dest_ptr` under `target_layout`, recording exact `ProvenanceEntry`.
    pub fn writePointerAt(
        self: *MirVm,
        dest_ptr: SymbolicPtr,
        req_align_log2: u8,
        sym_ptr: SymbolicPtr,
    ) VmEvalError!void {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        _ = try self.validateAccess(dest_ptr, ptr_width, req_align_log2, true);

        const alloc_rec = &self.allocations.items[dest_ptr.alloc_id.payloadIndex()];
        const start_off: usize = dest_ptr.byte_offset;
        if (ptr_width == 8) {
            std.mem.writeInt(u64, alloc_rec.bytes[start_off..][0..8], sym_ptr.byte_offset, .little);
        } else {
            std.mem.writeInt(u32, alloc_rec.bytes[start_off..][0..4], sym_ptr.byte_offset, .little);
        }
        markRangeInitialized(alloc_rec, start_off, ptr_width);
        self.clearOverlappingProvenance(alloc_rec, dest_ptr.byte_offset, ptr_width);
        self.insertProvenanceSorted(alloc_rec, .{
            .byte_offset = dest_ptr.byte_offset,
            .alloc_id = sym_ptr.alloc_id,
        }) catch return error.OutOfMemory;
        self.noteProvenanceStore(dest_ptr.alloc_id, sym_ptr.alloc_id);
    }

    /// Loads a `SymbolicPtr` from `src_ptr`, requiring `init_mask` all `1`s (`E0505`) and exact provenance (`E0503`).
    pub fn readPointerAt(
        self: *MirVm,
        src_ptr: SymbolicPtr,
        req_align_log2: u8,
    ) VmEvalError!SymbolicPtr {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        _ = try self.validateAccess(src_ptr, ptr_width, req_align_log2, false);

        const start_off: usize = src_ptr.byte_offset;
        switch (src_ptr.alloc_id.domain()) {
            .vm_alloc => {
                const alloc_rec = &self.allocations.items[src_ptr.alloc_id.payloadIndex()];
                for (0..ptr_width) |off_i| {
                    if (!isByteInitialized(alloc_rec, start_off + off_i)) {
                        return self.failWithTrap(
                            error.UninitializedRead,
                            .e0505_comptime_uninitialized_read,
                            "read of uninitialized pointer bytes during `comptime` evaluation",
                            "uninitialized pointer slot read here",
                            null,
                        );
                    }
                }
                const stored_off: u64 = if (ptr_width == 8)
                    std.mem.readInt(u64, alloc_rec.bytes[start_off..][0..8], .little)
                else
                    std.mem.readInt(u32, alloc_rec.bytes[start_off..][0..4], .little);
                const target_alloc = findExactProvenance(alloc_rec, src_ptr.byte_offset) orelse {
                    if (stored_off == 0) return SymbolicPtr.NULL;
                    if (self.isStdCoreOrOracleFrame(self.call_stack.items.len -| 1)) {
                        return self.virtualAddrToPtr(stored_off);
                    }
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "cannot forge pointer from raw integer bytes without provenance at `comptime`",
                        "pointer load lacks valid provenance entry",
                        null,
                    );
                };
                if (stored_off > std.math.maxInt(u32)) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "loaded pointer offset exceeds 32-bit `SymbolicPtr` range",
                        "pointer offset out of range",
                        null,
                    );
                }
                return .{ .alloc_id = target_alloc, .byte_offset = @intCast(stored_off) };
            },
            .rodata_blob => {
                const blob = self.rodata_pool.getBlob(src_ptr.alloc_id.payloadIndex()).?;
                var stored_off: u64 = if (ptr_width == 8)
                    std.mem.readInt(u64, blob.bytes[start_off..][0..8], .little)
                else
                    std.mem.readInt(u32, blob.bytes[start_off..][0..4], .little);
                var matched_alloc: ?ComptimeAllocId = null;
                for (blob.relocs) |reloc| {
                    if (reloc.byte_offset == src_ptr.byte_offset) {
                        var resolved_target = reloc.target_alloc;
                        if (resolved_target.isFnAddr()) {
                            const rodata_fn_idx = resolved_target.payloadIndex();
                            if (rodata_fn_idx < self.rodata_pool.fn_targets.items.len) {
                                const fn_tgt = self.rodata_pool.fn_targets.items[rodata_fn_idx];
                                const vm_fn_idx = (try self.tryResolveOrLoadCallable(fn_tgt.def_id, fn_tgt.sym_idx)) orelse
                                    (ALLOC_PAYLOAD_MASK - 1);
                                resolved_target = ComptimeAllocId.fromFnIndex(vm_fn_idx);
                            }
                        }
                        matched_alloc = resolved_target;
                        if (reloc.target_byte_offset != 0) {
                            stored_off = reloc.target_byte_offset;
                        }
                        break;
                    }
                }
                const target_alloc = matched_alloc orelse {
                    if (stored_off == 0 and self.isStdCoreOrOracleFrame(self.call_stack.items.len -| 1)) {
                        return SymbolicPtr.NULL;
                    }
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "cannot forge pointer from `.rodata` integer bytes without relocation",
                        "missing `.rodata` pointer relocation",
                        null,
                    );
                };
                if (stored_off > std.math.maxInt(u32)) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "loaded `.rodata` pointer offset exceeds 32-bit `SymbolicPtr` range",
                        "pointer offset out of range",
                        null,
                    );
                }
                return .{ .alloc_id = target_alloc, .byte_offset = @intCast(stored_off) };
            },
            .string_lit => {
                return self.failWithTrap(
                    error.ForbiddenOperation,
                    .e0503_forbidden_comptime_operation,
                    "cannot load pointer from raw string literal bytes at `comptime`",
                    "string literal has no pointer provenance",
                    null,
                );
            },
            .fn_or_none => unreachable,
        }
    }

    /// Copies `byte_len` bytes, `init_mask` bits (preserving uninitialized padding), and interior
    /// `ProvenanceEntry` records from `src_ptr` into `dst_ptr`.
    pub fn copyMemoryRange(
        self: *MirVm,
        dst_ptr: SymbolicPtr,
        src_ptr: SymbolicPtr,
        byte_len: u64,
        req_align_log2: u8,
    ) VmEvalError!void {
        _ = try self.validateAccess(dst_ptr, byte_len, req_align_log2, true);
        _ = try self.validateAccess(src_ptr, byte_len, req_align_log2, false);
        if (byte_len == 0) return;

        const len_usize: usize = @intCast(byte_len);
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;

        // Snapshot source bytes, per-byte init status, and interior provenance first (stack-buffered <= 64B):
        var stack_bytes: [64]u8 = undefined;
        var stack_init: [64]bool = undefined;
        var heap_bytes: ?[]u8 = null;
        defer if (heap_bytes) |buf| self.allocator.free(buf);
        var heap_init: ?[]bool = null;
        defer if (heap_init) |buf| self.allocator.free(buf);

        const tmp_bytes: []u8 = if (len_usize <= stack_bytes.len)
            stack_bytes[0..len_usize]
        else blk: {
            const allocated = self.allocator.alloc(u8, len_usize) catch return error.OutOfMemory;
            heap_bytes = allocated;
            break :blk allocated;
        };
        const tmp_init: []bool = if (len_usize <= stack_init.len)
            stack_init[0..len_usize]
        else blk: {
            const allocated = self.allocator.alloc(bool, len_usize) catch return error.OutOfMemory;
            heap_init = allocated;
            break :blk allocated;
        };
        var stack_prov: [8]ProvenanceEntry = undefined;
        var stack_prov_len: usize = 0;
        var tmp_prov: std.ArrayListUnmanaged(ProvenanceEntry) = .empty;
        defer tmp_prov.deinit(self.allocator);

        const src_start: usize = src_ptr.byte_offset;
        switch (src_ptr.alloc_id.domain()) {
            .vm_alloc => {
                const src_rec = &self.allocations.items[src_ptr.alloc_id.payloadIndex()];
                @memcpy(tmp_bytes, src_rec.bytes[src_start .. src_start + len_usize]);
                for (0..len_usize) |i| {
                    tmp_init[i] = isByteInitialized(src_rec, src_start + i);
                }
                const copy_end: u64 = @as(u64, src_ptr.byte_offset) + byte_len;
                const prov_items = src_rec.provenance.items;
                var low: usize = 0;
                var high: usize = prov_items.len;
                while (low < high) {
                    const mid = low + (high - low) / 2;
                    if (@as(u64, prov_items[mid].byte_offset) + ptr_width <= @as(u64, src_ptr.byte_offset)) {
                        low = mid + 1;
                    } else {
                        high = mid;
                    }
                }
                var prov_idx = low;
                while (prov_idx < prov_items.len) : (prov_idx += 1) {
                    const entry = prov_items[prov_idx];
                    const e_start: u64 = entry.byte_offset;
                    if (e_start >= copy_end) break;
                    const e_end: u64 = e_start + ptr_width;
                    if (e_start >= src_ptr.byte_offset and e_end <= copy_end) {
                        const rel_item = ProvenanceEntry{
                            .byte_offset = entry.byte_offset - src_ptr.byte_offset,
                            .alloc_id = entry.alloc_id,
                        };
                        if (tmp_prov.items.len == 0 and stack_prov_len < stack_prov.len) {
                            stack_prov[stack_prov_len] = rel_item;
                            stack_prov_len += 1;
                        } else {
                            if (tmp_prov.items.len == 0 and stack_prov_len > 0) {
                                tmp_prov.appendSlice(self.allocator, stack_prov[0..stack_prov_len]) catch
                                    return error.OutOfMemory;
                            }
                            tmp_prov.append(self.allocator, rel_item) catch return error.OutOfMemory;
                        }
                    } else if (e_start < copy_end and @as(u64, src_ptr.byte_offset) < e_end) {
                        // Tearing a pointer across copy boundaries destroys provenance -> trap `E0503`:
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "partial byte copy tore a pointer's provenance at `comptime`",
                            "partial pointer copy here",
                            null,
                        );
                    }
                }
            },
            .rodata_blob => {
                const blob = self.rodata_pool.getBlob(src_ptr.alloc_id.payloadIndex()).?;
                @memcpy(tmp_bytes, blob.bytes[src_start .. src_start + len_usize]);
                @memset(tmp_init, true);
                const copy_end: u64 = @as(u64, src_ptr.byte_offset) + byte_len;
                for (blob.relocs) |reloc| {
                    const r_start: u64 = reloc.byte_offset;
                    const r_end: u64 = r_start + ptr_width;
                    if (r_start >= src_ptr.byte_offset and r_end <= copy_end) {
                        tmp_prov.append(self.allocator, .{
                            .byte_offset = reloc.byte_offset - src_ptr.byte_offset,
                            .alloc_id = reloc.target_alloc,
                        }) catch return error.OutOfMemory;
                    } else if (r_start < copy_end and @as(u64, src_ptr.byte_offset) < r_end) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "partial byte copy tore a `.rodata` pointer relocation at `comptime`",
                            "partial `.rodata` pointer copy here",
                            null,
                        );
                    }
                }
            },
            .string_lit => {
                const str_slice = self.interner.get(SymbolId.fromInt(src_ptr.alloc_id.payloadIndex()));
                const copy_end = @min(src_start + len_usize, str_slice.len);
                if (src_start < copy_end) {
                    @memcpy(tmp_bytes[0 .. copy_end - src_start], str_slice[src_start..copy_end]);
                }
                if (src_start + len_usize > copy_end) {
                    @memset(tmp_bytes[copy_end - src_start ..], 0);
                }
                @memset(tmp_init, true);
            },
            .fn_or_none => unreachable,
        }

        const dst_rec = &self.allocations.items[dst_ptr.alloc_id.payloadIndex()];
        const dst_start: usize = dst_ptr.byte_offset;
        @memcpy(dst_rec.bytes[dst_start .. dst_start + len_usize], tmp_bytes);
        for (0..len_usize) |i| {
            setByteInitialized(dst_rec, dst_start + i, tmp_init[i]);
        }
        self.clearOverlappingProvenance(dst_rec, dst_ptr.byte_offset, @intCast(byte_len));
        const active_prov = if (tmp_prov.items.len > 0) tmp_prov.items else stack_prov[0..stack_prov_len];
        for (active_prov) |rel_entry| {
            const shifted_ptr = try self.advanceSymbolicPtr(dst_ptr, rel_entry.byte_offset);
            self.insertProvenanceSorted(dst_rec, .{
                .byte_offset = shifted_ptr.byte_offset,
                .alloc_id = rel_entry.alloc_id,
            }) catch return error.OutOfMemory;
            self.noteProvenanceStore(dst_ptr.alloc_id, rel_entry.alloc_id);
        }
    }

    // ------- `RegSlot` <-> Memory Load / Store Marshalling --------

    /// Allocates an immutable `by_value_snapshot` `ComptimeAllocation` for `ty`.
    fn allocSnapshotForType(self: *MirVm, ty: TypeId, is_zero_init: bool) VmEvalError!SymbolicPtr {
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            ty,
            self.options.target_layout,
        );
        const unwrapped = self.pool.unwrapUnderlyingType(ty);
        const ty_node = self.pool.getNode(unwrapped);
        const soa_cap: u32 = if (ty_node.tag == .soa_array_ty)
            (ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG)
        else
            0;
        const alloc_id = try self.allocMemory(
            lay.byte_size,
            lay.align_log2,
            true, // Mutable during construction, sealed to `false` once populated.
            false,
            is_zero_init,
            soa_cap,
            self.active_inst_span,
        );
        return .{ .alloc_id = alloc_id, .byte_offset = 0 };
    }

    /// Seals a temporary `by_value_snapshot` allocation so subsequent SSA consumers treat it as immutable.
    inline fn sealSnapshot(self: *MirVm, snap_ptr: SymbolicPtr) void {
        if (snap_ptr.alloc_id.domain() == .vm_alloc) {
            const idx = snap_ptr.alloc_id.payloadIndex();
            if (idx > 0 and idx < self.allocations.items.len) {
                self.allocations.items[idx].is_mutable = false;
            }
        }
    }

    /// Transposes an AoS struct `elem_slot` into element `elem_index` across all columns of `#soa [S; cap]`.
    fn storeSoaArrayElementFromSlot(
        self: *MirVm,
        soa_base: SymbolicPtr,
        elem_struct_ty: TypeId,
        elem_capacity: u32,
        elem_index: usize,
        elem_slot: RegSlot,
    ) VmEvalError!void {
        const src_align_override = isPackedStructType(self.pool, self.sym_table, elem_struct_ty);
        var field_ord: u32 = 0;
        while (computeCompositeFieldOffsetAndType(
            self.pool,
            self.sym_table,
            elem_struct_ty,
            field_ord,
            self.options.target_layout,
        )) |src_field| : (field_ord += 1) {
            const dst_col = computeSoaColumnOffsetAndType(
                self.pool,
                self.sym_table,
                elem_struct_ty,
                field_ord,
                elem_capacity,
                self.options.target_layout,
            ) orelse break;
            const field_lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                dst_col.field_ty,
                self.options.target_layout,
            );
            const src_field_ptr = try self.advanceSymbolicPtr(elem_slot.sym_ptr, src_field.byte_offset);
            const col_base_ptr = try self.advanceSymbolicPtr(soa_base, dst_col.column_byte_offset);
            const elem_delta = try self.mulOffsetChecked(elem_index, field_lay.byte_size);
            const dst_field_ptr = try self.advanceSymbolicPtr(col_base_ptr, elem_delta);
            try self.copyMemoryRange(
                dst_field_ptr,
                src_field_ptr,
                field_lay.byte_size,
                if (src_align_override) 0 else field_lay.align_log2,
            );
        }
    }

    /// Reads an arbitrary `u128` / `i128` integer value from `slot` (`inline_scalar` or snapshot).
    pub fn readIntBitsFromSlot(self: *MirVm, slot: RegSlot, raw_ty: TypeId) VmEvalError!u128 {
        const info = resolveIntInfo(self.pool, raw_ty, self.options.target_layout) orelse return 0;
        const repr = classifyValueRepr(self.pool, self.sym_table, raw_ty, self.options.target_layout);
        if (repr == .inline_scalar and info.bits <= 64) {
            return maskToBitsU128(slot.scalar_u64, info.bits);
        }
        const byte_len: usize = @intCast(@min((@as(u32, info.bits) + 7) / 8, 16));
        var buf: [16]u8 = @splat(0);
        try self.readScalarBytes(slot.sym_ptr, 0, buf[0..byte_len]);
        return maskToBitsU128(std.mem.readInt(u128, &buf, .little), info.bits);
    }

    /// Materializes a `RegSlot` for an integer of `raw_ty` from `val_u128`.
    pub fn makeIntSlot(self: *MirVm, raw_ty: TypeId, val_u128: u128) VmEvalError!RegSlot {
        const info = resolveIntInfo(self.pool, raw_ty, self.options.target_layout) orelse
            return .{ .scalar_u64 = 0 };
        const masked = maskToBitsU128(val_u128, info.bits);
        const repr = classifyValueRepr(self.pool, self.sym_table, raw_ty, self.options.target_layout);
        if (repr == .inline_scalar and info.bits <= 64) {
            if (info.is_signed) {
                const signed_v: i64 = @truncate(signExtendToI128(masked, info.bits));
                return .{ .scalar_i64 = signed_v };
            }
            return .{ .scalar_u64 = @truncate(masked) };
        }
        const snap = try self.allocSnapshotForType(raw_ty, true);
        var buf: [16]u8 = undefined;
        std.mem.writeInt(u128, &buf, masked, .little);
        const byte_len: usize = @intCast(@min((@as(u32, info.bits) + 7) / 8, 16));
        try self.writeScalarBytes(snap, 0, buf[0..byte_len]);
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Loads a typed `RegSlot` from `place_ptr`.
    pub fn loadTypedSlotFromMemory(
        self: *MirVm,
        place_ptr: SymbolicPtr,
        raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        return self.loadTypedSlotFromMemoryAligned(place_ptr, raw_ty, false);
    }

    /// Loads a typed `RegSlot` from `place_ptr`, allowing 1-byte alignment when `is_unaligned` (`@packed`).
    pub fn loadTypedSlotFromMemoryAligned(
        self: *MirVm,
        place_ptr: SymbolicPtr,
        raw_ty: TypeId,
        is_unaligned: bool,
    ) VmEvalError!RegSlot {
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            ty,
            self.options.target_layout,
        );
        const eff_align_log2: u8 = if (is_unaligned) 0 else lay.align_log2;
        const repr = classifyValueRepr(self.pool, self.sym_table, ty, self.options.target_layout);

        switch (repr) {
            .inline_scalar => {
                if (lay.byte_size == 0) return .{ .scalar_u64 = 0 };
                var buf: [8]u8 = @splat(0);
                const byte_len: usize = @intCast(lay.byte_size);
                try self.readScalarBytes(place_ptr, eff_align_log2, buf[0..byte_len]);
                if (ty == .f64_ty or ty == .untyped_float_ty) {
                    const bits = std.mem.readInt(u64, &buf, .little);
                    return .{ .scalar_f64 = canonicalizeF64(@bitCast(bits)) };
                }
                if (ty == .f32_ty) {
                    const bits = std.mem.readInt(u32, buf[0..4], .little);
                    return packF32Slot(@bitCast(bits));
                }
                if (ty == .bool_ty) {
                    return .{ .scalar_u64 = if (buf[0] != 0) 1 else 0 };
                }
                const raw_u64 = std.mem.readInt(u64, &buf, .little);
                if (resolveIntInfo(self.pool, ty, self.options.target_layout)) |info| {
                    if (info.is_signed) {
                        const sext: i64 = @truncate(signExtendToI128(raw_u64, info.bits));
                        return .{ .scalar_i64 = sext };
                    }
                    return .{ .scalar_u64 = @truncate(maskToBitsU128(raw_u64, info.bits)) };
                }
                return .{ .scalar_u64 = raw_u64 };
            },
            .inline_ptr => {
                return .{ .sym_ptr = try self.readPointerAt(place_ptr, eff_align_log2) };
            },
            .by_value_snapshot => {
                // For `i128` / `u128`, validate all 16 bytes are initialized scalar bytes (`E0505`/`E0503`):
                if (ty == .i128_ty or ty == .u128_ty) {
                    var i128_buf: [16]u8 = undefined;
                    try self.readScalarBytes(place_ptr, eff_align_log2, &i128_buf);
                    const snap = try self.allocSnapshotForType(ty, false);
                    try self.writeScalarBytes(snap, 0, &i128_buf);
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                const snap = try self.allocSnapshotForType(ty, false);
                try self.copyMemoryRange(snap, place_ptr, lay.byte_size, eff_align_log2);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
        }
    }

    /// Stores a typed `RegSlot` into `place_ptr`.
    pub fn storeTypedSlotToMemory(
        self: *MirVm,
        place_ptr: SymbolicPtr,
        raw_ty: TypeId,
        slot: RegSlot,
    ) VmEvalError!void {
        return self.storeTypedSlotToMemoryAligned(place_ptr, raw_ty, slot, false);
    }

    /// Stores a typed `RegSlot` into `place_ptr`, allowing 1-byte alignment when `is_unaligned` (`@packed`).
    pub fn storeTypedSlotToMemoryAligned(
        self: *MirVm,
        place_ptr: SymbolicPtr,
        raw_ty: TypeId,
        slot: RegSlot,
        is_unaligned: bool,
    ) VmEvalError!void {
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            ty,
            self.options.target_layout,
        );
        const eff_align_log2: u8 = if (is_unaligned) 0 else lay.align_log2;
        const repr = classifyValueRepr(self.pool, self.sym_table, ty, self.options.target_layout);

        switch (repr) {
            .inline_scalar => {
                if (lay.byte_size == 0) return;
                var buf: [8]u8 = @splat(0);
                if (ty == .f64_ty or ty == .untyped_float_ty) {
                    std.mem.writeInt(u64, &buf, @bitCast(canonicalizeF64(slot.scalar_f64)), .little);
                } else if (ty == .f32_ty) {
                    std.mem.writeInt(u32, buf[0..4], @bitCast(unpackF32Slot(slot)), .little);
                } else if (ty == .bool_ty) {
                    buf[0] = if ((slot.scalar_u64 & 1) != 0) 1 else 0;
                } else {
                    std.mem.writeInt(u64, &buf, slot.scalar_u64, .little);
                }
                const byte_len: usize = @intCast(lay.byte_size);
                try self.writeScalarBytes(place_ptr, eff_align_log2, buf[0..byte_len]);
            },
            .inline_ptr => {
                try self.writePointerAt(place_ptr, eff_align_log2, slot.sym_ptr);
            },
            .by_value_snapshot => {
                try self.copyMemoryRange(place_ptr, slot.sym_ptr, lay.byte_size, eff_align_log2);
            },
        }
    }

    /// Constructs a wide fat-pointer `(data_ptr, len)` snapshot for `str`, `[T]`, or `#soa [T]`.
    pub fn makeFatSliceSlot(
        self: *MirVm,
        slice_ty: TypeId,
        data_ptr: SymbolicPtr,
        elem_len: u64,
    ) VmEvalError!RegSlot {
        if (self.pool.isSoaSliceOrRefType(slice_ty)) {
            return self.makeSoaSliceSlot(slice_ty, data_ptr, elem_len, elem_len, 0);
        }
        const snap = try self.allocSnapshotForType(slice_ty, false);
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const effective_ptr = if (elem_len == 0 and data_ptr.alloc_id.isNullOrNone())
            SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
        else
            data_ptr;
        try self.writePointerAt(snap, self.options.target_layout.ptr_align_log2, effective_ptr);
        const len_ptr = SymbolicPtr{ .alloc_id = snap.alloc_id, .byte_offset = ptr_width };
        if (ptr_width == 8) {
            var buf: [8]u8 = undefined;
            std.mem.writeInt(u64, &buf, elem_len, .little);
            try self.writeScalarBytes(len_ptr, 3, &buf);
        } else {
            var buf: [4]u8 = undefined;
            std.mem.writeInt(u32, &buf, @truncate(elem_len), .little);
            try self.writeScalarBytes(len_ptr, 2, &buf);
        }
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Constructs a 4-word `(data_ptr, len, stride, elem_off)` snapshot for `#soa [T]` / `&#soa [T]`.
    pub fn makeSoaSliceSlot(
        self: *MirVm,
        slice_ty: TypeId,
        data_ptr: SymbolicPtr,
        elem_len: u64,
        stride: u64,
        elem_off: u64,
    ) VmEvalError!RegSlot {
        const snap = try self.allocSnapshotForType(slice_ty, false);
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const effective_ptr = if (elem_len == 0 and data_ptr.alloc_id.isNullOrNone())
            SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
        else
            data_ptr;
        try self.writePointerAt(snap, self.options.target_layout.ptr_align_log2, effective_ptr);
        try self.writeUsizeAt(SymbolicPtr{ .alloc_id = snap.alloc_id, .byte_offset = ptr_width }, elem_len);
        try self.writeUsizeAt(SymbolicPtr{ .alloc_id = snap.alloc_id, .byte_offset = ptr_width * 2 }, stride);
        try self.writeUsizeAt(SymbolicPtr{ .alloc_id = snap.alloc_id, .byte_offset = ptr_width * 3 }, elem_off);
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Reads `(data_ptr, elem_len, stride, elem_off)` out of a `#soa [T]` snapshot or memory location.
    pub fn readSoaSliceParts(
        self: *MirVm,
        slice_base_ptr: SymbolicPtr,
    ) VmEvalError!struct { data_ptr: SymbolicPtr, elem_len: u64, stride: u64, elem_off: u64 } {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        const data_ptr = try self.readPointerAt(slice_base_ptr, ptr_align);
        const elem_len = try self.readUsizeAt(try self.advanceSymbolicPtr(slice_base_ptr, ptr_width));
        const stride = try self.readUsizeAt(try self.advanceSymbolicPtr(slice_base_ptr, ptr_width * 2));
        const elem_off = try self.readUsizeAt(try self.advanceSymbolicPtr(slice_base_ptr, ptr_width * 3));
        return .{
            .data_ptr = data_ptr,
            .elem_len = elem_len,
            .stride = stride,
            .elem_off = elem_off,
        };
    }

    /// Reads the active variant ordinal (`0 .. V - 1`) of `raw_sum_ty` at `base_ptr`.
    pub fn readSumDiscriminantAt(
        self: *MirVm,
        base_ptr: SymbolicPtr,
        raw_sum_ty: TypeId,
    ) VmEvalError!u32 {
        const sum_ty = self.pool.unwrapUnderlyingType(raw_sum_ty);
        const sum_lay = type_system.computeSumMemoryLayout(
            self.pool,
            self.sym_table,
            sum_ty,
            self.options.target_layout,
        );
        switch (sum_lay.repr) {
            .transparent_ok => return 0,
            .niche_single => {
                const zst_ord: u32 = sum_lay.zst_discriminant;
                const pay_ord: u32 = sum_lay.payload_discriminant;
                const niche_ptr = try self.advanceSymbolicPtr(base_ptr, sum_lay.niche.byte_offset);
                if (sum_lay.niche.kind == .zero_ptr) {
                    const loaded_ptr = try self.readPointerAt(
                        niche_ptr,
                        self.options.target_layout.ptr_align_log2,
                    );
                    return if (loaded_ptr.alloc_id == .null_ptr) zst_ord else pay_ord;
                }
                var scalar_buf: [8]u8 = @splat(0);
                const s_len: usize = sum_lay.niche.scalar_bytes;
                try self.readScalarBytes(niche_ptr, 0, scalar_buf[0..s_len]);
                const raw_val = std.mem.readInt(u64, &scalar_buf, .little);
                return if (raw_val == sum_lay.niche.invalid_first) zst_ord else pay_ord;
            },
            .explicit_tag => {
                if (sum_lay.tag_bytes == 0) return 0;
                if (self.pool.getEnumBackingIntType(sum_ty)) |backing_int_ty| {
                    var tag_buf16: [16]u8 = @splat(0);
                    const tag_len: usize = @min(@as(usize, sum_lay.tag_bytes), 16);
                    try self.readScalarBytes(base_ptr, 0, tag_buf16[0..tag_len]);
                    const raw_u128 = std.mem.readInt(u128, &tag_buf16, .little);
                    const back_info = resolveIntInfo(self.pool, backing_int_ty, self.options.target_layout);
                    const disc_i128: i128 = if (back_info != null and back_info.?.is_signed)
                        signExtendToI128(raw_u128, back_info.?.bits)
                    else
                        @bitCast(maskToBitsU128(raw_u128, if (back_info) |bi| bi.bits else 128));
                    const enum_node = self.pool.getNode(sum_ty);
                    const enum_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(enum_node.rhs)).*;
                    if (!enum_sym.target_scope.isNone()) {
                        var ord: u32 = 0;
                        for (self.sym_table.getScopeMembers(enum_sym.target_scope)) |mem_idx| {
                            if (self.sym_table.getSymbol(mem_idx).kind != .enum_variant_sym) continue;
                            const cand_disc = self.pool.getEnumVariantDiscriminant(sum_ty, ord) orelse @as(i128, ord);
                            if (cand_disc == disc_i128) return ord;
                            ord += 1;
                        }
                    }
                    return @truncate(@as(u128, @bitCast(disc_i128)));
                }
                var tag_buf: [4]u8 = @splat(0);
                try self.readScalarBytes(base_ptr, 0, tag_buf[0..sum_lay.tag_bytes]);
                return std.mem.readInt(u32, &tag_buf, .little);
            },
        }
    }

    /// Writes the active variant ordinal (`tag_ord`) of `raw_sum_ty` into `base_ptr`.
    pub fn writeSumDiscriminantAt(
        self: *MirVm,
        base_ptr: SymbolicPtr,
        raw_sum_ty: TypeId,
        tag_ord: u32,
    ) VmEvalError!void {
        const sum_ty = self.pool.unwrapUnderlyingType(raw_sum_ty);
        const sum_lay = type_system.computeSumMemoryLayout(
            self.pool,
            self.sym_table,
            sum_ty,
            self.options.target_layout,
        );
        switch (sum_lay.repr) {
            .transparent_ok => {},
            .niche_single => {
                if (tag_ord != sum_lay.zst_discriminant) return;
                const niche_ptr = try self.advanceSymbolicPtr(base_ptr, sum_lay.niche.byte_offset);
                if (sum_lay.niche.kind == .zero_ptr) {
                    try self.writePointerAt(
                        niche_ptr,
                        self.options.target_layout.ptr_align_log2,
                        SymbolicPtr.NULL,
                    );
                } else {
                    var niche_buf: [8]u8 = undefined;
                    std.mem.writeInt(u64, &niche_buf, sum_lay.niche.invalid_first, .little);
                    try self.writeScalarBytes(niche_ptr, 0, niche_buf[0..sum_lay.niche.scalar_bytes]);
                }
            },
            .explicit_tag => {
                if (sum_lay.tag_bytes > 0) {
                    if (self.pool.getEnumBackingIntType(sum_ty) != null) {
                        const disc_i128 = self.pool.getEnumVariantDiscriminant(sum_ty, tag_ord) orelse
                            @as(i128, tag_ord);
                        var tag_buf16: [16]u8 = undefined;
                        std.mem.writeInt(i128, &tag_buf16, disc_i128, .little);
                        const tag_len: usize = @min(@as(usize, sum_lay.tag_bytes), 16);
                        try self.writeScalarBytes(base_ptr, 0, tag_buf16[0..tag_len]);
                    } else {
                        var tag_buf: [4]u8 = undefined;
                        std.mem.writeInt(u32, &tag_buf, tag_ord, .little);
                        try self.writeScalarBytes(base_ptr, 0, tag_buf[0..sum_lay.tag_bytes]);
                    }
                }
            },
        }
    }

    /// Reads `(data_ptr, elem_len)` out of a `str`, `[T]`, or `#soa [T]` snapshot or memory location.
    pub fn readFatSliceParts(
        self: *MirVm,
        slice_base_ptr: SymbolicPtr,
    ) VmEvalError!struct { data_ptr: SymbolicPtr, elem_len: u64 } {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        const data_ptr = try self.readPointerAt(slice_base_ptr, ptr_align);
        const len_ptr = try self.advanceSymbolicPtr(slice_base_ptr, ptr_width);
        if (ptr_width == 8) {
            var buf: [8]u8 = undefined;
            try self.readScalarBytes(len_ptr, 3, &buf);
            return .{ .data_ptr = data_ptr, .elem_len = std.mem.readInt(u64, &buf, .little) };
        }
        var buf4: [4]u8 = undefined;
        try self.readScalarBytes(len_ptr, 2, &buf4);
        return .{ .data_ptr = data_ptr, .elem_len = std.mem.readInt(u32, &buf4, .little) };
    }

    // -------- Pure-Call Memoization & Stack Escape Checks ---------

    /// Verifies that a returned `RegSlot` does not carry a dangling or stack-local `ComptimeAllocId` (`E0506`).
    fn verifyNoEscapingStackPointers(
        self: *MirVm,
        raw_ty: TypeId,
        repr: VmValueRepr,
        slot: RegSlot,
    ) VmEvalError!void {
        _ = raw_ty;
        switch (repr) {
            .inline_scalar => return,
            .inline_ptr => {
                try self.checkPointerTargetNonStack(slot.sym_ptr.alloc_id);
            },
            .by_value_snapshot => {
                if (slot.sym_ptr.alloc_id.domain() == .vm_alloc) {
                    const idx = slot.sym_ptr.alloc_id.payloadIndex();
                    if (idx > 0 and idx < self.allocations.items.len) {
                        var visited: std.AutoHashMapUnmanaged(u32, void) = .empty;
                        defer visited.deinit(self.allocator);
                        try self.verifySnapshotProvenanceNonStack(idx, &visited);
                    }
                }
            },
        }
    }

    /// Recursively inspects embedded `ProvenanceEntry` handles inside snapshot `vm_idx` for stack escapes (`E0506`).
    fn verifySnapshotProvenanceNonStack(
        self: *MirVm,
        vm_idx: u32,
        visited: *std.AutoHashMapUnmanaged(u32, void),
    ) VmEvalError!void {
        if (visited.contains(vm_idx)) return;
        visited.put(self.allocator, vm_idx, {}) catch return error.OutOfMemory;
        const alloc_rec = &self.allocations.items[vm_idx];
        for (alloc_rec.provenance.items) |entry| {
            try self.checkPointerTargetNonStack(entry.alloc_id);
            if (entry.alloc_id.domain() == .vm_alloc) {
                const sub_idx = entry.alloc_id.payloadIndex();
                if (sub_idx > 0 and sub_idx < self.allocations.items.len) {
                    try self.verifySnapshotProvenanceNonStack(sub_idx, visited);
                }
            }
        }
    }

    /// Traps with `E0506` if `alloc_id` points to a dead or stack-frame `MirVm` allocation.
    fn checkPointerTargetNonStack(self: *MirVm, alloc_id: ComptimeAllocId) VmEvalError!void {
        if (alloc_id.domain() != .vm_alloc) return;
        const idx = alloc_id.payloadIndex();
        if (idx == 0) return;
        if (idx >= self.allocations.items.len) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "invalid pointer allocation handle escaped `comptime` evaluation",
                "invalid escaping pointer",
                null,
            );
        }
        const rec = &self.allocations.items[idx];
        if (!rec.is_live or rec.is_stack_frame) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "dangling pointer to local stack variable cannot escape `comptime` evaluation",
                "dangling stack pointer escaped here",
                null,
            );
        }
    }

    /// Records a transitive `CompilerDb` `QueryKey` observed during `MirVm` execution.
    fn recordObservedQueryDep(self: *MirVm, key: query_db.QueryKey) VmEvalError!void {
        if (self.options.compiler_db == null or self.options.is_oracle_runtime_mode) return;
        const items = self.observed_query_deps.items;
        const tail_start = items.len -| 8;
        for (items[tail_start..]) |recent_key| {
            if (std.meta.eql(recent_key, key)) return;
        }
        self.observed_query_deps.append(self.allocator, key) catch return error.OutOfMemory;
    }

    /// Maps a `CompilerDb` `QueryError` into the corresponding `VmEvalError`.
    fn mapDbQueryError(self: *MirVm, err: query_db.QueryError) VmEvalError {
        return switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            error.Canceled => error.Canceled,
            error.DependencyCycle => self.failWithTrap(
                error.EvaluationCycle,
                .e0509_comptime_evaluation_cycle,
                "cyclic compile-time evaluation detected",
                "cycle re-entered here",
                null,
            ),
            error.MissingSourceInput, error.InvalidDefId => error.UnresolvedCallee,
            error.MonomorphDepthExceeded => error.ResourceLimitExceeded,
        };
    }

    /// Returns `true` if `alloc_id` can be safely hashed and retained across `MirVm` sessions.
    fn isMemoSafePtrTarget(self: *const MirVm, alloc_id: ComptimeAllocId, depth: u32) bool {
        if (depth > 32) return false;
        if (alloc_id == .null_ptr) return true;
        return switch (alloc_id.domain()) {
            .vm_alloc, .fn_or_none => false,
            .string_lit => true,
            .rodata_blob => blk: {
                const blob = self.rodata_pool.getBlob(alloc_id.payloadIndex()) orelse break :blk false;
                for (blob.relocs) |reloc| {
                    if (!self.isMemoSafePtrTarget(reloc.target_alloc, depth + 1)) break :blk false;
                }
                break :blk true;
            },
        };
    }

    /// Hashes the canonical cross-session content and relocations of `alloc_id` into `hasher`.
    fn hashMemoPtrTarget(
        self: *const MirVm,
        hasher: *std.hash.Wyhash,
        alloc_id: ComptimeAllocId,
        depth: u32,
    ) void {
        if (alloc_id == .null_ptr or depth > 32) {
            hasher.update(&[1]u8{0});
            return;
        }
        var buf8: [8]u8 = undefined;
        switch (alloc_id.domain()) {
            .rodata_blob => {
                hasher.update(&[1]u8{1});
                if (self.rodata_pool.getBlob(alloc_id.payloadIndex())) |blob| {
                    hasher.update(&[1]u8{blob.align_log2});
                    std.mem.writeInt(u64, &buf8, blob.bytes.len, .little);
                    hasher.update(&buf8);
                    hasher.update(blob.bytes);
                    std.mem.writeInt(u64, &buf8, blob.relocs.len, .little);
                    hasher.update(&buf8);
                    for (blob.relocs) |reloc| {
                        std.mem.writeInt(u32, buf8[0..4], reloc.byte_offset, .little);
                        hasher.update(buf8[0..4]);
                        self.hashMemoPtrTarget(hasher, reloc.target_alloc, depth + 1);
                    }
                }
            },
            .string_lit => {
                hasher.update(&[1]u8{2});
                const str_bytes = self.interner.get(SymbolId.fromInt(alloc_id.payloadIndex()));
                std.mem.writeInt(u64, &buf8, str_bytes.len, .little);
                hasher.update(&buf8);
                hasher.update(str_bytes);
            },
            .vm_alloc, .fn_or_none => {
                hasher.update(&[1]u8{3});
                std.mem.writeInt(u32, buf8[0..4], alloc_id.asInt(), .little);
                hasher.update(buf8[0..4]);
            },
        }
    }

    /// Resolves the owning `DefId` of `body` (`body.def_id` or its `SymbolRecord.owner_def_id`).
    fn resolveBodyOwnerDef(self: *const MirVm, body: *const MirBody) DefId {
        if (!body.def_id.isNone()) return body.def_id;
        if (!body.symbol_index.isNone() and body.symbol_index.asInt() < self.sym_table.symbols.items.len) {
            const sym = self.sym_table.getSymbol(body.symbol_index).*;
            return if (!sym.def_id.isNone()) sym.def_id else sym.owner_def_id;
        }
        return .NONE;
    }

    /// Deterministically hashes the structural instruction/terminator/constant signature of `body`
    /// when `compiler_db == null` (zero pointer-address dependence across ASLR or heap layouts).
    fn hashBodyStructureForMemo(hasher: *std.hash.Wyhash, body: *const MirBody) void {
        var buf16: [16]u8 = undefined;
        std.mem.writeInt(u32, buf16[0..4], body.def_id.asInt(), .little);
        std.mem.writeInt(u32, buf16[4..8], body.symbol_index.asInt(), .little);
        std.mem.writeInt(u32, buf16[8..12], body.file_id.asInt(), .little);
        std.mem.writeInt(u32, buf16[12..16], body.name.asInt(), .little);
        hasher.update(&buf16);

        std.mem.writeInt(u32, buf16[0..4], body.ret_ty.asInt(), .little);
        std.mem.writeInt(u32, buf16[4..8], body.param_count, .little);
        std.mem.writeInt(u32, buf16[8..12], @intCast(body.insts.len), .little);
        std.mem.writeInt(u32, buf16[12..16], @intCast(body.blocks.items.len), .little);
        hasher.update(&buf16);

        for (0..body.insts.len) |inst_i| {
            const inst = body.insts.get(inst_i);
            buf16[0] = @backingInt(inst.op);
            buf16[1] = @bitCast(inst.flags);
            std.mem.writeInt(u16, buf16[2..4], inst.aux_u16, .little);
            std.mem.writeInt(u32, buf16[4..8], inst.type_id.asInt(), .little);
            std.mem.writeInt(u32, buf16[8..12], inst.operands.lhs, .little);
            std.mem.writeInt(u32, buf16[12..16], inst.operands.rhs, .little);
            hasher.update(&buf16);
        }

        for (body.blocks.items) |bb| {
            const term = bb.terminator;
            buf16[0] = @backingInt(term.kind);
            buf16[1] = term.aux_u8;
            std.mem.writeInt(u16, buf16[2..4], term.edge_len, .little);
            std.mem.writeInt(u32, buf16[4..8], term.cond_or_val, .little);
            std.mem.writeInt(u32, buf16[8..12], term.edge_start, .little);
            std.mem.writeInt(u32, buf16[12..16], bb.inst_len, .little);
            hasher.update(&buf16);
        }

        for (body.consts.items) |konst| {
            switch (konst) {
                .unit_val => hasher.update(&[1]u8{0}),
                .bool_val => |is_true| hasher.update(&[2]u8{ 1, @intFromBool(is_true) }),
                .char_val => |ch_code| {
                    hasher.update(&[1]u8{2});
                    std.mem.writeInt(u32, buf16[0..4], ch_code, .little);
                    hasher.update(buf16[0..4]);
                },
                .int_val => |int_scalar| {
                    hasher.update(&[1]u8{3});
                    std.mem.writeInt(i128, &buf16, int_scalar, .little);
                    hasher.update(&buf16);
                },
                .float_val => |flt_scalar| {
                    hasher.update(&[1]u8{4});
                    std.mem.writeInt(u64, buf16[0..8], @bitCast(flt_scalar), .little);
                    hasher.update(buf16[0..8]);
                },
                .str_val => |sym_id| {
                    hasher.update(&[1]u8{5});
                    std.mem.writeInt(u32, buf16[0..4], sym_id.asInt(), .little);
                    hasher.update(buf16[0..4]);
                },
                .bytes_val => |sym_id| {
                    hasher.update(&[1]u8{6});
                    std.mem.writeInt(u32, buf16[0..4], sym_id.asInt(), .little);
                    hasher.update(buf16[0..4]);
                },
                .raw_blob => |rb| {
                    hasher.update(&[2]u8{ 7, rb.align_log2 });
                    std.mem.writeInt(u32, buf16[0..4], rb.blob_id, .little);
                    std.mem.writeInt(u64, buf16[4..12], rb.byte_len, .little);
                    hasher.update(buf16[0..12]);
                },
                .source_loc => |loc_const| {
                    hasher.update(&[1]u8{8});
                    std.mem.writeInt(u32, buf16[0..4], loc_const.file_sym.asInt(), .little);
                    std.mem.writeInt(u32, buf16[4..8], loc_const.fn_sym.asInt(), .little);
                    std.mem.writeInt(u32, buf16[8..12], loc_const.line, .little);
                    std.mem.writeInt(u32, buf16[12..16], loc_const.col, .little);
                    hasher.update(&buf16);
                },
            }
        }
    }

    /// Returns `true` if `body` + `arg_slots` is eligible for `Wyhash(0)` pure-call memoization.
    fn isPureMemoizableCall(
        self: *const MirVm,
        body: *const MirBody,
        arg_slots: []const RegSlot,
        alias_places: []const SymbolicPtr,
    ) bool {
        const owner_def = self.resolveBodyOwnerDef(body);
        if (self.options.compiler_db != null and owner_def.isNone()) return false;
        if (alias_places.len > 0) return false;
        if (body.param_count != arg_slots.len) return false;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;

        for (0..body.param_count) |param_i| {
            const loc = body.locals.items[1 + param_i];
            if (loc.mode() == .inout_mode or loc.mode() == .set_mode) return false;
            const repr = classifyValueRepr(
                self.pool,
                self.sym_table,
                loc.type_id,
                self.options.target_layout,
            );
            if (repr == .inline_ptr) {
                if (!self.isMemoSafePtrTarget(arg_slots[param_i].sym_ptr.alloc_id, 0)) return false;
            } else if (repr == .by_value_snapshot) {
                const snap_ptr = arg_slots[param_i].sym_ptr;
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    loc.type_id,
                    self.options.target_layout,
                );
                if (lay.byte_size == 0) continue;
                const end_off = std.math.add(u64, snap_ptr.byte_offset, lay.byte_size) catch return false;
                switch (snap_ptr.alloc_id.domain()) {
                    .vm_alloc => {
                        if (snap_ptr.alloc_id == .null_ptr or
                            snap_ptr.alloc_id.payloadIndex() >= self.allocations.items.len)
                        {
                            return false;
                        }
                        const snap_rec = &self.allocations.items[snap_ptr.alloc_id.payloadIndex()];
                        if (!snap_rec.is_live or end_off > snap_rec.bytes.len) return false;
                        for (snap_rec.provenance.items) |prov| {
                            const prov_start: u64 = prov.byte_offset;
                            const prov_end: u64 = prov_start + ptr_width;
                            if (prov_start < end_off and @as(u64, snap_ptr.byte_offset) < prov_end) {
                                if (prov_start < snap_ptr.byte_offset or prov_end > end_off) return false;
                                if (!self.isMemoSafePtrTarget(prov.alloc_id, 0)) return false;
                            }
                        }
                    },
                    .rodata_blob => {
                        const blob = self.rodata_pool.getBlob(snap_ptr.alloc_id.payloadIndex()) orelse return false;
                        if (end_off > blob.bytes.len) return false;
                        for (blob.relocs) |reloc| {
                            const rel_start: u64 = reloc.byte_offset;
                            const rel_end: u64 = rel_start + ptr_width;
                            if (rel_start < end_off and @as(u64, snap_ptr.byte_offset) < rel_end) {
                                if (rel_start < snap_ptr.byte_offset or rel_end > end_off) return false;
                                if (!self.isMemoSafePtrTarget(reloc.target_alloc, 0)) return false;
                            }
                        }
                    },
                    .string_lit => {
                        const str_bytes = self.interner.get(SymbolId.fromInt(snap_ptr.alloc_id.payloadIndex()));
                        if (end_off > str_bytes.len + 1) return false;
                    },
                    .fn_or_none => return false,
                }
            }
        }
        return true;
    }

    /// Computes a deterministic `Wyhash(0)` digest over `(callee_key, target_layout, arg_slots)`.
    fn computePureCallHash(
        self: *const MirVm,
        callee_key: u64,
        body: *const MirBody,
        arg_slots: []const RegSlot,
    ) u64 {
        var hasher = std.hash.Wyhash.init(0);
        var buf8: [8]u8 = undefined;
        std.mem.writeInt(u64, &buf8, callee_key, .little);
        hasher.update(&buf8);
        hasher.update(&[5]u8{
            self.options.target_layout.ptr_byte_size,
            self.options.target_layout.ptr_align_log2,
            self.options.target_layout.cache_line_align_log2,
            self.options.target_layout.simd_align_log2,
            @intFromBool(self.options.compiler_db != null),
        });
        if (self.options.compiler_db == null) {
            hashBodyStructureForMemo(&hasher, body);
        }
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;

        for (0..arg_slots.len) |arg_i| {
            const param_ty = body.locals.items[1 + arg_i].type_id;
            std.mem.writeInt(u32, buf8[0..4], param_ty.asInt(), .little);
            hasher.update(buf8[0..4]);
            const repr = classifyValueRepr(
                self.pool,
                self.sym_table,
                param_ty,
                self.options.target_layout,
            );
            switch (repr) {
                .inline_scalar => {
                    hasher.update(&[1]u8{0});
                    std.mem.writeInt(u64, &buf8, arg_slots[arg_i].scalar_u64, .little);
                    hasher.update(&buf8);
                },
                .inline_ptr => {
                    hasher.update(&[1]u8{1});
                    std.mem.writeInt(u32, buf8[0..4], arg_slots[arg_i].sym_ptr.byte_offset, .little);
                    hasher.update(buf8[0..4]);
                    self.hashMemoPtrTarget(&hasher, arg_slots[arg_i].sym_ptr.alloc_id, 0);
                },
                .by_value_snapshot => {
                    const sym_ptr = arg_slots[arg_i].sym_ptr;
                    const lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        param_ty,
                        self.options.target_layout,
                    );
                    const byte_off: usize = sym_ptr.byte_offset;
                    const byte_len: usize = @intCast(lay.byte_size);
                    hasher.update(&[2]u8{ 2, @backingInt(sym_ptr.alloc_id.domain()) });
                    std.mem.writeInt(u32, buf8[0..4], sym_ptr.byte_offset, .little);
                    hasher.update(buf8[0..4]);
                    std.mem.writeInt(u64, &buf8, lay.byte_size, .little);
                    hasher.update(&buf8);
                    if (byte_len == 0) continue;

                    switch (sym_ptr.alloc_id.domain()) {
                        .vm_alloc => {
                            const snap_rec = &self.allocations.items[sym_ptr.alloc_id.payloadIndex()];
                            hasher.update(snap_rec.bytes[byte_off .. byte_off + byte_len]);
                            var init_chunk: [64]u8 = undefined;
                            var rem_idx: usize = 0;
                            while (rem_idx < byte_len) {
                                const take = @min(byte_len - rem_idx, init_chunk.len);
                                for (0..take) |i| {
                                    init_chunk[i] = @intFromBool(isByteInitialized(snap_rec, byte_off + rem_idx + i));
                                }
                                hasher.update(init_chunk[0..take]);
                                rem_idx += take;
                            }
                            const end_off: u64 = @as(u64, sym_ptr.byte_offset) + lay.byte_size;
                            for (snap_rec.provenance.items) |prov| {
                                if (prov.byte_offset >= sym_ptr.byte_offset and
                                    @as(u64, prov.byte_offset) + ptr_width <= end_off)
                                {
                                    std.mem.writeInt(u32, buf8[0..4], prov.byte_offset - sym_ptr.byte_offset, .little);
                                    hasher.update(buf8[0..4]);
                                    self.hashMemoPtrTarget(&hasher, prov.alloc_id, 0);
                                }
                            }
                        },
                        .rodata_blob => {
                            const blob = self.rodata_pool.getBlob(sym_ptr.alloc_id.payloadIndex()).?;
                            hasher.update(blob.bytes[byte_off .. byte_off + byte_len]);
                            const end_off: u64 = @as(u64, sym_ptr.byte_offset) + lay.byte_size;
                            for (blob.relocs) |reloc| {
                                if (reloc.byte_offset >= sym_ptr.byte_offset and
                                    @as(u64, reloc.byte_offset) + ptr_width <= end_off)
                                {
                                    std.mem.writeInt(u32, buf8[0..4], reloc.byte_offset - sym_ptr.byte_offset, .little);
                                    hasher.update(buf8[0..4]);
                                    self.hashMemoPtrTarget(&hasher, reloc.target_alloc, 0);
                                }
                            }
                        },
                        .string_lit => {
                            const str_bytes = self.interner.get(SymbolId.fromInt(sym_ptr.alloc_id.payloadIndex()));
                            const copy_end = @min(byte_off + byte_len, str_bytes.len);
                            if (byte_off < copy_end) {
                                hasher.update(str_bytes[byte_off..copy_end]);
                            }
                            if (byte_off + byte_len > copy_end) {
                                hasher.update(&[1]u8{0});
                            }
                        },
                        .fn_or_none => {},
                    }
                },
            }
        }
        return hasher.final();
    }

    /// Materializes a cached `MemoCachedResult` into an active `RegSlot` in `self`.
    fn materializeMemoResult(self: *MirVm, cached: MemoCachedResult) VmEvalError!RegSlot {
        if (cached.repr != .by_value_snapshot) return cached.inline_slot;
        const alloc_id = try self.allocMemory(
            cached.snapshot_bytes.len,
            cached.align_log2,
            false,
            false,
            false,
            0,
            self.active_inst_span,
        );
        const rec = &self.allocations.items[alloc_id.payloadIndex()];
        @memcpy(rec.bytes, cached.snapshot_bytes);
        @memcpy(rec.init_mask, cached.snapshot_init);
        rec.provenance.appendSlice(self.allocator, cached.snapshot_prov) catch return error.OutOfMemory;
        return .{ .sym_ptr = .{ .alloc_id = alloc_id, .byte_offset = cached.snapshot_offset } };
    }

    /// Deduplicates observed `QueryKey`s in `observed_slice` and snapshots their `MemoHeader` fingerprints.
    fn serializeObservedQueryDeps(
        self: *const MirVm,
        cache_alloc: std.mem.Allocator,
        observed_slice: []const query_db.QueryKey,
    ) !?[]MemoQueryDep {
        const db = self.options.compiler_db orelse return &.{};
        if (observed_slice.len == 0) return &.{};

        var deduped: std.ArrayListUnmanaged(MemoQueryDep) = .empty;
        errdefer deduped.deinit(cache_alloc);
        for (observed_slice) |dep_key| {
            var is_seen = false;
            for (deduped.items) |existing| {
                if (existing.key.asU64() == dep_key.asU64()) {
                    is_seen = true;
                    break;
                }
            }
            if (is_seen) continue;
            const dep_hdr = db.memos.get(dep_key.asU64()) orelse return null;
            try deduped.append(cache_alloc, .{
                .key = dep_key,
                .output_fingerprint = dep_hdr.output_fingerprint,
            });
        }
        return try deduped.toOwnedSlice(cache_alloc);
    }

    /// Attempts to serialize a pure call's return `RegSlot` for `PureCallMemoCache` (returns `null` if it
    /// references session-local `.vm_alloc` or `.fn_or_none` handles).
    fn trySerializeMemoResult(
        self: *const MirVm,
        cache_alloc: std.mem.Allocator,
        call_hash: u64,
        callee_key: u64,
        ret_ty: TypeId,
        repr: VmValueRepr,
        ret_slot: RegSlot,
        observed_deps: []const query_db.QueryKey,
    ) !?MemoCachedResult {
        switch (repr) {
            .inline_scalar => {
                const deps_copy = (try self.serializeObservedQueryDeps(cache_alloc, observed_deps)) orelse return null;
                return MemoCachedResult{
                    .call_hash = call_hash,
                    .callee_id = callee_key,
                    .ret_ty = ret_ty,
                    .repr = .inline_scalar,
                    .inline_slot = ret_slot,
                    .query_deps = deps_copy,
                    .accounted_bytes = @sizeOf(MemoCachedResult) + deps_copy.len * @sizeOf(MemoQueryDep),
                };
            },
            .inline_ptr => {
                if (!self.isMemoSafePtrTarget(ret_slot.sym_ptr.alloc_id, 0)) return null;
                const deps_copy = (try self.serializeObservedQueryDeps(cache_alloc, observed_deps)) orelse return null;
                return MemoCachedResult{
                    .call_hash = call_hash,
                    .callee_id = callee_key,
                    .ret_ty = ret_ty,
                    .repr = .inline_ptr,
                    .inline_slot = ret_slot,
                    .query_deps = deps_copy,
                    .accounted_bytes = @sizeOf(MemoCachedResult) + deps_copy.len * @sizeOf(MemoQueryDep),
                };
            },
            .by_value_snapshot => {
                const aid = ret_slot.sym_ptr.alloc_id;
                if (aid.domain() != .vm_alloc or aid == .null_ptr or aid.payloadIndex() >= self.allocations.items.len) {
                    return null;
                }
                const rec = &self.allocations.items[aid.payloadIndex()];
                for (rec.provenance.items) |prov| {
                    if (!self.isMemoSafePtrTarget(prov.alloc_id, 0)) return null;
                }
                const deps_copy = (try self.serializeObservedQueryDeps(cache_alloc, observed_deps)) orelse return null;
                errdefer if (deps_copy.len > 0) cache_alloc.free(deps_copy);

                const bytes_copy: []u8 = if (rec.bytes.len > 0)
                    try cache_alloc.dupe(u8, rec.bytes)
                else
                    &.{};
                errdefer if (bytes_copy.len > 0) cache_alloc.free(bytes_copy);
                const init_copy: []u64 = if (rec.init_mask.len > 0)
                    try cache_alloc.dupe(u64, rec.init_mask)
                else
                    &.{};
                errdefer if (init_copy.len > 0) cache_alloc.free(init_copy);
                const prov_copy: []ProvenanceEntry = if (rec.provenance.items.len > 0)
                    try cache_alloc.dupe(ProvenanceEntry, rec.provenance.items)
                else
                    &.{};

                const total_bytes = @sizeOf(MemoCachedResult) +
                    bytes_copy.len +
                    init_copy.len * @sizeOf(u64) +
                    prov_copy.len * @sizeOf(ProvenanceEntry) +
                    deps_copy.len * @sizeOf(MemoQueryDep);
                return MemoCachedResult{
                    .call_hash = call_hash,
                    .callee_id = callee_key,
                    .ret_ty = ret_ty,
                    .repr = .by_value_snapshot,
                    .snapshot_bytes = bytes_copy,
                    .snapshot_init = init_copy,
                    .snapshot_prov = prov_copy,
                    .query_deps = deps_copy,
                    .snapshot_offset = ret_slot.sym_ptr.byte_offset,
                    .align_log2 = rec.align_log2,
                    .accounted_bytes = total_bytes,
                };
            },
        }
    }

    /// Rewinds `self.arena`, `self.allocations`, and `self.bytes_used` back to a pre-call checkpoint.
    fn restoreVmArenaCheckpoint(
        self: *MirVm,
        arena_cp: mem_foundation.Checkpoint,
        alloc_count_cp: usize,
        bytes_used_cp: u64,
    ) void {
        var idx = alloc_count_cp;
        while (idx < self.allocations.items.len) : (idx += 1) {
            self.allocations.items[idx].provenance.deinit(self.allocator);
        }
        while (self.interned_dyn_vtable_keys.items.len > 0) {
            const tail_vt = self.interned_dyn_vtable_keys.items[self.interned_dyn_vtable_keys.items.len - 1];
            if (tail_vt.alloc_idx < alloc_count_cp) break;
            _ = self.interned_dyn_vtables.remove(tail_vt.key);
            self.allocator.free(tail_vt.key);
            _ = self.interned_dyn_vtable_keys.pop();
        }
        self.allocations.items.len = alloc_count_cp;
        self.arena.restore(arena_cp);
        self.bytes_used = bytes_used_cp;
    }

    // ----------- Place & Projection Address Evaluation ------------

    /// Outcome of evaluating a `MirPlace` inside `MirVm`.
    const PlaceEvalOutcome = union(enum) {
        /// Resolved concrete `SymbolicPtr` and pointee `TypeId`.
        memory_ptr: struct {
            /// Concrete symbolic address within `MirVm` memory.
            ptr: SymbolicPtr,
            /// Pointee `TypeId` stored at `ptr`.
            pointee_ty: TypeId,
            /// Whether `ptr` projects through a `@packed` struct and allows 1-byte alignment.
            is_unaligned: bool = false,
        },
        /// Compile-time constant `usize` length from `.slice_len` on fixed `[T; N]` / `#soa [T; N]`.
        constant_usize: u64,
    };

    /// Temporary aligned bounce buffer record for an `inout`/`set` `@packed` field argument.
    const UnalignedBounceWriteback = struct {
        /// Unaligned caller place address inside the `@packed` aggregate.
        orig_ptr: SymbolicPtr,
        /// Aligned temporary bounce allocation passed to the callee.
        bounce_ptr: SymbolicPtr,
        /// Byte width copied back after a non-trapping call completes.
        byte_size: u64,
    };

    /// Allocates a fresh uninitialized stack `ComptimeAllocId` for `local_idx` inside `call_stack[frame_idx]`
    /// after a scope/loop-iteration `ghost_storage_deinit` invalidated the prior slot.
    fn ensureLocalStackAllocation(self: *MirVm, frame_idx: usize, local_idx: usize) VmEvalError!void {
        const body = self.call_stack.items[frame_idx].body;
        if (local_idx <= body.param_count or local_idx >= self.call_stack.items[frame_idx].owned_stack_allocs.len) {
            return;
        }
        if (self.call_stack.items[frame_idx].owned_stack_allocs[local_idx] != .none) return;

        const loc_decl = body.locals.items[local_idx];
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            loc_decl.type_id,
            self.options.target_layout,
        );
        const unwrapped_loc = self.pool.unwrapUnderlyingType(loc_decl.type_id);
        const loc_node = self.pool.getNode(unwrapped_loc);
        const soa_cap: u32 = if (loc_node.tag == .soa_array_ty)
            (loc_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG)
        else
            0;
        const loc_span = self.resolveTokenSpan(body.file_id, loc_decl.origin_token);
        const fresh_id = try self.allocMemory(
            lay.byte_size,
            lay.align_log2,
            true,
            true,
            false,
            soa_cap,
            loc_span,
        );
        self.call_stack.items[frame_idx].local_ptrs[local_idx] = .{ .alloc_id = fresh_id, .byte_offset = 0 };
        self.call_stack.items[frame_idx].owned_stack_allocs[local_idx] = fresh_id;
    }

    /// Evaluates `place_id` inside `call_stack[frame_idx]`, enforcing `E0504` spatial bounds.
    fn evalPlace(
        self: *MirVm,
        frame_idx: usize,
        place_id: PlaceId,
    ) VmEvalError!PlaceEvalOutcome {
        const body = self.call_stack.items[frame_idx].body;
        const place = body.places.items[place_id.asInt()];
        if (place.base > body.param_count and
            place.base < self.call_stack.items[frame_idx].owned_stack_allocs.len and
            self.call_stack.items[frame_idx].owned_stack_allocs[place.base] == .none)
        {
            try self.ensureLocalStackAllocation(frame_idx, place.base);
        }
        const frame = &self.call_stack.items[frame_idx];
        var cur_ptr = frame.local_ptrs[place.base];
        var cur_ty = self.pool.unwrapUnderlyingType(body.locals.items[place.base].type_id);
        var is_unaligned = false;
        var active_downcast: ?u32 = null;
        var soa_col_view: ?struct {
            data_ptr: SymbolicPtr,
            elem_len: u64,
            field_ty: TypeId,
        } = null;

        for (body.getPlaceProjections(place_id)) |proj| {
            if (soa_col_view) |col_info| {
                soa_col_view = null;
                if (proj.kind == .index) {
                    const idx_slot = frame.regs[proj.payload];
                    const idx_ty = body.getInst(MirValueId.fromInt(proj.payload)).type_id;
                    const idx_u128 = try self.readIntBitsFromSlot(idx_slot, idx_ty);
                    const idx_info = resolveIntInfo(self.pool, idx_ty, self.options.target_layout);
                    if (idx_info != null and idx_info.?.is_signed and signExtendToI128(idx_u128, idx_info.?.bits) < 0) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "negative index on `#soa` column slice during `comptime` evaluation",
                            "negative `#soa` index here",
                            null,
                        );
                    }
                    if (idx_u128 >= col_info.elem_len) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "`#soa` column index out of bounds during `comptime` evaluation",
                            "`#soa` index exceeds length",
                            null,
                        );
                    }
                    const elem_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        col_info.field_ty,
                        self.options.target_layout,
                    );
                    const byte_delta = try self.mulOffsetChecked(idx_u128, elem_lay.byte_size);
                    cur_ptr = try self.advanceSymbolicPtr(col_info.data_ptr, byte_delta);
                    cur_ty = self.pool.unwrapUnderlyingType(col_info.field_ty);
                    continue;
                } else if (proj.kind == .slice_len) {
                    return .{ .constant_usize = col_info.elem_len };
                }
            }

            const ty_node = self.pool.getNode(cur_ty);
            switch (proj.kind) {
                .deref => {
                    active_downcast = null;
                    if (!self.pool.isSliceRefType(cur_ty) and !self.pool.isDynTraitPointee(cur_ty)) {
                        cur_ptr = try self.readPointerAt(
                            cur_ptr,
                            if (is_unaligned) 0 else self.options.target_layout.ptr_align_log2,
                        );
                        is_unaligned = false;
                    }
                    cur_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                },
                .downcast => {
                    active_downcast = proj.payload;
                },
                .field => {
                    if (active_downcast) |tag_ord| {
                        active_downcast = null;
                        const sum_info = computeSumTypeTagAndPayloadLayout(
                            self.pool,
                            self.sym_table,
                            cur_ty,
                            self.options.target_layout,
                        );
                        const var_pay_ty = self.pool.unwrapUnderlyingType(
                            resolveVariantPayloadType(self.pool, self.sym_table, cur_ty, tag_ord),
                        );
                        cur_ptr = try self.advanceSymbolicPtr(cur_ptr, sum_info.payload_offset);
                        if (proj.payload > 0) {
                            const sub_field = computeCompositeFieldOffsetAndType(
                                self.pool,
                                self.sym_table,
                                var_pay_ty,
                                proj.payload,
                                self.options.target_layout,
                            ) orelse return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "invalid variant tuple field projection at `comptime`",
                                "invalid variant field projection",
                                null,
                            );
                            if (isPackedStructType(self.pool, self.sym_table, var_pay_ty)) {
                                is_unaligned = true;
                            }
                            cur_ptr = try self.advanceSymbolicPtr(cur_ptr, sub_field.byte_offset);
                            cur_ty = self.pool.unwrapUnderlyingType(sub_field.field_ty);
                        } else {
                            cur_ty = var_pay_ty;
                        }
                    } else if (cur_ty == .source_loc_ty) {
                        const loc_data_ptr = try self.readPointerAt(
                            cur_ptr,
                            if (is_unaligned) 0 else self.options.target_layout.ptr_align_log2,
                        );
                        const loc_field = computeSourceLocFieldOffsetAndType(
                            proj.payload,
                            self.options.target_layout.ptr_byte_size,
                        ) orelse return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "invalid `SourceLoc` field projection at `comptime`",
                            "invalid `SourceLoc` field",
                            null,
                        );
                        cur_ptr = try self.advanceSymbolicPtr(loc_data_ptr, loc_field.byte_offset);
                        cur_ty = loc_field.field_ty;
                        is_unaligned = false;
                    } else {
                        if (isPackedStructType(self.pool, self.sym_table, cur_ty)) {
                            is_unaligned = true;
                        }
                        const field_info = computeCompositeFieldOffsetAndType(
                            self.pool,
                            self.sym_table,
                            cur_ty,
                            proj.payload,
                            self.options.target_layout,
                        ) orelse return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "invalid struct or tuple field projection at `comptime`",
                            "invalid field projection",
                            null,
                        );
                        cur_ptr = try self.advanceSymbolicPtr(cur_ptr, field_info.byte_offset);
                        cur_ty = self.pool.unwrapUnderlyingType(field_info.field_ty);
                    }
                },
                .index => {
                    active_downcast = null;
                    const idx_slot = frame.regs[proj.payload];
                    const idx_ty = body.getInst(MirValueId.fromInt(proj.payload)).type_id;
                    const idx_u128 = try self.readIntBitsFromSlot(idx_slot, idx_ty);
                    const idx_info = resolveIntInfo(self.pool, idx_ty, self.options.target_layout);
                    if (idx_info != null and idx_info.?.is_signed and signExtendToI128(idx_u128, idx_info.?.bits) < 0) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "negative array or slice index during `comptime` evaluation",
                            "negative index here",
                            null,
                        );
                    }
                    const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                    const elem_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        elem_ty,
                        self.options.target_layout,
                    );
                    if (ty_node.tag == .array_ty) {
                        const arr_len: u64 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        if (idx_u128 >= arr_len) {
                            return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "array index out of bounds during `comptime` evaluation",
                                "index exceeds fixed array length",
                                null,
                            );
                        }
                        const delta = try self.mulOffsetChecked(idx_u128, elem_lay.byte_size);
                        cur_ptr = try self.advanceSymbolicPtr(cur_ptr, delta);
                        cur_ty = elem_ty;
                    } else if (ty_node.tag == .raw_ptr_ty) {
                        const raw_ptr = try self.readPointerAt(
                            cur_ptr,
                            if (is_unaligned) 0 else self.options.target_layout.ptr_align_log2,
                        );
                        const delta = try self.mulOffsetChecked(idx_u128, elem_lay.byte_size);
                        cur_ptr = try self.advanceSymbolicPtr(raw_ptr, delta);
                        cur_ty = elem_ty;
                        is_unaligned = false;
                    } else if (ty_node.tag == .slice_ty) {
                        const fat = try self.readFatSliceParts(cur_ptr);
                        if (idx_u128 >= fat.elem_len) {
                            return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "slice index out of bounds during `comptime` evaluation",
                                "index exceeds slice length",
                                null,
                            );
                        }
                        const delta = try self.mulOffsetChecked(idx_u128, elem_lay.byte_size);
                        cur_ptr = try self.advanceSymbolicPtr(fat.data_ptr, delta);
                        cur_ty = elem_ty;
                        is_unaligned = false;
                    } else if (cur_ty == .str_ty) {
                        const fat = try self.readFatSliceParts(cur_ptr);
                        if (idx_u128 >= fat.elem_len) {
                            return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "string byte index out of bounds during `comptime` evaluation",
                                "index exceeds string byte length",
                                null,
                            );
                        }
                        cur_ptr = try self.advanceSymbolicPtr(fat.data_ptr, @intCast(idx_u128));
                        cur_ty = .u8_ty;
                        is_unaligned = false;
                    } else {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "unsupported indexed container during `comptime` evaluation",
                            "invalid index base",
                            null,
                        );
                    }
                },
                .soa_elem => {
                    active_downcast = null;
                    const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                    if (ty_node.tag == .soa_array_ty) {
                        const cap: u32 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        const col = computeSoaColumnOffsetAndType(
                            self.pool,
                            self.sym_table,
                            elem_struct_ty,
                            proj.payload,
                            cap,
                            self.options.target_layout,
                        ) orelse return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "invalid `#soa` column projection at `comptime`",
                            "invalid `#soa` column",
                            null,
                        );
                        soa_col_view = .{
                            .data_ptr = try self.advanceSymbolicPtr(cur_ptr, col.column_byte_offset),
                            .elem_len = cap,
                            .field_ty = col.field_ty,
                        };
                    } else if (ty_node.tag == .soa_slice_ty) {
                        const soa_parts = try self.readSoaSliceParts(cur_ptr);
                        const backing_cap: u32 = @truncate(soa_parts.stride);
                        const col = computeSoaColumnOffsetAndType(
                            self.pool,
                            self.sym_table,
                            elem_struct_ty,
                            proj.payload,
                            backing_cap,
                            self.options.target_layout,
                        ) orelse return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "invalid `#soa` slice column projection at `comptime`",
                            "invalid `#soa` slice column",
                            null,
                        );
                        const field_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            col.field_ty,
                            self.options.target_layout,
                        );
                        const elem_byte_off = try self.mulOffsetChecked(soa_parts.elem_off, field_lay.byte_size);
                        const col_ptr = if (soa_parts.elem_len == 0 or backing_cap == 0 or
                            soa_parts.data_ptr.alloc_id.isNullOrNone())
                            SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                        else
                            try self.advanceSymbolicPtr(soa_parts.data_ptr, col.column_byte_offset + elem_byte_off);
                        soa_col_view = .{
                            .data_ptr = col_ptr,
                            .elem_len = soa_parts.elem_len,
                            .field_ty = col.field_ty,
                        };
                    } else if (ty_node.tag == .soa_vec_ty) {
                        const hdr = try self.readSoaVecHeader(cur_ptr);
                        const col = computeSoaColumnOffsetAndType(
                            self.pool,
                            self.sym_table,
                            elem_struct_ty,
                            proj.payload,
                            hdr.cap,
                            self.options.target_layout,
                        ) orelse return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "invalid `#soa Vec` column projection at `comptime`",
                            "invalid `#soa Vec` column",
                            null,
                        );
                        const col_ptr = if (hdr.cap == 0 or hdr.data_ptr.alloc_id.isNullOrNone())
                            SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                        else
                            try self.advanceSymbolicPtr(hdr.data_ptr, col.column_byte_offset);
                        soa_col_view = .{
                            .data_ptr = col_ptr,
                            .elem_len = hdr.len,
                            .field_ty = col.field_ty,
                        };
                    }
                },
                .slice_len => {
                    active_downcast = null;
                    if (ty_node.tag == .array_ty or ty_node.tag == .soa_array_ty) {
                        return .{ .constant_usize = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG };
                    }
                    cur_ptr = try self.advanceSymbolicPtr(cur_ptr, self.options.target_layout.ptr_byte_size);
                    cur_ty = .usize_ty;
                },
            }
        }
        return .{ .memory_ptr = .{ .ptr = cur_ptr, .pointee_ty = cur_ty, .is_unaligned = is_unaligned } };
    }

    // -------- Instruction, Operator & Terminator Dispatch ---------

    /// Increments `steps_executed` and emits `E0501` if `options.step_budget` is exceeded.
    inline fn tickStepBudget(self: *MirVm) VmEvalError!void {
        self.steps_executed += 1;
        if (self.steps_executed > self.options.step_budget) {
            return self.failWithTrap(
                error.StepLimitExceeded,
                .e0501_comptime_step_limit_exceeded,
                "`comptime` evaluation exceeded step budget",
                "step limit exceeded here",
                "increase the step budget via `--comptime-limit=<steps>`",
            );
        }
    }

    /// Attempts to resolve `(def_id, raw_sym_idx)` without trapping when the body is not registered.
    fn tryResolveOrLoadCallable(
        self: *MirVm,
        def_id: DefId,
        raw_sym_idx: SymbolIndex,
    ) VmEvalError!?u32 {
        const sym_idx = if (!raw_sym_idx.isNone())
            self.sym_table.unwrapAliasSymbolIdx(raw_sym_idx)
        else
            .none;
        const resolved_def = if (!def_id.isNone())
            def_id
        else if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) blk: {
            const sym = self.sym_table.getSymbol(sym_idx).*;
            break :blk if (!sym.def_id.isNone()) sym.def_id else sym.owner_def_id;
        } else DefId.NONE;

        const wanted_name: SymbolId = if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len)
            self.sym_table.getSymbol(sym_idx).name
        else
            .empty;

        const findByDefAndName = struct {
            /// Resolves `target_def` (disambiguated by `name_id`) to a registered `callables` index.
            fn search(vm: *MirVm, target_def: DefId, target_sym: SymbolIndex, name_id: SymbolId) ?u32 {
                if (target_def.isNone()) return null;
                if (name_id == .empty and target_sym.isNone()) return vm.def_to_callable.get(target_def.asInt());
                if (vm.def_to_callable.get(target_def.asInt())) |fast_idx| {
                    if (vm.callables.items[fast_idx].body) |fast_b| {
                        const is_sym_ok = target_sym.isNone() or fast_b.symbol_index.isNone() or
                            fast_b.symbol_index == target_sym;
                        if (is_sym_ok and (name_id == .empty or fast_b.name == name_id)) return fast_idx;
                    }
                }
                var def_body_count: u32 = 0;
                var last_for_def: ?u32 = null;
                var name_only_match: ?u32 = null;
                for (vm.callables.items, 0..) |cand, c_i| {
                    if (cand.def_id == target_def and cand.body != null) {
                        def_body_count += 1;
                        last_for_def = @intCast(c_i);
                        const cand_body = cand.body.?;
                        if (!target_sym.isNone() and !cand_body.symbol_index.isNone()) {
                            if (cand_body.symbol_index == target_sym) {
                                const matched: u32 = @intCast(c_i);
                                vm.sym_to_callable.put(vm.allocator, target_sym.asInt(), matched) catch {};
                                return matched;
                            }
                        }
                        if (name_id != .empty and name_only_match == null) {
                            var is_name_match = cand_body.name == name_id;
                            if (!is_name_match) {
                                if (!cand_body.symbol_index.isNone() and
                                    cand_body.symbol_index.asInt() < vm.sym_table.symbols.items.len)
                                {
                                    if (vm.sym_table.getSymbol(cand_body.symbol_index).name == name_id) {
                                        is_name_match = target_sym.isNone() or
                                            (vm.sym_table.impl_member_target_ord.get(
                                                cand_body.symbol_index.asInt(),
                                            ) orelse 0) ==
                                                (vm.sym_table.impl_member_target_ord.get(
                                                    target_sym.asInt(),
                                                ) orelse 0);
                                    }
                                } else {
                                    const wanted_str = vm.interner.get(name_id);
                                    const cand_str = vm.interner.get(cand_body.name);
                                    if (wanted_str.len > 0 and cand_str.len > wanted_str.len + 1 and
                                        cand_str[cand_str.len - wanted_str.len - 1] == '.' and
                                        std.mem.eql(u8, cand_str[cand_str.len - wanted_str.len ..], wanted_str))
                                    {
                                        is_name_match = true;
                                    }
                                }
                            }
                            if (is_name_match) {
                                name_only_match = @intCast(c_i);
                            }
                        }
                    }
                }
                if (name_only_match) |matched| {
                    if (!target_sym.isNone()) {
                        vm.sym_to_callable.put(vm.allocator, target_sym.asInt(), matched) catch {};
                    }
                    return matched;
                }
                if (def_body_count == 1) {
                    if (!target_sym.isNone() and last_for_def != null) {
                        vm.sym_to_callable.put(vm.allocator, target_sym.asInt(), last_for_def.?) catch {};
                    }
                    return last_for_def;
                }
                return null;
            }
        }.search;

        if (!sym_idx.isNone()) {
            if (self.sym_to_callable.get(sym_idx.asInt())) |found_idx| {
                if (!resolved_def.isNone() and self.db_backed_defs.contains(resolved_def.asInt())) {
                    try self.recordObservedQueryDep(query_db.QueryKey.forDef(.build_def_mir, resolved_def));
                }
                return found_idx;
            }
            if (sym_idx.asInt() < self.sym_table.symbols.items.len) {
                const sym = self.sym_table.getSymbol(sym_idx).*;
                if (sym.flags.is_extern) {
                    const ext_id = self.registerExternFn(sym.def_id, sym_idx) catch return error.OutOfMemory;
                    return ext_id.payloadIndex();
                }
                const cand_def = if (!sym.def_id.isNone()) sym.def_id else sym.owner_def_id;
                if (!cand_def.isNone()) {
                    if (findByDefAndName(self, cand_def, sym_idx, wanted_name)) |found_by_sym_def| {
                        if (self.db_backed_defs.contains(cand_def.asInt())) {
                            try self.recordObservedQueryDep(query_db.QueryKey.forDef(.build_def_mir, cand_def));
                        }
                        return found_by_sym_def;
                    }
                }
            }
        }
        if (!def_id.isNone()) {
            if (findByDefAndName(self, def_id, sym_idx, wanted_name)) |found_idx| {
                if (self.db_backed_defs.contains(def_id.asInt())) {
                    try self.recordObservedQueryDep(query_db.QueryKey.forDef(.build_def_mir, def_id));
                }
                return found_idx;
            }
        }
        if (!resolved_def.isNone()) {
            if (self.sym_table.def_to_symbol.get(resolved_def.asInt())) |canon_sym_idx| {
                if (canon_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                    const canon_sym = self.sym_table.getSymbol(canon_sym_idx).*;
                    if (canon_sym.flags.is_extern) {
                        const ext_id = self.registerExternFn(canon_sym.def_id, canon_sym_idx) catch
                            return error.OutOfMemory;
                        return ext_id.payloadIndex();
                    }
                }
            }
        }

        if (!resolved_def.isNone()) {
            if (self.options.compiler_db) |db| {
                const bodies_slice = db.getComptimeElaboratedMirBodies(resolved_def) catch |err| switch (err) {
                    error.MissingSourceInput, error.InvalidDefId => return null,
                    else => return self.mapDbQueryError(err),
                };
                if (bodies_slice.len > 0) {
                    self.db_backed_defs.put(self.allocator, resolved_def.asInt(), {}) catch
                        return error.OutOfMemory;
                    try self.recordObservedQueryDep(query_db.QueryKey.forDef(.build_def_mir, resolved_def));
                    for (bodies_slice) |*body_item| {
                        const cur_def_sym = db.symbol_table.def_to_symbol.get(body_item.def_id.asInt()) orelse .none;
                        const item_sym = if (!body_item.symbol_index.isNone())
                            body_item.symbol_index
                        else
                            cur_def_sym;
                        const reg_id = self.registerBody(body_item, item_sym) catch return error.OutOfMemory;
                        if (!cur_def_sym.isNone() and cur_def_sym != item_sym) {
                            self.sym_to_callable.put(
                                self.allocator,
                                cur_def_sym.asInt(),
                                reg_id.payloadIndex(),
                            ) catch return error.OutOfMemory;
                        }
                    }
                    if (!sym_idx.isNone()) {
                        if (self.sym_to_callable.get(sym_idx.asInt())) |loaded_sym_idx| {
                            return loaded_sym_idx;
                        }
                    }
                    if (findByDefAndName(self, resolved_def, sym_idx, wanted_name)) |loaded_def_idx| {
                        return loaded_def_idx;
                    }
                }
            }
        }
        return null;
    }

    /// Resolves `(def_id, sym_idx)` to a registered callable index, trapping with `E0503` if unavailable.
    fn resolveOrLoadCallable(
        self: *MirVm,
        def_id: DefId,
        sym_idx: SymbolIndex,
    ) VmEvalError!u32 {
        if (try self.tryResolveOrLoadCallable(def_id, sym_idx)) |found_idx| {
            return found_idx;
        }
        return self.failWithTrap(
            error.UnresolvedCallee,
            .e0503_forbidden_comptime_operation,
            "target function body is unavailable for `comptime` execution",
            "cannot resolve `comptime` callee body here",
            null,
        );
    }

    /// Infers the concrete `TypeId` of `place_id` inside `body` for static trait & generic `comptime` dispatch (`STD-04`).
    fn inferPlaceTypeInVmBody(
        self: *const MirVm,
        body: *const MirBody,
        place_id: PlaceId,
    ) TypeId {
        if (place_id.isNone() or place_id.asInt() >= body.places.items.len) return .err_ty;
        const place = body.places.items[place_id.asInt()];
        if (place.base >= body.locals.items.len) return .err_ty;
        var cur_ty = self.pool.unwrapUnderlyingType(body.locals.items[place.base].type_id);
        for (body.getPlaceProjections(place_id)) |proj| {
            if (cur_ty.isError()) return .err_ty;
            const node = self.pool.getNode(cur_ty);
            switch (proj.kind) {
                .deref => cur_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs)),
                .index => cur_ty = if (cur_ty == .str_ty)
                    .u8_ty
                else
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs)),
                .slice_len => cur_ty = .usize_ty,
                .field => {
                    if (computeCompositeFieldOffsetAndType(
                        self.pool,
                        self.sym_table,
                        cur_ty,
                        proj.payload,
                        self.options.target_layout,
                    )) |f_info| {
                        cur_ty = self.pool.unwrapUnderlyingType(f_info.field_ty);
                    } else {
                        cur_ty = .err_ty;
                    }
                },
                else => {},
            }
        }
        return cur_ty;
    }

    /// Unifies `tmpl_ty` against `conc_ty` into `subst` (up to `depth <= 16`) for generic `comptime` call specialization.
    fn unifyVmTemplateTypeBounded(
        self: *MirVm,
        tmpl_ty: TypeId,
        conc_ty: TypeId,
        subst: *std.AutoHashMapUnmanaged(u32, TypeId),
        depth: u8,
    ) !void {
        if (depth > 16 or tmpl_ty.isError() or conc_ty.isError()) return;
        const t_node = self.pool.getNode(tmpl_ty);
        if (t_node.tag == .type_param or t_node.tag == .bind_once_group_var or t_node.tag == .bind_many_any_var) {
            if (!subst.contains(tmpl_ty.toU32())) {
                try subst.put(self.allocator, tmpl_ty.toU32(), conc_ty);
            }
            return;
        }
        const t_unw = self.pool.unwrapUnderlyingType(tmpl_ty);
        const c_unw = self.pool.unwrapUnderlyingType(conc_ty);
        if (t_unw.isPrimitiveOrSentinel() or c_unw.isPrimitiveOrSentinel()) return;
        const tu_node = self.pool.getNode(t_unw);
        const cu_node = self.pool.getNode(c_unw);
        if ((tu_node.tag == .ref_ty or tu_node.tag == .mut_ref_ty or tu_node.tag == .raw_ptr_ty) and
            cu_node.tag != .ref_ty and cu_node.tag != .mut_ref_ty and cu_node.tag != .raw_ptr_ty)
        {
            try self.unifyVmTemplateTypeBounded(TypeId.fromInt(tu_node.lhs), c_unw, subst, depth + 1);
            return;
        }
        if (tu_node.tag != cu_node.tag) return;
        switch (tu_node.tag) {
            .ref_ty,
            .mut_ref_ty,
            .raw_ptr_ty,
            .slice_ty,
            .soa_slice_ty,
            .soa_vec_ty,
            .optional_ty,
            .future_ty,
            => try self.unifyVmTemplateTypeBounded(
                TypeId.fromInt(tu_node.lhs),
                TypeId.fromInt(cu_node.lhs),
                subst,
                depth + 1,
            ),
            .array_ty, .soa_array_ty => {
                if ((tu_node.rhs & type_system.SYMBOLIC_ARRAY_LEN_FLAG) != 0 and
                    (cu_node.rhs & type_system.SYMBOLIC_ARRAY_LEN_FLAG) == 0)
                {
                    const len_sym = SymbolId.fromInt(tu_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG);
                    const len_key = self.pool.internSymbolicArray(.unit_ty, len_sym, false) catch return error.OutOfMemory;
                    const len_arr = self.pool.internArray(.unit_ty, cu_node.rhs, false) catch return error.OutOfMemory;
                    if (!subst.contains(len_key.toU32())) {
                        try subst.put(self.allocator, len_key.toU32(), len_arr);
                    }
                }
                try self.unifyVmTemplateTypeBounded(
                    TypeId.fromInt(tu_node.lhs),
                    TypeId.fromInt(cu_node.lhs),
                    subst,
                    depth + 1,
                );
            },
            .result_ty => {
                try self.unifyVmTemplateTypeBounded(
                    TypeId.fromInt(tu_node.lhs),
                    TypeId.fromInt(cu_node.lhs),
                    subst,
                    depth + 1,
                );
                try self.unifyVmTemplateTypeBounded(
                    TypeId.fromInt(tu_node.rhs),
                    TypeId.fromInt(cu_node.rhs),
                    subst,
                    depth + 1,
                );
            },
            .tuple_ty => {
                const t_elems = self.pool.getTupleElements(t_unw);
                const c_elems = self.pool.getTupleElements(c_unw);
                const n = @min(t_elems.len, c_elems.len);
                for (0..n) |i| {
                    try self.unifyVmTemplateTypeBounded(
                        TypeId.fromInt(t_elems[i]),
                        TypeId.fromInt(c_elems[i]),
                        subst,
                        depth + 1,
                    );
                }
            },
            .struct_ty, .enum_ty, .union_ty => {
                if (tu_node.rhs != cu_node.rhs) return;
                const t_args = self.pool.getGenericTypeArgs(t_unw);
                const c_args = self.pool.getGenericTypeArgs(c_unw);
                const n = @min(t_args.len, c_args.len);
                for (0..n) |i| {
                    try self.unifyVmTemplateTypeBounded(
                        TypeId.fromInt(t_args[i]),
                        TypeId.fromInt(c_args[i]),
                        subst,
                        depth + 1,
                    );
                }
            },
            else => {},
        }
    }

    /// Resolves trait prototype calls and generic `comptime fn[T](…)` specializations via `CompilerDb` (`STD-04`).
    fn resolveSpecializedOrRegularCallable(
        self: *MirVm,
        frame_idx: usize,
        call_site: mir.MirCallSite,
    ) VmEvalError!u32 {
        // Post-`D5` oracle runtime bodies are already monomorphized; dispatch in O(1):
        if (self.options.is_oracle_runtime_mode or
            (call_site.type_args_len == 0 and call_site.direct_def_id.asInt() >= 0x7000_0000))
        {
            return self.resolveOrLoadCallable(call_site.direct_def_id, call_site.direct_symbol);
        }
        if (call_site.type_args_len == 0 and !call_site.direct_symbol.isNone() and
            call_site.direct_symbol.asInt() < self.sym_table.symbols.items.len)
        {
            const d_sym = self.sym_table.getSymbol(call_site.direct_symbol).*;
            const is_scoped_method = !d_sym.scope_id.isNone() and blk_sc: {
                const ek = self.sym_table.scope_arena.getScope(d_sym.scope_id).kind;
                break :blk_sc ek == .nominal_type_scope or ek == .trait_scope or ek == .impl_scope;
            };
            if (!is_scoped_method) {
                var has_fn_tparam = false;
                if (!d_sym.target_scope.isNone()) {
                    for (self.sym_table.getScopeMembers(d_sym.target_scope)) |mem_idx| {
                        const mk = self.sym_table.getSymbol(mem_idx).kind;
                        if (mk == .type_param_sym or mk == .const_param_sym) {
                            has_fn_tparam = true;
                            break;
                        }
                    }
                }
                if (!has_fn_tparam) {
                    return self.resolveOrLoadCallable(call_site.direct_def_id, call_site.direct_symbol);
                }
            }
        }
        const caller_body = self.call_stack.items[frame_idx].body;
        var arg_ty_buf: [32]TypeId = undefined;
        const arg_cap = @min(@as(usize, call_site.args_len), arg_ty_buf.len);
        for (0..arg_cap) |arg_i| {
            if (call_site.modes_start + arg_i >= caller_body.call_arg_modes.items.len or
                call_site.args_start + arg_i >= caller_body.extra_args.items.len)
            {
                arg_ty_buf[arg_i] = .err_ty;
                continue;
            }
            const mode = caller_body.call_arg_modes.items[call_site.modes_start + arg_i];
            const word = caller_body.extra_args.items[call_site.args_start + arg_i];
            if (mode == .let_mode or mode == .sink_mode) {
                arg_ty_buf[arg_i] = if (word < caller_body.insts.len)
                    caller_body.getInst(MirValueId.fromInt(word)).type_id
                else
                    .err_ty;
            } else {
                arg_ty_buf[arg_i] = self.inferPlaceTypeInVmBody(caller_body, PlaceId.fromInt(word));
            }
        }

        var eff_def_id = call_site.direct_def_id;
        var eff_sym_idx = call_site.direct_symbol;
        var impl_targs: [16]TypeId = undefined;
        var impl_targ_len: u8 = 0;

        if (!eff_sym_idx.isNone() and eff_sym_idx.asInt() < self.sym_table.symbols.items.len) {
            if (type_system.resolveConcreteTraitMethodImpl(
                self.pool,
                self.sym_table,
                eff_sym_idx,
                arg_ty_buf[0..arg_cap],
                call_site.ret_ty,
                &impl_targs,
            )) |resolved_impl| {
                eff_sym_idx = resolved_impl.impl_sym_idx;
                eff_def_id = resolved_impl.impl_def_id;
                impl_targ_len = resolved_impl.type_args_len;
            }
        }

        if (eff_sym_idx.isNone() and !eff_def_id.isNone()) {
            eff_sym_idx = self.sym_table.def_to_symbol.get(eff_def_id.asInt()) orelse .none;
        }

        var owner_param_count: usize = 0;
        var fn_param_count: usize = 0;
        if (!eff_sym_idx.isNone() and eff_sym_idx.asInt() < self.sym_table.symbols.items.len) {
            const c_sym = self.sym_table.getSymbol(eff_sym_idx).*;
            if (!c_sym.scope_id.isNone()) {
                const enc_kind = self.sym_table.scope_arena.getScope(c_sym.scope_id).kind;
                if (enc_kind == .nominal_type_scope or enc_kind == .trait_scope or enc_kind == .impl_scope) {
                    for (self.sym_table.getScopeMembers(c_sym.scope_id)) |mem_idx| {
                        const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                        if ((mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) or
                            (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()))
                        {
                            owner_param_count += 1;
                        }
                    }
                }
            }
            if (!c_sym.target_scope.isNone()) {
                for (self.sym_table.getScopeMembers(c_sym.target_scope)) |mem_idx| {
                    const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                    if ((mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) or
                        (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()))
                    {
                        fn_param_count += 1;
                    }
                }
            }
        }

        const is_generic_callee = call_site.type_args_len > 0 or
            impl_targ_len > 0 or
            owner_param_count > 0 or
            fn_param_count > 0;
        if (is_generic_callee) {
            if (self.options.compiler_db) |db| {
                var explicit_targs: std.ArrayListUnmanaged(TypeId) = .empty;
                defer explicit_targs.deinit(self.allocator);
                for (0..impl_targ_len) |ti| {
                    explicit_targs.append(self.allocator, impl_targs[ti]) catch return error.OutOfMemory;
                }
                if (call_site.type_args_len > 0 and
                    call_site.type_args_start + call_site.type_args_len <= caller_body.extra_args.items.len)
                {
                    for (0..call_site.type_args_len) |ti| {
                        explicit_targs.append(
                            self.allocator,
                            TypeId.fromInt(caller_body.extra_args.items[call_site.type_args_start + ti]),
                        ) catch return error.OutOfMemory;
                    }
                }

                var subst: std.AutoHashMapUnmanaged(u32, TypeId) = .empty;
                defer subst.deinit(self.allocator);
                if (!eff_sym_idx.isNone() and eff_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                    const c_sym = self.sym_table.getSymbol(eff_sym_idx).*;
                    var tp_ord: usize = 0;
                    const include_owner = owner_param_count > 0 and
                        (explicit_targs.items.len == owner_param_count + fn_param_count or
                            (fn_param_count == 0 and explicit_targs.items.len >= owner_param_count));
                    if (include_owner and !c_sym.scope_id.isNone()) {
                        for (self.sym_table.getScopeMembers(c_sym.scope_id)) |mem_idx| {
                            if (tp_ord >= explicit_targs.items.len) break;
                            const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                            if (mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) {
                                subst.put(self.allocator, mem_sym.type_id.toU32(), explicit_targs.items[tp_ord]) catch
                                    return error.OutOfMemory;
                                tp_ord += 1;
                            } else if (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()) {
                                const len_key = self.pool.internSymbolicArray(.unit_ty, mem_sym.name, false) catch
                                    return error.OutOfMemory;
                                subst.put(self.allocator, len_key.toU32(), explicit_targs.items[tp_ord]) catch
                                    return error.OutOfMemory;
                                tp_ord += 1;
                            }
                        }
                    }
                    if (!c_sym.target_scope.isNone()) {
                        for (self.sym_table.getScopeMembers(c_sym.target_scope)) |mem_idx| {
                            if (tp_ord >= explicit_targs.items.len) break;
                            const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                            if (mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) {
                                subst.put(self.allocator, mem_sym.type_id.toU32(), explicit_targs.items[tp_ord]) catch
                                    return error.OutOfMemory;
                                tp_ord += 1;
                            } else if (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()) {
                                const len_key = self.pool.internSymbolicArray(.unit_ty, mem_sym.name, false) catch
                                    return error.OutOfMemory;
                                subst.put(self.allocator, len_key.toU32(), explicit_targs.items[tp_ord]) catch
                                    return error.OutOfMemory;
                                tp_ord += 1;
                            }
                        }
                    }
                    if (self.pool.getFnSignatureView(c_sym.type_id)) |fn_sig| {
                        const pair_n = @min(fn_sig.paramCount(), arg_cap);
                        for (0..pair_n) |pi| {
                            self.unifyVmTemplateTypeBounded(
                                fn_sig.getParamType(pi),
                                arg_ty_buf[pi],
                                &subst,
                                0,
                            ) catch return error.OutOfMemory;
                        }
                        self.unifyVmTemplateTypeBounded(
                            fn_sig.ret_ty,
                            call_site.ret_ty,
                            &subst,
                            0,
                        ) catch return error.OutOfMemory;
                    }
                }

                var concrete_targs: std.ArrayListUnmanaged(TypeId) = .empty;
                defer concrete_targs.deinit(self.allocator);
                if (!eff_sym_idx.isNone() and eff_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                    const c_sym = self.sym_table.getSymbol(eff_sym_idx).*;
                    if (owner_param_count > 0 and !c_sym.scope_id.isNone()) {
                        for (self.sym_table.getScopeMembers(c_sym.scope_id)) |mem_idx| {
                            const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                            if (mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) {
                                concrete_targs.append(
                                    self.allocator,
                                    subst.get(mem_sym.type_id.toU32()) orelse mem_sym.type_id,
                                ) catch return error.OutOfMemory;
                            } else if (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()) {
                                const len_key = self.pool.internSymbolicArray(.unit_ty, mem_sym.name, false) catch
                                    return error.OutOfMemory;
                                concrete_targs.append(
                                    self.allocator,
                                    subst.get(len_key.toU32()) orelse .unit_ty,
                                ) catch return error.OutOfMemory;
                            }
                        }
                    }
                    if (fn_param_count > 0 and !c_sym.target_scope.isNone()) {
                        for (self.sym_table.getScopeMembers(c_sym.target_scope)) |mem_idx| {
                            const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                            if (mem_sym.kind == .type_param_sym and !mem_sym.type_id.isError()) {
                                concrete_targs.append(
                                    self.allocator,
                                    subst.get(mem_sym.type_id.toU32()) orelse mem_sym.type_id,
                                ) catch return error.OutOfMemory;
                            } else if (mem_sym.kind == .const_param_sym and !mem_sym.name.isNone()) {
                                const len_key = self.pool.internSymbolicArray(.unit_ty, mem_sym.name, false) catch
                                    return error.OutOfMemory;
                                concrete_targs.append(
                                    self.allocator,
                                    subst.get(len_key.toU32()) orelse .unit_ty,
                                ) catch return error.OutOfMemory;
                            }
                        }
                    }
                }
                if (concrete_targs.items.len == 0 and explicit_targs.items.len > 0) {
                    concrete_targs.appendSlice(self.allocator, explicit_targs.items) catch return error.OutOfMemory;
                }

                if (concrete_targs.items.len > 0) {
                    const prev_sink_errs: u32 = if (self.diagnostic_sink) |ds| ds.error_count else 0;
                    const spec_bundle = db.buildSpecializedDefMirBundle(
                        eff_def_id,
                        eff_sym_idx,
                        concrete_targs.items,
                        self.options.target_layout,
                        self.diagnostic_sink,
                    ) catch |err| switch (err) {
                        error.MissingSourceInput, error.InvalidDefId => {
                            return self.resolveOrLoadCallable(eff_def_id, eff_sym_idx);
                        },
                        else => return self.mapDbQueryError(err),
                    };
                    if (self.diagnostic_sink) |ds| {
                        if (ds.error_count > prev_sink_errs) return error.UnresolvedCallee;
                    }
                    if (spec_bundle.bodies.items.len > 0) {
                        var primary_i: usize = spec_bundle.bodies.items.len - 1;
                        for (spec_bundle.bodies.items, 0..) |*sb, sbi| {
                            if (!eff_sym_idx.isNone() and sb.symbol_index == eff_sym_idx) {
                                primary_i = sbi;
                                break;
                            }
                        }
                        const prim_src = &spec_bundle.bodies.items[primary_i];
                        if (!prim_src.def_id.isNone()) {
                            try self.recordObservedQueryDep(query_db.QueryKey.forDef(.build_def_mir, prim_src.def_id));
                        }
                        for (concrete_targs.items) |ta_ty| {
                            const ta_unw = self.pool.unwrapUnderlyingType(ta_ty);
                            if (!ta_unw.isPrimitiveOrSentinel()) {
                                const ta_node = self.pool.getNode(ta_unw);
                                if (ta_node.tag == .struct_ty or ta_node.tag == .enum_ty or
                                    ta_node.tag == .union_ty or ta_node.tag == .bit_field_ty)
                                {
                                    const nom_s = SymbolIndex.fromInt(ta_node.rhs);
                                    if (!nom_s.isNone() and nom_s.asInt() < self.sym_table.symbols.items.len) {
                                        const nom_fid = self.sym_table.getSymbol(nom_s).decl_span.file_id;
                                        if (!nom_fid.isNone() and db.source_inputs.contains(nom_fid.asInt())) {
                                            try self.recordObservedQueryDep(
                                                query_db.QueryKey.forFile(.resolve_signatures, nom_fid),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        if (self.spec_body_to_callable.get(prim_src.name.asInt())) |cached_cidx| {
                            return cached_cidx;
                        }
                        var registered_prim: u32 = 0;
                        for (spec_bundle.bodies.items, 0..) |*sb, sbi| {
                            const heap_body = self.allocator.create(MirBody) catch return error.OutOfMemory;
                            errdefer self.allocator.destroy(heap_body);
                            heap_body.* = sb.clone(self.allocator) catch return error.OutOfMemory;
                            errdefer heap_body.deinit();
                            self.owned_spec_bodies.append(self.allocator, heap_body) catch return error.OutOfMemory;

                            const c_idx: u32 = @intCast(self.callables.items.len);
                            self.callables.append(self.allocator, .{
                                .body = heap_body,
                                .def_id = heap_body.def_id,
                                .symbol_index = if (sbi == primary_i) eff_sym_idx else heap_body.symbol_index,
                                .is_extern = false,
                            }) catch return error.OutOfMemory;
                            if (sbi == primary_i) {
                                registered_prim = c_idx;
                            } else if (!heap_body.def_id.isNone()) {
                                self.def_to_callable.put(self.allocator, heap_body.def_id.asInt(), c_idx) catch
                                    return error.OutOfMemory;
                            }
                        }
                        self.spec_body_to_callable.put(
                            self.allocator,
                            prim_src.name.asInt(),
                            registered_prim,
                        ) catch return error.OutOfMemory;
                        return registered_prim;
                    }
                }
            }
        }
        return self.resolveOrLoadCallable(eff_def_id, eff_sym_idx);
    }

    /// Executes `body` inside a new activation record with `Wyhash(0)` memoization and stack-frame invalidation.
    fn invokeBodyInternal(
        self: *MirVm,
        body: *const MirBody,
        arg_slots: []const RegSlot,
        alias_places: []const SymbolicPtr,
        call_site_span: Span,
    ) VmEvalError!RegSlot {
        if (self.call_stack.items.len >= self.options.max_call_depth) {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`comptime` call-stack depth exceeded maximum recursion limit (`512`)",
                "call-stack overflow here",
                null,
            );
        }

        const ret_repr = classifyValueRepr(self.pool, self.sym_table, body.ret_ty, self.options.target_layout);
        const is_pure_call = if (self.memo_cache != null)
            self.isPureMemoizableCall(body, arg_slots, alias_places)
        else
            false;
        const body_owner_def = self.resolveBodyOwnerDef(body);
        var callee_key: u64 = (@as(u64, body_owner_def.asInt()) << 32) | @as(u64, body.name.asInt());
        var call_hash: u64 = 0;

        if (is_pure_call) {
            if (self.options.compiler_db == null) {
                var body_hasher = std.hash.Wyhash.init(0);
                hashBodyStructureForMemo(&body_hasher, body);
                callee_key = body_hasher.final();
            }
            call_hash = self.computePureCallHash(callee_key, body, arg_slots);
            if (self.memo_cache) |cache| {
                if (cache.lookup(call_hash, callee_key, body.ret_ty)) |cached| {
                    var is_valid_hit = true;
                    if (self.options.compiler_db) |db| {
                        for (cached.query_deps) |dep_item| {
                            const fetched_hdr = db.fetchQuery(dep_item.key) catch |err| {
                                return self.mapDbQueryError(err);
                            };
                            try self.recordObservedQueryDep(dep_item.key);
                            if (!query_db.Fingerprint128.eql(fetched_hdr.output_fingerprint, dep_item.output_fingerprint)) {
                                is_valid_hit = false;
                                break;
                            }
                        }
                    } else if (cached.query_deps.len > 0) {
                        is_valid_hit = false;
                    }
                    if (is_valid_hit) {
                        cache.hit_count += 1;
                        return self.materializeMemoResult(cached);
                    }
                }
            }
        }

        const arena_cp = self.arena.checkpoint();
        const alloc_cp = self.allocations.items.len;
        const bytes_cp = self.bytes_used;
        const dep_checkpoint = self.observed_query_deps.items.len;
        const drop_trace_cp = self.drop_trace.items.len;
        const heap_cp = self.live_heap_allocs;
        const ctx_op_cp = self.context_op_counter;
        const coro_op_cp = self.coro_op_counter;
        const vaddr_cp = self.vaddr_spans.items.len;
        const task_cp = self.task_nodes.items.len;
        const timeout_cp = self.timeout_states.items.len;
        const park_cp = self.park_states.items.len;
        const tls_scratch_cp = self.tls_scratch_alloc;
        const tls_alloc_cp = self.tls_alloc_state_alloc;

        if (is_pure_call and !body_owner_def.isNone() and self.db_backed_defs.contains(body_owner_def.asInt())) {
            try self.recordObservedQueryDep(query_db.QueryKey.forDef(.build_def_mir, body_owner_def));
        }

        var has_escaped_frame_alloc = false;
        const raw_ret_slot = try self.executeStackFrame(
            body,
            arg_slots,
            alias_places,
            call_site_span,
            alloc_cp,
            &has_escaped_frame_alloc,
        );

        var has_frame_heap_alloc = false;
        var has_persistent_nonstack_alloc = false;
        for (self.allocations.items[alloc_cp..]) |alloc_item| {
            if (alloc_item.is_heap_alloc) {
                has_frame_heap_alloc = true;
            }
            if (!alloc_item.is_stack_frame and alloc_item.is_mutable) {
                has_persistent_nonstack_alloc = true;
            }
        }
        const has_heap_or_drop_effect = self.drop_trace.items.len != drop_trace_cp or
            self.live_heap_allocs != heap_cp or
            self.context_op_counter != ctx_op_cp or
            has_frame_heap_alloc or
            has_persistent_nonstack_alloc;

        if (is_pure_call and !has_heap_or_drop_effect) {
            var maybe_memo: ?MemoCachedResult = null;
            errdefer if (maybe_memo) |leaked_memo| {
                self.memo_cache.?.freeEntryBuffers(leaked_memo);
            };
            if (self.memo_cache) |cache| {
                maybe_memo = self.trySerializeMemoResult(
                    cache.allocator,
                    call_hash,
                    callee_key,
                    body.ret_ty,
                    ret_repr,
                    raw_ret_slot,
                    self.observed_query_deps.items[dep_checkpoint..],
                ) catch return error.OutOfMemory;
            }

            // Rewind transient `BumpArena` allocations if return value has no live `vm_alloc` provenance:
            var is_rewindable = false;
            switch (ret_repr) {
                .inline_scalar => is_rewindable = true,
                .inline_ptr => {
                    is_rewindable = raw_ret_slot.sym_ptr.alloc_id.domain() != .vm_alloc or
                        raw_ret_slot.sym_ptr.alloc_id == .null_ptr;
                },
                .by_value_snapshot => {
                    const aid = raw_ret_slot.sym_ptr.alloc_id;
                    if (aid.domain() == .vm_alloc and aid != .null_ptr and aid.payloadIndex() < self.allocations.items.len) {
                        var has_vm_prov = false;
                        for (self.allocations.items[aid.payloadIndex()].provenance.items) |prov| {
                            if (prov.alloc_id.domain() == .vm_alloc and prov.alloc_id != .null_ptr) {
                                has_vm_prov = true;
                                break;
                            }
                        }
                        is_rewindable = !has_vm_prov;
                    } else if (aid.domain() == .rodata_blob or aid.domain() == .string_lit) {
                        is_rewindable = true;
                    }
                },
            }

            var final_slot = raw_ret_slot;
            if (is_rewindable) {
                if (ret_repr == .by_value_snapshot and raw_ret_slot.sym_ptr.alloc_id.domain() == .vm_alloc) {
                    const snap_cp = self.frame_arena.checkpoint();
                    defer self.frame_arena.restore(snap_cp);
                    const snap_idx = raw_ret_slot.sym_ptr.alloc_id.payloadIndex();
                    const snap_rec = &self.allocations.items[snap_idx];
                    const saved_align = snap_rec.align_log2;
                    const saved_is_mut = snap_rec.is_mutable;
                    const saved_offset = raw_ret_slot.sym_ptr.byte_offset;
                    const tmp_bytes = self.frame_arena.allocSlice(u8, snap_rec.bytes.len) catch
                        return error.OutOfMemory;
                    @memcpy(tmp_bytes, snap_rec.bytes);
                    const tmp_init = self.frame_arena.allocSlice(u64, snap_rec.init_mask.len) catch
                        return error.OutOfMemory;
                    @memcpy(tmp_init, snap_rec.init_mask);
                    const tmp_prov = self.frame_arena.allocSlice(
                        ProvenanceEntry,
                        snap_rec.provenance.items.len,
                    ) catch return error.OutOfMemory;
                    @memcpy(tmp_prov, snap_rec.provenance.items);

                    self.restoreVmArenaCheckpoint(arena_cp, alloc_cp, bytes_cp);

                    const fresh_id = try self.allocMemory(
                        tmp_bytes.len,
                        saved_align,
                        saved_is_mut,
                        false,
                        false,
                        0,
                        self.active_inst_span,
                    );
                    const fresh_rec = &self.allocations.items[fresh_id.payloadIndex()];
                    @memcpy(fresh_rec.bytes, tmp_bytes);
                    @memcpy(fresh_rec.init_mask, tmp_init);
                    if (tmp_prov.len > 0) {
                        fresh_rec.provenance.appendSlice(self.allocator, tmp_prov) catch return error.OutOfMemory;
                    }
                    final_slot = .{ .sym_ptr = .{ .alloc_id = fresh_id, .byte_offset = saved_offset } };
                } else {
                    self.restoreVmArenaCheckpoint(arena_cp, alloc_cp, bytes_cp);
                }
            }

            if (maybe_memo) |memo_item| {
                maybe_memo = null;
                self.memo_cache.?.insert(memo_item) catch return error.OutOfMemory;
            }
            return final_slot;
        }

        // Rewind dead frame-local stack `BumpArena` bytes on non-memoized calls when zero pointers escaped:
        const can_consider_frame_rewind = !has_escaped_frame_alloc and
            !has_frame_heap_alloc and
            !has_persistent_nonstack_alloc and
            self.live_heap_allocs == heap_cp and
            self.context_op_counter == ctx_op_cp and
            self.coro_op_counter == coro_op_cp and
            self.vaddr_spans.items.len == vaddr_cp and
            self.task_nodes.items.len == task_cp and
            self.timeout_states.items.len == timeout_cp and
            self.park_states.items.len == park_cp and
            self.tls_scratch_alloc == tls_scratch_cp and
            self.tls_alloc_state_alloc == tls_alloc_cp;
        if (can_consider_frame_rewind) {
            var is_frame_rewindable = false;
            switch (ret_repr) {
                .inline_scalar => is_frame_rewindable = true,
                .inline_ptr => {
                    const ret_aid = raw_ret_slot.sym_ptr.alloc_id;
                    is_frame_rewindable = ret_aid.domain() != .vm_alloc or
                        ret_aid == .null_ptr or
                        ret_aid.payloadIndex() < alloc_cp;
                },
                .by_value_snapshot => {
                    const ret_aid = raw_ret_slot.sym_ptr.alloc_id;
                    if (ret_aid.domain() == .vm_alloc and ret_aid != .null_ptr and
                        ret_aid.payloadIndex() < self.allocations.items.len)
                    {
                        var has_frame_prov = false;
                        for (self.allocations.items[ret_aid.payloadIndex()].provenance.items) |prov| {
                            if (prov.alloc_id.domain() == .vm_alloc and
                                prov.alloc_id != .null_ptr and
                                prov.alloc_id.payloadIndex() >= alloc_cp)
                            {
                                has_frame_prov = true;
                                break;
                            }
                        }
                        is_frame_rewindable = !has_frame_prov;
                    } else if (ret_aid.domain() == .rodata_blob or ret_aid.domain() == .string_lit) {
                        is_frame_rewindable = true;
                    }
                },
            }
            if (is_frame_rewindable) {
                if (ret_repr == .by_value_snapshot and
                    raw_ret_slot.sym_ptr.alloc_id.domain() == .vm_alloc and
                    raw_ret_slot.sym_ptr.alloc_id.payloadIndex() >= alloc_cp)
                {
                    const snap_cp = self.frame_arena.checkpoint();
                    defer self.frame_arena.restore(snap_cp);
                    const snap_idx = raw_ret_slot.sym_ptr.alloc_id.payloadIndex();
                    const snap_rec = &self.allocations.items[snap_idx];
                    const saved_align = snap_rec.align_log2;
                    const saved_is_mut = snap_rec.is_mutable;
                    const saved_offset = raw_ret_slot.sym_ptr.byte_offset;
                    const tmp_bytes = self.frame_arena.allocSlice(u8, snap_rec.bytes.len) catch
                        return error.OutOfMemory;
                    @memcpy(tmp_bytes, snap_rec.bytes);
                    const tmp_init = self.frame_arena.allocSlice(u64, snap_rec.init_mask.len) catch
                        return error.OutOfMemory;
                    @memcpy(tmp_init, snap_rec.init_mask);
                    const tmp_prov = self.frame_arena.allocSlice(
                        ProvenanceEntry,
                        snap_rec.provenance.items.len,
                    ) catch return error.OutOfMemory;
                    @memcpy(tmp_prov, snap_rec.provenance.items);

                    self.restoreVmArenaCheckpoint(arena_cp, alloc_cp, bytes_cp);

                    const fresh_id = try self.allocMemory(
                        tmp_bytes.len,
                        saved_align,
                        saved_is_mut,
                        false,
                        false,
                        0,
                        self.active_inst_span,
                    );
                    const fresh_rec = &self.allocations.items[fresh_id.payloadIndex()];
                    @memcpy(fresh_rec.bytes, tmp_bytes);
                    @memcpy(fresh_rec.init_mask, tmp_init);
                    if (tmp_prov.len > 0) {
                        fresh_rec.provenance.appendSlice(self.allocator, tmp_prov) catch return error.OutOfMemory;
                    }
                    return .{ .sym_ptr = .{ .alloc_id = fresh_id, .byte_offset = saved_offset } };
                }
                self.restoreVmArenaCheckpoint(arena_cp, alloc_cp, bytes_cp);
            }
        }

        return raw_ret_slot;
    }

    /// Allocates frame registers and local stack slots, runs the `MirBody` basic-block loop, and
    /// marks all frame-owned stack allocations dead (`is_live = false`) on exit (`E0506` UAF).
    fn executeStackFrame(
        self: *MirVm,
        body: *const MirBody,
        arg_slots: []const RegSlot,
        alias_places: []const SymbolicPtr,
        call_site_span: Span,
        alloc_cp: usize,
        has_escaped_out: *bool,
    ) VmEvalError!RegSlot {
        const frame_cp = self.frame_arena.checkpoint();
        defer self.frame_arena.restore(frame_cp);

        const reg_count = body.insts.len;
        const local_count = body.locals.items.len;

        const regs: []RegSlot = if (reg_count > 0)
            self.frame_arena.allocSlice(RegSlot, reg_count) catch return error.OutOfMemory
        else
            &.{};

        const local_ptrs: []SymbolicPtr = if (local_count > 0)
            self.frame_arena.allocSlice(SymbolicPtr, local_count) catch return error.OutOfMemory
        else
            &.{};
        if (local_ptrs.len > 0) @memset(local_ptrs, SymbolicPtr.NULL);

        const owned_stack_allocs: []ComptimeAllocId = if (local_count > 0)
            self.frame_arena.allocSlice(ComptimeAllocId, local_count) catch return error.OutOfMemory
        else
            &.{};
        if (owned_stack_allocs.len > 0) @memset(owned_stack_allocs, .none);

        // Identify which local slots are referenced by at least one `MirPlace`:
        const is_local_in_place: []bool = if (local_count > 0)
            self.frame_arena.allocSlice(bool, local_count) catch return error.OutOfMemory
        else
            &.{};
        if (is_local_in_place.len > 0) {
            is_local_in_place[0] = true;
            for (body.places.items) |pl_item| {
                if (pl_item.base < local_count) is_local_in_place[pl_item.base] = true;
            }
        }

        self.call_stack.append(self.allocator, .{
            .body = body,
            .regs = regs,
            .local_ptrs = local_ptrs,
            .owned_stack_allocs = owned_stack_allocs,
            .alloc_cp = alloc_cp,
            .call_site_span = call_site_span,
        }) catch return error.OutOfMemory;
        defer {
            var popped = self.call_stack.pop().?;
            has_escaped_out.* = popped.has_escaped_frame_alloc;
            for (popped.owned_stack_allocs) |owned_aid| {
                if (owned_aid != .none and owned_aid.domain() == .vm_alloc) {
                    const slot_i = owned_aid.payloadIndex();
                    if (slot_i > 0 and slot_i < self.allocations.items.len and self.allocations.items[slot_i].is_live) {
                        self.allocations.items[slot_i].is_live = false;
                        self.bytes_used -|= self.allocations.items[slot_i].bytes.len;
                    }
                }
            }
            for (popped.extra_stack_allocs.items) |extra_aid| {
                if (extra_aid != .none and extra_aid.domain() == .vm_alloc) {
                    const slot_i = extra_aid.payloadIndex();
                    if (slot_i > 0 and slot_i < self.allocations.items.len and self.allocations.items[slot_i].is_live) {
                        self.allocations.items[slot_i].is_live = false;
                        self.bytes_used -|= self.allocations.items[slot_i].bytes.len;
                    }
                }
            }
            popped.extra_stack_allocs.deinit(self.allocator);
        }

        var val_arg_cursor: usize = 0;
        var alias_arg_cursor: usize = 0;

        for (body.locals.items, 0..) |loc_decl, loc_i| {
            const is_param = loc_i >= 1 and loc_i <= body.param_count;
            if (is_param and (loc_decl.mode() == .inout_mode or loc_decl.mode() == .set_mode) and
                alias_arg_cursor < alias_places.len)
            {
                local_ptrs[loc_i] = alias_places[alias_arg_cursor];
                alias_arg_cursor += 1;
                continue;
            }

            if (!is_param and !is_local_in_place[loc_i]) continue;

            const lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                loc_decl.type_id,
                self.options.target_layout,
            );
            const unwrapped_loc = self.pool.unwrapUnderlyingType(loc_decl.type_id);
            const loc_node = self.pool.getNode(unwrapped_loc);
            const soa_cap: u32 = if (loc_node.tag == .soa_array_ty)
                (loc_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG)
            else
                0;
            const loc_span = self.resolveTokenSpan(body.file_id, loc_decl.origin_token);
            const stack_id = try self.allocMemory(
                lay.byte_size,
                lay.align_log2,
                true,
                true,
                false,
                soa_cap,
                loc_span,
            );
            local_ptrs[loc_i] = .{ .alloc_id = stack_id, .byte_offset = 0 };
            owned_stack_allocs[loc_i] = stack_id;

            if (is_param and val_arg_cursor < arg_slots.len) {
                if (loc_decl.mode() != .set_mode) {
                    try self.storeTypedSlotToMemory(
                        local_ptrs[loc_i],
                        loc_decl.type_id,
                        arg_slots[val_arg_cursor],
                    );
                }
                val_arg_cursor += 1;
                if (!loc_decl.flags().is_mut and
                    loc_decl.mode() != .inout_mode and
                    loc_decl.mode() != .set_mode)
                {
                    self.allocations.items[stack_id.payloadIndex()].is_mutable = false;
                }
            }
        }

        if (body.blocks.items.len == 0) return .{ .scalar_u64 = 0 };

        var cur_bb = MirBlockId.fromInt(0);

        while (true) {
            const frame_idx = self.call_stack.items.len - 1;
            self.call_stack.items[frame_idx].cur_bb = cur_bb;
            const bb_rec = body.blocks.items[cur_bb.asInt()];

            for (body.getBlockInsts(cur_bb)) |inst_val| {
                try self.tickStepBudget();
                if (inst_val.asInt() < body.origin_tokens.items.len) {
                    const tok = body.origin_tokens.items[inst_val.asInt()];
                    if (!tok.isNone()) {
                        self.active_inst_span = self.resolveTokenSpan(body.file_id, tok);
                    }
                }
                const inst_rec = body.getInst(inst_val);
                if (inst_rec.flags.is_abort_on_panic) self.abort_on_panic_depth += 1;
                defer if (inst_rec.flags.is_abort_on_panic) {
                    self.abort_on_panic_depth -= 1;
                };
                const res_slot = try self.evalInst(frame_idx, inst_val);
                self.call_stack.items[frame_idx].regs[inst_val.asInt()] = res_slot;
            }

            try self.tickStepBudget();
            const term = bb_rec.terminator;
            switch (term.kind) {
                .unreachable_term => {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "reached statically `unreachable` control-flow point during `comptime` evaluation",
                        "`unreachable` executed here",
                        null,
                    );
                },
                .trap => {
                    const is_abort_trap = (term.aux_u8 & mir.TRAP_ABORT_ON_PANIC_FLAG) != 0;
                    if (is_abort_trap) self.abort_on_panic_depth += 1;
                    defer if (is_abort_trap) {
                        self.abort_on_panic_depth -= 1;
                    };
                    const reason: MirTrapReason = @fromBackingInt(@intCast(@as(u2, @truncate(term.aux_u8))));
                    return switch (reason) {
                        .assertion_failed => if (self.abort_on_panic_depth > 0) blk: {
                            self.has_aborted_vacated_panic = true;
                            break :blk error.AbortedVacatedPanic;
                        } else error.CompileAssertionFailed,
                        .bounds_check => self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "bounds check failed during `comptime` evaluation",
                            "out-of-bounds access here",
                            null,
                        ),
                        .arithmetic_overflow => self.failWithTrap(
                            error.IntegerOverflow,
                            .e0502_integer_constant_overflow,
                            "integer overflow trapped during `comptime` evaluation",
                            "arithmetic trap here",
                            null,
                        ),
                        .unreachable_reached => self.failWithTrap(
                            error.ArithmeticTrap,
                            .e0507_comptime_arithmetic_trap,
                            "trap instruction executed during `comptime` evaluation",
                            "trap reached here",
                            null,
                        ),
                    };
                },
                .ret => {
                    if (term.cond_or_val != mir.NONE_U32) {
                        return self.call_stack.items[frame_idx].regs[term.cond_or_val];
                    }
                    return self.loadTypedSlotFromMemory(
                        self.call_stack.items[frame_idx].local_ptrs[0],
                        body.ret_ty,
                    );
                },
                .br => {
                    const edge = body.extra_edges.items[term.edge_start];
                    try self.transferEdgeArgs(frame_idx, edge);
                    cur_bb = edge.target_bb;
                },
                .cond_br => {
                    const cond_slot = self.call_stack.items[frame_idx].regs[term.cond_or_val];
                    const edge_offset: u32 = if ((cond_slot.scalar_u64 & 1) != 0) 0 else 1;
                    const edge = body.extra_edges.items[term.edge_start + edge_offset];
                    try self.transferEdgeArgs(frame_idx, edge);
                    cur_bb = edge.target_bb;
                },
                .switch_int => {
                    const discr_val = MirValueId.fromInt(term.cond_or_val);
                    const discr_ty = body.getInst(discr_val).type_id;
                    const discr_slot = self.call_stack.items[frame_idx].regs[term.cond_or_val];
                    const raw_bits = try self.readIntBitsFromSlot(discr_slot, discr_ty);
                    const int_info = resolveIntInfo(self.pool, discr_ty, self.options.target_layout);
                    const discr_i128: i128 = if (int_info != null and int_info.?.is_signed)
                        signExtendToI128(raw_bits, int_info.?.bits)
                    else
                        @bitCast(raw_bits);

                    var chosen_edge_idx: u32 = term.edge_start + term.edge_len - 1;
                    var case_i: u32 = 0;
                    while (case_i + 1 < term.edge_len) : (case_i += 1) {
                        const cand_edge = body.extra_edges.items[term.edge_start + case_i];
                        if (cand_edge.case_tag_idx < body.switch_values.items.len) {
                            if (body.switch_values.items[cand_edge.case_tag_idx] == discr_i128) {
                                chosen_edge_idx = term.edge_start + case_i;
                                break;
                            }
                        }
                    }
                    const chosen_edge = body.extra_edges.items[chosen_edge_idx];
                    try self.transferEdgeArgs(frame_idx, chosen_edge);
                    cur_bb = chosen_edge.target_bb;
                },
                .call => {
                    const call_site = body.calls.items[term.cond_or_val];
                    if (!call_site.origin_token.isNone()) {
                        self.active_inst_span = self.resolveTokenSpan(body.file_id, call_site.origin_token);
                    }
                    const call_span = self.active_inst_span;
                    if (call_site.is_abort_on_panic) self.abort_on_panic_depth += 1;
                    defer if (call_site.is_abort_on_panic) {
                        self.abort_on_panic_depth -= 1;
                    };
                    const ret_slot = try self.evalCallSite(frame_idx, call_site, call_span);

                    const normal_edge = body.extra_edges.items[term.edge_start];
                    const dst_params = body.getBlockParams(normal_edge.target_bb);
                    if (dst_params.len >= 1) {
                        self.call_stack.items[frame_idx].regs[dst_params[0].asInt()] = ret_slot;
                    }
                    cur_bb = normal_edge.target_bb;
                },
                .coro_suspend => {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`.await` suspension point executed outside async coroutine stepper",
                        "unexpected synchronous `.await` here",
                        null,
                    );
                },
            }
        }
    }

    /// Evaluates outgoing SSA edge arguments in parallel and assigns them to `edge.target_bb`'s `block_param`s.
    fn transferEdgeArgs(
        self: *MirVm,
        frame_idx: usize,
        edge: mir.MirOutgoingEdge,
    ) VmEvalError!void {
        if (edge.args_len == 0) return;
        const frame = &self.call_stack.items[frame_idx];
        const body = frame.body;
        const dst_params = body.getBlockParams(edge.target_bb);
        const assign_count = @min(dst_params.len, @as(usize, edge.args_len));
        if (assign_count == 0) return;

        var inline_buf: [32]RegSlot = undefined;
        if (assign_count <= inline_buf.len) {
            for (0..assign_count) |param_i| {
                const arg_raw = body.extra_args.items[edge.args_start + param_i];
                inline_buf[param_i] = frame.regs[arg_raw];
            }
            for (0..assign_count) |param_i| {
                frame.regs[dst_params[param_i].asInt()] = inline_buf[param_i];
            }
            return;
        }

        const edge_cp = self.frame_arena.checkpoint();
        defer self.frame_arena.restore(edge_cp);
        const overflow_buf = self.frame_arena.allocSlice(RegSlot, assign_count) catch return error.OutOfMemory;
        for (0..assign_count) |param_i| {
            const arg_raw = body.extra_args.items[edge.args_start + param_i];
            overflow_buf[param_i] = frame.regs[arg_raw];
        }
        for (0..assign_count) |param_i| {
            frame.regs[dst_params[param_i].asInt()] = overflow_buf[param_i];
        }
    }

    /// Resolves and invokes a direct, indirect, or closure `MirCallSite` (`E0503` on `extern` FFI).
    fn evalCallSite(
        self: *MirVm,
        frame_idx: usize,
        call_site: mir.MirCallSite,
        call_span: Span,
    ) VmEvalError!RegSlot {
        const caller_body = self.call_stack.items[frame_idx].body;

        var inline_vals: [16]RegSlot = undefined;
        var inline_val_len: usize = 0;
        var overflow_vals: std.ArrayListUnmanaged(RegSlot) = .empty;
        defer overflow_vals.deinit(self.allocator);

        var inline_aliases: [16]SymbolicPtr = undefined;
        var inline_alias_len: usize = 0;
        var overflow_aliases: std.ArrayListUnmanaged(SymbolicPtr) = .empty;
        defer overflow_aliases.deinit(self.allocator);

        // Resolve target callable and optional closure environment captures first:
        var callable_idx: ?u32 = null;
        if (!call_site.direct_def_id.isNone() or !call_site.direct_symbol.isNone()) {
            callable_idx = try self.resolveSpecializedOrRegularCallable(frame_idx, call_site);
        } else {
            const callee_slot = self.call_stack.items[frame_idx].regs[call_site.callee_val.asInt()];
            const callee_ty = self.pool.unwrapUnderlyingType(
                caller_body.getInst(call_site.callee_val).type_id,
            );
            if (callee_slot.sym_ptr.alloc_id.isFnAddr()) {
                callable_idx = callee_slot.sym_ptr.alloc_id.payloadIndex();
            } else if (self.pool.getNode(callee_ty).tag == .closure_ty and
                (callee_slot.sym_ptr.alloc_id.domain() == .vm_alloc or
                    callee_slot.sym_ptr.alloc_id.domain() == .rodata_blob))
            {
                const clos_ptr = callee_slot.sym_ptr;
                const fn_ptr = try self.readPointerAt(
                    try self.advanceSymbolicPtr(clos_ptr, self.options.target_layout.ptr_byte_size),
                    self.options.target_layout.ptr_align_log2,
                );
                if (!fn_ptr.alloc_id.isFnAddr()) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "corrupted closure target function pointer at `comptime`",
                        "invalid closure function handle",
                        null,
                    );
                }
                callable_idx = fn_ptr.alloc_id.payloadIndex();
                const target_entry = self.callables.items[callable_idx.?];
                if (target_entry.body) |closure_body| {
                    const capture_count = closure_body.param_count -| call_site.args_len;
                    if (capture_count > 0) {
                        const cap_env_ptr = try self.readPointerAt(
                            clos_ptr,
                            self.options.target_layout.ptr_align_log2,
                        );
                        var cur_off: u64 = 0;
                        for (0..capture_count) |cap_i| {
                            const cap_ty = closure_body.locals.items[1 + cap_i].type_id;
                            const cap_lay = type_system.computeTypeLayoutWithPool(
                                self.pool,
                                self.sym_table,
                                cap_ty,
                                self.options.target_layout,
                            );
                            const pushed_slot: RegSlot = if (cap_lay.byte_size == 0)
                                .{ .scalar_u64 = 0 }
                            else blk_cap: {
                                cur_off = std.mem.alignForward(u64, cur_off, @max(@as(u64, cap_lay.align_bytes), 1));
                                const cap_ptr = try self.advanceSymbolicPtr(cap_env_ptr, cur_off);
                                const loaded_cap = try self.loadTypedSlotFromMemory(cap_ptr, cap_ty);
                                cur_off += cap_lay.byte_size;
                                break :blk_cap loaded_cap;
                            };
                            if (overflow_vals.items.len == 0 and inline_val_len < inline_vals.len) {
                                inline_vals[inline_val_len] = pushed_slot;
                                inline_val_len += 1;
                            } else {
                                if (overflow_vals.items.len == 0 and inline_val_len > 0) {
                                    overflow_vals.appendSlice(
                                        self.allocator,
                                        inline_vals[0..inline_val_len],
                                    ) catch return error.OutOfMemory;
                                }
                                overflow_vals.append(self.allocator, pushed_slot) catch return error.OutOfMemory;
                            }
                        }
                    }
                }
            } else {
                return self.failWithTrap(
                    error.InvalidPointer,
                    .e0506_comptime_invalid_pointer,
                    "indirect call through null or non-function pointer during `comptime` evaluation",
                    "invalid indirect callee pointer",
                    null,
                );
            }
        }

        const fn_idx = callable_idx.?;
        if (fn_idx == VM_BUILTIN_WAKER_FN_IDX) {
            if (call_site.args_len >= 1 and call_site.args_start < caller_body.extra_args.items.len) {
                const arg0_vid = caller_body.extra_args.items[call_site.args_start];
                const data_slot = self.call_stack.items[frame_idx].regs[arg0_vid];
                if (data_slot.sym_ptr.byte_offset >= 1) {
                    const woken_item: u32 = @intCast(data_slot.sym_ptr.byte_offset - 1);
                    if (woken_item >= 1 and woken_item - 1 < self.task_nodes.items.len) {
                        self.task_nodes.items[woken_item - 1].is_parked_on_join = false;
                    }
                    self.exec_waker_inbox.append(self.allocator, woken_item) catch return error.OutOfMemory;
                }
            }
            return .{ .scalar_u64 = 0 };
        }
        if (fn_idx == ALLOC_PAYLOAD_MASK - 1) {
            return self.failWithTrap(
                error.UnresolvedCallee,
                .e0503_forbidden_comptime_operation,
                "target function body is unavailable for `comptime` execution",
                "cannot resolve `comptime` callee body here",
                null,
            );
        }
        if (fn_idx >= self.callables.items.len) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "out-of-range callable table index at `comptime`",
                "invalid callable handle",
                null,
            );
        }
        const entry = self.callables.items[fn_idx];
        if (entry.is_extern) {
            if (self.options.is_oracle_runtime_mode and self.isStdCoreCallable(entry)) {
                if (try mir_vm_sys_shim.tryEvalStdCoreExternCall(
                    self,
                    frame_idx,
                    entry,
                    call_site,
                    call_span,
                )) |ext_slot| {
                    return ext_slot;
                }
            }
            return self.failWithTrap(
                error.ForbiddenOperation,
                .e0503_forbidden_comptime_operation,
                "cannot call `extern` FFI function during `comptime` evaluation",
                "`extern` FFI call is forbidden at `comptime`",
                null,
            );
        }
        const target_body = entry.body orelse {
            return self.failWithTrap(
                error.ForbiddenOperation,
                .e0503_forbidden_comptime_operation,
                "callee has no `MIR` body for `comptime` execution",
                "missing callee body",
                null,
            );
        };

        var unaligned_bounces: std.ArrayListUnmanaged(UnalignedBounceWriteback) = .empty;
        defer {
            for (unaligned_bounces.items) |wb| {
                const slot_idx = wb.bounce_ptr.alloc_id.payloadIndex();
                if (slot_idx > 0 and slot_idx < self.allocations.items.len) {
                    self.allocations.items[slot_idx].is_live = false;
                }
            }
            unaligned_bounces.deinit(self.allocator);
        }

        // Evaluate arguments (preserving caller frame lookup across `evalPlace`):
        for (0..call_site.args_len) |arg_i| {
            const mode = caller_body.call_arg_modes.items[call_site.modes_start + arg_i];
            const word = caller_body.extra_args.items[call_site.args_start + arg_i];
            if (mode == .let_mode or mode == .sink_mode) {
                const arg_val = self.call_stack.items[frame_idx].regs[word];
                if (overflow_vals.items.len == 0 and inline_val_len < inline_vals.len) {
                    inline_vals[inline_val_len] = arg_val;
                    inline_val_len += 1;
                } else {
                    if (overflow_vals.items.len == 0 and inline_val_len > 0) {
                        overflow_vals.appendSlice(
                            self.allocator,
                            inline_vals[0..inline_val_len],
                        ) catch return error.OutOfMemory;
                    }
                    overflow_vals.append(self.allocator, arg_val) catch return error.OutOfMemory;
                }
            } else {
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(word),
                );
                switch (outcome) {
                    .memory_ptr => |mp| {
                        _ = try self.validateAccess(mp.ptr, 0, 0, true);
                        const pushed_alias: SymbolicPtr = if (mp.is_unaligned) blk_bounce: {
                            const bounce_lay = type_system.computeTypeLayoutWithPool(
                                self.pool,
                                self.sym_table,
                                mp.pointee_ty,
                                self.options.target_layout,
                            );
                            const bounce_id = try self.allocMemory(
                                bounce_lay.byte_size,
                                bounce_lay.align_log2,
                                true,
                                true,
                                false,
                                0,
                                call_span,
                            );
                            const bounce_ptr = SymbolicPtr{ .alloc_id = bounce_id, .byte_offset = 0 };
                            if (mode == .inout_mode and bounce_lay.byte_size > 0) {
                                try self.copyMemoryRange(bounce_ptr, mp.ptr, bounce_lay.byte_size, 0);
                            }
                            unaligned_bounces.append(self.allocator, .{
                                .orig_ptr = mp.ptr,
                                .bounce_ptr = bounce_ptr,
                                .byte_size = bounce_lay.byte_size,
                            }) catch return error.OutOfMemory;
                            break :blk_bounce bounce_ptr;
                        } else mp.ptr;
                        if (overflow_aliases.items.len == 0 and inline_alias_len < inline_aliases.len) {
                            inline_aliases[inline_alias_len] = pushed_alias;
                            inline_alias_len += 1;
                        } else {
                            if (overflow_aliases.items.len == 0 and inline_alias_len > 0) {
                                overflow_aliases.appendSlice(
                                    self.allocator,
                                    inline_aliases[0..inline_alias_len],
                                ) catch return error.OutOfMemory;
                            }
                            overflow_aliases.append(self.allocator, pushed_alias) catch return error.OutOfMemory;
                        }
                    },
                    .constant_usize => {
                        return self.failWithTrap(
                            error.InvalidPointer,
                            .e0506_comptime_invalid_pointer,
                            "cannot pass constant `.len` metadata as `inout` or `set` place",
                            "immutable length metadata projected here",
                            null,
                        );
                    },
                }
            }
        }

        const val_slice: []const RegSlot = if (overflow_vals.items.len > 0)
            overflow_vals.items
        else
            inline_vals[0..inline_val_len];
        const alias_slice: []const SymbolicPtr = if (overflow_aliases.items.len > 0)
            overflow_aliases.items
        else
            inline_aliases[0..inline_alias_len];

        const call_res = try self.invokeBodyInternal(target_body, val_slice, alias_slice, call_span);
        for (unaligned_bounces.items) |wb| {
            if (wb.byte_size > 0) {
                try self.copyMemoryRange(wb.orig_ptr, wb.bounce_ptr, wb.byte_size, 0);
            }
        }
        return call_res;
    }

    /// Evaluates a single `MirInst` inside `call_stack[frame_idx]`.
    fn evalInst(self: *MirVm, frame_idx: usize, inst_val: MirValueId) VmEvalError!RegSlot {
        const body = self.call_stack.items[frame_idx].body;
        const inst = body.getInst(inst_val);

        switch (inst.op) {
            .block_param => return self.call_stack.items[frame_idx].regs[inst_val.asInt()],
            .ghost_access_let,
            .ghost_access_inout,
            .ghost_access_set,
            .ghost_access_end,
            .ghost_storage_move,
            => return .{ .scalar_u64 = 0 },
            .ghost_storage_init => {
                const lid = inst.operands.lhs;
                if (lid > body.param_count and lid < self.call_stack.items[frame_idx].owned_stack_allocs.len) {
                    try self.ensureLocalStackAllocation(frame_idx, lid);
                }
                return .{ .scalar_u64 = 0 };
            },
            .ghost_storage_deinit => {
                const lid = inst.operands.lhs;
                if (lid > body.param_count and lid < self.call_stack.items[frame_idx].local_ptrs.len) {
                    const old_aid = self.call_stack.items[frame_idx].owned_stack_allocs[lid];
                    if (old_aid != .none and old_aid.domain() == .vm_alloc and old_aid != .null_ptr) {
                        const slot_idx = old_aid.payloadIndex();
                        if (slot_idx > 0 and slot_idx < self.allocations.items.len) {
                            self.allocations.items[slot_idx].is_live = false;
                        }
                    }
                    self.call_stack.items[frame_idx].owned_stack_allocs[lid] = .none;
                    self.call_stack.items[frame_idx].local_ptrs[lid] = SymbolicPtr.NULL;
                }
                return .{ .scalar_u64 = 0 };
            },
            .const_scalar => return self.evalConstScalar(body.consts.items[inst.operands.lhs], inst.type_id),
            .copy_val => return self.call_stack.items[frame_idx].regs[inst.operands.lhs],
            .bin_op => {
                const kind: BinOpKind = @fromBackingInt(@intCast(@as(u8, @truncate(inst.aux_u16))));
                return self.evalBinOp(
                    frame_idx,
                    kind,
                    MirValueId.fromInt(inst.operands.lhs),
                    MirValueId.fromInt(inst.operands.rhs),
                    inst.type_id,
                    inst.flags.is_dollar_sub,
                );
            },
            .unary_op => {
                const kind: UnaryOpKind = @fromBackingInt(@intCast(@as(u8, @truncate(inst.aux_u16))));
                return self.evalUnaryOp(
                    frame_idx,
                    kind,
                    MirValueId.fromInt(inst.operands.lhs),
                    inst.operands.rhs,
                    inst.type_id,
                    inst.flags.is_synthetic,
                );
            },
            .aggregate_make => {
                const kind: AggregateKind = @fromBackingInt(@intCast(@as(u8, @truncate(inst.aux_u16))));
                return self.evalAggregateMake(frame_idx, kind, inst);
            },
            .aggregate_extract => {
                const agg_val = MirValueId.fromInt(inst.operands.lhs);
                const agg_ty = body.getInst(agg_val).type_id;
                const agg_slot = self.call_stack.items[frame_idx].regs[agg_val.asInt()];
                return self.evalAggregateExtract(agg_slot, agg_ty, inst.operands.rhs, inst.type_id);
            },
            .aggregate_insert => {
                const agg_val = MirValueId.fromInt(inst.operands.lhs);
                const agg_ty = body.getInst(agg_val).type_id;
                const agg_slot = self.call_stack.items[frame_idx].regs[agg_val.asInt()];
                const ordinal = body.extra_args.items[inst.operands.rhs];
                const new_elem_val = body.extra_args.items[inst.operands.rhs + 1];
                const new_elem_slot = self.call_stack.items[frame_idx].regs[new_elem_val];
                return self.evalAggregateInsert(agg_slot, agg_ty, ordinal, new_elem_slot);
            },
            .bitfield_extract => {
                const spec = BitSpec.fromU32(inst.operands.rhs);
                const src_val = MirValueId.fromInt(inst.operands.lhs);
                const src_ty = body.getInst(src_val).type_id;
                const src_slot = self.call_stack.items[frame_idx].regs[src_val.asInt()];
                var eff_src_ty = self.pool.unwrapUnderlyingType(src_ty);
                if (!eff_src_ty.isPrimitiveOrSentinel() and self.pool.getNode(eff_src_ty).tag == .bit_field_ty) {
                    eff_src_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(eff_src_ty).lhs));
                }
                if (!eff_src_ty.isPrimitiveOrSentinel() and self.pool.getNode(eff_src_ty).tag == .array_ty) {
                    const arr_len: u32 = self.pool.getNode(eff_src_ty).rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    const bit_start: u32 = spec.fullBitOffset();
                    const start_byte: u32 = bit_start / 8;
                    const end_byte: u32 = @min((bit_start + @as(u32, spec.bit_width) + 7) / 8, arr_len);
                    const span_len: usize = if (end_byte > start_byte) @intCast(end_byte - start_byte) else 0;
                    const intra_bit: u8 = @intCast(bit_start % 8);
                    var span_buf: [17]u8 = @splat(0);
                    if (span_len > 0) {
                        try self.readScalarBytes(
                            try self.advanceSymbolicPtr(src_slot.sym_ptr, start_byte),
                            0,
                            span_buf[0..span_len],
                        );
                    }
                    var accum: u128 = 0;
                    for (0..span_len) |byte_k| {
                        if (byte_k == 0) {
                            accum |= @as(u128, span_buf[0]) >> @intCast(intra_bit);
                        } else {
                            accum |= @as(u128, span_buf[byte_k]) << @intCast(byte_k * 8 - intra_bit);
                        }
                    }
                    const extracted_arr = maskToBitsU128(accum, spec.bit_width);
                    if (spec.is_signed) {
                        const sext_arr = signExtendToI128(extracted_arr, spec.bit_width);
                        return self.makeIntSlot(inst.type_id, @bitCast(sext_arr));
                    }
                    return self.makeIntSlot(inst.type_id, extracted_arr);
                }
                const src_bits = try self.readIntBitsFromSlot(src_slot, src_ty);
                const shifted = if (spec.bit_offset < 128)
                    src_bits >> @intCast(spec.bit_offset)
                else
                    0;
                const extracted = maskToBitsU128(shifted, spec.bit_width);
                if (spec.is_signed) {
                    const sext = signExtendToI128(extracted, spec.bit_width);
                    return self.makeIntSlot(inst.type_id, @bitCast(sext));
                }
                return self.makeIntSlot(inst.type_id, extracted);
            },
            .bitfield_insert => {
                const spec = BitSpec.fromU32(inst.operands.rhs);
                const back_val = MirValueId.fromInt(body.extra_args.items[inst.operands.lhs]);
                const ins_val = MirValueId.fromInt(body.extra_args.items[inst.operands.lhs + 1]);
                const back_ty = body.getInst(back_val).type_id;
                const ins_ty = body.getInst(ins_val).type_id;
                const back_slot = self.call_stack.items[frame_idx].regs[back_val.asInt()];
                const ins_bits = maskToBitsU128(
                    try self.readIntBitsFromSlot(
                        self.call_stack.items[frame_idx].regs[ins_val.asInt()],
                        ins_ty,
                    ),
                    spec.bit_width,
                );
                var eff_back_ty = self.pool.unwrapUnderlyingType(back_ty);
                if (!eff_back_ty.isPrimitiveOrSentinel() and self.pool.getNode(eff_back_ty).tag == .bit_field_ty) {
                    eff_back_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(eff_back_ty).lhs));
                }
                if (!eff_back_ty.isPrimitiveOrSentinel() and self.pool.getNode(eff_back_ty).tag == .array_ty) {
                    const arr_len: u32 = self.pool.getNode(eff_back_ty).rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    const snap = try self.allocSnapshotForType(eff_back_ty, false);
                    if (arr_len > 0) {
                        try self.copyMemoryRange(snap, back_slot.sym_ptr, arr_len, 0);
                    }
                    const bit_start: u32 = spec.fullBitOffset();
                    const bit_end: u32 = bit_start + @as(u32, spec.bit_width);
                    const start_byte: u32 = bit_start / 8;
                    const end_byte: u32 = @min((bit_end + 7) / 8, arr_len);
                    if (end_byte > start_byte) {
                        const span_len: usize = @intCast(end_byte - start_byte);
                        var span_buf: [17]u8 = @splat(0);
                        const span_ptr = try self.advanceSymbolicPtr(snap, start_byte);
                        try self.readScalarBytes(span_ptr, 0, span_buf[0..span_len]);
                        for (0..span_len) |byte_k| {
                            const byte_idx: u32 = start_byte + @as(u32, @intCast(byte_k));
                            const bit_lo: u8 = if (bit_start > byte_idx * 8) @intCast(bit_start - byte_idx * 8) else 0;
                            const bit_hi: u8 = if (bit_end < byte_idx * 8 + 8) @intCast(bit_end - byte_idx * 8) else 8;
                            const byte_mask: u8 = @intCast(((@as(u16, 1) << @intCast(bit_hi - bit_lo)) - 1) << @intCast(bit_lo));
                            const ins_shift: u7 = @intCast((byte_idx * 8 + bit_lo) - bit_start);
                            const piece_u8: u8 = (@as(u8, @truncate(ins_bits >> ins_shift)) << @intCast(bit_lo)) & byte_mask;
                            span_buf[byte_k] = (span_buf[byte_k] & ~byte_mask) | piece_u8;
                        }
                        try self.writeScalarBytes(span_ptr, 0, span_buf[0..span_len]);
                    }
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                const back_bits = try self.readIntBitsFromSlot(back_slot, back_ty);
                const width_mask = if (spec.bit_width >= 128)
                    std.math.maxInt(u128)
                else
                    (@as(u128, 1) << @intCast(spec.bit_width)) - 1;
                const shifted_mask = width_mask << @intCast(spec.bit_offset);
                const updated = (back_bits & ~shifted_mask) | (ins_bits << @intCast(spec.bit_offset));
                return self.makeIntSlot(inst.type_id, updated);
            },
            .fn_addr => {
                const target_def = DefId.fromInt(inst.operands.lhs);
                const target_sym = SymbolIndex.fromInt(inst.operands.rhs);
                if (!target_sym.isNone() and target_sym.asInt() < self.sym_table.symbols.items.len) {
                    const sym_kind = self.sym_table.getSymbol(target_sym).kind;
                    if (sym_kind == .const_sym) {
                        if (self.options.compiler_db) |db| {
                            const loaded_slot = try db.loadEvaluatedConstInVm(self, target_def, inst.type_id);
                            try self.recordObservedQueryDep(query_db.QueryKey.forDef(.eval_comptime_def, target_def));
                            return loaded_slot;
                        }
                        const const_fn_idx = try self.resolveOrLoadCallable(target_def, target_sym);
                        if (self.callables.items[const_fn_idx].body) |const_body| {
                            return self.invokeBodyInternal(const_body, &.{}, &.{}, self.active_inst_span);
                        }
                        return error.UnresolvedCallee;
                    } else if (sym_kind == .struct_sym) {
                        const eff_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                        if (!eff_ty.isPrimitiveOrSentinel() and self.pool.getNode(eff_ty).tag == .struct_ty) {
                            const snap = try self.allocSnapshotForType(eff_ty, false);
                            self.sealSnapshot(snap);
                            return .{ .sym_ptr = snap };
                        }
                    }
                }
                const fn_idx = (try self.tryResolveOrLoadCallable(target_def, target_sym)) orelse
                    (ALLOC_PAYLOAD_MASK - 1);
                return .{
                    .sym_ptr = .{
                        .alloc_id = ComptimeAllocId.fromFnIndex(fn_idx),
                        .byte_offset = 0,
                    },
                };
            },
            .place_load => {
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(inst.operands.lhs),
                );
                return switch (outcome) {
                    .constant_usize => |len_val| self.makeIntSlot(inst.type_id, len_val),
                    .memory_ptr => |mp| self.loadTypedSlotFromMemoryAligned(mp.ptr, inst.type_id, mp.is_unaligned),
                };
            },
            .place_store => {
                const rhs_slot = self.call_stack.items[frame_idx].regs[inst.operands.rhs];
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(inst.operands.lhs),
                );
                switch (outcome) {
                    .memory_ptr => |mp| {
                        try self.storeTypedSlotToMemoryAligned(mp.ptr, mp.pointee_ty, rhs_slot, mp.is_unaligned);
                    },
                    .constant_usize => {
                        return self.failWithTrap(
                            error.InvalidPointer,
                            .e0506_comptime_invalid_pointer,
                            "cannot overwrite immutable `.len` slice property at `comptime`",
                            "attempted store to `.len`",
                            null,
                        );
                    },
                }
                return .{ .scalar_u64 = 0 };
            },
            .place_discriminant => {
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(inst.operands.lhs),
                );
                const mp = outcome.memory_ptr;
                const tag_ord = try self.readSumDiscriminantAt(mp.ptr, mp.pointee_ty);
                return self.makeIntSlot(inst.type_id, tag_ord);
            },
            .place_set_discrim => {
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(inst.operands.lhs),
                );
                const mp = outcome.memory_ptr;
                try self.writeSumDiscriminantAt(mp.ptr, mp.pointee_ty, inst.operands.rhs);
                return .{ .scalar_u64 = 0 };
            },
            .place_addr => {
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(inst.operands.lhs),
                );
                const mem_ptr = outcome.memory_ptr;
                const is_raw_addr = inst.operands.rhs >= 2;
                const is_mut_addr = (inst.operands.rhs == 1 or inst.operands.rhs == 3);
                const src_node = self.pool.getNode(self.pool.unwrapUnderlyingType(mem_ptr.pointee_ty));
                if (src_node.tag == .slice_ty or src_node.tag == .soa_slice_ty) {
                    _ = try self.validateAccess(mem_ptr.ptr, 0, 0, false);
                    if (is_mut_addr and !is_raw_addr) {
                        const fat_slice = try self.readFatSliceParts(mem_ptr.ptr);
                        if (fat_slice.elem_len > 0) {
                            _ = try self.validateAccess(fat_slice.data_ptr, 0, 0, true);
                        }
                    } else if (is_mut_addr) {
                        _ = try self.validateAccess(mem_ptr.ptr, 0, 0, true);
                    }
                } else {
                    _ = try self.validateAccess(mem_ptr.ptr, 0, 0, is_mut_addr);
                }
                const res_unwrapped = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_node = self.pool.getNode(res_unwrapped);
                if (self.pool.getSliceRefInner(res_unwrapped)) |dst_slice_ty| {
                    if (src_node.tag == .slice_ty or src_node.tag == .soa_slice_ty) {
                        return self.loadTypedSlotFromMemory(mem_ptr.ptr, dst_slice_ty);
                    }
                    if (src_node.tag == .array_ty or src_node.tag == .soa_array_ty) {
                        const arr_len: u64 = src_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        return self.makeFatSliceSlot(dst_slice_ty, mem_ptr.ptr, arr_len);
                    }
                }
                if (self.pool.isDynTraitPointee(res_unwrapped) and src_node.tag == .dyn_trait_ty) {
                    return self.loadTypedSlotFromMemory(mem_ptr.ptr, res_unwrapped);
                }
                if (res_node.tag == .slice_ty or res_node.tag == .soa_slice_ty) {
                    if (src_node.tag == .slice_ty or src_node.tag == .soa_slice_ty) {
                        return .{ .sym_ptr = mem_ptr.ptr };
                    }
                    const arr_len: u64 = src_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    return self.makeFatSliceSlot(inst.type_id, mem_ptr.ptr, arr_len);
                }
                if (res_node.tag == .raw_ptr_ty) {
                    const dst_pointee = self.pool.unwrapUnderlyingType(TypeId.fromInt(res_node.lhs));
                    const dst_pointee_tag = self.pool.getNode(dst_pointee).tag;
                    if ((dst_pointee_tag == .slice_ty or dst_pointee_tag == .soa_slice_ty) and
                        (src_node.tag == .array_ty or src_node.tag == .soa_array_ty))
                    {
                        const arr_len: u64 = src_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        return self.makeFatSliceSlot(dst_pointee, mem_ptr.ptr, arr_len);
                    }
                }
                return .{ .sym_ptr = mem_ptr.ptr };
            },
            .soa_column_slice => {
                const outcome = try self.evalPlace(
                    frame_idx,
                    PlaceId.fromInt(inst.operands.lhs),
                );
                var base_ptr = outcome.memory_ptr.ptr;
                var base_ty = outcome.memory_ptr.pointee_ty;
                const maybe_ref = self.pool.getNode(base_ty);
                if ((maybe_ref.tag == .ref_ty or maybe_ref.tag == .mut_ref_ty or maybe_ref.tag == .raw_ptr_ty) and
                    !self.pool.isSliceRefType(base_ty))
                {
                    base_ptr = try self.readPointerAt(base_ptr, self.options.target_layout.ptr_align_log2);
                    base_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(maybe_ref.lhs));
                } else if (self.pool.getSliceRefInner(base_ty)) |inner_sl| {
                    base_ty = inner_sl;
                }
                const soa_node = self.pool.getNode(base_ty);
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(soa_node.lhs));
                if (soa_node.tag == .soa_array_ty) {
                    const cap: u32 = soa_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    const col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        inst.operands.rhs,
                        cap,
                        self.options.target_layout,
                    ) orelse return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "invalid `#soa` column slice ordinal at `comptime`",
                        "invalid `#soa` column",
                        null,
                    );
                    const col_ptr = try self.advanceSymbolicPtr(base_ptr, col.column_byte_offset);
                    return self.makeFatSliceSlot(inst.type_id, col_ptr, cap);
                } else if (soa_node.tag == .soa_vec_ty) {
                    const hdr = try self.readSoaVecHeader(base_ptr);
                    const col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        inst.operands.rhs,
                        hdr.cap,
                        self.options.target_layout,
                    ) orelse return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "invalid `#soa Vec` column ordinal at `comptime`",
                        "invalid `#soa Vec` column",
                        null,
                    );
                    const col_ptr = if (hdr.cap == 0 or hdr.data_ptr.alloc_id.isNullOrNone())
                        SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                    else
                        try self.advanceSymbolicPtr(hdr.data_ptr, col.column_byte_offset);
                    const res_unwrapped = self.pool.unwrapUnderlyingType(inst.type_id);
                    const res_node = self.pool.getNode(res_unwrapped);
                    const slice_ty = if (res_node.tag == .ref_ty or res_node.tag == .mut_ref_ty)
                        self.pool.unwrapUnderlyingType(TypeId.fromInt(res_node.lhs))
                    else
                        res_unwrapped;
                    return self.makeFatSliceSlot(slice_ty, col_ptr, hdr.len);
                } else {
                    const soa_parts = try self.readSoaSliceParts(base_ptr);
                    const backing_cap: u32 = @truncate(soa_parts.stride);
                    const col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        inst.operands.rhs,
                        backing_cap,
                        self.options.target_layout,
                    ) orelse return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "invalid `#soa` slice column ordinal at `comptime`",
                        "invalid `#soa` column",
                        null,
                    );
                    const field_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        col.field_ty,
                        self.options.target_layout,
                    );
                    const elem_byte_off = try self.mulOffsetChecked(soa_parts.elem_off, field_lay.byte_size);
                    const col_ptr = if (soa_parts.elem_len == 0 or backing_cap == 0 or
                        soa_parts.data_ptr.alloc_id.isNullOrNone())
                        SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                    else
                        try self.advanceSymbolicPtr(soa_parts.data_ptr, col.column_byte_offset + elem_byte_off);
                    return self.makeFatSliceSlot(inst.type_id, col_ptr, soa_parts.elem_len);
                }
            },
            .intrinsic_op => {
                const intr_kind: MirIntrinsicKind = @fromBackingInt(inst.aux_u16);
                return self.evalIntrinsicOp(frame_idx, intr_kind, inst);
            },
        }
    }

    /// Materializes a `MirConst` into a typed `RegSlot`.
    fn evalConstScalar(self: *MirVm, mir_const: mir.MirConst, raw_ty: TypeId) VmEvalError!RegSlot {
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        switch (mir_const) {
            .unit_val => {
                if (ty != .unit_ty and
                    classifyValueRepr(self.pool, self.sym_table, ty, self.options.target_layout) == .by_value_snapshot)
                {
                    const snap = try self.allocSnapshotForType(ty, true);
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                return .{ .scalar_u64 = 0 };
            },
            .bool_val => |flag| return .{ .scalar_u64 = @intFromBool(flag) },
            .char_val => |cp| return .{ .scalar_u64 = cp },
            .int_val => |int_v| {
                if (int_v == 0 and ty != .i128_ty and ty != .u128_ty and
                    classifyValueRepr(self.pool, self.sym_table, ty, self.options.target_layout) == .by_value_snapshot)
                {
                    const snap = try self.allocSnapshotForType(ty, true);
                    if (self.pool.isDynTraitPointee(ty)) {
                        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                        const ptr_align = self.options.target_layout.ptr_align_log2;
                        try self.writePointerAt(snap, ptr_align, SymbolicPtr.NULL);
                        try self.writePointerAt(try self.advanceSymbolicPtr(snap, ptr_width), ptr_align, SymbolicPtr.NULL);
                    }
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                return self.makeIntSlot(ty, @bitCast(int_v));
            },
            .float_val => |flt_v| {
                if (ty == .f32_ty) return packF32Slot(@floatCast(flt_v));
                return .{ .scalar_f64 = canonicalizeF64(flt_v) };
            },
            .str_val => |sym_id| {
                const text = self.interner.get(sym_id);
                const rodata_id = self.rodata_pool.internNullTerminated(text) catch return error.OutOfMemory;
                return self.makeFatSliceSlot(
                    ty,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    text.len,
                );
            },
            .bytes_val => |sym_id| {
                const bytes = self.interner.get(sym_id);
                const data_ptr = SymbolicPtr{
                    .alloc_id = ComptimeAllocId.fromStringId(sym_id),
                    .byte_offset = 0,
                };
                const ty_node = self.pool.getNode(ty);
                if (ty_node.tag == .array_ty) {
                    const snap = try self.allocSnapshotForType(ty, true);
                    if (bytes.len > 0) {
                        const arr_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            ty,
                            self.options.target_layout,
                        );
                        const copy_len: usize = @intCast(@min(@as(u64, bytes.len), arr_lay.byte_size));
                        try self.writeScalarBytes(snap, 0, bytes[0..copy_len]);
                    }
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                if ((ty_node.tag == .ref_ty or ty_node.tag == .raw_ptr_ty) and !self.pool.isSliceRefType(ty)) {
                    const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                    if (self.pool.getNode(pointee_ty).tag == .slice_ty) {
                        const slice_slot = try self.makeFatSliceSlot(pointee_ty, data_ptr, bytes.len);
                        const rodata_id = try self.promoteSnapshotToRodata(slice_slot.sym_ptr, pointee_ty);
                        return .{ .sym_ptr = .{ .alloc_id = rodata_id, .byte_offset = 0 } };
                    }
                    return .{ .sym_ptr = data_ptr };
                }
                return self.makeFatSliceSlot(ty, data_ptr, bytes.len);
            },
            .raw_blob => |rb| {
                const store = self.options.blob_store orelse {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`MirConst.raw_blob` executed without an attached `MirBlobStore`",
                        "missing `MirBlobStore` for `@embed_bytes` blob",
                        null,
                    );
                };
                const raw_bytes = store.getBytes(rb.blob_id) orelse {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "`MirConst.raw_blob` references out-of-range blob index",
                        "invalid `blob_id` here",
                        null,
                    );
                };
                const blob_aid = self.rodata_pool.internBlob(raw_bytes, &.{}, rb.align_log2) catch
                    return error.OutOfMemory;
                const data_ptr = SymbolicPtr{ .alloc_id = blob_aid, .byte_offset = 0 };
                const ty_node = self.pool.getNode(ty);
                if (ty_node.tag == .array_ty) {
                    const snap = try self.allocSnapshotForType(ty, true);
                    if (raw_bytes.len > 0) {
                        const arr_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            ty,
                            self.options.target_layout,
                        );
                        const copy_len: usize = @intCast(@min(@as(u64, raw_bytes.len), arr_lay.byte_size));
                        try self.writeScalarBytes(snap, 0, raw_bytes[0..copy_len]);
                    }
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                if ((ty_node.tag == .ref_ty or ty_node.tag == .raw_ptr_ty) and !self.pool.isSliceRefType(ty)) {
                    const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                    if (self.pool.getNode(pointee_ty).tag == .slice_ty) {
                        const slice_slot = try self.makeFatSliceSlot(pointee_ty, data_ptr, raw_bytes.len);
                        const rodata_id = try self.promoteSnapshotToRodata(slice_slot.sym_ptr, pointee_ty);
                        return .{ .sym_ptr = .{ .alloc_id = rodata_id, .byte_offset = 0 } };
                    }
                    return .{ .sym_ptr = data_ptr };
                }
                return self.makeFatSliceSlot(ty, data_ptr, raw_bytes.len);
            },
            .source_loc => |loc_const| {
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const file_bytes = self.interner.get(loc_const.file_sym);
                const fn_bytes = self.interner.get(loc_const.fn_sym);
                const file_aid = self.rodata_pool.internNullTerminated(file_bytes) catch
                    return error.OutOfMemory;
                const fn_aid = self.rodata_pool.internNullTerminated(fn_bytes) catch
                    return error.OutOfMemory;
                var desc_buf: [40]u8 = @splat(0);
                const desc_len: usize = if (ptr_width == 8) 40 else 24;
                if (ptr_width == 8) {
                    std.mem.writeInt(u64, desc_buf[8..16], file_bytes.len, .little);
                    std.mem.writeInt(u64, desc_buf[24..32], fn_bytes.len, .little);
                    std.mem.writeInt(u32, desc_buf[32..36], loc_const.line, .little);
                    std.mem.writeInt(u32, desc_buf[36..40], loc_const.col, .little);
                } else {
                    std.mem.writeInt(u32, desc_buf[4..8], @truncate(file_bytes.len), .little);
                    std.mem.writeInt(u32, desc_buf[12..16], @truncate(fn_bytes.len), .little);
                    std.mem.writeInt(u32, desc_buf[16..20], loc_const.line, .little);
                    std.mem.writeInt(u32, desc_buf[20..24], loc_const.col, .little);
                }
                const relocs = [2]RodataReloc{
                    .{ .byte_offset = 0, .target_alloc = file_aid },
                    .{ .byte_offset = ptr_width * 2, .target_alloc = fn_aid },
                };
                const loc_aid = self.rodata_pool.internBlob(
                    desc_buf[0..desc_len],
                    &relocs,
                    self.options.target_layout.ptr_align_log2,
                ) catch return error.OutOfMemory;
                return .{ .sym_ptr = .{ .alloc_id = loc_aid, .byte_offset = 0 } };
            },
        }
    }

    /// Reads the UTF-8 byte slice of a `str` or `[u8]` fat-slice `RegSlot`.
    pub fn readStrSlotBytes(self: *MirVm, slot: RegSlot) VmEvalError![]u8 {
        const fat = try self.readFatSliceParts(slot.sym_ptr);
        if (fat.elem_len == 0) return self.allocator.alloc(u8, 0) catch return error.OutOfMemory;
        if (fat.elem_len > self.options.mem_limit) {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "string slice length exceeds `comptime` memory budget",
                "oversized string slice",
                null,
            );
        }
        const len_usize: usize = @intCast(fat.elem_len);
        const out_buf = self.allocator.alloc(u8, len_usize) catch return error.OutOfMemory;
        errdefer self.allocator.free(out_buf);
        try self.readScalarBytes(fat.data_ptr, 0, out_buf);
        return out_buf;
    }

    /// Recursively evaluates structural equality between two typed `RegSlot` values (capped at depth 64).
    fn areTypedSlotsEqual(
        self: *MirVm,
        raw_ty: TypeId,
        lhs_slot: RegSlot,
        rhs_slot: RegSlot,
        depth: u32,
    ) VmEvalError!bool {
        if (depth > 64) return false;
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            ty,
            self.options.target_layout,
        );
        if (lay.byte_size == 0) return true;

        if (ty == .str_ty) {
            const lhs_bytes = try self.readStrSlotBytes(lhs_slot);
            defer self.allocator.free(lhs_bytes);
            const rhs_bytes = try self.readStrSlotBytes(rhs_slot);
            defer self.allocator.free(rhs_bytes);
            return std.mem.eql(u8, lhs_bytes, rhs_bytes);
        }
        if (ty == .f32_ty) {
            return unpackF32Slot(lhs_slot) == unpackF32Slot(rhs_slot);
        }
        if (ty == .f64_ty or ty == .untyped_float_ty) {
            return canonicalizeF64(lhs_slot.scalar_f64) == canonicalizeF64(rhs_slot.scalar_f64);
        }
        if (resolveIntInfo(self.pool, ty, self.options.target_layout) != null) {
            return (try self.readIntBitsFromSlot(lhs_slot, ty)) ==
                (try self.readIntBitsFromSlot(rhs_slot, ty));
        }
        if (ty == .fmt_spec_ty) {
            var lhs_buf: [8]u8 = undefined;
            var rhs_buf: [8]u8 = undefined;
            try self.readScalarBytes(lhs_slot.sym_ptr, 0, &lhs_buf);
            try self.readScalarBytes(rhs_slot.sym_ptr, 0, &rhs_buf);
            return std.mem.eql(u8, &lhs_buf, &rhs_buf);
        }
        if (ty == .source_loc_ty) {
            if (lhs_slot.sym_ptr.alloc_id == rhs_slot.sym_ptr.alloc_id and
                lhs_slot.sym_ptr.byte_offset == rhs_slot.sym_ptr.byte_offset)
            {
                return true;
            }
            if (lhs_slot.sym_ptr.alloc_id.isNullOrNone() or rhs_slot.sym_ptr.alloc_id.isNullOrNone()) {
                return false;
            }
            var ord: u32 = 0;
            while (ord < 4) : (ord += 1) {
                const field_info = computeSourceLocFieldOffsetAndType(
                    ord,
                    self.options.target_layout.ptr_byte_size,
                ).?;
                const lhs_f = try self.loadTypedSlotFromMemory(
                    try self.advanceSymbolicPtr(lhs_slot.sym_ptr, field_info.byte_offset),
                    field_info.field_ty,
                );
                const rhs_f = try self.loadTypedSlotFromMemory(
                    try self.advanceSymbolicPtr(rhs_slot.sym_ptr, field_info.byte_offset),
                    field_info.field_ty,
                );
                if (!(try self.areTypedSlotsEqual(field_info.field_ty, lhs_f, rhs_f, depth + 1))) {
                    return false;
                }
            }
            return true;
        }
        const repr = classifyValueRepr(self.pool, self.sym_table, ty, self.options.target_layout);
        if (repr == .inline_ptr) {
            return lhs_slot.sym_ptr.alloc_id == rhs_slot.sym_ptr.alloc_id and
                lhs_slot.sym_ptr.byte_offset == rhs_slot.sym_ptr.byte_offset;
        }

        const node = self.pool.getNode(ty);
        switch (node.tag) {
            .soa_vec_ty => {
                const lhs_hdr = try self.readSoaVecHeader(lhs_slot.sym_ptr);
                const rhs_hdr = try self.readSoaVecHeader(rhs_slot.sym_ptr);
                if (lhs_hdr.len != rhs_hdr.len) return false;
                if (lhs_hdr.len == 0) return true;
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                var col_ord: u32 = 0;
                while (true) : (col_ord += 1) {
                    const lhs_col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        col_ord,
                        lhs_hdr.cap,
                        self.options.target_layout,
                    ) orelse break;
                    const rhs_col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        col_ord,
                        rhs_hdr.cap,
                        self.options.target_layout,
                    ) orelse break;
                    const f_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        lhs_col.field_ty,
                        self.options.target_layout,
                    );
                    var elem_i: u64 = 0;
                    while (elem_i < lhs_hdr.len) : (elem_i += 1) {
                        const elem_off = try self.mulOffsetChecked(elem_i, f_lay.byte_size);
                        const lhs_e = try self.loadTypedSlotFromMemoryAligned(
                            try self.advanceSymbolicPtr(lhs_hdr.data_ptr, lhs_col.column_byte_offset + elem_off),
                            lhs_col.field_ty,
                            true,
                        );
                        const rhs_e = try self.loadTypedSlotFromMemoryAligned(
                            try self.advanceSymbolicPtr(rhs_hdr.data_ptr, rhs_col.column_byte_offset + elem_off),
                            rhs_col.field_ty,
                            true,
                        );
                        if (!(try self.areTypedSlotsEqual(lhs_col.field_ty, lhs_e, rhs_e, depth + 1))) {
                            return false;
                        }
                    }
                }
                return true;
            },
            .enum_ty, .optional_ty, .result_ty => {
                const lhs_tag = try self.readSumDiscriminantAt(lhs_slot.sym_ptr, ty);
                const rhs_tag = try self.readSumDiscriminantAt(rhs_slot.sym_ptr, ty);
                if (lhs_tag != rhs_tag) return false;
                const var_pay_ty = self.pool.unwrapUnderlyingType(
                    resolveVariantPayloadType(self.pool, self.sym_table, ty, lhs_tag),
                );
                const pay_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    var_pay_ty,
                    self.options.target_layout,
                );
                if (pay_lay.byte_size == 0) return true;
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    ty,
                    self.options.target_layout,
                );
                const lhs_pay = try self.loadTypedSlotFromMemoryAligned(
                    try self.advanceSymbolicPtr(lhs_slot.sym_ptr, sum_info.payload_offset),
                    var_pay_ty,
                    true,
                );
                const rhs_pay = try self.loadTypedSlotFromMemoryAligned(
                    try self.advanceSymbolicPtr(rhs_slot.sym_ptr, sum_info.payload_offset),
                    var_pay_ty,
                    true,
                );
                return self.areTypedSlotsEqual(var_pay_ty, lhs_pay, rhs_pay, depth + 1);
            },
            .struct_ty, .tuple_ty => {
                const is_packed_st = isPackedStructType(self.pool, self.sym_table, ty);
                var ord: u32 = 0;
                while (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    ord,
                    self.options.target_layout,
                )) |f_info| : (ord += 1) {
                    const lhs_f = try self.loadTypedSlotFromMemoryAligned(
                        try self.advanceSymbolicPtr(lhs_slot.sym_ptr, f_info.byte_offset),
                        f_info.field_ty,
                        is_packed_st,
                    );
                    const rhs_f = try self.loadTypedSlotFromMemoryAligned(
                        try self.advanceSymbolicPtr(rhs_slot.sym_ptr, f_info.byte_offset),
                        f_info.field_ty,
                        is_packed_st,
                    );
                    if (!(try self.areTypedSlotsEqual(f_info.field_ty, lhs_f, rhs_f, depth + 1))) {
                        return false;
                    }
                }
                return true;
            },
            .array_ty => {
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                const arr_len: u32 = node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                var elem_i: u32 = 0;
                while (elem_i < arr_len) : (elem_i += 1) {
                    const off = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                    const lhs_e = try self.loadTypedSlotFromMemoryAligned(
                        try self.advanceSymbolicPtr(lhs_slot.sym_ptr, off),
                        elem_ty,
                        true,
                    );
                    const rhs_e = try self.loadTypedSlotFromMemoryAligned(
                        try self.advanceSymbolicPtr(rhs_slot.sym_ptr, off),
                        elem_ty,
                        true,
                    );
                    if (!(try self.areTypedSlotsEqual(elem_ty, lhs_e, rhs_e, depth + 1))) {
                        return false;
                    }
                }
                return true;
            },
            .soa_array_ty => {
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                const cap: u32 = node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                var col_ord: u32 = 0;
                while (computeSoaColumnOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    col_ord,
                    cap,
                    self.options.target_layout,
                )) |col| : (col_ord += 1) {
                    const f_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        col.field_ty,
                        self.options.target_layout,
                    );
                    var elem_i: u32 = 0;
                    while (elem_i < cap) : (elem_i += 1) {
                        const off = col.column_byte_offset + (try self.mulOffsetChecked(elem_i, f_lay.byte_size));
                        const lhs_e = try self.loadTypedSlotFromMemoryAligned(
                            try self.advanceSymbolicPtr(lhs_slot.sym_ptr, off),
                            col.field_ty,
                            true,
                        );
                        const rhs_e = try self.loadTypedSlotFromMemoryAligned(
                            try self.advanceSymbolicPtr(rhs_slot.sym_ptr, off),
                            col.field_ty,
                            true,
                        );
                        if (!(try self.areTypedSlotsEqual(col.field_ty, lhs_e, rhs_e, depth + 1))) {
                            return false;
                        }
                    }
                }
                return true;
            },
            .slice_ty => {
                const lhs_fat = try self.readFatSliceParts(lhs_slot.sym_ptr);
                const rhs_fat = try self.readFatSliceParts(rhs_slot.sym_ptr);
                if (lhs_fat.elem_len != rhs_fat.elem_len) return false;
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                var elem_i: u64 = 0;
                while (elem_i < lhs_fat.elem_len) : (elem_i += 1) {
                    const off = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                    const lhs_e = try self.loadTypedSlotFromMemoryAligned(
                        try self.advanceSymbolicPtr(lhs_fat.data_ptr, off),
                        elem_ty,
                        true,
                    );
                    const rhs_e = try self.loadTypedSlotFromMemoryAligned(
                        try self.advanceSymbolicPtr(rhs_fat.data_ptr, off),
                        elem_ty,
                        true,
                    );
                    if (!(try self.areTypedSlotsEqual(elem_ty, lhs_e, rhs_e, depth + 1))) {
                        return false;
                    }
                }
                return true;
            },
            .soa_slice_ty => {
                const lhs_parts = try self.readSoaSliceParts(lhs_slot.sym_ptr);
                const rhs_parts = try self.readSoaSliceParts(rhs_slot.sym_ptr);
                if (lhs_parts.elem_len != rhs_parts.elem_len) return false;
                if (lhs_parts.elem_len == 0) return true;
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                const lhs_cap: u32 = @truncate(lhs_parts.stride);
                const rhs_cap: u32 = @truncate(rhs_parts.stride);
                var col_ord: u32 = 0;
                while (true) : (col_ord += 1) {
                    const lhs_col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        col_ord,
                        lhs_cap,
                        self.options.target_layout,
                    ) orelse break;
                    const rhs_col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        col_ord,
                        rhs_cap,
                        self.options.target_layout,
                    ) orelse break;
                    const f_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        lhs_col.field_ty,
                        self.options.target_layout,
                    );
                    const lhs_base_off = lhs_col.column_byte_offset +
                        try self.mulOffsetChecked(lhs_parts.elem_off, f_lay.byte_size);
                    const rhs_base_off = rhs_col.column_byte_offset +
                        try self.mulOffsetChecked(rhs_parts.elem_off, f_lay.byte_size);
                    var elem_i: u64 = 0;
                    while (elem_i < lhs_parts.elem_len) : (elem_i += 1) {
                        const elem_off = try self.mulOffsetChecked(elem_i, f_lay.byte_size);
                        const lhs_e = try self.loadTypedSlotFromMemoryAligned(
                            try self.advanceSymbolicPtr(lhs_parts.data_ptr, lhs_base_off + elem_off),
                            lhs_col.field_ty,
                            true,
                        );
                        const rhs_e = try self.loadTypedSlotFromMemoryAligned(
                            try self.advanceSymbolicPtr(rhs_parts.data_ptr, rhs_base_off + elem_off),
                            rhs_col.field_ty,
                            true,
                        );
                        if (!(try self.areTypedSlotsEqual(lhs_col.field_ty, lhs_e, rhs_e, depth + 1))) {
                            return false;
                        }
                    }
                }
                return true;
            },
            .closure_ty => {
                const ptr_align = self.options.target_layout.ptr_align_log2;
                const ptr_width = self.options.target_layout.ptr_byte_size;
                const lhs_env = try self.readPointerAt(lhs_slot.sym_ptr, ptr_align);
                const rhs_env = try self.readPointerAt(rhs_slot.sym_ptr, ptr_align);
                const lhs_fn = try self.readPointerAt(
                    try self.advanceSymbolicPtr(lhs_slot.sym_ptr, ptr_width),
                    ptr_align,
                );
                const rhs_fn = try self.readPointerAt(
                    try self.advanceSymbolicPtr(rhs_slot.sym_ptr, ptr_width),
                    ptr_align,
                );
                return lhs_fn.alloc_id == rhs_fn.alloc_id and lhs_fn.byte_offset == rhs_fn.byte_offset and
                    lhs_env.alloc_id == rhs_env.alloc_id and lhs_env.byte_offset == rhs_env.byte_offset;
            },
            else => return false,
        }
    }

    /// Evaluates a typed binary `BinOpKind` instruction (`E0502` on overflow, `E0507` on div-by-zero).
    fn evalBinOp(
        self: *MirVm,
        frame_idx: usize,
        kind: BinOpKind,
        lhs_val: MirValueId,
        rhs_val: MirValueId,
        res_ty: TypeId,
        is_dollar_sub: bool,
    ) VmEvalError!RegSlot {
        const body = self.call_stack.items[frame_idx].body;
        const lhs_slot = self.call_stack.items[frame_idx].regs[lhs_val.asInt()];
        const rhs_slot = self.call_stack.items[frame_idx].regs[rhs_val.asInt()];
        const op_ty = self.pool.unwrapUnderlyingType(body.getInst(lhs_val).type_id);

        // [1] String equality (`str == str`, `str != str`):
        if (op_ty == .str_ty and (kind == .eq or kind == .ne)) {
            const lhs_bytes = try self.readStrSlotBytes(lhs_slot);
            defer self.allocator.free(lhs_bytes);
            const rhs_bytes = try self.readStrSlotBytes(rhs_slot);
            defer self.allocator.free(rhs_bytes);
            const is_eq = std.mem.eql(u8, lhs_bytes, rhs_bytes);
            return .{ .scalar_u64 = @intFromBool(if (kind == .eq) is_eq else !is_eq) };
        }

        // [2] Pointer equality & same-allocation relational comparison:
        const op_repr = classifyValueRepr(self.pool, self.sym_table, op_ty, self.options.target_layout);
        if (op_repr == .inline_ptr) {
            const lp = lhs_slot.sym_ptr;
            const rp = rhs_slot.sym_ptr;
            if (kind == .eq or kind == .ne) {
                const is_same = lp.alloc_id == rp.alloc_id and lp.byte_offset == rp.byte_offset;
                return .{ .scalar_u64 = @intFromBool(if (kind == .eq) is_same else !is_same) };
            }
            if (lp.alloc_id != rp.alloc_id) {
                return self.failWithTrap(
                    error.ForbiddenOperation,
                    .e0503_forbidden_comptime_operation,
                    "cannot order pointers from distinct allocations during `comptime` evaluation",
                    "unrelated pointer comparison here",
                    null,
                );
            }
            const cmp_res = switch (kind) {
                .ult, .slt => lp.byte_offset < rp.byte_offset,
                .ule, .sle => lp.byte_offset <= rp.byte_offset,
                .ugt, .sgt => lp.byte_offset > rp.byte_offset,
                .uge, .sge => lp.byte_offset >= rp.byte_offset,
                else => false,
            };
            return .{ .scalar_u64 = @intFromBool(cmp_res) };
        }

        // [3] IEEE-754 floating-point arithmetic & comparisons (with deterministic quiet NaNs):
        if (op_ty == .f32_ty) {
            const lf = unpackF32Slot(lhs_slot);
            const rf = unpackF32Slot(rhs_slot);
            return switch (kind) {
                .fadd => packF32Slot(lf + rf),
                .fsub => packF32Slot(lf - rf),
                .fmul => packF32Slot(lf * rf),
                .fdiv => packF32Slot(lf / rf),
                .frem => packF32Slot(@rem(lf, rf)),
                .eq => .{ .scalar_u64 = @intFromBool(lf == rf) },
                .ne => .{ .scalar_u64 = @intFromBool(lf != rf) },
                .flt => .{ .scalar_u64 = @intFromBool(lf < rf) },
                .fle => .{ .scalar_u64 = @intFromBool(lf <= rf) },
                .fgt => .{ .scalar_u64 = @intFromBool(lf > rf) },
                .fge => .{ .scalar_u64 = @intFromBool(lf >= rf) },
                else => .{ .scalar_u64 = 0 },
            };
        }
        if (op_ty == .f64_ty or op_ty == .untyped_float_ty) {
            const lf = canonicalizeF64(lhs_slot.scalar_f64);
            const rf = canonicalizeF64(rhs_slot.scalar_f64);
            return switch (kind) {
                .fadd => .{ .scalar_f64 = canonicalizeF64(lf + rf) },
                .fsub => .{ .scalar_f64 = canonicalizeF64(lf - rf) },
                .fmul => .{ .scalar_f64 = canonicalizeF64(lf * rf) },
                .fdiv => .{ .scalar_f64 = canonicalizeF64(lf / rf) },
                .frem => .{ .scalar_f64 = canonicalizeF64(@rem(lf, rf)) },
                .eq => .{ .scalar_u64 = @intFromBool(lf == rf) },
                .ne => .{ .scalar_u64 = @intFromBool(lf != rf) },
                .flt => .{ .scalar_u64 = @intFromBool(lf < rf) },
                .fle => .{ .scalar_u64 = @intFromBool(lf <= rf) },
                .fgt => .{ .scalar_u64 = @intFromBool(lf > rf) },
                .fge => .{ .scalar_u64 = @intFromBool(lf >= rf) },
                else => .{ .scalar_u64 = 0 },
            };
        }

        // [4] Integer & boolean arithmetic, shifts, bitwise ops, and comparisons (`1..128` bits):
        const info = resolveIntInfo(self.pool, op_ty, self.options.target_layout) orelse {
            if (kind == .eq or kind == .ne) {
                const is_eq = try self.areTypedSlotsEqual(op_ty, lhs_slot, rhs_slot, 0);
                return .{ .scalar_u64 = @intFromBool(if (kind == .eq) is_eq else !is_eq) };
            }
            return .{ .scalar_u64 = 0 };
        };
        const rhs_ty = body.getInst(rhs_val).type_id;
        const rhs_info = resolveIntInfo(self.pool, rhs_ty, self.options.target_layout) orelse info;

        const lu = try self.readIntBitsFromSlot(lhs_slot, op_ty);
        const ru = try self.readIntBitsFromSlot(rhs_slot, rhs_ty);
        const ls = signExtendToI128(lu, info.bits);
        const rs = signExtendToI128(ru, rhs_info.bits);

        const max_u: u128 = if (info.bits >= 128)
            std.math.maxInt(u128)
        else
            (@as(u128, 1) << @intCast(info.bits)) - 1;
        const min_s: i128 = if (info.bits >= 128)
            std.math.minInt(i128)
        else
            -(@as(i128, 1) << @intCast(info.bits - 1));
        const max_s: i128 = if (info.bits >= 128)
            std.math.maxInt(i128)
        else
            (@as(i128, 1) << @intCast(info.bits - 1)) - 1;

        switch (kind) {
            .sadd_checked => {
                const ov = @addWithOverflow(ls, rs);
                if (ov[1] != 0 or ov[0] < min_s or ov[0] > max_s) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "signed integer addition overflowed during `comptime` evaluation",
                        "signed addition overflow here",
                        "use wrapping `+%` or saturating `+|` if modular arithmetic is intended",
                    );
                }
                return self.makeIntSlot(res_ty, @bitCast(ov[0]));
            },
            .uadd_checked => {
                const ov = @addWithOverflow(lu, ru);
                if (ov[1] != 0 or ov[0] > max_u) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "unsigned integer addition overflowed during `comptime` evaluation",
                        "unsigned addition overflow here",
                        "use wrapping `+%` or saturating `+|` if modular arithmetic is intended",
                    );
                }
                return self.makeIntSlot(res_ty, ov[0]);
            },
            .ssub_checked => {
                const ov = @subWithOverflow(ls, rs);
                if (ov[1] != 0 or ov[0] < min_s or ov[0] > max_s) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "signed integer subtraction overflowed during `comptime` evaluation",
                        "signed subtraction overflow here",
                        "use wrapping `-%` or saturating `-|` if modular arithmetic is intended",
                    );
                }
                return self.makeIntSlot(res_ty, @bitCast(ov[0]));
            },
            .usub_checked => {
                if (lu < ru) {
                    if (is_dollar_sub) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0307_static_buffer_overflow,
                            "compile-time `$` end-offset underflows sequence length",
                            "out-of-bounds `$` offset here",
                            null,
                        );
                    }
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "unsigned integer subtraction underflowed during `comptime` evaluation",
                        "unsigned subtraction underflow here",
                        "use wrapping `-%` or saturating `-|` if modular arithmetic is intended",
                    );
                }
                return self.makeIntSlot(res_ty, lu - ru);
            },
            .smul_checked => {
                const ov = @mulWithOverflow(ls, rs);
                if (ov[1] != 0 or ov[0] < min_s or ov[0] > max_s) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "signed integer multiplication overflowed during `comptime` evaluation",
                        "signed multiplication overflow here",
                        "use wrapping `*%` or saturating `*|` if modular arithmetic is intended",
                    );
                }
                return self.makeIntSlot(res_ty, @bitCast(ov[0]));
            },
            .umul_checked => {
                const ov = @mulWithOverflow(lu, ru);
                if (ov[1] != 0 or ov[0] > max_u) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "unsigned integer multiplication overflowed during `comptime` evaluation",
                        "unsigned multiplication overflow here",
                        "use wrapping `*%` or saturating `*|` if modular arithmetic is intended",
                    );
                }
                return self.makeIntSlot(res_ty, ov[0]);
            },
            .sdiv_checked => {
                if (rs == 0) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "division by zero during `comptime` evaluation",
                        "divisor is `0` here",
                        null,
                    );
                }
                if (ls == min_s and rs == -1) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "signed `MIN / -1` division overflowed during `comptime` evaluation",
                        "signed division overflow here",
                        null,
                    );
                }
                return self.makeIntSlot(res_ty, @bitCast(@divTrunc(ls, rs)));
            },
            .udiv_checked => {
                if (ru == 0) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "division by zero during `comptime` evaluation",
                        "divisor is `0` here",
                        null,
                    );
                }
                return self.makeIntSlot(res_ty, lu / ru);
            },
            .srem_checked => {
                if (rs == 0) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "remainder by zero during `comptime` evaluation",
                        "divisor is `0` here",
                        null,
                    );
                }
                if (ls == min_s and rs == -1) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "signed `MIN % -1` remainder overflowed during `comptime` evaluation",
                        "signed remainder overflow here",
                        null,
                    );
                }
                return self.makeIntSlot(res_ty, @bitCast(@rem(ls, rs)));
            },
            .urem_checked => {
                if (ru == 0) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "remainder by zero during `comptime` evaluation",
                        "divisor is `0` here",
                        null,
                    );
                }
                return self.makeIntSlot(res_ty, lu % ru);
            },
            .shl_checked, .ashr_checked, .lshr_checked => {
                if ((rhs_info.is_signed and rs < 0) or ru >= info.bits) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "bit-shift count is negative or `>=` integer bit width at `comptime`",
                        "invalid shift count here",
                        null,
                    );
                }
                const sh_amt: u7 = @intCast(ru);
                if (kind == .shl_checked) {
                    return self.makeIntSlot(res_ty, lu << sh_amt);
                } else if (kind == .ashr_checked) {
                    return self.makeIntSlot(res_ty, @bitCast(ls >> sh_amt));
                } else {
                    return self.makeIntSlot(res_ty, lu >> sh_amt);
                }
            },
            .add_wrap => return self.makeIntSlot(res_ty, lu +% ru),
            .sub_wrap => return self.makeIntSlot(res_ty, lu -% ru),
            .mul_wrap => return self.makeIntSlot(res_ty, lu *% ru),
            .shl_wrap => {
                const sh_amt: u7 = @intCast(ru & @as(u128, info.bits - 1));
                return self.makeIntSlot(res_ty, lu << sh_amt);
            },
            .ashr_wrap => {
                const sh_amt: u7 = @intCast(ru & @as(u128, info.bits - 1));
                return self.makeIntSlot(res_ty, @bitCast(ls >> sh_amt));
            },
            .lshr_wrap => {
                const sh_amt: u7 = @intCast(ru & @as(u128, info.bits - 1));
                return self.makeIntSlot(res_ty, lu >> sh_amt);
            },
            .sadd_sat => {
                const ov = @addWithOverflow(ls, rs);
                const clamped = if (ov[1] != 0)
                    (if (ls < 0) min_s else max_s)
                else
                    std.math.clamp(ov[0], min_s, max_s);
                return self.makeIntSlot(res_ty, @bitCast(clamped));
            },
            .uadd_sat => {
                const ov = @addWithOverflow(lu, ru);
                const clamped = if (ov[1] != 0 or ov[0] > max_u) max_u else ov[0];
                return self.makeIntSlot(res_ty, clamped);
            },
            .ssub_sat => {
                const ov = @subWithOverflow(ls, rs);
                const clamped = if (ov[1] != 0)
                    (if (ls < 0) min_s else max_s)
                else
                    std.math.clamp(ov[0], min_s, max_s);
                return self.makeIntSlot(res_ty, @bitCast(clamped));
            },
            .usub_sat => {
                return self.makeIntSlot(res_ty, if (lu < ru) 0 else lu - ru);
            },
            .smul_sat => {
                const ov = @mulWithOverflow(ls, rs);
                const is_neg = (ls < 0) != (rs < 0);
                const clamped = if (ov[1] != 0)
                    (if (is_neg) min_s else max_s)
                else
                    std.math.clamp(ov[0], min_s, max_s);
                return self.makeIntSlot(res_ty, @bitCast(clamped));
            },
            .umul_sat => {
                const ov = @mulWithOverflow(lu, ru);
                const clamped = if (ov[1] != 0 or ov[0] > max_u) max_u else ov[0];
                return self.makeIntSlot(res_ty, clamped);
            },
            .bit_and => return self.makeIntSlot(res_ty, lu & ru),
            .bit_or => return self.makeIntSlot(res_ty, lu | ru),
            .bit_xor => return self.makeIntSlot(res_ty, lu ^ ru),
            .eq => return .{ .scalar_u64 = @intFromBool(lu == ru) },
            .ne => return .{ .scalar_u64 = @intFromBool(lu != ru) },
            .slt => return .{ .scalar_u64 = @intFromBool(ls < rs) },
            .ult => return .{ .scalar_u64 = @intFromBool(lu < ru) },
            .sle => return .{ .scalar_u64 = @intFromBool(ls <= rs) },
            .ule => return .{ .scalar_u64 = @intFromBool(lu <= ru) },
            .sgt => return .{ .scalar_u64 = @intFromBool(ls > rs) },
            .ugt => return .{ .scalar_u64 = @intFromBool(lu > ru) },
            .sge => return .{ .scalar_u64 = @intFromBool(ls >= rs) },
            .uge => return .{ .scalar_u64 = @intFromBool(lu >= ru) },
            else => return .{ .scalar_u64 = 0 },
        }
    }

    /// Evaluates a typed unary `UnaryOpKind` instruction (`E0502`, `E0503`, `E0507`).
    fn evalUnaryOp(
        self: *MirVm,
        frame_idx: usize,
        kind: UnaryOpKind,
        src_val: MirValueId,
        rhs_aux: u32,
        res_ty: TypeId,
        is_synthetic: bool,
    ) VmEvalError!RegSlot {
        const body = self.call_stack.items[frame_idx].body;
        const src_slot = self.call_stack.items[frame_idx].regs[src_val.asInt()];
        const src_ty = self.pool.unwrapUnderlyingType(body.getInst(src_val).type_id);
        const dst_ty = self.pool.unwrapUnderlyingType(res_ty);

        switch (kind) {
            .sneg_checked => {
                const info = resolveIntInfo(self.pool, src_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const src_s = signExtendToI128(try self.readIntBitsFromSlot(src_slot, src_ty), info.bits);
                const min_s: i128 = if (info.bits >= 128)
                    std.math.minInt(i128)
                else
                    -(@as(i128, 1) << @intCast(info.bits - 1));
                if (src_s == min_s) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "signed negation of `MIN` overflowed during `comptime` evaluation",
                        "signed negation overflow here",
                        null,
                    );
                }
                return self.makeIntSlot(dst_ty, @bitCast(-src_s));
            },
            .neg_wrap => {
                const src_u = try self.readIntBitsFromSlot(src_slot, src_ty);
                return self.makeIntSlot(dst_ty, 0 -% src_u);
            },
            .fneg => {
                if (src_ty == .f32_ty) return packF32Slot(-unpackF32Slot(src_slot));
                return .{ .scalar_f64 = canonicalizeF64(-src_slot.scalar_f64) };
            },
            .bool_not => {
                return .{ .scalar_u64 = (src_slot.scalar_u64 & 1) ^ 1 };
            },
            .bit_not => {
                var eff_dst_ty = self.pool.unwrapUnderlyingType(dst_ty);
                if (!eff_dst_ty.isPrimitiveOrSentinel() and self.pool.getNode(eff_dst_ty).tag == .bit_field_ty) {
                    eff_dst_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(eff_dst_ty).lhs));
                }
                const dst_node = self.pool.getNode(eff_dst_ty);
                if (dst_node.tag == .array_ty) {
                    const lane_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(dst_node.lhs));
                    const lane_count: u64 = dst_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    const lane_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        lane_ty,
                        self.options.target_layout,
                    );
                    const snap = try self.allocSnapshotForType(eff_dst_ty, false);
                    var lane_i: u64 = 0;
                    while (lane_i < lane_count) : (lane_i += 1) {
                        try self.tickStepBudget();
                        const off = try self.mulOffsetChecked(lane_i, lane_lay.byte_size);
                        const lane_slot = try self.loadTypedSlotFromMemory(
                            try self.advanceSymbolicPtr(src_slot.sym_ptr, off),
                            lane_ty,
                        );
                        const inv_slot = if (lane_ty == .bool_ty)
                            RegSlot{ .scalar_u64 = (lane_slot.scalar_u64 & 1) ^ 1 }
                        else
                            try self.makeIntSlot(lane_ty, ~(try self.readIntBitsFromSlot(lane_slot, lane_ty)));
                        try self.storeTypedSlotToMemory(
                            try self.advanceSymbolicPtr(snap, off),
                            lane_ty,
                            inv_slot,
                        );
                    }
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                const src_u = try self.readIntBitsFromSlot(src_slot, src_ty);
                return self.makeIntSlot(dst_ty, ~src_u);
            },
            .int_sext => {
                const src_info = resolveIntInfo(self.pool, src_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const sext = signExtendToI128(
                    try self.readIntBitsFromSlot(src_slot, src_ty),
                    src_info.bits,
                );
                return self.makeIntSlot(dst_ty, @bitCast(sext));
            },
            .int_zext, .int_trunc => {
                const src_u = try self.readIntBitsFromSlot(src_slot, src_ty);
                return self.makeIntSlot(dst_ty, src_u);
            },
            .int_to_float_signed => {
                const src_info = resolveIntInfo(self.pool, src_ty, self.options.target_layout) orelse
                    return .{ .scalar_f64 = 0.0 };
                const sext = signExtendToI128(
                    try self.readIntBitsFromSlot(src_slot, src_ty),
                    src_info.bits,
                );
                if (dst_ty == .f32_ty) return packF32Slot(@floatFromInt(sext));
                return .{ .scalar_f64 = canonicalizeF64(@floatFromInt(sext)) };
            },
            .int_to_float_unsigned => {
                const src_u = try self.readIntBitsFromSlot(src_slot, src_ty);
                if (dst_ty == .f32_ty) return packF32Slot(@floatFromInt(src_u));
                return .{ .scalar_f64 = canonicalizeF64(@floatFromInt(src_u)) };
            },
            .float_to_int_signed => {
                const flt_v: f64 = if (src_ty == .f32_ty) unpackF32Slot(src_slot) else src_slot.scalar_f64;
                if (std.math.isNan(flt_v) or std.math.isInf(flt_v)) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "cannot convert `NaN` or `Inf` float to integer during `comptime` evaluation",
                        "invalid float-to-int cast here",
                        null,
                    );
                }
                const dst_info = resolveIntInfo(self.pool, dst_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const trunc_v = @trunc(flt_v);
                const min_f: f64 = if (dst_info.bits >= 128)
                    @floatFromInt(std.math.minInt(i128))
                else
                    -@as(f64, @floatFromInt(@as(u128, 1) << @intCast(dst_info.bits - 1)));
                const max_excl_f: f64 = if (dst_info.bits >= 128)
                    170141183460469231731687303715884105728.0
                else
                    @floatFromInt(@as(u128, 1) << @intCast(dst_info.bits - 1));
                if (trunc_v < min_f or trunc_v >= max_excl_f) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "float-to-signed-integer conversion overflowed target range at `comptime`",
                        "out-of-range float-to-int cast here",
                        null,
                    );
                }
                const int_s: i128 = @intFromFloat(trunc_v);
                return self.makeIntSlot(dst_ty, @bitCast(int_s));
            },
            .float_to_int_unsigned => {
                const flt_v: f64 = if (src_ty == .f32_ty) unpackF32Slot(src_slot) else src_slot.scalar_f64;
                if (std.math.isNan(flt_v) or std.math.isInf(flt_v)) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "cannot convert `NaN` or `Inf` float to unsigned integer at `comptime`",
                        "invalid float-to-uint cast here",
                        null,
                    );
                }
                const dst_info = resolveIntInfo(self.pool, dst_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const trunc_v = @trunc(flt_v);
                const max_excl_f: f64 = if (dst_info.bits >= 128)
                    340282366920938463463374607431768211456.0
                else
                    @floatFromInt(@as(u128, 1) << @intCast(dst_info.bits));
                if (trunc_v < 0.0 or trunc_v >= max_excl_f) {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "float-to-unsigned-integer conversion overflowed target range at `comptime`",
                        "out-of-range float-to-uint cast here",
                        null,
                    );
                }
                const int_u: u128 = @intFromFloat(trunc_v);
                return self.makeIntSlot(dst_ty, int_u);
            },
            .float_to_int_sat_signed => {
                const float_num: f64 = if (src_ty == .f32_ty) unpackF32Slot(src_slot) else src_slot.scalar_f64;
                const dst_info = resolveIntInfo(self.pool, dst_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                if (std.math.isNan(float_num)) {
                    return self.makeIntSlot(dst_ty, 0);
                }
                const min_int: i128 = if (dst_info.bits >= 128)
                    std.math.minInt(i128)
                else
                    -(@as(i128, 1) << @intCast(dst_info.bits - 1));
                const max_int: i128 = if (dst_info.bits >= 128)
                    std.math.maxInt(i128)
                else
                    (@as(i128, 1) << @intCast(dst_info.bits - 1)) - 1;
                const min_float: f64 = if (dst_info.bits >= 128)
                    @floatFromInt(std.math.minInt(i128))
                else
                    -@as(f64, @floatFromInt(@as(u128, 1) << @intCast(dst_info.bits - 1)));
                const max_excl_float: f64 = if (dst_info.bits >= 128)
                    170141183460469231731687303715884105728.0
                else
                    @floatFromInt(@as(u128, 1) << @intCast(dst_info.bits - 1));
                const trunc_val = @trunc(float_num);
                const clamped_signed: i128 = if (trunc_val <= min_float)
                    min_int
                else if (trunc_val >= max_excl_float)
                    max_int
                else
                    @intFromFloat(trunc_val);
                return self.makeIntSlot(dst_ty, @bitCast(clamped_signed));
            },
            .float_to_int_sat_unsigned => {
                const float_num: f64 = if (src_ty == .f32_ty) unpackF32Slot(src_slot) else src_slot.scalar_f64;
                const dst_info = resolveIntInfo(self.pool, dst_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                if (std.math.isNan(float_num) or float_num <= 0.0) {
                    return self.makeIntSlot(dst_ty, 0);
                }
                const max_uint: u128 = if (dst_info.bits >= 128)
                    std.math.maxInt(u128)
                else
                    (@as(u128, 1) << @intCast(dst_info.bits)) - 1;
                const max_excl_float: f64 = if (dst_info.bits >= 128)
                    340282366920938463463374607431768211456.0
                else
                    @floatFromInt(@as(u128, 1) << @intCast(dst_info.bits));
                const trunc_val = @trunc(float_num);
                const clamped_unsigned: u128 = if (trunc_val <= 0.0)
                    0
                else if (trunc_val >= max_excl_float)
                    max_uint
                else
                    @intFromFloat(trunc_val);
                return self.makeIntSlot(dst_ty, clamped_unsigned);
            },
            .float_promote => {
                return .{ .scalar_f64 = canonicalizeF64(unpackF32Slot(src_slot)) };
            },
            .float_demote => {
                return packF32Slot(@floatCast(src_slot.scalar_f64));
            },
            .bitcast_op, .ptr_cast => {
                const src_repr = classifyValueRepr(self.pool, self.sym_table, src_ty, self.options.target_layout);
                const dst_repr = classifyValueRepr(self.pool, self.sym_table, dst_ty, self.options.target_layout);
                const src_is_fat = src_ty == .str_ty or
                    self.pool.getNode(src_ty).tag == .slice_ty or
                    self.pool.getNode(src_ty).tag == .soa_slice_ty or
                    self.pool.isSliceRefType(src_ty);
                const dst_is_fat = dst_ty == .str_ty or
                    self.pool.getNode(dst_ty).tag == .slice_ty or
                    self.pool.getNode(dst_ty).tag == .soa_slice_ty or
                    self.pool.isSliceRefType(dst_ty);
                const dst_fat_ty = self.pool.getSliceRefInner(dst_ty) orelse dst_ty;

                const src_is_dyn_fat = self.pool.isDynTraitPointee(src_ty);
                const dst_is_dyn_fat = self.pool.isDynTraitPointee(dst_ty);
                if (src_is_dyn_fat and dst_is_dyn_fat) {
                    return src_slot;
                }
                if (src_is_dyn_fat and dst_repr == .inline_ptr) {
                    const data_ptr = try self.readPointerAt(
                        src_slot.sym_ptr,
                        self.options.target_layout.ptr_align_log2,
                    );
                    return .{ .sym_ptr = data_ptr };
                }

                if (src_repr == .inline_ptr and dst_repr == .inline_ptr) {
                    const src_node = self.pool.getNode(src_ty);
                    const dst_node = self.pool.getNode(dst_ty);
                    if ((src_node.tag == .ref_ty or src_node.tag == .mut_ref_ty or src_node.tag == .raw_ptr_ty) and
                        dst_node.tag == .raw_ptr_ty)
                    {
                        const src_pointee = self.pool.unwrapUnderlyingType(TypeId.fromInt(src_node.lhs));
                        const dst_pointee = self.pool.unwrapUnderlyingType(TypeId.fromInt(dst_node.lhs));
                        const src_pointee_node = self.pool.getNode(src_pointee);
                        const dst_pointee_tag = self.pool.getNode(dst_pointee).tag;
                        if ((src_pointee_node.tag == .array_ty or src_pointee_node.tag == .soa_array_ty) and
                            (dst_pointee_tag == .slice_ty or dst_pointee_tag == .soa_slice_ty))
                        {
                            const arr_len: u64 = src_pointee_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                            return self.makeFatSliceSlot(dst_pointee, src_slot.sym_ptr, arr_len);
                        }
                    }
                    return src_slot;
                }
                if (src_repr == .inline_ptr and dst_is_fat) {
                    const src_node = self.pool.getNode(src_ty);
                    if (src_node.tag == .ref_ty or src_node.tag == .mut_ref_ty or src_node.tag == .raw_ptr_ty) {
                        const sp = self.pool.unwrapUnderlyingType(TypeId.fromInt(src_node.lhs));
                        if (sp == .str_ty or self.pool.getNode(sp).tag == .slice_ty or
                            self.pool.getNode(sp).tag == .soa_slice_ty or self.pool.isSliceRefType(sp))
                        {
                            const fat_ptr = if (self.pool.isSliceRefType(sp))
                                try self.readPointerAt(src_slot.sym_ptr, self.options.target_layout.ptr_align_log2)
                            else
                                src_slot.sym_ptr;
                            if (self.pool.isSoaSliceOrRefType(dst_fat_ty)) {
                                const soa_p = try self.readSoaSliceParts(fat_ptr);
                                return self.makeSoaSliceSlot(
                                    dst_fat_ty,
                                    soa_p.data_ptr,
                                    soa_p.elem_len,
                                    soa_p.stride,
                                    soa_p.elem_off,
                                );
                            }
                            const parts = try self.readFatSliceParts(fat_ptr);
                            return self.makeFatSliceSlot(dst_fat_ty, parts.data_ptr, parts.elem_len);
                        }
                        const arr_node = self.pool.getNode(sp);
                        if (arr_node.tag == .array_ty or arr_node.tag == .soa_array_ty) {
                            const arr_len: u64 = arr_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                            return self.makeFatSliceSlot(dst_fat_ty, src_slot.sym_ptr, arr_len);
                        }
                    }
                }
                if (src_is_fat and dst_is_fat) {
                    if (self.pool.isSoaSliceOrRefType(src_ty) and self.pool.isSoaSliceOrRefType(dst_fat_ty)) {
                        const soa_p = try self.readSoaSliceParts(src_slot.sym_ptr);
                        return self.makeSoaSliceSlot(
                            dst_fat_ty,
                            soa_p.data_ptr,
                            soa_p.elem_len,
                            soa_p.stride,
                            soa_p.elem_off,
                        );
                    }
                    const parts = try self.readFatSliceParts(src_slot.sym_ptr);
                    return self.makeFatSliceSlot(dst_fat_ty, parts.data_ptr, parts.elem_len);
                }
                if (src_is_fat and dst_repr == .inline_ptr) {
                    const dst_node = self.pool.getNode(dst_ty);
                    if (dst_node.tag == .ref_ty or dst_node.tag == .mut_ref_ty or dst_node.tag == .raw_ptr_ty) {
                        const dp = self.pool.unwrapUnderlyingType(TypeId.fromInt(dst_node.lhs));
                        if (dp == .str_ty or self.pool.getNode(dp).tag == .slice_ty or
                            self.pool.getNode(dp).tag == .soa_slice_ty or self.pool.isSliceRefType(dp))
                        {
                            return src_slot;
                        }
                    }
                }
                if (src_repr == .inline_ptr or dst_repr == .inline_ptr) {
                    if (is_synthetic and kind == .ptr_cast) {
                        if ((src_repr == .inline_ptr and dst_repr == .inline_scalar) or
                            (src_repr == .inline_scalar and dst_repr == .inline_ptr))
                        {
                            return src_slot;
                        }
                    }
                    if (self.isStdCoreOrOracleFrame(frame_idx)) {
                        if (src_repr == .inline_ptr and dst_repr == .inline_scalar) {
                            self.context_op_counter += 1;
                            const vaddr = try self.ptrToVirtualAddr(src_slot.sym_ptr, 4);
                            return self.makeIntSlot(dst_ty, vaddr);
                        }
                        if (src_repr == .inline_scalar and dst_repr == .inline_ptr) {
                            self.context_op_counter += 1;
                            const raw_addr: u64 = @truncate(try self.readIntBitsFromSlot(src_slot, src_ty));
                            return .{ .sym_ptr = try self.virtualAddrToPtr(raw_addr) };
                        }
                    }
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "pointer-to-integer and integer-to-pointer casts are forbidden at `comptime`",
                        "forbidden pointer/integer cast here",
                        null,
                    );
                }
                if (src_ty == dst_ty) return src_slot;
                if (kind == .bitcast_op) {
                    if (resolveIntInfo(self.pool, src_ty, self.options.target_layout)) |src_int| {
                        if (resolveIntInfo(self.pool, dst_ty, self.options.target_layout)) |dst_int| {
                            if (src_int.bits == dst_int.bits) {
                                const raw_bits = try self.readIntBitsFromSlot(src_slot, src_ty);
                                return self.makeIntSlot(dst_ty, raw_bits);
                            }
                        }
                    }
                }
                const tmp_place = try self.allocSnapshotForType(src_ty, false);
                try self.storeTypedSlotToMemory(tmp_place, src_ty, src_slot);
                return self.loadTypedSlotFromMemory(tmp_place, dst_ty);
            },
            .ssa_discriminant => {
                const tag_ord = try self.readSumDiscriminantAt(src_slot.sym_ptr, src_ty);
                return self.makeIntSlot(dst_ty, tag_ord);
            },
            .ssa_variant_payload => {
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    src_ty,
                    self.options.target_layout,
                );
                const pay_ptr = try self.advanceSymbolicPtr(src_slot.sym_ptr, sum_info.payload_offset);
                _ = rhs_aux;
                return self.loadTypedSlotFromMemory(pay_ptr, dst_ty);
            },
        }
    }

    /// Evaluates `MirOp.aggregate_make` across tuples, structs, arrays, sum types, strings, and closures.
    fn evalAggregateMake(
        self: *MirVm,
        frame_idx: usize,
        kind: AggregateKind,
        inst: mir.MirInst,
    ) VmEvalError!RegSlot {
        const body = self.call_stack.items[frame_idx].body;
        const agg_ty = self.pool.unwrapUnderlyingType(inst.type_id);

        switch (kind) {
            .tuple_agg, .struct_agg => {
                const is_zero_pad = kind == .struct_agg and
                    mir.isZeroPadNominalType(self.pool, self.sym_table, agg_ty);
                const snap = try self.allocSnapshotForType(agg_ty, is_zero_pad);
                const elem_ids = body.extra_args.items[inst.operands.lhs .. inst.operands.lhs + inst.operands.rhs];
                if (self.pool.getNode(agg_ty).tag == .union_ty) {
                    for (elem_ids) |raw_val| {
                        const elem_ty = body.getInst(MirValueId.fromInt(raw_val)).type_id;
                        const elem_slot = self.call_stack.items[frame_idx].regs[raw_val];
                        try self.storeTypedSlotToMemory(snap, elem_ty, elem_slot);
                    }
                } else {
                    const is_packed_agg = isPackedStructType(self.pool, self.sym_table, agg_ty);
                    for (elem_ids, 0..) |raw_val, ord_i| {
                        const f_info = computeCompositeFieldOffsetAndType(
                            self.pool,
                            self.sym_table,
                            agg_ty,
                            @intCast(ord_i),
                            self.options.target_layout,
                        ) orelse continue;
                        const elem_slot = self.call_stack.items[frame_idx].regs[raw_val];
                        try self.storeTypedSlotToMemoryAligned(
                            try self.advanceSymbolicPtr(snap, f_info.byte_offset),
                            f_info.field_ty,
                            elem_slot,
                            is_packed_agg,
                        );
                    }
                }
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .array_elems => {
                const eff_agg_ty = if (!agg_ty.isPrimitiveOrSentinel() and self.pool.getNode(agg_ty).tag == .bit_field_ty)
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(agg_ty).lhs))
                else
                    agg_ty;
                const snap = try self.allocSnapshotForType(eff_agg_ty, false);
                const arr_node = self.pool.getNode(eff_agg_ty);
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(arr_node.lhs));
                const elem_ids = body.extra_args.items[inst.operands.lhs .. inst.operands.lhs + inst.operands.rhs];
                if (arr_node.tag == .soa_array_ty) {
                    const soa_cap: u32 = arr_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    for (elem_ids, 0..) |raw_val, elem_i| {
                        try self.storeSoaArrayElementFromSlot(
                            snap,
                            elem_ty,
                            soa_cap,
                            elem_i,
                            self.call_stack.items[frame_idx].regs[raw_val],
                        );
                    }
                } else {
                    const elem_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        elem_ty,
                        self.options.target_layout,
                    );
                    for (elem_ids, 0..) |raw_val, elem_i| {
                        const elem_slot = self.call_stack.items[frame_idx].regs[raw_val];
                        const off = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                        try self.storeTypedSlotToMemory(
                            try self.advanceSymbolicPtr(snap, off),
                            elem_ty,
                            elem_slot,
                        );
                    }
                }
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .array_repeat => {
                const eff_agg_ty = if (!agg_ty.isPrimitiveOrSentinel() and self.pool.getNode(agg_ty).tag == .bit_field_ty)
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(agg_ty).lhs))
                else
                    agg_ty;
                const snap = try self.allocSnapshotForType(eff_agg_ty, false);
                const arr_node = self.pool.getNode(eff_agg_ty);
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(arr_node.lhs));
                const elem_slot = self.call_stack.items[frame_idx].regs[inst.operands.lhs];
                const repeat_count = inst.operands.rhs;
                if (arr_node.tag == .soa_array_ty) {
                    const soa_cap: u32 = arr_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    for (0..repeat_count) |elem_i| {
                        try self.tickStepBudget();
                        try self.storeSoaArrayElementFromSlot(snap, elem_ty, soa_cap, elem_i, elem_slot);
                    }
                } else {
                    const elem_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        elem_ty,
                        self.options.target_layout,
                    );
                    for (0..repeat_count) |elem_i| {
                        try self.tickStepBudget();
                        const off = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                        try self.storeTypedSlotToMemory(
                            try self.advanceSymbolicPtr(snap, off),
                            elem_ty,
                            elem_slot,
                        );
                    }
                }
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .tagged_variant => {
                const is_zero_pad = mir.isZeroPadNominalType(self.pool, self.sym_table, agg_ty);
                const snap = try self.allocSnapshotForType(agg_ty, is_zero_pad);
                const tag_ord: u32 = inst.operands.rhs >> 16;
                const elem_len: u32 = inst.operands.rhs & 0xFFFF;
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    agg_ty,
                    self.options.target_layout,
                );
                if (elem_len == 1) {
                    const raw_val = body.extra_args.items[inst.operands.lhs];
                    const pay_ty = body.getInst(MirValueId.fromInt(raw_val)).type_id;
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(snap, sum_info.payload_offset),
                        pay_ty,
                        self.call_stack.items[frame_idx].regs[raw_val],
                    );
                } else if (elem_len > 1) {
                    const var_pay_ty = resolveVariantPayloadType(self.pool, self.sym_table, agg_ty, tag_ord);
                    for (0..elem_len) |sub_i| {
                        const raw_val = body.extra_args.items[inst.operands.lhs + sub_i];
                        const sub_ty = body.getInst(MirValueId.fromInt(raw_val)).type_id;
                        const sub_off: u64 = if (computeCompositeFieldOffsetAndType(
                            self.pool,
                            self.sym_table,
                            var_pay_ty,
                            @intCast(sub_i),
                            self.options.target_layout,
                        )) |fi| fi.byte_offset else 0;
                        const pay_base = try self.advanceSymbolicPtr(snap, sum_info.payload_offset);
                        try self.storeTypedSlotToMemory(
                            try self.advanceSymbolicPtr(pay_base, sub_off),
                            sub_ty,
                            self.call_stack.items[frame_idx].regs[raw_val],
                        );
                    }
                }
                try self.writeSumDiscriminantAt(snap, agg_ty, tag_ord);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .str_concat => {
                const part_ids = body.extra_args.items[inst.operands.lhs .. inst.operands.lhs + inst.operands.rhs];
                // $O(N)$ append-only growth at the exact live end of `self.tail_str_alloc_id` (`ADR-26D`, `IR-06`):
                if (part_ids.len >= 1 and !self.tail_str_alloc_id.isNone()) {
                    const first_ty = self.pool.unwrapUnderlyingType(
                        body.getInst(MirValueId.fromInt(part_ids[0])).type_id,
                    );
                    if (first_ty == .str_ty) {
                        const first_fat = try self.readFatSliceParts(
                            self.call_stack.items[frame_idx].regs[part_ids[0]].sym_ptr,
                        );
                        if (first_fat.data_ptr.alloc_id == self.tail_str_alloc_id and
                            first_fat.data_ptr.byte_offset == 0 and
                            first_fat.elem_len == self.tail_str_cur_len)
                        {
                            // Snapshot `part_ids[1..]` into `suffix_buf` BEFORE growing `self.tail_str_buf` so
                            // self-aliased interpolations like `s = f"{s}{s}"` never read a reallocated host slice:
                            var suffix_buf: std.ArrayListUnmanaged(u8) = .empty;
                            defer suffix_buf.deinit(self.allocator);
                            for (part_ids[1..]) |part_raw| {
                                const part_ty = self.pool.unwrapUnderlyingType(
                                    body.getInst(MirValueId.fromInt(part_raw)).type_id,
                                );
                                const part_slot = self.call_stack.items[frame_idx].regs[part_raw];
                                try self.appendFormattedValue(&suffix_buf, part_ty, part_slot);
                            }
                            const next_len = self.tail_str_cur_len + suffix_buf.items.len;
                            if (next_len > MAX_COMPTIME_STR_BYTES or
                                self.bytes_used + next_len > self.options.mem_limit)
                            {
                                return self.failWithTrap(
                                    error.ResourceLimitExceeded,
                                    .e0508_comptime_resource_limit_exceeded,
                                    "`comptime` formatted string exceeded 16 MiB `MAX_COMPTIME_STR_BYTES` limit (`ADR-26D`)",
                                    "`comptime` string limit exceeded here",
                                    null,
                                );
                            }
                            self.tail_str_buf.appendSlice(self.allocator, suffix_buf.items) catch
                                return error.OutOfMemory;
                            self.tail_str_cur_len = next_len;
                            try self.syncTailStrAllocation();
                            return self.makeFatSliceSlot(
                                agg_ty,
                                .{ .alloc_id = self.tail_str_alloc_id, .byte_offset = 0 },
                                next_len,
                            );
                        }
                    }
                }

                var builder: std.ArrayListUnmanaged(u8) = .empty;
                defer builder.deinit(self.allocator);
                for (part_ids) |part_raw| {
                    const part_ty = self.pool.unwrapUnderlyingType(
                        body.getInst(MirValueId.fromInt(part_raw)).type_id,
                    );
                    const part_slot = self.call_stack.items[frame_idx].regs[part_raw];
                    try self.appendFormattedValue(&builder, part_ty, part_slot);
                }
                if (builder.items.len > MAX_COMPTIME_STR_BYTES or
                    self.bytes_used + builder.items.len > self.options.mem_limit)
                {
                    return self.failWithTrap(
                        error.ResourceLimitExceeded,
                        .e0508_comptime_resource_limit_exceeded,
                        "`comptime` formatted string exceeded 16 MiB `MAX_COMPTIME_STR_BYTES` limit (`ADR-26D`)",
                        "`comptime` string limit exceeded here",
                        null,
                    );
                }
                if (part_ids.len >= 2) {
                    // Detach any previously issued `tail_str_alloc_id` into an immutable `arena` slice so
                    // coexisting `comptime` `str` bindings never observe mutated prefix bytes (`IR-06`):
                    try self.retireTailStrAllocation();
                    self.tail_str_buf.appendSlice(self.allocator, builder.items) catch return error.OutOfMemory;
                    self.tail_str_cur_len = builder.items.len;
                    try self.syncTailStrAllocation();
                    return self.makeFatSliceSlot(
                        agg_ty,
                        .{ .alloc_id = self.tail_str_alloc_id, .byte_offset = 0 },
                        builder.items.len,
                    );
                }
                const rodata_id = self.rodata_pool.internNullTerminated(builder.items) catch return error.OutOfMemory;
                return self.makeFatSliceSlot(
                    agg_ty,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    builder.items.len,
                );
            },
            .closure_make => {
                const snap = try self.allocSnapshotForType(agg_ty, true);
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const ptr_align = self.options.target_layout.ptr_align_log2;
                const is_three_word = isThreeWordClosureInVm(self.pool, agg_ty);
                const fn_idx = try self.resolveOrLoadCallable(DefId.fromInt(inst.operands.lhs), .none);
                const fn_sym_ptr = SymbolicPtr{ .alloc_id = ComptimeAllocId.fromFnIndex(fn_idx), .byte_offset = 0 };
                const cap_len = body.extra_args.items[inst.operands.rhs];
                const cap_start = inst.operands.rhs + 1;
                var env_size: u64 = 0;
                var env_align_log2: u8 = ptr_align;
                for (0..cap_len) |cap_i| {
                    const cap_val = MirValueId.fromInt(body.extra_args.items[cap_start + cap_i]);
                    const cap_ty = body.getInst(cap_val).type_id;
                    const cap_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        cap_ty,
                        self.options.target_layout,
                    );
                    if (cap_lay.byte_size == 0) continue;
                    env_align_log2 = @max(env_align_log2, cap_lay.align_log2);
                    env_size = std.mem.alignForward(u64, env_size, @max(@as(u64, cap_lay.align_bytes), 1));
                    env_size += cap_lay.byte_size;
                }
                if (env_size == 0) {
                    try self.writePointerAt(
                        snap,
                        ptr_align,
                        .{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 },
                    );
                    try self.writePointerAt(
                        try self.advanceSymbolicPtr(snap, ptr_width),
                        ptr_align,
                        fn_sym_ptr,
                    );
                    if (is_three_word) {
                        try self.writePointerAt(
                            try self.advanceSymbolicPtr(snap, ptr_width * 2),
                            ptr_align,
                            SymbolicPtr.NULL,
                        );
                    }
                } else {
                    const env_alloc_id = try self.allocMemory(
                        env_size,
                        env_align_log2,
                        true,
                        false,
                        true,
                        0,
                        self.active_inst_span,
                    );
                    if (is_three_word) {
                        self.allocations.items[env_alloc_id.payloadIndex()].is_heap_alloc = true;
                        self.live_heap_allocs += 1;
                    }
                    const cap_env_ptr = SymbolicPtr{ .alloc_id = env_alloc_id, .byte_offset = 0 };
                    var cur_off: u64 = 0;
                    for (0..cap_len) |cap_i| {
                        const cap_val = MirValueId.fromInt(body.extra_args.items[cap_start + cap_i]);
                        const cap_ty = body.getInst(cap_val).type_id;
                        const cap_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            cap_ty,
                            self.options.target_layout,
                        );
                        if (cap_lay.byte_size == 0) continue;
                        cur_off = std.mem.alignForward(u64, cur_off, @max(@as(u64, cap_lay.align_bytes), 1));
                        try self.storeTypedSlotToMemory(
                            try self.advanceSymbolicPtr(cap_env_ptr, cur_off),
                            cap_ty,
                            self.call_stack.items[frame_idx].regs[cap_val.asInt()],
                        );
                        cur_off += cap_lay.byte_size;
                    }
                    if (!is_three_word) {
                        self.sealSnapshot(cap_env_ptr);
                    }
                    try self.writePointerAt(snap, ptr_align, cap_env_ptr);
                    try self.writePointerAt(
                        try self.advanceSymbolicPtr(snap, ptr_width),
                        ptr_align,
                        fn_sym_ptr,
                    );
                    if (is_three_word) {
                        try self.writePointerAt(
                            try self.advanceSymbolicPtr(snap, ptr_width * 2),
                            ptr_align,
                            fn_sym_ptr,
                        );
                    }
                }
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .fmt_args_make => {
                return self.evalFmtArgsMake(frame_idx, agg_ty, inst);
            },
        }
    }

    /// Evaluates `MirOp.aggregate_extract` at `ordinal` from an SSA aggregate snapshot.
    fn evalAggregateExtract(
        self: *MirVm,
        agg_slot: RegSlot,
        raw_agg_ty: TypeId,
        ordinal: u32,
        res_ty: TypeId,
    ) VmEvalError!RegSlot {
        const agg_ty = self.pool.unwrapUnderlyingType(raw_agg_ty);
        if (agg_ty == .source_loc_ty) {
            const loc_field = computeSourceLocFieldOffsetAndType(
                ordinal,
                self.options.target_layout.ptr_byte_size,
            ) orelse return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "invalid `SourceLoc` field extraction at `comptime`",
                "invalid `SourceLoc` field",
                null,
            );
            return self.loadTypedSlotFromMemoryAligned(
                try self.advanceSymbolicPtr(agg_slot.sym_ptr, loc_field.byte_offset),
                res_ty,
                false,
            );
        }
        const node = self.pool.getNode(agg_ty);
        var byte_off: u64 = 0;
        if (node.tag == .array_ty) {
            const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
            const elem_lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                elem_ty,
                self.options.target_layout,
            );
            byte_off = try self.mulOffsetChecked(ordinal, elem_lay.byte_size);
        } else if (computeCompositeFieldOffsetAndType(
            self.pool,
            self.sym_table,
            agg_ty,
            ordinal,
            self.options.target_layout,
        )) |f_info| {
            byte_off = f_info.byte_offset;
        }
        return self.loadTypedSlotFromMemoryAligned(
            try self.advanceSymbolicPtr(agg_slot.sym_ptr, byte_off),
            res_ty,
            isPackedStructType(self.pool, self.sym_table, agg_ty),
        );
    }

    /// Evaluates functional `MirOp.aggregate_insert` producing a new sealed aggregate snapshot.
    fn evalAggregateInsert(
        self: *MirVm,
        agg_slot: RegSlot,
        raw_agg_ty: TypeId,
        ordinal: u32,
        new_elem_slot: RegSlot,
    ) VmEvalError!RegSlot {
        const agg_ty = self.pool.unwrapUnderlyingType(raw_agg_ty);
        const agg_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            agg_ty,
            self.options.target_layout,
        );
        const is_zero_pad = mir.isZeroPadNominalType(self.pool, self.sym_table, agg_ty);
        const snap = try self.allocSnapshotForType(agg_ty, is_zero_pad);
        try self.copyMemoryRange(snap, agg_slot.sym_ptr, agg_lay.byte_size, agg_lay.align_log2);

        const node = self.pool.getNode(agg_ty);
        if (node.tag == .array_ty) {
            const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
            const elem_lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                elem_ty,
                self.options.target_layout,
            );
            const off = try self.mulOffsetChecked(ordinal, elem_lay.byte_size);
            try self.storeTypedSlotToMemory(
                try self.advanceSymbolicPtr(snap, off),
                elem_ty,
                new_elem_slot,
            );
        } else if (computeCompositeFieldOffsetAndType(
            self.pool,
            self.sym_table,
            agg_ty,
            ordinal,
            self.options.target_layout,
        )) |f_info| {
            try self.storeTypedSlotToMemoryAligned(
                try self.advanceSymbolicPtr(snap, f_info.byte_offset),
                f_info.field_ty,
                new_elem_slot,
                isPackedStructType(self.pool, self.sym_table, agg_ty),
            );
        }
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Looks up a registered `Drop.drop` / `AutoDrop.drop` callable index for unwrapped nominal `ty`.
    fn lookupDropCallableForType(self: *MirVm, ty: TypeId) VmEvalError!?u32 {
        const ty_node = self.pool.getNode(ty);
        if ((ty_node.tag == .struct_ty or ty_node.tag == .enum_ty or ty_node.tag == .union_ty) and
            self.pool.getGenericTypeArgs(ty).len == 0)
        {
            const sym_idx = SymbolIndex.fromInt(ty_node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
                const nom_sym = self.sym_table.getSymbol(sym_idx).*;
                if (!nom_sym.target_scope.isNone()) {
                    for (self.sym_table.getScopeMembers(nom_sym.target_scope)) |mem_idx| {
                        const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind == .fn_sym and std.mem.eql(u8, mem_sym.name_text, "drop")) {
                            if (try self.tryResolveOrLoadCallable(mem_sym.def_id, mem_idx)) |found_idx| {
                                return found_idx;
                            }
                        }
                    }
                }
            }
        }
        for (self.callables.items, 0..) |entry, callable_i| {
            if (entry.is_extern) continue;
            const cand_body = entry.body orelse continue;
            if (cand_body.param_count != 1 or cand_body.locals.items.len < 2) continue;
            const fn_name = self.interner.get(cand_body.name);
            const base_fn_name = if (std.mem.indexOfScalar(u8, fn_name, '$')) |dollar_idx|
                fn_name[0..dollar_idx]
            else
                fn_name;
            if (!std.mem.eql(u8, base_fn_name, "drop") and
                !std.mem.endsWith(u8, base_fn_name, ".drop")) continue;
            const raw_param_ty = self.pool.unwrapUnderlyingType(cand_body.locals.items[1].type_id);
            const param_node = self.pool.getNode(raw_param_ty);
            const self_ty = if (param_node.tag == .ref_ty or
                param_node.tag == .mut_ref_ty or
                param_node.tag == .raw_ptr_ty)
                self.pool.unwrapUnderlyingType(TypeId.fromInt(param_node.lhs))
            else
                raw_param_ty;
            if (self_ty == ty) return @intCast(callable_i);
        }
        return null;
    }

    /// Releases any `is_heap_alloc` virtual container buffers referenced inside `place_ptr[0..sizeof(container_ty))`.
    fn freeContainerHeapBuffersAt(
        self: *MirVm,
        place_ptr: SymbolicPtr,
        container_ty: TypeId,
    ) VmEvalError!void {
        _ = try self.validateAccess(place_ptr, 0, 0, false);
        if (place_ptr.alloc_id.domain() != .vm_alloc) return;
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            container_ty,
            self.options.target_layout,
        );
        const end_off: u64 = @as(u64, place_ptr.byte_offset) + lay.byte_size;
        var heap_handles: [4]ComptimeAllocId = undefined;
        var handle_len: usize = 0;
        var overflow_handles: std.ArrayListUnmanaged(ComptimeAllocId) = .empty;
        defer overflow_handles.deinit(self.allocator);

        const alloc_rec = &self.allocations.items[place_ptr.alloc_id.payloadIndex()];
        for (alloc_rec.provenance.items) |prov| {
            if (prov.byte_offset < place_ptr.byte_offset or @as(u64, prov.byte_offset) >= end_off) continue;
            if (prov.alloc_id.domain() != .vm_alloc) continue;
            const target_idx = prov.alloc_id.payloadIndex();
            if (target_idx == 0 or target_idx >= self.allocations.items.len) continue;
            if (!self.allocations.items[target_idx].is_heap_alloc) continue;
            if (overflow_handles.items.len == 0 and handle_len < heap_handles.len) {
                heap_handles[handle_len] = prov.alloc_id;
                handle_len += 1;
            } else {
                if (overflow_handles.items.len == 0 and handle_len > 0) {
                    overflow_handles.appendSlice(self.allocator, heap_handles[0..handle_len]) catch
                        return error.OutOfMemory;
                }
                overflow_handles.append(self.allocator, prov.alloc_id) catch return error.OutOfMemory;
            }
        }

        const to_free = if (overflow_handles.items.len > 0)
            overflow_handles.items
        else
            heap_handles[0..handle_len];
        for (to_free) |heap_aid| {
            try self.freeHeapMemory(.{ .alloc_id = heap_aid, .byte_offset = 0 });
        }
    }

    /// Recursively executes `Drop.drop` / `AutoDrop.drop`, reverse-order field drops, and container buffer frees.
    fn dropPlaceInVm(self: *MirVm, place_ptr: SymbolicPtr, raw_ty: TypeId) VmEvalError!void {
        try self.tickStepBudget();
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        if (ty.isError() or ty == .unit_ty or ty == .never_ty or ty == .opaque_ty or ty.isPrimitive() or
            ty == .source_loc_ty or ty == .fmt_spec_ty or ty == .fmt_args_ty or ty == .bencher_ty or
            ty == .task_group_base_ty or ty == .task_handle_base_ty or
            self.pool.isTaskGroupType(ty) or self.pool.isTaskHandleType(ty))
        {
            return;
        }

        // Owned stack-frame parameters (`text: own String`) are sealed `is_mutable = false` during
        // body execution; unseal them for exclusive `&mut self` destructor teardown (`Drop.drop`).
        var immut_restore_idx: ?usize = null;
        if (place_ptr.alloc_id.domain() == .vm_alloc) {
            const place_alloc_idx = place_ptr.alloc_id.payloadIndex();
            if (place_alloc_idx > 0 and place_alloc_idx < self.allocations.items.len and
                self.allocations.items[place_alloc_idx].is_live and
                self.allocations.items[place_alloc_idx].is_stack_frame and
                !self.allocations.items[place_alloc_idx].is_mutable)
            {
                self.allocations.items[place_alloc_idx].is_mutable = true;
                immut_restore_idx = place_alloc_idx;
            }
        }
        defer if (immut_restore_idx) |restore_idx| {
            if (restore_idx < self.allocations.items.len) {
                self.allocations.items[restore_idx].is_mutable = false;
            }
        };

        // [1] Invoke explicit user `Drop.drop` / `AutoDrop.drop` on outer nominal value first:
        if (try self.lookupDropCallableForType(ty)) |drop_fn_idx| {
            if (self.callables.items[drop_fn_idx].body) |drop_body| {
                const param_decl = drop_body.locals.items[1];
                if (param_decl.mode() == .inout_mode or param_decl.mode() == .set_mode) {
                    _ = try self.invokeBodyInternal(
                        drop_body,
                        &.{},
                        &[1]SymbolicPtr{place_ptr},
                        self.active_inst_span,
                    );
                } else if (classifyValueRepr(
                    self.pool,
                    self.sym_table,
                    param_decl.type_id,
                    self.options.target_layout,
                ) == .inline_ptr) {
                    _ = try self.invokeBodyInternal(
                        drop_body,
                        &[1]RegSlot{.{ .sym_ptr = place_ptr }},
                        &.{},
                        self.active_inst_span,
                    );
                } else {
                    const self_slot = try self.loadTypedSlotFromMemory(place_ptr, param_decl.type_id);
                    _ = try self.invokeBodyInternal(
                        drop_body,
                        &[1]RegSlot{self_slot},
                        &.{},
                        self.active_inst_span,
                    );
                }
            }
        }

        // [2] Release backing virtual heap allocations for built-in `AutoDrop` containers (`Vec`, `String`, etc.):
        const ty_node = self.pool.getNode(ty);
        if (ty_node.tag == .struct_ty) {
            const sym_idx = SymbolIndex.fromInt(ty_node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
                const nom_sym = self.sym_table.getSymbol(sym_idx).*;
                if (nom_sym.flags.is_builtin and type_system.AUTO_DROP_CONTAINER_MAP.has(nom_sym.name_text)) {
                    try self.freeContainerHeapBuffersAt(place_ptr, ty);
                }
            }
        }

        // [3] Recursively drop constituent fields, elements, or active variant payloads in reverse order:
        switch (ty_node.tag) {
            .struct_ty, .tuple_ty => {
                var field_count: u32 = 0;
                while (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    field_count,
                    self.options.target_layout,
                ) != null) : (field_count += 1) {}
                var rev_i: u32 = field_count;
                while (rev_i > 0) {
                    rev_i -= 1;
                    const field_info = computeCompositeFieldOffsetAndType(
                        self.pool,
                        self.sym_table,
                        ty,
                        rev_i,
                        self.options.target_layout,
                    ).?;
                    try self.dropPlaceInVm(
                        try self.advanceSymbolicPtr(place_ptr, field_info.byte_offset),
                        field_info.field_ty,
                    );
                }
            },
            .array_ty => {
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                if (!elem_ty.isPrimitive()) {
                    const arr_len: u32 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    const elem_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        elem_ty,
                        self.options.target_layout,
                    );
                    var rev_i: u32 = arr_len;
                    while (rev_i > 0) {
                        rev_i -= 1;
                        const off = try self.mulOffsetChecked(rev_i, elem_lay.byte_size);
                        try self.dropPlaceInVm(try self.advanceSymbolicPtr(place_ptr, off), elem_ty);
                    }
                }
            },
            .soa_array_ty => {
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                const soa_cap: u32 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                var col_count: u32 = 0;
                while (computeSoaColumnOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    col_count,
                    soa_cap,
                    self.options.target_layout,
                ) != null) : (col_count += 1) {}
                var rev_elem: u32 = soa_cap;
                while (rev_elem > 0) {
                    rev_elem -= 1;
                    var rev_col: u32 = col_count;
                    while (rev_col > 0) {
                        rev_col -= 1;
                        const col_info = computeSoaColumnOffsetAndType(
                            self.pool,
                            self.sym_table,
                            elem_struct_ty,
                            rev_col,
                            soa_cap,
                            self.options.target_layout,
                        ).?;
                        if (col_info.field_ty.isPrimitive()) continue;
                        const field_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            col_info.field_ty,
                            self.options.target_layout,
                        );
                        const col_ptr = try self.advanceSymbolicPtr(place_ptr, col_info.column_byte_offset);
                        const elem_off = try self.mulOffsetChecked(rev_elem, field_lay.byte_size);
                        try self.dropPlaceInVm(
                            try self.advanceSymbolicPtr(col_ptr, elem_off),
                            col_info.field_ty,
                        );
                    }
                }
            },
            .soa_vec_ty => {
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                const hdr = try self.readSoaVecHeader(place_ptr);
                if (hdr.len > 0 and hdr.cap > 0 and !hdr.data_ptr.alloc_id.isNullOrNone()) {
                    var col_count: u32 = 0;
                    while (computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        col_count,
                        hdr.cap,
                        self.options.target_layout,
                    ) != null) : (col_count += 1) {}
                    var rev_elem: u32 = hdr.len;
                    while (rev_elem > 0) {
                        rev_elem -= 1;
                        var rev_col: u32 = col_count;
                        while (rev_col > 0) {
                            rev_col -= 1;
                            const col_info = computeSoaColumnOffsetAndType(
                                self.pool,
                                self.sym_table,
                                elem_struct_ty,
                                rev_col,
                                hdr.cap,
                                self.options.target_layout,
                            ).?;
                            if (col_info.field_ty.isPrimitive()) continue;
                            const field_lay = type_system.computeTypeLayoutWithPool(
                                self.pool,
                                self.sym_table,
                                col_info.field_ty,
                                self.options.target_layout,
                            );
                            const col_ptr = try self.advanceSymbolicPtr(hdr.data_ptr, col_info.column_byte_offset);
                            const elem_off = try self.mulOffsetChecked(rev_elem, field_lay.byte_size);
                            try self.dropPlaceInVm(
                                try self.advanceSymbolicPtr(col_ptr, elem_off),
                                col_info.field_ty,
                            );
                        }
                    }
                }
                if (!hdr.data_ptr.alloc_id.isNullOrNone() and hdr.data_ptr.alloc_id.domain() == .vm_alloc) {
                    const idx = hdr.data_ptr.alloc_id.payloadIndex();
                    if (idx > 0 and idx < self.allocations.items.len and
                        self.allocations.items[idx].is_live)
                    {
                        if (hdr.cap > 0 and (hdr.alloc_raw & 0x7) == 0 and
                            try self.tryDeallocSoaViaAllocatorHandle(hdr.alloc_raw, hdr.data_ptr, elem_struct_ty, hdr.cap))
                        {} else if (self.allocations.items[idx].is_heap_alloc) {
                            try self.freeHeapMemory(hdr.data_ptr);
                        }
                    }
                }
                if (place_ptr.alloc_id.domain() == .vm_alloc) {
                    const p_idx = place_ptr.alloc_id.payloadIndex();
                    if (p_idx > 0 and p_idx < self.allocations.items.len and self.allocations.items[p_idx].is_mutable) {
                        try self.writeSoaVecHeader(place_ptr, SymbolicPtr.NULL, 0, 0, hdr.alloc_raw);
                    }
                }
            },
            .enum_ty, .optional_ty, .result_ty => {
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    ty,
                    self.options.target_layout,
                );
                const tag_ord = try self.readSumDiscriminantAt(place_ptr, ty);
                const var_pay_ty = resolveVariantPayloadType(self.pool, self.sym_table, ty, tag_ord);
                if (var_pay_ty != .unit_ty and !var_pay_ty.isError()) {
                    try self.dropPlaceInVm(
                        try self.advanceSymbolicPtr(place_ptr, sum_info.payload_offset),
                        var_pay_ty,
                    );
                }
            },
            .closure_ty => {
                if (isThreeWordClosureInVm(self.pool, ty)) {
                    const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                    const ptr_align = self.options.target_layout.ptr_align_log2;
                    const drop_marker_ptr = try self.advanceSymbolicPtr(place_ptr, ptr_width * 2);
                    const drop_marker = try self.readPointerAt(drop_marker_ptr, ptr_align);
                    const cap_env_ptr = try self.readPointerAt(place_ptr, ptr_align);
                    if (drop_marker.alloc_id.isFnAddr() and !cap_env_ptr.alloc_id.isNullOrNone()) {
                        if (place_ptr.alloc_id.domain() == .vm_alloc) {
                            const place_idx = place_ptr.alloc_id.payloadIndex();
                            if (place_idx > 0 and place_idx < self.allocations.items.len and
                                self.allocations.items[place_idx].is_mutable)
                            {
                                try self.writePointerAt(drop_marker_ptr, ptr_align, SymbolicPtr.NULL);
                            }
                        }
                        const fn_idx = drop_marker.alloc_id.payloadIndex();
                        if (fn_idx < self.callables.items.len) {
                            if (self.callables.items[fn_idx].body) |closure_body| {
                                var cap_slots: std.ArrayListUnmanaged(CapDropSlot) = .empty;
                                defer cap_slots.deinit(self.allocator);
                                const explicit_arity: usize = if (self.pool.getFnSignatureView(ty)) |sig_v|
                                    sig_v.paramCount()
                                else
                                    0;
                                const capture_len: usize = closure_body.param_count -| explicit_arity;
                                var cur_off: u64 = 0;
                                for (0..capture_len) |param_k| {
                                    if (1 + param_k >= closure_body.locals.items.len) break;
                                    const param_decl = closure_body.locals.items[1 + param_k];
                                    const cap_lay = type_system.computeTypeLayoutWithPool(
                                        self.pool,
                                        self.sym_table,
                                        param_decl.type_id,
                                        self.options.target_layout,
                                    );
                                    if (cap_lay.byte_size == 0) continue;
                                    cur_off = std.mem.alignForward(
                                        u64,
                                        cur_off,
                                        @max(@as(u64, cap_lay.align_bytes), 1),
                                    );
                                    cap_slots.append(self.allocator, .{
                                        .byte_offset = cur_off,
                                        .cap_ty = param_decl.type_id,
                                    }) catch return error.OutOfMemory;
                                    cur_off += cap_lay.byte_size;
                                }
                                var rev_k: usize = cap_slots.items.len;
                                while (rev_k > 0) {
                                    rev_k -= 1;
                                    try self.dropPlaceInVm(
                                        try self.advanceSymbolicPtr(cap_env_ptr, cap_slots.items[rev_k].byte_offset),
                                        cap_slots.items[rev_k].cap_ty,
                                    );
                                }
                            }
                        }
                        if (cap_env_ptr.alloc_id.domain() == .vm_alloc) {
                            const env_idx = cap_env_ptr.alloc_id.payloadIndex();
                            if (env_idx > 0 and env_idx < self.allocations.items.len and
                                self.allocations.items[env_idx].is_heap_alloc)
                            {
                                try self.freeHeapMemory(cap_env_ptr);
                            }
                        }
                    }
                }
            },
            .future_ty => {
                try self.cancelFutureAtPtr(place_ptr, ty);
            },
            else => {},
        }
    }

    /// Evaluates `.narrow_check` / `.try_narrow` bounds against `dst_ty`, returning `(is_in_range, converted_bits)`.
    fn checkNarrowConversion(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        dst_ty: TypeId,
    ) VmEvalError!struct { is_in_range: bool, converted_bits: u128 } {
        if (args.len < 3) return .{ .is_in_range = false, .converted_bits = 0 };
        const body = self.call_stack.items[frame_idx].body;
        const src_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
        const min_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
        const max_ty = body.getInst(MirValueId.fromInt(args[2])).type_id;

        const src_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], src_ty);
        const min_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], min_ty);
        const max_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], max_ty);
        const min_i128: i128 = @bitCast(min_bits);
        const max_i128: i128 = @bitCast(max_bits);

        const src_info = resolveIntInfo(self.pool, src_ty, self.options.target_layout) orelse
            return .{ .is_in_range = false, .converted_bits = 0 };
        const is_unrefined_u128_dst = self.pool.unwrapUnderlyingType(dst_ty) == .u128_ty and
            self.pool.getRefinementBounds(dst_ty) == null;

        if (src_info.is_signed) {
            const src_s = signExtendToI128(src_bits, src_info.bits);
            const is_ok = if (is_unrefined_u128_dst)
                src_s >= 0
            else
                (src_s >= min_i128 and src_s <= max_i128);
            return .{ .is_in_range = is_ok, .converted_bits = @bitCast(src_s) };
        }
        if (is_unrefined_u128_dst) {
            return .{ .is_in_range = true, .converted_bits = src_bits };
        }
        if (max_i128 < 0) {
            return .{ .is_in_range = false, .converted_bits = src_bits };
        }
        const min_u128: u128 = if (min_i128 <= 0) 0 else @intCast(min_i128);
        const max_u128: u128 = @intCast(max_i128);
        return .{
            .is_in_range = src_bits >= min_u128 and src_bits <= max_u128,
            .converted_bits = src_bits,
        };
    }

    /// Extracts `(data_ptr, byte_len)` from a `[u8]`, `&[u8]`, `[u8; N]`, or `&[u8; N]` `RegSlot`.
    fn extractWireBytesSpan(
        self: *MirVm,
        raw_arg_ty: TypeId,
        arg_slot: RegSlot,
    ) VmEvalError!struct { data_ptr: SymbolicPtr, byte_len: u64 } {
        const arg_ty = self.pool.unwrapUnderlyingType(raw_arg_ty);
        if (arg_ty == .str_ty) {
            const fat = try self.readFatSliceParts(arg_slot.sym_ptr);
            return .{ .data_ptr = fat.data_ptr, .byte_len = fat.elem_len };
        }
        const arg_node = self.pool.getNode(arg_ty);
        if (arg_node.tag == .slice_ty) {
            const fat = try self.readFatSliceParts(arg_slot.sym_ptr);
            return .{ .data_ptr = fat.data_ptr, .byte_len = fat.elem_len };
        }
        if (arg_node.tag == .array_ty) {
            return .{
                .data_ptr = arg_slot.sym_ptr,
                .byte_len = arg_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG,
            };
        }
        if (arg_node.tag == .ref_ty or arg_node.tag == .mut_ref_ty or arg_node.tag == .raw_ptr_ty) {
            const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(arg_node.lhs));
            if (pointee_ty == .str_ty) {
                const fat = try self.readFatSliceParts(arg_slot.sym_ptr);
                return .{ .data_ptr = fat.data_ptr, .byte_len = fat.elem_len };
            }
            const pointee_node = self.pool.getNode(pointee_ty);
            if (pointee_node.tag == .slice_ty) {
                const fat = try self.readFatSliceParts(arg_slot.sym_ptr);
                return .{ .data_ptr = fat.data_ptr, .byte_len = fat.elem_len };
            }
            if (pointee_node.tag == .array_ty) {
                return .{
                    .data_ptr = arg_slot.sym_ptr,
                    .byte_len = pointee_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG,
                };
            }
        }
        return .{ .data_ptr = SymbolicPtr.NULL, .byte_len = 0 };
    }

    /// Returns `true` if `ptr` satisfies both offset alignment and backing virtual alignment `req_align_log2`.
    fn isSymbolicPtrAlignedForView(self: *const MirVm, ptr: SymbolicPtr, req_align_log2: u8) bool {
        if (ptr.alloc_id.isNullOrNone() or ptr.alloc_id.isFnAddr()) return false;
        const req_align_bytes: u64 = @as(u64, 1) << @intCast(@min(req_align_log2, 30));
        if ((@as(u64, ptr.byte_offset) & (req_align_bytes - 1)) != 0) return false;
        return switch (ptr.alloc_id.domain()) {
            .vm_alloc => blk: {
                const idx = ptr.alloc_id.payloadIndex();
                if (idx == 0 or idx >= self.allocations.items.len) break :blk false;
                const rec = &self.allocations.items[idx];
                break :blk rec.is_live and rec.align_log2 >= req_align_log2;
            },
            .rodata_blob => blk: {
                const blob = self.rodata_pool.getBlob(ptr.alloc_id.payloadIndex()) orelse break :blk false;
                break :blk blob.align_log2 >= req_align_log2;
            },
            .string_lit => req_align_log2 == 0,
            .fn_or_none => false,
        };
    }

    /// Evaluates `MirOp.intrinsic_op` across Phase 5 and Phase 6 surface and `MIR`-internal intrinsics.
    fn evalIntrinsicOp(
        self: *MirVm,
        frame_idx: usize,
        kind: MirIntrinsicKind,
        inst: mir.MirInst,
    ) VmEvalError!RegSlot {
        const body = self.call_stack.items[frame_idx].body;
        const args: []const u32 = if (kind.hasExtraArgs() and inst.operands.rhs > 0)
            body.extra_args.items[inst.operands.lhs .. inst.operands.lhs + inst.operands.rhs]
        else
            &.{};

        switch (kind) {
            .compile_assert => {
                // `MirLowerer` emits `.compile_assert` inside `fail_bb` (or standalone with `[cond, msg?]`):
                if (args.len >= 1) {
                    const cond_slot = self.call_stack.items[frame_idx].regs[args[0]];
                    if ((cond_slot.scalar_u64 & 1) != 0) return .{ .scalar_u64 = 0 };
                }
                if (args.len >= 2) {
                    const msg_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                    const msg_bytes = try self.readStrOrFmtArgsSlotBytes(
                        msg_ty,
                        self.call_stack.items[frame_idx].regs[args[1]],
                    );
                    defer self.allocator.free(msg_bytes);
                    const owned_msg = if (self.diagnostic_sink) |sink|
                        (sink.arena.dupe(u8, msg_bytes) catch "@compile_assert failed")
                    else
                        "@compile_assert failed";
                    return self.failWithTrap(
                        error.CompileAssertionFailed,
                        .e0510_compile_assertion_failed,
                        owned_msg,
                        "`@compile_assert` failed here",
                        null,
                    );
                }
                return self.failWithTrap(
                    error.CompileAssertionFailed,
                    .e0510_compile_assertion_failed,
                    "`@compile_assert` failed during `comptime` evaluation",
                    "`@compile_assert` failed here",
                    null,
                );
            },
            .compile_error => {
                if (args.len >= 1) {
                    const msg_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                    const msg_bytes = try self.readStrOrFmtArgsSlotBytes(
                        msg_ty,
                        self.call_stack.items[frame_idx].regs[args[0]],
                    );
                    defer self.allocator.free(msg_bytes);
                    const owned_msg = if (self.diagnostic_sink) |sink|
                        (sink.arena.dupe(u8, msg_bytes) catch "@compile_error triggered")
                    else
                        "@compile_error triggered";
                    return self.failWithTrap(
                        error.CompileAssertionFailed,
                        .e0510_compile_assertion_failed,
                        owned_msg,
                        "`@compile_error` triggered here",
                        null,
                    );
                }
                return self.failWithTrap(
                    error.CompileAssertionFailed,
                    .e0510_compile_assertion_failed,
                    "`@compile_error` triggered during `comptime` evaluation",
                    "`@compile_error` triggered here",
                    null,
                );
            },
            .fmt_value => {
                var builder: std.ArrayListUnmanaged(u8) = .empty;
                defer builder.deinit(self.allocator);
                if (args.len >= 3) {
                    const val_ty = self.pool.unwrapUnderlyingType(
                        body.getInst(MirValueId.fromInt(args[0])).type_id,
                    );
                    const val_slot = self.call_stack.items[frame_idx].regs[args[0]];
                    const spec_lo: u32 = @truncate(self.call_stack.items[frame_idx].regs[args[1]].scalar_u64);
                    const spec_hi: u32 = @truncate(self.call_stack.items[frame_idx].regs[args[2]].scalar_u64);
                    try self.appendFormattedWithSpec(&builder, val_ty, val_slot, spec_lo, spec_hi);
                }
                const rodata_id = self.rodata_pool.internNullTerminated(builder.items) catch return error.OutOfMemory;
                return self.makeFatSliceSlot(
                    inst.type_id,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    builder.items.len,
                );
            },
            .embed_bytes => {
                if (args.len == 0) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@embed_bytes` requires a relative workspace path argument",
                        "missing `@embed_bytes` path",
                        null,
                    );
                }
                const path_bytes = try self.readStrSlotBytes(self.call_stack.items[frame_idx].regs[args[0]]);
                defer self.allocator.free(path_bytes);
                const origin_fid: FileId = if (args.len >= 2) blk_fid: {
                    const raw_bits = self.readIntBitsFromSlot(
                        self.call_stack.items[frame_idx].regs[args[1]],
                        .u32_ty,
                    ) catch break :blk_fid body.file_id;
                    break :blk_fid if (raw_bits <= std.math.maxInt(u32))
                        FileId.fromInt(@intCast(raw_bits))
                    else
                        body.file_id;
                } else body.file_id;
                return self.evalEmbedBytesSlotWithOrigin(path_bytes, inst.type_id, origin_fid);
            },
            .derive_debug_fmt => {
                var builder: std.ArrayListUnmanaged(u8) = .empty;
                defer builder.deinit(self.allocator);
                if (args.len >= 1) {
                    const arg_ty = self.pool.unwrapUnderlyingType(
                        body.getInst(MirValueId.fromInt(args[0])).type_id,
                    );
                    try self.appendFormattedValueMode(
                        &builder,
                        arg_ty,
                        self.call_stack.items[frame_idx].regs[args[0]],
                        true,
                    );
                }
                const rodata_id = self.rodata_pool.internNullTerminated(builder.items) catch return error.OutOfMemory;
                return self.makeFatSliceSlot(
                    inst.type_id,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    builder.items.len,
                );
            },
            .size_of => {
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    TypeId.fromInt(inst.operands.lhs),
                    self.options.target_layout,
                );
                return .{ .scalar_u64 = lay.byte_size };
            },
            .align_of => {
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    TypeId.fromInt(inst.operands.lhs),
                    self.options.target_layout,
                );
                return .{ .scalar_u64 = lay.align_bytes };
            },
            .type_name => {
                const rendered = formatCanonicalTypeName(
                    self.allocator,
                    self.pool,
                    self.sym_table,
                    TypeId.fromInt(inst.operands.lhs),
                ) catch return error.OutOfMemory;
                defer self.allocator.free(rendered);
                const rodata_id = self.rodata_pool.internNullTerminated(rendered) catch return error.OutOfMemory;
                return self.makeFatSliceSlot(
                    inst.type_id,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    rendered.len,
                );
            },
            .as_bytes => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const ref_val = MirValueId.fromInt(args[0]);
                const ref_ty = self.pool.unwrapUnderlyingType(body.getInst(ref_val).type_id);
                const ref_node = self.pool.getNode(ref_ty);
                const val_ty = if ((ref_node.tag == .ref_ty or
                    ref_node.tag == .mut_ref_ty or
                    ref_node.tag == .raw_ptr_ty) and !self.pool.isSliceRefType(ref_ty))
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(ref_node.lhs))
                else
                    ref_ty;
                const data_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const val_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    val_ty,
                    self.options.target_layout,
                );
                if (val_lay.byte_size > self.options.mem_limit) {
                    return self.failWithTrap(
                        error.ResourceLimitExceeded,
                        .e0508_comptime_resource_limit_exceeded,
                        "`@as_bytes` target exceeds `comptime` memory budget",
                        "oversized `@as_bytes` target",
                        null,
                    );
                }
                const byte_len: usize = @intCast(val_lay.byte_size);
                var stack_buf: [64]u8 = undefined;
                var heap_buf: ?[]u8 = null;
                defer if (heap_buf) |buf| self.allocator.free(buf);
                const check_buf: []u8 = if (byte_len <= stack_buf.len)
                    stack_buf[0..byte_len]
                else blk: {
                    const allocated = self.allocator.alloc(u8, byte_len) catch return error.OutOfMemory;
                    heap_buf = allocated;
                    break :blk allocated;
                };
                try self.readScalarBytes(data_ptr, 0, check_buf);

                const res_unwrapped = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_node = self.pool.getNode(res_unwrapped);
                if (res_node.tag == .ref_ty or res_node.tag == .mut_ref_ty or res_node.tag == .raw_ptr_ty) {
                    const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(res_node.lhs));
                    if (self.pool.getNode(pointee_ty).tag == .slice_ty) {
                        return self.makeFatSliceSlot(pointee_ty, data_ptr, val_lay.byte_size);
                    }
                    return .{ .sym_ptr = data_ptr };
                }
                return self.makeFatSliceSlot(res_unwrapped, data_ptr, val_lay.byte_size);
            },
            .bit_cast => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const src_val = MirValueId.fromInt(args[0]);
                const src_ty = self.pool.unwrapUnderlyingType(body.getInst(src_val).type_id);
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const src_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    src_ty,
                    self.options.target_layout,
                );
                const dst_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                if (src_lay.byte_size != dst_lay.byte_size) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@bit_cast` source and destination byte sizes must match",
                        "mismatched `@bit_cast` sizes here",
                        null,
                    );
                }
                const src_snap = try self.allocSnapshotForType(
                    src_ty,
                    mir.isZeroPadNominalType(self.pool, self.sym_table, src_ty),
                );
                try self.storeTypedSlotToMemory(
                    src_snap,
                    src_ty,
                    self.call_stack.items[frame_idx].regs[args[0]],
                );
                if (src_snap.alloc_id.domain() == .vm_alloc) {
                    const s_rec = &self.allocations.items[src_snap.alloc_id.payloadIndex()];
                    const s_off: usize = src_snap.byte_offset;
                    const byte_len: usize = @intCast(src_lay.byte_size);
                    for (0..byte_len) |off_i| {
                        if (!isByteInitialized(s_rec, s_off + off_i)) {
                            return self.failWithTrap(
                                error.UninitializedRead,
                                .e0505_comptime_uninitialized_read,
                                "read of uninitialized byte in `@bit_cast` during `comptime` evaluation",
                                "uninitialized `@bit_cast` source byte here",
                                null,
                            );
                        }
                    }
                    if (!self.isStdCoreOrOracleFrame(frame_idx) and
                        self.hasOverlappingProvenance(s_rec, src_snap.byte_offset, @intCast(src_lay.byte_size)))
                    {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "cannot `@bit_cast` pointer provenance bytes at `comptime`",
                            "pointer provenance inside `@bit_cast` source",
                            null,
                        );
                    }
                }

                const dst_snap = try self.allocSnapshotForType(dst_ty, true);
                if (src_lay.byte_size > 0) {
                    try self.copyMemoryRange(dst_snap, src_snap, src_lay.byte_size, 0);
                }
                self.sealSnapshot(dst_snap);
                return self.loadTypedSlotFromMemory(dst_snap, inst.type_id);
            },
            .from_bytes, .view_bytes => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const is_view = kind == .view_bytes;
                const bytes_val = MirValueId.fromInt(args[0]);
                const span_info = try self.extractWireBytesSpan(
                    body.getInst(bytes_val).type_id,
                    self.call_stack.items[frame_idx].regs[args[0]],
                );
                const opt_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const opt_node = self.pool.getNode(opt_ty);
                const some_pay_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(opt_node.lhs));
                const some_node = self.pool.getNode(some_pay_ty);
                const target_ty = if (is_view and
                    (some_node.tag == .ref_ty or
                        some_node.tag == .mut_ref_ty or
                        some_node.tag == .raw_ptr_ty))
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(some_node.lhs))
                else
                    some_pay_ty;
                const target_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    target_ty,
                    self.options.target_layout,
                );
                const opt_snap = try self.allocSnapshotForType(opt_ty, false);
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    opt_ty,
                    self.options.target_layout,
                );

                const is_size_ok = span_info.byte_len == target_lay.byte_size;
                const is_align_ok = !is_view or
                    self.isSymbolicPtrAlignedForView(span_info.data_ptr, target_lay.align_log2);
                if (!is_size_ok or !is_align_ok) {
                    try self.writeSumDiscriminantAt(opt_snap, opt_ty, 0);
                    self.sealSnapshot(opt_snap);
                    return .{ .sym_ptr = opt_snap };
                }

                const byte_len: usize = @intCast(target_lay.byte_size);
                var stack_buf: [64]u8 = undefined;
                var heap_buf: ?[]u8 = null;
                defer if (heap_buf) |buf| self.allocator.free(buf);
                const raw_buf: []u8 = if (byte_len <= stack_buf.len)
                    stack_buf[0..byte_len]
                else blk: {
                    const allocated = self.allocator.alloc(u8, byte_len) catch return error.OutOfMemory;
                    heap_buf = allocated;
                    break :blk allocated;
                };
                try self.readScalarBytes(span_info.data_ptr, 0, raw_buf);

                const pay_ptr = try self.advanceSymbolicPtr(opt_snap, sum_info.payload_offset);
                if (is_view) {
                    try self.writePointerAt(
                        pay_ptr,
                        self.options.target_layout.ptr_align_log2,
                        span_info.data_ptr,
                    );
                } else {
                    const val_tmp = try self.allocSnapshotForType(target_ty, true);
                    try self.writeScalarBytes(val_tmp, 0, raw_buf);
                    self.sealSnapshot(val_tmp);
                    const val_slot = try self.loadTypedSlotFromMemory(val_tmp, target_ty);
                    try self.storeTypedSlotToMemory(pay_ptr, some_pay_ty, val_slot);
                }
                try self.writeSumDiscriminantAt(opt_snap, opt_ty, 1);
                self.sealSnapshot(opt_snap);
                return .{ .sym_ptr = opt_snap };
            },
            .drop_trace => {
                if (args.len >= 1) {
                    const id_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                    const bits = try self.readIntBitsFromSlot(
                        self.call_stack.items[frame_idx].regs[args[0]],
                        id_ty,
                    );
                    const info = resolveIntInfo(self.pool, id_ty, self.options.target_layout);
                    const trace_val: i64 = if (info != null and info.?.is_signed)
                        @truncate(signExtendToI128(bits, info.?.bits))
                    else
                        @bitCast(@as(u64, @truncate(bits)));
                    self.drop_trace.append(self.allocator, trace_val) catch return error.OutOfMemory;
                }
                return .{ .scalar_u64 = 0 };
            },
            .bounds_check => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const idx_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const len_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const kind_ty = body.getInst(MirValueId.fromInt(args[2])).type_id;
                const idx_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[0]],
                    idx_ty,
                );
                const len_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    len_ty,
                );
                const container_kind = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[2]],
                    kind_ty,
                );
                const idx_info = resolveIntInfo(self.pool, idx_ty, self.options.target_layout);
                if (idx_info != null and idx_info.?.is_signed and
                    signExtendToI128(idx_u128, idx_info.?.bits) < 0)
                {
                    if (container_kind == 2) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "negative index on `#soa` column slice during `comptime` evaluation",
                            "negative `#soa` index here",
                            null,
                        );
                    }
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "negative array or slice index during `comptime` evaluation",
                        "negative index here",
                        null,
                    );
                }
                if (idx_u128 >= len_u128) {
                    if (container_kind == 1) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "array index out of bounds during `comptime` evaluation",
                            "index exceeds fixed array length",
                            null,
                        );
                    }
                    if (container_kind == 2) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "`#soa` column index out of bounds during `comptime` evaluation",
                            "`#soa` index exceeds length",
                            null,
                        );
                    }
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "slice index out of bounds during `comptime` evaluation",
                        "index exceeds slice length",
                        null,
                    );
                }
                return .{ .scalar_u64 = 0 };
            },
            .slice_range_check => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const lo_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const hi_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const len_ty = body.getInst(MirValueId.fromInt(args[2])).type_id;
                const lo_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[0]],
                    lo_ty,
                );
                const hi_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    hi_ty,
                );
                const len_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[2]],
                    len_ty,
                );
                const lo_info = resolveIntInfo(self.pool, lo_ty, self.options.target_layout);
                const hi_info = resolveIntInfo(self.pool, hi_ty, self.options.target_layout);
                const has_neg_lo = lo_info != null and lo_info.?.is_signed and
                    signExtendToI128(lo_u128, lo_info.?.bits) < 0;
                const has_neg_hi = hi_info != null and hi_info.?.is_signed and
                    signExtendToI128(hi_u128, hi_info.?.bits) < 0;
                if (has_neg_lo or has_neg_hi or lo_u128 > hi_u128 or hi_u128 > len_u128) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "slice subrange out of bounds during `comptime` evaluation",
                        "invalid slice subrange bounds here",
                        null,
                    );
                }
                return .{ .scalar_u64 = 0 };
            },
            .narrow_check => {
                const narrow_res = try self.checkNarrowConversion(frame_idx, args, inst.type_id);
                if (!narrow_res.is_in_range) {
                    return self.failWithTrap(
                        error.IntegerOverflow,
                        .e0502_integer_constant_overflow,
                        "integer `.narrow()` value out of target range during `comptime` evaluation",
                        "value outside target range here",
                        "use `.try_narrow()` if out-of-range inputs should produce `Option.None`",
                    );
                }
                return self.makeIntSlot(inst.type_id, narrow_res.converted_bits);
            },
            .try_narrow => {
                const opt_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const dst_ty = TypeId.fromInt(self.pool.getNode(opt_ty).lhs);
                const narrow_res = try self.checkNarrowConversion(frame_idx, args, dst_ty);
                const opt_snap = try self.allocSnapshotForType(opt_ty, false);
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    opt_ty,
                    self.options.target_layout,
                );
                if (narrow_res.is_in_range) {
                    const pay_slot = try self.makeIntSlot(dst_ty, narrow_res.converted_bits);
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(opt_snap, sum_info.payload_offset),
                        dst_ty,
                        pay_slot,
                    );
                    try self.writeSumDiscriminantAt(opt_snap, opt_ty, 1);
                } else {
                    try self.writeSumDiscriminantAt(opt_snap, opt_ty, 0);
                }
                self.sealSnapshot(opt_snap);
                return .{ .sym_ptr = opt_snap };
            },
            .zero_pad => {
                const outcome = try self.evalPlace(frame_idx, PlaceId.fromInt(inst.operands.lhs));
                const mp = switch (outcome) {
                    .memory_ptr => |mem_info| mem_info,
                    .constant_usize => return .{ .scalar_u64 = 0 },
                };
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    mp.pointee_ty,
                    self.options.target_layout,
                );
                _ = try self.validateAccess(mp.ptr, lay.byte_size, lay.align_log2, true);
                if (lay.byte_size > 0) {
                    const alloc_rec = &self.allocations.items[mp.ptr.alloc_id.payloadIndex()];
                    const start_off: usize = mp.ptr.byte_offset;
                    const len_usize: usize = @intCast(lay.byte_size);
                    @memset(alloc_rec.bytes[start_off .. start_off + len_usize], 0);
                    markRangeInitialized(alloc_rec, start_off, len_usize);
                    self.clearOverlappingProvenance(alloc_rec, mp.ptr.byte_offset, @intCast(lay.byte_size));
                }
                return .{ .scalar_u64 = 0 };
            },
            .drop_in_place, .drop_if_live => {
                if (kind == .drop_if_live) {
                    if (inst.operands.rhs == mir.NONE_U32) return .{ .scalar_u64 = 0 };
                    const flag_slot = self.call_stack.items[frame_idx].regs[inst.operands.rhs];
                    if ((flag_slot.scalar_u64 & 1) == 0) return .{ .scalar_u64 = 0 };
                }
                const outcome = try self.evalPlace(frame_idx, PlaceId.fromInt(inst.operands.lhs));
                const mp = switch (outcome) {
                    .memory_ptr => |mem_info| mem_info,
                    .constant_usize => return .{ .scalar_u64 = 0 },
                };
                const dropped_ty = if (inst.type_id != .unit_ty and !inst.type_id.isError())
                    inst.type_id
                else
                    mp.pointee_ty;
                try self.dropPlaceInVm(mp.ptr, dropped_ty);
                return .{ .scalar_u64 = 0 };
            },
            .abort_vacated_panic => {
                self.has_aborted_vacated_panic = true;
                return self.failWithTrap(
                    error.AbortedVacatedPanic,
                    .e0507_comptime_arithmetic_trap,
                    "panic triggered inside vacated non-`Copy` `inout` `subscript` projection window (`Fix-06B`)",
                    "immediate abort guard triggered here",
                    null,
                );
            },
            .ghost_storage_free => {
                const outcome = try self.evalPlace(frame_idx, PlaceId.fromInt(inst.operands.lhs));
                const mp = switch (outcome) {
                    .memory_ptr => |mem_info| mem_info,
                    .constant_usize => return .{ .scalar_u64 = 0 },
                };
                const pointee_unwrapped = self.pool.unwrapUnderlyingType(mp.pointee_ty);
                const ty_node = self.pool.getNode(pointee_unwrapped);
                if ((ty_node.tag == .raw_ptr_ty or ty_node.tag == .ref_ty or ty_node.tag == .mut_ref_ty) and
                    !self.pool.isSliceRefType(pointee_unwrapped))
                {
                    const target_ptr = try self.readPointerAt(
                        mp.ptr,
                        self.options.target_layout.ptr_align_log2,
                    );
                    try self.freeHeapMemory(target_ptr);
                } else {
                    try self.freeHeapMemory(mp.ptr);
                }
                return .{ .scalar_u64 = 0 };
            },
            .atomic_fence => {
                if (args.len >= 1) {
                    try self.validateAtomicOrderOperand(frame_idx, args[0]);
                }
                return .{ .scalar_u64 = 0 };
            },
            .atomic_load => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                if (args.len >= 2) {
                    try self.validateAtomicOrderOperand(frame_idx, args[1]);
                }
                const ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                return self.loadTypedSlotFromMemory(ptr, inst.type_id);
            },
            .atomic_store => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                if (args.len >= 3) {
                    try self.validateAtomicOrderOperand(frame_idx, args[2]);
                }
                const ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const val_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                try self.storeAtomicTypedSlotToMemory(
                    ptr,
                    val_ty,
                    self.call_stack.items[frame_idx].regs[args[1]],
                );
                return .{ .scalar_u64 = 0 };
            },
            .atomic_rmw_xchg => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                if (args.len >= 3) {
                    try self.validateAtomicOrderOperand(frame_idx, args[2]);
                }
                const ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const old_slot = try self.loadTypedSlotFromMemory(ptr, inst.type_id);
                try self.storeAtomicTypedSlotToMemory(
                    ptr,
                    inst.type_id,
                    self.call_stack.items[frame_idx].regs[args[1]],
                );
                return old_slot;
            },
            .atomic_rmw_add, .atomic_rmw_sub => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                if (args.len >= 3) {
                    try self.validateAtomicOrderOperand(frame_idx, args[2]);
                }
                const ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const old_slot = try self.loadTypedSlotFromMemory(ptr, inst.type_id);
                const old_bits = try self.readIntBitsFromSlot(old_slot, inst.type_id);
                const rhs_bits = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    inst.type_id,
                );
                const next_bits = if (kind == .atomic_rmw_add) old_bits +% rhs_bits else old_bits -% rhs_bits;
                const next_slot = try self.makeIntSlot(inst.type_id, next_bits);
                try self.storeAtomicTypedSlotToMemory(ptr, inst.type_id, next_slot);
                return old_slot;
            },
            .atomic_cmpxchg => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                if (args.len >= 4) {
                    try self.validateAtomicOrderOperand(frame_idx, args[3]);
                }
                if (args.len >= 5) {
                    try self.validateAtomicOrderOperand(frame_idx, args[4]);
                }
                if (args.len >= 6) {
                    const weak_ty = self.pool.unwrapUnderlyingType(
                        body.getInst(MirValueId.fromInt(args[5])).type_id,
                    );
                    const weak_slot = self.call_stack.items[frame_idx].regs[args[5]];
                    if (weak_ty == .bool_ty) {
                        _ = (weak_slot.scalar_u64 & 1) != 0;
                    } else {
                        _ = (try self.readIntBitsFromSlot(weak_slot, weak_ty)) != 0;
                    }
                }
                const ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const val_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[1])).type_id);
                const cur_slot = try self.loadTypedSlotFromMemory(ptr, val_ty);
                const exp_slot = self.call_stack.items[frame_idx].regs[args[1]];
                const des_slot = self.call_stack.items[frame_idx].regs[args[2]];
                const val_repr = classifyValueRepr(
                    self.pool,
                    self.sym_table,
                    val_ty,
                    self.options.target_layout,
                );
                const is_matched = if (val_repr == .inline_ptr)
                    (cur_slot.sym_ptr.alloc_id == exp_slot.sym_ptr.alloc_id and
                        cur_slot.sym_ptr.byte_offset == exp_slot.sym_ptr.byte_offset)
                else if (val_ty == .bool_ty)
                    ((cur_slot.scalar_u64 & 1) == (exp_slot.scalar_u64 & 1))
                else blk: {
                    const cur_bits = try self.readIntBitsFromSlot(cur_slot, val_ty);
                    const exp_bits = try self.readIntBitsFromSlot(exp_slot, val_ty);
                    break :blk cur_bits == exp_bits;
                };
                if (is_matched) {
                    try self.storeAtomicTypedSlotToMemory(ptr, val_ty, des_slot);
                }
                const pair_snap = try self.allocSnapshotForType(inst.type_id, false);
                if (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    inst.type_id,
                    0,
                    self.options.target_layout,
                )) |f0| {
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(pair_snap, f0.byte_offset),
                        f0.field_ty,
                        cur_slot,
                    );
                }
                if (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    inst.type_id,
                    1,
                    self.options.target_layout,
                )) |f1| {
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(pair_snap, f1.byte_offset),
                        f1.field_ty,
                        .{ .scalar_u64 = @intFromBool(is_matched) },
                    );
                }
                self.sealSnapshot(pair_snap);
                return .{ .sym_ptr = pair_snap };
            },
            .simd_splat => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const vec_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const vec_node = self.pool.getNode(vec_ty);
                const lane_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(vec_node.lhs));
                const lane_count: u64 = vec_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                const lane_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    lane_ty,
                    self.options.target_layout,
                );
                const snap = try self.allocSnapshotForType(vec_ty, false);
                const lane_slot = self.call_stack.items[frame_idx].regs[args[0]];
                for (0..@intCast(lane_count)) |lane_i| {
                    const off = try self.mulOffsetChecked(lane_i, lane_lay.byte_size);
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(snap, off),
                        lane_ty,
                        lane_slot,
                    );
                }
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_add, .simd_sub, .simd_mul => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const vec_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const vec_node = self.pool.getNode(vec_ty);
                const lane_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(vec_node.lhs));
                const lane_count: u64 = vec_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                const lane_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    lane_ty,
                    self.options.target_layout,
                );
                const lhs_base = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const rhs_base = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
                const snap = try self.allocSnapshotForType(vec_ty, false);
                for (0..@intCast(lane_count)) |lane_i| {
                    const off = try self.mulOffsetChecked(lane_i, lane_lay.byte_size);
                    const lhs_lane = try self.loadTypedSlotFromMemory(
                        try self.advanceSymbolicPtr(lhs_base, off),
                        lane_ty,
                    );
                    const rhs_lane = try self.loadTypedSlotFromMemory(
                        try self.advanceSymbolicPtr(rhs_base, off),
                        lane_ty,
                    );
                    const out_lane: RegSlot = if (lane_ty == .f32_ty) blk_f32: {
                        const lv = unpackF32Slot(lhs_lane);
                        const rv = unpackF32Slot(rhs_lane);
                        const res = switch (kind) {
                            .simd_add => lv + rv,
                            .simd_sub => lv - rv,
                            else => lv * rv,
                        };
                        break :blk_f32 packF32Slot(res);
                    } else if (lane_ty == .f64_ty) blk_f64: {
                        const lv = lhs_lane.scalar_f64;
                        const rv = rhs_lane.scalar_f64;
                        const res = switch (kind) {
                            .simd_add => lv + rv,
                            .simd_sub => lv - rv,
                            else => lv * rv,
                        };
                        break :blk_f64 .{ .scalar_f64 = canonicalizeF64(res) };
                    } else blk_int: {
                        const lb = try self.readIntBitsFromSlot(lhs_lane, lane_ty);
                        const rb = try self.readIntBitsFromSlot(rhs_lane, lane_ty);
                        const res = switch (kind) {
                            .simd_add => lb +% rb,
                            .simd_sub => lb -% rb,
                            else => lb *% rb,
                        };
                        break :blk_int try self.makeIntSlot(lane_ty, res);
                    };
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(snap, off),
                        lane_ty,
                        out_lane,
                    );
                }
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_reduce_add => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const vec_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const vec_node = self.pool.getNode(vec_ty);
                const lane_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(vec_node.lhs));
                const lane_count: u64 = vec_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                const lane_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    lane_ty,
                    self.options.target_layout,
                );
                const vec_base = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                if (lane_ty == .f32_ty) {
                    var acc_f32: f32 = 0.0;
                    for (0..@intCast(lane_count)) |lane_i| {
                        const off = try self.mulOffsetChecked(lane_i, lane_lay.byte_size);
                        const lane_slot = try self.loadTypedSlotFromMemory(
                            try self.advanceSymbolicPtr(vec_base, off),
                            lane_ty,
                        );
                        acc_f32 += unpackF32Slot(lane_slot);
                    }
                    return packF32Slot(acc_f32);
                }
                if (lane_ty == .f64_ty) {
                    var acc_f64: f64 = 0.0;
                    for (0..@intCast(lane_count)) |lane_i| {
                        const off = try self.mulOffsetChecked(lane_i, lane_lay.byte_size);
                        const lane_slot = try self.loadTypedSlotFromMemory(
                            try self.advanceSymbolicPtr(vec_base, off),
                            lane_ty,
                        );
                        acc_f64 += lane_slot.scalar_f64;
                    }
                    return .{ .scalar_f64 = canonicalizeF64(acc_f64) };
                }
                var acc_int: u128 = 0;
                for (0..@intCast(lane_count)) |lane_i| {
                    const off = try self.mulOffsetChecked(lane_i, lane_lay.byte_size);
                    const lane_slot = try self.loadTypedSlotFromMemory(
                        try self.advanceSymbolicPtr(vec_base, off),
                        lane_ty,
                    );
                    acc_int +%= try self.readIntBitsFromSlot(lane_slot, lane_ty);
                }
                return self.makeIntSlot(inst.type_id, acc_int);
            },
            .poll_reload => return .{ .scalar_u64 = 0 },
            .panic => {
                if (args.len >= 1) {
                    const msg_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                    const msg_bytes = try self.readStrOrFmtArgsSlotBytes(
                        msg_ty,
                        self.call_stack.items[frame_idx].regs[args[0]],
                    );
                    defer self.allocator.free(msg_bytes);
                    if (self.options.is_oracle_runtime_mode) {
                        if (self.options.stderr_capture) |err_buf| {
                            err_buf.appendSlice(self.allocator, "panic: ") catch return error.OutOfMemory;
                            err_buf.appendSlice(self.allocator, msg_bytes) catch return error.OutOfMemory;
                            err_buf.append(self.allocator, '\n') catch return error.OutOfMemory;
                        }
                    }
                    const owned_msg = if (self.diagnostic_sink) |sink|
                        (sink.arena.dupe(u8, msg_bytes) catch "@panic triggered")
                    else
                        "@panic triggered";
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        owned_msg,
                        "`@panic` triggered here",
                        null,
                    );
                }
                return self.failWithTrap(
                    error.ArithmeticTrap,
                    .e0507_comptime_arithmetic_trap,
                    "`@panic` triggered during `comptime` evaluation",
                    "`@panic` triggered here",
                    null,
                );
            },
            .trap => {
                return self.failWithTrap(
                    error.ArithmeticTrap,
                    .e0507_comptime_arithmetic_trap,
                    "explicit `@trap()` triggered",
                    "`@trap` triggered here",
                    null,
                );
            },
            .sys_write => {
                if (!self.options.is_oracle_runtime_mode) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@sys_write` host I/O syscall is forbidden during `comptime` evaluation",
                        "`@sys_write` is forbidden at `comptime`",
                        null,
                    );
                }
                if (args.len < 2) return self.makeIntSlot(inst.type_id, @bitCast(@as(i128, -1)));
                const fd_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const fd_bits = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[0]],
                    fd_ty,
                );
                const fd_i32: i32 = @truncate(signExtendToI128(fd_bits, 32));
                const span_info = try self.extractWireBytesSpan(
                    body.getInst(MirValueId.fromInt(args[1])).type_id,
                    self.call_stack.items[frame_idx].regs[args[1]],
                );
                if (span_info.byte_len > self.options.mem_limit) {
                    return self.failWithTrap(
                        error.ResourceLimitExceeded,
                        .e0508_comptime_resource_limit_exceeded,
                        "`@sys_write` buffer length exceeds memory limit",
                        "oversized `@sys_write` buffer",
                        null,
                    );
                }
                const target_capture = if (fd_i32 == 1)
                    self.options.stdout_capture
                else if (fd_i32 == 2)
                    self.options.stderr_capture
                else
                    return self.makeIntSlot(inst.type_id, @bitCast(@as(i128, -1)));

                const byte_len: usize = @intCast(span_info.byte_len);
                if (byte_len > 0) {
                    const tmp = self.allocator.alloc(u8, byte_len) catch return error.OutOfMemory;
                    defer self.allocator.free(tmp);
                    try self.readScalarBytes(span_info.data_ptr, 0, tmp);
                    if (target_capture) |cap_buf| {
                        cap_buf.appendSlice(self.allocator, tmp) catch return error.OutOfMemory;
                    }
                }
                return self.makeIntSlot(inst.type_id, @bitCast(@as(i128, @intCast(byte_len))));
            },
            .sys_exit => {
                if (!self.options.is_oracle_runtime_mode) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@sys_exit` host process termination is forbidden during `comptime` evaluation",
                        "`@sys_exit` is forbidden at `comptime`",
                        null,
                    );
                }
                var exit_i32: i32 = 0;
                if (args.len >= 1) {
                    const code_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                    const code_bits = try self.readIntBitsFromSlot(
                        self.call_stack.items[frame_idx].regs[args[0]],
                        code_ty,
                    );
                    exit_i32 = @truncate(signExtendToI128(code_bits, 32));
                }
                self.exited_with_code = exit_i32;
                return error.ProcessExited;
            },
            .subslice_make => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const base_val = MirValueId.fromInt(args[0]);
                const lo_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const hi_ty = body.getInst(MirValueId.fromInt(args[2])).type_id;
                const lo_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    lo_ty,
                );
                const hi_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[2]],
                    hi_ty,
                );
                const sub_len: u64 = @intCast(hi_u128 -| lo_u128);

                const base_ty = self.pool.unwrapUnderlyingType(body.getInst(base_val).type_id);
                const base_node = self.pool.getNode(base_ty);
                const base_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const base_data_ptr: SymbolicPtr = if (base_ty == .str_ty or
                    base_node.tag == .slice_ty or
                    base_node.tag == .soa_slice_ty)
                    (try self.readFatSliceParts(base_slot.sym_ptr)).data_ptr
                else if (base_node.tag == .ref_ty or
                    base_node.tag == .mut_ref_ty or
                    base_node.tag == .raw_ptr_ty)
                blk_ref: {
                    const pt_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(base_node.lhs));
                    const pt_tag = self.pool.getNode(pt_ty).tag;
                    if (pt_ty == .str_ty or pt_tag == .slice_ty or pt_tag == .soa_slice_ty) {
                        break :blk_ref (try self.readFatSliceParts(base_slot.sym_ptr)).data_ptr;
                    }
                    break :blk_ref base_slot.sym_ptr;
                } else base_slot.sym_ptr;

                const res_unwrapped = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_node = self.pool.getNode(res_unwrapped);
                const slice_ty = if (res_node.tag == .ref_ty or
                    res_node.tag == .mut_ref_ty or
                    res_node.tag == .raw_ptr_ty)
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(res_node.lhs))
                else
                    res_unwrapped;

                if (self.pool.isSoaSliceOrRefType(slice_ty)) {
                    const lo_u64: u64 = @intCast(lo_u128);
                    if (self.pool.isSoaSliceOrRefType(base_ty)) {
                        const soa_p = try self.readSoaSliceParts(base_slot.sym_ptr);
                        return self.makeSoaSliceSlot(
                            slice_ty,
                            soa_p.data_ptr,
                            sub_len,
                            soa_p.stride,
                            soa_p.elem_off + lo_u64,
                        );
                    }
                    if (base_node.tag == .ref_ty or base_node.tag == .mut_ref_ty or base_node.tag == .raw_ptr_ty) {
                        const pt_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(base_node.lhs));
                        if (self.pool.isSoaSliceOrRefType(pt_ty)) {
                            const soa_p = try self.readSoaSliceParts(base_slot.sym_ptr);
                            return self.makeSoaSliceSlot(
                                slice_ty,
                                soa_p.data_ptr,
                                sub_len,
                                soa_p.stride,
                                soa_p.elem_off + lo_u64,
                            );
                        }
                        const pt_node = self.pool.getNode(pt_ty);
                        const arr_cap: u64 = pt_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        return self.makeSoaSliceSlot(slice_ty, base_slot.sym_ptr, sub_len, arr_cap, lo_u64);
                    }
                    const arr_cap: u64 = base_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    return self.makeSoaSliceSlot(slice_ty, base_slot.sym_ptr, sub_len, arr_cap, lo_u64);
                }

                const elem_stride: u64 = if (slice_ty == .str_ty)
                    1
                else blk_stride: {
                    const elem_ty = self.pool.unwrapUnderlyingType(
                        TypeId.fromInt(self.pool.getNode(slice_ty).lhs),
                    );
                    break :blk_stride type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        elem_ty,
                        self.options.target_layout,
                    ).byte_size;
                };
                const byte_delta = try self.mulOffsetChecked(lo_u128, elem_stride);
                const sub_data_ptr = if (byte_delta == 0)
                    base_data_ptr
                else
                    try self.advanceSymbolicPtr(base_data_ptr, byte_delta);
                return self.makeFatSliceSlot(slice_ty, sub_data_ptr, sub_len);
            },
            .ctx_get => {
                self.context_op_counter += 1;
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const slot_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const slot_bits = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[0]],
                    slot_ty,
                );
                const slot_ord: usize = if (slot_bits < 10) @intCast(slot_bits) else 0;
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                if (type_system.ContextFieldLayout.resolveRefPointee(self.pool, self.sym_table, dst_ty)) |ctx_struct_ty| {
                    const ctx_snap = try self.allocSnapshotForType(ctx_struct_ty, true);
                    for (0..type_system.ContextFieldLayout.CANONICAL_FIELDS.len) |slot_idx| {
                        if (!self.context_slots_init[slot_idx]) continue;
                        const field_info = computeCompositeFieldOffsetAndType(
                            self.pool,
                            self.sym_table,
                            ctx_struct_ty,
                            @intCast(slot_idx),
                            self.options.target_layout,
                        ) orelse continue;
                        const field_ptr = try self.advanceSymbolicPtr(ctx_snap, field_info.byte_offset);
                        const stored_slot = self.context_slots[slot_idx];
                        const stored_ty = self.context_slot_types[slot_idx];
                        const stored_repr = classifyValueRepr(
                            self.pool,
                            self.sym_table,
                            stored_ty,
                            self.options.target_layout,
                        );
                        const field_repr = classifyValueRepr(
                            self.pool,
                            self.sym_table,
                            field_info.field_ty,
                            self.options.target_layout,
                        );
                        if (stored_repr == field_repr) {
                            try self.storeTypedSlotToMemoryAligned(field_ptr, field_info.field_ty, stored_slot, false);
                        } else if (stored_repr == .inline_ptr and field_repr == .by_value_snapshot) {
                            try self.writePointerAt(field_ptr, 0, stored_slot.sym_ptr);
                        } else if (stored_repr == .inline_scalar and field_repr == .by_value_snapshot) {
                            const field_lay = type_system.computeTypeLayoutWithPool(
                                self.pool,
                                self.sym_table,
                                field_info.field_ty,
                                self.options.target_layout,
                            );
                            if (field_lay.byte_size > 0) {
                                var word_buf: [8]u8 = @splat(0);
                                std.mem.writeInt(u64, &word_buf, stored_slot.scalar_u64, .little);
                                const copy_len: usize = @intCast(@min(field_lay.byte_size, word_buf.len));
                                try self.writeScalarBytes(field_ptr, 0, word_buf[0..copy_len]);
                            }
                        } else if (stored_repr == .by_value_snapshot and field_repr == .inline_ptr) {
                            const loaded_ptr = try self.readPointerAt(stored_slot.sym_ptr, 0);
                            try self.writePointerAt(field_ptr, 0, loaded_ptr);
                        } else if (stored_repr == .by_value_snapshot and field_repr == .inline_scalar) {
                            var word_buf: [8]u8 = @splat(0);
                            const stored_lay = type_system.computeTypeLayoutWithPool(
                                self.pool,
                                self.sym_table,
                                stored_ty,
                                self.options.target_layout,
                            );
                            const copy_len: usize = @intCast(@min(stored_lay.byte_size, word_buf.len));
                            if (copy_len > 0) {
                                try self.readScalarBytes(stored_slot.sym_ptr, 0, word_buf[0..copy_len]);
                                try self.writeScalarBytes(field_ptr, 0, word_buf[0..copy_len]);
                            }
                        }
                    }
                    self.sealSnapshot(ctx_snap);
                    return .{ .sym_ptr = ctx_snap };
                }
                const dst_repr = classifyValueRepr(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                if (self.context_slots_init[slot_ord]) {
                    const stored_slot = self.context_slots[slot_ord];
                    const stored_ty = self.context_slot_types[slot_ord];
                    const stored_repr = classifyValueRepr(
                        self.pool,
                        self.sym_table,
                        stored_ty,
                        self.options.target_layout,
                    );
                    if (stored_repr == dst_repr) {
                        return stored_slot;
                    }
                    if (stored_repr == .inline_ptr and dst_repr == .by_value_snapshot) {
                        const wrapped_snap = try self.allocSnapshotForType(dst_ty, true);
                        try self.writePointerAt(wrapped_snap, 0, stored_slot.sym_ptr);
                        self.sealSnapshot(wrapped_snap);
                        return .{ .sym_ptr = wrapped_snap };
                    }
                    if (stored_repr == .inline_scalar and dst_repr == .by_value_snapshot) {
                        const wrapped_snap = try self.allocSnapshotForType(dst_ty, true);
                        const dst_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            dst_ty,
                            self.options.target_layout,
                        );
                        if (dst_lay.byte_size > 0) {
                            var word_buf: [8]u8 = @splat(0);
                            std.mem.writeInt(u64, &word_buf, stored_slot.scalar_u64, .little);
                            const copy_len: usize = @intCast(@min(dst_lay.byte_size, word_buf.len));
                            try self.writeScalarBytes(wrapped_snap, 0, word_buf[0..copy_len]);
                        }
                        self.sealSnapshot(wrapped_snap);
                        return .{ .sym_ptr = wrapped_snap };
                    }
                    if (stored_repr == .by_value_snapshot and dst_repr == .inline_ptr) {
                        return .{ .sym_ptr = try self.readPointerAt(stored_slot.sym_ptr, 0) };
                    }
                    if (stored_repr == .by_value_snapshot and dst_repr == .inline_scalar) {
                        var word_buf: [8]u8 = @splat(0);
                        const stored_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            stored_ty,
                            self.options.target_layout,
                        );
                        const copy_len: usize = @intCast(@min(stored_lay.byte_size, word_buf.len));
                        if (copy_len > 0) {
                            try self.readScalarBytes(stored_slot.sym_ptr, 0, word_buf[0..copy_len]);
                        }
                        return .{ .scalar_u64 = std.mem.readInt(u64, &word_buf, .little) };
                    }
                    return stored_slot;
                }
                return switch (dst_repr) {
                    .inline_scalar => .{ .scalar_u64 = 0 },
                    .inline_ptr => .{ .sym_ptr = SymbolicPtr.NULL },
                    .by_value_snapshot => blk_zero_snap: {
                        const zero_snap = try self.allocSnapshotForType(dst_ty, true);
                        self.sealSnapshot(zero_snap);
                        break :blk_zero_snap .{ .sym_ptr = zero_snap };
                    },
                };
            },
            .ctx_set => {
                self.context_op_counter += 1;
                if (args.len >= 2) {
                    const slot_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                    const slot_bits = try self.readIntBitsFromSlot(
                        self.call_stack.items[frame_idx].regs[args[0]],
                        slot_ty,
                    );
                    const slot_ord: usize = if (slot_bits < 10) @intCast(slot_bits) else 0;
                    const val_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[1])).type_id);
                    self.context_slots[slot_ord] = self.call_stack.items[frame_idx].regs[args[1]];
                    self.context_slot_types[slot_ord] = val_ty;
                    self.context_slots_init[slot_ord] = true;
                }
                return .{ .scalar_u64 = 0 };
            },
            .ghost_ctx_region_push, .ghost_ctx_region_pop => {
                self.context_op_counter += 1;
                return .{ .scalar_u64 = 0 };
            },
            .async_future_make => {
                self.context_op_counter += 1;
                return self.evalAsyncFutureMake(frame_idx, args, inst.type_id);
            },
            .async_task_group_enter => {
                self.context_op_counter += 1;
                const grp_id: u32 = @intCast(self.task_groups.items.len);
                self.task_groups.append(self.allocator, .{}) catch return error.OutOfMemory;
                return .{
                    .sym_ptr = .{
                        .alloc_id = self.dangling_empty_alloc,
                        .byte_offset = grp_id + 1,
                    },
                };
            },
            .async_spawn => {
                self.context_op_counter += 1;
                return self.evalAsyncSpawn(frame_idx, args);
            },
            .async_join => {
                self.context_op_counter += 1;
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const handle_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const task_handle_id = handle_slot.sym_ptr.byte_offset;
                const fut_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const out_ty = self.pool.getFutureOutputType(fut_ty) orelse .unit_ty;
                return self.makeFutureSnapshot(fut_ty, task_handle_id, .join_task, 0, out_ty);
            },
            .async_cancel => {
                self.context_op_counter += 1;
                return self.evalAsyncCancel(frame_idx, args, inst.type_id);
            },
            .async_task_group_exit => {
                self.context_op_counter += 1;
                try self.evalAsyncTaskGroupExit(frame_idx, args);
                return .{ .scalar_u64 = 0 };
            },
            .async_yield => {
                self.context_op_counter += 1;
                const fut_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                return self.makeFutureSnapshot(fut_ty, 0, .yield_once, 0, .unit_ty);
            },
            .async_block_on => {
                self.context_op_counter += 1;
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const fut_vid = MirValueId.fromInt(args[0]);
                const fut_ty = self.pool.unwrapUnderlyingType(body.getInst(fut_vid).type_id);
                const fut_slot = self.call_stack.items[frame_idx].regs[args[0]];
                return self.blockOnFutureInVm(fut_slot.sym_ptr, fut_ty, inst.type_id);
            },
            .async_current_waker => {
                self.context_op_counter += 1;
                return self.evalAsyncCurrentWaker(inst.type_id);
            },
            .async_park_if_eq => {
                self.context_op_counter += 1;
                return self.evalAsyncParkIfEq(frame_idx, args, inst.type_id);
            },
            .async_with_timeout => {
                self.context_op_counter += 1;
                return self.evalAsyncWithTimeout(frame_idx, args, inst.type_id);
            },
            .async_for_each_chunk => {
                self.context_op_counter += 1;
                return self.evalAsyncForEachChunk(frame_idx, args, inst.type_id);
            },
            .implements => {
                const is_impl = type_system.evalStaticImplements(
                    self.pool,
                    self.sym_table,
                    self.options.target_layout,
                    TypeId.fromInt(inst.operands.lhs),
                    TypeId.fromInt(inst.operands.rhs),
                );
                return .{ .scalar_u64 = @intFromBool(is_impl) };
            },
            .int_min, .int_max, .int_bits => {
                const target_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(inst.operands.lhs));
                const info = resolveIntInfo(self.pool, target_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                if (kind == .int_bits) {
                    return self.makeIntSlot(inst.type_id, info.bits);
                }
                if (kind == .int_min) {
                    if (!info.is_signed) return self.makeIntSlot(inst.type_id, 0);
                    const min_i128: i128 = if (info.bits >= 128)
                        std.math.minInt(i128)
                    else
                        -(@as(i128, 1) << @intCast(info.bits - 1));
                    return self.makeIntSlot(inst.type_id, @bitCast(min_i128));
                }
                if (!info.is_signed) {
                    const max_u128: u128 = if (info.bits >= 128)
                        std.math.maxInt(u128)
                    else
                        (@as(u128, 1) << @intCast(info.bits)) - 1;
                    return self.makeIntSlot(inst.type_id, max_u128);
                }
                const max_i128: i128 = if (info.bits >= 128)
                    std.math.maxInt(i128)
                else
                    (@as(i128, 1) << @intCast(info.bits - 1)) - 1;
                return self.makeIntSlot(inst.type_id, @bitCast(max_i128));
            },
            .scalar_clz, .scalar_ctz, .scalar_popcnt => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const val_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const info = resolveIntInfo(self.pool, val_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const raw = maskToBitsU128(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], val_ty),
                    info.bits,
                );
                const count: u32 = switch (kind) {
                    .scalar_clz => if (raw == 0)
                        info.bits
                    else
                        @as(u32, @clz(raw)) - (128 - @as(u32, info.bits)),
                    .scalar_ctz => if (raw == 0)
                        info.bits
                    else
                        @min(@as(u32, @ctz(raw)), info.bits),
                    .scalar_popcnt => @as(u32, @popCount(raw)),
                    else => unreachable,
                };
                return .{ .scalar_u64 = count };
            },
            .scalar_bswap => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const val_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const info = resolveIntInfo(self.pool, val_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const raw = maskToBitsU128(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], val_ty),
                    info.bits,
                );
                const byte_len: usize = @intCast(@max(info.bits / 8, 1));
                var buf: [16]u8 = @splat(0);
                std.mem.writeInt(u128, &buf, raw, .little);
                std.mem.reverse(u8, buf[0..byte_len]);
                return self.makeIntSlot(inst.type_id, std.mem.readInt(u128, &buf, .little));
            },
            .scalar_rotl, .scalar_rotr => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const val_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const shift_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const info = resolveIntInfo(self.pool, val_ty, self.options.target_layout) orelse
                    return .{ .scalar_u64 = 0 };
                const raw = maskToBitsU128(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], val_ty),
                    info.bits,
                );
                if (info.bits == 0) return .{ .scalar_u64 = 0 };
                const shift_raw = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], shift_ty);
                const amt: u16 = @intCast(shift_raw % info.bits);
                if (amt == 0) return self.makeIntSlot(inst.type_id, raw);
                const opp: u16 = info.bits - amt;
                const rotated = if (kind == .scalar_rotl)
                    maskToBitsU128((raw << @intCast(amt)) | (raw >> @intCast(opp)), info.bits)
                else
                    maskToBitsU128((raw >> @intCast(amt)) | (raw << @intCast(opp)), info.bits);
                return self.makeIntSlot(inst.type_id, rotated);
            },
            .sqrt => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const arg_slot = self.call_stack.items[frame_idx].regs[args[0]];
                if (dst_ty == .f32_ty) {
                    const flt_val = unpackF32Slot(arg_slot);
                    if (flt_val < 0.0) return .{ .scalar_u64 = CANONICAL_F32_QNAN_BITS };
                    return packF32Slot(@sqrt(flt_val));
                }
                const flt_val = canonicalizeF64(arg_slot.scalar_f64);
                if (flt_val < 0.0) return .{ .scalar_f64 = @bitCast(CANONICAL_F64_QNAN_BITS) };
                return .{ .scalar_f64 = canonicalizeF64(@sqrt(flt_val)) };
            },
            .from_le_bytes, .from_be_bytes => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const dst_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    inst.type_id,
                    self.options.target_layout,
                );
                const n: usize = @intCast(@min(dst_lay.byte_size, 16));
                const span_info = try self.extractWireBytesSpan(
                    body.getInst(MirValueId.fromInt(args[0])).type_id,
                    self.call_stack.items[frame_idx].regs[args[0]],
                );
                if (span_info.byte_len < n) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "`@from_le_bytes` / `@from_be_bytes` slice shorter than destination type",
                        "byte slice is shorter than target type width",
                        null,
                    );
                }
                var buf: [16]u8 = @splat(0);
                try self.readScalarBytes(span_info.data_ptr, 0, buf[0..n]);
                if (kind == .from_be_bytes) std.mem.reverse(u8, buf[0..n]);
                const dst_snap = try self.allocSnapshotForType(inst.type_id, true);
                try self.writeScalarBytes(dst_snap, 0, buf[0..n]);
                self.sealSnapshot(dst_snap);
                return self.loadTypedSlotFromMemory(dst_snap, inst.type_id);
            },
            .to_le_bytes, .to_be_bytes => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const src_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const src_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    src_ty,
                    self.options.target_layout,
                );
                const n: usize = @intCast(@min(src_lay.byte_size, 16));
                const tmp_snap = try self.allocSnapshotForType(src_ty, true);
                try self.storeTypedSlotToMemory(tmp_snap, src_ty, self.call_stack.items[frame_idx].regs[args[0]]);
                var buf: [16]u8 = @splat(0);
                try self.readScalarBytes(tmp_snap, 0, buf[0..n]);
                if (kind == .to_be_bytes) std.mem.reverse(u8, buf[0..n]);
                const arr_snap = try self.allocSnapshotForType(inst.type_id, true);
                try self.writeScalarBytes(arr_snap, 0, buf[0..n]);
                self.sealSnapshot(arr_snap);
                return .{ .sym_ptr = arr_snap };
            },
            .ptr_is_null => {
                if (args.len < 1) return .{ .scalar_u64 = 1 };
                const sym_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                return .{ .scalar_u64 = @intFromBool(sym_ptr.alloc_id.isNullOrNone()) };
            },
            .ptr_offset => {
                if (args.len < 3) return .{ .sym_ptr = SymbolicPtr.NULL };
                const base_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const ptr_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(ptr_ty).lhs));
                const stride: u64 = if (pointee_ty == .opaque_ty)
                    1
                else
                    type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        pointee_ty,
                        self.options.target_layout,
                    ).byte_size;
                const delta_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const delta_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], delta_ty);
                const mode_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .u32_ty);
                const ptr_bits: u16 = @as(u16, self.options.target_layout.ptr_byte_size) * 8;
                const signed_elems: i128 = switch (mode_bits) {
                    0 => if (delta_bits > std.math.maxInt(i64))
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "pointer `.add()` offset overflowed bounds at `comptime`",
                            "pointer offset overflow",
                            null,
                        )
                    else
                        @intCast(delta_bits),
                    1 => if (delta_bits > std.math.maxInt(i64))
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "pointer `.sub()` offset overflowed bounds at `comptime`",
                            "pointer offset overflow",
                            null,
                        )
                    else
                        -@as(i128, @intCast(delta_bits)),
                    else => signExtendToI128(delta_bits, ptr_bits),
                };
                if (signed_elems == 0 or stride == 0) return .{ .sym_ptr = base_ptr };
                if (base_ptr.alloc_id.isNullOrNone() or base_ptr.alloc_id.isFnAddr()) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "cannot offset null or function pointer at `comptime`",
                        "invalid base pointer here",
                        null,
                    );
                }
                const byte_delta = std.math.mul(i128, signed_elems, @as(i128, @intCast(stride))) catch {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "pointer byte offset overflowed bounds at `comptime`",
                        "pointer offset overflow",
                        null,
                    );
                };
                const next_off = @as(i128, base_ptr.byte_offset) + byte_delta;
                if (next_off < 0 or next_off > std.math.maxInt(u32)) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "pointer offset out of allocation bounds at `comptime`",
                        "out-of-bounds pointer offset",
                        null,
                    );
                }
                return .{ .sym_ptr = .{ .alloc_id = base_ptr.alloc_id, .byte_offset = @intCast(next_off) } };
            },
            .memcpy, .memmove => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const dst_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const src_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
                const byte_len_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .usize_ty);
                if (byte_len_u128 == 0) return .{ .scalar_u64 = 0 };
                if (byte_len_u128 > self.options.mem_limit) {
                    return self.failWithTrap(
                        error.ResourceLimitExceeded,
                        .e0508_comptime_resource_limit_exceeded,
                        "`@memcpy`/`@memmove` length exceeds `comptime` memory limit",
                        "oversized copy length",
                        null,
                    );
                }
                const byte_len: u64 = @intCast(byte_len_u128);
                if (kind == .memcpy and dst_ptr.alloc_id == src_ptr.alloc_id and
                    @as(u64, dst_ptr.byte_offset) < @as(u64, src_ptr.byte_offset) + byte_len and
                    @as(u64, src_ptr.byte_offset) < @as(u64, dst_ptr.byte_offset) + byte_len)
                {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "overlapping regions passed to `@memcpy` during `comptime` evaluation; use `@memmove`",
                        "overlapping `@memcpy` regions here",
                        null,
                    );
                }
                try self.copyMemoryRange(dst_ptr, src_ptr, byte_len, 0);
                return .{ .scalar_u64 = 0 };
            },
            .memset => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const dst_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const fill_u8: u8 = @truncate(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .u8_ty),
                );
                const byte_len_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .usize_ty);
                if (byte_len_u128 == 0) return .{ .scalar_u64 = 0 };
                if (byte_len_u128 > self.options.mem_limit) {
                    return self.failWithTrap(
                        error.ResourceLimitExceeded,
                        .e0508_comptime_resource_limit_exceeded,
                        "`@memset` length exceeds `comptime` memory limit",
                        "oversized `@memset` length",
                        null,
                    );
                }
                const byte_len: u64 = @intCast(byte_len_u128);
                _ = try self.validateAccess(dst_ptr, byte_len, 0, true);
                const alloc_rec = &self.allocations.items[dst_ptr.alloc_id.payloadIndex()];
                const start_off: usize = dst_ptr.byte_offset;
                const len_usize: usize = @intCast(byte_len);
                @memset(alloc_rec.bytes[start_off .. start_off + len_usize], fill_u8);
                markRangeInitialized(alloc_rec, start_off, len_usize);
                self.clearOverlappingProvenance(alloc_rec, dst_ptr.byte_offset, @intCast(byte_len));
                return .{ .scalar_u64 = 0 };
            },
            .ptr_copy, .ptr_copy_nonoverlapping => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const src_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const dst_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
                const count_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .usize_ty);
                const ptr_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(ptr_ty).lhs));
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                const total_bytes = try self.mulOffsetChecked(count_u128, elem_lay.byte_size);
                if (total_bytes == 0) return .{ .scalar_u64 = 0 };
                if (kind == .ptr_copy_nonoverlapping and dst_ptr.alloc_id == src_ptr.alloc_id and
                    @as(u64, dst_ptr.byte_offset) < @as(u64, src_ptr.byte_offset) + total_bytes and
                    @as(u64, src_ptr.byte_offset) < @as(u64, dst_ptr.byte_offset) + total_bytes)
                {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "overlapping regions passed to `@ptr_copy_nonoverlapping` at `comptime`",
                        "overlapping copy regions here",
                        null,
                    );
                }
                try self.copyMemoryRange(dst_ptr, src_ptr, total_bytes, elem_lay.align_log2);
                return .{ .scalar_u64 = 0 };
            },
            .ptr_read => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const src_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                return self.loadTypedSlotFromMemory(src_ptr, inst.type_id);
            },
            .ptr_write => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const dst_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const val_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                try self.storeTypedSlotToMemory(dst_ptr, val_ty, self.call_stack.items[frame_idx].regs[args[1]]);
                return .{ .scalar_u64 = 0 };
            },
            .ptr_drop_in_place => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const target_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const ptr_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                if (self.pool.isDynTraitPointee(ptr_ty)) {
                    const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                    const ptr_align = self.options.target_layout.ptr_align_log2;
                    const data_ptr = try self.readPointerAt(target_ptr, ptr_align);
                    const vtable_ptr = try self.readPointerAt(
                        try self.advanceSymbolicPtr(target_ptr, ptr_width),
                        ptr_align,
                    );
                    if (!data_ptr.alloc_id.isNullOrNone() and !vtable_ptr.alloc_id.isNullOrNone()) {
                        const vt_size = try self.readUsizeAt(vtable_ptr);
                        const drop_ty_raw = try self.readUsizeAt(
                            try self.advanceSymbolicPtr(vtable_ptr, @as(u64, 2) * ptr_width),
                        );
                        if (vt_size > 0 and drop_ty_raw != 0 and drop_ty_raw <= std.math.maxInt(u32)) {
                            try self.dropPlaceInVm(data_ptr, TypeId.fromInt(@intCast(drop_ty_raw)));
                        }
                    }
                    return .{ .scalar_u64 = 0 };
                }
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(ptr_ty).lhs));
                try self.dropPlaceInVm(target_ptr, elem_ty);
                return .{ .scalar_u64 = 0 };
            },
            .forget => return .{ .scalar_u64 = 0 },
            .slice_split_at => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const slice_ref_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const mid_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .usize_ty);
                const fat = try self.readFatSliceParts(slice_ref_ptr);
                if (mid_u128 > fat.elem_len) {
                    return self.failWithTrap(
                        error.OutOfBounds,
                        .e0504_comptime_out_of_bounds,
                        "slice `split_at` index exceeds slice length during `comptime` evaluation",
                        "`split_at` midpoint out of bounds here",
                        null,
                    );
                }
                const mid_u64: u64 = @intCast(mid_u128);
                const tuple_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const tuple_elems = self.pool.getTupleElements(tuple_ty);
                const half_ref_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(tuple_elems[0]));
                const inner_slice_ty = self.pool.unwrapUnderlyingType(
                    TypeId.fromInt(self.pool.getNode(half_ref_ty).lhs),
                );
                const elem_ty = self.pool.unwrapUnderlyingType(
                    TypeId.fromInt(self.pool.getNode(inner_slice_ty).lhs),
                );
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                const mid_bytes = try self.mulOffsetChecked(mid_u64, elem_lay.byte_size);
                const left_slot = try self.makeFatSliceSlot(inner_slice_ty, fat.data_ptr, mid_u64);
                const right_len = fat.elem_len - mid_u64;
                const right_data_ptr = if (right_len == 0 and fat.data_ptr.alloc_id.isNullOrNone())
                    SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                else if (mid_bytes == 0)
                    fat.data_ptr
                else
                    try self.advanceSymbolicPtr(fat.data_ptr, mid_bytes);
                const right_slot = try self.makeFatSliceSlot(inner_slice_ty, right_data_ptr, right_len);

                const tuple_snap = try self.allocSnapshotForType(tuple_ty, false);
                if (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    tuple_ty,
                    0,
                    self.options.target_layout,
                )) |f0| {
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(tuple_snap, f0.byte_offset),
                        half_ref_ty,
                        left_slot,
                    );
                }
                if (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    tuple_ty,
                    1,
                    self.options.target_layout,
                )) |f1| {
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(tuple_snap, f1.byte_offset),
                        half_ref_ty,
                        right_slot,
                    );
                }
                self.sealSnapshot(tuple_snap);
                return .{ .sym_ptr = tuple_snap };
            },
            .slice_reverse => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const slice_ref_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const fat = try self.readFatSliceParts(slice_ref_ptr);
                const ref_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const slice_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(ref_ty).lhs));
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(slice_ty).lhs));
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                if (fat.elem_len >= 2 and elem_lay.byte_size > 0) {
                    const tmp_ptr = try self.allocSnapshotForType(elem_ty, false);
                    var lo_idx: u64 = 0;
                    var hi_idx: u64 = fat.elem_len - 1;
                    while (lo_idx < hi_idx) {
                        try self.tickStepBudget();
                        const lo_ptr = try self.advanceSymbolicPtr(
                            fat.data_ptr,
                            try self.mulOffsetChecked(lo_idx, elem_lay.byte_size),
                        );
                        const hi_ptr = try self.advanceSymbolicPtr(
                            fat.data_ptr,
                            try self.mulOffsetChecked(hi_idx, elem_lay.byte_size),
                        );
                        try self.copyMemoryRange(tmp_ptr, lo_ptr, elem_lay.byte_size, elem_lay.align_log2);
                        try self.copyMemoryRange(lo_ptr, hi_ptr, elem_lay.byte_size, elem_lay.align_log2);
                        try self.copyMemoryRange(hi_ptr, tmp_ptr, elem_lay.byte_size, elem_lay.align_log2);
                        lo_idx += 1;
                        hi_idx -= 1;
                    }
                }
                return .{ .scalar_u64 = 0 };
            },
            .slice_from_raw_parts => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const raw_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const len_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .usize_ty);
                const res_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_node = self.pool.getNode(res_ty);
                const slice_ty = if (res_node.tag == .ref_ty or res_node.tag == .mut_ref_ty)
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(res_node.lhs))
                else
                    res_ty;
                return self.makeFatSliceSlot(slice_ty, raw_ptr, @intCast(len_u128));
            },
            .str_from_utf8_unchecked => {
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const span_info = try self.extractWireBytesSpan(
                    body.getInst(MirValueId.fromInt(args[0])).type_id,
                    self.call_stack.items[frame_idx].regs[args[0]],
                );
                return self.makeFatSliceSlot(.str_ty, span_info.data_ptr, span_info.byte_len);
            },
            .soa_vec_new => {
                const alloc_raw = if (args.len >= 1)
                    try self.extractAllocRawFromSlot(
                        frame_idx,
                        body.getInst(MirValueId.fromInt(args[0])).type_id,
                        self.call_stack.items[frame_idx].regs[args[0]],
                    )
                else
                    0;
                const vec_snap = try self.allocSnapshotForType(inst.type_id, true);
                try self.writeSoaVecHeader(vec_snap, SymbolicPtr.NULL, 0, 0, alloc_raw);
                self.sealSnapshot(vec_snap);
                return .{ .sym_ptr = vec_snap };
            },
            .soa_vec_with_cap => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const alloc_raw = try self.extractAllocRawFromSlot(
                    frame_idx,
                    body.getInst(MirValueId.fromInt(args[0])).type_id,
                    self.call_stack.items[frame_idx].regs[args[0]],
                );
                const cap_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .usize_ty);
                const is_try = (try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .u32_ty)) != 0;
                const out_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const vec_ty = if (is_try)
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(out_ty).lhs))
                else
                    out_ty;
                const elem_struct_ty = self.pool.unwrapUnderlyingType(
                    TypeId.fromInt(self.pool.getNode(vec_ty).lhs),
                );
                const vec_snap = try self.allocSnapshotForType(vec_ty, true);
                try self.writeSoaVecHeader(vec_snap, SymbolicPtr.NULL, 0, 0, alloc_raw);
                const alloc_ok = if (cap_u128 == 0)
                    true
                else
                    try self.reallocSoaVecBuffer(vec_snap, elem_struct_ty, @intCast(@min(cap_u128, std.math.maxInt(u64))), is_try);
                self.sealSnapshot(vec_snap);
                if (!is_try) return .{ .sym_ptr = vec_snap };

                const res_snap = try self.allocSnapshotForType(out_ty, true);
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    out_ty,
                    self.options.target_layout,
                );
                if (alloc_ok) {
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(res_snap, sum_info.payload_offset),
                        vec_ty,
                        .{ .sym_ptr = vec_snap },
                    );
                    try self.writeSumDiscriminantAt(res_snap, out_ty, 0);
                } else {
                    try self.writeSumDiscriminantAt(res_snap, out_ty, 1);
                }
                self.sealSnapshot(res_snap);
                return .{ .sym_ptr = res_snap };
            },
            .soa_vec_len, .soa_vec_cap => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const hdr = try self.readSoaVecHeader(vec_ptr);
                return self.makeIntSlot(inst.type_id, if (kind == .soa_vec_len) hdr.len else hdr.cap);
            },
            .soa_vec_push => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const elem_slot = self.call_stack.items[frame_idx].regs[args[1]];
                const is_try = (try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .u32_ty)) != 0;
                const vec_ref_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const vec_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ref_ty).lhs));
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ty).lhs));
                var hdr = try self.readSoaVecHeader(vec_ptr);
                var alloc_ok = true;
                if (hdr.len >= hdr.cap) {
                    alloc_ok = try self.reallocSoaVecBuffer(vec_ptr, elem_struct_ty, @as(u64, hdr.len) + 1, is_try);
                    hdr = try self.readSoaVecHeader(vec_ptr);
                }
                if (alloc_ok) {
                    try self.storeSoaArrayElementFromSlot(
                        hdr.data_ptr,
                        elem_struct_ty,
                        hdr.cap,
                        hdr.len,
                        elem_slot,
                    );
                    try self.writeSoaVecHeader(vec_ptr, hdr.data_ptr, hdr.len + 1, hdr.cap, hdr.alloc_raw);
                } else if (!type_system.isTrivialDropType(self.pool, self.sym_table, elem_struct_ty)) {
                    const drop_snap = try self.allocSnapshotForType(elem_struct_ty, true);
                    try self.storeTypedSlotToMemory(drop_snap, elem_struct_ty, elem_slot);
                    try self.dropPlaceInVm(drop_snap, elem_struct_ty);
                }
                if (!is_try) return .{ .scalar_u64 = 0 };
                const out_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_snap = try self.allocSnapshotForType(out_ty, true);
                try self.writeSumDiscriminantAt(res_snap, out_ty, if (alloc_ok) 0 else 1);
                self.sealSnapshot(res_snap);
                return self.loadTypedSlotFromMemory(res_snap, out_ty);
            },
            .soa_vec_pop => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const opt_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(opt_ty).lhs));
                const hdr = try self.readSoaVecHeader(vec_ptr);
                const opt_snap = try self.allocSnapshotForType(opt_ty, true);
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    opt_ty,
                    self.options.target_layout,
                );
                if (hdr.len == 0) {
                    try self.writeSumDiscriminantAt(opt_snap, opt_ty, 0);
                    self.sealSnapshot(opt_snap);
                    return self.loadTypedSlotFromMemory(opt_snap, opt_ty);
                }
                const pop_idx = hdr.len - 1;
                const elem_snap = try self.allocSnapshotForType(elem_struct_ty, true);
                const dst_packed = isPackedStructType(self.pool, self.sym_table, elem_struct_ty);
                var field_ord: u32 = 0;
                while (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    field_ord,
                    self.options.target_layout,
                )) |dst_field| : (field_ord += 1) {
                    const src_col = computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        field_ord,
                        hdr.cap,
                        self.options.target_layout,
                    ) orelse break;
                    const field_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        src_col.field_ty,
                        self.options.target_layout,
                    );
                    const col_base = try self.advanceSymbolicPtr(hdr.data_ptr, src_col.column_byte_offset);
                    const src_field_ptr = try self.advanceSymbolicPtr(
                        col_base,
                        try self.mulOffsetChecked(pop_idx, field_lay.byte_size),
                    );
                    const dst_field_ptr = try self.advanceSymbolicPtr(elem_snap, dst_field.byte_offset);
                    try self.copyMemoryRange(
                        dst_field_ptr,
                        src_field_ptr,
                        field_lay.byte_size,
                        if (dst_packed) 0 else field_lay.align_log2,
                    );
                }
                self.sealSnapshot(elem_snap);
                try self.writeSoaVecHeader(vec_ptr, hdr.data_ptr, pop_idx, hdr.cap, hdr.alloc_raw);
                const elem_slot = try self.loadTypedSlotFromMemory(elem_snap, elem_struct_ty);
                try self.storeTypedSlotToMemory(
                    try self.advanceSymbolicPtr(opt_snap, sum_info.payload_offset),
                    elem_struct_ty,
                    elem_slot,
                );
                try self.writeSumDiscriminantAt(opt_snap, opt_ty, 1);
                self.sealSnapshot(opt_snap);
                return self.loadTypedSlotFromMemory(opt_snap, opt_ty);
            },
            .soa_vec_clear => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const vec_ref_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const vec_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ref_ty).lhs));
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ty).lhs));
                const hdr = try self.readSoaVecHeader(vec_ptr);
                if (hdr.len > 0 and hdr.cap > 0 and !hdr.data_ptr.alloc_id.isNullOrNone() and
                    !type_system.isTrivialDropType(self.pool, self.sym_table, elem_struct_ty))
                {
                    var col_count: u32 = 0;
                    while (computeSoaColumnOffsetAndType(
                        self.pool,
                        self.sym_table,
                        elem_struct_ty,
                        col_count,
                        hdr.cap,
                        self.options.target_layout,
                    ) != null) : (col_count += 1) {}
                    var rev_elem: u32 = hdr.len;
                    while (rev_elem > 0) {
                        rev_elem -= 1;
                        var rev_col: u32 = col_count;
                        while (rev_col > 0) {
                            rev_col -= 1;
                            const col_info = computeSoaColumnOffsetAndType(
                                self.pool,
                                self.sym_table,
                                elem_struct_ty,
                                rev_col,
                                hdr.cap,
                                self.options.target_layout,
                            ).?;
                            if (col_info.field_ty.isPrimitive()) continue;
                            const field_lay = type_system.computeTypeLayoutWithPool(
                                self.pool,
                                self.sym_table,
                                col_info.field_ty,
                                self.options.target_layout,
                            );
                            const col_ptr = try self.advanceSymbolicPtr(hdr.data_ptr, col_info.column_byte_offset);
                            const elem_off = try self.mulOffsetChecked(rev_elem, field_lay.byte_size);
                            try self.dropPlaceInVm(
                                try self.advanceSymbolicPtr(col_ptr, elem_off),
                                col_info.field_ty,
                            );
                        }
                    }
                }
                try self.writeSoaVecHeader(vec_ptr, hdr.data_ptr, 0, hdr.cap, hdr.alloc_raw);
                return .{ .scalar_u64 = 0 };
            },
            .soa_vec_reserve => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const add_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .usize_ty);
                const is_try = (try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .u32_ty)) != 0;
                const vec_ref_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const vec_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ref_ty).lhs));
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ty).lhs));
                const hdr = try self.readSoaVecHeader(vec_ptr);
                const needed_u128 = @as(u128, hdr.len) + add_u128;
                const alloc_ok = if (needed_u128 > std.math.maxInt(u32)) blk_ov: {
                    if (!is_try) {
                        return self.failWithTrap(
                            error.ResourceLimitExceeded,
                            .e0508_comptime_resource_limit_exceeded,
                            "`#soa Vec` capacity overflowed `u32` limit",
                            "`#soa Vec` reserve overflow",
                            null,
                        );
                    }
                    break :blk_ov false;
                } else try self.reallocSoaVecBuffer(vec_ptr, elem_struct_ty, @intCast(needed_u128), is_try);
                if (!is_try) return .{ .scalar_u64 = 0 };
                const out_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_snap = try self.allocSnapshotForType(out_ty, true);
                try self.writeSumDiscriminantAt(res_snap, out_ty, if (alloc_ok) 0 else 1);
                self.sealSnapshot(res_snap);
                return self.loadTypedSlotFromMemory(res_snap, out_ty);
            },
            .soa_vec_as_slice => {
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const hdr = try self.readSoaVecHeader(vec_ptr);
                const data_ptr = if (hdr.len == 0 or hdr.data_ptr.alloc_id.isNullOrNone())
                    SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                else
                    hdr.data_ptr;
                return self.makeSoaSliceSlot(inst.type_id, data_ptr, hdr.len, hdr.cap, 0);
            },
            .soa_vec_col_slice => {
                if (args.len < 3) return .{ .sym_ptr = SymbolicPtr.NULL };
                const vec_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const field_ord: u32 = @truncate(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .u32_ty),
                );
                const vec_ref_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const vec_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ref_ty).lhs));
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(vec_ty).lhs));
                const hdr = try self.readSoaVecHeader(vec_ptr);
                const col = computeSoaColumnOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    field_ord,
                    hdr.cap,
                    self.options.target_layout,
                ) orelse return self.failWithTrap(
                    error.OutOfBounds,
                    .e0504_comptime_out_of_bounds,
                    "invalid `#soa Vec` column ordinal at `comptime`",
                    "invalid `#soa Vec` column",
                    null,
                );
                const col_ptr = if (hdr.len == 0 or hdr.cap == 0 or hdr.data_ptr.alloc_id.isNullOrNone())
                    SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                else
                    try self.advanceSymbolicPtr(hdr.data_ptr, col.column_byte_offset);
                const res_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const res_node = self.pool.getNode(res_ty);
                const slice_ty = if (res_node.tag == .ref_ty or res_node.tag == .mut_ref_ty)
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(res_node.lhs))
                else
                    res_ty;
                return self.makeFatSliceSlot(slice_ty, col_ptr, hdr.len);
            },
            .ctx_next_rng_seed => {
                self.context_op_counter += 1;
                var cur_seed: u64 = 0;
                if (self.context_slots_init[2]) {
                    const stored_ty = self.context_slot_types[2];
                    const stored_repr = classifyValueRepr(
                        self.pool,
                        self.sym_table,
                        stored_ty,
                        self.options.target_layout,
                    );
                    if (stored_repr == .by_value_snapshot) {
                        var buf8: [8]u8 = @splat(0);
                        try self.readScalarBytes(self.context_slots[2].sym_ptr, 0, &buf8);
                        cur_seed = std.mem.readInt(u64, &buf8, .little);
                    } else {
                        cur_seed = self.context_slots[2].scalar_u64;
                    }
                }
                const base_seed: u64 = if (cur_seed == 0) 0x9E37_79B9_7F4A_7C15 else cur_seed;
                const next_seed: u64 = base_seed +% 0x2D35_8DCC_AA6C_78A5;
                self.context_slots[2] = .{ .scalar_u64 = next_seed };
                self.context_slot_types[2] = .u64_ty;
                self.context_slots_init[2] = true;
                var mixed: u64 = next_seed;
                mixed = (mixed ^ (mixed >> 30)) *% 0xBF58_476D_1CE4_E5B9;
                mixed = (mixed ^ (mixed >> 27)) *% 0x94D0_49BB_1331_11EB;
                mixed = mixed ^ (mixed >> 31);
                return .{ .scalar_u64 = mixed };
            },
            .tls_scratch_ptr => {
                self.context_op_counter += 1;
                if (self.tls_scratch_alloc == .none) {
                    self.tls_scratch_alloc = try self.allocMemory(64, 4, true, false, true, 0, self.active_inst_span);
                }
                return .{ .sym_ptr = .{ .alloc_id = self.tls_scratch_alloc, .byte_offset = 0 } };
            },
            .tls_alloc_state => {
                self.context_op_counter += 1;
                if (self.tls_alloc_state_alloc == .none) {
                    self.tls_alloc_state_alloc = try self.allocMemory(
                        384,
                        4,
                        true,
                        false,
                        true,
                        0,
                        self.active_inst_span,
                    );
                }
                return .{ .sym_ptr = .{ .alloc_id = self.tls_alloc_state_alloc, .byte_offset = 0 } };
            },
            .fmt_write => {
                self.context_op_counter += 1;
                return self.evalFmtWriteInVm(body, frame_idx, args, inst.type_id);
            },
            .sys_mmap => {
                if (!self.isStdCoreOrOracleFrame(frame_idx)) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@sys_mmap` OS virtual memory syscall is forbidden at `comptime`",
                        "`@sys_mmap` forbidden here",
                        null,
                    );
                }
                self.context_op_counter += 1;
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const len_u128 = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], .usize_ty);
                if (len_u128 == 0 or len_u128 > self.options.mem_limit -| self.bytes_used) {
                    return .{ .sym_ptr = SymbolicPtr.NULL };
                }
                const mapped_id = self.allocMemory(
                    @intCast(len_u128),
                    16,
                    true,
                    false,
                    true,
                    0,
                    self.active_inst_span,
                ) catch return .{ .sym_ptr = SymbolicPtr.NULL };
                return .{ .sym_ptr = .{ .alloc_id = mapped_id, .byte_offset = 0 } };
            },
            .sys_munmap => {
                if (!self.isStdCoreOrOracleFrame(frame_idx)) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@sys_munmap` OS virtual memory syscall is forbidden at `comptime`",
                        "`@sys_munmap` forbidden here",
                        null,
                    );
                }
                self.context_op_counter += 1;
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                if (ptr.alloc_id.isNullOrNone()) return .{ .scalar_u64 = 0 };
                if (ptr.alloc_id.domain() != .vm_alloc or ptr.byte_offset != 0) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "invalid base pointer passed to `@sys_munmap`",
                        "invalid `@sys_munmap` pointer",
                        null,
                    );
                }
                const slot_idx = ptr.alloc_id.payloadIndex();
                if (slot_idx == 0 or slot_idx >= self.allocations.items.len or !self.allocations.items[slot_idx].is_live) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "double-unmap or invalid region passed to `@sys_munmap`",
                        "already unmapped pointer here",
                        null,
                    );
                }
                if (self.allocations.items[slot_idx].is_heap_alloc and self.live_heap_allocs > 0) {
                    self.live_heap_allocs -= 1;
                }
                self.bytes_used -|= self.allocations.items[slot_idx].bytes.len;
                self.allocations.items[slot_idx].is_live = false;
                return .{ .scalar_u64 = 0 };
            },
            .wasm_memory_grow => {
                if (!self.isStdCoreOrOracleFrame(frame_idx)) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@wasm_memory_grow` is forbidden during `comptime` evaluation",
                        "`@wasm_memory_grow` forbidden here",
                        null,
                    );
                }
                self.context_op_counter += 1;
                const fail_sentinel = std.math.maxInt(u128);
                if (args.len < 2) return self.makeIntSlot(inst.type_id, fail_sentinel);
                const pages_u128 = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    .usize_ty,
                );
                const bytes_u128 = pages_u128 *| 65536;
                if (bytes_u128 > self.options.mem_limit -| self.bytes_used) {
                    return self.makeIntSlot(inst.type_id, fail_sentinel);
                }
                if (bytes_u128 == 0) {
                    const aligned_cur = std.mem.alignForward(u64, self.next_vaddr, 65536);
                    return self.makeIntSlot(inst.type_id, aligned_cur >> 16);
                }
                const grow_id = self.allocMemory(
                    @intCast(bytes_u128),
                    16,
                    true,
                    false,
                    true,
                    0,
                    self.active_inst_span,
                ) catch return self.makeIntSlot(inst.type_id, fail_sentinel);
                const vaddr = try self.ptrToVirtualAddr(.{ .alloc_id = grow_id, .byte_offset = 0 }, 16);
                return self.makeIntSlot(inst.type_id, vaddr >> 16);
            },
            .simd_load_unaligned => {
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const src_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                const byte_len: usize = @intCast(@min(lay.byte_size, 512));
                var buf: [512]u8 = @splat(0);
                try self.readScalarBytes(src_ptr, 0, buf[0..byte_len]);
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, buf[0..byte_len]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_and, .simd_or, .simd_xor => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                const byte_len: usize = @intCast(@min(lay.byte_size, 512));
                var lhs_buf: [512]u8 = @splat(0);
                var rhs_buf: [512]u8 = @splat(0);
                var out_buf: [512]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, lhs_buf[0..byte_len]);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[1]].sym_ptr, 0, rhs_buf[0..byte_len]);
                for (0..byte_len) |i| {
                    out_buf[i] = switch (kind) {
                        .simd_and => lhs_buf[i] & rhs_buf[i],
                        .simd_or => lhs_buf[i] | rhs_buf[i],
                        else => lhs_buf[i] ^ rhs_buf[i],
                    };
                }
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, out_buf[0..byte_len]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_eq, .simd_gt_s8, .simd_lt_s8 => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                const byte_len: usize = @intCast(@min(lay.byte_size, 512));
                var lhs_buf: [512]u8 = @splat(0);
                var rhs_buf: [512]u8 = @splat(0);
                var out_buf: [512]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, lhs_buf[0..byte_len]);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[1]].sym_ptr, 0, rhs_buf[0..byte_len]);
                for (0..byte_len) |i| {
                    const lhs_s8: i8 = @bitCast(lhs_buf[i]);
                    const rhs_s8: i8 = @bitCast(rhs_buf[i]);
                    const cond = switch (kind) {
                        .simd_eq => lhs_buf[i] == rhs_buf[i],
                        .simd_gt_s8 => lhs_s8 > rhs_s8,
                        else => lhs_s8 < rhs_s8,
                    };
                    out_buf[i] = if (cond) 0xFF else 0x00;
                }
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, out_buf[0..byte_len]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_swizzle => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                const swiz_len: usize = @intCast(@min(lay.byte_size, 16));
                var tbl_buf: [16]u8 = @splat(0);
                var idx_buf: [16]u8 = @splat(0);
                var out_buf: [16]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, tbl_buf[0..swiz_len]);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[1]].sym_ptr, 0, idx_buf[0..swiz_len]);
                for (0..16) |i| {
                    out_buf[i] = if (idx_buf[i] < 16) tbl_buf[idx_buf[i]] else 0;
                }
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, out_buf[0..swiz_len]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_rotl, .simd_rotr, .simd_shl, .simd_shr => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const dst_node = self.pool.getNode(dst_ty);
                if (dst_node.tag != .array_ty) return .{ .sym_ptr = SymbolicPtr.NULL };
                const lane_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(dst_node.lhs));
                const lane_count: usize = dst_node.rhs;
                const lane_info = resolveIntInfo(self.pool, lane_ty, self.options.target_layout) orelse
                    return .{ .sym_ptr = SymbolicPtr.NULL };
                const lane_bits: u32 = lane_info.bits;
                const lane_bytes: usize = lane_bits / 8;
                const total_bytes: usize = @min(lane_count * lane_bytes, 512);
                const lane_mask: u64 = if (lane_bits >= 64)
                    std.math.maxInt(u64)
                else
                    (@as(u64, 1) << @as(u6, @intCast(lane_bits))) - 1;
                const bits_raw = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    body.getInst(MirValueId.fromInt(args[1])).type_id,
                );
                const bits_u32: u32 = @truncate(@as(u128, @bitCast(bits_raw)));
                var src_buf: [512]u8 = @splat(0);
                var out_buf: [512]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, src_buf[0..total_bytes]);
                for (0..lane_count) |i| {
                    const base_off = i * lane_bytes;
                    if (base_off + lane_bytes > total_bytes) break;
                    var raw_lane: u64 = 0;
                    for (0..lane_bytes) |b_idx| {
                        raw_lane |= @as(u64, src_buf[base_off + b_idx]) << @as(u6, @intCast(b_idx * 8));
                    }
                    const out_lane: u64 = switch (kind) {
                        .simd_shl => if (bits_u32 >= lane_bits)
                            0
                        else
                            (raw_lane << @as(u6, @intCast(bits_u32))) & lane_mask,
                        .simd_shr => blk_shr: {
                            if (!lane_info.is_signed) {
                                break :blk_shr if (bits_u32 >= lane_bits)
                                    0
                                else
                                    raw_lane >> @as(u6, @intCast(bits_u32));
                            }
                            const sign_shift: u6 = @intCast(64 - lane_bits);
                            const signed_val: i64 = (@as(i64, @bitCast(raw_lane << sign_shift))) >> sign_shift;
                            if (bits_u32 >= lane_bits) {
                                break :blk_shr if (signed_val < 0) lane_mask else 0;
                            }
                            const shifted_signed = signed_val >> @as(u6, @intCast(bits_u32));
                            break :blk_shr @as(u64, @bitCast(shifted_signed)) & lane_mask;
                        },
                        .simd_rotl => blk_rotl: {
                            const rot: u32 = bits_u32 & (lane_bits - 1);
                            if (rot == 0) break :blk_rotl raw_lane & lane_mask;
                            const sh_l: u6 = @intCast(rot);
                            const sh_r: u6 = @intCast(lane_bits - rot);
                            break :blk_rotl (((raw_lane & lane_mask) << sh_l) | ((raw_lane & lane_mask) >> sh_r)) & lane_mask;
                        },
                        .simd_rotr => blk_rotr: {
                            const rot: u32 = bits_u32 & (lane_bits - 1);
                            if (rot == 0) break :blk_rotr raw_lane & lane_mask;
                            const sh_r: u6 = @intCast(rot);
                            const sh_l: u6 = @intCast(lane_bits - rot);
                            break :blk_rotr (((raw_lane & lane_mask) >> sh_r) | ((raw_lane & lane_mask) << sh_l)) & lane_mask;
                        },
                        else => unreachable,
                    };
                    for (0..lane_bytes) |b_idx| {
                        out_buf[base_off + b_idx] = @truncate(out_lane >> @as(u6, @intCast(b_idx * 8)));
                    }
                }
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, out_buf[0..total_bytes]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_shuffle => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const dst_node = self.pool.getNode(dst_ty);
                if (dst_node.tag != .array_ty) return .{ .sym_ptr = SymbolicPtr.NULL };
                const lane_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(dst_node.lhs));
                const lane_count: usize = dst_node.rhs;
                const lane_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    lane_ty,
                    self.options.target_layout,
                );
                const lane_bytes: usize = @intCast(lane_lay.byte_size);
                const vec_bytes: usize = @min(lane_count * lane_bytes, 512);
                const mask_bytes: usize = @min(lane_count * 4, 256);
                var src_buf: [512]u8 = @splat(0);
                var mask_buf: [256]u8 = @splat(0);
                var out_buf: [512]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, src_buf[0..vec_bytes]);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[1]].sym_ptr, 0, mask_buf[0..mask_bytes]);
                for (0..lane_count) |i| {
                    if ((i + 1) * 4 > mask_bytes or (i + 1) * lane_bytes > vec_bytes) break;
                    const mask_u32 = std.mem.readInt(u32, mask_buf[i * 4 ..][0..4], .little);
                    const src_idx: usize = @as(usize, mask_u32) & (lane_count - 1);
                    if ((src_idx + 1) * lane_bytes <= vec_bytes) {
                        @memcpy(
                            out_buf[i * lane_bytes ..][0..lane_bytes],
                            src_buf[src_idx * lane_bytes ..][0..lane_bytes],
                        );
                    }
                }
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, out_buf[0..vec_bytes]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_shl_u8, .simd_shr_u8 => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    dst_ty,
                    self.options.target_layout,
                );
                const byte_len: usize = @intCast(@min(lay.byte_size, 512));
                const shift_amt = try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    body.getInst(MirValueId.fromInt(args[1])).type_id,
                );
                var src_buf: [512]u8 = @splat(0);
                var out_buf: [512]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, src_buf[0..byte_len]);
                if (shift_amt < 8) {
                    const sh3: u3 = @intCast(shift_amt);
                    for (0..byte_len) |i| {
                        out_buf[i] = if (kind == .simd_shl_u8) (src_buf[i] << sh3) else (src_buf[i] >> sh3);
                    }
                }
                const snap = try self.allocSnapshotForType(dst_ty, true);
                try self.writeScalarBytes(snap, 0, out_buf[0..byte_len]);
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            .simd_bitmask => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const vec_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    vec_ty,
                    self.options.target_layout,
                );
                const byte_len: usize = @intCast(@min(lay.byte_size, 32));
                var vec_buf: [32]u8 = @splat(0);
                try self.readScalarBytes(self.call_stack.items[frame_idx].regs[args[0]].sym_ptr, 0, vec_buf[0..byte_len]);
                var mask: u32 = 0;
                for (0..byte_len) |i| {
                    if ((vec_buf[i] & 0x80) != 0) {
                        mask |= (@as(u32, 1) << @intCast(i));
                    }
                }
                return .{ .scalar_u64 = mask };
            },
            .black_box => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                return self.call_stack.items[frame_idx].regs[args[0]];
            },
            .refl_type_info => {
                const target_ty = TypeId.fromInt(inst.operands.lhs);
                const out_unw = self.pool.unwrapUnderlyingType(inst.type_id);
                if (!out_unw.isError() and self.pool.getTag(out_unw) == .struct_ty) {
                    const out_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(self.pool.getNode(out_unw).rhs));
                    if (std.mem.eql(u8, out_sym.name_text, "StructInfo")) {
                        return self.materializeStructInfoSlot(target_ty, inst.type_id);
                    }
                    if (std.mem.eql(u8, out_sym.name_text, "EnumInfo")) {
                        return self.materializeEnumInfoSlot(target_ty, inst.type_id);
                    }
                }
                return self.materializeTypeInfoSlot(target_ty, inst.type_id);
            },
            .refl_type_info_id => {
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const id_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const id_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const raw_id: u32 = if (classifyValueRepr(
                    self.pool,
                    self.sym_table,
                    id_ty,
                    self.options.target_layout,
                ) == .by_value_snapshot) blk_mid: {
                    const f_slot = try self.loadTypedSlotFromMemory(id_slot.sym_ptr, .u32_ty);
                    break :blk_mid @truncate(f_slot.scalar_u64);
                } else @truncate(id_slot.scalar_u64);
                if (!isReifiablePoolTypeId(self.pool, raw_id)) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0523_invalid_comptime_reflection,
                        "forged or non-reifiable `MetaTypeId` passed to `@type_info_id` / `type_info()` at `comptime` (`ADR-26C`)",
                        "invalid `MetaTypeId` handle here",
                        null,
                    );
                }
                return self.materializeTypeInfoSlot(TypeId.fromInt(raw_id), inst.type_id);
            },
            .refl_as_struct, .refl_as_enum => {
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const recv_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const ti_ty = self.lookupVmMetaMirrorType("TypeInfo");
                const id_off: u64 = if (!ti_ty.isError())
                    if (computeCompositeFieldOffsetAndType(self.pool, self.sym_table, ti_ty, 0, self.options.target_layout)) |id_f|
                        id_f.byte_offset
                    else
                        0
                else
                    0;
                const raw_id_slot = try self.loadTypedSlotFromMemory(try self.advanceSymbolicPtr(recv_ptr, id_off), .u32_ty);
                const target_ty = TypeId.fromInt(@truncate(raw_id_slot.scalar_u64));
                const unwrapped = self.pool.unwrapUnderlyingType(target_ty);
                if (kind == .refl_as_struct) {
                    if (unwrapped.isError() or self.pool.getTag(unwrapped) != .struct_ty) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "`TypeInfo.as_struct()` called on non-`struct` type at `comptime`",
                            "expected `struct` type here",
                            null,
                        );
                    }
                    return self.materializeStructInfoSlot(target_ty, inst.type_id);
                }
                if (unwrapped.isError() or self.pool.getTag(unwrapped) != .enum_ty) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`TypeInfo.as_enum()` called on non-`enum` type at `comptime`",
                        "expected `enum` type here",
                        null,
                    );
                }
                return self.materializeEnumInfoSlot(target_ty, inst.type_id);
            },
            .refl_field_info => {
                return self.materializeSingleFieldInfoSlot(
                    TypeId.fromInt(inst.operands.lhs),
                    inst.operands.rhs,
                    inst.type_id,
                );
            },
            .refl_variant_info => {
                return self.materializeSingleVariantInfoSlot(
                    TypeId.fromInt(inst.operands.lhs),
                    inst.operands.rhs,
                    inst.type_id,
                );
            },
            .refl_get_attr => {
                if (args.len < 3) return .{ .sym_ptr = SymbolicPtr.NULL };
                const schema_raw: u32 = @truncate(self.call_stack.items[frame_idx].regs[args[0]].scalar_u64);
                const recv_kind: u32 = @truncate(self.call_stack.items[frame_idx].regs[args[1]].scalar_u64);
                const recv_ptr = self.call_stack.items[frame_idx].regs[args[2]].sym_ptr;
                return self.evalReflGetAttrSlot(TypeId.fromInt(schema_raw), recv_kind, recv_ptr, inst.type_id);
            },
            .place_replace => {
                const rhs_slot = self.call_stack.items[frame_idx].regs[inst.operands.rhs];
                const outcome = try self.evalPlace(frame_idx, PlaceId.fromInt(inst.operands.lhs));
                switch (outcome) {
                    .memory_ptr => |mp| {
                        const old_slot = try self.loadTypedSlotFromMemoryAligned(mp.ptr, inst.type_id, mp.is_unaligned);
                        try self.storeTypedSlotToMemoryAligned(mp.ptr, mp.pointee_ty, rhs_slot, mp.is_unaligned);
                        return old_slot;
                    },
                    .constant_usize => {
                        return self.failWithTrap(
                            error.InvalidPointer,
                            .e0506_comptime_invalid_pointer,
                            "cannot replace immutable `.len` slice property at `comptime`",
                            "attempted `place_replace` on `.len`",
                            null,
                        );
                    },
                }
            },
            .ptr_addr => {
                if (args.len < 1) return .{ .scalar_u64 = 0 };
                const ptr_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const ptr_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const data_ptr = if (self.pool.isDynTraitPointee(ptr_ty))
                    try self.readPointerAt(ptr_slot.sym_ptr, self.options.target_layout.ptr_align_log2)
                else
                    ptr_slot.sym_ptr;
                if (data_ptr.alloc_id == .null_ptr) {
                    return self.makeIntSlot(inst.type_id, data_ptr.byte_offset);
                }
                if (self.isStdCoreOrOracleFrame(frame_idx)) {
                    const vaddr = try self.ptrToVirtualAddr(data_ptr, 0);
                    return self.makeIntSlot(inst.type_id, vaddr);
                }
                return self.failWithTrap(
                    error.ForbiddenOperation,
                    .e0503_forbidden_comptime_operation,
                    "cannot expose symbolic pointer address via `.addr()` during `comptime` evaluation (`ADR-31B`)",
                    "symbolic pointer-to-integer exposure is forbidden at `comptime`",
                    null,
                );
            },
            .ptr_from_addr => {
                if (args.len < 1) return .{ .sym_ptr = SymbolicPtr.NULL };
                const addr_ty = body.getInst(MirValueId.fromInt(args[0])).type_id;
                const addr_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], addr_ty);
                const dst_ty = self.pool.unwrapUnderlyingType(inst.type_id);
                if (self.pool.isDynTraitPointee(dst_ty)) {
                    const snap = try self.allocSnapshotForType(dst_ty, true);
                    const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                    const ptr_align = self.options.target_layout.ptr_align_log2;
                    const thin_ptr: SymbolicPtr = if (addr_bits == 0)
                        SymbolicPtr.NULL
                    else if (self.isStdCoreOrOracleFrame(frame_idx))
                        try self.virtualAddrToPtr(@truncate(addr_bits))
                    else if (addr_bits <= std.math.maxInt(u32))
                        .{ .alloc_id = .null_ptr, .byte_offset = @intCast(addr_bits) }
                    else
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "raw pointer address exceeds 32-bit `SymbolicPtr` offset range at `comptime`",
                            "out-of-range `from_addr` integer here",
                            null,
                        );
                    try self.writePointerAt(snap, ptr_align, thin_ptr);
                    try self.writePointerAt(try self.advanceSymbolicPtr(snap, ptr_width), ptr_align, SymbolicPtr.NULL);
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                if (addr_bits == 0) return .{ .sym_ptr = SymbolicPtr.NULL };
                if (self.isStdCoreOrOracleFrame(frame_idx)) {
                    return .{ .sym_ptr = try self.virtualAddrToPtr(@truncate(addr_bits)) };
                }
                if (addr_bits > std.math.maxInt(u32)) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "raw pointer address exceeds 32-bit `SymbolicPtr` offset range at `comptime`",
                        "out-of-range `from_addr` integer here",
                        null,
                    );
                }
                return .{ .sym_ptr = .{ .alloc_id = .null_ptr, .byte_offset = @intCast(addr_bits) } };
            },
            .ptr_with_addr => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const ptr_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const ptr_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const addr_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const addr_bits = try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], addr_ty);
                const is_dyn_fat = self.pool.isDynTraitPointee(ptr_ty);
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const ptr_align = self.options.target_layout.ptr_align_log2;
                const orig_data_ptr = if (is_dyn_fat)
                    try self.readPointerAt(ptr_slot.sym_ptr, ptr_align)
                else
                    ptr_slot.sym_ptr;

                var next_offset: u32 = 0;
                if (orig_data_ptr.alloc_id == .null_ptr) {
                    if (addr_bits > std.math.maxInt(u32)) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "raw pointer `.with_addr(…)` offset exceeds `SymbolicPtr` range at `comptime`",
                            "out-of-range `.with_addr(…)` address here",
                            null,
                        );
                    }
                    next_offset = @intCast(addr_bits);
                } else if (self.isStdCoreOrOracleFrame(frame_idx)) {
                    const base_vaddr = try self.ptrToVirtualAddr(
                        .{ .alloc_id = orig_data_ptr.alloc_id, .byte_offset = 0 },
                        0,
                    );
                    const delta_u64 = @as(u64, @truncate(addr_bits)) -% base_vaddr;
                    if (delta_u64 > std.math.maxInt(u32)) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "`.with_addr(…)` offset leaves `comptime` allocation bounds",
                            "out-of-bounds `.with_addr(…)` offset here",
                            null,
                        );
                    }
                    next_offset = @intCast(delta_u64);
                } else {
                    if (addr_bits > std.math.maxInt(u32)) {
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "`.with_addr(…)` offset exceeds 32-bit `SymbolicPtr` range at `comptime`",
                            "out-of-bounds `.with_addr(…)` offset here",
                            null,
                        );
                    }
                    next_offset = @intCast(addr_bits);
                }
                const updated_ptr = SymbolicPtr{
                    .alloc_id = orig_data_ptr.alloc_id,
                    .byte_offset = next_offset,
                };
                if (is_dyn_fat) {
                    const orig_vt_ptr = try self.readPointerAt(
                        try self.advanceSymbolicPtr(ptr_slot.sym_ptr, ptr_width),
                        ptr_align,
                    );
                    const snap = try self.allocSnapshotForType(inst.type_id, true);
                    try self.writePointerAt(snap, ptr_align, updated_ptr);
                    try self.writePointerAt(try self.advanceSymbolicPtr(snap, ptr_width), ptr_align, orig_vt_ptr);
                    self.sealSnapshot(snap);
                    return .{ .sym_ptr = snap };
                }
                return .{ .sym_ptr = updated_ptr };
            },
            .ptr_eq => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const lhs_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const rhs_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[1])).type_id);
                const lhs_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const rhs_slot = self.call_stack.items[frame_idx].regs[args[1]];
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const ptr_align = self.options.target_layout.ptr_align_log2;

                const lhs_is_slice = lhs_ty == .str_ty or self.pool.getNode(lhs_ty).tag == .slice_ty or
                    self.pool.isSliceRefType(lhs_ty);
                const rhs_is_slice = rhs_ty == .str_ty or self.pool.getNode(rhs_ty).tag == .slice_ty or
                    self.pool.isSliceRefType(rhs_ty);
                if (lhs_is_slice and rhs_is_slice) {
                    const lhs_fat = try self.readFatSliceParts(lhs_slot.sym_ptr);
                    const rhs_fat = try self.readFatSliceParts(rhs_slot.sym_ptr);
                    const is_same = lhs_fat.elem_len == rhs_fat.elem_len and
                        (lhs_fat.elem_len == 0 or
                            (lhs_fat.data_ptr.alloc_id == rhs_fat.data_ptr.alloc_id and
                                lhs_fat.data_ptr.byte_offset == rhs_fat.data_ptr.byte_offset));
                    return .{ .scalar_u64 = @intFromBool(is_same) };
                }
                if (self.pool.isDynTraitPointee(lhs_ty) and self.pool.isDynTraitPointee(rhs_ty)) {
                    const lhs_data = try self.readPointerAt(lhs_slot.sym_ptr, ptr_align);
                    const rhs_data = try self.readPointerAt(rhs_slot.sym_ptr, ptr_align);
                    const lhs_vt = try self.readPointerAt(try self.advanceSymbolicPtr(lhs_slot.sym_ptr, ptr_width), ptr_align);
                    const rhs_vt = try self.readPointerAt(try self.advanceSymbolicPtr(rhs_slot.sym_ptr, ptr_width), ptr_align);
                    const is_same = lhs_data.alloc_id == rhs_data.alloc_id and
                        lhs_data.byte_offset == rhs_data.byte_offset and
                        lhs_vt.alloc_id == rhs_vt.alloc_id and
                        lhs_vt.byte_offset == rhs_vt.byte_offset;
                    return .{ .scalar_u64 = @intFromBool(is_same) };
                }
                const lhs_ptr = if (self.pool.isDynTraitPointee(lhs_ty))
                    try self.readPointerAt(lhs_slot.sym_ptr, ptr_align)
                else
                    lhs_slot.sym_ptr;
                const rhs_ptr = if (self.pool.isDynTraitPointee(rhs_ty))
                    try self.readPointerAt(rhs_slot.sym_ptr, ptr_align)
                else
                    rhs_slot.sym_ptr;
                const is_same = lhs_ptr.alloc_id == rhs_ptr.alloc_id and lhs_ptr.byte_offset == rhs_ptr.byte_offset;
                return .{ .scalar_u64 = @intFromBool(is_same) };
            },
            .simd_store_unaligned => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const dst_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
                const vec_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const vec_slot = self.call_stack.items[frame_idx].regs[args[1]];
                try self.storeTypedSlotToMemoryAligned(dst_ptr, vec_ty, vec_slot, true);
                return .{ .scalar_u64 = 0 };
            },
            .slice_unchecked_ptr_at => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const sl_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const sl_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const idx_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                const idx_u64: u64 = @truncate(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], idx_ty),
                );

                var data_ptr = SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 };
                var total_len: u64 = 0;
                var elem_ty: TypeId = .u8_ty;
                const sl_inner = self.pool.getSliceRefInner(sl_ty) orelse sl_ty;
                const sl_node = self.pool.getNode(sl_inner);
                if (sl_inner == .str_ty) {
                    const fat = try self.readFatSliceParts(sl_slot.sym_ptr);
                    data_ptr = fat.data_ptr;
                    total_len = fat.elem_len;
                    elem_ty = .u8_ty;
                } else if (sl_node.tag == .slice_ty) {
                    const fat = try self.readFatSliceParts(sl_slot.sym_ptr);
                    data_ptr = fat.data_ptr;
                    total_len = fat.elem_len;
                    elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(sl_node.lhs));
                } else if (sl_node.tag == .ref_ty or sl_node.tag == .mut_ref_ty or sl_node.tag == .raw_ptr_ty) {
                    const pointee = self.pool.unwrapUnderlyingType(TypeId.fromInt(sl_node.lhs));
                    const p_node = self.pool.getNode(pointee);
                    if (p_node.tag == .array_ty) {
                        data_ptr = sl_slot.sym_ptr;
                        total_len = p_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(p_node.lhs));
                    }
                }
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                const offset_ptr = if (elem_lay.byte_size == 0 or (total_len == 0 and idx_u64 == 0))
                    (if (data_ptr.alloc_id.isNullOrNone())
                        SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 }
                    else
                        data_ptr)
                else
                    try self.advanceSymbolicPtr(data_ptr, try self.mulOffsetChecked(idx_u64, elem_lay.byte_size));

                if (args.len >= 3) {
                    const len_ty = body.getInst(MirValueId.fromInt(args[2])).type_id;
                    const sub_len: u64 = @truncate(
                        try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], len_ty),
                    );
                    return self.makeFatSliceSlot(inst.type_id, offset_ptr, sub_len);
                }
                return .{ .sym_ptr = offset_ptr };
            },
            .dyn_coerce => {
                if (args.len < 4) return .{ .sym_ptr = SymbolicPtr.NULL };
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const ptr_align = self.options.target_layout.ptr_align_log2;
                const src_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
                const src_node = if (!src_ty.isError()) self.pool.getNode(src_ty) else null;
                const is_src_own_ptr = if (src_node) |sn| blk_own: {
                    const sym_idx = SymbolIndex.fromInt(sn.rhs);
                    if (sn.tag == .struct_ty and !sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
                        const src_sym = self.sym_table.getSymbol(sym_idx).*;
                        break :blk_own type_system.isStdCoreOrBuiltinSymbol(self.sym_table, src_sym) and
                            std.mem.eql(u8, src_sym.name_text, "OwnPtr");
                    }
                    break :blk_own false;
                } else false;
                const src_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const data_ptr = if (is_src_own_ptr)
                    try self.readPointerAt(src_slot.sym_ptr, ptr_align)
                else
                    src_slot.sym_ptr;

                const size_val: u64 = @truncate(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .usize_ty),
                );
                const align_val: u64 = @max(
                    @as(u64, @truncate(
                        try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[2]], .usize_ty),
                    )),
                    1,
                );
                const raw_drop_ty: u64 = @truncate(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[3]], .usize_ty),
                );
                var drop_ty_raw: u64 = if (size_val == 0) 0 else raw_drop_ty;
                if (drop_ty_raw != 0 and drop_ty_raw <= std.math.maxInt(u32)) {
                    const resolved_drop_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(@intCast(drop_ty_raw)));
                    drop_ty_raw = resolved_drop_ty.toU32();
                }
                const vt_words: usize = args.len - 1;
                const key_buf = try self.allocator.alloc(u8, vt_words * 8);
                var owns_key_buf = true;
                defer if (owns_key_buf) self.allocator.free(key_buf);
                std.mem.writeInt(u64, key_buf[0..8], size_val, .little);
                std.mem.writeInt(u64, key_buf[8..16], align_val, .little);
                std.mem.writeInt(u64, key_buf[16..24], drop_ty_raw, .little);
                for (4..args.len) |arg_k| {
                    const fn_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[arg_k])).type_id);
                    const fn_slot = self.call_stack.items[frame_idx].regs[args[arg_k]];
                    const fn_ptr: SymbolicPtr = if (fn_ty == .usize_ty)
                        SymbolicPtr.NULL
                    else
                        fn_slot.sym_ptr;
                    const packed_fn: u64 = (@as(u64, fn_ptr.alloc_id.asInt()) << 32) | @as(u64, fn_ptr.byte_offset);
                    const off = (arg_k - 1) * 8;
                    std.mem.writeInt(u64, key_buf[off..][0..8], packed_fn, .little);
                }

                const vt_ptr: SymbolicPtr = if (self.interned_dyn_vtables.get(key_buf)) |existing_vt|
                    existing_vt
                else blk_new_vt: {
                    const vt_alloc = try self.allocMemory(
                        @as(u64, vt_words) * ptr_width,
                        ptr_align,
                        true,
                        false,
                        false,
                        0,
                        self.active_inst_span,
                    );
                    const fresh_vt = SymbolicPtr{ .alloc_id = vt_alloc, .byte_offset = 0 };
                    try self.writeUsizeAt(fresh_vt, size_val);
                    try self.writeUsizeAt(try self.advanceSymbolicPtr(fresh_vt, ptr_width), align_val);
                    try self.writeUsizeAt(try self.advanceSymbolicPtr(fresh_vt, @as(u64, 2) * ptr_width), drop_ty_raw);
                    for (4..args.len) |arg_k| {
                        const fn_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[arg_k])).type_id);
                        const fn_slot = self.call_stack.items[frame_idx].regs[args[arg_k]];
                        const fn_ptr: SymbolicPtr = if (fn_ty == .usize_ty)
                            SymbolicPtr.NULL
                        else
                            fn_slot.sym_ptr;
                        try self.writePointerAt(
                            try self.advanceSymbolicPtr(fresh_vt, @as(u64, arg_k - 1) * ptr_width),
                            ptr_align,
                            fn_ptr,
                        );
                    }
                    self.sealSnapshot(fresh_vt);
                    try self.interned_dyn_vtables.put(self.allocator, key_buf, fresh_vt);
                    owns_key_buf = false;
                    try self.interned_dyn_vtable_keys.append(self.allocator, .{
                        .key = key_buf,
                        .alloc_idx = vt_alloc.payloadIndex(),
                    });
                    break :blk_new_vt fresh_vt;
                };

                const fat_snap = try self.allocSnapshotForType(inst.type_id, true);
                try self.writePointerAt(fat_snap, ptr_align, data_ptr);
                try self.writePointerAt(try self.advanceSymbolicPtr(fat_snap, ptr_width), ptr_align, vt_ptr);
                self.sealSnapshot(fat_snap);
                return .{ .sym_ptr = fat_snap };
            },
            .dyn_call => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const ptr_align = self.options.target_layout.ptr_align_log2;
                const fat_slot = self.call_stack.items[frame_idx].regs[args[0]];
                const data_ptr = try self.readPointerAt(fat_slot.sym_ptr, ptr_align);
                const vtable_ptr = try self.readPointerAt(
                    try self.advanceSymbolicPtr(fat_slot.sym_ptr, ptr_width),
                    ptr_align,
                );
                const word_idx: u64 = @truncate(
                    try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[1]], .u32_ty),
                );
                const fn_ptr = try self.readPointerAt(
                    try self.advanceSymbolicPtr(vtable_ptr, try self.mulOffsetChecked(word_idx, ptr_width)),
                    ptr_align,
                );
                if (!fn_ptr.alloc_id.isFnAddr()) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "existential `dyn` vtable dispatch through null or invalid function pointer at `comptime`",
                        "invalid `dyn` vtable entry here",
                        null,
                    );
                }
                const fn_idx = fn_ptr.alloc_id.payloadIndex();
                if (fn_idx >= self.callables.items.len) {
                    return self.failWithTrap(
                        error.InvalidPointer,
                        .e0506_comptime_invalid_pointer,
                        "out-of-range callable table index during `dyn` vtable call at `comptime`",
                        "invalid `dyn` callable handle",
                        null,
                    );
                }
                const target_body = self.callables.items[fn_idx].body orelse {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`dyn` trait method has no `MIR` body for `comptime` execution",
                        "missing `dyn` method body",
                        null,
                    );
                };

                var val_args: std.ArrayListUnmanaged(RegSlot) = .empty;
                defer val_args.deinit(self.allocator);
                var alias_args: std.ArrayListUnmanaged(SymbolicPtr) = .empty;
                defer alias_args.deinit(self.allocator);

                for (0..target_body.param_count) |param_ord| {
                    const param_decl = target_body.locals.items[1 + param_ord];
                    const param_mode = param_decl.mode();
                    if (param_ord == 0) {
                        if (param_mode == .inout_mode or param_mode == .set_mode) {
                            alias_args.append(self.allocator, data_ptr) catch return error.OutOfMemory;
                        } else if (classifyValueRepr(
                            self.pool,
                            self.sym_table,
                            param_decl.type_id,
                            self.options.target_layout,
                        ) == .inline_ptr) {
                            val_args.append(self.allocator, .{ .sym_ptr = data_ptr }) catch return error.OutOfMemory;
                        } else {
                            const loaded_self = try self.loadTypedSlotFromMemory(data_ptr, param_decl.type_id);
                            val_args.append(self.allocator, loaded_self) catch return error.OutOfMemory;
                        }
                    } else if (1 + param_ord < args.len) {
                        const call_arg_slot = self.call_stack.items[frame_idx].regs[args[1 + param_ord]];
                        if (param_mode == .inout_mode or param_mode == .set_mode) {
                            alias_args.append(self.allocator, call_arg_slot.sym_ptr) catch return error.OutOfMemory;
                        } else {
                            val_args.append(self.allocator, call_arg_slot) catch return error.OutOfMemory;
                        }
                    }
                }
                return self.invokeBodyInternal(
                    target_body,
                    val_args.items,
                    alias_args.items,
                    self.active_inst_span,
                );
            },
            .comptime_str_builder_op => {
                return self.evalComptimeStrBuilderOp(frame_idx, args, inst.type_id);
            },
        }
    }

    /// Freezes the active `self.tail_str_alloc_id` into an immutable `arena`-backed allocation and resets `tail_str_buf`.
    fn retireTailStrAllocation(self: *MirVm) VmEvalError!void {
        if (self.tail_str_alloc_id.isNone()) {
            self.tail_str_buf.clearRetainingCapacity();
            self.tail_str_cur_len = 0;
            return;
        }
        const slot_idx = self.tail_str_alloc_id.payloadIndex();
        const live_len = @min(self.tail_str_cur_len, self.tail_str_buf.items.len);
        const next_bytes = std.math.add(u64, self.bytes_used, live_len) catch {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`comptime` memory usage overflowed 64-bit byte counter",
                "memory cap exceeded here",
                null,
            );
        };
        if (next_bytes > self.options.mem_limit) {
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`comptime` memory limit (`64 MiB`) exceeded during evaluation",
                "allocation exceeded memory budget here",
                null,
            );
        }
        const frozen_bytes: []u8 = if (live_len > 0) blk_copy: {
            const dst = self.arena.allocAligned(live_len, 1) catch return error.OutOfMemory;
            @memcpy(dst, self.tail_str_buf.items[0..live_len]);
            break :blk_copy dst;
        } else &.{};
        const mask_words = (live_len + 63) / 64;
        const frozen_mask: []u64 = if (mask_words > 0) blk_mask: {
            const mask_dst = self.arena.allocSlice(u64, mask_words) catch return error.OutOfMemory;
            @memset(mask_dst, std.math.maxInt(u64));
            break :blk_mask mask_dst;
        } else &.{};
        self.allocations.items[slot_idx].bytes = frozen_bytes;
        self.allocations.items[slot_idx].init_mask = frozen_mask;
        self.bytes_used = next_bytes;
        self.tail_str_alloc_id = .none;
        self.tail_str_cur_len = 0;
        self.tail_str_buf.clearRetainingCapacity();
    }

    /// Synchronizes `self.tail_str_alloc_id` with `self.tail_str_buf.items` for $O(N)$ `f"{out}…"` appends (`ADR-26D`).
    fn syncTailStrAllocation(self: *MirVm) VmEvalError!void {
        const live_slice = self.tail_str_buf.items[0..@min(self.tail_str_cur_len, self.tail_str_buf.items.len)];
        const mask_words = (live_slice.len + 63) / 64;
        if (self.tail_str_init_mask.items.len < mask_words) {
            const old_words = self.tail_str_init_mask.items.len;
            self.tail_str_init_mask.resize(self.allocator, mask_words) catch return error.OutOfMemory;
            @memset(self.tail_str_init_mask.items[old_words..mask_words], std.math.maxInt(u64));
        }
        if (self.tail_str_alloc_id.isNone()) {
            if (self.allocations.items.len >= ALLOC_PAYLOAD_MASK) {
                return self.failWithTrap(
                    error.ResourceLimitExceeded,
                    .e0508_comptime_resource_limit_exceeded,
                    "`comptime` allocation count exceeded 30-bit `ComptimeAllocId` capacity",
                    "allocation limit exceeded here",
                    null,
                );
            }
            const slot_idx: u32 = @intCast(self.allocations.items.len);
            self.allocations.append(self.allocator, .{
                .bytes = live_slice,
                .init_mask = self.tail_str_init_mask.items[0..mask_words],
                .align_log2 = 0,
                .is_mutable = false,
                .is_live = true,
                .is_stack_frame = false,
                .is_heap_alloc = false,
                .is_tail_str_backing = true,
                .origin_span = self.active_inst_span,
            }) catch return error.OutOfMemory;
            self.tail_str_alloc_id = ComptimeAllocId.fromVmIndex(slot_idx);
        } else {
            const slot_idx = self.tail_str_alloc_id.payloadIndex();
            self.allocations.items[slot_idx].bytes = live_slice;
            self.allocations.items[slot_idx].init_mask = self.tail_str_init_mask.items[0..mask_words];
        }
    }

    /// Evaluates `cx.meta.ComptimeStrBuilder` intrinsic operations (`op_code` `0..8`, `ADR-26D`).
    fn evalComptimeStrBuilderOp(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        out_ty: TypeId,
    ) VmEvalError!RegSlot {
        if (args.len < 1) return .{ .scalar_u64 = 0 };
        const body = self.call_stack.items[frame_idx].body;
        const op_code: u32 = @truncate(
            try self.readIntBitsFromSlot(self.call_stack.items[frame_idx].regs[args[0]], .u32_ty),
        );
        const sb_ty = if (op_code <= 1 and !out_ty.isError())
            out_ty
        else
            self.lookupVmMetaMirrorType("ComptimeStrBuilder");

        switch (op_code) {
            0, 1 => {
                var init_cap: usize = 0;
                if (op_code == 1 and args.len >= 2) {
                    const cap_ty = body.getInst(MirValueId.fromInt(args[1])).type_id;
                    const cap_u128 = try self.readIntBitsFromSlot(
                        self.call_stack.items[frame_idx].regs[args[1]],
                        cap_ty,
                    );
                    if (cap_u128 > MAX_COMPTIME_STR_BYTES or cap_u128 > self.options.mem_limit) {
                        return self.failWithTrap(
                            error.ResourceLimitExceeded,
                            .e0508_comptime_resource_limit_exceeded,
                            "`ComptimeStrBuilder.with_capacity` exceeded 16 MiB `MAX_COMPTIME_STR_BYTES` limit (`ADR-26D`)",
                            "requested `ComptimeStrBuilder` capacity exceeds limit",
                            null,
                        );
                    }
                    init_cap = @intCast(cap_u128);
                }
                var new_buf: std.ArrayListUnmanaged(u8) = .empty;
                if (init_cap > 0) {
                    new_buf.ensureTotalCapacity(self.allocator, init_cap) catch return error.OutOfMemory;
                }
                const handle_u32: u32 = @intCast(self.comptime_str_builders.items.len + 1);
                self.comptime_str_builders.append(self.allocator, new_buf) catch {
                    new_buf.deinit(self.allocator);
                    return error.OutOfMemory;
                };
                const snap = try self.allocSnapshotForType(sb_ty, true);
                try self.writeCompositeFieldSlot(snap, sb_ty, 0, .{ .scalar_u64 = handle_u32 });
                try self.writeCompositeFieldSlot(snap, sb_ty, 1, .{ .scalar_u64 = 0 });
                self.sealSnapshot(snap);
                return .{ .sym_ptr = snap };
            },
            2, 3, 4 => {
                if (args.len < 3) return .{ .scalar_u64 = 0 };
                const recv_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
                const handle_slot = try self.loadTypedSlotFromMemory(recv_ptr, .u32_ty);
                const handle_u32: u32 = @truncate(handle_slot.scalar_u64);
                if (handle_u32 == 0 or handle_u32 > self.comptime_str_builders.items.len) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "invalid or already-finished `ComptimeStrBuilder` handle at `comptime`",
                        "invalid `ComptimeStrBuilder` handle",
                        null,
                    );
                }
                const sb_buf = &self.comptime_str_builders.items[handle_u32 - 1];
                if (op_code == 2) {
                    const str_bytes = try self.readStrSlotBytes(self.call_stack.items[frame_idx].regs[args[2]]);
                    defer self.allocator.free(str_bytes);
                    if (self.total_comptime_str_bytes + str_bytes.len > MAX_COMPTIME_STR_BYTES or
                        sb_buf.items.len + str_bytes.len > self.options.mem_limit)
                    {
                        return self.failWithTrap(
                            error.ResourceLimitExceeded,
                            .e0508_comptime_resource_limit_exceeded,
                            "`ComptimeStrBuilder` exceeded 16 MiB `MAX_COMPTIME_STR_BYTES` limit (`ADR-26D`)",
                            "`ComptimeStrBuilder` capacity exceeded here",
                            null,
                        );
                    }
                    sb_buf.appendSlice(self.allocator, str_bytes) catch return error.OutOfMemory;
                    self.total_comptime_str_bytes += str_bytes.len;
                } else if (op_code == 3) {
                    const cp_raw: u32 = @truncate(self.call_stack.items[frame_idx].regs[args[2]].scalar_u64);
                    const cp_u21: u21 = if (cp_raw <= 0x10FFFF) @intCast(cp_raw) else 0xFFFD;
                    var utf8_bytes: [4]u8 = undefined;
                    const enc_len = std.unicode.utf8Encode(cp_u21, &utf8_bytes) catch 0;
                    if (self.total_comptime_str_bytes + enc_len > MAX_COMPTIME_STR_BYTES or
                        sb_buf.items.len + enc_len > self.options.mem_limit)
                    {
                        return self.failWithTrap(
                            error.ResourceLimitExceeded,
                            .e0508_comptime_resource_limit_exceeded,
                            "`ComptimeStrBuilder` exceeded 16 MiB `MAX_COMPTIME_STR_BYTES` limit (`ADR-26D`)",
                            "`ComptimeStrBuilder` capacity exceeded here",
                            null,
                        );
                    }
                    sb_buf.appendSlice(self.allocator, utf8_bytes[0..enc_len]) catch return error.OutOfMemory;
                    self.total_comptime_str_bytes += enc_len;
                } else {
                    const fmt_ty = body.getInst(MirValueId.fromInt(args[2])).type_id;
                    const fmt_bytes = try self.readStrOrFmtArgsSlotBytes(
                        fmt_ty,
                        self.call_stack.items[frame_idx].regs[args[2]],
                    );
                    defer self.allocator.free(fmt_bytes);
                    if (self.total_comptime_str_bytes + fmt_bytes.len > MAX_COMPTIME_STR_BYTES or
                        sb_buf.items.len + fmt_bytes.len > self.options.mem_limit)
                    {
                        return self.failWithTrap(
                            error.ResourceLimitExceeded,
                            .e0508_comptime_resource_limit_exceeded,
                            "`ComptimeStrBuilder` exceeded 16 MiB `MAX_COMPTIME_STR_BYTES` limit (`ADR-26D`)",
                            "`ComptimeStrBuilder` capacity exceeded here",
                            null,
                        );
                    }
                    sb_buf.appendSlice(self.allocator, fmt_bytes) catch return error.OutOfMemory;
                    self.total_comptime_str_bytes += fmt_bytes.len;
                }
                const updated_len: u32 = @intCast(sb_buf.items.len);
                try self.writeCompositeFieldSlot(recv_ptr, sb_ty, 1, .{ .scalar_u64 = updated_len });
                return .{ .scalar_u64 = 0 };
            },
            5, 6, 7 => {
                if (args.len < 2) return .{ .scalar_u64 = 0 };
                const recv_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
                const handle_slot = try self.loadTypedSlotFromMemory(recv_ptr, .u32_ty);
                const handle_u32: u32 = @truncate(handle_slot.scalar_u64);
                if (handle_u32 == 0 or handle_u32 > self.comptime_str_builders.items.len) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "invalid `ComptimeStrBuilder` handle at `comptime`",
                        "invalid `ComptimeStrBuilder` handle",
                        null,
                    );
                }
                const cur_items = self.comptime_str_builders.items[handle_u32 - 1].items;
                if (op_code == 5) return self.makeIntSlot(.usize_ty, cur_items.len);
                if (op_code == 6) return .{ .scalar_u64 = @intFromBool(cur_items.len == 0) };
                const rodata_id = self.rodata_pool.internNullTerminated(cur_items) catch return error.OutOfMemory;
                return self.makeFatSliceSlot(
                    .str_ty,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    cur_items.len,
                );
            },
            8 => {
                if (args.len < 2) return .{ .sym_ptr = SymbolicPtr.NULL };
                const self_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
                const handle_slot = try self.loadTypedSlotFromMemory(self_ptr, .u32_ty);
                const handle_u32: u32 = @truncate(handle_slot.scalar_u64);
                if (handle_u32 == 0 or handle_u32 > self.comptime_str_builders.items.len) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "invalid `ComptimeStrBuilder` handle in `.finish()` at `comptime`",
                        "invalid `ComptimeStrBuilder` handle",
                        null,
                    );
                }
                var finished_buf = &self.comptime_str_builders.items[handle_u32 - 1];
                const final_len = finished_buf.items.len;
                const rodata_id = self.rodata_pool.internNullTerminated(finished_buf.items) catch
                    return error.OutOfMemory;
                if (self.total_comptime_str_bytes >= final_len) {
                    self.total_comptime_str_bytes -= final_len;
                }
                finished_buf.deinit(self.allocator);
                finished_buf.* = .empty;
                return self.makeFatSliceSlot(
                    .str_ty,
                    .{ .alloc_id = rodata_id, .byte_offset = 0 },
                    final_len,
                );
            },
            else => return .{ .scalar_u64 = 0 },
        }
    }

    // ---------- STD-01 SoA Vec, Ptr Tagging & @fmt_write ----------

    /// Returns `true` when `frame_idx` executes inside `PackageId.std_core` or `is_oracle_runtime_mode`.
    fn isStdCoreOrOracleFrame(self: *const MirVm, frame_idx: usize) bool {
        if (self.options.is_oracle_runtime_mode) return true;
        if (frame_idx >= self.call_stack.items.len) return false;
        const body = self.call_stack.items[frame_idx].body;
        const eff_sym_table = self.options.sym_table orelse self.sym_table;
        if (eff_sym_table.getFilePackageId(body.file_id) == .std_core) return true;
        if (!body.symbol_index.isNone() and body.symbol_index.asInt() < eff_sym_table.symbols.items.len) {
            const sym = eff_sym_table.getSymbol(body.symbol_index).*;
            if (eff_sym_table.getFilePackageId(sym.decl_span.file_id) == .std_core) return true;
        }
        return false;
    }

    /// Returns `true` when `entry` is declared inside `PackageId.std_core` (`core/sys/*.cx`).
    pub fn isStdCoreCallable(self: *const MirVm, entry: VmCallableEntry) bool {
        const eff_sym_table = self.options.sym_table orelse self.sym_table;
        var check_sym = entry.symbol_index;
        if (check_sym.isNone() and !entry.def_id.isNone()) {
            check_sym = eff_sym_table.def_to_symbol.get(entry.def_id.asInt()) orelse .none;
        }
        if (!check_sym.isNone() and check_sym.asInt() < eff_sym_table.symbols.items.len) {
            const sym = eff_sym_table.getSymbol(check_sym).*;
            if (eff_sym_table.getFilePackageId(sym.decl_span.file_id) == .std_core) return true;
            if (eff_sym_table.isCoreKernelFile(sym.decl_span.file_id)) return true;
        }
        return false;
    }

    /// Maps `sym_ptr` to a deterministic aligned virtual integer address for `.std_core` / oracle pointer tagging.
    pub fn ptrToVirtualAddr(self: *MirVm, sym_ptr: SymbolicPtr, min_align_log2: u8) VmEvalError!u64 {
        if (sym_ptr.alloc_id.isNullOrNone()) return 0;
        if (sym_ptr.alloc_id == self.dangling_empty_alloc) {
            if (sym_ptr.byte_offset == std.math.maxInt(u32)) {
                return if (self.options.target_layout.ptr_byte_size == 4)
                    @as(u64, std.math.maxInt(u32))
                else
                    std.math.maxInt(u64);
            }
            return if (sym_ptr.byte_offset > 0)
                sym_ptr.byte_offset
            else
                (@as(u64, 1) << @intCast(@min(min_align_log2, 16)));
        }
        if (self.vaddr_by_alloc.get(sym_ptr.alloc_id.asInt())) |existing_base| {
            return existing_base + sym_ptr.byte_offset;
        }
        var byte_len: u64 = 16;
        var align_log2: u8 = @max(min_align_log2, 4);
        switch (sym_ptr.alloc_id.domain()) {
            .vm_alloc => {
                const idx = sym_ptr.alloc_id.payloadIndex();
                if (idx < self.allocations.items.len) {
                    byte_len = self.allocations.items[idx].bytes.len;
                    align_log2 = @max(align_log2, self.allocations.items[idx].align_log2);
                }
            },
            .rodata_blob => {
                if (self.rodata_pool.getBlob(sym_ptr.alloc_id.payloadIndex())) |blob| {
                    byte_len = blob.bytes.len;
                    align_log2 = @max(align_log2, blob.align_log2);
                }
            },
            .string_lit => {
                byte_len = self.interner.get(SymbolId.fromInt(sym_ptr.alloc_id.payloadIndex())).len + 1;
            },
            .fn_or_none => {},
        }
        const align_bytes: u64 = @as(u64, 1) << @intCast(@min(align_log2, 20));
        const base_vaddr = std.mem.alignForward(u64, self.next_vaddr, align_bytes);
        const span_bytes = @max(byte_len + 1, 16);
        self.vaddr_by_alloc.put(self.allocator, sym_ptr.alloc_id.asInt(), base_vaddr) catch return error.OutOfMemory;
        self.vaddr_spans.append(self.allocator, .{
            .base_vaddr = base_vaddr,
            .span_bytes = span_bytes,
            .alloc_id = sym_ptr.alloc_id,
        }) catch return error.OutOfMemory;
        self.next_vaddr = std.mem.alignForward(u64, base_vaddr + span_bytes + 48, 64);
        return base_vaddr + sym_ptr.byte_offset;
    }

    /// Resolves a `.std_core` / oracle virtual integer address back into its owning `SymbolicPtr`.
    pub fn virtualAddrToPtr(self: *MirVm, raw_addr: u64) VmEvalError!SymbolicPtr {
        const masked = if (self.options.target_layout.ptr_byte_size == 4)
            raw_addr & 0xFFFF_FFFF
        else
            raw_addr;
        if (masked == 0) return SymbolicPtr.NULL;
        if ((self.options.target_layout.ptr_byte_size == 8 and masked == std.math.maxInt(u64)) or
            (self.options.target_layout.ptr_byte_size == 4 and masked == std.math.maxInt(u32)))
        {
            return .{ .alloc_id = self.dangling_empty_alloc, .byte_offset = std.math.maxInt(u32) };
        }
        if (masked < 0x0010_0000 or (masked >= 0x8000_0000 and masked <= 0x8000_000F)) {
            return .{ .alloc_id = self.dangling_empty_alloc, .byte_offset = @intCast(masked) };
        }
        const spans = self.vaddr_spans.items;
        var low: usize = 0;
        var high: usize = spans.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (spans[mid].base_vaddr <= masked) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        if (low > 0) {
            const entry = spans[low - 1];
            const delta = masked - entry.base_vaddr;
            if (delta <= entry.span_bytes and delta <= std.math.maxInt(u32)) {
                return .{ .alloc_id = entry.alloc_id, .byte_offset = @intCast(delta) };
            }
        }
        return self.failWithTrap(
            error.ForbiddenOperation,
            .e0503_forbidden_comptime_operation,
            "cannot forge pointer from unmapped integer address",
            "unmapped integer-to-pointer cast here",
            null,
        );
    }

    /// Extracts the raw tagged `usize` word out of an `AllocatorHandle` / `u64` / pointer `RegSlot`.
    fn extractAllocRawFromSlot(
        self: *MirVm,
        frame_idx: usize,
        alloc_ty: TypeId,
        alloc_slot: RegSlot,
    ) VmEvalError!u64 {
        const unwrapped = self.pool.unwrapUnderlyingType(alloc_ty);
        const repr = classifyValueRepr(self.pool, self.sym_table, unwrapped, self.options.target_layout);
        return switch (repr) {
            .inline_scalar => alloc_slot.scalar_u64,
            .inline_ptr => blk_ptr: {
                const raw_vaddr = if (self.isStdCoreOrOracleFrame(frame_idx))
                    try self.ptrToVirtualAddr(alloc_slot.sym_ptr, 4)
                else
                    0;
                if (!unwrapped.isPrimitiveOrSentinel()) {
                    const node = self.pool.getNode(unwrapped);
                    if ((node.tag == .ref_ty or node.tag == .mut_ref_ty or node.tag == .raw_ptr_ty) and
                        self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs)) != .u8_ty and
                        !alloc_slot.sym_ptr.alloc_id.isNullOrNone())
                    {
                        break :blk_ptr raw_vaddr | 1;
                    }
                }
                break :blk_ptr raw_vaddr;
            },
            .by_value_snapshot => blk_snap: {
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    unwrapped,
                    self.options.target_layout,
                );
                if (lay.byte_size >= self.options.target_layout.ptr_byte_size) {
                    break :blk_snap self.readUsizeAt(alloc_slot.sym_ptr) catch 0;
                }
                break :blk_snap 0;
            },
        };
    }

    /// Reads `{ data_ptr, len, cap, alloc_raw }` from a `#soa Vec[S]` header at `vec_ptr`.
    fn readSoaVecHeader(
        self: *MirVm,
        vec_ptr: SymbolicPtr,
    ) VmEvalError!struct { data_ptr: SymbolicPtr, len: u32, cap: u32, alloc_raw: u64 } {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        _ = try self.validateAccess(vec_ptr, ptr_width * 2 + 8, ptr_align, false);

        var data_ptr = SymbolicPtr.NULL;
        if (vec_ptr.alloc_id.domain() == .vm_alloc) {
            const rec = &self.allocations.items[vec_ptr.alloc_id.payloadIndex()];
            if (findExactProvenance(rec, vec_ptr.byte_offset) != null) {
                data_ptr = try self.readPointerAt(vec_ptr, ptr_align);
            }
        } else {
            data_ptr = self.readPointerAt(vec_ptr, ptr_align) catch SymbolicPtr.NULL;
        }
        var len_buf: [4]u8 = @splat(0);
        var cap_buf: [4]u8 = @splat(0);
        try self.readScalarBytes(try self.advanceSymbolicPtr(vec_ptr, ptr_width), 2, &len_buf);
        try self.readScalarBytes(try self.advanceSymbolicPtr(vec_ptr, ptr_width + 4), 2, &cap_buf);
        const alloc_raw = self.readUsizeAt(try self.advanceSymbolicPtr(vec_ptr, ptr_width + 8)) catch 0;
        return .{
            .data_ptr = data_ptr,
            .len = std.mem.readInt(u32, &len_buf, .little),
            .cap = std.mem.readInt(u32, &cap_buf, .little),
            .alloc_raw = alloc_raw,
        };
    }

    /// Writes `{ data_ptr, len, cap, alloc_raw }` into a `#soa Vec[S]` header at `vec_ptr`.
    fn writeSoaVecHeader(
        self: *MirVm,
        vec_ptr: SymbolicPtr,
        data_ptr: SymbolicPtr,
        len: u32,
        cap: u32,
        alloc_raw: u64,
    ) VmEvalError!void {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        try self.writePointerAt(vec_ptr, ptr_align, data_ptr);
        var len_buf: [4]u8 = undefined;
        var cap_buf: [4]u8 = undefined;
        std.mem.writeInt(u32, &len_buf, len, .little);
        std.mem.writeInt(u32, &cap_buf, cap, .little);
        try self.writeScalarBytes(try self.advanceSymbolicPtr(vec_ptr, ptr_width), 2, &len_buf);
        try self.writeScalarBytes(try self.advanceSymbolicPtr(vec_ptr, ptr_width + 4), 2, &cap_buf);
        try self.writeUsizeAt(try self.advanceSymbolicPtr(vec_ptr, ptr_width + 8), alloc_raw);
    }

    /// Computes the aligned total byte capacity and power-of-two alignment of a `#soa Vec[S]` slab for `cap` elements.
    fn computeSoaSlabLayout(
        self: *const MirVm,
        elem_struct_ty: TypeId,
        cap: u32,
    ) struct { total_bytes: u64, align_bytes: u64, align_log2: u8 } {
        const elem_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            elem_struct_ty,
            self.options.target_layout,
        );
        const align_log2: u8 = @max(@max(elem_lay.align_log2, self.options.target_layout.simd_align_log2), 4);
        const align_bytes: u64 = @as(u64, 1) << @intCast(align_log2);
        if (cap == 0) {
            return .{ .total_bytes = 0, .align_bytes = align_bytes, .align_log2 = align_log2 };
        }
        var max_end_byte: u64 = 0;
        var sz_col: u32 = 0;
        while (true) : (sz_col += 1) {
            const col_info = type_system.computeSoaColumnInfoReadOnly(
                self.pool,
                self.sym_table,
                elem_struct_ty,
                cap,
                sz_col,
                self.options.target_layout,
            ) orelse break;
            const col_lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                col_info.field_ty,
                self.options.target_layout,
            );
            const col_end = col_info.byte_offset + (@as(u64, cap) * col_lay.byte_size);
            if (col_end > max_end_byte) max_end_byte = col_end;
        }
        return .{
            .total_bytes = max_end_byte,
            .align_bytes = align_bytes,
            .align_log2 = align_log2,
        };
    }

    /// Resolves `AllocatorHandle.alloc` and `AllocatorHandle.dealloc` `MirBody` pointers in `MirVm` when `cx.mem` is loaded.
    fn resolveAllocatorHandleBodiesInVm(
        self: *MirVm,
    ) VmEvalError!?struct {
        alloc_body: *const MirBody,
        dealloc_body: *const MirBody,
        handle_ty: TypeId,
        layout_ty: TypeId,
        ptr_ty: TypeId,
        res_ty: TypeId,
    } {
        var alloc_fn_idx: ?u32 = null;
        var dealloc_fn_idx: ?u32 = null;
        for (self.sym_table.symbols.items) |cand_sym| {
            if (cand_sym.kind == .struct_sym and
                std.mem.eql(u8, cand_sym.name_text, "AllocatorHandle") and
                !cand_sym.target_scope.isNone())
            {
                for (self.sym_table.getScopeMembers(cand_sym.target_scope)) |mem_idx| {
                    const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                    if (mem_sym.kind != .fn_sym) continue;
                    if (std.mem.eql(u8, mem_sym.name_text, "alloc")) {
                        alloc_fn_idx = self.resolveOrLoadCallable(mem_sym.def_id, mem_idx) catch null;
                    } else if (std.mem.eql(u8, mem_sym.name_text, "dealloc")) {
                        dealloc_fn_idx = self.resolveOrLoadCallable(mem_sym.def_id, mem_idx) catch null;
                    }
                }
                break;
            }
        }
        const a_idx = alloc_fn_idx orelse return null;
        const d_idx = dealloc_fn_idx orelse return null;
        if (a_idx >= self.callables.items.len or d_idx >= self.callables.items.len) return null;
        const alloc_body = self.callables.items[a_idx].body orelse return null;
        const dealloc_body = self.callables.items[d_idx].body orelse return null;
        if (alloc_body.param_count != 2 or alloc_body.locals.items.len < 3) return null;
        if (dealloc_body.param_count != 3 or dealloc_body.locals.items.len < 4) return null;
        return .{
            .alloc_body = alloc_body,
            .dealloc_body = dealloc_body,
            .handle_ty = self.pool.unwrapUnderlyingType(alloc_body.locals.items[1].type_id),
            .layout_ty = self.pool.unwrapUnderlyingType(alloc_body.locals.items[2].type_id),
            .ptr_ty = self.pool.unwrapUnderlyingType(dealloc_body.locals.items[2].type_id),
            .res_ty = self.pool.unwrapUnderlyingType(alloc_body.ret_ty),
        };
    }

    /// Invokes `AllocatorHandle.dealloc` in `MirVm` when `cx.mem.AllocatorHandle` is available, returning `true` if handled.
    fn tryDeallocSoaViaAllocatorHandle(
        self: *MirVm,
        alloc_raw: u64,
        data_ptr: SymbolicPtr,
        elem_struct_ty: TypeId,
        old_cap: u32,
    ) VmEvalError!bool {
        const ah = (try self.resolveAllocatorHandleBodiesInVm()) orelse return false;
        const old_lay = self.computeSoaSlabLayout(elem_struct_ty, old_cap);
        if (old_lay.total_bytes == 0) return true;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const handle_snap = try self.allocSnapshotForType(ah.handle_ty, false);
        try self.writeUsizeAt(handle_snap, alloc_raw);
        self.sealSnapshot(handle_snap);
        const handle_slot = try self.loadTypedSlotFromMemory(handle_snap, ah.handle_ty);

        const layout_snap = try self.allocSnapshotForType(ah.layout_ty, false);
        try self.writeUsizeAt(layout_snap, old_lay.total_bytes);
        try self.writeUsizeAt(try self.advanceSymbolicPtr(layout_snap, ptr_width), old_lay.align_bytes);
        self.sealSnapshot(layout_snap);
        const layout_slot = try self.loadTypedSlotFromMemory(layout_snap, ah.layout_ty);

        const ptr_slot = RegSlot{ .sym_ptr = data_ptr };
        _ = try self.invokeBodyInternal(
            ah.dealloc_body,
            &[3]RegSlot{ handle_slot, ptr_slot, layout_slot },
            &.{},
            self.active_inst_span,
        );
        return true;
    }

    /// Grows `vec_ptr`'s columnar slab to at least `min_cap`, copying `0..len` across all columns.
    fn reallocSoaVecBuffer(
        self: *MirVm,
        vec_ptr: SymbolicPtr,
        elem_struct_ty: TypeId,
        min_cap: u64,
        is_try: bool,
    ) VmEvalError!bool {
        const hdr = try self.readSoaVecHeader(vec_ptr);
        if (min_cap <= hdr.cap) return true;
        if (min_cap > std.math.maxInt(u32)) {
            if (is_try) return false;
            return self.failWithTrap(
                error.ResourceLimitExceeded,
                .e0508_comptime_resource_limit_exceeded,
                "`#soa Vec` capacity exceeded `u32.MAX`",
                "`#soa Vec` capacity overflow",
                null,
            );
        }
        const doubled: u64 = @max(@as(u64, hdr.cap) * 2, 8);
        const target_u64: u64 = @min(@max(doubled, min_cap), std.math.maxInt(u32));
        const new_cap: u32 = @intCast(target_u64);
        const new_slab = self.computeSoaSlabLayout(elem_struct_ty, new_cap);
        var used_ah_alloc = false;
        const new_ptr: SymbolicPtr = blk_alloc: {
            if (try self.resolveAllocatorHandleBodiesInVm()) |ah| {
                used_ah_alloc = true;
                const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                const handle_snap = try self.allocSnapshotForType(ah.handle_ty, false);
                try self.writeUsizeAt(handle_snap, hdr.alloc_raw);
                self.sealSnapshot(handle_snap);
                const handle_slot = try self.loadTypedSlotFromMemory(handle_snap, ah.handle_ty);

                const layout_snap = try self.allocSnapshotForType(ah.layout_ty, false);
                try self.writeUsizeAt(layout_snap, new_slab.total_bytes);
                try self.writeUsizeAt(try self.advanceSymbolicPtr(layout_snap, ptr_width), new_slab.align_bytes);
                self.sealSnapshot(layout_snap);
                const layout_slot = try self.loadTypedSlotFromMemory(layout_snap, ah.layout_ty);

                const res_slot = try self.invokeBodyInternal(
                    ah.alloc_body,
                    &[2]RegSlot{ handle_slot, layout_slot },
                    &.{},
                    self.active_inst_span,
                );
                const res_snap = try self.allocSnapshotForType(ah.res_ty, false);
                try self.storeTypedSlotToMemory(res_snap, ah.res_ty, res_slot);
                const disc = try self.readSumDiscriminantAt(res_snap, ah.res_ty);
                if (disc != 0) {
                    if (is_try) return false;
                    return self.failWithTrap(
                        error.ResourceLimitExceeded,
                        .e0508_comptime_resource_limit_exceeded,
                        "`#soa Vec` allocation failed with `OutOfMemory`",
                        "`#soa Vec` out of memory",
                        null,
                    );
                }
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    ah.res_ty,
                    self.options.target_layout,
                );
                const ok_ptr = try self.readPointerAt(
                    try self.advanceSymbolicPtr(res_snap, sum_info.payload_offset),
                    self.options.target_layout.ptr_align_log2,
                );
                if (new_slab.total_bytes > 0) {
                    var zbuf: [64]u8 = @splat(0);
                    var zoff: u64 = 0;
                    while (zoff < new_slab.total_bytes) {
                        const chunk: usize = @intCast(@min(new_slab.total_bytes - zoff, zbuf.len));
                        try self.writeScalarBytes(try self.advanceSymbolicPtr(ok_ptr, zoff), 0, zbuf[0..chunk]);
                        zoff += chunk;
                    }
                }
                if (ok_ptr.alloc_id.domain() == .vm_alloc) {
                    const a_idx = ok_ptr.alloc_id.payloadIndex();
                    if (a_idx > 0 and a_idx < self.allocations.items.len) {
                        self.allocations.items[a_idx].soa_elem_capacity = new_cap;
                    }
                }
                break :blk_alloc ok_ptr;
            }
            const total_bytes: u64 = (new_slab.total_bytes + 15) & ~@as(u64, 15);
            if (total_bytes > self.options.mem_limit -| self.bytes_used) {
                if (is_try) return false;
            }
            const is_arena_backed = (hdr.alloc_raw & 0x3) == 1;
            if (is_arena_backed) {
                const aid = self.allocMemory(total_bytes, new_slab.align_log2, true, false, true, new_cap, self.active_inst_span) catch |err| {
                    if (is_try and err == error.ResourceLimitExceeded) return false;
                    return err;
                };
                break :blk_alloc .{ .alloc_id = aid, .byte_offset = 0 };
            }
            const hp = self.allocHeapMemory(total_bytes, new_slab.align_log2, self.active_inst_span) catch |err| {
                if (is_try and err == error.ResourceLimitExceeded) return false;
                return err;
            };
            self.allocations.items[hp.alloc_id.payloadIndex()].soa_elem_capacity = new_cap;
            break :blk_alloc hp;
        };

        if (hdr.len > 0 and hdr.cap > 0 and !hdr.data_ptr.alloc_id.isNullOrNone()) {
            var col_ord: u32 = 0;
            while (true) : (col_ord += 1) {
                const old_col = computeSoaColumnOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    col_ord,
                    hdr.cap,
                    self.options.target_layout,
                ) orelse break;
                const new_col = computeSoaColumnOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    col_ord,
                    new_cap,
                    self.options.target_layout,
                ) orelse break;
                const field_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    old_col.field_ty,
                    self.options.target_layout,
                );
                const copy_bytes = try self.mulOffsetChecked(hdr.len, field_lay.byte_size);
                if (copy_bytes > 0) {
                    try self.copyMemoryRange(
                        try self.advanceSymbolicPtr(new_ptr, new_col.column_byte_offset),
                        try self.advanceSymbolicPtr(hdr.data_ptr, old_col.column_byte_offset),
                        copy_bytes,
                        field_lay.align_log2,
                    );
                }
            }
        }

        if (!hdr.data_ptr.alloc_id.isNullOrNone() and hdr.data_ptr.alloc_id.domain() == .vm_alloc) {
            const old_idx = hdr.data_ptr.alloc_id.payloadIndex();
            if (old_idx > 0 and old_idx < self.allocations.items.len and self.allocations.items[old_idx].is_live) {
                if (used_ah_alloc) {
                    if (hdr.cap > 0 and (hdr.alloc_raw & 0x7) == 0) {
                        _ = try self.tryDeallocSoaViaAllocatorHandle(hdr.alloc_raw, hdr.data_ptr, elem_struct_ty, hdr.cap);
                    }
                } else if (self.allocations.items[old_idx].is_heap_alloc) {
                    try self.freeHeapMemory(hdr.data_ptr);
                } else {
                    self.allocations.items[old_idx].is_live = false;
                }
            }
        }

        try self.writeSoaVecHeader(vec_ptr, new_ptr, hdr.len, new_cap, hdr.alloc_raw);
        return true;
    }

    /// Looks up a 3-parameter custom `Display.fmt` or `Debug.fmt_debug` callable on nominal type `ty`.
    fn lookupFmtTraitCallable(self: *MirVm, ty: TypeId, method_name: []const u8) VmEvalError!?u32 {
        const ty_node = self.pool.getNode(ty);
        if (ty_node.tag != .struct_ty and ty_node.tag != .enum_ty and ty_node.tag != .union_ty) return null;
        const is_debug_method = std.mem.eql(u8, method_name, "fmt_debug");
        const sym_idx = SymbolIndex.fromInt(ty_node.rhs);
        if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
            const nom_sym = self.sym_table.getSymbol(sym_idx).*;
            if (!nom_sym.target_scope.isNone()) {
                for (self.sym_table.getScopeMembers(nom_sym.target_scope)) |mem_idx| {
                    const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                    if (mem_sym.kind == .fn_sym and std.mem.eql(u8, mem_sym.name_text, method_name)) {
                        if (is_debug_method and mem_sym.is_derived) continue;
                        if (try self.tryResolveOrLoadCallable(mem_sym.def_id, mem_idx)) |found_idx| {
                            if (self.callables.items[found_idx].body) |cand_body| {
                                if (is_debug_method and cand_body.is_derived) continue;
                                if (cand_body.param_count == 3) return found_idx;
                            }
                        }
                    }
                }
            }
        }
        return null;
    }

    /// Streams `FmtArgs` pieces and formatted arguments through `FmtWriter.write_fn` (`@fmt_write`).
    fn evalFmtWriteInVm(
        self: *MirVm,
        body: *const MirBody,
        frame_idx: usize,
        args: []const u32,
        ret_raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        const res_ty = self.pool.unwrapUnderlyingType(ret_raw_ty);
        const makeOk = struct {
            /// Constructs a `unit!FmtError` `.Ok(())` `RegSlot` for `@fmt_write` completion.
            fn build(vm: *MirVm, r_ty: TypeId) VmEvalError!RegSlot {
                const ok_snap = try vm.allocSnapshotForType(r_ty, true);
                try vm.writeSumDiscriminantAt(ok_snap, r_ty, 0);
                vm.sealSnapshot(ok_snap);
                return vm.loadTypedSlotFromMemory(ok_snap, r_ty);
            }
        }.build;
        if (args.len < 2) return makeOk(self, res_ty);

        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        const str_stride: u32 = ptr_width * 2;
        const arg_stride: u32 = ptr_width * 2 + 8;

        const out_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
        const fmt_args_slot = self.call_stack.items[frame_idx].regs[args[1]];
        const writer_ref_ty = self.pool.unwrapUnderlyingType(body.getInst(MirValueId.fromInt(args[0])).type_id);
        const writer_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(self.pool.getNode(writer_ref_ty).lhs));
        const ctx_off: u32 = @intCast(type_system.computeStructFieldOffset(
            self.pool,
            self.sym_table,
            writer_ty,
            0,
            self.options.target_layout,
        ) orelse 0);
        const wfn_off: u32 = @intCast(type_system.computeStructFieldOffset(
            self.pool,
            self.sym_table,
            writer_ty,
            1,
            self.options.target_layout,
        ) orelse ptr_width);
        const ctx_ptr = try self.readPointerAt(try self.advanceSymbolicPtr(out_ptr, ctx_off), ptr_align);
        const write_fn_ptr = try self.readPointerAt(try self.advanceSymbolicPtr(out_ptr, wfn_off), ptr_align);
        if (!write_fn_ptr.alloc_id.isFnAddr()) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "`FmtWriter.write_fn` is not a valid function pointer",
                "invalid `FmtWriter.write_fn` here",
                null,
            );
        }
        const write_fn_idx = write_fn_ptr.alloc_id.payloadIndex();
        if (write_fn_idx >= self.callables.items.len or self.callables.items[write_fn_idx].body == null) {
            return error.UnresolvedCallee;
        }
        const write_body = self.callables.items[write_fn_idx].body.?;

        const writeChunk = struct {
            /// Invokes `FmtWriter.write_fn` on `chunk` and returns `.Some(err_slot)` on early error exit.
            fn emit(
                vm: *MirVm,
                f_idx: usize,
                w_body: *const MirBody,
                c_ptr: SymbolicPtr,
                chunk: []const u8,
                r_ty: TypeId,
            ) VmEvalError!?RegSlot {
                if (chunk.len == 0) return null;
                const chunk_aid = try vm.allocMemory(chunk.len, 0, false, true, true, 0, vm.active_inst_span);
                vm.call_stack.items[f_idx].extra_stack_allocs.append(vm.allocator, chunk_aid) catch
                    return error.OutOfMemory;
                @memcpy(vm.allocations.items[chunk_aid.payloadIndex()].bytes, chunk);
                const param2_ty = if (w_body.locals.items.len >= 3)
                    vm.pool.unwrapUnderlyingType(w_body.locals.items[2].type_id)
                else
                    TypeId.str_ty;
                const param2_node = vm.pool.getNode(param2_ty);
                const slice_ty = if (param2_node.tag == .ref_ty or param2_node.tag == .mut_ref_ty)
                    vm.pool.unwrapUnderlyingType(TypeId.fromInt(param2_node.lhs))
                else
                    param2_ty;
                const slice_slot = try vm.makeFatSliceSlot(
                    slice_ty,
                    .{ .alloc_id = chunk_aid, .byte_offset = 0 },
                    chunk.len,
                );
                const call_ret = try vm.invokeBodyInternal(
                    w_body,
                    &[2]RegSlot{ .{ .sym_ptr = c_ptr }, slice_slot },
                    &.{},
                    vm.active_inst_span,
                );
                if (try vm.isResultSlotErr(call_ret, r_ty)) return call_ret;
                return null;
            }
        }.emit;

        const pieces_fat = try self.readFatSliceParts(fmt_args_slot.sym_ptr);
        const args_fat = try self.readFatSliceParts(
            try self.advanceSymbolicPtr(fmt_args_slot.sym_ptr, ptr_width * 2),
        );

        var piece_i: u64 = 0;
        while (piece_i < pieces_fat.elem_len) : (piece_i += 1) {
            try self.tickStepBudget();
            const piece_ptr = try self.advanceSymbolicPtr(
                pieces_fat.data_ptr,
                try self.mulOffsetChecked(piece_i, str_stride),
            );
            const piece_slot = try self.loadTypedSlotFromMemory(piece_ptr, .str_ty);
            const piece_bytes = try self.readStrSlotBytes(piece_slot);
            defer self.allocator.free(piece_bytes);
            if (try writeChunk(self, frame_idx, write_body, ctx_ptr, piece_bytes, res_ty)) |err_slot| {
                return err_slot;
            }

            if (piece_i < args_fat.elem_len) {
                const arg_entry_ptr = try self.advanceSymbolicPtr(
                    args_fat.data_ptr,
                    try self.mulOffsetChecked(piece_i, arg_stride),
                );
                var data_ptr = try self.readPointerAt(arg_entry_ptr, ptr_align);
                const hole_ty_u64 = try self.readUsizeAt(try self.advanceSymbolicPtr(arg_entry_ptr, ptr_width));
                var spec_bytes: [8]u8 = undefined;
                try self.readScalarBytes(
                    try self.advanceSymbolicPtr(arg_entry_ptr, ptr_width * 2),
                    2,
                    &spec_bytes,
                );
                const spec_lo = std.mem.readInt(u32, spec_bytes[0..4], .little);
                const spec_hi = std.mem.readInt(u32, spec_bytes[4..8], .little);
                var hole_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(@truncate(hole_ty_u64)));
                const raw_verb: u4 = @intCast((spec_lo >> 27) & 0xF);
                const is_debug_eq = ((spec_lo >> 31) & 0x1) != 0;
                const verb: u4 = if (raw_verb == 0 and is_debug_eq) 1 else raw_verb;

                if (verb != 9) {
                    var peel_k: u32 = 0;
                    while (peel_k < 16) : (peel_k += 1) {
                        const hn = self.pool.getNode(hole_ty);
                        if (hn.tag == .ref_ty or hn.tag == .mut_ref_ty) {
                            if (!self.pool.isSliceRefType(hole_ty)) {
                                data_ptr = try self.readPointerAt(data_ptr, ptr_align);
                            }
                            hole_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(hn.lhs));
                        } else break;
                    }
                }

                if ((verb == 0 or verb == 1) and
                    (try self.lookupFmtTraitCallable(hole_ty, if (verb == 1) "fmt_debug" else "fmt")) != null)
                {
                    const fmt_fn_idx = (try self.lookupFmtTraitCallable(
                        hole_ty,
                        if (verb == 1) "fmt_debug" else "fmt",
                    )).?;
                    const fmt_body = self.callables.items[fmt_fn_idx].body.?;
                    const spec_snap = try self.allocSnapshotForType(.fmt_spec_ty, true);
                    try self.writeScalarBytes(spec_snap, 2, &spec_bytes);
                    self.sealSnapshot(spec_snap);
                    const fmt_ret = try self.invokeBodyInternal(
                        fmt_body,
                        &[3]RegSlot{
                            .{ .sym_ptr = data_ptr },
                            .{ .sym_ptr = out_ptr },
                            .{ .sym_ptr = spec_snap },
                        },
                        &.{},
                        self.active_inst_span,
                    );
                    if (try self.isResultSlotErr(fmt_ret, res_ty)) return fmt_ret;
                    continue;
                }

                const hole_slot = try self.loadTypedSlotFromMemory(data_ptr, hole_ty);
                var hole_buf: std.ArrayListUnmanaged(u8) = .empty;
                defer hole_buf.deinit(self.allocator);
                try self.appendFormattedWithSpec(&hole_buf, hole_ty, hole_slot, spec_lo, spec_hi);
                if (try writeChunk(self, frame_idx, write_body, ctx_ptr, hole_buf.items, res_ty)) |err_slot| {
                    return err_slot;
                }
            }
        }
        return makeOk(self, res_ty);
    }

    // ------- Stackless Coroutine & FIFO TaskGroup Scheduler -------

    /// Allocates a mutable, zero-initialized `Future[T]` snapshot with its 4-word header populated.
    fn makeFutureSnapshot(
        self: *MirVm,
        fut_ty: TypeId,
        handle_id: u64,
        fut_kind: VmFutureKind,
        aux_u64: u64,
        out_ty: TypeId,
    ) VmEvalError!RegSlot {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            fut_ty,
            self.options.target_layout,
        );
        const min_bytes = @max(lay.byte_size, @as(u64, ptr_width) * 4);
        const alloc_id = try self.allocMemory(
            min_bytes,
            @max(lay.align_log2, self.options.target_layout.ptr_align_log2),
            true,
            false,
            true,
            0,
            self.active_inst_span,
        );
        const snap = SymbolicPtr{ .alloc_id = alloc_id, .byte_offset = 0 };
        try self.writeUsizeAt(snap, handle_id);
        try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width), @backingInt(fut_kind));
        try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width * 2), aux_u64);
        try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width * 3), out_ty.toU32());
        return .{ .sym_ptr = snap };
    }

    /// Captures the active 10-slot `Context` bank into a `VmContextSnapshot`.
    fn captureContextSnapshot(self: *const MirVm) VmContextSnapshot {
        return .{
            .slots = self.context_slots,
            .inits = self.context_slots_init,
            .types = self.context_slot_types,
        };
    }

    /// Restores `snap` into the active 10-slot `Context` bank.
    fn restoreContextSnapshot(self: *MirVm, snap: VmContextSnapshot) void {
        self.context_slots = snap.slots;
        self.context_slots_init = snap.inits;
        self.context_slot_types = snap.types;
    }

    /// Evaluates an `is_async` entrypoint (`async fn main`) by constructing an unpolled coroutine and blocking on it.
    fn evalAsyncBodyBlocking(
        self: *MirVm,
        body: *const MirBody,
        arg_slots: []const RegSlot,
    ) VmEvalError!RegSlot {
        const fut_ty = self.pool.internFuture(body.ret_ty, body.def_id.asInt()) catch return error.OutOfMemory;
        const coro_id = try self.createCoroFrame(body, arg_slots, &.{});
        const fut_slot = try self.makeFutureSnapshot(fut_ty, coro_id + 1, .coro_frame, 0, body.ret_ty);
        return self.blockOnFutureInVm(fut_slot.sym_ptr, fut_ty, body.ret_ty);
    }

    /// Resolves `async_future_make` (`[def_id, sym_idx, callee_val, args…]`) into a lazy unpolled `Future[T]`.
    fn evalAsyncFutureMake(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        fut_raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        if (args.len < 3) return .{ .scalar_u64 = 0 };
        const caller_body = self.call_stack.items[frame_idx].body;
        const def_bits = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[args[0]],
            caller_body.getInst(MirValueId.fromInt(args[0])).type_id,
        );
        const sym_bits = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[args[1]],
            caller_body.getInst(MirValueId.fromInt(args[1])).type_id,
        );
        const direct_def = DefId.fromInt(@truncate(def_bits));
        const direct_sym = SymbolIndex.fromInt(@truncate(sym_bits));
        const callee_vid = MirValueId.fromInt(args[2]);
        const callee_slot = self.call_stack.items[frame_idx].regs[args[2]];
        const callee_ty = self.pool.unwrapUnderlyingType(caller_body.getInst(callee_vid).type_id);
        const callee_node = self.pool.getNode(callee_ty);

        var val_args: std.ArrayListUnmanaged(RegSlot) = .empty;
        defer val_args.deinit(self.allocator);
        var alias_places: std.ArrayListUnmanaged(SymbolicPtr) = .empty;
        defer alias_places.deinit(self.allocator);

        var target_body_opt: ?*const MirBody = null;
        var formal_count: usize = 0;

        if (callee_node.tag == .closure_ty) {
            const sig_view = self.pool.getFnSignatureView(callee_ty);
            formal_count = if (sig_view) |sv| sv.paramCount() else 0;
            var fn_idx_opt: ?u32 = null;
            if (!direct_def.isNone() or !direct_sym.isNone()) {
                fn_idx_opt = try self.tryResolveOrLoadCallable(direct_def, direct_sym);
            }
            if (fn_idx_opt == null) {
                const fn_ptr = try self.readPointerAt(
                    try self.advanceSymbolicPtr(callee_slot.sym_ptr, self.options.target_layout.ptr_byte_size),
                    self.options.target_layout.ptr_align_log2,
                );
                if (fn_ptr.alloc_id.isFnAddr()) fn_idx_opt = fn_ptr.alloc_id.payloadIndex();
            }
            if (fn_idx_opt) |fn_idx| {
                if (fn_idx < self.callables.items.len) {
                    target_body_opt = self.callables.items[fn_idx].body;
                }
            }
            if (target_body_opt) |closure_body| {
                const capture_count = closure_body.param_count -| formal_count;
                const cap_env_ptr = try self.readPointerAt(
                    callee_slot.sym_ptr,
                    self.options.target_layout.ptr_align_log2,
                );
                if (capture_count > 0) {
                    var cur_off: u64 = 0;
                    for (0..capture_count) |cap_i| {
                        const cap_ty = closure_body.locals.items[1 + cap_i].type_id;
                        const cap_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            cap_ty,
                            self.options.target_layout,
                        );
                        if (cap_lay.byte_size == 0) {
                            val_args.append(self.allocator, .{ .scalar_u64 = 0 }) catch return error.OutOfMemory;
                            continue;
                        }
                        cur_off = std.mem.alignForward(u64, cur_off, @max(@as(u64, cap_lay.align_bytes), 1));
                        const cap_ptr = try self.advanceSymbolicPtr(cap_env_ptr, cur_off);
                        const cap_slot = try self.loadTypedSlotFromMemory(cap_ptr, cap_ty);
                        val_args.append(self.allocator, cap_slot) catch return error.OutOfMemory;
                        cur_off += cap_lay.byte_size;
                    }
                }
            }
        } else {
            var fn_idx_opt: ?u32 = null;
            if (!direct_def.isNone() or !direct_sym.isNone()) {
                fn_idx_opt = try self.tryResolveOrLoadCallable(direct_def, direct_sym);
            }
            if (fn_idx_opt == null and callee_slot.sym_ptr.alloc_id.isFnAddr()) {
                fn_idx_opt = callee_slot.sym_ptr.alloc_id.payloadIndex();
            }
            if (fn_idx_opt) |fn_idx| {
                if (fn_idx < self.callables.items.len) {
                    target_body_opt = self.callables.items[fn_idx].body;
                }
            }
            if (target_body_opt) |fn_body| {
                formal_count = fn_body.param_count;
            }
        }

        const target_body = target_body_opt orelse {
            return self.failWithTrap(
                error.UnresolvedCallee,
                .e0503_forbidden_comptime_operation,
                "cannot resolve target `async` function body",
                "unresolved `async` callee here",
                null,
            );
        };

        const capture_base: usize = target_body.param_count -| formal_count;
        const avail_args = @min(formal_count, args.len - 3);
        for (0..avail_args) |arg_i| {
            const param_decl = target_body.locals.items[1 + capture_base + arg_i];
            const raw_slot = self.call_stack.items[frame_idx].regs[args[3 + arg_i]];
            if (param_decl.mode() == .inout_mode or param_decl.mode() == .set_mode) {
                alias_places.append(self.allocator, raw_slot.sym_ptr) catch return error.OutOfMemory;
            } else {
                val_args.append(self.allocator, raw_slot) catch return error.OutOfMemory;
            }
        }

        const coro_id = try self.createCoroFrame(target_body, val_args.items, alias_places.items);
        const fut_ty = self.pool.unwrapUnderlyingType(fut_raw_ty);
        const out_ty = self.pool.getFutureOutputType(fut_ty) orelse target_body.ret_ty;
        return self.makeFutureSnapshot(fut_ty, coro_id + 1, .coro_frame, 0, out_ty);
    }

    /// Allocates an unpolled `VmCoroFrame` (`state == .unpolled`) with parameter slots initialized.
    fn createCoroFrame(
        self: *MirVm,
        body: *const MirBody,
        arg_slots: []const RegSlot,
        alias_places: []const SymbolicPtr,
    ) VmEvalError!u32 {
        const reg_count = body.insts.len;
        const local_count = body.locals.items.len;

        const regs: []RegSlot = if (reg_count > 0)
            self.allocator.alloc(RegSlot, reg_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (regs.len > 0) self.allocator.free(regs);
        if (regs.len > 0) @memset(regs, .{ .scalar_u64 = 0 });

        const local_ptrs: []SymbolicPtr = if (local_count > 0)
            self.allocator.alloc(SymbolicPtr, local_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (local_ptrs.len > 0) self.allocator.free(local_ptrs);
        if (local_ptrs.len > 0) @memset(local_ptrs, SymbolicPtr.NULL);

        const owned_local_allocs: []ComptimeAllocId = if (local_count > 0)
            self.allocator.alloc(ComptimeAllocId, local_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (owned_local_allocs.len > 0) self.allocator.free(owned_local_allocs);
        if (owned_local_allocs.len > 0) @memset(owned_local_allocs, .none);

        var val_cursor: usize = 0;
        var alias_cursor: usize = 0;

        for (body.locals.items, 0..) |loc_decl, loc_i| {
            const is_param = loc_i >= 1 and loc_i <= body.param_count;
            if (is_param and (loc_decl.mode() == .inout_mode or loc_decl.mode() == .set_mode) and
                alias_cursor < alias_places.len)
            {
                local_ptrs[loc_i] = alias_places[alias_cursor];
                alias_cursor += 1;
                continue;
            }

            const lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                loc_decl.type_id,
                self.options.target_layout,
            );
            const unwrapped_loc = self.pool.unwrapUnderlyingType(loc_decl.type_id);
            const loc_node = self.pool.getNode(unwrapped_loc);
            const soa_cap: u32 = if (loc_node.tag == .soa_array_ty)
                (loc_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG)
            else
                0;
            const loc_span = self.resolveTokenSpan(body.file_id, loc_decl.origin_token);
            const alloc_id = try self.allocMemory(
                lay.byte_size,
                lay.align_log2,
                true,
                false,
                true,
                soa_cap,
                loc_span,
            );
            local_ptrs[loc_i] = .{ .alloc_id = alloc_id, .byte_offset = 0 };
            owned_local_allocs[loc_i] = alloc_id;

            if (is_param and val_cursor < arg_slots.len) {
                if (loc_decl.mode() != .set_mode) {
                    try self.storeTypedSlotToMemory(local_ptrs[loc_i], loc_decl.type_id, arg_slots[val_cursor]);
                }
                val_cursor += 1;
            }
        }

        const coro_id: u32 = @intCast(self.coro_frames.items.len);
        self.coro_op_counter += 1;
        self.coro_frames.append(self.allocator, .{
            .body = body,
            .state = .unpolled,
            .regs = regs,
            .local_ptrs = local_ptrs,
            .owned_local_allocs = owned_local_allocs,
        }) catch return error.OutOfMemory;
        return coro_id;
    }

    /// Marks all coroutine-owned local allocations dead (`is_live = false`) and frees frame buffers.
    fn releaseCoroFrame(self: *MirVm, coro_id: u32) void {
        if (coro_id >= self.coro_frames.items.len) return;
        const coro = &self.coro_frames.items[coro_id];
        if (coro.is_released) return;
        for (coro.owned_local_allocs) |owned_aid| {
            if (owned_aid != .none and owned_aid.domain() == .vm_alloc) {
                const slot_i = owned_aid.payloadIndex();
                if (slot_i > 1 and slot_i < self.allocations.items.len) {
                    self.allocations.items[slot_i].is_live = false;
                }
            }
        }
        for (coro.extra_allocs.items) |extra_aid| {
            if (extra_aid != .none and extra_aid.domain() == .vm_alloc) {
                const slot_i = extra_aid.payloadIndex();
                if (slot_i > 1 and slot_i < self.allocations.items.len) {
                    self.allocations.items[slot_i].is_live = false;
                }
            }
        }
        coro.extra_allocs.deinit(self.allocator);
        if (coro.owned_local_allocs.len > 0) self.allocator.free(coro.owned_local_allocs);
        if (coro.local_ptrs.len > 0) self.allocator.free(coro.local_ptrs);
        if (coro.regs.len > 0) self.allocator.free(coro.regs);
        coro.regs = &.{};
        coro.local_ptrs = &.{};
        coro.owned_local_allocs = &.{};
        coro.is_released = true;
    }

    /// Evaluates `async_spawn`: registers a `VmTaskNode` on `group` and appends it to the FIFO ready queue.
    fn evalAsyncSpawn(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
    ) VmEvalError!RegSlot {
        if (args.len < 3) return .{ .scalar_u64 = 0 };
        const caller_body = self.call_stack.items[frame_idx].body;
        const group_ref_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
        const group_handle = try self.readPointerAt(group_ref_ptr, self.options.target_layout.ptr_align_log2);
        const group_id = group_handle.byte_offset -| 1;

        const fut_vid = MirValueId.fromInt(args[2]);
        const fut_ty = self.pool.unwrapUnderlyingType(caller_body.getInst(fut_vid).type_id);
        const out_ty = if (self.pool.getFutureOutputType(fut_ty)) |out_t|
            self.pool.unwrapUnderlyingType(out_t)
        else
            TypeId.unit_ty;
        const src_fut_ptr = self.call_stack.items[frame_idx].regs[args[2]].sym_ptr;

        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const fut_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            fut_ty,
            self.options.target_layout,
        );
        const owned_fut_id = try self.allocMemory(
            @max(fut_lay.byte_size, @as(u64, ptr_width) * 4),
            @max(fut_lay.align_log2, self.options.target_layout.ptr_align_log2),
            true,
            false,
            true,
            0,
            self.active_inst_span,
        );
        const owned_fut_ptr = SymbolicPtr{ .alloc_id = owned_fut_id, .byte_offset = 0 };
        try self.copyMemoryRange(owned_fut_ptr, src_fut_ptr, fut_lay.byte_size, 0);
        if (src_fut_ptr.alloc_id.domain() == .vm_alloc) {
            const src_idx = src_fut_ptr.alloc_id.payloadIndex();
            if (src_idx > 1 and src_idx < self.allocations.items.len and self.allocations.items[src_idx].is_mutable) {
                try self.writeUsizeAt(try self.advanceSymbolicPtr(src_fut_ptr, ptr_width), 0);
            }
        }

        const task_id: u32 = @intCast(self.task_nodes.items.len);
        self.task_nodes.append(self.allocator, .{
            .group_id = group_id,
            .fut_ptr = owned_fut_ptr,
            .fut_ty = fut_ty,
            .out_ty = out_ty,
            .ctx_snapshot = self.captureContextSnapshot(),
        }) catch return error.OutOfMemory;

        if (group_id < self.task_groups.items.len) {
            self.task_groups.items[group_id].task_ids.append(self.allocator, task_id) catch return error.OutOfMemory;
        }
        self.exec_ready_queue.append(self.allocator, task_id + 1) catch return error.OutOfMemory;

        return .{
            .sym_ptr = .{
                .alloc_id = self.dangling_empty_alloc,
                .byte_offset = task_id + 1,
            },
        };
    }

    /// Evaluates `async_cancel` (`handle.cancel()`, `group.cancel_all()`, `group.is_canceled()`, `group.token()`).
    fn evalAsyncCancel(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        ret_raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        if (args.len < 1) return .{ .scalar_u64 = 0 };
        const ret_ty = self.pool.unwrapUnderlyingType(ret_raw_ty);

        // [1] `group.is_canceled()` (`flag == 1`) or `group.token()` (`flag == 2`):
        if (args.len >= 2 or ret_ty == .bool_ty) {
            const caller_body = self.call_stack.items[frame_idx].body;
            const flag_val: u64 = if (args.len >= 2)
                @truncate(@as(u128, @bitCast(try self.readIntBitsFromSlot(
                    self.call_stack.items[frame_idx].regs[args[1]],
                    caller_body.getInst(MirValueId.fromInt(args[1])).type_id,
                ))))
            else
                1;
            const group_ref_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
            const group_handle = try self.readPointerAt(group_ref_ptr, self.options.target_layout.ptr_align_log2);
            const group_id = group_handle.byte_offset -| 1;
            if (flag_val == 2) {
                var flag_ptr = SymbolicPtr.NULL;
                if (group_id < self.task_groups.items.len) {
                    var flag_alloc = self.task_groups.items[group_id].cancel_flag_alloc;
                    if (flag_alloc == .none) {
                        flag_alloc = try self.allocMemory(8, 3, true, false, true, 0, self.active_inst_span);
                        self.task_groups.items[group_id].cancel_flag_alloc = flag_alloc;
                        var init_buf: [8]u8 = @splat(0);
                        std.mem.writeInt(
                            u64,
                            &init_buf,
                            @intFromBool(self.task_groups.items[group_id].is_canceled),
                            .little,
                        );
                        try self.writeScalarBytes(.{ .alloc_id = flag_alloc, .byte_offset = 0 }, 3, &init_buf);
                    }
                    flag_ptr = .{ .alloc_id = flag_alloc, .byte_offset = 0 };
                }
                const tok_snap = try self.allocSnapshotForType(ret_ty, true);
                try self.writePointerAt(tok_snap, self.options.target_layout.ptr_align_log2, flag_ptr);
                self.sealSnapshot(tok_snap);
                return .{ .sym_ptr = tok_snap };
            }
            const is_canc = group_id < self.task_groups.items.len and self.task_groups.items[group_id].is_canceled;
            return .{ .scalar_u64 = @intFromBool(is_canc) };
        }

        // [2] `handle.cancel()` (`ret_ty` is `Future[unit]`):
        if (self.pool.isFutureType(ret_ty)) {
            const handle_slot = self.call_stack.items[frame_idx].regs[args[0]];
            return self.makeFutureSnapshot(ret_ty, handle_slot.sym_ptr.byte_offset, .cancel_task, 0, .unit_ty);
        }

        // [3] `group.cancel_all()` (`ret_ty == .unit_ty`):
        const group_ref_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
        const group_handle = try self.readPointerAt(group_ref_ptr, self.options.target_layout.ptr_align_log2);
        const group_id = group_handle.byte_offset -| 1;
        try self.cancelAllTasksInGroup(group_id);
        return .{ .scalar_u64 = 0 };
    }

    /// Cancels all uncompleted sibling tasks in `group_id` in reverse registration (`LIFO`) order.
    fn cancelAllTasksInGroup(self: *MirVm, group_id: u32) VmEvalError!void {
        if (group_id >= self.task_groups.items.len) return;
        self.task_groups.items[group_id].is_canceled = true;
        const flag_alloc = self.task_groups.items[group_id].cancel_flag_alloc;
        if (flag_alloc != .none) {
            var one_buf: [8]u8 = @splat(0);
            std.mem.writeInt(u64, &one_buf, 1, .little);
            try self.writeScalarBytes(.{ .alloc_id = flag_alloc, .byte_offset = 0 }, 3, &one_buf);
        }
        var rev_idx = self.task_groups.items[group_id].task_ids.items.len;
        while (rev_idx > 0) {
            rev_idx -= 1;
            const task_id = self.task_groups.items[group_id].task_ids.items[rev_idx];
            if (self.active_polling_item == task_id + 1) continue;
            try self.cancelSpawnedTask(task_id);
        }
    }

    /// Cancels a single `VmTaskNode` (`state == 0` drops captured args; `state in 1..K` runs `cancel_bb`).
    fn cancelSpawnedTask(self: *MirVm, task_id: u32) VmEvalError!void {
        if (task_id >= self.task_nodes.items.len) return;
        if (self.task_nodes.items[task_id].is_completed or self.task_nodes.items[task_id].is_canceled) return;
        self.task_nodes.items[task_id].is_canceled = true;
        self.task_nodes.items[task_id].is_completed = true;

        const saved_ctx = self.captureContextSnapshot();
        const saved_polling = self.active_polling_item;
        self.restoreContextSnapshot(self.task_nodes.items[task_id].ctx_snapshot);
        self.active_polling_item = task_id + 1;
        defer {
            self.active_polling_item = saved_polling;
            self.restoreContextSnapshot(saved_ctx);
        }

        const fut_ptr = self.task_nodes.items[task_id].fut_ptr;
        const fut_ty = self.task_nodes.items[task_id].fut_ty;
        try self.cancelFutureAtPtr(fut_ptr, fut_ty);

        const waiter = self.task_nodes.items[task_id].join_waiter_item;
        if (waiter != std.math.maxInt(u32)) {
            self.task_nodes.items[task_id].join_waiter_item = std.math.maxInt(u32);
            if (waiter >= 1 and waiter - 1 < self.task_nodes.items.len) {
                self.task_nodes.items[waiter - 1].is_parked_on_join = false;
            }
            self.exec_ready_queue.append(self.allocator, waiter) catch return error.OutOfMemory;
        }
    }

    /// Cancels an unconsumed or suspended `Future[T]` at `fut_ptr` (`no-op` if already completed/empty).
    fn cancelFutureAtPtr(self: *MirVm, fut_ptr: SymbolicPtr, fut_ty: TypeId) VmEvalError!void {
        _ = fut_ty;
        if (fut_ptr.alloc_id.isNullOrNone() or fut_ptr.alloc_id.domain() != .vm_alloc) return;
        const alloc_idx = fut_ptr.alloc_id.payloadIndex();
        if (alloc_idx <= 1 or alloc_idx >= self.allocations.items.len) return;
        if (!self.allocations.items[alloc_idx].is_live) return;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        if (@as(u64, fut_ptr.byte_offset) + ptr_width * 2 > self.allocations.items[alloc_idx].bytes.len) return;

        const handle_id = try self.readUsizeAt(fut_ptr);
        const kind_raw = try self.readUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width));
        if (self.allocations.items[alloc_idx].is_mutable) {
            try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
        }
        if (kind_raw == @backingInt(VmFutureKind.coro_frame) and handle_id > 0) {
            try self.cancelCoroFrame(@intCast(handle_id - 1));
        } else if (kind_raw == @backingInt(VmFutureKind.timeout_fut) and handle_id > 0) {
            const t_idx: usize = @intCast(handle_id - 1);
            if (t_idx < self.timeout_states.items.len and !self.timeout_states.items[t_idx].is_done) {
                self.timeout_states.items[t_idx].is_done = true;
                const tok_val = self.timeout_states.items[t_idx].timer_token;
                if (tok_val >= 0) {
                    self.timeout_states.items[t_idx].timer_token = -1;
                    try self.cancelReactorTimerIfPresent(@intCast(tok_val));
                }
                const inner_ptr = self.timeout_states.items[t_idx].inner_fut_ptr;
                const inner_ty = self.timeout_states.items[t_idx].inner_fut_ty;
                try self.cancelFutureAtPtr(inner_ptr, inner_ty);
            }
        }
    }

    /// Extracts a single-pointer capability field (`CancelToken.flag_ptr`, `Reactor.vtable`, `ReactorCtx.state`) from `context`.
    fn extractContextPtrSlot(self: *MirVm, slot_idx: usize) SymbolicPtr {
        if (slot_idx >= self.context_slots_init.len or !self.context_slots_init[slot_idx]) return SymbolicPtr.NULL;
        const stored_repr = classifyValueRepr(
            self.pool,
            self.sym_table,
            self.context_slot_types[slot_idx],
            self.options.target_layout,
        );
        return switch (stored_repr) {
            .inline_ptr => self.context_slots[slot_idx].sym_ptr,
            .by_value_snapshot => self.readPointerAt(self.context_slots[slot_idx].sym_ptr, 0) catch SymbolicPtr.NULL,
            .inline_scalar => SymbolicPtr.NULL,
        };
    }

    /// Returns `true` when `context.cancel_token` (`slot 7`) points to a non-zero `u64` flag.
    fn isActiveCancelTokenCanceled(self: *MirVm) VmEvalError!bool {
        const flag_ptr = self.extractContextPtrSlot(7);
        if (flag_ptr.alloc_id.isNullOrNone()) return false;
        var flag_buf: [8]u8 = @splat(0);
        try self.readScalarBytes(flag_ptr, 0, &flag_buf);
        return std.mem.readInt(u64, &flag_buf, .little) != 0;
    }

    /// Queries monotonic nanoseconds from `context.reactor.vtable.monotonic_ns` or host OS clock (`oracle` mode).
    fn queryActiveMonotonicNs(self: *MirVm) VmEvalError!u64 {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const vtable_ptr = self.extractContextPtrSlot(8);
        if (!vtable_ptr.alloc_id.isNullOrNone()) {
            const cb_ptr = self.readPointerAt(vtable_ptr, 0) catch SymbolicPtr.NULL;
            if (cb_ptr.alloc_id.isFnAddr()) {
                const fn_idx = cb_ptr.alloc_id.payloadIndex();
                if (fn_idx < self.callables.items.len) {
                    if (self.callables.items[fn_idx].body) |cb_body| {
                        const rctx_ptr = self.extractContextPtrSlot(9);
                        const call_res = try self.invokeBodyInternal(
                            cb_body,
                            &[1]RegSlot{.{ .sym_ptr = rctx_ptr }},
                            &.{},
                            self.active_inst_span,
                        );
                        return call_res.scalar_u64;
                    }
                }
            }
        }
        _ = ptr_width;
        if (self.options.is_oracle_runtime_mode) {
            if (builtin.os.tag == .windows) {
                const win_qpc = struct {
                    extern "kernel32" fn QueryPerformanceCounter(lpPerformanceCount: *i64) callconv(.winapi) i32;
                    extern "kernel32" fn QueryPerformanceFrequency(lpFrequency: *i64) callconv(.winapi) i32;
                };
                var counter: i64 = 0;
                var freq: i64 = 0;
                _ = win_qpc.QueryPerformanceCounter(&counter);
                _ = win_qpc.QueryPerformanceFrequency(&freq);
                if (counter > 0 and freq > 0) {
                    const scaled: u128 = (@as(u128, @intCast(counter)) * 1_000_000_000) / @as(u128, @intCast(freq));
                    return @intCast(@min(scaled, std.math.maxInt(u64)));
                }
            } else if (builtin.os.tag != .wasi and builtin.os.tag != .freestanding) {
                var ts: std.c.timespec = undefined;
                if (std.c.clock_gettime(std.c.CLOCK.MONOTONIC, &ts) == 0) {
                    const secs: u64 = if (ts.sec > 0) @intCast(ts.sec) else 0;
                    const nsecs: u64 = if (ts.nsec > 0) @intCast(ts.nsec) else 0;
                    return secs *| 1_000_000_000 +| nsecs;
                }
            }
        }
        return self.steps_executed *| 1_000;
    }

    /// Submits a `SIM_OP_TIMER` (`kind = 5`) `IoSubmission` to `context.reactor.vtable.submit_io` if present.
    fn submitReactorTimerIfPresent(self: *MirVm, dur_ns: u64, slot_idx: u32) VmEvalError!i64 {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const vtable_ptr = self.extractContextPtrSlot(8);
        if (vtable_ptr.alloc_id.isNullOrNone()) return -1;
        const submit_slot_ptr = self.advanceSymbolicPtr(vtable_ptr, @as(u64, ptr_width) * 3) catch return -1;
        const cb_ptr = self.readPointerAt(submit_slot_ptr, 0) catch SymbolicPtr.NULL;
        if (!cb_ptr.alloc_id.isFnAddr()) return -1;
        const fn_idx = cb_ptr.alloc_id.payloadIndex();
        if (fn_idx >= self.callables.items.len) return -1;
        const cb_body = self.callables.items[fn_idx].body orelse return -1;

        const sub_bytes: u64 = if (ptr_width == 8) 32 else 28;
        const sub_alloc = try self.allocMemory(sub_bytes, 3, true, false, true, 0, self.active_inst_span);
        const sub_ptr = SymbolicPtr{ .alloc_id = sub_alloc, .byte_offset = 0 };
        var hdr_buf: [16]u8 = @splat(0);
        hdr_buf[0] = 5; // `SIM_OP_TIMER`
        std.mem.writeInt(i32, hdr_buf[4..8], -1, .little);
        std.mem.writeInt(u64, hdr_buf[8..16], dur_ns, .little);
        try self.writeScalarBytes(sub_ptr, 0, &hdr_buf);
        try self.writePointerAt(try self.advanceSymbolicPtr(sub_ptr, 16), 0, SymbolicPtr.NULL);
        var tail_buf: [8]u8 = @splat(0);
        std.mem.writeInt(u32, tail_buf[4..8], slot_idx, .little);
        try self.writeScalarBytes(try self.advanceSymbolicPtr(sub_ptr, 16 + ptr_width), 0, &tail_buf);

        const rctx_ptr = self.extractContextPtrSlot(9);
        const res = try self.invokeBodyInternal(
            cb_body,
            &[2]RegSlot{ .{ .sym_ptr = rctx_ptr }, .{ .sym_ptr = sub_ptr } },
            &.{},
            self.active_inst_span,
        );
        const signed_res: i64 = @bitCast(res.scalar_u64);
        return if (signed_res == std.math.minInt(i64)) -1 else signed_res;
    }

    /// Cancels an active `SIM_OP_TIMER` token via `context.reactor.vtable.cancel_io` if present.
    fn cancelReactorTimerIfPresent(self: *MirVm, token: u64) VmEvalError!void {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const vtable_ptr = self.extractContextPtrSlot(8);
        if (vtable_ptr.alloc_id.isNullOrNone()) return;
        const cancel_slot_ptr = self.advanceSymbolicPtr(vtable_ptr, @as(u64, ptr_width) * 4) catch return;
        const cb_ptr = self.readPointerAt(cancel_slot_ptr, 0) catch SymbolicPtr.NULL;
        if (!cb_ptr.alloc_id.isFnAddr()) return;
        const fn_idx = cb_ptr.alloc_id.payloadIndex();
        if (fn_idx >= self.callables.items.len) return;
        const cb_body = self.callables.items[fn_idx].body orelse return;
        const rctx_ptr = self.extractContextPtrSlot(9);
        if (cb_body.param_count >= 3) {
            const slot_u32: u32 = @truncate(token);
            const gen_u16: u16 = @truncate(token >> 32);
            _ = try self.invokeBodyInternal(
                cb_body,
                &[3]RegSlot{
                    .{ .sym_ptr = rctx_ptr },
                    .{ .scalar_u64 = slot_u32 },
                    .{ .scalar_u64 = gen_u16 },
                },
                &.{},
                self.active_inst_span,
            );
        } else {
            _ = try self.invokeBodyInternal(
                cb_body,
                &[2]RegSlot{ .{ .sym_ptr = rctx_ptr }, .{ .scalar_u64 = token } },
                &.{},
                self.active_inst_span,
            );
        }
    }

    /// Invokes `context.reactor.vtable.poll_or_park(rctx, cqes, 16, true)` when ready queue and inbox are empty.
    fn invokeReactorPollOrParkIfPresent(self: *MirVm) VmEvalError!bool {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const vtable_ptr = self.extractContextPtrSlot(8);
        if (vtable_ptr.alloc_id.isNullOrNone()) return false;
        const poll_slot_ptr = self.advanceSymbolicPtr(vtable_ptr, @as(u64, ptr_width) * 5) catch return false;
        const cb_ptr = self.readPointerAt(poll_slot_ptr, 0) catch SymbolicPtr.NULL;
        if (!cb_ptr.alloc_id.isFnAddr()) return false;
        const fn_idx = cb_ptr.alloc_id.payloadIndex();
        if (fn_idx >= self.callables.items.len) return false;
        const cb_body = self.callables.items[fn_idx].body orelse return false;

        const cqe_alloc = try self.allocMemory(16 * 24, 3, true, false, true, 0, self.active_inst_span);
        const cqe_ptr = SymbolicPtr{ .alloc_id = cqe_alloc, .byte_offset = 0 };
        var zero_cqes: [16 * 24]u8 = @splat(0);
        try self.writeScalarBytes(cqe_ptr, 0, &zero_cqes);
        const rctx_ptr = self.extractContextPtrSlot(9);
        const res = try self.invokeBodyInternal(
            cb_body,
            &[4]RegSlot{
                .{ .sym_ptr = rctx_ptr },
                .{ .sym_ptr = cqe_ptr },
                .{ .scalar_u64 = 16 },
                .{ .scalar_u64 = 1 },
            },
            &.{},
            self.active_inst_span,
        );
        return res.scalar_u64 > 0 or self.exec_waker_inbox.items.len > 0;
    }

    /// Evaluates `async_current_waker() -> Waker`.
    fn evalAsyncCurrentWaker(self: *MirVm, waker_ty: TypeId) VmEvalError!RegSlot {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        const snap = try self.allocSnapshotForType(waker_ty, true);
        if (self.active_polling_item != std.math.maxInt(u32)) {
            try self.writePointerAt(snap, ptr_align, .{
                .alloc_id = self.dangling_empty_alloc,
                .byte_offset = self.active_polling_item + 1,
            });
            try self.writePointerAt(try self.advanceSymbolicPtr(snap, ptr_width), ptr_align, .{
                .alloc_id = ComptimeAllocId.fromFnIndex(VM_BUILTIN_WAKER_FN_IDX),
                .byte_offset = 0,
            });
        } else {
            try self.writePointerAt(snap, ptr_align, SymbolicPtr.NULL);
            try self.writePointerAt(try self.advanceSymbolicPtr(snap, ptr_width), ptr_align, SymbolicPtr.NULL);
        }
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Evaluates `async_park_if_eq(word, expected) -> Future[unit]`.
    fn evalAsyncParkIfEq(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        fut_raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        const fut_ty = self.pool.unwrapUnderlyingType(fut_raw_ty);
        if (args.len < 2) return self.makeFutureSnapshot(fut_ty, 0, .empty, 0, .unit_ty);
        const caller_body = self.call_stack.items[frame_idx].body;
        const word_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
        const exp_bits = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[args[1]],
            caller_body.getInst(MirValueId.fromInt(args[1])).type_id,
        );
        const park_id: u32 = @intCast(self.park_states.items.len);
        self.park_states.append(self.allocator, .{
            .word_ptr = word_ptr,
            .expected_u32 = @truncate(@as(u128, @bitCast(exp_bits))),
        }) catch return error.OutOfMemory;
        return self.makeFutureSnapshot(fut_ty, park_id + 1, .park_if_eq, 0, .unit_ty);
    }

    /// Evaluates `async_with_timeout(dur_ns, fut) -> Future[T!TimeoutError]`.
    fn evalAsyncWithTimeout(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        fut_raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        const fut_ty = self.pool.unwrapUnderlyingType(fut_raw_ty);
        const res_ty = self.pool.unwrapUnderlyingType(self.pool.getFutureOutputType(fut_ty) orelse .unit_ty);
        if (args.len < 2) return self.makeFutureSnapshot(fut_ty, 0, .empty, 0, res_ty);
        const caller_body = self.call_stack.items[frame_idx].body;
        const dur_bits = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[args[0]],
            caller_body.getInst(MirValueId.fromInt(args[0])).type_id,
        );
        const dur_ns: u64 = @truncate(@as(u128, @bitCast(dur_bits)));
        const inner_fut_ty = self.pool.unwrapUnderlyingType(caller_body.getInst(MirValueId.fromInt(args[1])).type_id);
        const inner_out_ty = self.pool.unwrapUnderlyingType(
            self.pool.getFutureOutputType(inner_fut_ty) orelse .unit_ty,
        );
        const src_fut_ptr = self.call_stack.items[frame_idx].regs[args[1]].sym_ptr;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const inner_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            inner_fut_ty,
            self.options.target_layout,
        );
        const owned_fut_id = try self.allocMemory(
            @max(inner_lay.byte_size, @as(u64, ptr_width) * 4),
            @max(inner_lay.align_log2, self.options.target_layout.ptr_align_log2),
            true,
            false,
            true,
            0,
            self.active_inst_span,
        );
        const owned_fut_ptr = SymbolicPtr{ .alloc_id = owned_fut_id, .byte_offset = 0 };
        try self.copyMemoryRange(owned_fut_ptr, src_fut_ptr, inner_lay.byte_size, 0);
        if (src_fut_ptr.alloc_id.domain() == .vm_alloc) {
            const src_idx = src_fut_ptr.alloc_id.payloadIndex();
            if (src_idx > 1 and src_idx < self.allocations.items.len and self.allocations.items[src_idx].is_mutable) {
                try self.writeUsizeAt(try self.advanceSymbolicPtr(src_fut_ptr, ptr_width), 0);
            }
        }
        const timeout_id: u32 = @intCast(self.timeout_states.items.len);
        self.timeout_states.append(self.allocator, .{
            .inner_fut_ptr = owned_fut_ptr,
            .inner_fut_ty = inner_fut_ty,
            .inner_out_ty = inner_out_ty,
            .res_ty = res_ty,
            .dur_ns = dur_ns,
        }) catch return error.OutOfMemory;
        return self.makeFutureSnapshot(fut_ty, timeout_id + 1, .timeout_fut, 0, res_ty);
    }

    /// Constructs `.Ok(ok_slot)` or `.Err(err_code)` (`1` = `Elapsed`, `2` = `Canceled`) for `T!TimeoutError`.
    fn buildTimeoutResultSlot(
        self: *MirVm,
        res_ty: TypeId,
        ok_ty: TypeId,
        ok_slot: ?RegSlot,
        err_code: u8,
    ) VmEvalError!RegSlot {
        const unwrapped_res = self.pool.unwrapUnderlyingType(res_ty);
        const res_snap = try self.allocSnapshotForType(unwrapped_res, true);
        const sum_lay = type_system.computeSumMemoryLayout(
            self.pool,
            self.sym_table,
            unwrapped_res,
            self.options.target_layout,
        );
        const payload_ptr = try self.advanceSymbolicPtr(res_snap, sum_lay.payload_offset);
        if (ok_slot) |val_slot| {
            try self.writeSumDiscriminantAt(res_snap, unwrapped_res, 0);
            if (ok_ty != .unit_ty) {
                try self.storeTypedSlotToMemory(payload_ptr, ok_ty, val_slot);
            }
        } else {
            try self.writeSumDiscriminantAt(res_snap, unwrapped_res, 1);
            try self.writeScalarBytes(payload_ptr, 0, &[1]u8{err_code});
        }
        return self.loadTypedSlotFromMemory(res_snap, unwrapped_res);
    }

    /// Evaluates `TaskGroup.for_each_chunk_mut(group_ref, slice, chunk_size, closure)`.
    fn evalAsyncForEachChunk(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
        ret_raw_ty: TypeId,
    ) VmEvalError!RegSlot {
        const ret_ty = self.pool.unwrapUnderlyingType(ret_raw_ty);
        if (args.len < 4) return .{ .scalar_u64 = 0 };
        const caller_body = self.call_stack.items[frame_idx].body;
        const group_ref_ptr = self.call_stack.items[frame_idx].regs[args[0]].sym_ptr;
        const group_handle = try self.readPointerAt(group_ref_ptr, self.options.target_layout.ptr_align_log2);
        const group_id = group_handle.byte_offset -| 1;

        const slice_slot = self.call_stack.items[frame_idx].regs[args[1]];
        const slice_ref_ty = self.pool.unwrapUnderlyingType(caller_body.getInst(MirValueId.fromInt(args[1])).type_id);
        const slice_ref_node = self.pool.getNode(slice_ref_ty);
        const slice_inner_ty = if (slice_ref_node.tag == .mut_ref_ty or slice_ref_node.tag == .ref_ty)
            self.pool.unwrapUnderlyingType(TypeId.fromInt(slice_ref_node.lhs))
        else
            slice_ref_ty;
        const elem_ty = TypeId.fromInt(self.pool.getNode(slice_inner_ty).lhs);
        const elem_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            elem_ty,
            self.options.target_layout,
        );
        const fat = try self.readFatSliceParts(slice_slot.sym_ptr);
        const raw_chunk_sz = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[args[2]],
            caller_body.getInst(MirValueId.fromInt(args[2])).type_id,
        );
        const eff_chunk_sz: u64 = @max(@as(u64, @truncate(@as(u128, @bitCast(raw_chunk_sz)))), 1);

        const clos_slot = self.call_stack.items[frame_idx].regs[args[3]];
        const clos_ty = self.pool.unwrapUnderlyingType(caller_body.getInst(MirValueId.fromInt(args[3])).type_id);

        // Unpack target callable + optional captured closure environment:
        var callable_idx: ?u32 = null;
        var cap_args: std.ArrayListUnmanaged(RegSlot) = .empty;
        defer cap_args.deinit(self.allocator);
        if (clos_slot.sym_ptr.alloc_id.isFnAddr()) {
            callable_idx = clos_slot.sym_ptr.alloc_id.payloadIndex();
        } else if (self.pool.getNode(clos_ty).tag == .closure_ty) {
            const fn_ptr = try self.readPointerAt(
                try self.advanceSymbolicPtr(clos_slot.sym_ptr, self.options.target_layout.ptr_byte_size),
                self.options.target_layout.ptr_align_log2,
            );
            if (fn_ptr.alloc_id.isFnAddr()) {
                callable_idx = fn_ptr.alloc_id.payloadIndex();
                if (callable_idx.? < self.callables.items.len) {
                    if (self.callables.items[callable_idx.?].body) |closure_body| {
                        const capture_count = closure_body.param_count -| 2;
                        if (capture_count > 0) {
                            const cap_env_ptr = try self.readPointerAt(
                                clos_slot.sym_ptr,
                                self.options.target_layout.ptr_align_log2,
                            );
                            var cur_off: u64 = 0;
                            for (0..capture_count) |cap_i| {
                                const cap_ty = closure_body.locals.items[1 + cap_i].type_id;
                                const cap_lay = type_system.computeTypeLayoutWithPool(
                                    self.pool,
                                    self.sym_table,
                                    cap_ty,
                                    self.options.target_layout,
                                );
                                if (cap_lay.byte_size == 0) {
                                    cap_args.append(self.allocator, .{ .scalar_u64 = 0 }) catch return error.OutOfMemory;
                                    continue;
                                }
                                cur_off = std.mem.alignForward(u64, cur_off, @max(@as(u64, cap_lay.align_bytes), 1));
                                const cap_ptr = try self.advanceSymbolicPtr(cap_env_ptr, cur_off);
                                const cap_val = try self.loadTypedSlotFromMemory(cap_ptr, cap_ty);
                                cap_args.append(self.allocator, cap_val) catch return error.OutOfMemory;
                                cur_off += cap_lay.byte_size;
                            }
                        }
                    }
                }
            }
        }
        const cb_idx = callable_idx orelse return .{ .scalar_u64 = 0 };
        if (cb_idx >= self.callables.items.len) return .{ .scalar_u64 = 0 };
        const cb_body = self.callables.items[cb_idx].body orelse return .{ .scalar_u64 = 0 };

        var call_args: std.ArrayListUnmanaged(RegSlot) = .empty;
        defer call_args.deinit(self.allocator);
        var chunk_idx: u64 = 0;
        var offset_elems: u64 = 0;
        while (offset_elems < fat.elem_len) {
            if (group_id < self.task_groups.items.len and self.task_groups.items[group_id].is_canceled) {
                break;
            }
            const rem_elems = fat.elem_len - offset_elems;
            const this_len = @min(eff_chunk_sz, rem_elems);
            const byte_delta = offset_elems * elem_lay.byte_size;
            const sub_ptr = if (byte_delta == 0)
                fat.data_ptr
            else
                try self.advanceSymbolicPtr(fat.data_ptr, byte_delta);
            const sub_slice_slot = try self.makeFatSliceSlot(slice_ref_ty, sub_ptr, this_len);

            call_args.clearRetainingCapacity();
            call_args.appendSlice(self.allocator, cap_args.items) catch return error.OutOfMemory;
            call_args.append(self.allocator, .{ .scalar_u64 = chunk_idx }) catch return error.OutOfMemory;
            call_args.append(self.allocator, sub_slice_slot) catch return error.OutOfMemory;

            const chunk_res = try self.invokeBodyInternal(cb_body, call_args.items, &.{}, self.active_inst_span);
            if (self.pool.getNode(ret_ty).tag == .result_ty and try self.isResultSlotErr(chunk_res, ret_ty)) {
                try self.cancelAllTasksInGroup(group_id);
                return chunk_res;
            }
            offset_elems += this_len;
            chunk_idx += 1;
        }

        if (self.pool.getNode(ret_ty).tag == .result_ty) {
            const ok_snap = try self.allocSnapshotForType(ret_ty, true);
            try self.writeSumDiscriminantAt(ok_snap, ret_ty, 0);
            return self.loadTypedSlotFromMemory(ok_snap, ret_ty);
        }
        return .{ .scalar_u64 = 0 };
    }

    /// Cancels `coro_frames[coro_id]`: drops unpolled non-`Copy` args at `state == 0` or runs `cancel_bb`.
    fn cancelCoroFrame(self: *MirVm, coro_id: u32) VmEvalError!void {
        if (coro_id >= self.coro_frames.items.len) return;
        const cur_state = self.coro_frames.items[coro_id].state;
        if (cur_state == .completed or cur_state == .canceled or self.coro_frames.items[coro_id].is_released) return;
        self.coro_op_counter += 1;

        const body = self.coro_frames.items[coro_id].body;
        if (cur_state == .unpolled) {
            self.coro_frames.items[coro_id].state = .canceled;
            var rev_param: usize = body.param_count;
            while (rev_param > 0) {
                const param_decl = body.locals.items[rev_param];
                if (param_decl.mode() != .inout_mode and param_decl.mode() != .set_mode) {
                    const param_ptr = self.coro_frames.items[coro_id].local_ptrs[rev_param];
                    try self.dropPlaceInVm(param_ptr, param_decl.type_id);
                }
                rev_param -= 1;
            }
            self.releaseCoroFrame(coro_id);
            return;
        }

        const child_ptr = self.coro_frames.items[coro_id].active_child_fut_ptr;
        const child_ty = self.coro_frames.items[coro_id].active_child_fut_ty;
        const cancel_bb = self.coro_frames.items[coro_id].active_cancel_bb;
        self.coro_frames.items[coro_id].state = .canceled;

        try self.cancelFutureAtPtr(child_ptr, child_ty);
        if (!cancel_bb.isNone()) {
            const prev_canceling = self.is_active_coro_canceling;
            self.is_active_coro_canceling = true;
            defer self.is_active_coro_canceling = prev_canceling;
            _ = try self.runCoroBlocksFrom(coro_id, cancel_bb, true);
        }
        self.releaseCoroFrame(coro_id);
    }

    /// Evaluates `async_task_group_exit(group)`: cancels remaining tasks on error/cancel, else drains FIFO.
    fn evalAsyncTaskGroupExit(
        self: *MirVm,
        frame_idx: usize,
        args: []const u32,
    ) VmEvalError!void {
        if (args.len < 1) return;
        const group_slot = self.call_stack.items[frame_idx].regs[args[0]];
        const group_id = group_slot.sym_ptr.byte_offset -| 1;
        if (group_id >= self.task_groups.items.len) return;
        if (self.task_groups.items[group_id].is_exited) return;

        const body = self.call_stack.items[frame_idx].body;
        const cur_bb = self.call_stack.items[frame_idx].cur_bb;
        var is_err_or_cancel = self.is_active_coro_canceling or self.task_groups.items[group_id].is_canceled;
        if (!is_err_or_cancel and cur_bb.asInt() < body.blocks.items.len) {
            const bb_rec = body.blocks.items[cur_bb.asInt()];
            if (bb_rec.isCleanupPad()) {
                is_err_or_cancel = true;
            } else if (bb_rec.terminator.kind == .ret) {
                const ret_unwrapped = self.pool.unwrapUnderlyingType(body.ret_ty);
                if (!ret_unwrapped.isError() and self.pool.getNode(ret_unwrapped).tag == .result_ty) {
                    const ret_slot = if (bb_rec.terminator.cond_or_val != mir.NONE_U32)
                        self.call_stack.items[frame_idx].regs[bb_rec.terminator.cond_or_val]
                    else
                        try self.loadTypedSlotFromMemory(
                            self.call_stack.items[frame_idx].local_ptrs[0],
                            ret_unwrapped,
                        );
                    if (try self.isResultSlotErr(ret_slot, ret_unwrapped)) {
                        is_err_or_cancel = true;
                    }
                }
            }
        }

        if (is_err_or_cancel) {
            try self.cancelAllTasksInGroup(group_id);
            self.task_groups.items[group_id].is_exited = true;
            return;
        }

        // Normal nursery exit: drive any unjoined tasks in `group_id` round-robin to completion:
        while (true) {
            var has_pending = false;
            var has_progressed = false;
            const task_count = self.task_groups.items[group_id].task_ids.items.len;
            for (0..task_count) |idx| {
                const task_id = self.task_groups.items[group_id].task_ids.items[idx];
                if (!self.task_nodes.items[task_id].is_completed) {
                    has_pending = true;
                    if (!self.task_nodes.items[task_id].is_parked_on_join) {
                        has_progressed = true;
                        try self.stepSpawnedTaskOnce(task_id);
                        if (self.task_groups.items[group_id].is_canceled) {
                            try self.cancelAllTasksInGroup(group_id);
                            self.task_groups.items[group_id].is_exited = true;
                            return;
                        }
                    }
                }
            }
            if (!has_pending) break;
            if (!has_progressed) {
                var has_stepped_outer = false;
                for (0..self.task_nodes.items.len) |outer_i| {
                    if (self.active_polling_item == outer_i + 1) continue;
                    if (!self.task_nodes.items[outer_i].is_completed and
                        !self.task_nodes.items[outer_i].is_parked_on_join)
                    {
                        has_stepped_outer = true;
                        try self.stepSpawnedTaskOnce(@intCast(outer_i));
                        break;
                    }
                }
                if (!has_stepped_outer) {
                    if (self.exec_waker_inbox.items.len > 0 or try self.invokeReactorPollOrParkIfPresent()) {
                        for (self.exec_waker_inbox.items) |woken_item| {
                            if (woken_item >= 1 and woken_item - 1 < self.task_nodes.items.len) {
                                self.task_nodes.items[woken_item - 1].is_parked_on_join = false;
                            }
                            self.exec_ready_queue.append(self.allocator, woken_item) catch return error.OutOfMemory;
                        }
                        self.exec_waker_inbox.clearRetainingCapacity();
                        for (self.timeout_states.items) |*t_st| {
                            if (!t_st.is_done and t_st.has_started and t_st.waiter_item != std.math.maxInt(u32)) {
                                if (t_st.waiter_item >= 1 and t_st.waiter_item - 1 < self.task_nodes.items.len) {
                                    self.task_nodes.items[t_st.waiter_item - 1].is_parked_on_join = false;
                                }
                            }
                        }
                        continue;
                    }
                    // Native oracle fallback when a parked task carries an active `with_timeout`:
                    var has_active_timeout = false;
                    for (self.timeout_states.items) |*t_st| {
                        if (!t_st.is_done and t_st.has_started and t_st.waiter_item != std.math.maxInt(u32)) {
                            has_active_timeout = true;
                            if (t_st.waiter_item >= 1 and t_st.waiter_item - 1 < self.task_nodes.items.len) {
                                self.task_nodes.items[t_st.waiter_item - 1].is_parked_on_join = false;
                            }
                        }
                    }
                    if (has_active_timeout) continue;
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "deadlock detected at `TaskGroup` exit barrier with zero runnable tasks",
                        "`TaskGroup` deadlocked here",
                        null,
                    );
                }
            }
        }
        self.task_groups.items[group_id].is_exited = true;
    }

    /// Returns `true` when `res_slot` of `.result_ty` carries discriminant `1` (`.Err`).
    fn isResultSlotErr(self: *MirVm, res_slot: RegSlot, res_ty: TypeId) VmEvalError!bool {
        const unwrapped = self.pool.unwrapUnderlyingType(res_ty);
        if (unwrapped.isError() or self.pool.getNode(unwrapped).tag != .result_ty) return false;
        const repr = classifyValueRepr(self.pool, self.sym_table, unwrapped, self.options.target_layout);
        if (repr == .by_value_snapshot) {
            return (try self.readSumDiscriminantAt(res_slot.sym_ptr, unwrapped)) != 0;
        }
        const snap = try self.allocSnapshotForType(unwrapped, true);
        try self.storeTypedSlotToMemory(snap, unwrapped, res_slot);
        return (try self.readSumDiscriminantAt(snap, unwrapped)) != 0;
    }

    /// Drives `root_fut_ptr` and all spawned `TaskGroup` tasks in deterministic FIFO round-robin order.
    fn blockOnFutureInVm(
        self: *MirVm,
        root_fut_ptr: SymbolicPtr,
        root_fut_ty: TypeId,
        out_ty: TypeId,
    ) VmEvalError!RegSlot {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const fut_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            root_fut_ty,
            self.options.target_layout,
        );
        const owned_root_id = try self.allocMemory(
            @max(fut_lay.byte_size, @as(u64, ptr_width) * 4),
            @max(fut_lay.align_log2, self.options.target_layout.ptr_align_log2),
            true,
            false,
            true,
            0,
            self.active_inst_span,
        );
        const owned_root_ptr = SymbolicPtr{ .alloc_id = owned_root_id, .byte_offset = 0 };
        try self.copyMemoryRange(owned_root_ptr, root_fut_ptr, fut_lay.byte_size, 0);
        if (root_fut_ptr.alloc_id.domain() == .vm_alloc) {
            const src_idx = root_fut_ptr.alloc_id.payloadIndex();
            if (src_idx > 1 and src_idx < self.allocations.items.len and self.allocations.items[src_idx].is_mutable) {
                try self.writeUsizeAt(try self.advanceSymbolicPtr(root_fut_ptr, ptr_width), 0);
            }
        }

        const saved_queue_base = self.exec_ready_queue.items.len;
        defer self.exec_ready_queue.items.len = saved_queue_base;
        const saved_polling = self.active_polling_item;
        defer self.active_polling_item = saved_polling;

        const baseline_ctx = self.captureContextSnapshot();
        var root_ctx = baseline_ctx;
        var is_root_parked_on_join = false;

        self.exec_ready_queue.append(self.allocator, 0) catch return error.OutOfMemory;
        var queue_head: usize = saved_queue_base;

        while (true) {
            try self.tickStepBudget();
            if (queue_head >= self.exec_ready_queue.items.len) {
                if (self.exec_waker_inbox.items.len > 0) {
                    for (self.exec_waker_inbox.items) |woken_item| {
                        if (woken_item >= 1 and woken_item - 1 < self.task_nodes.items.len) {
                            self.task_nodes.items[woken_item - 1].is_parked_on_join = false;
                        }
                        self.exec_ready_queue.append(self.allocator, woken_item) catch return error.OutOfMemory;
                    }
                    self.exec_waker_inbox.clearRetainingCapacity();
                }
            }
            if (queue_head >= self.exec_ready_queue.items.len) {
                self.restoreContextSnapshot(root_ctx);
                const did_reactor_progress = try self.invokeReactorPollOrParkIfPresent();
                self.restoreContextSnapshot(baseline_ctx);
                if (self.exec_waker_inbox.items.len > 0) {
                    for (self.exec_waker_inbox.items) |woken_item| {
                        if (woken_item >= 1 and woken_item - 1 < self.task_nodes.items.len) {
                            self.task_nodes.items[woken_item - 1].is_parked_on_join = false;
                        }
                        self.exec_ready_queue.append(self.allocator, woken_item) catch return error.OutOfMemory;
                    }
                    self.exec_waker_inbox.clearRetainingCapacity();
                }
                if (did_reactor_progress or self.options.is_oracle_runtime_mode) {
                    for (self.timeout_states.items) |*t_st| {
                        if (!t_st.is_done and t_st.has_started and t_st.waiter_item != std.math.maxInt(u32)) {
                            if (t_st.waiter_item >= 1 and t_st.waiter_item - 1 < self.task_nodes.items.len) {
                                self.task_nodes.items[t_st.waiter_item - 1].is_parked_on_join = false;
                            }
                            self.exec_ready_queue.append(self.allocator, t_st.waiter_item) catch return error.OutOfMemory;
                        }
                    }
                }
            }
            if (queue_head >= self.exec_ready_queue.items.len) {
                return self.failWithTrap(
                    error.ArithmeticTrap,
                    .e0507_comptime_arithmetic_trap,
                    "deadlock detected in `block_on`: root `Future` is `Pending` with zero runnable tasks",
                    "`block_on` deadlocked here",
                    null,
                );
            }
            const item = self.exec_ready_queue.items[queue_head];
            queue_head += 1;

            if (item == 0) {
                self.restoreContextSnapshot(root_ctx);
                self.active_polling_item = 0;
                is_root_parked_on_join = false;
                const poll_res = try self.pollFutureAtPtr(owned_root_ptr, root_fut_ty, out_ty, &is_root_parked_on_join);
                root_ctx = self.captureContextSnapshot();
                self.restoreContextSnapshot(baseline_ctx);
                switch (poll_res) {
                    .ready => |final_slot| {
                        self.restoreContextSnapshot(root_ctx);
                        return final_slot;
                    },
                    .pending => {
                        if (!is_root_parked_on_join) {
                            self.exec_ready_queue.append(self.allocator, 0) catch return error.OutOfMemory;
                        }
                    },
                }
            } else {
                const task_id = item - 1;
                if (task_id < self.task_nodes.items.len and !self.task_nodes.items[task_id].is_completed) {
                    try self.stepSpawnedTaskOnce(task_id);
                    self.restoreContextSnapshot(baseline_ctx);
                }
            }
        }
    }

    /// Polls `task_nodes[task_id]` by one cooperative step, handling sibling `Err` cascade and join wakeups.
    fn stepSpawnedTaskOnce(self: *MirVm, task_id: u32) VmEvalError!void {
        if (task_id >= self.task_nodes.items.len or self.task_nodes.items[task_id].is_completed) return;

        const saved_ctx = self.captureContextSnapshot();
        const saved_polling = self.active_polling_item;
        self.restoreContextSnapshot(self.task_nodes.items[task_id].ctx_snapshot);
        self.active_polling_item = task_id + 1;
        self.task_nodes.items[task_id].is_parked_on_join = false;

        var is_parked = false;
        const fut_ptr = self.task_nodes.items[task_id].fut_ptr;
        const fut_ty = self.task_nodes.items[task_id].fut_ty;
        const out_ty = self.task_nodes.items[task_id].out_ty;
        const poll_res = try self.pollFutureAtPtr(fut_ptr, fut_ty, out_ty, &is_parked);

        self.task_nodes.items[task_id].ctx_snapshot = self.captureContextSnapshot();
        self.active_polling_item = saved_polling;
        self.restoreContextSnapshot(saved_ctx);

        switch (poll_res) {
            .pending => {
                self.task_nodes.items[task_id].is_parked_on_join = is_parked;
                if (!is_parked) {
                    self.exec_ready_queue.append(self.allocator, task_id + 1) catch return error.OutOfMemory;
                }
            },
            .ready => |res_slot| {
                self.task_nodes.items[task_id].result_slot = res_slot;
                self.task_nodes.items[task_id].is_completed = true;
                const grp_id = self.task_nodes.items[task_id].group_id;

                // Structured concurrency sibling failure cascade (`DR-08` §2.1):
                if (try self.isResultSlotErr(res_slot, out_ty)) {
                    try self.cancelAllTasksInGroup(grp_id);
                }

                const waiter = self.task_nodes.items[task_id].join_waiter_item;
                if (waiter != std.math.maxInt(u32)) {
                    self.task_nodes.items[task_id].join_waiter_item = std.math.maxInt(u32);
                    if (waiter >= 1 and waiter - 1 < self.task_nodes.items.len) {
                        self.task_nodes.items[waiter - 1].is_parked_on_join = false;
                    }
                    self.exec_ready_queue.append(self.allocator, waiter) catch return error.OutOfMemory;
                }
            },
        }
    }

    /// Polls any `Future[T]` snapshot (`coro_frame`, `yield_once`, `join_task`, `cancel_task`) by one step.
    fn pollFutureAtPtr(
        self: *MirVm,
        fut_ptr: SymbolicPtr,
        fut_ty: TypeId,
        out_ty: TypeId,
        is_parked_on_join_out: *bool,
    ) VmEvalError!VmPollOutcome {
        _ = fut_ty;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const handle_id = try self.readUsizeAt(fut_ptr);
        const raw_kind = try self.readUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width));
        const aux_ptr = try self.advanceSymbolicPtr(fut_ptr, ptr_width * 2);
        const aux_val = try self.readUsizeAt(aux_ptr);

        if (raw_kind == @backingInt(VmFutureKind.yield_once)) {
            if (aux_val == 0) {
                try self.writeUsizeAt(aux_ptr, 1);
                return .pending;
            }
            try self.writeUsizeAt(aux_ptr, 0xFFFF_FFFE);
            try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
            return .{ .ready = .{ .scalar_u64 = 0 } };
        }

        if (raw_kind == @backingInt(VmFutureKind.join_task)) {
            if (handle_id == 0 or handle_id - 1 >= self.task_nodes.items.len) {
                const unwrapped_out = self.pool.unwrapUnderlyingType(out_ty);
                if (!unwrapped_out.isError() and
                    classifyValueRepr(self.pool, self.sym_table, unwrapped_out, self.options.target_layout) ==
                        .by_value_snapshot)
                {
                    const zero_snap = try self.allocSnapshotForType(unwrapped_out, true);
                    if (!self.pool.isFutureType(unwrapped_out)) self.sealSnapshot(zero_snap);
                    return .{ .ready = .{ .sym_ptr = zero_snap } };
                }
                return .{ .ready = .{ .scalar_u64 = 0 } };
            }
            const task_id: u32 = @intCast(handle_id - 1);
            if (self.task_nodes.items[task_id].is_completed) {
                try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
                var res_slot = self.task_nodes.items[task_id].result_slot;
                const unwrapped_out = self.pool.unwrapUnderlyingType(out_ty);
                if (!unwrapped_out.isError() and
                    self.task_nodes.items[task_id].is_canceled and
                    res_slot.scalar_u64 == 0 and
                    classifyValueRepr(self.pool, self.sym_table, unwrapped_out, self.options.target_layout) ==
                        .by_value_snapshot)
                {
                    const zero_snap = try self.allocSnapshotForType(unwrapped_out, true);
                    if (!self.pool.isFutureType(unwrapped_out)) self.sealSnapshot(zero_snap);
                    res_slot = .{ .sym_ptr = zero_snap };
                }
                return .{ .ready = res_slot };
            }
            self.task_nodes.items[task_id].join_waiter_item = self.active_polling_item;
            is_parked_on_join_out.* = true;
            return .pending;
        }

        if (raw_kind == @backingInt(VmFutureKind.cancel_task)) {
            if (handle_id > 0 and handle_id - 1 < self.task_nodes.items.len) {
                try self.cancelSpawnedTask(@intCast(handle_id - 1));
            }
            try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
            return .{ .ready = .{ .scalar_u64 = 0 } };
        }

        if (raw_kind == @backingInt(VmFutureKind.park_if_eq) and handle_id > 0) {
            const p_idx: usize = @intCast(handle_id - 1);
            if (p_idx < self.park_states.items.len and !self.park_states.items[p_idx].has_polled_once) {
                self.park_states.items[p_idx].has_polled_once = true;
                var word_buf: [4]u8 = @splat(0);
                try self.readScalarBytes(self.park_states.items[p_idx].word_ptr, 0, &word_buf);
                const cur_u32 = std.mem.readInt(u32, &word_buf, .little);
                if (cur_u32 == self.park_states.items[p_idx].expected_u32) {
                    is_parked_on_join_out.* = true;
                    return .pending;
                }
            }
            try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
            return .{ .ready = .{ .scalar_u64 = 0 } };
        }

        if (raw_kind == @backingInt(VmFutureKind.timeout_fut) and handle_id > 0) {
            const t_idx: usize = @intCast(handle_id - 1);
            if (t_idx >= self.timeout_states.items.len or self.timeout_states.items[t_idx].is_done) {
                return .{ .ready = .{ .scalar_u64 = 0 } };
            }
            const inner_ptr = self.timeout_states.items[t_idx].inner_fut_ptr;
            const inner_ty = self.timeout_states.items[t_idx].inner_fut_ty;
            const inner_out_ty = self.timeout_states.items[t_idx].inner_out_ty;
            const res_ty = self.timeout_states.items[t_idx].res_ty;

            // [1] Check cooperative `context.cancel_token` first:
            if (try self.isActiveCancelTokenCanceled()) {
                self.timeout_states.items[t_idx].is_done = true;
                const tok_val = self.timeout_states.items[t_idx].timer_token;
                if (tok_val >= 0) {
                    self.timeout_states.items[t_idx].timer_token = -1;
                    try self.cancelReactorTimerIfPresent(@intCast(tok_val));
                }
                try self.cancelFutureAtPtr(inner_ptr, inner_ty);
                try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
                return .{ .ready = try self.buildTimeoutResultSlot(res_ty, inner_out_ty, null, 2) };
            }

            // [2] Poll inner `Future[T]` once before checking deadline:
            var inner_parked = false;
            const inner_res = try self.pollFutureAtPtr(inner_ptr, inner_ty, inner_out_ty, &inner_parked);
            switch (inner_res) {
                .ready => |ok_slot| {
                    self.timeout_states.items[t_idx].is_done = true;
                    const tok_val = self.timeout_states.items[t_idx].timer_token;
                    if (tok_val >= 0) {
                        self.timeout_states.items[t_idx].timer_token = -1;
                        try self.cancelReactorTimerIfPresent(@intCast(tok_val));
                    }
                    try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
                    return .{ .ready = try self.buildTimeoutResultSlot(res_ty, inner_out_ty, ok_slot, 0) };
                },
                .pending => {},
            }

            // [3] Arm or evaluate monotonic deadline (`dur_ns == 0` expires after first pending poll):
            const now_ns = try self.queryActiveMonotonicNs();
            if (!self.timeout_states.items[t_idx].has_started) {
                const dur_ns = self.timeout_states.items[t_idx].dur_ns;
                self.timeout_states.items[t_idx].has_started = true;
                self.timeout_states.items[t_idx].deadline_ns = now_ns +| dur_ns;
                if (dur_ns == 0) {
                    self.timeout_states.items[t_idx].is_done = true;
                    try self.cancelFutureAtPtr(inner_ptr, inner_ty);
                    try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
                    return .{ .ready = try self.buildTimeoutResultSlot(res_ty, inner_out_ty, null, 1) };
                }
                const submitted_tok = try self.submitReactorTimerIfPresent(dur_ns, self.active_polling_item +| 1);
                self.timeout_states.items[t_idx].timer_token = submitted_tok;
            } else if (now_ns >= self.timeout_states.items[t_idx].deadline_ns) {
                self.timeout_states.items[t_idx].is_done = true;
                const tok_val = self.timeout_states.items[t_idx].timer_token;
                if (tok_val >= 0) {
                    self.timeout_states.items[t_idx].timer_token = -1;
                    try self.cancelReactorTimerIfPresent(@intCast(tok_val));
                }
                try self.cancelFutureAtPtr(inner_ptr, inner_ty);
                try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
                return .{ .ready = try self.buildTimeoutResultSlot(res_ty, inner_out_ty, null, 1) };
            }

            self.timeout_states.items[t_idx].waiter_item = self.active_polling_item;
            is_parked_on_join_out.* = inner_parked;
            return .pending;
        }

        if (raw_kind == @backingInt(VmFutureKind.coro_frame) and handle_id > 0) {
            const coro_id: u32 = @intCast(handle_id - 1);
            const coro_res = try self.pollCoroFrame(coro_id, is_parked_on_join_out);
            if (coro_res == .ready) {
                try self.writeUsizeAt(try self.advanceSymbolicPtr(fut_ptr, ptr_width), 0);
            }
            return coro_res;
        }

        return .{ .ready = .{ .scalar_u64 = 0 } };
    }

    /// Advances `coro_frames[coro_id]` from `.unpolled` (`^bb0`) or its suspended child `.await` point.
    fn pollCoroFrame(
        self: *MirVm,
        coro_id: u32,
        is_parked_on_join_out: *bool,
    ) VmEvalError!VmPollOutcome {
        if (coro_id >= self.coro_frames.items.len) return .{ .ready = .{ .scalar_u64 = 0 } };
        const cur_state = self.coro_frames.items[coro_id].state;
        if (cur_state == .completed or cur_state == .canceled) return .{ .ready = .{ .scalar_u64 = 0 } };
        self.coro_op_counter += 1;

        var entry_bb = MirBlockId.fromInt(0);
        if (cur_state.isSuspended()) {
            const child_ptr = self.coro_frames.items[coro_id].active_child_fut_ptr;
            const child_ty = self.coro_frames.items[coro_id].active_child_fut_ty;
            const ready_ty = self.coro_frames.items[coro_id].active_ready_ty;
            const child_res = try self.pollFutureAtPtr(child_ptr, child_ty, ready_ty, is_parked_on_join_out);
            switch (child_res) {
                .pending => return .pending,
                .ready => |ready_slot| {
                    const resume_bb = self.coro_frames.items[coro_id].active_resume_bb;
                    const dst_params = self.coro_frames.items[coro_id].body.getBlockParams(resume_bb);
                    if (dst_params.len >= 1) {
                        self.coro_frames.items[coro_id].regs[dst_params[0].asInt()] = ready_slot;
                    }
                    entry_bb = resume_bb;
                },
            }
        }

        const run_res = try self.runCoroBlocksFrom(coro_id, entry_bb, false);
        switch (run_res) {
            .ready => |ret_slot| {
                self.coro_frames.items[coro_id].state = .completed;
                self.releaseCoroFrame(coro_id);
                return .{ .ready = ret_slot };
            },
            .pending => {
                // Immediately poll the newly stored child future once so synchronous children don't stall:
                return self.pollCoroFrame(coro_id, is_parked_on_join_out);
            },
        }
    }

    /// Executes `coro_frames[coro_id]` starting at `start_bb` until `.coro_suspend` (`.pending`) or `.ret` (`.ready`).
    fn runCoroBlocksFrom(
        self: *MirVm,
        coro_id: u32,
        start_bb: MirBlockId,
        is_canceling: bool,
    ) VmEvalError!VmPollOutcome {
        const body = self.coro_frames.items[coro_id].body;
        if (body.blocks.items.len == 0) return .{ .ready = .{ .scalar_u64 = 0 } };

        self.call_stack.append(self.allocator, .{
            .body = body,
            .regs = self.coro_frames.items[coro_id].regs,
            .local_ptrs = self.coro_frames.items[coro_id].local_ptrs,
            .owned_stack_allocs = &.{},
            .cur_bb = start_bb,
            .call_site_span = self.active_inst_span,
        }) catch return error.OutOfMemory;
        defer {
            var popped = self.call_stack.pop().?;
            for (popped.extra_stack_allocs.items) |extra_aid| {
                self.coro_frames.items[coro_id].extra_allocs.append(self.allocator, extra_aid) catch {};
            }
            popped.extra_stack_allocs.deinit(self.allocator);
        }

        var cur_bb = start_bb;

        while (true) {
            const frame_idx = self.call_stack.items.len - 1;
            self.call_stack.items[frame_idx].cur_bb = cur_bb;
            const bb_rec = body.blocks.items[cur_bb.asInt()];

            for (body.getBlockInsts(cur_bb)) |inst_val| {
                try self.tickStepBudget();
                if (inst_val.asInt() < body.origin_tokens.items.len) {
                    const tok = body.origin_tokens.items[inst_val.asInt()];
                    if (!tok.isNone()) {
                        self.active_inst_span = self.resolveTokenSpan(body.file_id, tok);
                    }
                }
                const inst_rec = body.getInst(inst_val);
                if (inst_rec.flags.is_abort_on_panic) self.abort_on_panic_depth += 1;
                defer if (inst_rec.flags.is_abort_on_panic) {
                    self.abort_on_panic_depth -= 1;
                };
                const res_slot = try self.evalInst(frame_idx, inst_val);
                self.call_stack.items[frame_idx].regs[inst_val.asInt()] = res_slot;
            }

            try self.tickStepBudget();
            const term = bb_rec.terminator;
            switch (term.kind) {
                .unreachable_term => {
                    return self.failWithTrap(
                        error.ArithmeticTrap,
                        .e0507_comptime_arithmetic_trap,
                        "reached statically `unreachable` control-flow point in `async` coroutine",
                        "`unreachable` executed here",
                        null,
                    );
                },
                .trap => {
                    const is_abort_trap = (term.aux_u8 & mir.TRAP_ABORT_ON_PANIC_FLAG) != 0;
                    if (is_abort_trap) self.abort_on_panic_depth += 1;
                    defer if (is_abort_trap) {
                        self.abort_on_panic_depth -= 1;
                    };
                    const reason: MirTrapReason = @fromBackingInt(@intCast(@as(u2, @truncate(term.aux_u8))));
                    return switch (reason) {
                        .assertion_failed => if (self.abort_on_panic_depth > 0) blk: {
                            self.has_aborted_vacated_panic = true;
                            break :blk error.AbortedVacatedPanic;
                        } else error.CompileAssertionFailed,
                        .bounds_check => self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "bounds check failed in `async` coroutine",
                            "out-of-bounds access here",
                            null,
                        ),
                        .arithmetic_overflow => self.failWithTrap(
                            error.IntegerOverflow,
                            .e0502_integer_constant_overflow,
                            "integer overflow trapped in `async` coroutine",
                            "arithmetic trap here",
                            null,
                        ),
                        .unreachable_reached => self.failWithTrap(
                            error.ArithmeticTrap,
                            .e0507_comptime_arithmetic_trap,
                            "trap instruction executed in `async` coroutine",
                            "trap reached here",
                            null,
                        ),
                    };
                },
                .ret => {
                    if (is_canceling) return .{ .ready = .{ .scalar_u64 = 0 } };
                    if (term.cond_or_val != mir.NONE_U32) {
                        return .{ .ready = self.call_stack.items[frame_idx].regs[term.cond_or_val] };
                    }
                    return .{
                        .ready = try self.loadTypedSlotFromMemory(
                            self.call_stack.items[frame_idx].local_ptrs[0],
                            body.ret_ty,
                        ),
                    };
                },
                .br => {
                    const edge = body.extra_edges.items[term.edge_start];
                    try self.transferEdgeArgs(frame_idx, edge);
                    cur_bb = edge.target_bb;
                },
                .cond_br => {
                    const cond_slot = self.call_stack.items[frame_idx].regs[term.cond_or_val];
                    const edge_offset: u32 = if ((cond_slot.scalar_u64 & 1) != 0) 0 else 1;
                    const edge = body.extra_edges.items[term.edge_start + edge_offset];
                    try self.transferEdgeArgs(frame_idx, edge);
                    cur_bb = edge.target_bb;
                },
                .switch_int => {
                    const discr_val = MirValueId.fromInt(term.cond_or_val);
                    const discr_ty = body.getInst(discr_val).type_id;
                    const discr_slot = self.call_stack.items[frame_idx].regs[term.cond_or_val];
                    const raw_bits = try self.readIntBitsFromSlot(discr_slot, discr_ty);
                    const int_info = resolveIntInfo(self.pool, discr_ty, self.options.target_layout);
                    const discr_i128: i128 = if (int_info != null and int_info.?.is_signed)
                        signExtendToI128(raw_bits, int_info.?.bits)
                    else
                        @bitCast(raw_bits);

                    var chosen_edge_idx: u32 = term.edge_start + term.edge_len - 1;
                    var case_i: u32 = 0;
                    while (case_i + 1 < term.edge_len) : (case_i += 1) {
                        const cand_edge = body.extra_edges.items[term.edge_start + case_i];
                        if (cand_edge.case_tag_idx < body.switch_values.items.len and
                            body.switch_values.items[cand_edge.case_tag_idx] == discr_i128)
                        {
                            chosen_edge_idx = term.edge_start + case_i;
                            break;
                        }
                    }
                    const chosen_edge = body.extra_edges.items[chosen_edge_idx];
                    try self.transferEdgeArgs(frame_idx, chosen_edge);
                    cur_bb = chosen_edge.target_bb;
                },
                .call => {
                    const call_site = body.calls.items[term.cond_or_val];
                    if (!call_site.origin_token.isNone()) {
                        self.active_inst_span = self.resolveTokenSpan(body.file_id, call_site.origin_token);
                    }
                    const call_span = self.active_inst_span;
                    if (call_site.is_abort_on_panic) self.abort_on_panic_depth += 1;
                    defer if (call_site.is_abort_on_panic) {
                        self.abort_on_panic_depth -= 1;
                    };
                    const ret_slot = try self.evalCallSite(frame_idx, call_site, call_span);
                    const normal_edge = body.extra_edges.items[term.edge_start];
                    const dst_params = body.getBlockParams(normal_edge.target_bb);
                    if (dst_params.len >= 1) {
                        self.call_stack.items[frame_idx].regs[dst_params[0].asInt()] = ret_slot;
                    }
                    cur_bb = normal_edge.target_bb;
                },
                .coro_suspend => {
                    const fut_vid = MirValueId.fromInt(term.cond_or_val);
                    const fut_ty = self.pool.unwrapUnderlyingType(body.getInst(fut_vid).type_id);
                    const src_fut_ptr = self.call_stack.items[frame_idx].regs[term.cond_or_val].sym_ptr;
                    const resume_bb = body.extra_edges.items[term.edge_start].target_bb;
                    const cancel_bb = body.extra_edges.items[term.edge_start + 1].target_bb;
                    const ready_ty = if (self.pool.isFutureType(fut_ty))
                        self.pool.unwrapUnderlyingType(self.pool.getFutureOutputType(fut_ty) orelse .unit_ty)
                    else
                        TypeId.unit_ty;

                    const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
                    const fut_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        fut_ty,
                        self.options.target_layout,
                    );
                    const child_id = try self.allocMemory(
                        @max(fut_lay.byte_size, @as(u64, ptr_width) * 4),
                        @max(fut_lay.align_log2, self.options.target_layout.ptr_align_log2),
                        true,
                        false,
                        true,
                        0,
                        self.active_inst_span,
                    );
                    const child_ptr = SymbolicPtr{ .alloc_id = child_id, .byte_offset = 0 };
                    try self.copyMemoryRange(child_ptr, src_fut_ptr, fut_lay.byte_size, 0);
                    if (src_fut_ptr.alloc_id.domain() == .vm_alloc) {
                        const src_idx = src_fut_ptr.alloc_id.payloadIndex();
                        if (src_idx > 1 and src_idx < self.allocations.items.len and
                            self.allocations.items[src_idx].is_mutable)
                        {
                            try self.writeUsizeAt(try self.advanceSymbolicPtr(src_fut_ptr, ptr_width), 0);
                        }
                    }

                    self.coro_frames.items[coro_id].active_child_fut_ptr = child_ptr;
                    self.coro_frames.items[coro_id].active_child_fut_ty = fut_ty;
                    self.coro_frames.items[coro_id].active_ready_ty = ready_ty;
                    self.coro_frames.items[coro_id].active_resume_bb = resume_bb;
                    self.coro_frames.items[coro_id].active_cancel_bb = cancel_bb;
                    self.coro_frames.items[coro_id].state = mir_async.CoroStateTag.fromSuspendIndex(cur_bb.asInt());
                    return .pending;
                },
            }
        }
    }

    /// Validates that an atomic `MemoryOrder` operand is in `0..5` (`DR-22`).
    fn validateAtomicOrderOperand(
        self: *MirVm,
        frame_idx: usize,
        order_raw_vid: u32,
    ) VmEvalError!void {
        const body = self.call_stack.items[frame_idx].body;
        const order_ty = body.getInst(MirValueId.fromInt(order_raw_vid)).type_id;
        const order_bits = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[order_raw_vid],
            order_ty,
        );
        if (!isValidMemoryOrderCode(order_bits)) {
            return self.failWithTrap(
                error.ForbiddenOperation,
                .e0503_forbidden_comptime_operation,
                "invalid atomic `MemoryOrder` discriminant during `comptime` evaluation",
                "invalid `MemoryOrder` here",
                null,
            );
        }
    }

    /// Stores an atomic value to `place_ptr`, allowing interior mutability on live stack/heap `.vm_alloc` slots.
    fn storeAtomicTypedSlotToMemory(
        self: *MirVm,
        place_ptr: SymbolicPtr,
        raw_ty: TypeId,
        slot: RegSlot,
    ) VmEvalError!void {
        if (place_ptr.alloc_id.domain() == .vm_alloc) {
            const alloc_idx = place_ptr.alloc_id.payloadIndex();
            if (alloc_idx > 0 and alloc_idx < self.allocations.items.len) {
                const rec = &self.allocations.items[alloc_idx];
                if (rec.is_live and (rec.is_stack_frame or rec.is_heap_alloc) and !rec.is_mutable) {
                    rec.is_mutable = true;
                    defer self.allocations.items[alloc_idx].is_mutable = false;
                    return self.storeTypedSlotToMemory(place_ptr, raw_ty, slot);
                }
            }
        }
        return self.storeTypedSlotToMemory(place_ptr, raw_ty, slot);
    }

    /// Materializes `AggregateKind.fmt_args_make` (`SE-12`), promoting static 0-hole pieces to `.rodata`.
    fn evalFmtArgsMake(
        self: *MirVm,
        frame_idx: usize,
        agg_ty: TypeId,
        inst: mir.MirInst,
    ) VmEvalError!RegSlot {
        const body = self.call_stack.items[frame_idx].body;
        const words = body.extra_args.items[inst.operands.lhs .. inst.operands.lhs + inst.operands.rhs];
        if (words.len == 0) {
            const empty_snap = try self.allocSnapshotForType(agg_ty, true);
            self.sealSnapshot(empty_snap);
            return .{ .sym_ptr = empty_snap };
        }

        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        const str_stride: u32 = ptr_width * 2;
        const arg_stride: u32 = ptr_width * 2 + 8;

        const piece_count_u128 = try self.readIntBitsFromSlot(
            self.call_stack.items[frame_idx].regs[words[0]],
            .usize_ty,
        );
        const piece_count: usize = @intCast(piece_count_u128);
        const hole_count: usize = if (words.len > 1 + piece_count)
            (words.len - 1 - piece_count) / 3
        else
            0;

        var can_promote_static_pieces = (hole_count == 0);
        if (can_promote_static_pieces) {
            for (0..piece_count) |piece_i| {
                const piece_slot = self.call_stack.items[frame_idx].regs[words[1 + piece_i]];
                const fat = try self.readFatSliceParts(piece_slot.sym_ptr);
                if (fat.elem_len == 0) continue;
                const dom = fat.data_ptr.alloc_id.domain();
                if (dom != .string_lit and dom != .rodata_blob) {
                    can_promote_static_pieces = false;
                    break;
                }
            }
        }

        const snap = try self.allocSnapshotForType(agg_ty, true);
        if (can_promote_static_pieces) {
            const total_pieces_bytes: usize = @max(piece_count * @as(usize, str_stride), 1);
            const pieces_raw = self.allocator.alloc(u8, total_pieces_bytes) catch return error.OutOfMemory;
            defer self.allocator.free(pieces_raw);
            @memset(pieces_raw, 0);

            var relocs: std.ArrayListUnmanaged(RodataReloc) = .empty;
            defer relocs.deinit(self.allocator);
            const empty_rodata_aid = self.rodata_pool.internBlob(&[1]u8{0}, &.{}, 0) catch
                return error.OutOfMemory;

            for (0..piece_count) |piece_i| {
                const piece_slot = self.call_stack.items[frame_idx].regs[words[1 + piece_i]];
                const piece_bytes = try self.readStrSlotBytes(piece_slot);
                defer self.allocator.free(piece_bytes);
                const str_aid = if (piece_bytes.len == 0)
                    empty_rodata_aid
                else
                    (self.rodata_pool.internNullTerminated(piece_bytes) catch return error.OutOfMemory);
                const piece_off: usize = piece_i * @as(usize, str_stride);
                if (ptr_width == 8) {
                    std.mem.writeInt(u64, pieces_raw[piece_off + 8 ..][0..8], piece_bytes.len, .little);
                } else {
                    std.mem.writeInt(
                        u32,
                        pieces_raw[piece_off + 4 ..][0..4],
                        @truncate(piece_bytes.len),
                        .little,
                    );
                }
                relocs.append(self.allocator, .{
                    .byte_offset = @intCast(piece_off),
                    .target_alloc = str_aid,
                }) catch return error.OutOfMemory;
            }

            const pieces_aid = self.rodata_pool.internBlob(pieces_raw, relocs.items, ptr_align) catch
                return error.OutOfMemory;
            try self.writePointerAt(snap, ptr_align, .{ .alloc_id = pieces_aid, .byte_offset = 0 });
            try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width), piece_count);
            try self.writePointerAt(
                try self.advanceSymbolicPtr(snap, ptr_width * 2),
                ptr_align,
                .{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 },
            );
            try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width * 3), 0);
            self.sealSnapshot(snap);
            return .{ .sym_ptr = snap };
        }

        const pieces_alloc_id = try self.allocMemory(
            @max(@as(u64, piece_count) * str_stride, 1),
            ptr_align,
            true,
            true,
            true,
            0,
            self.active_inst_span,
        );
        self.call_stack.items[frame_idx].extra_stack_allocs.append(self.allocator, pieces_alloc_id) catch
            return error.OutOfMemory;
        const pieces_base = SymbolicPtr{ .alloc_id = pieces_alloc_id, .byte_offset = 0 };
        for (0..piece_count) |piece_i| {
            try self.storeTypedSlotToMemory(
                try self.advanceSymbolicPtr(pieces_base, @as(u64, piece_i) * str_stride),
                .str_ty,
                self.call_stack.items[frame_idx].regs[words[1 + piece_i]],
            );
        }
        self.sealSnapshot(pieces_base);

        var args_base = SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 };
        if (hole_count > 0) {
            const args_alloc_id = try self.allocMemory(
                @as(u64, hole_count) * arg_stride,
                ptr_align,
                true,
                true,
                true,
                0,
                self.active_inst_span,
            );
            self.call_stack.items[frame_idx].extra_stack_allocs.append(self.allocator, args_alloc_id) catch
                return error.OutOfMemory;
            args_base = .{ .alloc_id = args_alloc_id, .byte_offset = 0 };
            for (0..hole_count) |hole_j| {
                const base_word = 1 + piece_count + hole_j * 3;
                const hole_ref_vid = words[base_word];
                const spec_lo_vid = words[base_word + 1];
                const spec_hi_vid = words[base_word + 2];
                const hole_ref_ty = self.pool.unwrapUnderlyingType(
                    body.getInst(MirValueId.fromInt(hole_ref_vid)).type_id,
                );
                const hole_ref_node = self.pool.getNode(hole_ref_ty);
                const hole_val_ty = if ((hole_ref_node.tag == .ref_ty or
                    hole_ref_node.tag == .mut_ref_ty or
                    hole_ref_node.tag == .raw_ptr_ty) and !self.pool.isSliceRefType(hole_ref_ty))
                    self.pool.unwrapUnderlyingType(TypeId.fromInt(hole_ref_node.lhs))
                else
                    hole_ref_ty;

                const arg_entry_ptr = try self.advanceSymbolicPtr(args_base, @as(u64, hole_j) * arg_stride);
                try self.writePointerAt(
                    arg_entry_ptr,
                    ptr_align,
                    self.call_stack.items[frame_idx].regs[hole_ref_vid].sym_ptr,
                );
                try self.writeUsizeAt(
                    try self.advanceSymbolicPtr(arg_entry_ptr, ptr_width),
                    hole_val_ty.toU32(),
                );
                var spec_bytes: [8]u8 = undefined;
                const spec_lo: u32 = @truncate(self.call_stack.items[frame_idx].regs[spec_lo_vid].scalar_u64);
                const spec_hi: u32 = @truncate(self.call_stack.items[frame_idx].regs[spec_hi_vid].scalar_u64);
                std.mem.writeInt(u32, spec_bytes[0..4], spec_lo, .little);
                std.mem.writeInt(u32, spec_bytes[4..8], spec_hi, .little);
                try self.writeScalarBytes(
                    try self.advanceSymbolicPtr(arg_entry_ptr, ptr_width * 2),
                    2,
                    &spec_bytes,
                );
            }
            self.sealSnapshot(args_base);
        }

        try self.writePointerAt(snap, ptr_align, pieces_base);
        try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width), piece_count);
        try self.writePointerAt(try self.advanceSymbolicPtr(snap, ptr_width * 2), ptr_align, args_base);
        try self.writeUsizeAt(try self.advanceSymbolicPtr(snap, ptr_width * 3), hole_count);
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Writes a target-sized `usize` (`8B` or `4B` little-endian) to `dst_ptr`.
    fn writeUsizeAt(self: *MirVm, dst_ptr: SymbolicPtr, val: u64) VmEvalError!void {
        if (self.options.target_layout.ptr_byte_size == 8) {
            var buf8: [8]u8 = undefined;
            std.mem.writeInt(u64, &buf8, val, .little);
            try self.writeScalarBytes(dst_ptr, 3, &buf8);
        } else {
            var buf4: [4]u8 = undefined;
            std.mem.writeInt(u32, &buf4, @truncate(val), .little);
            try self.writeScalarBytes(dst_ptr, 2, &buf4);
        }
    }

    /// Reads a target-sized `usize` (`8B` or `4B` little-endian) from `src_ptr`.
    fn readUsizeAt(self: *MirVm, src_ptr: SymbolicPtr) VmEvalError!u64 {
        if (self.options.target_layout.ptr_byte_size == 8) {
            var buf8: [8]u8 = undefined;
            try self.readScalarBytes(src_ptr, 3, &buf8);
            return std.mem.readInt(u64, &buf8, .little);
        }
        var buf4: [4]u8 = undefined;
        try self.readScalarBytes(src_ptr, 2, &buf4);
        return std.mem.readInt(u32, &buf4, .little);
    }

    /// Reads UTF-8 message bytes from either a `str` fat slice or a `FmtArgs` descriptor (`SE-12`).
    fn readStrOrFmtArgsSlotBytes(
        self: *MirVm,
        raw_ty: TypeId,
        slot: RegSlot,
    ) VmEvalError![]u8 {
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        if (ty == .fmt_args_ty) {
            var builder: std.ArrayListUnmanaged(u8) = .empty;
            errdefer builder.deinit(self.allocator);
            try self.appendFmtArgsToBuffer(&builder, slot);
            return builder.toOwnedSlice(self.allocator) catch return error.OutOfMemory;
        }
        return self.readStrSlotBytes(slot);
    }

    /// Formats a `FmtArgs` (`{ pieces: &[str], args: &[FmtArg] }`) descriptor into `out`.
    fn appendFmtArgsToBuffer(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        fmt_args_slot: RegSlot,
    ) VmEvalError!void {
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const ptr_align = self.options.target_layout.ptr_align_log2;
        const str_stride: u32 = ptr_width * 2;
        const arg_stride: u32 = ptr_width * 2 + 8;

        const pieces_fat = try self.readFatSliceParts(fmt_args_slot.sym_ptr);
        const args_fat = try self.readFatSliceParts(
            try self.advanceSymbolicPtr(fmt_args_slot.sym_ptr, ptr_width * 2),
        );

        var piece_i: u64 = 0;
        while (piece_i < pieces_fat.elem_len) : (piece_i += 1) {
            try self.tickStepBudget();
            const piece_ptr = try self.advanceSymbolicPtr(
                pieces_fat.data_ptr,
                try self.mulOffsetChecked(piece_i, str_stride),
            );
            const piece_slot = try self.loadTypedSlotFromMemory(piece_ptr, .str_ty);
            const piece_bytes = try self.readStrSlotBytes(piece_slot);
            defer self.allocator.free(piece_bytes);
            out.appendSlice(self.allocator, piece_bytes) catch return error.OutOfMemory;

            if (piece_i < args_fat.elem_len) {
                const arg_entry_ptr = try self.advanceSymbolicPtr(
                    args_fat.data_ptr,
                    try self.mulOffsetChecked(piece_i, arg_stride),
                );
                const data_ptr = try self.readPointerAt(arg_entry_ptr, ptr_align);
                const hole_ty_u64 = try self.readUsizeAt(
                    try self.advanceSymbolicPtr(arg_entry_ptr, ptr_width),
                );
                var spec_bytes: [8]u8 = undefined;
                try self.readScalarBytes(
                    try self.advanceSymbolicPtr(arg_entry_ptr, ptr_width * 2),
                    2,
                    &spec_bytes,
                );
                const spec_lo = std.mem.readInt(u32, spec_bytes[0..4], .little);
                const spec_hi = std.mem.readInt(u32, spec_bytes[4..8], .little);
                const hole_ty = TypeId.fromInt(@truncate(hole_ty_u64));
                const hole_slot = try self.loadTypedSlotFromMemory(data_ptr, hole_ty);
                try self.appendFormattedWithSpec(out, hole_ty, hole_slot, spec_lo, spec_hi);
            }
        }
    }

    /// Appends `count` copies of Unicode scalar `fill_cp` into `out` as UTF-8.
    fn appendRepeatedCodepoint(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        fill_cp: u21,
        count: usize,
    ) VmEvalError!void {
        if (count == 0) return;
        var utf8_buf: [4]u8 = undefined;
        const enc_len = std.unicode.utf8Encode(fill_cp, &utf8_buf) catch blk: {
            utf8_buf[0] = ' ';
            break :blk @as(u3, 1);
        };
        var rem = count;
        while (rem > 0) : (rem -= 1) {
            out.appendSlice(self.allocator, utf8_buf[0..enc_len]) catch return error.OutOfMemory;
        }
    }

    /// Counts UTF-8 codepoints in `text` (treating invalid bytes as 1 display unit).
    fn countUtf8Codepoints(text: []const u8) usize {
        var idx: usize = 0;
        var count: usize = 0;
        while (idx < text.len) {
            const seq_len = std.unicode.utf8ByteSequenceLength(text[idx]) catch 1;
            idx += @min(@as(usize, seq_len), text.len - idx);
            count += 1;
        }
        return count;
    }

    /// Returns the byte prefix of `text` containing at most `max_codepoints` UTF-8 codepoints.
    fn truncateUtf8ByCodepoints(text: []const u8, max_codepoints: usize) []const u8 {
        var idx: usize = 0;
        var seen: usize = 0;
        while (idx < text.len and seen < max_codepoints) {
            const seq_len = std.unicode.utf8ByteSequenceLength(text[idx]) catch 1;
            if (idx + seq_len > text.len) break;
            idx += seq_len;
            seen += 1;
        }
        return text[0..idx];
    }

    /// Appends a CoreX-escaped character body (without outer quotes) into `out`.
    fn appendEscapedCharBody(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        codepoint: u21,
        is_string_context: bool,
    ) VmEvalError!void {
        switch (codepoint) {
            '\n' => out.appendSlice(self.allocator, "\\n") catch return error.OutOfMemory,
            '\r' => out.appendSlice(self.allocator, "\\r") catch return error.OutOfMemory,
            '\t' => out.appendSlice(self.allocator, "\\t") catch return error.OutOfMemory,
            '\\' => out.appendSlice(self.allocator, "\\\\") catch return error.OutOfMemory,
            0 => out.appendSlice(self.allocator, "\\0") catch return error.OutOfMemory,
            '"' => if (is_string_context) {
                out.appendSlice(self.allocator, "\\\"") catch return error.OutOfMemory;
            } else {
                out.append(self.allocator, '"') catch return error.OutOfMemory;
            },
            '\'' => if (!is_string_context) {
                out.appendSlice(self.allocator, "\\'") catch return error.OutOfMemory;
            } else {
                out.append(self.allocator, '\'') catch return error.OutOfMemory;
            },
            else => {
                if (codepoint < 0x20 or codepoint == 0x7F) {
                    var esc_buf: [16]u8 = undefined;
                    const esc_slice = std.fmt.bufPrint(&esc_buf, "\\u{{{x}}}", .{codepoint}) catch "";
                    out.appendSlice(self.allocator, esc_slice) catch return error.OutOfMemory;
                } else {
                    var utf8_buf: [4]u8 = undefined;
                    const enc_len = std.unicode.utf8Encode(codepoint, &utf8_buf) catch 0;
                    out.appendSlice(self.allocator, utf8_buf[0..enc_len]) catch return error.OutOfMemory;
                }
            },
        }
    }

    /// Pads `content` according to `align_mode` (`1='<'`, `2='^'`, `3='>'`), `fill_cp`, and `width_opt`.
    fn appendAlignedText(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        content: []const u8,
        fill_cp: u21,
        effective_align: u2,
        width_opt: ?usize,
    ) VmEvalError!void {
        const target_width = width_opt orelse {
            out.appendSlice(self.allocator, content) catch return error.OutOfMemory;
            return;
        };
        const content_cols = countUtf8Codepoints(content);
        if (content_cols >= target_width) {
            out.appendSlice(self.allocator, content) catch return error.OutOfMemory;
            return;
        }
        const pad_total = target_width - content_cols;
        switch (effective_align) {
            1 => {
                out.appendSlice(self.allocator, content) catch return error.OutOfMemory;
                try self.appendRepeatedCodepoint(out, fill_cp, pad_total);
            },
            2 => {
                const pad_left = pad_total / 2;
                const pad_right = pad_total - pad_left;
                try self.appendRepeatedCodepoint(out, fill_cp, pad_left);
                out.appendSlice(self.allocator, content) catch return error.OutOfMemory;
                try self.appendRepeatedCodepoint(out, fill_cp, pad_right);
            },
            else => {
                try self.appendRepeatedCodepoint(out, fill_cp, pad_total);
                out.appendSlice(self.allocator, content) catch return error.OutOfMemory;
            },
        }
    }

    /// Formats `slot` of `raw_ty` using packed `FmtSpec` (`spec_lo`, `spec_hi`) (`SE-12`).
    fn appendFormattedWithSpec(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        raw_ty: TypeId,
        slot: RegSlot,
        spec_lo: u32,
        spec_hi: u32,
    ) VmEvalError!void {
        try self.tickStepBudget();
        const raw_fill: u32 = spec_lo & 0x1F_FFFF;
        const fill_cp: u21 = if (raw_fill == 0 or raw_fill > 0x10FFFF) ' ' else @intCast(raw_fill);
        const align_mode: u2 = @intCast((spec_lo >> 21) & 0x3);
        const sign_mode: u2 = @intCast((spec_lo >> 23) & 0x3);
        const is_alt = ((spec_lo >> 25) & 0x1) != 0;
        const is_zero_pad = ((spec_lo >> 26) & 0x1) != 0;
        const raw_verb: u4 = @intCast((spec_lo >> 27) & 0xF);
        const is_debug_eq = ((spec_lo >> 31) & 0x1) != 0;
        const verb: u4 = if (raw_verb == 0 and is_debug_eq) 1 else raw_verb;

        const width_u16: u16 = @truncate(spec_hi);
        const prec_u16: u16 = @truncate(spec_hi >> 16);
        const width_opt: ?usize = if (width_u16 == 0xFFFF) null else width_u16;
        const prec_opt: ?usize = if (prec_u16 == 0xFFFF) null else prec_u16;

        var ty = self.pool.unwrapUnderlyingType(raw_ty);
        var val_slot = slot;

        // Pointer verb `p` (`verb == 9`) or raw pointer formatting:
        const initial_node = self.pool.getNode(ty);
        if (verb == 9 or initial_node.tag == .raw_ptr_ty) {
            if (verb != 9 and (initial_node.tag == .ref_ty or initial_node.tag == .mut_ref_ty)) {
                // Handled below after peeling reference.
            } else {
                const ptr_val: u64 = if (val_slot.sym_ptr.alloc_id.isNullOrNone())
                    0
                else
                    (@as(u64, @backingInt(val_slot.sym_ptr.alloc_id)) << 32) | val_slot.sym_ptr.byte_offset;
                var hex_digits: [32]u8 = undefined;
                const digits_slice = std.fmt.bufPrint(&hex_digits, "{x}", .{ptr_val}) catch "0";
                var num_buf: std.ArrayListUnmanaged(u8) = .empty;
                defer num_buf.deinit(self.allocator);
                num_buf.appendSlice(self.allocator, "0x") catch return error.OutOfMemory;
                if (is_zero_pad and align_mode == 0) {
                    if (width_opt) |target_w| {
                        const cur_len = 2 + digits_slice.len;
                        if (target_w > cur_len) {
                            try self.appendRepeatedCodepoint(&num_buf, '0', target_w - cur_len);
                        }
                    }
                    num_buf.appendSlice(self.allocator, digits_slice) catch return error.OutOfMemory;
                    out.appendSlice(self.allocator, num_buf.items) catch return error.OutOfMemory;
                    return;
                }
                num_buf.appendSlice(self.allocator, digits_slice) catch return error.OutOfMemory;
                const eff_align: u2 = if (align_mode == 0) 3 else align_mode;
                return self.appendAlignedText(out, num_buf.items, fill_cp, eff_align, width_opt);
            }
        }

        // Peel shared / mutable references (`&T` / `&mut T`) to format the underlying value:
        var peel_depth: u32 = 0;
        while (peel_depth < 16) : (peel_depth += 1) {
            const cur_node = self.pool.getNode(ty);
            if (cur_node.tag == .ref_ty or cur_node.tag == .mut_ref_ty) {
                const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(cur_node.lhs));
                val_slot = try self.loadTypedSlotFromMemory(val_slot.sym_ptr, pointee_ty);
                ty = pointee_ty;
            } else {
                break;
            }
        }

        if (ty == .fmt_args_ty) {
            var nested_buf: std.ArrayListUnmanaged(u8) = .empty;
            defer nested_buf.deinit(self.allocator);
            try self.appendFmtArgsToBuffer(&nested_buf, val_slot);
            const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
            return self.appendAlignedText(out, nested_buf.items, fill_cp, eff_align, width_opt);
        }

        if (ty == .str_ty) {
            const raw_bytes = try self.readStrSlotBytes(val_slot);
            defer self.allocator.free(raw_bytes);
            if (verb == 1) {
                var quoted: std.ArrayListUnmanaged(u8) = .empty;
                defer quoted.deinit(self.allocator);
                quoted.append(self.allocator, '"') catch return error.OutOfMemory;
                var idx: usize = 0;
                while (idx < raw_bytes.len) {
                    const seq_len = std.unicode.utf8ByteSequenceLength(raw_bytes[idx]) catch 1;
                    if (idx + seq_len <= raw_bytes.len) {
                        const cp = std.unicode.utf8Decode(raw_bytes[idx .. idx + seq_len]) catch 0xFFFD;
                        try self.appendEscapedCharBody(&quoted, cp, true);
                        idx += seq_len;
                    } else {
                        try self.appendEscapedCharBody(&quoted, 0xFFFD, true);
                        idx += 1;
                    }
                }
                quoted.append(self.allocator, '"') catch return error.OutOfMemory;
                const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
                return self.appendAlignedText(out, quoted.items, fill_cp, eff_align, width_opt);
            }
            const sliced = if (prec_opt) |max_cp|
                truncateUtf8ByCodepoints(raw_bytes, max_cp)
            else
                raw_bytes;
            const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
            return self.appendAlignedText(out, sliced, fill_cp, eff_align, width_opt);
        }

        if (ty == .bool_ty) {
            const text = if ((val_slot.scalar_u64 & 1) != 0) "true" else "false";
            const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
            return self.appendAlignedText(out, text, fill_cp, eff_align, width_opt);
        }

        if (ty == .char_ty and verb <= 1) {
            const cp_raw: u32 = @truncate(val_slot.scalar_u64);
            const cp: u21 = if (cp_raw <= 0x10FFFF) @intCast(cp_raw) else 0xFFFD;
            var char_buf: std.ArrayListUnmanaged(u8) = .empty;
            defer char_buf.deinit(self.allocator);
            if (verb == 1) {
                char_buf.append(self.allocator, '\'') catch return error.OutOfMemory;
                try self.appendEscapedCharBody(&char_buf, cp, false);
                char_buf.append(self.allocator, '\'') catch return error.OutOfMemory;
            } else {
                var utf8_buf: [4]u8 = undefined;
                const enc_len = std.unicode.utf8Encode(cp, &utf8_buf) catch 0;
                char_buf.appendSlice(self.allocator, utf8_buf[0..enc_len]) catch return error.OutOfMemory;
            }
            const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
            return self.appendAlignedText(out, char_buf.items, fill_cp, eff_align, width_opt);
        }

        // Nominal `enum` under Display (`0`) or Debug (`1`) prints variant name rather than backing int:
        const peeled_node = self.pool.getNode(ty);
        if (peeled_node.tag == .enum_ty and (verb == 0 or verb == 1)) {
            var dbg_buf: std.ArrayListUnmanaged(u8) = .empty;
            defer dbg_buf.deinit(self.allocator);
            try self.appendFormattedValueMode(&dbg_buf, ty, val_slot, true);
            const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
            return self.appendAlignedText(out, dbg_buf.items, fill_cp, eff_align, width_opt);
        }

        if (ty == .f32_ty or ty == .f64_ty or ty == .untyped_float_ty) {
            const flt_v: f64 = if (ty == .f32_ty) unpackF32Slot(val_slot) else val_slot.scalar_f64;
            return self.appendFormattedFloatWithSpec(
                out,
                flt_v,
                fill_cp,
                align_mode,
                sign_mode,
                is_zero_pad,
                verb,
                width_opt,
                prec_opt,
            );
        }

        if (resolveIntInfo(self.pool, ty, self.options.target_layout)) |info| {
            const bits = try self.readIntBitsFromSlot(val_slot, ty);
            return self.appendFormattedIntWithSpec(
                out,
                bits,
                info.bits,
                info.is_signed,
                fill_cp,
                align_mode,
                sign_mode,
                is_alt,
                is_zero_pad,
                verb,
                width_opt,
            );
        }

        var agg_buf: std.ArrayListUnmanaged(u8) = .empty;
        defer agg_buf.deinit(self.allocator);
        try self.appendFormattedValueMode(&agg_buf, ty, val_slot, verb == 1);
        const eff_align: u2 = if (align_mode == 0) 1 else align_mode;
        return self.appendAlignedText(out, agg_buf.items, fill_cp, eff_align, width_opt);
    }

    /// Formats an integer bit pattern with sign, `#` radix prefix, `0`-padding, and alignment (`SE-12`).
    fn appendFormattedIntWithSpec(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        raw_bits: u128,
        bit_width: u16,
        is_signed: bool,
        fill_cp: u21,
        align_mode: u2,
        sign_mode: u2,
        is_alt: bool,
        is_zero_pad: bool,
        verb: u4,
        width_opt: ?usize,
    ) VmEvalError!void {
        const masked = maskToBitsU128(raw_bits, bit_width);
        var sign_prefix: []const u8 = "";
        var alt_prefix: []const u8 = "";
        var magnitude: u128 = masked;

        const is_radix_verb = (verb >= 2 and verb <= 5);
        if (!is_radix_verb and is_signed) {
            const signed_val = signExtendToI128(masked, bit_width);
            if (signed_val < 0) {
                sign_prefix = "-";
                magnitude = @as(u128, @bitCast(signed_val));
                magnitude = 0 -% magnitude;
            } else if (sign_mode == 1) {
                sign_prefix = "+";
            }
        } else if (sign_mode == 1) {
            sign_prefix = "+";
        }

        if (is_alt) {
            alt_prefix = switch (verb) {
                2 => "0x",
                3 => "0X",
                4 => "0b",
                5 => "0o",
                else => "",
            };
        }

        var digit_scratch: [136]u8 = undefined;
        const digits_slice: []const u8 = switch (verb) {
            2 => std.fmt.bufPrint(&digit_scratch, "{x}", .{magnitude}) catch "0",
            3 => std.fmt.bufPrint(&digit_scratch, "{X}", .{magnitude}) catch "0",
            4 => std.fmt.bufPrint(&digit_scratch, "{b}", .{magnitude}) catch "0",
            5 => std.fmt.bufPrint(&digit_scratch, "{o}", .{magnitude}) catch "0",
            else => std.fmt.bufPrint(&digit_scratch, "{d}", .{magnitude}) catch "0",
        };

        var composed: std.ArrayListUnmanaged(u8) = .empty;
        defer composed.deinit(self.allocator);
        composed.appendSlice(self.allocator, sign_prefix) catch return error.OutOfMemory;
        composed.appendSlice(self.allocator, alt_prefix) catch return error.OutOfMemory;

        if (is_zero_pad and align_mode == 0) {
            if (width_opt) |target_w| {
                const cur_len = sign_prefix.len + alt_prefix.len + digits_slice.len;
                if (target_w > cur_len) {
                    try self.appendRepeatedCodepoint(&composed, '0', target_w - cur_len);
                }
            }
            composed.appendSlice(self.allocator, digits_slice) catch return error.OutOfMemory;
            out.appendSlice(self.allocator, composed.items) catch return error.OutOfMemory;
            return;
        }

        composed.appendSlice(self.allocator, digits_slice) catch return error.OutOfMemory;
        const eff_align: u2 = if (align_mode == 0) 3 else align_mode;
        return self.appendAlignedText(out, composed.items, fill_cp, eff_align, width_opt);
    }

    /// Formats an IEEE-754 float deterministically across `f`, `e`, `E`, Display, and Debug (`SE-12`).
    fn appendFormattedFloatWithSpec(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        flt_v: f64,
        fill_cp: u21,
        align_mode: u2,
        sign_mode: u2,
        is_zero_pad: bool,
        verb: u4,
        width_opt: ?usize,
        prec_opt: ?usize,
    ) VmEvalError!void {
        const is_upper = (verb == 7);
        if (std.math.isNan(flt_v)) {
            const nan_text = if (is_upper) "NAN" else "nan";
            const eff_align: u2 = if (align_mode == 0) 3 else align_mode;
            return self.appendAlignedText(out, nan_text, fill_cp, eff_align, width_opt);
        }

        const bits: u64 = @bitCast(flt_v);
        const is_neg = (bits >> 63) != 0;
        const abs_v = @abs(flt_v);
        const sign_prefix: []const u8 = if (is_neg) "-" else if (sign_mode == 1) "+" else "";

        if (std.math.isInf(abs_v)) {
            var inf_buf: [8]u8 = undefined;
            const inf_body = if (is_upper) "INF" else "inf";
            const inf_text = std.fmt.bufPrint(&inf_buf, "{s}{s}", .{ sign_prefix, inf_body }) catch inf_body;
            const eff_align: u2 = if (align_mode == 0) 3 else align_mode;
            return self.appendAlignedText(out, inf_text, fill_cp, eff_align, width_opt);
        }

        var body_buf: [160]u8 = undefined;
        const body_slice: []const u8 = blk_flt: {
            if (verb == 6 or verb == 7) {
                const eff_prec: usize = @min(prec_opt orelse 6, 32);
                const raw_sci = formatScientificFloat(&body_buf, abs_v, eff_prec, is_upper);
                break :blk_flt raw_sci;
            }
            if (verb == 8 or prec_opt != null) {
                const eff_prec: usize = @min(prec_opt orelse 6, 32);
                break :blk_flt formatFixedFloat(&body_buf, abs_v, eff_prec);
            }
            break :blk_flt formatGeneralFloat15(&body_buf, abs_v);
        };

        var composed: std.ArrayListUnmanaged(u8) = .empty;
        defer composed.deinit(self.allocator);
        composed.appendSlice(self.allocator, sign_prefix) catch return error.OutOfMemory;
        if (is_zero_pad and align_mode == 0) {
            if (width_opt) |target_w| {
                const cur_len = sign_prefix.len + body_slice.len;
                if (target_w > cur_len) {
                    try self.appendRepeatedCodepoint(&composed, '0', target_w - cur_len);
                }
            }
            composed.appendSlice(self.allocator, body_slice) catch return error.OutOfMemory;
            out.appendSlice(self.allocator, composed.items) catch return error.OutOfMemory;
            return;
        }
        composed.appendSlice(self.allocator, body_slice) catch return error.OutOfMemory;
        const eff_align: u2 = if (align_mode == 0) 3 else align_mode;
        return self.appendAlignedText(out, composed.items, fill_cp, eff_align, width_opt);
    }

    /// Formats non-negative finite `abs_v` using `%.15g` rules with normalized exponents (`e5`, `e-5`).
    fn formatGeneralFloat15(out_buf: *[160]u8, abs_v: f64) []const u8 {
        if (abs_v == 0.0) {
            out_buf[0] = '0';
            return out_buf[0..1];
        }
        var sci_buf: [128]u8 = undefined;
        const sci = std.fmt.bufPrint(&sci_buf, "{e:.14}", .{abs_v}) catch return "0";
        var exp_idx: usize = 0;
        while (exp_idx < sci.len and sci[exp_idx] != 'e' and sci[exp_idx] != 'E') : (exp_idx += 1) {}
        if (exp_idx >= sci.len) {
            @memcpy(out_buf[0..sci.len], sci);
            return out_buf[0..sci.len];
        }
        const exp10 = std.fmt.parseInt(i32, sci[exp_idx + 1 ..], 10) catch 0;
        var sig_digits: [16]u8 = undefined;
        var sig_len: usize = 0;
        for (sci[0..exp_idx]) |ch| {
            if (ch >= '0' and ch <= '9' and sig_len < sig_digits.len) {
                sig_digits[sig_len] = ch;
                sig_len += 1;
            }
        }
        while (sig_len > 1 and sig_digits[sig_len - 1] == '0') {
            sig_len -= 1;
        }
        if (exp10 >= -4 and exp10 < 15) {
            var pos: usize = 0;
            if (exp10 < 0) {
                out_buf[pos] = '0';
                pos += 1;
                out_buf[pos] = '.';
                pos += 1;
                const lead_zeros: usize = @intCast(-exp10 - 1);
                @memset(out_buf[pos .. pos + lead_zeros], '0');
                pos += lead_zeros;
                @memcpy(out_buf[pos .. pos + sig_len], sig_digits[0..sig_len]);
                pos += sig_len;
                return out_buf[0..pos];
            }
            const int_digits: usize = @intCast(exp10 + 1);
            if (int_digits >= sig_len) {
                @memcpy(out_buf[0..sig_len], sig_digits[0..sig_len]);
                pos = sig_len;
                const trail_zeros = int_digits - sig_len;
                @memset(out_buf[pos .. pos + trail_zeros], '0');
                pos += trail_zeros;
                return out_buf[0..pos];
            }
            @memcpy(out_buf[0..int_digits], sig_digits[0..int_digits]);
            pos = int_digits;
            out_buf[pos] = '.';
            pos += 1;
            const frac_len = sig_len - int_digits;
            @memcpy(out_buf[pos .. pos + frac_len], sig_digits[int_digits..sig_len]);
            pos += frac_len;
            return out_buf[0..pos];
        }
        var pos: usize = 0;
        out_buf[pos] = sig_digits[0];
        pos += 1;
        if (sig_len > 1) {
            out_buf[pos] = '.';
            pos += 1;
            @memcpy(out_buf[pos .. pos + (sig_len - 1)], sig_digits[1..sig_len]);
            pos += sig_len - 1;
        }
        out_buf[pos] = 'e';
        pos += 1;
        const exp_tail = std.fmt.bufPrint(out_buf[pos..], "{d}", .{exp10}) catch return out_buf[0..pos];
        pos += exp_tail.len;
        return out_buf[0..pos];
    }

    /// Formats non-negative finite `abs_v` in fixed-point decimal with `prec` fractional digits (`0..32`).
    fn formatFixedFloat(out_buf: *[160]u8, abs_v: f64, prec: usize) []const u8 {
        var scale: f64 = 1.0;
        var p_idx: usize = 0;
        while (p_idx < prec) : (p_idx += 1) {
            scale *= 10.0;
        }
        const scaled = @round(abs_v * scale);
        if (scaled >= 3.4e38) {
            return std.fmt.bufPrint(out_buf, "{d}", .{abs_v}) catch "0";
        }
        const total_int: u128 = @intFromFloat(scaled);
        if (prec == 0) {
            return std.fmt.bufPrint(out_buf, "{d}", .{total_int}) catch "0";
        }
        var pow10: u128 = 1;
        var k_idx: usize = 0;
        while (k_idx < prec) : (k_idx += 1) {
            pow10 *= 10;
        }
        const whole_part = total_int / pow10;
        const frac_part = total_int % pow10;
        var whole_scratch: [64]u8 = undefined;
        const whole_str = std.fmt.bufPrint(&whole_scratch, "{d}", .{whole_part}) catch "0";
        var frac_scratch: [64]u8 = undefined;
        const frac_str = std.fmt.bufPrint(&frac_scratch, "{d}", .{frac_part}) catch "0";
        var pos: usize = 0;
        @memcpy(out_buf[pos .. pos + whole_str.len], whole_str);
        pos += whole_str.len;
        out_buf[pos] = '.';
        pos += 1;
        if (prec > frac_str.len) {
            const z_pad = prec - frac_str.len;
            @memset(out_buf[pos .. pos + z_pad], '0');
            pos += z_pad;
        }
        @memcpy(out_buf[pos .. pos + frac_str.len], frac_str);
        pos += frac_str.len;
        return out_buf[0..pos];
    }

    /// Formats non-negative finite `abs_v` in scientific notation (`e` / `E`) with `prec` fractional digits.
    fn formatScientificFloat(out_buf: *[160]u8, abs_v: f64, prec: usize, is_upper: bool) []const u8 {
        const exp_ch: u8 = if (is_upper) 'E' else 'e';
        if (abs_v == 0.0) {
            var mant_buf: [160]u8 = undefined;
            const mant_str = formatFixedFloat(&mant_buf, 0.0, prec);
            return std.fmt.bufPrint(out_buf, "{s}{c}+00", .{ mant_str, exp_ch }) catch "0e+00";
        }
        var exp10: i32 = @intFromFloat(@floor(@log10(abs_v)));
        var norm = abs_v / std.math.pow(f64, 10.0, @floatFromInt(exp10));
        if (norm >= 10.0) {
            norm /= 10.0;
            exp10 += 1;
        } else if (norm < 1.0 and norm > 0.0) {
            norm *= 10.0;
            exp10 -= 1;
        }
        var scale: f64 = 1.0;
        var s_idx: usize = 0;
        while (s_idx < prec) : (s_idx += 1) {
            scale *= 10.0;
        }
        if (@round(norm * scale) >= 10.0 * scale) {
            norm /= 10.0;
            exp10 += 1;
        }
        var mant_buf: [160]u8 = undefined;
        const mant_str = formatFixedFloat(&mant_buf, norm, prec);
        const exp_sign: u8 = if (exp10 < 0) '-' else '+';
        const exp_abs: u32 = @intCast(if (exp10 < 0) -exp10 else exp10);
        if (exp_abs < 10) {
            return std.fmt.bufPrint(out_buf, "{s}{c}{c}0{d}", .{ mant_str, exp_ch, exp_sign, exp_abs }) catch "0e+00";
        }
        return std.fmt.bufPrint(out_buf, "{s}{c}{c}{d}", .{ mant_str, exp_ch, exp_sign, exp_abs }) catch "0e+00";
    }

    /// Formats a scalar, string, reference, or nominal struct/enum into `out` for interpolation / `Debug`.
    fn appendFormattedValue(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        raw_ty: TypeId,
        slot: RegSlot,
    ) VmEvalError!void {
        return self.appendFormattedValueMode(out, raw_ty, slot, false);
    }

    /// Formats `slot` of `raw_ty` in either Display (`!is_debug_mode`) or Debug (`is_debug_mode`) style.
    fn appendFormattedValueMode(
        self: *MirVm,
        out: *std.ArrayListUnmanaged(u8),
        raw_ty: TypeId,
        slot: RegSlot,
        is_debug_mode: bool,
    ) VmEvalError!void {
        try self.tickStepBudget();
        var ty = self.pool.unwrapUnderlyingType(raw_ty);
        var val_slot = slot;
        var peel_depth: u32 = 0;
        while (peel_depth < 16) : (peel_depth += 1) {
            const maybe_ref = self.pool.getNode(ty);
            if (maybe_ref.tag == .ref_ty or maybe_ref.tag == .mut_ref_ty) {
                const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(maybe_ref.lhs));
                val_slot = try self.loadTypedSlotFromMemory(val_slot.sym_ptr, pointee_ty);
                ty = pointee_ty;
            } else {
                break;
            }
        }

        if (ty == .fmt_args_ty) {
            return self.appendFmtArgsToBuffer(out, val_slot);
        }
        if (ty == .source_loc_ty) {
            if (val_slot.sym_ptr.alloc_id.isNullOrNone()) {
                out.appendSlice(self.allocator, "<null SourceLoc>") catch return error.OutOfMemory;
                return;
            }
            const ptr_b = self.options.target_layout.ptr_byte_size;
            const file_info = computeSourceLocFieldOffsetAndType(0, ptr_b).?;
            const fn_info = computeSourceLocFieldOffsetAndType(1, ptr_b).?;
            const line_info = computeSourceLocFieldOffsetAndType(2, ptr_b).?;
            const col_info = computeSourceLocFieldOffsetAndType(3, ptr_b).?;
            const file_slot = try self.loadTypedSlotFromMemory(
                try self.advanceSymbolicPtr(val_slot.sym_ptr, file_info.byte_offset),
                .str_ty,
            );
            const fn_slot = try self.loadTypedSlotFromMemory(
                try self.advanceSymbolicPtr(val_slot.sym_ptr, fn_info.byte_offset),
                .str_ty,
            );
            const line_slot = try self.loadTypedSlotFromMemory(
                try self.advanceSymbolicPtr(val_slot.sym_ptr, line_info.byte_offset),
                .u32_ty,
            );
            const col_slot = try self.loadTypedSlotFromMemory(
                try self.advanceSymbolicPtr(val_slot.sym_ptr, col_info.byte_offset),
                .u32_ty,
            );
            if (is_debug_mode) {
                out.appendSlice(self.allocator, "SourceLoc { file: ") catch return error.OutOfMemory;
                try self.appendFormattedWithSpec(out, .str_ty, file_slot, 1 << 27, 0xFFFF_FFFF);
                out.appendSlice(self.allocator, ", fn_name: ") catch return error.OutOfMemory;
                try self.appendFormattedWithSpec(out, .str_ty, fn_slot, 1 << 27, 0xFFFF_FFFF);
                var lc_buf: [48]u8 = undefined;
                const lc_str = std.fmt.bufPrint(
                    &lc_buf,
                    ", line: {d}, col: {d} }}",
                    .{ line_slot.scalar_u64, col_slot.scalar_u64 },
                ) catch " }";
                out.appendSlice(self.allocator, lc_str) catch return error.OutOfMemory;
            } else {
                const file_bytes = try self.readStrSlotBytes(file_slot);
                defer self.allocator.free(file_bytes);
                out.appendSlice(self.allocator, file_bytes) catch return error.OutOfMemory;
                var lc_buf: [32]u8 = undefined;
                const lc_str = std.fmt.bufPrint(
                    &lc_buf,
                    ":{d}:{d}",
                    .{ line_slot.scalar_u64, col_slot.scalar_u64 },
                ) catch "";
                out.appendSlice(self.allocator, lc_str) catch return error.OutOfMemory;
            }
            return;
        }
        if (ty == .str_ty) {
            if (is_debug_mode) {
                return self.appendFormattedWithSpec(out, .str_ty, val_slot, 1 << 27, 0xFFFF_FFFF);
            }
            const bytes = try self.readStrSlotBytes(val_slot);
            defer self.allocator.free(bytes);
            out.appendSlice(self.allocator, bytes) catch return error.OutOfMemory;
            return;
        }
        if (ty == .bool_ty) {
            const text = if ((val_slot.scalar_u64 & 1) != 0) "true" else "false";
            out.appendSlice(self.allocator, text) catch return error.OutOfMemory;
            return;
        }
        if (ty == .char_ty) {
            if (is_debug_mode) {
                return self.appendFormattedWithSpec(out, .char_ty, val_slot, 1 << 27, 0xFFFF_FFFF);
            }
            var utf8_buf: [4]u8 = undefined;
            const len = std.unicode.utf8Encode(@truncate(val_slot.scalar_u64), &utf8_buf) catch 0;
            out.appendSlice(self.allocator, utf8_buf[0..len]) catch return error.OutOfMemory;
            return;
        }
        if (ty == .f32_ty or ty == .f64_ty or ty == .untyped_float_ty) {
            const flt_v: f64 = if (ty == .f32_ty) unpackF32Slot(val_slot) else val_slot.scalar_f64;
            return self.appendFormattedFloatWithSpec(
                out,
                flt_v,
                ' ',
                0,
                0,
                false,
                if (is_debug_mode) 1 else 0,
                null,
                null,
            );
        }
        const node = self.pool.getNode(ty);
        if (node.tag == .enum_ty) {
            const enum_repr = classifyValueRepr(
                self.pool,
                self.sym_table,
                ty,
                self.options.target_layout,
            );
            const tag_ord: u32 = if (enum_repr == .by_value_snapshot)
                try self.readSumDiscriminantAt(val_slot.sym_ptr, ty)
            else blk_ord: {
                const raw_bits = try self.readIntBitsFromSlot(val_slot, ty);
                const info = resolveIntInfo(self.pool, ty, self.options.target_layout);
                const signed_val: i128 = if (info != null and info.?.is_signed)
                    signExtendToI128(raw_bits, info.?.bits)
                else
                    @bitCast(raw_bits);
                const sym_idx_chk = SymbolIndex.fromInt(node.rhs);
                var matched_ord: u32 = @truncate(raw_bits);
                if (!sym_idx_chk.isNone() and sym_idx_chk.asInt() < self.sym_table.symbols.items.len) {
                    const enum_sym_chk = self.sym_table.getSymbol(sym_idx_chk).*;
                    if (!enum_sym_chk.target_scope.isNone()) {
                        var scan_ord: u32 = 0;
                        for (self.sym_table.getScopeMembers(enum_sym_chk.target_scope)) |mem_idx_chk| {
                            if (self.sym_table.getSymbol(mem_idx_chk).kind != .enum_variant_sym) continue;
                            const v_disc = self.pool.getEnumVariantDiscriminant(ty, scan_ord) orelse
                                @as(i128, scan_ord);
                            if (v_disc == signed_val) {
                                matched_ord = scan_ord;
                                break;
                            }
                            scan_ord += 1;
                        }
                    }
                }
                break :blk_ord matched_ord;
            };
            const sym_idx = SymbolIndex.fromInt(node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
                const enum_sym = self.sym_table.getSymbol(sym_idx).*;
                if (!enum_sym.target_scope.isNone()) {
                    var ord: u32 = 0;
                    for (self.sym_table.getScopeMembers(enum_sym.target_scope)) |mem_idx| {
                        const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind != .enum_variant_sym) continue;
                        if (ord == tag_ord) {
                            out.appendSlice(self.allocator, mem_sym.name_text) catch return error.OutOfMemory;
                            const pay_ty = self.pool.unwrapUnderlyingType(
                                resolveVariantPayloadType(self.pool, self.sym_table, ty, tag_ord),
                            );
                            if (!pay_ty.isError() and pay_ty != .unit_ty) {
                                const sum_info = computeSumTypeTagAndPayloadLayout(
                                    self.pool,
                                    self.sym_table,
                                    ty,
                                    self.options.target_layout,
                                );
                                const pay_slot = try self.loadTypedSlotFromMemory(
                                    try self.advanceSymbolicPtr(val_slot.sym_ptr, sum_info.payload_offset),
                                    pay_ty,
                                );
                                if (self.pool.getNode(pay_ty).tag == .tuple_ty) {
                                    try self.appendFormattedValueMode(out, pay_ty, pay_slot, true);
                                } else {
                                    out.append(self.allocator, '(') catch return error.OutOfMemory;
                                    try self.appendFormattedValueMode(out, pay_ty, pay_slot, true);
                                    out.append(self.allocator, ')') catch return error.OutOfMemory;
                                }
                            }
                            return;
                        }
                        ord += 1;
                    }
                }
            }
        }
        if (resolveIntInfo(self.pool, ty, self.options.target_layout)) |info| {
            const bits = try self.readIntBitsFromSlot(val_slot, ty);
            var scratch: [64]u8 = undefined;
            const text = if (info.is_signed)
                std.fmt.bufPrint(&scratch, "{d}", .{signExtendToI128(bits, info.bits)}) catch "0"
            else
                std.fmt.bufPrint(&scratch, "{d}", .{bits}) catch "0";
            out.appendSlice(self.allocator, text) catch return error.OutOfMemory;
            return;
        }
        if (node.tag == .raw_ptr_ty) {
            return self.appendFormattedWithSpec(out, ty, val_slot, 9 << 27, 0xFFFF_FFFF);
        }
        if (node.tag == .optional_ty) {
            const tag_ord = try self.readSumDiscriminantAt(val_slot.sym_ptr, ty);
            if (tag_ord == 0) {
                out.appendSlice(self.allocator, "None") catch return error.OutOfMemory;
            } else {
                const inner_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    ty,
                    self.options.target_layout,
                );
                const pay_slot = try self.loadTypedSlotFromMemory(
                    try self.advanceSymbolicPtr(val_slot.sym_ptr, sum_info.payload_offset),
                    inner_ty,
                );
                out.appendSlice(self.allocator, "Some(") catch return error.OutOfMemory;
                try self.appendFormattedValueMode(out, inner_ty, pay_slot, true);
                out.append(self.allocator, ')') catch return error.OutOfMemory;
            }
            return;
        }
        if (node.tag == .result_ty) {
            const tag_ord = try self.readSumDiscriminantAt(val_slot.sym_ptr, ty);
            const sum_info = computeSumTypeTagAndPayloadLayout(
                self.pool,
                self.sym_table,
                ty,
                self.options.target_layout,
            );
            const pay_ty = self.pool.unwrapUnderlyingType(
                TypeId.fromInt(if (tag_ord == 0) node.lhs else node.rhs),
            );
            const pay_slot = try self.loadTypedSlotFromMemory(
                try self.advanceSymbolicPtr(val_slot.sym_ptr, sum_info.payload_offset),
                pay_ty,
            );
            out.appendSlice(self.allocator, if (tag_ord == 0) "Ok(" else "Err(") catch return error.OutOfMemory;
            try self.appendFormattedValueMode(out, pay_ty, pay_slot, true);
            out.append(self.allocator, ')') catch return error.OutOfMemory;
            return;
        }
        if (node.tag == .tuple_ty) {
            out.append(self.allocator, '(') catch return error.OutOfMemory;
            const elems = self.pool.getTupleElements(ty);
            for (elems, 0..) |raw_elem, elem_i| {
                if (elem_i > 0) out.appendSlice(self.allocator, ", ") catch return error.OutOfMemory;
                if (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    @intCast(elem_i),
                    self.options.target_layout,
                )) |f_info| {
                    const elem_slot = try self.loadTypedSlotFromMemory(
                        try self.advanceSymbolicPtr(val_slot.sym_ptr, f_info.byte_offset),
                        f_info.field_ty,
                    );
                    try self.appendFormattedValueMode(out, TypeId.fromInt(raw_elem), elem_slot, true);
                }
            }
            if (elems.len == 1) out.append(self.allocator, ',') catch return error.OutOfMemory;
            out.append(self.allocator, ')') catch return error.OutOfMemory;
            return;
        }
        if (node.tag == .array_ty or node.tag == .slice_ty) {
            const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
            const elem_lay = type_system.computeTypeLayoutWithPool(
                self.pool,
                self.sym_table,
                elem_ty,
                self.options.target_layout,
            );
            const seq_info: struct { base_ptr: SymbolicPtr, len: u64 } = if (node.tag == .array_ty)
                .{
                    .base_ptr = val_slot.sym_ptr,
                    .len = node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG,
                }
            else blk_sl: {
                const fat = try self.readFatSliceParts(val_slot.sym_ptr);
                break :blk_sl .{ .base_ptr = fat.data_ptr, .len = fat.elem_len };
            };
            out.append(self.allocator, '[') catch return error.OutOfMemory;
            var elem_i: u64 = 0;
            while (elem_i < seq_info.len) : (elem_i += 1) {
                if (elem_i > 0) out.appendSlice(self.allocator, ", ") catch return error.OutOfMemory;
                const off = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                const elem_slot = try self.loadTypedSlotFromMemory(
                    try self.advanceSymbolicPtr(seq_info.base_ptr, off),
                    elem_ty,
                );
                try self.appendFormattedValueMode(out, elem_ty, elem_slot, true);
            }
            out.append(self.allocator, ']') catch return error.OutOfMemory;
            return;
        }
        if (node.tag == .struct_ty) {
            const sym_idx = SymbolIndex.fromInt(node.rhs);
            if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
                const st_sym = self.sym_table.getSymbol(sym_idx).*;
                out.appendSlice(self.allocator, st_sym.name_text) catch return error.OutOfMemory;
                out.appendSlice(self.allocator, " { ") catch return error.OutOfMemory;
                if (!st_sym.target_scope.isNone()) {
                    var ord: u32 = 0;
                    for (self.sym_table.getScopeMembers(st_sym.target_scope)) |mem_idx| {
                        const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                        if (mem_sym.kind != .field_sym) continue;
                        if (ord > 0) out.appendSlice(self.allocator, ", ") catch return error.OutOfMemory;
                        out.appendSlice(self.allocator, mem_sym.name_text) catch return error.OutOfMemory;
                        out.appendSlice(self.allocator, ": ") catch return error.OutOfMemory;
                        if (computeCompositeFieldOffsetAndType(
                            self.pool,
                            self.sym_table,
                            ty,
                            ord,
                            self.options.target_layout,
                        )) |f_info| {
                            const f_slot = try self.loadTypedSlotFromMemoryAligned(
                                try self.advanceSymbolicPtr(val_slot.sym_ptr, f_info.byte_offset),
                                f_info.field_ty,
                                st_sym.packedCapBytes() > 0,
                            );
                            try self.appendFormattedValueMode(out, f_info.field_ty, f_slot, is_debug_mode);
                        }
                        ord += 1;
                    }
                }
                out.appendSlice(self.allocator, " }") catch return error.OutOfMemory;
                return;
            }
        }
        out.appendSlice(self.allocator, "<value>") catch return error.OutOfMemory;
    }

    // ---------- Reflection Intrinsics & Rodata Promotion ----------

    /// Loads sandboxed `@embed_bytes(rel_path)` using the active frame's `file_id` (or `.none` if standalone).
    pub fn evalEmbedBytesSlot(
        self: *MirVm,
        rel_path: []const u8,
        res_ty: TypeId,
    ) VmEvalError!RegSlot {
        const active_fid: FileId = if (self.call_stack.items.len > 0)
            self.call_stack.items[self.call_stack.items.len - 1].body.file_id
        else
            .none;
        return self.evalEmbedBytesSlotWithOrigin(rel_path, res_ty, active_fid);
    }

    /// Loads sandboxed `@embed_bytes(rel_path)` jailed strictly to lexical `origin_file_id` (`E0326` on escape).
    pub fn evalEmbedBytesSlotWithOrigin(
        self: *MirVm,
        rel_path: []const u8,
        res_ty: TypeId,
        origin_file_id: FileId,
    ) VmEvalError!RegSlot {
        if (self.options.compiler_db) |db| {
            const sb_key = db.recordEmbedSandboxDependency() catch |err| return self.mapDbQueryError(err);
            try self.recordObservedQueryDep(sb_key);
        }

        if (!isValidSandboxedEmbedPath(rel_path)) {
            return self.failWithTrap(
                error.ForbiddenOperation,
                .e0326_embed_path_escape,
                "`@embed_bytes` path must be a relative package path without `.`, `..`, drive prefixes, or device names",
                "`@embed_bytes` path escapes package sandbox here",
                null,
            );
        }

        const max_read_bytes: u64 = @min(
            @min(self.options.mem_limit, mir.MAX_EMBED_BYTES),
            std.math.maxInt(u32),
        );
        var loaded_bytes: ?[]const u8 = null;
        var owned_disk_buf: ?[]u8 = null;
        defer if (owned_disk_buf) |buf| self.allocator.free(buf);

        const eff_sym_table: ?*const SymbolTable = self.options.sym_table orelse self.sym_table;
        const active_jail = mir.resolveActiveEmbedJail(
            origin_file_id,
            eff_sym_table,
            self.options.package_jails,
            self.options.workspace_root,
        );
        switch (active_jail) {
            .cxtree_only => |cx_jail| {
                if (self.options.vfs_source_map) |vfs_map| {
                    const cx_bytes_opt = mir.lookupSandboxedCxTreeEmbedAsset(
                        self.allocator,
                        vfs_map,
                        origin_file_id,
                        cx_jail.virtual_root_prefix,
                        rel_path,
                    ) catch |cx_err| {
                        if (cx_err == error.OutOfMemory) return error.OutOfMemory;
                        const err_code: DiagnosticCode = if (cx_err == error.CacheIntegrityMismatch)
                            .e0015_cache_integrity_mismatch
                        else
                            .e0004_source_file_io_error;
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            err_code,
                            "`@embed_bytes` external package asset failed content-addressable cache verification",
                            "corrupt or unreadable `.cxtree` asset",
                            null,
                        );
                    };
                    if (cx_bytes_opt) |cx_bytes| {
                        if (cx_bytes.len > max_read_bytes) {
                            return self.failWithTrap(
                                error.ForbiddenOperation,
                                .e0326_embed_path_escape,
                                "`@embed_bytes` target file exceeds `MAX_EMBED_BYTES` package sandbox cap",
                                "oversized `@embed_bytes` file",
                                null,
                            );
                        }
                        loaded_bytes = cx_bytes;
                    }
                }
                if (loaded_bytes == null) {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0004_source_file_io_error,
                        "`@embed_bytes` target file does not exist inside external package archive",
                        "missing package `@embed_bytes` asset",
                        null,
                    );
                }
            },
            .host_dir_jailed => |jail_root| {
                if (self.options.io) |io_handle| {
                    switch (mir.readSandboxedHostEmbedFile(
                        self.allocator,
                        io_handle,
                        jail_root,
                        rel_path,
                        max_read_bytes,
                    ) catch return error.OutOfMemory) {
                        .ok => |file_bytes| {
                            owned_disk_buf = file_bytes;
                            loaded_bytes = file_bytes;
                        },
                        .sandbox_escape => |esc| {
                            return self.failWithTrap(
                                error.ForbiddenOperation,
                                .e0326_embed_path_escape,
                                esc.message,
                                esc.label,
                                null,
                            );
                        },
                        .io_error => |io_err| {
                            return self.failWithTrap(
                                error.ForbiddenOperation,
                                .e0004_source_file_io_error,
                                io_err.message,
                                io_err.label,
                                null,
                            );
                        },
                    }
                }
            },
            .unrestricted_legacy => {
                if (self.options.virtual_files) |vfs_map| {
                    if (vfs_map.get(rel_path)) |vfs_bytes| {
                        if (vfs_bytes.len > max_read_bytes) {
                            return self.failWithTrap(
                                error.ForbiddenOperation,
                                .e0326_embed_path_escape,
                                "`@embed_bytes` target file exceeds `MAX_EMBED_BYTES` package sandbox cap",
                                "oversized `@embed_bytes` file",
                                null,
                            );
                        }
                        loaded_bytes = vfs_bytes;
                    }
                }
                if (loaded_bytes == null) {
                    if (self.options.workspace_root) |ws_root| {
                        if (self.options.io) |io_handle| {
                            switch (mir.readSandboxedHostEmbedFile(
                                self.allocator,
                                io_handle,
                                ws_root,
                                rel_path,
                                max_read_bytes,
                            ) catch return error.OutOfMemory) {
                                .ok => |file_bytes| {
                                    owned_disk_buf = file_bytes;
                                    loaded_bytes = file_bytes;
                                },
                                .sandbox_escape => |esc| {
                                    return self.failWithTrap(
                                        error.ForbiddenOperation,
                                        .e0326_embed_path_escape,
                                        esc.message,
                                        esc.label,
                                        null,
                                    );
                                },
                                .io_error => |io_err| {
                                    return self.failWithTrap(
                                        error.ForbiddenOperation,
                                        .e0503_forbidden_comptime_operation,
                                        io_err.message,
                                        io_err.label,
                                        null,
                                    );
                                },
                            }
                        }
                    }
                }
            },
        }

        const raw_bytes = loaded_bytes orelse {
            return self.failWithTrap(
                error.ForbiddenOperation,
                .e0503_forbidden_comptime_operation,
                "`@embed_bytes` requires an active workspace root or virtual file mapping",
                "unavailable `@embed_bytes` file",
                null,
            );
        };

        if (self.options.compiler_db) |db| {
            const file_key = db.recordEmbeddedFileRead(rel_path, raw_bytes) catch |err| {
                return self.mapDbQueryError(err);
            };
            try self.recordObservedQueryDep(file_key);
        }

        const data_blob_id = self.rodata_pool.internBlob(raw_bytes, &.{}, 0) catch return error.OutOfMemory;
        const data_ptr = SymbolicPtr{ .alloc_id = data_blob_id, .byte_offset = 0 };

        const unwrapped = self.pool.unwrapUnderlyingType(res_ty);
        const ty_node = self.pool.getNode(unwrapped);
        if ((ty_node.tag == .ref_ty or ty_node.tag == .raw_ptr_ty) and !self.pool.isSliceRefType(unwrapped)) {
            const pointee_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
            if (self.pool.getNode(pointee_ty).tag == .slice_ty) {
                const slice_slot = try self.makeFatSliceSlot(pointee_ty, data_ptr, raw_bytes.len);
                const slice_rodata = try self.promoteSnapshotToRodata(slice_slot.sym_ptr, pointee_ty);
                return .{ .sym_ptr = .{ .alloc_id = slice_rodata, .byte_offset = 0 } };
            }
            return .{ .sym_ptr = data_ptr };
        }
        return self.makeFatSliceSlot(unwrapped, data_ptr, raw_bytes.len);
    }

    /// Resolves one of the 8 `cx.meta` reflection mirror types (`MetaId`, `FieldInfo`, `TypeInfo`, etc.) in `MirVm`.
    fn lookupVmMetaMirrorType(self: *MirVm, name: []const u8) TypeId {
        const cached_ty = self.sym_table.reflection_mirror_types.byName(name);
        if (!cached_ty.isError()) return cached_ty;
        const meta_scope = self.sym_table.cx_meta_scope;
        if (meta_scope.isNone()) return .err_ty;
        const sym_id = self.interner.lookup(name) orelse return .err_ty;
        const sym_idx = self.sym_table.lookupInScopeDirect(
            meta_scope,
            sym_id,
            symbol_resolver.NamespaceMask.TYPE_ONLY,
        );
        if (sym_idx.isNone() or sym_idx.asInt() >= self.sym_table.symbols.items.len) return .err_ty;
        return self.sym_table.getSymbol(sym_idx).type_id;
    }

    /// Writes `slot` into `field_ordinal` of composite snapshot `base_ptr` (`comp_ty`).
    fn writeCompositeFieldSlot(
        self: *MirVm,
        base_ptr: SymbolicPtr,
        comp_ty: TypeId,
        field_ordinal: u32,
        slot: RegSlot,
    ) VmEvalError!void {
        const f_info = computeCompositeFieldOffsetAndType(
            self.pool,
            self.sym_table,
            comp_ty,
            field_ordinal,
            self.options.target_layout,
        ) orelse return;
        const f_ptr = try self.advanceSymbolicPtr(base_ptr, f_info.byte_offset);
        try self.storeTypedSlotToMemory(f_ptr, f_info.field_ty, slot);
    }

    /// Materializes a `MetaId { raw_id }` snapshot slot for `target_ty`.
    fn materializeMetaIdSlot(self: *MirVm, target_ty: TypeId) VmEvalError!RegSlot {
        const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
        if (meta_id_ty.isError()) return .{ .scalar_u64 = target_ty.toU32() };
        const snap = try self.allocSnapshotForType(meta_id_ty, true);
        try self.writeCompositeFieldSlot(snap, meta_id_ty, 0, .{ .scalar_u64 = target_ty.toU32() });
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Writes a single `FieldInfo` record into `dst_ptr` (`field_info_ty`) for `field_ordinal` of `owner_ty`.
    fn writeFieldInfoAt(
        self: *MirVm,
        dst_ptr: SymbolicPtr,
        field_info_ty: TypeId,
        owner_ty: TypeId,
        field_ordinal: u32,
    ) VmEvalError!void {
        const unwrapped_owner = self.pool.unwrapUnderlyingType(owner_ty);
        const owner_node = self.pool.getNode(unwrapped_owner);
        var f_name_id: SymbolId = .empty;
        var f_ty: TypeId = .unit_ty;
        var f_off: u64 = 0;
        var f_is_pub = false;
        var f_has_def = false;
        if (owner_node.tag == .struct_ty or owner_node.tag == .union_ty) {
            const st_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(owner_node.rhs)).*;
            if (!st_sym.target_scope.isNone()) {
                const subst = type_system.NominalTypeSubst.init(self.pool, self.sym_table, unwrapped_owner);
                var ord: u32 = 0;
                for (self.sym_table.getScopeMembers(st_sym.target_scope)) |mem_idx| {
                    const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                    if (mem_sym.kind != .field_sym) continue;
                    if (ord == field_ordinal) {
                        f_name_id = mem_sym.name;
                        f_ty = subst.applyMut(self.allocator, self.pool, mem_sym.type_id) catch
                            subst.lookupExisting(self.pool, mem_sym.type_id);
                        f_off = if (owner_node.tag == .struct_ty)
                            (type_system.computeStructFieldOffset(
                                self.pool,
                                self.sym_table,
                                unwrapped_owner,
                                field_ordinal,
                                self.options.target_layout,
                            ) orelse 0)
                        else
                            0;
                        f_is_pub = mem_sym.flags.is_pub or mem_sym.visibility == .public;
                        f_has_def = mem_sym.sym_extra_flags.has_field_default;
                        break;
                    }
                    ord += 1;
                }
            }
        }
        const name_bytes = self.interner.get(f_name_id);
        const name_slot = try self.makeFatSliceSlot(
            .str_ty,
            .{ .alloc_id = ComptimeAllocId.fromStringId(f_name_id), .byte_offset = 0 },
            name_bytes.len,
        );
        const ty_id_slot = try self.materializeMetaIdSlot(f_ty);
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 0, .{ .scalar_u64 = field_ordinal });
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 1, name_slot);
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 2, ty_id_slot);
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 3, .{ .scalar_u64 = f_off });
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 4, .{ .scalar_u64 = @intFromBool(f_is_pub) });
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 5, .{ .scalar_u64 = @intFromBool(f_has_def) });
        try self.writeCompositeFieldSlot(dst_ptr, field_info_ty, 6, .{ .scalar_u64 = unwrapped_owner.toU32() });
    }

    /// Materializes a standalone `FieldInfo` snapshot slot for `field_ordinal` of `owner_ty`.
    fn materializeSingleFieldInfoSlot(
        self: *MirVm,
        owner_ty: TypeId,
        field_ordinal: u32,
        expected_ty: TypeId,
    ) VmEvalError!RegSlot {
        const fi_ty = if (!expected_ty.isError()) expected_ty else self.lookupVmMetaMirrorType("FieldInfo");
        if (fi_ty.isError()) return .{ .sym_ptr = SymbolicPtr.NULL };
        const snap = try self.allocSnapshotForType(fi_ty, true);
        try self.writeFieldInfoAt(snap, fi_ty, owner_ty, field_ordinal);
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Materializes a `StructInfo` snapshot slot (including `&[FieldInfo]`) for `target_ty`.
    fn materializeStructInfoSlot(self: *MirVm, target_ty: TypeId, expected_ty: TypeId) VmEvalError!RegSlot {
        const si_ty = if (!expected_ty.isError()) expected_ty else self.lookupVmMetaMirrorType("StructInfo");
        const fi_ty = self.lookupVmMetaMirrorType("FieldInfo");
        if (si_ty.isError() or fi_ty.isError()) return .{ .sym_ptr = SymbolicPtr.NULL };
        const fi_slice_ty = self.pool.internSlice(fi_ty, false) catch return error.OutOfMemory;
        const fi_ref_slice_ty = self.pool.internRef(fi_slice_ty, false) catch return error.OutOfMemory;

        const unwrapped = self.pool.unwrapUnderlyingType(target_ty);
        const node = self.pool.getNode(unwrapped);
        var field_count: u32 = 0;
        var is_repr_c = false;
        if (node.tag == .struct_ty) {
            const st_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(node.rhs)).*;
            is_repr_c = st_sym.contract_flags.is_repr_c;
            if (!st_sym.target_scope.isNone()) {
                for (self.sym_table.getScopeMembers(st_sym.target_scope)) |mem_idx| {
                    if (self.sym_table.getSymbol(mem_idx).kind == .field_sym) field_count += 1;
                }
            }
        }
        const fi_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            fi_ty,
            self.options.target_layout,
        );
        var arr_ptr = SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 };
        if (field_count > 0 and fi_lay.byte_size > 0) {
            const arr_alloc = try self.allocMemory(
                @as(u64, field_count) * fi_lay.byte_size,
                fi_lay.align_log2,
                true,
                false,
                false,
                0,
                self.active_inst_span,
            );
            arr_ptr = .{ .alloc_id = arr_alloc, .byte_offset = 0 };
            for (0..field_count) |fi| {
                const elem_ptr = try self.advanceSymbolicPtr(arr_ptr, @as(u64, @intCast(fi)) * fi_lay.byte_size);
                try self.writeFieldInfoAt(elem_ptr, fi_ty, unwrapped, @intCast(fi));
            }
            self.sealSnapshot(arr_ptr);
        }
        const slice_slot = try self.makeFatSliceSlot(fi_ref_slice_ty, arr_ptr, field_count);
        const snap = try self.allocSnapshotForType(si_ty, true);
        try self.writeCompositeFieldSlot(snap, si_ty, 0, slice_slot);
        try self.writeCompositeFieldSlot(snap, si_ty, 1, .{ .scalar_u64 = @intFromBool(is_repr_c) });
        try self.writeCompositeFieldSlot(snap, si_ty, 2, .{ .scalar_u64 = 1 });
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Writes a single `VariantInfo` record into `dst_ptr` (`variant_info_ty`) for `variant_ordinal` of `owner_ty`.
    fn writeVariantInfoAt(
        self: *MirVm,
        dst_ptr: SymbolicPtr,
        variant_info_ty: TypeId,
        owner_ty: TypeId,
        variant_ordinal: u32,
    ) VmEvalError!void {
        const fi_ty = self.lookupVmMetaMirrorType("FieldInfo");
        const fi_slice_ty = self.pool.internSlice(fi_ty, false) catch return error.OutOfMemory;
        const fi_ref_slice_ty = self.pool.internRef(fi_slice_ty, false) catch return error.OutOfMemory;

        const unwrapped_owner = self.pool.unwrapUnderlyingType(owner_ty);
        const owner_node = self.pool.getNode(unwrapped_owner);
        var v_name_id: SymbolId = .empty;
        var v_pay_ty: TypeId = .unit_ty;
        var v_discrim: i128 = @as(i128, variant_ordinal);
        var var_sym_idx: SymbolIndex = .none;
        if (owner_node.tag == .enum_ty) {
            const en_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(owner_node.rhs)).*;
            if (!en_sym.target_scope.isNone()) {
                const subst = type_system.NominalTypeSubst.init(self.pool, self.sym_table, unwrapped_owner);
                var ord: u32 = 0;
                for (self.sym_table.getScopeMembers(en_sym.target_scope)) |mem_idx| {
                    const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                    if (mem_sym.kind != .enum_variant_sym) continue;
                    if (ord == variant_ordinal) {
                        var_sym_idx = mem_idx;
                        v_name_id = mem_sym.name;
                        v_pay_ty = subst.applyMut(self.allocator, self.pool, mem_sym.type_id) catch
                            subst.lookupExisting(self.pool, mem_sym.type_id);
                        if (self.pool.getEnumVariantDiscriminant(unwrapped_owner, variant_ordinal)) |explicit_d| {
                            v_discrim = explicit_d;
                        }
                        break;
                    }
                    ord += 1;
                }
            }
        }
        const name_bytes = self.interner.get(v_name_id);
        const name_slot = try self.makeFatSliceSlot(
            .str_ty,
            .{ .alloc_id = ComptimeAllocId.fromStringId(v_name_id), .byte_offset = 0 },
            name_bytes.len,
        );
        const fi_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            fi_ty,
            self.options.target_layout,
        );
        const unw_pay = self.pool.unwrapUnderlyingType(v_pay_ty);
        const owner_sum_lay = type_system.computeSumMemoryLayout(
            self.pool,
            self.sym_table,
            unwrapped_owner,
            self.options.target_layout,
        );
        var variant_kind_ord: u32 = 0; // `0 = Unit, 1 = Tuple, 2 = Struct`
        var fields_ptr = SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 };
        var fields_len: u32 = 0;
        if (!var_sym_idx.isNone() and !self.sym_table.getSymbol(var_sym_idx).target_scope.isNone()) {
            const var_scope = self.sym_table.getSymbol(var_sym_idx).target_scope;
            const subst = type_system.NominalTypeSubst.init(self.pool, self.sym_table, unwrapped_owner);
            for (self.sym_table.getScopeMembers(var_scope)) |f_idx| {
                if (self.sym_table.getSymbol(f_idx).kind == .field_sym) fields_len += 1;
            }
            if (fields_len > 0) variant_kind_ord = 2;
            if (fields_len > 0 and fi_lay.byte_size > 0) {
                const f_alloc = try self.allocMemory(
                    @as(u64, fields_len) * fi_lay.byte_size,
                    fi_lay.align_log2,
                    true,
                    false,
                    false,
                    0,
                    self.active_inst_span,
                );
                fields_ptr = .{ .alloc_id = f_alloc, .byte_offset = 0 };
                var f_ord: u32 = 0;
                for (self.sym_table.getScopeMembers(var_scope)) |f_idx| {
                    const f_sym = self.sym_table.getSymbol(f_idx).*;
                    if (f_sym.kind != .field_sym) continue;
                    const elem_ptr = try self.advanceSymbolicPtr(fields_ptr, @as(u64, f_ord) * fi_lay.byte_size);
                    const f_name_bytes = self.interner.get(f_sym.name);
                    const f_name_slot = try self.makeFatSliceSlot(
                        .str_ty,
                        .{ .alloc_id = ComptimeAllocId.fromStringId(f_sym.name), .byte_offset = 0 },
                        f_name_bytes.len,
                    );
                    const f_ty = subst.applyMut(self.allocator, self.pool, f_sym.type_id) catch
                        subst.lookupExisting(self.pool, f_sym.type_id);
                    const f_ty_id_slot = try self.materializeMetaIdSlot(f_ty);
                    const f_off: u64 = if (self.pool.getNode(unw_pay).tag == .tuple_ty)
                        (type_system.computeTupleElemOffset(
                            self.pool,
                            self.sym_table,
                            unw_pay,
                            f_ord,
                            self.options.target_layout,
                        ) orelse 0)
                    else
                        0;
                    const f_is_pub = f_sym.flags.is_pub or f_sym.visibility == .public;
                    const f_has_def = f_sym.sym_extra_flags.has_field_default;
                    const encoded_owner: u64 = 0x8000_0000 | @as(u64, var_sym_idx.asInt());
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 0, .{ .scalar_u64 = f_ord });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 1, f_name_slot);
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 2, f_ty_id_slot);
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 3, .{ .scalar_u64 = f_off });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 4, .{ .scalar_u64 = @intFromBool(f_is_pub) });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 5, .{ .scalar_u64 = @intFromBool(f_has_def) });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 6, .{ .scalar_u64 = encoded_owner });
                    f_ord += 1;
                }
                self.sealSnapshot(fields_ptr);
            }
        } else if (unw_pay != .unit_ty) {
            variant_kind_ord = 1;
            const arity = self.countVariantPayloadFieldArity(var_sym_idx, unw_pay);
            var single_elem_buf: [1]u32 = .{v_pay_ty.toU32()};
            const tuple_elems: []const u32 = if (arity > 1 and self.pool.getNode(unw_pay).tag == .tuple_ty)
                self.pool.getTupleElements(unw_pay)
            else
                single_elem_buf[0..1];
            fields_len = @intCast(tuple_elems.len);
            if (fields_len > 0 and fi_lay.byte_size > 0) {
                const f_alloc = try self.allocMemory(
                    @as(u64, fields_len) * fi_lay.byte_size,
                    fi_lay.align_log2,
                    true,
                    false,
                    false,
                    0,
                    self.active_inst_span,
                );
                fields_ptr = .{ .alloc_id = f_alloc, .byte_offset = 0 };
                for (tuple_elems, 0..) |raw_elem_ty, ti| {
                    var idx_name_buf: [16]u8 = undefined;
                    const idx_name_slice = std.fmt.bufPrint(&idx_name_buf, "{d}", .{ti}) catch "0";
                    const idx_name_id = self.interner.intern(idx_name_slice) catch return error.OutOfMemory;
                    const idx_name_slot = try self.makeFatSliceSlot(
                        .str_ty,
                        .{ .alloc_id = ComptimeAllocId.fromStringId(idx_name_id), .byte_offset = 0 },
                        idx_name_slice.len,
                    );
                    const elem_ptr = try self.advanceSymbolicPtr(fields_ptr, @as(u64, @intCast(ti)) * fi_lay.byte_size);
                    const elem_ty_id_slot = try self.materializeMetaIdSlot(TypeId.fromInt(raw_elem_ty));
                    const elem_off: u64 = if (arity > 1 and self.pool.getNode(unw_pay).tag == .tuple_ty)
                        (type_system.computeTupleElemOffset(
                            self.pool,
                            self.sym_table,
                            unw_pay,
                            @intCast(ti),
                            self.options.target_layout,
                        ) orelse 0)
                    else
                        0;
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 0, .{ .scalar_u64 = @intCast(ti) });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 1, idx_name_slot);
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 2, elem_ty_id_slot);
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 3, .{ .scalar_u64 = elem_off });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 4, .{ .scalar_u64 = 1 });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 5, .{ .scalar_u64 = 0 });
                    try self.writeCompositeFieldSlot(elem_ptr, fi_ty, 6, .{ .scalar_u64 = 0 });
                }
                self.sealSnapshot(fields_ptr);
            }
        }
        const fields_slot = try self.makeFatSliceSlot(fi_ref_slice_ty, fields_ptr, fields_len);
        const vk_ty = self.lookupVmMetaMirrorType("VariantKind");
        const vk_slot: RegSlot = if (!vk_ty.isError()) blk_vk: {
            const vk_snap = try self.allocSnapshotForType(vk_ty, true);
            try self.writeSumDiscriminantAt(vk_snap, vk_ty, variant_kind_ord);
            self.sealSnapshot(vk_snap);
            break :blk_vk .{ .sym_ptr = vk_snap };
        } else .{ .scalar_u64 = variant_kind_ord };
        const pay_id_slot = try self.materializeMetaIdSlot(v_pay_ty);
        const pay_offset: u64 = if (unw_pay == .unit_ty) 0 else owner_sum_lay.payload_offset;
        const discrim_slot = try self.makeIntSlot(.i128_ty, @bitCast(v_discrim));
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 0, .{ .scalar_u64 = variant_ordinal });
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 1, name_slot);
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 2, discrim_slot);
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 3, vk_slot);
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 4, pay_id_slot);
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 5, .{ .scalar_u64 = pay_offset });
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 6, fields_slot);
        try self.writeCompositeFieldSlot(dst_ptr, variant_info_ty, 7, .{ .scalar_u64 = unwrapped_owner.toU32() });
    }

    /// Materializes a standalone `VariantInfo` snapshot slot for `variant_ordinal` of `owner_ty`.
    fn materializeSingleVariantInfoSlot(
        self: *MirVm,
        owner_ty: TypeId,
        variant_ordinal: u32,
        expected_ty: TypeId,
    ) VmEvalError!RegSlot {
        const vi_ty = if (!expected_ty.isError()) expected_ty else self.lookupVmMetaMirrorType("VariantInfo");
        if (vi_ty.isError()) return .{ .sym_ptr = SymbolicPtr.NULL };
        const snap = try self.allocSnapshotForType(vi_ty, true);
        try self.writeVariantInfoAt(snap, vi_ty, owner_ty, variant_ordinal);
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Materializes an `EnumInfo` snapshot slot (all 8 `ADR-26C` fields, including `&[VariantInfo]`) for `target_ty`.
    fn materializeEnumInfoSlot(self: *MirVm, target_ty: TypeId, expected_ty: TypeId) VmEvalError!RegSlot {
        const ei_ty = if (!expected_ty.isError()) expected_ty else self.lookupVmMetaMirrorType("EnumInfo");
        const vi_ty = self.lookupVmMetaMirrorType("VariantInfo");
        const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
        if (ei_ty.isError() or vi_ty.isError() or meta_id_ty.isError()) return .{ .sym_ptr = SymbolicPtr.NULL };
        const opt_meta_ty = self.pool.internOptional(meta_id_ty) catch return error.OutOfMemory;
        const vi_slice_ty = self.pool.internSlice(vi_ty, false) catch return error.OutOfMemory;
        const vi_ref_slice_ty = self.pool.internRef(vi_slice_ty, false) catch return error.OutOfMemory;

        const unwrapped = self.pool.unwrapUnderlyingType(target_ty);
        const node = self.pool.getNode(unwrapped);
        var variant_count: u32 = 0;
        var is_repr_c = false;
        const sum_lay = type_system.computeSumMemoryLayout(
            self.pool,
            self.sym_table,
            unwrapped,
            self.options.target_layout,
        );
        var maybe_tag_ty: ?TypeId = null;
        var tag_byte_size: u64 = 0;
        const tag_byte_offset: u64 = 0;
        var max_payload_offset: u64 = 0;
        if (node.tag == .enum_ty) {
            const en_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(node.rhs)).*;
            is_repr_c = en_sym.contract_flags.is_repr_c;
            if (!en_sym.target_scope.isNone()) {
                for (self.sym_table.getScopeMembers(en_sym.target_scope)) |mem_idx| {
                    if (self.sym_table.getSymbol(mem_idx).kind == .enum_variant_sym) variant_count += 1;
                }
            }
            if (self.pool.getEnumBackingIntType(unwrapped)) |backing_ty| {
                const unw_back = self.pool.unwrapUnderlyingType(backing_ty);
                maybe_tag_ty = unw_back;
                tag_byte_size = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    unw_back,
                    self.options.target_layout,
                ).byte_size;
            } else {
                max_payload_offset = sum_lay.payload_offset;
                if (sum_lay.repr == .explicit_tag and sum_lay.tag_bytes > 0 and variant_count > 1) {
                    tag_byte_size = sum_lay.tag_bytes;
                    maybe_tag_ty = switch (sum_lay.tag_bytes) {
                        1 => .u8_ty,
                        2 => .u16_ty,
                        4 => .u32_ty,
                        8 => .u64_ty,
                        else => .u32_ty,
                    };
                }
            }
        }
        const is_niche_optimized = sum_lay.repr == .niche_single;
        const is_linear = type_system.classifyOwnershipTier(self.pool, self.sym_table, unwrapped) == .linear_tier;

        const vi_lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            vi_ty,
            self.options.target_layout,
        );
        var arr_ptr = SymbolicPtr{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 };
        if (variant_count > 0 and vi_lay.byte_size > 0) {
            const arr_alloc = try self.allocMemory(
                @as(u64, variant_count) * vi_lay.byte_size,
                vi_lay.align_log2,
                true,
                false,
                false,
                0,
                self.active_inst_span,
            );
            arr_ptr = .{ .alloc_id = arr_alloc, .byte_offset = 0 };
            for (0..variant_count) |vi| {
                const elem_ptr = try self.advanceSymbolicPtr(arr_ptr, @as(u64, @intCast(vi)) * vi_lay.byte_size);
                try self.writeVariantInfoAt(elem_ptr, vi_ty, unwrapped, @intCast(vi));
            }
            self.sealSnapshot(arr_ptr);
        }

        const opt_tag_snap = try self.allocSnapshotForType(opt_meta_ty, true);
        if (maybe_tag_ty) |concrete_tag_ty| {
            const tag_mid_slot = try self.materializeMetaIdSlot(concrete_tag_ty);
            const opt_sum = computeSumTypeTagAndPayloadLayout(
                self.pool,
                self.sym_table,
                opt_meta_ty,
                self.options.target_layout,
            );
            try self.writeSumDiscriminantAt(opt_tag_snap, opt_meta_ty, 1);
            try self.storeTypedSlotToMemory(
                try self.advanceSymbolicPtr(opt_tag_snap, opt_sum.payload_offset),
                meta_id_ty,
                tag_mid_slot,
            );
        } else {
            try self.writeSumDiscriminantAt(opt_tag_snap, opt_meta_ty, 0);
        }
        self.sealSnapshot(opt_tag_snap);

        const slice_slot = try self.makeFatSliceSlot(vi_ref_slice_ty, arr_ptr, variant_count);
        const snap = try self.allocSnapshotForType(ei_ty, true);
        try self.writeCompositeFieldSlot(snap, ei_ty, 0, .{ .sym_ptr = opt_tag_snap });
        try self.writeCompositeFieldSlot(snap, ei_ty, 1, .{ .scalar_u64 = tag_byte_size });
        try self.writeCompositeFieldSlot(snap, ei_ty, 2, .{ .scalar_u64 = tag_byte_offset });
        try self.writeCompositeFieldSlot(snap, ei_ty, 3, .{ .scalar_u64 = max_payload_offset });
        try self.writeCompositeFieldSlot(snap, ei_ty, 4, slice_slot);
        try self.writeCompositeFieldSlot(snap, ei_ty, 5, .{ .scalar_u64 = @intFromBool(is_niche_optimized) });
        try self.writeCompositeFieldSlot(snap, ei_ty, 6, .{ .scalar_u64 = @intFromBool(is_repr_c) });
        try self.writeCompositeFieldSlot(snap, ei_ty, 7, .{ .scalar_u64 = @intFromBool(is_linear) });
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Materializes a complete `TypeInfo` snapshot slot (including `TypeKind`) for `target_ty` (`STD-04` Trap 1C).
    fn materializeTypeInfoSlot(self: *MirVm, target_ty: TypeId, expected_ty: TypeId) VmEvalError!RegSlot {
        const ti_ty = if (!expected_ty.isError()) expected_ty else self.lookupVmMetaMirrorType("TypeInfo");
        const tk_ty = self.lookupVmMetaMirrorType("TypeKind");
        const pk_ty = self.lookupVmMetaMirrorType("PrimKind");
        if (ti_ty.isError() or tk_ty.isError() or pk_ty.isError()) return .{ .sym_ptr = SymbolicPtr.NULL };

        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            target_ty,
            self.options.target_layout,
        );
        const rendered = formatCanonicalTypeName(
            self.allocator,
            self.pool,
            self.sym_table,
            target_ty,
        ) catch return error.OutOfMemory;
        defer self.allocator.free(rendered);
        const name_id = self.interner.intern(rendered) catch return error.OutOfMemory;
        const name_slot = try self.makeFatSliceSlot(
            .str_ty,
            .{ .alloc_id = ComptimeAllocId.fromStringId(name_id), .byte_offset = 0 },
            rendered.len,
        );
        const id_slot = try self.materializeMetaIdSlot(target_ty);
        const is_copy = type_system.classifyOwnershipTier(self.pool, self.sym_table, target_ty) == .copy_tier;

        // Materialize `TypeKind` tagged union (`tk_ty`):
        const tk_snap = try self.allocSnapshotForType(tk_ty, true);
        const tk_sum = computeSumTypeTagAndPayloadLayout(
            self.pool,
            self.sym_table,
            tk_ty,
            self.options.target_layout,
        );
        const tk_pay_ptr = try self.advanceSymbolicPtr(tk_snap, tk_sum.payload_offset);
        const unwrapped = self.pool.unwrapUnderlyingType(target_ty);
        if (hir.primKindOrdinalForType(unwrapped)) |prim_ord| {
            const pk_snap = try self.allocSnapshotForType(pk_ty, true);
            try self.writeSumDiscriminantAt(pk_snap, pk_ty, prim_ord);
            self.sealSnapshot(pk_snap);
            try self.writeSumDiscriminantAt(tk_snap, tk_ty, 0);
            try self.storeTypedSlotToMemory(tk_pay_ptr, pk_ty, .{ .sym_ptr = pk_snap });
        } else {
            const node = self.pool.getNode(unwrapped);
            switch (node.tag) {
                .struct_ty => {
                    const si_ty = self.lookupVmMetaMirrorType("StructInfo");
                    const si_slot = try self.materializeStructInfoSlot(unwrapped, si_ty);
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 1);
                    try self.storeTypedSlotToMemory(tk_pay_ptr, si_ty, si_slot);
                },
                .enum_ty => {
                    const ei_ty = self.lookupVmMetaMirrorType("EnumInfo");
                    const ei_slot = try self.materializeEnumInfoSlot(unwrapped, ei_ty);
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 2);
                    try self.storeTypedSlotToMemory(tk_pay_ptr, ei_ty, ei_slot);
                },
                .array_ty, .soa_array_ty => {
                    const tup_ty = resolveVariantPayloadType(self.pool, self.sym_table, tk_ty, 3);
                    const elem_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                    const arr_len: u64 = node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 3);
                    try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 0, elem_mid);
                    try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 1, .{ .scalar_u64 = arr_len });
                },
                .slice_ty => {
                    const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
                    const elem_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 4);
                    try self.storeTypedSlotToMemory(tk_pay_ptr, meta_id_ty, elem_mid);
                },
                .optional_ty => {
                    const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
                    const inner_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 5);
                    try self.storeTypedSlotToMemory(tk_pay_ptr, meta_id_ty, inner_mid);
                },
                .result_ty => {
                    const tup_ty = resolveVariantPayloadType(self.pool, self.sym_table, tk_ty, 6);
                    const ok_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                    const err_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.rhs));
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 6);
                    try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 0, ok_mid);
                    try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 1, err_mid);
                },
                .ref_ty, .mut_ref_ty, .raw_ptr_ty => {
                    const pointee = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                    const p_node = self.pool.getNode(pointee);
                    if (p_node.tag == .slice_ty) {
                        const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
                        const elem_mid = try self.materializeMetaIdSlot(TypeId.fromInt(p_node.lhs));
                        try self.writeSumDiscriminantAt(tk_snap, tk_ty, 4);
                        try self.storeTypedSlotToMemory(tk_pay_ptr, meta_id_ty, elem_mid);
                    } else if (p_node.tag == .soa_slice_ty) {
                        const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
                        const elem_mid = try self.materializeMetaIdSlot(TypeId.fromInt(p_node.lhs));
                        try self.writeSumDiscriminantAt(tk_snap, tk_ty, 8);
                        try self.storeTypedSlotToMemory(tk_pay_ptr, meta_id_ty, elem_mid);
                    } else {
                        const tup_ty = resolveVariantPayloadType(self.pool, self.sym_table, tk_ty, 7);
                        const pt_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                        const is_mut = node.tag == .mut_ref_ty or (node.tag == .raw_ptr_ty and node.rhs != 0);
                        try self.writeSumDiscriminantAt(tk_snap, tk_ty, 7);
                        try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 0, pt_mid);
                        try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 1, .{ .scalar_u64 = @intFromBool(is_mut) });
                    }
                },
                .soa_slice_ty, .soa_vec_ty => {
                    const meta_id_ty = self.lookupVmMetaMirrorType("MetaTypeId");
                    const elem_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 8);
                    try self.storeTypedSlotToMemory(tk_pay_ptr, meta_id_ty, elem_mid);
                },
                .bit_field_ty => {
                    const tup_ty = resolveVariantPayloadType(self.pool, self.sym_table, tk_ty, 9);
                    const back_mid = try self.materializeMetaIdSlot(TypeId.fromInt(node.lhs));
                    const bits_u16 = type_system.getTargetPrimitiveIntBits(
                        self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs)),
                        self.options.target_layout,
                    ) orelse 0;
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 9);
                    try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 0, back_mid);
                    try self.writeCompositeFieldSlot(tk_pay_ptr, tup_ty, 1, .{ .scalar_u64 = bits_u16 });
                },
                else => {
                    const pk_snap = try self.allocSnapshotForType(pk_ty, true);
                    try self.writeSumDiscriminantAt(pk_snap, pk_ty, 17); // `Unit` fallback
                    self.sealSnapshot(pk_snap);
                    try self.writeSumDiscriminantAt(tk_snap, tk_ty, 0);
                    try self.storeTypedSlotToMemory(tk_pay_ptr, pk_ty, .{ .sym_ptr = pk_snap });
                },
            }
        }
        self.sealSnapshot(tk_snap);

        const snap = try self.allocSnapshotForType(ti_ty, true);
        try self.writeCompositeFieldSlot(snap, ti_ty, 0, id_slot);
        try self.writeCompositeFieldSlot(snap, ti_ty, 1, name_slot);
        try self.writeCompositeFieldSlot(snap, ti_ty, 2, name_slot);
        try self.writeCompositeFieldSlot(snap, ti_ty, 3, .{ .scalar_u64 = lay.byte_size });
        try self.writeCompositeFieldSlot(snap, ti_ty, 4, .{ .scalar_u64 = lay.align_bytes });
        try self.writeCompositeFieldSlot(snap, ti_ty, 5, .{ .sym_ptr = tk_snap });
        try self.writeCompositeFieldSlot(snap, ti_ty, 6, .{ .scalar_u64 = @intFromBool(is_copy) });
        self.sealSnapshot(snap);
        return .{ .sym_ptr = snap };
    }

    /// Converts an `AttrArgValue` into a runtime/comptime `RegSlot` for `field_ty` inside `MirVm`.
    fn attrArgValueToSlot(self: *MirVm, arg_val: AttrArgValue, field_ty: TypeId) VmEvalError!RegSlot {
        const unwrapped = self.pool.unwrapUnderlyingType(field_ty);
        const f_node = self.pool.getNode(unwrapped);
        if (f_node.tag == .optional_ty and arg_val != .none_opt) {
            const inner_ty = TypeId.fromInt(f_node.lhs);
            const inner_slot = try self.attrArgValueToSlot(arg_val, inner_ty);
            const opt_snap = try self.allocSnapshotForType(unwrapped, true);
            const sum_info = computeSumTypeTagAndPayloadLayout(
                self.pool,
                self.sym_table,
                unwrapped,
                self.options.target_layout,
            );
            try self.writeSumDiscriminantAt(opt_snap, unwrapped, 1);
            try self.storeTypedSlotToMemory(
                try self.advanceSymbolicPtr(opt_snap, sum_info.payload_offset),
                inner_ty,
                inner_slot,
            );
            self.sealSnapshot(opt_snap);
            return .{ .sym_ptr = opt_snap };
        }
        return switch (arg_val) {
            .bool_val => |flag| .{ .scalar_u64 = @intFromBool(flag) },
            .char_val => |cp| .{ .scalar_u64 = cp },
            .int_val => |iv| self.makeIntSlot(unwrapped, @bitCast(iv)),
            .float_val => |fv| if (unwrapped == .f32_ty) packF32Slot(@floatCast(fv)) else .{ .scalar_f64 = canonicalizeF64(fv) },
            .str_val => |sym_id| blk_s: {
                const raw = self.interner.get(sym_id);
                break :blk_s try self.makeFatSliceSlot(
                    .str_ty,
                    .{ .alloc_id = ComptimeAllocId.fromStringId(sym_id), .byte_offset = 0 },
                    raw.len,
                );
            },
            .enum_tag => |tag_ord| blk_e: {
                const snap = try self.allocSnapshotForType(unwrapped, true);
                try self.writeSumDiscriminantAt(snap, unwrapped, tag_ord);
                self.sealSnapshot(snap);
                break :blk_e .{ .sym_ptr = snap };
            },
            .none_opt => blk_n: {
                if (unwrapped == .bool_ty or unwrapped == .char_ty) break :blk_n .{ .scalar_u64 = 0 };
                if (unwrapped == .f32_ty) break :blk_n packF32Slot(0.0);
                if (unwrapped == .f64_ty) break :blk_n .{ .scalar_f64 = 0.0 };
                if (unwrapped == .str_ty or f_node.tag == .ref_ty or f_node.tag == .slice_ty) {
                    break :blk_n try self.makeFatSliceSlot(
                        unwrapped,
                        .{ .alloc_id = self.dangling_empty_alloc, .byte_offset = 0 },
                        0,
                    );
                }
                if (f_node.tag == .primitive) break :blk_n self.makeIntSlot(unwrapped, 0);
                const snap = try self.allocSnapshotForType(unwrapped, true);
                try self.writeSumDiscriminantAt(snap, unwrapped, 0);
                self.sealSnapshot(snap);
                break :blk_n .{ .sym_ptr = snap };
            },
        };
    }

    /// Evaluates `{TypeInfo,FieldInfo,VariantInfo}.get_attr[A](&self) -> A?` into an `Option[A]` `RegSlot` (`STD-04`).
    fn evalReflGetAttrSlot(
        self: *MirVm,
        schema_ty: TypeId,
        recv_kind: u32,
        recv_ptr: SymbolicPtr,
        opt_res_ty: TypeId,
    ) VmEvalError!RegSlot {
        const opt_ty = if (!opt_res_ty.isError())
            opt_res_ty
        else
            (self.pool.internOptional(schema_ty) catch return error.OutOfMemory);
        const opt_snap = try self.allocSnapshotForType(opt_ty, true);

        var target_ty: TypeId = .err_ty;
        var encoded_var_sym: SymbolIndex = .none;
        var member_ord: u32 = hir.CONTAINER_ATTR_ORDINAL;
        if (recv_kind == 0) {
            const ti_ty = self.lookupVmMetaMirrorType("TypeInfo");
            const id_off: u64 = if (!ti_ty.isError())
                if (computeCompositeFieldOffsetAndType(self.pool, self.sym_table, ti_ty, 0, self.options.target_layout)) |id_f|
                    id_f.byte_offset
                else
                    0
            else
                0;
            const raw_id_slot = try self.loadTypedSlotFromMemory(try self.advanceSymbolicPtr(recv_ptr, id_off), .u32_ty);
            target_ty = TypeId.fromInt(@truncate(raw_id_slot.scalar_u64));
            member_ord = hir.CONTAINER_ATTR_ORDINAL;
        } else if (recv_kind == 1) {
            const fi_ty = self.lookupVmMetaMirrorType("FieldInfo");
            if (!fi_ty.isError()) {
                if (computeCompositeFieldOffsetAndType(self.pool, self.sym_table, fi_ty, 0, self.options.target_layout)) |ord_f| {
                    const ord_s = try self.loadTypedSlotFromMemory(try self.advanceSymbolicPtr(recv_ptr, ord_f.byte_offset), .u32_ty);
                    member_ord = @truncate(ord_s.scalar_u64);
                }
                if (computeCompositeFieldOffsetAndType(self.pool, self.sym_table, fi_ty, 6, self.options.target_layout)) |own_f| {
                    const own_s = try self.loadTypedSlotFromMemory(try self.advanceSymbolicPtr(recv_ptr, own_f.byte_offset), .u32_ty);
                    const raw_own: u32 = @truncate(own_s.scalar_u64);
                    if ((raw_own & 0x8000_0000) != 0) {
                        encoded_var_sym = SymbolIndex.fromInt(raw_own & 0x7FFF_FFFF);
                    } else {
                        target_ty = TypeId.fromInt(raw_own);
                    }
                }
            }
        } else {
            const vi_ty = self.lookupVmMetaMirrorType("VariantInfo");
            if (!vi_ty.isError()) {
                if (computeCompositeFieldOffsetAndType(self.pool, self.sym_table, vi_ty, 0, self.options.target_layout)) |ord_f| {
                    const ord_s = try self.loadTypedSlotFromMemory(try self.advanceSymbolicPtr(recv_ptr, ord_f.byte_offset), .u32_ty);
                    member_ord = @truncate(ord_s.scalar_u64);
                }
                if (computeCompositeFieldOffsetAndType(self.pool, self.sym_table, vi_ty, 7, self.options.target_layout)) |own_f| {
                    const own_s = try self.loadTypedSlotFromMemory(try self.advanceSymbolicPtr(recv_ptr, own_f.byte_offset), .u32_ty);
                    target_ty = TypeId.fromInt(@truncate(own_s.scalar_u64));
                }
            }
        }

        var target_sym: SymbolIndex = .none;
        if (!encoded_var_sym.isNone() and encoded_var_sym.asInt() < self.sym_table.symbols.items.len) {
            var live_var_idx = encoded_var_sym;
            const raw_def = self.sym_table.getSymbol(live_var_idx).def_id;
            if (!raw_def.isNone()) {
                if (self.sym_table.def_to_symbol.get(raw_def.asInt())) |live_idx| {
                    live_var_idx = live_idx;
                }
            }
            const var_sym = self.sym_table.getSymbol(live_var_idx).*;
            if (!var_sym.target_scope.isNone()) {
                var ord: u32 = 0;
                for (self.sym_table.getScopeMembers(var_sym.target_scope)) |mem_idx| {
                    if (self.sym_table.getSymbol(mem_idx).kind != .field_sym) continue;
                    if (ord == member_ord) {
                        target_sym = mem_idx;
                        break;
                    }
                    ord += 1;
                }
            }
        } else {
            const nom_node = self.pool.getNode(self.pool.unwrapUnderlyingType(target_ty));
            if (nom_node.tag == .struct_ty or nom_node.tag == .enum_ty or
                nom_node.tag == .union_ty or nom_node.tag == .bit_field_ty)
            {
                var container_sym_idx = SymbolIndex.fromInt(nom_node.rhs);
                if (!container_sym_idx.isNone() and container_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                    const raw_def = self.sym_table.getSymbol(container_sym_idx).def_id;
                    if (!raw_def.isNone()) {
                        if (self.sym_table.def_to_symbol.get(raw_def.asInt())) |live_idx| {
                            container_sym_idx = live_idx;
                        }
                    }
                }
                if (!container_sym_idx.isNone() and container_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                    if (member_ord == hir.CONTAINER_ATTR_ORDINAL) {
                        target_sym = container_sym_idx;
                    } else {
                        const nom_sym = self.sym_table.getSymbol(container_sym_idx).*;
                        if (!nom_sym.target_scope.isNone()) {
                            var ord: u32 = 0;
                            for (self.sym_table.getScopeMembers(nom_sym.target_scope)) |mem_idx| {
                                const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                                if (mem_sym.kind != .field_sym and mem_sym.kind != .enum_variant_sym) continue;
                                if (ord == member_ord) {
                                    target_sym = mem_idx;
                                    break;
                                }
                                ord += 1;
                            }
                        }
                    }
                }
            }
        }

        if (!target_sym.isNone()) {
            const decl_fid = self.sym_table.getSymbol(target_sym).decl_span.file_id;
            var attrs_slice: []const type_system.AttrInstance = &.{};
            if (self.options.compiler_db) |db| {
                if (!decl_fid.isNone()) {
                    attrs_slice = db.getFileAttrInstances(decl_fid) catch |err| return self.mapDbQueryError(err);
                    if (db.source_inputs.contains(decl_fid.asInt())) {
                        try self.recordObservedQueryDep(query_db.QueryKey.forFile(.resolve_signatures, decl_fid));
                    }
                }
            }
            const unwrapped_schema = self.pool.unwrapUnderlyingType(schema_ty);
            const schema_rec_q = self.pool.getNode(unwrapped_schema);
            const query_schema_def: DefId = if (schema_rec_q.tag == .struct_ty) blk_qsd: {
                const q_idx = SymbolIndex.fromInt(schema_rec_q.rhs);
                break :blk_qsd if (!q_idx.isNone() and q_idx.asInt() < self.sym_table.symbols.items.len)
                    self.sym_table.getSymbol(q_idx).def_id
                else
                    .NONE;
            } else .NONE;
            for (attrs_slice) |attr_inst| {
                const inst_schema = self.pool.unwrapUnderlyingType(attr_inst.schema_type_id);
                const is_same_schema = if (inst_schema == unwrapped_schema)
                    !inst_schema.isError()
                else if (!inst_schema.isError() and !query_schema_def.isNone() and
                    self.pool.getNode(inst_schema).tag == .struct_ty)
                blk_isd: {
                    const i_idx = SymbolIndex.fromInt(self.pool.getNode(inst_schema).rhs);
                    break :blk_isd !i_idx.isNone() and i_idx.asInt() < self.sym_table.symbols.items.len and
                        self.sym_table.getSymbol(i_idx).def_id == query_schema_def;
                } else false;
                if (attr_inst.target_symbol == target_sym and is_same_schema) {
                    const schema_snap = try self.allocSnapshotForType(unwrapped_schema, true);
                    const schema_rec = self.pool.getNode(unwrapped_schema);
                    if (schema_rec.tag == .struct_ty) {
                        var schema_sym_idx = SymbolIndex.fromInt(schema_rec.rhs);
                        if (!schema_sym_idx.isNone() and schema_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                            const raw_schema = self.sym_table.getSymbol(schema_sym_idx).*;
                            if (!raw_schema.def_id.isNone() and raw_schema.owner_def_id.isNone()) {
                                if (self.sym_table.def_to_symbol.get(raw_schema.def_id.asInt())) |live_schema| {
                                    schema_sym_idx = live_schema;
                                }
                            }
                        }
                        const schema_sym = self.sym_table.getSymbol(schema_sym_idx).*;
                        if (!schema_sym.target_scope.isNone()) {
                            var f_ord: u32 = 0;
                            for (self.sym_table.getScopeMembers(schema_sym.target_scope)) |sf_idx| {
                                const sf_sym = self.sym_table.getSymbol(sf_idx).*;
                                if (sf_sym.kind != .field_sym) continue;
                                var matched_val: AttrArgValue = .none_opt;
                                var has_matched = false;
                                for (attr_inst.fields) |init_f| {
                                    if (init_f.field_ordinal == f_ord) {
                                        matched_val = init_f.value;
                                        has_matched = true;
                                        break;
                                    }
                                }
                                const f_slot = if (has_matched)
                                    try self.attrArgValueToSlot(matched_val, sf_sym.type_id)
                                else
                                    try self.attrArgValueToSlot(.none_opt, sf_sym.type_id);
                                try self.writeCompositeFieldSlot(schema_snap, unwrapped_schema, f_ord, f_slot);
                                f_ord += 1;
                            }
                        }
                    }
                    self.sealSnapshot(schema_snap);
                    const sum_info = computeSumTypeTagAndPayloadLayout(
                        self.pool,
                        self.sym_table,
                        opt_ty,
                        self.options.target_layout,
                    );
                    try self.writeSumDiscriminantAt(opt_snap, opt_ty, 1);
                    try self.storeTypedSlotToMemory(
                        try self.advanceSymbolicPtr(opt_snap, sum_info.payload_offset),
                        unwrapped_schema,
                        .{ .sym_ptr = schema_snap },
                    );
                    self.sealSnapshot(opt_snap);
                    return .{ .sym_ptr = opt_snap };
                }
            }
        }

        try self.writeSumDiscriminantAt(opt_snap, opt_ty, 0);
        self.sealSnapshot(opt_snap);
        return .{ .sym_ptr = opt_snap };
    }

    /// Evaluates any of the 9 `DR-05` §3.3 reflection intrinsics directly inside `MirVm`.
    pub fn evalReflectionIntrinsic(
        self: *MirVm,
        intrinsic_kind: IntrinsicKind,
        type_args: []const TypeId,
        value_args: []const RegSlot,
        attr_instances: []const type_system.AttrInstance,
        out_store: ?*HirStore,
    ) VmEvalError!ComptimeValue {
        switch (intrinsic_kind) {
            .size_of => {
                if (type_args.len < 1) return .{ .int_val = 0 };
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    type_args[0],
                    self.options.target_layout,
                );
                return .{ .int_val = @as(i128, lay.byte_size) };
            },
            .align_of => {
                if (type_args.len < 1) return .{ .int_val = 1 };
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    type_args[0],
                    self.options.target_layout,
                );
                return .{ .int_val = @as(i128, lay.align_bytes) };
            },
            .type_name => {
                if (type_args.len < 1) return .{ .str_val = .empty };
                const rendered = formatCanonicalTypeName(
                    self.allocator,
                    self.pool,
                    self.sym_table,
                    type_args[0],
                ) catch return error.OutOfMemory;
                defer self.allocator.free(rendered);
                const name_id = self.interner.intern(rendered) catch return error.OutOfMemory;
                return .{ .str_val = name_id };
            },
            .type_info, .type_info_id => {
                const target_ty: TypeId = if (intrinsic_kind == .type_info_id) blk_tid: {
                    if (value_args.len < 1) return .unit_val;
                    break :blk_tid TypeId.fromInt(@truncate(value_args[0].scalar_u64));
                } else blk_ti: {
                    if (type_args.len < 1) return .unit_val;
                    break :blk_ti type_args[0];
                };
                const lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    target_ty,
                    self.options.target_layout,
                );
                const rendered = formatCanonicalTypeName(
                    self.allocator,
                    self.pool,
                    self.sym_table,
                    target_ty,
                ) catch return error.OutOfMemory;
                defer self.allocator.free(rendered);
                const name_id = self.interner.intern(rendered) catch return error.OutOfMemory;
                const unwrapped = self.pool.unwrapUnderlyingType(target_ty);
                const rec = self.pool.getNode(unwrapped);
                var owner_def: DefId = .NONE;
                if (rec.tag == .struct_ty or rec.tag == .enum_ty or
                    rec.tag == .union_ty or rec.tag == .bit_field_ty)
                {
                    const sym_idx = SymbolIndex.fromInt(rec.rhs);
                    if (!sym_idx.isNone() and sym_idx.asInt() < self.sym_table.symbols.items.len) {
                        owner_def = self.sym_table.getSymbol(sym_idx).def_id;
                    }
                }
                return .{
                    .type_info_mirror = .{
                        .reflected_ty = target_ty,
                        .size_bytes = lay.byte_size,
                        .align_bytes = lay.align_bytes,
                        .type_name_id = name_id,
                        .owner_def_id = owner_def,
                    },
                };
            },
            .has_field => {
                if (type_args.len < 1 or value_args.len < 1) return .{ .bool_val = false };
                const field_name = try self.readStrSlotBytes(value_args[0]);
                defer self.allocator.free(field_name);
                return .{ .bool_val = self.lookupStructFieldByName(type_args[0], field_name) != null };
            },
            .field => {
                if (type_args.len < 1 or value_args.len < 2) return .unit_val;
                const field_name = try self.readStrSlotBytes(value_args[1]);
                defer self.allocator.free(field_name);

                var base_ty = self.pool.unwrapUnderlyingType(type_args[0]);
                var base_ptr = value_args[0].sym_ptr;
                const ty_node = self.pool.getNode(base_ty);
                if (ty_node.tag == .ref_ty or ty_node.tag == .mut_ref_ty or ty_node.tag == .raw_ptr_ty) {
                    base_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                }
                const f_info = self.lookupStructFieldByName(base_ty, field_name) orelse {
                    return self.failWithTrap(
                        error.ForbiddenOperation,
                        .e0503_forbidden_comptime_operation,
                        "`@field` requested unknown member name during `comptime` evaluation",
                        "unknown `@field` member here",
                        null,
                    );
                };
                base_ptr = try self.advanceSymbolicPtr(base_ptr, f_info.byte_offset);
                const f_slot = try self.loadTypedSlotFromMemory(base_ptr, f_info.field_ty);
                const f_repr = classifyValueRepr(
                    self.pool,
                    self.sym_table,
                    f_info.field_ty,
                    self.options.target_layout,
                );
                return self.slotToComptimeValue(f_info.field_ty, f_repr, f_slot, out_store);
            },
            .implements => {
                if (type_args.len < 2) return .{ .bool_val = false };
                const cand_ty = type_args[0];
                const bound_ty = self.pool.unwrapUnderlyingType(type_args[1]);
                if (bound_ty.isBuiltinGroup() or self.pool.getTag(bound_ty) == .user_group) {
                    const sat = type_system.checkGroupSatisfaction(
                        self.pool,
                        self.sym_table,
                        self.options.target_layout,
                        cand_ty,
                        bound_ty,
                    );
                    return .{ .bool_val = sat != .rejected and sat != .rejected_distinct_without_tilde };
                }
                const trait_node = self.pool.getNode(bound_ty);
                if (trait_node.tag == .trait_ty) {
                    const trait_sym = self.sym_table.getSymbol(SymbolIndex.fromInt(trait_node.rhs));
                    if (self.pool.getFlags(cand_ty).is_secret and
                        (std.mem.eql(u8, trait_sym.name_text, "Debug") or
                            std.mem.eql(u8, trait_sym.name_text, "Display")))
                    {
                        return .{ .bool_val = false };
                    }
                    if (trait_sym.flags.is_builtin) {
                        if (std.mem.eql(u8, trait_sym.name_text, "Copy")) {
                            return .{
                                .bool_val = type_system.classifyOwnershipTier(
                                    self.pool,
                                    self.sym_table,
                                    cand_ty,
                                ) == .copy_tier,
                            };
                        }
                        if (std.mem.eql(u8, trait_sym.name_text, "AutoDrop")) {
                            return .{
                                .bool_val = type_system.classifyOwnershipTier(
                                    self.pool,
                                    self.sym_table,
                                    cand_ty,
                                ) == .auto_drop_tier,
                            };
                        }
                    }
                    const impl_ty = self.pool.unwrapUnderlyingType(cand_ty);
                    const unwrapped_key = (@as(u64, impl_ty.asInt()) << 32) | @as(u64, trait_node.rhs);
                    const raw_key = (@as(u64, cand_ty.asInt()) << 32) | @as(u64, trait_node.rhs);
                    return .{
                        .bool_val = self.sym_table.trait_impl_pairs.contains(unwrapped_key) or
                            self.sym_table.trait_impl_pairs.contains(raw_key),
                    };
                }
                return .{ .bool_val = false };
            },
            .field_attr_lookup => {
                if (type_args.len < 1 or value_args.len < 2) return .unit_val;
                const schema_ty = type_args[0];
                const opt_ty = self.pool.internOptional(schema_ty) catch return error.OutOfMemory;
                const target_ty = TypeId.fromInt(@truncate(value_args[0].scalar_u64));
                const member_ord: u32 = @truncate(value_args[1].scalar_u64);

                const nom_node = self.pool.getNode(self.pool.unwrapUnderlyingType(target_ty));
                if (nom_node.tag != .struct_ty and nom_node.tag != .enum_ty and
                    nom_node.tag != .union_ty and nom_node.tag != .bit_field_ty)
                {
                    return .{
                        .variant = .{
                            .type_id = opt_ty,
                            .tag_ordinal = 0,
                            .payload_const_idx = std.math.maxInt(u32),
                        },
                    };
                }
                var container_sym_idx = SymbolIndex.fromInt(nom_node.rhs);
                if (!container_sym_idx.isNone() and container_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                    const raw_def = self.sym_table.getSymbol(container_sym_idx).def_id;
                    if (!raw_def.isNone()) {
                        if (self.sym_table.def_to_symbol.get(raw_def.asInt())) |live_idx| {
                            container_sym_idx = live_idx;
                        }
                    }
                }
                var target_member_sym: SymbolIndex = .none;
                if (member_ord == hir.CONTAINER_ATTR_ORDINAL) {
                    target_member_sym = container_sym_idx;
                } else {
                    const nom_sym = self.sym_table.getSymbol(container_sym_idx).*;
                    if (!nom_sym.target_scope.isNone()) {
                        var ord: u32 = 0;
                        for (self.sym_table.getScopeMembers(nom_sym.target_scope)) |mem_idx| {
                            const mem_sym = self.sym_table.getSymbol(mem_idx).*;
                            if (mem_sym.kind != .field_sym and mem_sym.kind != .enum_variant_sym) continue;
                            if (ord == member_ord) {
                                target_member_sym = mem_idx;
                                break;
                            }
                            ord += 1;
                        }
                    }
                }
                if (target_member_sym.isNone()) {
                    return .{
                        .variant = .{
                            .type_id = opt_ty,
                            .tag_ordinal = 0,
                            .payload_const_idx = std.math.maxInt(u32),
                        },
                    };
                }
                var effective_attrs = attr_instances;
                if (self.options.compiler_db) |db| {
                    const decl_fid = self.sym_table.getSymbol(target_member_sym).decl_span.file_id;
                    if (!decl_fid.isNone()) {
                        const file_attrs = db.getFileAttrInstances(decl_fid) catch |err| return self.mapDbQueryError(err);
                        if (file_attrs.len > 0) effective_attrs = file_attrs;
                    }
                }
                const unwrapped_schema = self.pool.unwrapUnderlyingType(schema_ty);
                const schema_rec_q = self.pool.getNode(unwrapped_schema);
                const query_schema_def: DefId = if (schema_rec_q.tag == .struct_ty) blk_qsd: {
                    const q_idx = SymbolIndex.fromInt(schema_rec_q.rhs);
                    break :blk_qsd if (!q_idx.isNone() and q_idx.asInt() < self.sym_table.symbols.items.len)
                        self.sym_table.getSymbol(q_idx).def_id
                    else
                        .NONE;
                } else .NONE;
                for (effective_attrs) |attr_inst| {
                    const inst_schema = self.pool.unwrapUnderlyingType(attr_inst.schema_type_id);
                    const is_same_schema = if (inst_schema == unwrapped_schema)
                        !inst_schema.isError()
                    else if (!inst_schema.isError() and !query_schema_def.isNone() and
                        self.pool.getNode(inst_schema).tag == .struct_ty)
                    blk_isd: {
                        const i_idx = SymbolIndex.fromInt(self.pool.getNode(inst_schema).rhs);
                        break :blk_isd !i_idx.isNone() and i_idx.asInt() < self.sym_table.symbols.items.len and
                            self.sym_table.getSymbol(i_idx).def_id == query_schema_def;
                    } else false;
                    if (attr_inst.target_symbol == target_member_sym and is_same_schema) {
                        if (out_store) |store_ptr| {
                            const schema_rec = self.pool.getNode(unwrapped_schema);
                            var schema_sym_idx = SymbolIndex.fromInt(schema_rec.rhs);
                            if (!schema_sym_idx.isNone() and schema_sym_idx.asInt() < self.sym_table.symbols.items.len) {
                                const raw_schema = self.sym_table.getSymbol(schema_sym_idx).*;
                                if (!raw_schema.def_id.isNone() and raw_schema.owner_def_id.isNone()) {
                                    if (self.sym_table.def_to_symbol.get(raw_schema.def_id.asInt())) |live_schema| {
                                        schema_sym_idx = live_schema;
                                    }
                                }
                            }
                            const schema_sym = self.sym_table.getSymbol(schema_sym_idx).*;
                            var elem_indices: std.ArrayListUnmanaged(u32) = .empty;
                            defer elem_indices.deinit(self.allocator);
                            if (!schema_sym.target_scope.isNone()) {
                                var f_ord: usize = 0;
                                for (self.sym_table.getScopeMembers(schema_sym.target_scope)) |sf_idx| {
                                    const sf_sym = self.sym_table.getSymbol(sf_idx).*;
                                    if (sf_sym.kind != .field_sym) continue;
                                    var field_cv: ComptimeValue = try convertAttrArgValue(
                                        self.pool,
                                        store_ptr,
                                        .none_opt,
                                        sf_sym.type_id,
                                    );
                                    for (attr_inst.fields) |init_f| {
                                        if (init_f.field_ordinal == f_ord) {
                                            field_cv = try convertAttrArgValue(
                                                self.pool,
                                                store_ptr,
                                                init_f.value,
                                                sf_sym.type_id,
                                            );
                                            break;
                                        }
                                    }
                                    const c_idx = store_ptr.appendConst(field_cv) catch return error.OutOfMemory;
                                    elem_indices.append(self.allocator, c_idx) catch return error.OutOfMemory;
                                    f_ord += 1;
                                }
                            }
                            const elem_start: u32 = @intCast(store_ptr.const_elements.items.len);
                            store_ptr.const_elements.appendSlice(
                                store_ptr.allocator,
                                elem_indices.items,
                            ) catch return error.OutOfMemory;
                            const pay_idx = store_ptr.appendConst(.{
                                .aggregate = .{
                                    .type_id = schema_ty,
                                    .elem_start = elem_start,
                                    .elem_len = @intCast(elem_indices.items.len),
                                },
                            }) catch return error.OutOfMemory;
                            return .{
                                .variant = .{
                                    .type_id = opt_ty,
                                    .tag_ordinal = 1,
                                    .payload_const_idx = pay_idx,
                                },
                            };
                        }
                        return .{
                            .variant = .{
                                .type_id = opt_ty,
                                .tag_ordinal = 1,
                                .payload_const_idx = std.math.maxInt(u32),
                            },
                        };
                    }
                }
                return .{
                    .variant = .{
                        .type_id = opt_ty,
                        .tag_ordinal = 0,
                        .payload_const_idx = std.math.maxInt(u32),
                    },
                };
            },
            .embed_bytes => {
                if (value_args.len < 1) return .unit_val;
                const rel_path = try self.readStrSlotBytes(value_args[0]);
                defer self.allocator.free(rel_path);
                const slice_ty = self.pool.internSlice(.u8_ty, false) catch return error.OutOfMemory;
                const slot = try self.evalEmbedBytesSlot(rel_path, slice_ty);
                const raw = try self.readStrSlotBytes(slot);
                defer self.allocator.free(raw);
                const sym_id = self.interner.intern(raw) catch return error.OutOfMemory;
                return .{ .bytes_val = sym_id };
            },
            else => return .unit_val,
        }
    }

    /// Resolves `(ordinal, byte_offset, field_ty)` by field name on a nominal `struct` or `union`.
    fn lookupStructFieldByName(
        self: *const MirVm,
        raw_ty: TypeId,
        field_name: []const u8,
    ) ?struct { ordinal: u32, byte_offset: u32, field_ty: TypeId } {
        var ty = self.pool.unwrapUnderlyingType(raw_ty);
        const maybe_ref = self.pool.getNode(ty);
        if (maybe_ref.tag == .ref_ty or maybe_ref.tag == .mut_ref_ty or maybe_ref.tag == .raw_ptr_ty) {
            ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(maybe_ref.lhs));
        }
        const node = self.pool.getNode(ty);
        if (node.tag != .struct_ty and node.tag != .union_ty) return null;
        const sym_idx = SymbolIndex.fromInt(node.rhs);
        if (sym_idx.isNone() or sym_idx.asInt() >= self.sym_table.symbols.items.len) return null;
        const st_sym = self.sym_table.getSymbol(sym_idx).*;
        if (st_sym.target_scope.isNone()) return null;

        var ord: u32 = 0;
        for (self.sym_table.getScopeMembers(st_sym.target_scope)) |mem_idx| {
            const mem_sym = self.sym_table.getSymbol(mem_idx).*;
            if (mem_sym.kind != .field_sym) continue;
            if (std.mem.eql(u8, mem_sym.name_text, field_name)) {
                const info = computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    ord,
                    self.options.target_layout,
                ) orelse return null;
                return .{ .ordinal = ord, .byte_offset = info.byte_offset, .field_ty = info.field_ty };
            }
            ord += 1;
        }
        return null;
    }

    /// Promotes an evaluated `VmEvalResult` into `self.rodata_pool`, zeroing uninitialized padding bytes
    /// deterministically and rejecting escaping stack pointers (`E0506`, `DR-05` §3.6).
    pub fn promoteResultToRodata(self: *MirVm, eval_res: VmEvalResult) VmEvalError!ComptimeAllocId {
        try self.verifyNoEscapingStackPointers(eval_res.type_id, eval_res.repr, eval_res.slot);
        if (eval_res.repr == .by_value_snapshot) {
            return self.promoteSnapshotToRodata(eval_res.slot.sym_ptr, eval_res.type_id);
        }
        const snap = try self.allocSnapshotForType(eval_res.type_id, false);
        try self.storeTypedSlotToMemory(snap, eval_res.type_id, eval_res.slot);
        self.sealSnapshot(snap);
        return self.promoteSnapshotToRodata(snap, eval_res.type_id);
    }

    /// Recursively promotes a `SymbolicPtr` allocation slice of `raw_ty` into `RodataPool`.
    pub fn promoteSnapshotToRodata(
        self: *MirVm,
        src_ptr: SymbolicPtr,
        raw_ty: TypeId,
    ) VmEvalError!ComptimeAllocId {
        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            raw_ty,
            self.options.target_layout,
        );
        _ = try self.validateAccess(src_ptr, lay.byte_size, lay.align_log2, false);

        const byte_len: usize = @intCast(lay.byte_size);
        if (src_ptr.alloc_id.domain() == .rodata_blob and src_ptr.byte_offset == 0) {
            if (self.rodata_pool.getBlob(src_ptr.alloc_id.payloadIndex())) |existing_blob| {
                if (existing_blob.bytes.len == byte_len) {
                    return src_ptr.alloc_id;
                }
            }
        }
        if (src_ptr.alloc_id.domain() == .string_lit and src_ptr.byte_offset == 0) {
            const text = self.interner.get(SymbolId.fromInt(src_ptr.alloc_id.payloadIndex()));
            if (text.len == byte_len) {
                return self.rodata_pool.internBlob(text, &.{}, 0) catch return error.OutOfMemory;
            }
        }

        const canonical_bytes = self.allocator.alloc(u8, byte_len) catch return error.OutOfMemory;
        defer self.allocator.free(canonical_bytes);
        @memset(canonical_bytes, 0);

        var relocs: std.ArrayListUnmanaged(RodataReloc) = .empty;
        defer relocs.deinit(self.allocator);
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;
        const end_off: u64 = @as(u64, src_ptr.byte_offset) + lay.byte_size;

        if (src_ptr.alloc_id.domain() == .vm_alloc) {
            const rec = &self.allocations.items[src_ptr.alloc_id.payloadIndex()];
            if (!rec.is_live or rec.is_stack_frame) {
                return self.failWithTrap(
                    error.InvalidPointer,
                    .e0506_comptime_invalid_pointer,
                    "cannot promote stack-local allocation into `.rodata` constant",
                    "dangling stack allocation promoted here",
                    null,
                );
            }
            _ = try self.isTypeLeafFieldsInitialized(rec, src_ptr.byte_offset, raw_ty, true);

            const base_off: usize = src_ptr.byte_offset;
            // Deterministically zero genuine alignment padding bytes while copying initialized bytes:
            for (0..byte_len) |off_i| {
                canonical_bytes[off_i] = if (isByteInitialized(rec, base_off + off_i))
                    rec.bytes[base_off + off_i]
                else
                    0;
            }

            const raw_prov_copy = self.allocator.dupe(
                ProvenanceEntry,
                rec.provenance.items,
            ) catch return error.OutOfMemory;
            defer self.allocator.free(raw_prov_copy);

            var visited_allocs: std.AutoHashMapUnmanaged(u32, ComptimeAllocId) = .empty;
            defer visited_allocs.deinit(self.allocator);
            var in_progress_allocs: std.AutoHashMapUnmanaged(u32, void) = .empty;
            defer in_progress_allocs.deinit(self.allocator);

            for (raw_prov_copy) |entry| {
                const entry_start: u64 = entry.byte_offset;
                const entry_end: u64 = entry_start + ptr_width;
                if (entry_start < end_off and @as(u64, src_ptr.byte_offset) < entry_end) {
                    if (entry_start < src_ptr.byte_offset or entry_end > end_off) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "torn pointer provenance overlaps promoted `.rodata` slice boundary",
                            "torn pointer provenance here",
                            null,
                        );
                    }
                    try self.checkPointerTargetNonStack(entry.alloc_id);
                    const rel_off: u32 = entry.byte_offset - src_ptr.byte_offset;
                    var stored_target_off: u32 = @truncate(if (ptr_width == 8)
                        std.mem.readInt(u64, canonical_bytes[rel_off..][0..8], .little)
                    else
                        std.mem.readInt(u32, canonical_bytes[rel_off..][0..4], .little));
                    var promoted_target = entry.alloc_id;
                    const is_tail_str_target = entry.alloc_id.domain() == .vm_alloc and
                        entry.alloc_id != .null_ptr and
                        entry.alloc_id.payloadIndex() < self.allocations.items.len and
                        self.allocations.items[entry.alloc_id.payloadIndex()].is_tail_str_backing;
                    if (is_tail_str_target and
                        try self.isStrDataPtrAtRelOffset(src_ptr, raw_ty, rel_off, 0))
                    {
                        const str_field_ptr = SymbolicPtr{
                            .alloc_id = src_ptr.alloc_id,
                            .byte_offset = entry.byte_offset,
                        };
                        const str_fat = try self.readFatSliceParts(str_field_ptr);
                        const tail_rec = &self.allocations.items[entry.alloc_id.payloadIndex()];
                        const start_off: usize = @min(@as(usize, str_fat.data_ptr.byte_offset), tail_rec.bytes.len);
                        const max_rem: usize = tail_rec.bytes.len - start_off;
                        const exact_len: usize = @intCast(@min(str_fat.elem_len, @as(u64, max_rem)));
                        promoted_target = self.rodata_pool.internNullTerminated(
                            tail_rec.bytes[start_off .. start_off + exact_len],
                        ) catch return error.OutOfMemory;
                        @memset(canonical_bytes[rel_off .. rel_off + ptr_width], 0);
                        stored_target_off = 0;
                    } else if (entry.alloc_id.domain() == .vm_alloc and entry.alloc_id != .null_ptr) {
                        promoted_target = try self.promoteVmAllocRawToRodata(
                            entry.alloc_id.payloadIndex(),
                            &visited_allocs,
                            &in_progress_allocs,
                        );
                    } else if (entry.alloc_id.isFnAddr()) {
                        const vm_fn_idx = entry.alloc_id.payloadIndex();
                        if (vm_fn_idx < self.callables.items.len) {
                            const callable = self.callables.items[vm_fn_idx];
                            const rodata_fn_idx = self.rodata_pool.internFnTarget(
                                callable.def_id,
                                callable.symbol_index,
                            ) catch return error.OutOfMemory;
                            promoted_target = ComptimeAllocId.fromFnIndex(rodata_fn_idx);
                        }
                    }
                    relocs.append(self.allocator, .{
                        .byte_offset = rel_off,
                        .target_alloc = promoted_target,
                        .target_byte_offset = stored_target_off,
                    }) catch return error.OutOfMemory;
                }
            }
        } else if (src_ptr.alloc_id.domain() == .rodata_blob) {
            const blob = self.rodata_pool.getBlob(src_ptr.alloc_id.payloadIndex()).?;
            const base_off: usize = src_ptr.byte_offset;
            @memcpy(canonical_bytes, blob.bytes[base_off .. base_off + byte_len]);
            for (blob.relocs) |reloc| {
                const rel_start: u64 = reloc.byte_offset;
                const rel_end: u64 = rel_start + ptr_width;
                if (rel_start < end_off and @as(u64, src_ptr.byte_offset) < rel_end) {
                    if (rel_start < src_ptr.byte_offset or rel_end > end_off) {
                        return self.failWithTrap(
                            error.ForbiddenOperation,
                            .e0503_forbidden_comptime_operation,
                            "torn pointer relocation overlaps promoted `.rodata` slice boundary",
                            "torn pointer relocation here",
                            null,
                        );
                    }
                    relocs.append(self.allocator, .{
                        .byte_offset = reloc.byte_offset - src_ptr.byte_offset,
                        .target_alloc = reloc.target_alloc,
                        .target_byte_offset = reloc.target_byte_offset,
                    }) catch return error.OutOfMemory;
                }
            }
        } else if (src_ptr.alloc_id.domain() == .string_lit) {
            const text = self.interner.get(SymbolId.fromInt(src_ptr.alloc_id.payloadIndex()));
            const base_off: usize = src_ptr.byte_offset;
            const copy_end = @min(base_off + byte_len, text.len);
            if (base_off < copy_end) {
                @memcpy(canonical_bytes[0 .. copy_end - base_off], text[base_off..copy_end]);
            }
        }

        return self.rodata_pool.internBlob(canonical_bytes, relocs.items, lay.align_log2) catch
            return error.OutOfMemory;
    }

    /// Counts syntactic payload fields of `var_sym_idx` (`1` for `OnePair((i32, i64))`, `2` for `Two(i32, i64)`, `IR-04`).
    fn countVariantPayloadFieldArity(self: *const MirVm, var_sym_idx: SymbolIndex, unw_pay: TypeId) usize {
        if (unw_pay == .unit_ty) return 0;
        if (!var_sym_idx.isNone() and var_sym_idx.asInt() < self.sym_table.symbols.items.len) {
            const var_sym = self.sym_table.getSymbol(var_sym_idx).*;
            if (!var_sym.target_scope.isNone()) {
                var named_fields: usize = 0;
                for (self.sym_table.getScopeMembers(var_sym.target_scope)) |mem_idx| {
                    if (self.sym_table.getSymbol(mem_idx).kind == .field_sym) named_fields += 1;
                }
                if (named_fields > 0) return named_fields;
            }
            const decl_fid = var_sym.decl_span.file_id;
            if (self.options.compiler_db) |db_ptr| {
                if (!decl_fid.isNone()) {
                    if (db_ptr.parsed_artifacts.getPtr(decl_fid.asInt())) |ext_parsed| {
                        if (hir.countEnumVariantTupleArityFromCst(
                            var_sym,
                            &ext_parsed.cst_arena,
                            &ext_parsed.token_buffer,
                        )) |cst_arity| {
                            return cst_arity;
                        }
                    }
                }
            }
            if (self.options.cst_arena) |local_cst| {
                const tok_buf_opt: ?*const TokenBuffer = if (self.options.file_tokens) |ft_map|
                    (if (!decl_fid.isNone()) ft_map.get(decl_fid.asInt()) else null)
                else
                    null;
                if (hir.countEnumVariantTupleArityFromCst(var_sym, local_cst, tok_buf_opt)) |cst_arity| {
                    return cst_arity;
                }
            }
            if (self.options.file_tokens) |ft_map| {
                if (!decl_fid.isNone()) {
                    if (ft_map.get(decl_fid.asInt())) |tok_buf| {
                        if (hir.countEnumVariantTupleArityFromTokens(var_sym, tok_buf)) |tok_arity| {
                            return tok_arity;
                        }
                    }
                }
            }
        }
        if (self.pool.getNode(unw_pay).tag == .tuple_ty) {
            return self.pool.getTupleElements(unw_pay).len;
        }
        return 1;
    }

    /// Returns `true` when `target_rel_off` inside `raw_ty` at `base_ptr` is the `data_ptr` word of a `.str_ty` fat slice.
    fn isStrDataPtrAtRelOffset(
        self: *MirVm,
        base_ptr: SymbolicPtr,
        raw_ty: TypeId,
        target_rel_off: u32,
        depth: u32,
    ) VmEvalError!bool {
        if (depth >= 32 or raw_ty.isError()) return false;
        const ty = self.pool.unwrapUnderlyingType(raw_ty);
        if (ty == .str_ty) return target_rel_off == 0;

        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            ty,
            self.options.target_layout,
        );
        if (target_rel_off >= lay.byte_size) return false;

        const node = self.pool.getNode(ty);
        switch (node.tag) {
            .tuple_ty, .struct_ty => {
                var ord: u32 = 0;
                while (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    ord,
                    self.options.target_layout,
                )) |f_info| : (ord += 1) {
                    const f_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        f_info.field_ty,
                        self.options.target_layout,
                    );
                    if (target_rel_off >= f_info.byte_offset and
                        @as(u64, target_rel_off) < @as(u64, f_info.byte_offset) + f_lay.byte_size)
                    {
                        return self.isStrDataPtrAtRelOffset(
                            try self.advanceSymbolicPtr(base_ptr, f_info.byte_offset),
                            f_info.field_ty,
                            target_rel_off - f_info.byte_offset,
                            depth + 1,
                        );
                    }
                }
                return false;
            },
            .array_ty => {
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(node.lhs));
                const arr_len: u32 = node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                if (arr_len == 0 or elem_lay.byte_size == 0) return false;
                if (@as(u64, target_rel_off) >= @as(u64, arr_len) * elem_lay.byte_size) return false;
                const elem_idx = @as(u64, target_rel_off) / elem_lay.byte_size;
                const sub_rel: u32 = @intCast(@as(u64, target_rel_off) % elem_lay.byte_size);
                return self.isStrDataPtrAtRelOffset(
                    try self.advanceSymbolicPtr(base_ptr, elem_idx * elem_lay.byte_size),
                    elem_ty,
                    sub_rel,
                    depth + 1,
                );
            },
            .optional_ty, .result_ty, .enum_ty => {
                const active_ord = try self.readSumDiscriminantAt(base_ptr, ty);
                const sum_info = computeSumTypeTagAndPayloadLayout(
                    self.pool,
                    self.sym_table,
                    ty,
                    self.options.target_layout,
                );
                if (target_rel_off < sum_info.payload_offset) return false;
                const var_pay_ty = resolveVariantPayloadType(self.pool, self.sym_table, ty, active_ord);
                if (var_pay_ty == .unit_ty or var_pay_ty.isError()) return false;
                return self.isStrDataPtrAtRelOffset(
                    try self.advanceSymbolicPtr(base_ptr, sum_info.payload_offset),
                    var_pay_ty,
                    target_rel_off - @as(u32, @intCast(sum_info.payload_offset)),
                    depth + 1,
                );
            },
            else => return false,
        }
    }

    /// Walks non-padding leaf fields of `raw_ty` inside `alloc_rec` at `base_off`, trapping `E0505` if any
    /// non-padding byte is uninitialized when `is_emitting_diag` is `true`.
    fn isTypeLeafFieldsInitialized(
        self: *MirVm,
        alloc_rec: *const ComptimeAllocation,
        base_off: u32,
        raw_ty: TypeId,
        is_emitting_diag: bool,
    ) VmEvalError!bool {
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        if (ty == .unit_ty or ty == .never_ty or ty.isError()) return true;

        const lay = type_system.computeTypeLayoutWithPool(
            self.pool,
            self.sym_table,
            ty,
            self.options.target_layout,
        );
        if (lay.byte_size == 0) return true;

        const ty_node = self.pool.getNode(ty);
        switch (ty_node.tag) {
            .tuple_ty, .struct_ty => {
                var ord: u32 = 0;
                while (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    ord,
                    self.options.target_layout,
                )) |f_info| : (ord += 1) {
                    const field_off = std.math.add(u32, base_off, f_info.byte_offset) catch {
                        if (!is_emitting_diag) return false;
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "field offset overflowed `u32` during `.rodata` promotion",
                            "out-of-bounds field offset here",
                            null,
                        );
                    };
                    if (!try self.isTypeLeafFieldsInitialized(
                        alloc_rec,
                        field_off,
                        f_info.field_ty,
                        is_emitting_diag,
                    )) {
                        return false;
                    }
                }
                return true;
            },
            .array_ty => {
                const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                const arr_len: u32 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                const elem_lay = type_system.computeTypeLayoutWithPool(
                    self.pool,
                    self.sym_table,
                    elem_ty,
                    self.options.target_layout,
                );
                if (elem_lay.byte_size == 0 or arr_len == 0) return true;
                if (elem_ty != .str_ty and elem_ty != .opaque_ty and elem_ty.isPrimitive()) {
                    try self.tickStepBudget();
                    const total_bytes = try self.mulOffsetChecked(arr_len, elem_lay.byte_size);
                    const end_off_u64 = @as(u64, base_off) + total_bytes;
                    if (end_off_u64 > alloc_rec.bytes.len or end_off_u64 > std.math.maxInt(u32)) {
                        if (!is_emitting_diag) return false;
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "array element offset overflowed `u32` during `.rodata` promotion",
                            "out-of-bounds element offset here",
                            null,
                        );
                    }
                    const start_byte: usize = base_off;
                    const end_byte: usize = @intCast(end_off_u64);
                    var cur_byte: usize = start_byte;
                    while (cur_byte < end_byte and (cur_byte & 63) != 0) : (cur_byte += 1) {
                        if (!isByteInitialized(alloc_rec, cur_byte)) {
                            if (!is_emitting_diag) return false;
                            return self.failWithTrap(
                                error.UninitializedRead,
                                .e0505_comptime_uninitialized_read,
                                "cannot promote value containing uninitialized scalar bytes to `.rodata`",
                                "uninitialized byte in promoted value",
                                null,
                            );
                        }
                    }
                    while (cur_byte + 64 <= end_byte) : (cur_byte += 64) {
                        if (alloc_rec.init_mask[cur_byte >> 6] != std.math.maxInt(u64)) {
                            if (!is_emitting_diag) return false;
                            return self.failWithTrap(
                                error.UninitializedRead,
                                .e0505_comptime_uninitialized_read,
                                "cannot promote value containing uninitialized scalar bytes to `.rodata`",
                                "uninitialized byte in promoted value",
                                null,
                            );
                        }
                    }
                    while (cur_byte < end_byte) : (cur_byte += 1) {
                        if (!isByteInitialized(alloc_rec, cur_byte)) {
                            if (!is_emitting_diag) return false;
                            return self.failWithTrap(
                                error.UninitializedRead,
                                .e0505_comptime_uninitialized_read,
                                "cannot promote value containing uninitialized scalar bytes to `.rodata`",
                                "uninitialized byte in promoted value",
                                null,
                            );
                        }
                    }
                    return true;
                }
                for (0..arr_len) |elem_i| {
                    try self.tickStepBudget();
                    const delta = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                    const elem_off = std.math.add(u32, base_off, @intCast(delta)) catch {
                        if (!is_emitting_diag) return false;
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "array element offset overflowed `u32` during `.rodata` promotion",
                            "out-of-bounds element offset here",
                            null,
                        );
                    };
                    if (!try self.isTypeLeafFieldsInitialized(
                        alloc_rec,
                        elem_off,
                        elem_ty,
                        is_emitting_diag,
                    )) {
                        return false;
                    }
                }
                return true;
            },
            .soa_array_ty => {
                const elem_struct_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                const elem_cap: u32 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                if (elem_cap == 0) return true;
                var col_ord: u32 = 0;
                while (computeSoaColumnOffsetAndType(
                    self.pool,
                    self.sym_table,
                    elem_struct_ty,
                    col_ord,
                    elem_cap,
                    self.options.target_layout,
                )) |col_info| : (col_ord += 1) {
                    const col_lay = type_system.computeTypeLayoutWithPool(
                        self.pool,
                        self.sym_table,
                        col_info.field_ty,
                        self.options.target_layout,
                    );
                    if (col_lay.byte_size == 0) continue;
                    for (0..elem_cap) |elem_i| {
                        try self.tickStepBudget();
                        const elem_delta = try self.mulOffsetChecked(elem_i, col_lay.byte_size);
                        const total_delta = std.math.add(u64, col_info.column_byte_offset, elem_delta) catch
                            std.math.maxInt(u64);
                        if (total_delta > std.math.maxInt(u32)) {
                            if (!is_emitting_diag) return false;
                            return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "SoA column offset overflowed `u32` during `.rodata` promotion",
                                "out-of-bounds SoA offset here",
                                null,
                            );
                        }
                        const col_elem_off = std.math.add(u32, base_off, @intCast(total_delta)) catch {
                            if (!is_emitting_diag) return false;
                            return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "SoA column offset overflowed `u32` during `.rodata` promotion",
                                "out-of-bounds SoA offset here",
                                null,
                            );
                        };
                        if (!try self.isTypeLeafFieldsInitialized(
                            alloc_rec,
                            col_elem_off,
                            col_info.field_ty,
                            is_emitting_diag,
                        )) {
                            return false;
                        }
                    }
                }
                return true;
            },
            .optional_ty, .result_ty, .enum_ty => {
                const sum_lay = type_system.computeSumMemoryLayout(
                    self.pool,
                    self.sym_table,
                    ty,
                    self.options.target_layout,
                );
                var tag_ord: u32 = 0;
                switch (sum_lay.repr) {
                    .transparent_ok => tag_ord = 0,
                    .niche_single => {
                        const zst_ord: u32 = sum_lay.zst_discriminant;
                        const pay_ord: u32 = sum_lay.payload_discriminant;
                        const niche_off = std.math.add(u32, base_off, sum_lay.niche.byte_offset) catch {
                            if (!is_emitting_diag) return false;
                            return self.failWithTrap(
                                error.OutOfBounds,
                                .e0504_comptime_out_of_bounds,
                                "sum niche offset overflowed `u32` during `.rodata` promotion",
                                "out-of-bounds niche offset here",
                                null,
                            );
                        };
                        const niche_bytes: u64 = if (sum_lay.niche.kind == .zero_ptr)
                            self.options.target_layout.ptr_byte_size
                        else
                            sum_lay.niche.scalar_bytes;
                        if (!try self.isContiguousByteRangeInitialized(
                            alloc_rec,
                            niche_off,
                            niche_bytes,
                            is_emitting_diag,
                        )) {
                            return false;
                        }
                        if (sum_lay.niche.kind == .zero_ptr) {
                            const prov_aid = findExactProvenance(alloc_rec, niche_off) orelse {
                                if (!is_emitting_diag) return false;
                                return self.failWithTrap(
                                    error.ForbiddenOperation,
                                    .e0503_forbidden_comptime_operation,
                                    "pointer-niched sum lacks valid pointer provenance during `.rodata` promotion",
                                    "missing pointer provenance here",
                                    null,
                                );
                            };
                            tag_ord = if (prov_aid == .null_ptr) zst_ord else pay_ord;
                        } else {
                            var sbuf: [8]u8 = @splat(0);
                            const n_idx: usize = niche_off;
                            const s_len: usize = sum_lay.niche.scalar_bytes;
                            @memcpy(sbuf[0..s_len], alloc_rec.bytes[n_idx .. n_idx + s_len]);
                            const raw_val = std.mem.readInt(u64, &sbuf, .little);
                            tag_ord = if (raw_val == sum_lay.niche.invalid_first) zst_ord else pay_ord;
                        }
                    },
                    .explicit_tag => {
                        if (!try self.isContiguousByteRangeInitialized(
                            alloc_rec,
                            base_off,
                            sum_lay.tag_bytes,
                            is_emitting_diag,
                        )) {
                            return false;
                        }
                        if (sum_lay.tag_bytes > 0) {
                            var tag_buf: [4]u8 = @splat(0);
                            const start_idx: usize = base_off;
                            const tag_len: usize = sum_lay.tag_bytes;
                            @memcpy(tag_buf[0..tag_len], alloc_rec.bytes[start_idx .. start_idx + tag_len]);
                            tag_ord = std.mem.readInt(u32, &tag_buf, .little);
                        }
                    },
                }
                const pay_ty = self.pool.unwrapUnderlyingType(
                    resolveVariantPayloadType(self.pool, self.sym_table, ty, tag_ord),
                );
                if (pay_ty != .unit_ty and !pay_ty.isError()) {
                    const pay_off = std.math.add(u32, base_off, @intCast(sum_lay.payload_offset)) catch {
                        if (!is_emitting_diag) return false;
                        return self.failWithTrap(
                            error.OutOfBounds,
                            .e0504_comptime_out_of_bounds,
                            "variant payload offset overflowed `u32` during `.rodata` promotion",
                            "out-of-bounds payload offset here",
                            null,
                        );
                    };
                    return self.isTypeLeafFieldsInitialized(alloc_rec, pay_off, pay_ty, is_emitting_diag);
                }
                return true;
            },
            .union_ty => {
                var ord: u32 = 0;
                var has_non_empty_field = false;
                while (computeCompositeFieldOffsetAndType(
                    self.pool,
                    self.sym_table,
                    ty,
                    ord,
                    self.options.target_layout,
                )) |f_info| : (ord += 1) {
                    has_non_empty_field = true;
                    const field_off = std.math.add(u32, base_off, f_info.byte_offset) catch continue;
                    if (try self.isTypeLeafFieldsInitialized(alloc_rec, field_off, f_info.field_ty, false)) {
                        return true;
                    }
                }
                if (!has_non_empty_field) return true;
                if (!is_emitting_diag) return false;
                return self.failWithTrap(
                    error.UninitializedRead,
                    .e0505_comptime_uninitialized_read,
                    "cannot promote uninitialized union value into `.rodata` constant",
                    "uninitialized union promoted here",
                    null,
                );
            },
            .closure_ty => {
                return self.isContiguousByteRangeInitialized(
                    alloc_rec,
                    base_off,
                    lay.byte_size,
                    is_emitting_diag,
                );
            },
            else => {
                return self.isContiguousByteRangeInitialized(
                    alloc_rec,
                    base_off,
                    lay.byte_size,
                    is_emitting_diag,
                );
            },
        }
    }

    /// Checks whether all bytes in `[base_off .. base_off + byte_len)` of `alloc_rec` have `init_mask == 1`.
    fn isContiguousByteRangeInitialized(
        self: *MirVm,
        alloc_rec: *const ComptimeAllocation,
        base_off: u32,
        byte_len: u64,
        is_emitting_diag: bool,
    ) VmEvalError!bool {
        if (byte_len == 0) return true;
        const end_off = std.math.add(u64, base_off, byte_len) catch std.math.maxInt(u64);
        if (end_off > alloc_rec.bytes.len) {
            if (!is_emitting_diag) return false;
            return self.failWithTrap(
                error.OutOfBounds,
                .e0504_comptime_out_of_bounds,
                "out-of-bounds leaf field encountered during `.rodata` promotion",
                "out-of-bounds `.rodata` promotion here",
                null,
            );
        }
        const start_usize: usize = base_off;
        const len_usize: usize = @intCast(byte_len);
        for (0..len_usize) |rel_i| {
            if (!isByteInitialized(alloc_rec, start_usize + rel_i)) {
                if (!is_emitting_diag) return false;
                return self.failWithTrap(
                    error.UninitializedRead,
                    .e0505_comptime_uninitialized_read,
                    "cannot promote value with uninitialized leaf field into `.rodata` constant",
                    "uninitialized byte promoted into `.rodata` here",
                    null,
                );
            }
        }
        return true;
    }

    /// Promotes an untyped nested `vm_alloc` (e.g., slice backing buffer) into `RodataPool`.
    fn promoteVmAllocRawToRodata(
        self: *MirVm,
        vm_idx: u32,
        visited_allocs: *std.AutoHashMapUnmanaged(u32, ComptimeAllocId),
        in_progress_allocs: *std.AutoHashMapUnmanaged(u32, void),
    ) VmEvalError!ComptimeAllocId {
        if (visited_allocs.get(vm_idx)) |cached_blob| return cached_blob;
        if (in_progress_allocs.contains(vm_idx)) {
            return self.failWithTrap(
                error.ForbiddenOperation,
                .e0503_forbidden_comptime_operation,
                "cyclic pointer provenance graph cannot be promoted into `.rodata` constant",
                "cyclic `.rodata` pointer provenance here",
                null,
            );
        }
        in_progress_allocs.put(self.allocator, vm_idx, {}) catch return error.OutOfMemory;
        errdefer _ = in_progress_allocs.remove(vm_idx);

        const rec = &self.allocations.items[vm_idx];
        if (!rec.is_live or rec.is_stack_frame) {
            return self.failWithTrap(
                error.InvalidPointer,
                .e0506_comptime_invalid_pointer,
                "cannot promote stack-local pointee into `.rodata` constant",
                "dangling stack pointer in `.rodata`",
                null,
            );
        }
        const byte_len = rec.bytes.len;
        const align_log2 = rec.align_log2;
        const ptr_width: u32 = self.options.target_layout.ptr_byte_size;

        const canonical_bytes = self.allocator.alloc(u8, byte_len) catch return error.OutOfMemory;
        defer self.allocator.free(canonical_bytes);
        for (0..byte_len) |off_i| {
            canonical_bytes[off_i] = if (isByteInitialized(rec, off_i)) rec.bytes[off_i] else 0;
        }

        var relocs: std.ArrayListUnmanaged(RodataReloc) = .empty;
        defer relocs.deinit(self.allocator);
        const prov_snapshot = self.allocator.dupe(
            ProvenanceEntry,
            rec.provenance.items,
        ) catch return error.OutOfMemory;
        defer self.allocator.free(prov_snapshot);

        for (prov_snapshot) |entry| {
            if (@as(u64, entry.byte_offset) + ptr_width > byte_len) {
                return self.failWithTrap(
                    error.ForbiddenOperation,
                    .e0503_forbidden_comptime_operation,
                    "out-of-bounds pointer provenance encountered during `.rodata` promotion",
                    "torn pointer provenance here",
                    null,
                );
            }
            try self.checkPointerTargetNonStack(entry.alloc_id);
            const stored_target_off: u32 = @truncate(if (ptr_width == 8)
                std.mem.readInt(u64, canonical_bytes[entry.byte_offset..][0..8], .little)
            else
                std.mem.readInt(u32, canonical_bytes[entry.byte_offset..][0..4], .little));
            var target = entry.alloc_id;
            if (entry.alloc_id.domain() == .vm_alloc and entry.alloc_id != .null_ptr) {
                target = try self.promoteVmAllocRawToRodata(
                    entry.alloc_id.payloadIndex(),
                    visited_allocs,
                    in_progress_allocs,
                );
            } else if (entry.alloc_id.isFnAddr()) {
                const vm_fn_idx = entry.alloc_id.payloadIndex();
                if (vm_fn_idx < self.callables.items.len) {
                    const callable = self.callables.items[vm_fn_idx];
                    const rodata_fn_idx = self.rodata_pool.internFnTarget(
                        callable.def_id,
                        callable.symbol_index,
                    ) catch return error.OutOfMemory;
                    target = ComptimeAllocId.fromFnIndex(rodata_fn_idx);
                }
            }
            relocs.append(self.allocator, .{
                .byte_offset = entry.byte_offset,
                .target_alloc = target,
                .target_byte_offset = stored_target_off,
            }) catch return error.OutOfMemory;
        }
        const blob_id = self.rodata_pool.internBlob(canonical_bytes, relocs.items, align_log2) catch
            return error.OutOfMemory;
        _ = in_progress_allocs.remove(vm_idx);
        visited_allocs.put(self.allocator, vm_idx, blob_id) catch return error.OutOfMemory;
        return blob_id;
    }

    /// Converts a `VmEvalResult` into a `hir.ComptimeValue` (populating `out_store` for aggregates/variants).
    /// Returns `true` when `raw_ty` can be losslessly encoded into `hir.ComptimeValue` without dropping pointer/fn relocations.
    fn canRepresentInComptimeValue(
        pool: *const InternPool,
        sym_table: *const SymbolTable,
        raw_ty: TypeId,
        target_layout: TargetLayout,
        depth: u8,
    ) bool {
        if (depth > 8) return false;
        const raw_unwrapped = pool.unwrapUnderlyingType(raw_ty);
        if (raw_unwrapped.isError()) return false;
        const ty = pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        if (ty == .unit_ty or ty == .never_ty or ty == .bool_ty or ty == .char_ty or
            ty == .f32_ty or ty == .f64_ty or ty == .untyped_float_ty or ty == .str_ty)
        {
            return true;
        }
        if (resolveIntInfo(pool, ty, target_layout) != null) return true;
        if (ty.isPrimitiveOrSentinel()) return false;

        const ty_node = pool.getNode(ty);
        if (ty_node.tag == .slice_ty) {
            return pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs)) == .u8_ty;
        }
        if (ty_node.tag == .ref_ty or ty_node.tag == .raw_ptr_ty) {
            const pointee = pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
            if (pointee.isError() or pointee.isPrimitiveOrSentinel()) return false;
            const p_node = pool.getNode(pointee);
            return p_node.tag == .slice_ty and pool.unwrapUnderlyingType(TypeId.fromInt(p_node.lhs)) == .u8_ty;
        }
        return switch (ty_node.tag) {
            .optional_ty => canRepresentInComptimeValue(
                pool,
                sym_table,
                TypeId.fromInt(ty_node.lhs),
                target_layout,
                depth + 1,
            ),
            .result_ty => canRepresentInComptimeValue(
                pool,
                sym_table,
                TypeId.fromInt(ty_node.lhs),
                target_layout,
                depth + 1,
            ) and canRepresentInComptimeValue(
                pool,
                sym_table,
                TypeId.fromInt(ty_node.rhs),
                target_layout,
                depth + 1,
            ),
            .array_ty => (ty_node.rhs & type_system.SYMBOLIC_ARRAY_LEN_FLAG) == 0 and
                canRepresentInComptimeValue(pool, sym_table, TypeId.fromInt(ty_node.lhs), target_layout, depth + 1),
            .tuple_ty => blk_tup: {
                for (pool.getTupleElements(ty)) |raw_el| {
                    if (!canRepresentInComptimeValue(pool, sym_table, TypeId.fromInt(raw_el), target_layout, depth + 1)) {
                        break :blk_tup false;
                    }
                }
                break :blk_tup true;
            },
            .struct_ty => blk_st: {
                var ord: u32 = 0;
                while (computeCompositeFieldOffsetAndType(pool, sym_table, ty, ord, target_layout)) |f_info| : (ord += 1) {
                    if (!canRepresentInComptimeValue(pool, sym_table, f_info.field_ty, target_layout, depth + 1)) {
                        break :blk_st false;
                    }
                }
                break :blk_st true;
            },
            .enum_ty => blk_en: {
                const enum_sym_idx = SymbolIndex.fromInt(ty_node.rhs);
                if (enum_sym_idx.isNone() or enum_sym_idx.asInt() >= sym_table.symbols.items.len) break :blk_en false;
                const enum_sym = sym_table.getSymbol(enum_sym_idx).*;
                if (enum_sym.target_scope.isNone()) break :blk_en true;
                var var_ord: u32 = 0;
                for (sym_table.getScopeMembers(enum_sym.target_scope)) |mem_idx| {
                    if (sym_table.getSymbol(mem_idx).kind != .enum_variant_sym) continue;
                    const pay_ty = resolveVariantPayloadType(pool, sym_table, ty, var_ord);
                    var_ord += 1;
                    if (pay_ty != .unit_ty and
                        !canRepresentInComptimeValue(pool, sym_table, pay_ty, target_layout, depth + 1))
                    {
                        break :blk_en false;
                    }
                }
                break :blk_en true;
            },
            else => false,
        };
    }

    /// Converts a finished `VmEvalResult` into a `hir.ComptimeValue` (allocating aggregates in `out_store`).
    pub fn resultToComptimeValue(
        self: *MirVm,
        eval_res: VmEvalResult,
        out_store: ?*HirStore,
    ) VmEvalError!ComptimeValue {
        return self.slotToComptimeValue(eval_res.type_id, eval_res.repr, eval_res.slot, out_store);
    }

    /// Converts an evaluated `(raw_ty, repr, slot)` into a `hir.ComptimeValue`.
    pub fn slotToComptimeValue(
        self: *MirVm,
        raw_ty: TypeId,
        repr: VmValueRepr,
        slot: RegSlot,
        out_store: ?*HirStore,
    ) VmEvalError!ComptimeValue {
        try self.tickStepBudget();
        const raw_unwrapped = self.pool.unwrapUnderlyingType(raw_ty);
        const ty = self.pool.getSliceRefInner(raw_unwrapped) orelse raw_unwrapped;
        if (ty == .unit_ty or ty == .never_ty) return .unit_val;
        if (ty == .bool_ty) return .{ .bool_val = (slot.scalar_u64 & 1) != 0 };
        if (ty == .char_ty) return .{ .char_val = @truncate(slot.scalar_u64) };
        if (ty == .f32_ty) return .{ .float_val = unpackF32Slot(slot) };
        if (ty == .f64_ty or ty == .untyped_float_ty) return .{ .float_val = canonicalizeF64(slot.scalar_f64) };

        if (resolveIntInfo(self.pool, ty, self.options.target_layout)) |info| {
            const bits = try self.readIntBitsFromSlot(slot, ty);
            if (info.is_signed) return .{ .int_val = signExtendToI128(bits, info.bits) };
            return .{ .int_val = @bitCast(bits) };
        }

        if (ty == .str_ty) {
            const bytes = try self.readStrSlotBytes(slot);
            defer self.allocator.free(bytes);
            const sym_id = self.interner.intern(bytes) catch return error.OutOfMemory;
            return .{ .str_val = sym_id };
        }

        const raw_ty_node = self.pool.getNode(ty);
        const eff_ty = if (raw_ty_node.tag == .bit_field_ty)
            self.pool.unwrapUnderlyingType(TypeId.fromInt(raw_ty_node.lhs))
        else
            ty;
        const ty_node = self.pool.getNode(eff_ty);
        if (ty_node.tag == .ref_ty or ty_node.tag == .raw_ptr_ty) {
            const pointee = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
            const p_node = self.pool.getNode(pointee);
            if (p_node.tag == .slice_ty and TypeId.fromInt(p_node.lhs) == .u8_ty) {
                const slice_slot = if (self.pool.isSliceRefType(ty))
                    slot
                else
                    try self.loadTypedSlotFromMemory(slot.sym_ptr, pointee);
                const bytes = try self.readStrSlotBytes(slice_slot);
                defer self.allocator.free(bytes);
                const sym_id = self.interner.intern(bytes) catch return error.OutOfMemory;
                return .{ .bytes_val = sym_id };
            }
        }
        if (ty_node.tag == .slice_ty and TypeId.fromInt(ty_node.lhs) == .u8_ty) {
            const bytes = try self.readStrSlotBytes(slot);
            defer self.allocator.free(bytes);
            const sym_id = self.interner.intern(bytes) catch return error.OutOfMemory;
            return .{ .bytes_val = sym_id };
        }
        if (ty_node.tag == .slice_ty) {
            const len_ptr = try self.advanceSymbolicPtr(slot.sym_ptr, self.options.target_layout.ptr_byte_size);
            const len_bits = try self.readIntBitsFromSlot(
                try self.loadTypedSlotFromMemory(len_ptr, .usize_ty),
                .usize_ty,
            );
            if (len_bits == 0) return .{ .bytes_val = .empty };
        }

        if (repr == .by_value_snapshot) {
            switch (ty_node.tag) {
                .optional_ty, .result_ty, .enum_ty => {
                    const sum_info = computeSumTypeTagAndPayloadLayout(
                        self.pool,
                        self.sym_table,
                        ty,
                        self.options.target_layout,
                    );
                    const tag_ord = try self.readSumDiscriminantAt(slot.sym_ptr, ty);
                    const pay_ty = self.pool.unwrapUnderlyingType(
                        resolveVariantPayloadType(self.pool, self.sym_table, ty, tag_ord),
                    );
                    var pay_const_idx: u32 = std.math.maxInt(u32);
                    if (pay_ty != .unit_ty and !pay_ty.isError()) {
                        if (out_store) |store_ptr| {
                            const pay_ptr = try self.advanceSymbolicPtr(slot.sym_ptr, sum_info.payload_offset);
                            const pay_slot = try self.loadTypedSlotFromMemory(pay_ptr, pay_ty);
                            const pay_repr = classifyValueRepr(
                                self.pool,
                                self.sym_table,
                                pay_ty,
                                self.options.target_layout,
                            );
                            const pay_cv = try self.slotToComptimeValue(pay_ty, pay_repr, pay_slot, store_ptr);
                            pay_const_idx = store_ptr.appendConst(pay_cv) catch return error.OutOfMemory;
                        }
                    }
                    return .{
                        .variant = .{
                            .type_id = raw_ty,
                            .tag_ordinal = tag_ord,
                            .payload_const_idx = pay_const_idx,
                        },
                    };
                },
                .tuple_ty, .struct_ty, .array_ty => {
                    const store_ptr = out_store orelse return .unit_val;
                    var elem_indices: std.ArrayListUnmanaged(u32) = .empty;
                    defer elem_indices.deinit(self.allocator);

                    if (ty_node.tag == .array_ty) {
                        const elem_ty = self.pool.unwrapUnderlyingType(TypeId.fromInt(ty_node.lhs));
                        const arr_len: u32 = ty_node.rhs & ~type_system.SYMBOLIC_ARRAY_LEN_FLAG;
                        const elem_lay = type_system.computeTypeLayoutWithPool(
                            self.pool,
                            self.sym_table,
                            elem_ty,
                            self.options.target_layout,
                        );
                        const elem_repr = classifyValueRepr(
                            self.pool,
                            self.sym_table,
                            elem_ty,
                            self.options.target_layout,
                        );
                        for (0..arr_len) |elem_i| {
                            const off = try self.mulOffsetChecked(elem_i, elem_lay.byte_size);
                            const elem_ptr = try self.advanceSymbolicPtr(slot.sym_ptr, off);
                            const elem_slot = try self.loadTypedSlotFromMemory(elem_ptr, elem_ty);
                            const elem_cv = try self.slotToComptimeValue(elem_ty, elem_repr, elem_slot, store_ptr);
                            const c_idx = store_ptr.appendConst(elem_cv) catch return error.OutOfMemory;
                            elem_indices.append(self.allocator, c_idx) catch return error.OutOfMemory;
                        }
                    } else {
                        const is_packed_agg = isPackedStructType(self.pool, self.sym_table, ty);
                        var ord: u32 = 0;
                        while (computeCompositeFieldOffsetAndType(
                            self.pool,
                            self.sym_table,
                            ty,
                            ord,
                            self.options.target_layout,
                        )) |f_info| : (ord += 1) {
                            const f_ptr = try self.advanceSymbolicPtr(slot.sym_ptr, f_info.byte_offset);
                            const f_slot = try self.loadTypedSlotFromMemoryAligned(f_ptr, f_info.field_ty, is_packed_agg);
                            const f_repr = classifyValueRepr(
                                self.pool,
                                self.sym_table,
                                f_info.field_ty,
                                self.options.target_layout,
                            );
                            const f_cv = try self.slotToComptimeValue(f_info.field_ty, f_repr, f_slot, store_ptr);
                            const c_idx = store_ptr.appendConst(f_cv) catch return error.OutOfMemory;
                            elem_indices.append(self.allocator, c_idx) catch return error.OutOfMemory;
                        }
                    }

                    const elem_start: u32 = @intCast(store_ptr.const_elements.items.len);
                    store_ptr.const_elements.appendSlice(
                        store_ptr.allocator,
                        elem_indices.items,
                    ) catch return error.OutOfMemory;
                    return .{
                        .aggregate = .{
                            .type_id = raw_ty,
                            .elem_start = elem_start,
                            .elem_len = @intCast(elem_indices.items.len),
                        },
                    };
                },
                else => {},
            }
        }
        return .unit_val;
    }
};

// ------------ HIR Comptime Evaluation Hook Adapter ------------

/// Converts an `AttrArgValue` into a `hir.ComptimeValue`, wrapping `.optional_ty` `.Some(…)` payloads.
fn convertAttrArgValue(
    pool: *const InternPool,
    store_ptr: *hir.HirStore,
    arg_val: AttrArgValue,
    field_ty: TypeId,
) std.mem.Allocator.Error!ComptimeValue {
    const unwrapped_f = pool.unwrapUnderlyingType(field_ty);
    const f_node = pool.getNode(unwrapped_f);
    if (f_node.tag == .optional_ty and arg_val != .none_opt) {
        const inner_cv = try convertAttrArgValue(pool, store_ptr, arg_val, TypeId.fromInt(f_node.lhs));
        const inner_idx = try store_ptr.appendConst(inner_cv);
        return .{
            .variant = .{
                .type_id = field_ty,
                .tag_ordinal = 1,
                .payload_const_idx = inner_idx,
            },
        };
    }
    return switch (arg_val) {
        .bool_val => |flag| .{ .bool_val = flag },
        .char_val => |cp| .{ .char_val = cp },
        .int_val => |int_v| .{ .int_val = int_v },
        .float_val => |flt_v| .{ .float_val = flt_v },
        .str_val => |sym_id| .{ .str_val = sym_id },
        .enum_tag => |tag_ord| .{
            .variant = .{
                .type_id = field_ty,
                .tag_ordinal = tag_ord,
                .payload_const_idx = std.math.maxInt(u32),
            },
        },
        .none_opt => .{
            .variant = .{
                .type_id = field_ty,
                .tag_ordinal = 0,
                .payload_const_idx = std.math.maxInt(u32),
            },
        },
    };
}

/// Evaluates an arbitrary lowered `hir_id` subtree inside `source_store` using `MirVm` (`DR-05` §3).
///
/// Clones `source_store` into a scratch `HirStore`, wraps `hir_id` into a synthetic zero-argument
/// `HirFnMeta` (remapping any local bindings inside `hir_id` onto contiguous local slots), lowers
/// all functions in `source_store` + the wrapper via `mir.lowerHirFnToMir`, executes `MirVm`, and
/// copies any aggregate `const_pool` / `const_elements` entries into `out_const_store` when provided.
pub fn evalHirSubtreeWithMirVm(
    allocator: std.mem.Allocator,
    source_store: *const HirStore,
    hir_id: HirIndex,
    expected_ty: TypeId,
    interner: *StringInterner,
    pool: *InternPool,
    sym_table: *const SymbolTable,
    rodata_pool: *RodataPool,
    memo_cache: ?*PureCallMemoCache,
    diagnostic_sink: ?*DiagnosticSink,
    options: VmExecOptions,
    out_const_store: ?*HirStore,
) !?ComptimeValue {
    if (hir_id.isNone() or hir_id.asInt() >= source_store.nodes.len) return null;

    var temp_store = HirStore.init(allocator, source_store.file_id);
    temp_store.target_layout = options.target_layout;
    defer temp_store.deinit();

    // Copy nodes, origins, extra_data, patterns, match_arms, locals, functions, and const pools:
    try temp_store.nodes.ensureTotalCapacity(allocator, source_store.nodes.len);
    for (0..source_store.nodes.len) |node_i| {
        temp_store.nodes.appendAssumeCapacity(source_store.nodes.get(node_i));
    }
    try temp_store.origin_ast.appendSlice(allocator, source_store.origin_ast.items);
    try temp_store.extra_data.appendSlice(allocator, source_store.extra_data.items);
    try temp_store.patterns.appendSlice(allocator, source_store.patterns.items);
    try temp_store.match_arms.appendSlice(allocator, source_store.match_arms.items);
    try temp_store.locals.appendSlice(allocator, source_store.locals.items);
    try temp_store.functions.appendSlice(allocator, source_store.functions.items);
    try temp_store.const_pool.appendSlice(allocator, source_store.const_pool.items);
    try temp_store.const_elements.appendSlice(allocator, source_store.const_elements.items);
    var cta_it = source_store.call_type_args.iterator();
    while (cta_it.next()) |cta_entry| {
        try temp_store.call_type_args.put(allocator, cta_entry.key_ptr.*, cta_entry.value_ptr.*);
    }
    var pab_it = source_store.parallel_assign_blocks.iterator();
    while (pab_it.next()) |pab_entry| {
        try temp_store.parallel_assign_blocks.put(allocator, pab_entry.key_ptr.*, pab_entry.value_ptr.*);
    }
    var lmm_it = source_store.labeled_matches.iterator();
    while (lmm_it.next()) |lmm_entry| {
        try temp_store.labeled_matches.put(allocator, lmm_entry.key_ptr.*, lmm_entry.value_ptr.*);
    }
    var eof_it = source_store.embed_origin_files.iterator();
    while (eof_it.next()) |eof_entry| {
        try temp_store.embed_origin_files.put(allocator, eof_entry.key_ptr.*, eof_entry.value_ptr.*);
    }

    const expr_node = temp_store.getNode(hir_id);
    const resolved_ret_ty = if (!expected_ty.isError()) expected_ty else expr_node.type_id;
    if (resolved_ret_ty.isError() or
        !MirVm.canRepresentInComptimeValue(pool, sym_table, resolved_ret_ty, options.target_layout, 0))
    {
        return null;
    }

    // Synthesize `return_local_id` and remap any locals referenced inside `hir_id` into contiguous slots:
    const ret_local_id = try temp_store.appendLocal(.{
        .name = .empty,
        .type_id = resolved_ret_ty,
        .decl_span = Span.init(source_store.file_id, 0, 0),
        .mode = .let_mode,
        .is_mut = true,
        .is_temp = true,
    });

    var local_remap: std.AutoHashMapUnmanaged(u32, u32) = .empty;
    defer local_remap.deinit(allocator);
    var visited_nodes: std.AutoHashMapUnmanaged(u32, void) = .empty;
    defer visited_nodes.deinit(allocator);
    try remapSubtreeLocalsForWrapper(allocator, &temp_store, hir_id, &local_remap, &visited_nodes);

    const total_locals: u32 = @intCast(temp_store.locals.items.len - ret_local_id);
    const wrapper_fn_ty = try pool.internFn(.fn_ty, &.{}, &.{}, resolved_ret_ty, false);
    const wrapper_meta = HirFnMeta{
        .def_id = .NONE,
        .symbol_index = .none,
        .name = .empty,
        .fn_ty = wrapper_fn_ty,
        .ret_ty = resolved_ret_ty,
        .return_local_id = ret_local_id,
        .param_local_start = ret_local_id + 1,
        .param_len = 0,
        .total_local_len = total_locals,
        .body_hir = hir_id,
        .is_comptime = true,
    };

    var helper_bodies: std.ArrayListUnmanaged(MirBody) = .empty;
    defer {
        for (helper_bodies.items) |*hb| hb.deinit();
        helper_bodies.deinit(allocator);
    }

    for (source_store.functions.items) |fn_meta| {
        if (fn_meta.body_hir.isNone() or fn_meta.is_subscript) continue;
        var lowered_fn = mir.lowerHirFnToMir(
            allocator,
            &temp_store,
            fn_meta,
            pool,
            sym_table,
            interner,
            diagnostic_sink,
        ) catch return null;
        errdefer lowered_fn.deinit();
        try helper_bodies.append(allocator, lowered_fn);
    }

    var wrapper_body = mir.lowerHirFnToMir(
        allocator,
        &temp_store,
        wrapper_meta,
        pool,
        sym_table,
        interner,
        diagnostic_sink,
    ) catch return null;
    defer wrapper_body.deinit();

    // Enforce static Gate F (`E0325`) capability check across the `comptime` call graph prior to `MirVm` execution:
    if (!options.is_oracle_runtime_mode) {
        var sast_bodies: std.ArrayListUnmanaged(MirBody) = .empty;
        defer {
            for (sast_bodies.items) |*sb| sb.deinit();
            sast_bodies.deinit(allocator);
        }
        var wrapper_clone = try wrapper_body.clone(allocator);
        errdefer wrapper_clone.deinit();
        try sast_bodies.append(allocator, wrapper_clone);
        for (helper_bodies.items) |*hb| {
            var hb_clone = try hb.clone(allocator);
            errdefer hb_clone.deinit();
            try sast_bodies.append(allocator, hb_clone);
        }

        var gate_sink = DiagnosticSink.init(allocator);
        defer gate_sink.deinit();
        const tok_buf_opt: ?*const TokenBuffer = if (options.file_tokens) |ft_map|
            ft_map.get(source_store.file_id.asInt())
        else
            null;
        const has_ct_io = if (options.compiler_db) |db|
            db.hasComptimeIoCapForFile(source_store.file_id)
        else
            false;
        const ext_resolver: ?mir_sast.ExternalSummaryResolver = if (options.compiler_db) |db|
            .{
                .compiler_db = db,
                .resolve_fn = query_db.CompilerDb.resolveDbCalleeSummary,
            }
        else
            null;

        if (mir_sast.analyzeAndElaborateMirModule(
            allocator,
            sast_bodies.items,
            pool,
            sym_table,
            interner,
            .{
                .diagnostic_sink = &gate_sink,
                .is_comptime_context = true,
                .has_comptime_io_cap = has_ct_io,
                .primary_body_count = 1,
                .token_buffer = tok_buf_opt,
                .external_resolver = ext_resolver,
            },
        )) |gate_res_val| {
            var gate_res = gate_res_val;
            defer gate_res.deinit();
            var has_e0325 = false;
            for (gate_sink.diagnostics.items) |diag_item| {
                if (diag_item.code != .e0325_comptime_sandbox_violation) continue;
                has_e0325 = true;
                if (diagnostic_sink) |dst_sink| {
                    try dst_sink.emit(diag_item);
                }
            }
            if (has_e0325) return null;
        } else |sast_err| switch (sast_err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Canceled => return error.Canceled,
            else => {},
        }
    }

    var vm = try MirVm.init(
        allocator,
        interner,
        pool,
        sym_table,
        rodata_pool,
        memo_cache,
        diagnostic_sink,
        options,
    );
    defer vm.deinit();

    var helper_cursor: usize = 0;
    for (source_store.functions.items) |fn_meta| {
        if (fn_meta.body_hir.isNone() or fn_meta.is_subscript) continue;
        _ = try vm.registerBody(&helper_bodies.items[helper_cursor], fn_meta.symbol_index);
        helper_cursor += 1;
    }

    const eval_res = vm.evalBody(&wrapper_body, &.{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Canceled => return error.Canceled,
        error.EvaluationCycle => return error.EvaluationCycle,
        error.ResourceLimitExceeded => return error.ResourceLimitExceeded,
        else => return null,
    };
    if (options.compiler_db) |db_ptr| {
        for (vm.observed_query_deps.items) |obs_key| {
            try db_ptr.recordSpecObservedQueryKey(obs_key);
        }
    }
    return vm.resultToComptimeValue(eval_res, out_const_store) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Canceled => return error.Canceled,
        error.EvaluationCycle => return error.EvaluationCycle,
        error.ResourceLimitExceeded => return error.ResourceLimitExceeded,
        else => return null,
    };
}

/// Walks a cloned `HirStore` subtree and remaps local slots onto contiguous `[return_local_id + 1 ..]` slots.
fn remapSubtreeLocalsForWrapper(
    allocator: std.mem.Allocator,
    store: *HirStore,
    hir_id: HirIndex,
    remap: *std.AutoHashMapUnmanaged(u32, u32),
    visited: *std.AutoHashMapUnmanaged(u32, void),
) !void {
    if (hir_id.isNone() or hir_id.asInt() >= store.nodes.len) return;
    if (visited.contains(hir_id.asInt())) return;
    try visited.put(allocator, hir_id.asInt(), {});

    var node = store.getNode(hir_id);
    switch (node.tag) {
        .hir_local_decl => {
            const mapped = try getOrCloneWrapperLocal(allocator, store, node.data.lhs, remap);
            node.data.lhs = mapped;
            store.nodes.set(hir_id.asInt(), node);
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.rhs), remap, visited);
        },
        .hir_var_ref => {
            const mapped = try getOrCloneWrapperLocal(allocator, store, node.data.lhs, remap);
            node.data.lhs = mapped;
            store.nodes.set(hir_id.asInt(), node);
        },
        .hir_block => {
            const stmts = try allocator.dupe(u32, store.getLenPrefixedExtra(node.data.lhs));
            defer allocator.free(stmts);
            for (stmts) |raw_stmt| {
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(raw_stmt), remap, visited);
            }
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.rhs), remap, visited);
        },
        .hir_binary_op => {
            if (node.data.lhs + 2 <= store.extra_data.items.len) {
                const left_id = store.extra_data.items[node.data.lhs];
                const right_id = store.extra_data.items[node.data.lhs + 1];
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(left_id), remap, visited);
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(right_id), remap, visited);
            }
        },
        .hir_unary_op, .hir_project_arg, .hir_defer, .hir_const_decl, .hir_ctx_set, .hir_ctx_region_push, .hir_break => {
            if (node.tag == .hir_defer and (node.data.lhs >> 1) > 0) {
                const old_err = (node.data.lhs >> 1) - 1;
                const new_err = try getOrCloneWrapperLocal(allocator, store, old_err, remap);
                node.data.lhs = ((new_err + 1) << 1) | (node.data.lhs & 1);
                store.nodes.set(hir_id.asInt(), node);
            }
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.rhs), remap, visited);
        },
        .hir_field_proj, .hir_bitfield_read, .hir_cast, .hir_return, .hir_yield, .hir_loop, .hir_await => {
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
        },
        .hir_index_proj, .hir_assign, .hir_orelse => {
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.rhs), remap, visited);
        },
        .hir_soa_field_ptr, .hir_bitfield_rmw => {
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
            if (node.data.rhs + 2 <= store.extra_data.items.len) {
                const sub_id = store.extra_data.items[node.data.rhs + 1];
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(sub_id), remap, visited);
            }
        },
        .hir_slice_range => {
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
            if (node.data.rhs + 3 <= store.extra_data.items.len) {
                const start_id = store.extra_data.items[node.data.rhs];
                const end_id = store.extra_data.items[node.data.rhs + 1];
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(start_id), remap, visited);
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(end_id), remap, visited);
            }
        },
        .hir_call, .hir_subscript_call => {
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
            const args = try allocator.dupe(u32, store.getLenPrefixedExtra(node.data.rhs));
            defer allocator.free(args);
            for (args) |raw_arg| {
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(raw_arg), remap, visited);
            }
        },
        .hir_intrinsic_call => {
            if (node.data.rhs + 2 <= store.extra_data.items.len) {
                const type_len = store.extra_data.items[node.data.rhs];
                const val_len = store.extra_data.items[node.data.rhs + 1];
                const val_start = node.data.rhs + 2 + type_len;
                if (val_start + val_len <= store.extra_data.items.len) {
                    const val_args = try allocator.dupe(u32, store.extra_data.items[val_start .. val_start + val_len]);
                    defer allocator.free(val_args);
                    for (val_args) |raw_arg| {
                        try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(raw_arg), remap, visited);
                    }
                }
            }
        },
        .hir_construct => {
            const ckind: hir.HirConstructKind = @fromBackingInt(@intCast(@as(u8, @truncate(node.data.lhs))));
            if (ckind == .array_repeat) {
                if (node.data.rhs + 2 <= store.extra_data.items.len) {
                    const elem_id = store.extra_data.items[node.data.rhs + 1];
                    try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(elem_id), remap, visited);
                }
            } else if (ckind == .fmt_args) {
                if (node.data.rhs + 2 <= store.extra_data.items.len) {
                    const piece_len = store.extra_data.items[node.data.rhs];
                    const hole_len = store.extra_data.items[node.data.rhs + 1];
                    const pieces_start = node.data.rhs + 2;
                    const holes_start = pieces_start + piece_len;
                    if (holes_start + hole_len * 3 <= store.extra_data.items.len) {
                        const pieces = try allocator.dupe(u32, store.extra_data.items[pieces_start .. pieces_start + piece_len]);
                        defer allocator.free(pieces);
                        for (pieces) |raw_piece| {
                            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(raw_piece), remap, visited);
                        }
                        var hole_nodes = try allocator.alloc(u32, hole_len);
                        defer allocator.free(hole_nodes);
                        for (0..hole_len) |hole_i| {
                            hole_nodes[hole_i] = store.extra_data.items[holes_start + hole_i * 3];
                        }
                        for (hole_nodes) |raw_hole| {
                            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(raw_hole), remap, visited);
                        }
                    }
                }
            } else if (ckind == .fmt_value) {
                if (node.data.rhs < store.extra_data.items.len) {
                    const fmt_val_id = store.extra_data.items[node.data.rhs];
                    try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(fmt_val_id), remap, visited);
                }
            } else if (ckind != .bitfield_zero) {
                const items = try allocator.dupe(u32, store.getLenPrefixedExtra(node.data.rhs));
                defer allocator.free(items);
                for (items) |raw_item| {
                    try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(raw_item), remap, visited);
                }
            }
        },
        .hir_closure => {
            if (node.data.lhs < store.functions.items.len) {
                const fn_meta = store.functions.items[node.data.lhs];
                for (0..fn_meta.capture_len) |cap_i| {
                    const pair_off = fn_meta.capture_extra_start + cap_i * 2;
                    if (pair_off + 1 >= store.extra_data.items.len) break;
                    const outer_slot = store.extra_data.items[pair_off];
                    store.extra_data.items[pair_off] = try getOrCloneWrapperLocal(allocator, store, outer_slot, remap);
                }
            }
        },
        .hir_if => {
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
            if (node.data.rhs + 2 <= store.extra_data.items.len) {
                const then_id = store.extra_data.items[node.data.rhs];
                const else_id = store.extra_data.items[node.data.rhs + 1];
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(then_id), remap, visited);
                try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(else_id), remap, visited);
            }
        },
        .hir_match => {
            if (store.labeled_matches.getPtr(hir_id.asInt())) |fsm_ptr| {
                fsm_ptr.scrutinee_local = try getOrCloneWrapperLocal(allocator, store, fsm_ptr.scrutinee_local, remap);
            }
            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(node.data.lhs), remap, visited);
            if (node.data.rhs + 2 <= store.extra_data.items.len) {
                const arm_start = store.extra_data.items[node.data.rhs];
                const arm_len = store.extra_data.items[node.data.rhs + 1];
                for (0..arm_len) |arm_off| {
                    const arm = store.match_arms.items[arm_start + arm_off];
                    try remapPatternLocalsForWrapper(allocator, store, arm.pat_idx, remap);
                    try remapSubtreeLocalsForWrapper(allocator, store, arm.guard_hir, remap, visited);
                    try remapSubtreeLocalsForWrapper(allocator, store, arm.body_hir, remap, visited);
                }
            }
        },
        .hir_cond_if, .hir_cond_while => {
            var cursor = node.data.lhs;
            if (cursor < store.extra_data.items.len) {
                const clause_count = store.extra_data.items[cursor];
                cursor += 1;
                var clause_i: u32 = 0;
                while (clause_i < clause_count and cursor < store.extra_data.items.len) : (clause_i += 1) {
                    const kind_raw = store.extra_data.items[cursor];
                    cursor += 1;
                    if (kind_raw == @backingInt(hir.HirCondClauseKind.is_match)) {
                        if (cursor + 2 <= store.extra_data.items.len) {
                            const scrut_id = store.extra_data.items[cursor];
                            const pat_idx = store.extra_data.items[cursor + 1];
                            cursor += 2;
                            try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(scrut_id), remap, visited);
                            try remapPatternLocalsForWrapper(allocator, store, pat_idx, remap);
                        }
                    } else if (cursor < store.extra_data.items.len) {
                        const bool_id = store.extra_data.items[cursor];
                        cursor += 1;
                        try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(bool_id), remap, visited);
                    }
                }
                if (cursor < store.extra_data.items.len) {
                    const primary_body_id = store.extra_data.items[cursor];
                    try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(primary_body_id), remap, visited);
                }
                if (cursor + 1 < store.extra_data.items.len) {
                    if (node.tag == .hir_cond_if) {
                        const else_body_id = store.extra_data.items[cursor + 1];
                        try remapSubtreeLocalsForWrapper(allocator, store, HirIndex.fromInt(else_body_id), remap, visited);
                    } else if (store.extra_data.items[cursor + 1] != hir.NONE_U32) {
                        const res_opt_old = store.extra_data.items[cursor + 1];
                        store.extra_data.items[cursor + 1] = try getOrCloneWrapperLocal(allocator, store, res_opt_old, remap);
                    }
                }
            }
        },
        .hir_module,
        .hir_fn_decl,
        .hir_param_decl,
        .hir_struct_decl,
        .hir_enum_decl,
        .hir_const_val,
        .hir_global_ref,
        .hir_continue,
        .hir_unreachable,
        .hir_ctx_get,
        .hir_ctx_region_pop,
        .hir_error_hole,
        => {},
    }
}

/// Remaps `.bind`, `.at_pat`, and `.slice_pat` pattern local slots inside `store.patterns[pat_idx]`.
fn remapPatternLocalsForWrapper(
    allocator: std.mem.Allocator,
    store: *HirStore,
    pat_idx: u32,
    remap: *std.AutoHashMapUnmanaged(u32, u32),
) !void {
    if (pat_idx >= store.patterns.items.len) return;
    var pat = store.patterns.items[pat_idx];
    switch (pat.kind) {
        .bind => |*bind_rec| {
            bind_rec.local_id = try getOrCloneWrapperLocal(allocator, store, bind_rec.local_id, remap);
            store.patterns.items[pat_idx] = pat;
        },
        .at_pat => |*at_rec| {
            const sub_pat = at_rec.sub_pat;
            at_rec.local_id = try getOrCloneWrapperLocal(allocator, store, at_rec.local_id, remap);
            store.patterns.items[pat_idx] = pat;
            try remapPatternLocalsForWrapper(allocator, store, sub_pat, remap);
        },
        .slice_pat => |*slice_rec| {
            const child_total: usize = @as(usize, slice_rec.prefix_len) + @as(usize, slice_rec.suffix_len);
            const prefix_start = slice_rec.prefix_start;
            if (slice_rec.has_rest and slice_rec.rest_local_id != hir.NONE_U32) {
                slice_rec.rest_local_id = try getOrCloneWrapperLocal(allocator, store, slice_rec.rest_local_id, remap);
                store.patterns.items[pat_idx] = pat;
            }
            if (prefix_start + child_total <= store.extra_data.items.len) {
                const subs = try allocator.dupe(u32, store.extra_data.items[prefix_start .. prefix_start + child_total]);
                defer allocator.free(subs);
                for (subs) |sub_idx| try remapPatternLocalsForWrapper(allocator, store, sub_idx, remap);
            }
        },
        .tuple => |tup| {
            const subs = try allocator.dupe(u32, store.extra_data.items[tup.sub_start .. tup.sub_start + tup.sub_len]);
            defer allocator.free(subs);
            for (subs) |sub_idx| try remapPatternLocalsForWrapper(allocator, store, sub_idx, remap);
        },
        .struct_pat => |sp| {
            const pairs = try allocator.dupe(
                u32,
                store.extra_data.items[sp.field_start .. sp.field_start + sp.field_len * 2],
            );
            defer allocator.free(pairs);
            var pair_i: usize = 0;
            while (pair_i + 1 < pairs.len) : (pair_i += 2) {
                try remapPatternLocalsForWrapper(allocator, store, pairs[pair_i + 1], remap);
            }
        },
        .variant => |vp| {
            const subs = try allocator.dupe(u32, store.extra_data.items[vp.sub_start .. vp.sub_start + vp.sub_len]);
            defer allocator.free(subs);
            for (subs) |sub_idx| try remapPatternLocalsForWrapper(allocator, store, sub_idx, remap);
        },
        .or_pat => |op| {
            try remapPatternLocalsForWrapper(allocator, store, op.lhs_pat, remap);
            try remapPatternLocalsForWrapper(allocator, store, op.rhs_pat, remap);
        },
        .wildcard, .lit_bool, .lit_int_range, .lit_float, .lit_str => {},
    }
}

/// Clones `old_local_id` into a fresh slot at the end of `store.locals` on first encounter.
fn getOrCloneWrapperLocal(
    allocator: std.mem.Allocator,
    store: *HirStore,
    old_local_id: u32,
    remap: *std.AutoHashMapUnmanaged(u32, u32),
) !u32 {
    if (remap.get(old_local_id)) |existing| return existing;
    const orig_decl = if (old_local_id < store.locals.items.len)
        store.locals.items[old_local_id]
    else
        hir.HirLocalDecl{
            .type_id = .unit_ty,
            .decl_span = Span.init(store.file_id, 0, 0),
        };
    const new_id = try store.appendLocal(.{
        .name = orig_decl.name,
        .type_id = orig_decl.type_id,
        .decl_span = orig_decl.decl_span,
        .mode = .let_mode,
        .is_mut = orig_decl.is_mut,
        .is_param = false,
        .is_temp = orig_decl.is_temp,
        .is_comptime = orig_decl.is_comptime,
        .is_cond_binding = orig_decl.is_cond_binding,
        .is_ref_capture = orig_decl.is_ref_capture,
        .symbol_index = orig_decl.symbol_index,
    });
    try remap.put(allocator, old_local_id, new_id);
    return new_id;
}

/// Constructs a `hir.ComptimeEvalHook` bound to `compiler_db` (`CompilerDb` Phase 5 integration).
pub fn makeComptimeEvalHook(
    compiler_db: ?*query_db.CompilerDb,
    session_id: u32,
) ComptimeEvalHook {
    return .{
        .compiler_db = compiler_db,
        .session_id = session_id,
        .eval_hir_fn = hookEvalHirBridge,
        .eval_const_def_fn = hookEvalConstDefBridge,
    };
}

/// `ComptimeEvalHook.eval_hir_fn` callback forwarding Tier-2 `comptime` subtrees into `MirVm`.
fn hookEvalHirBridge(
    maybe_db: ?*query_db.CompilerDb,
    session_id: u32,
    store: *const HirStore,
    hir_id: HirIndex,
    expected_ty: TypeId,
    sink: ?*DiagnosticSink,
) anyerror!?ComptimeValue {
    _ = session_id;
    const db = maybe_db orelse return null;
    // Note: `store` is mutably owned by the active `HirLowerer` when `eval_hir_fn` fires (`hir.zig:4450`),
    // allowing aggregate constant elements to be interned into `const_pool` when needed:
    const mutable_store: *HirStore = @constCast(store);
    return db.evalHirExprInVm(mutable_store, hir_id, expected_ty, sink);
}

/// `ComptimeEvalHook.eval_const_def_fn` callback resolving cross-module `const` `DefId`s via `CompilerDb`.
fn hookEvalConstDefBridge(
    maybe_db: ?*query_db.CompilerDb,
    session_id: u32,
    def_id: DefId,
    expected_ty: TypeId,
    sink: ?*DiagnosticSink,
) anyerror!?ComptimeValue {
    _ = session_id;
    _ = expected_ty;
    const db = maybe_db orelse return null;
    return db.evalComptimeDefValue(def_id, sink);
}

// ---------------------------------------- MAIN -----------------------------------------

test "test_mir_vm_layout_invariants_and_disjoint_alloc_domains" {
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(ComptimeAllocId));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(SymbolicPtr));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(RegSlot));
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(ProvenanceEntry));

    const vm_id = ComptimeAllocId.fromVmIndex(42);
    const rodata_id = ComptimeAllocId.fromRodataIndex(42);
    const str_id = ComptimeAllocId.fromStringId(SymbolId.fromInt(42));
    const fn_id = ComptimeAllocId.fromFnIndex(42);

    try std.testing.expectEqual(AllocDomain.vm_alloc, vm_id.domain());
    try std.testing.expectEqual(AllocDomain.rodata_blob, rodata_id.domain());
    try std.testing.expectEqual(AllocDomain.string_lit, str_id.domain());
    try std.testing.expectEqual(AllocDomain.fn_or_none, fn_id.domain());

    try std.testing.expect(!vm_id.isNullOrNone());
    try std.testing.expect(ComptimeAllocId.null_ptr.isNullOrNone());
    try std.testing.expect(ComptimeAllocId.none.isNullOrNone());
    try std.testing.expect(fn_id.isFnAddr());
    try std.testing.expect(!ComptimeAllocId.none.isFnAddr());

    try std.testing.expectEqual(@as(u32, 42), vm_id.payloadIndex());
    try std.testing.expectEqual(@as(u32, 42), rodata_id.payloadIndex());
    try std.testing.expectEqual(@as(u32, 42), str_id.payloadIndex());
    try std.testing.expectEqual(@as(u32, 42), fn_id.payloadIndex());

    const quiet_f64 = canonicalizeF64(std.math.nan(f64));
    try std.testing.expectEqual(@as(u64, CANONICAL_F64_QNAN_BITS), @as(u64, @bitCast(quiet_f64)));
    const quiet_f32_slot = packF32Slot(std.math.nan(f32));
    try std.testing.expectEqual(@as(u64, CANONICAL_F32_QNAN_BITS), quiet_f32_slot.scalar_u64);
}

test "test_mir_vm_loops_inout_mutation_aggregates_memoization_and_rodata" {
    const allocator = std.testing.allocator;
    const source =
        \\pub struct Pair {
        \\    pub tag: u8,
        \\    pub total: i64,
        \\}
        \\
        \\pub fn bump(acc: &mut i64, step: i64) {
        \\    acc.* = acc.* + step;
        \\}
        \\
        \\pub fn build_pair(limit: i64): Pair {
        \\    var sum: i64 = 0;
        \\    var idx: i64 = 1;
        \\    while idx <= limit {
        \\        bump(&mut sum, idx);
        \\        idx = idx + 1;
        \\    }
        \\    return Pair { tag: 7, total: sum };
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(1),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var memo_cache = PureCallMemoCache.init(allocator);
    defer memo_cache.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        &memo_cache,
        &bundle.hir_bundle.diagnostics,
        .{ .target_layout = TargetLayout.NATIVE_64 },
    );
    defer vm.deinit();

    var build_pair_idx: ?usize = null;
    for (bundle.mir_bundle.bodies.items, 0..) |*body_ptr, idx| {
        _ = try vm.registerBody(body_ptr, .none);
        const fn_name = bundle.hir_bundle.interner.get(body_ptr.name);
        if (std.mem.eql(u8, fn_name, "build_pair")) build_pair_idx = idx;
    }
    const target_body = &bundle.mir_bundle.bodies.items[build_pair_idx.?];
    const limit_arg = [_]RegSlot{.{ .scalar_i64 = 10 }};

    const res_one = try vm.evalBody(target_body, &limit_arg);
    const res_two = try vm.evalBody(target_body, &limit_arg);
    try std.testing.expectEqual(@as(u64, 1), memo_cache.hit_count);

    // Promote both results to `.rodata`; native-reordered `Pair` places `total: i64` (`55`) at `0..8`,
    // `tag: u8` (`7`) at `8`, and deterministically zeroes trailing padding bytes `9..16`:
    const blob_one = try vm.promoteResultToRodata(res_one);
    const blob_two = try vm.promoteResultToRodata(res_two);
    try std.testing.expectEqual(blob_one.asInt(), blob_two.asInt());

    const blob = rodata_pool.getBlob(blob_one.payloadIndex()).?;
    try std.testing.expectEqual(@as(usize, 16), blob.bytes.len);
    try std.testing.expectEqual(@as(i64, 55), std.mem.readInt(i64, blob.bytes[0..8], .little));
    try std.testing.expectEqual(@as(u8, 7), blob.bytes[8]);
    for (blob.bytes[9..16]) |pad_byte| {
        try std.testing.expectEqual(@as(u8, 0), pad_byte);
    }
}

test "test_mir_vm_target_layout_native64_vs_wasm32_and_provenance_traps" {
    const allocator = std.testing.allocator;
    const source =
        \\pub fn max_plus_wrap(): usize {
        \\    let base: usize = 4294967295;
        \\    return base +% 1;
        \\}
    ;

    var bundle_64 = try mir.lowerSourceToMir(allocator, FileId.fromInt(2), source, TargetLayout.NATIVE_64, .{});
    defer bundle_64.deinit();
    var bundle_32 = try mir.lowerSourceToMir(allocator, FileId.fromInt(3), source, TargetLayout.WASM32, .{});
    defer bundle_32.deinit();

    var rodata_64 = RodataPool.init(allocator);
    defer rodata_64.deinit();
    var vm_64 = try MirVm.init(
        allocator,
        &bundle_64.hir_bundle.interner,
        &bundle_64.hir_bundle.pool,
        &bundle_64.hir_bundle.sym_table,
        &rodata_64,
        null,
        &bundle_64.hir_bundle.diagnostics,
        .{ .target_layout = TargetLayout.NATIVE_64 },
    );
    defer vm_64.deinit();
    const res_64 = try vm_64.evalBody(&bundle_64.mir_bundle.bodies.items[0], &.{});
    try std.testing.expectEqual(@as(u64, 4294967296), res_64.slot.scalar_u64);

    var rodata_32 = RodataPool.init(allocator);
    defer rodata_32.deinit();
    var vm_32 = try MirVm.init(
        allocator,
        &bundle_32.hir_bundle.interner,
        &bundle_32.hir_bundle.pool,
        &bundle_32.hir_bundle.sym_table,
        &rodata_32,
        null,
        &bundle_32.hir_bundle.diagnostics,
        .{ .target_layout = TargetLayout.WASM32 },
    );
    defer vm_32.deinit();
    const res_32 = try vm_32.evalBody(&bundle_32.mir_bundle.bodies.items[0], &.{});
    try std.testing.expectEqual(@as(u64, 0), res_32.slot.scalar_u64);

    // Direct provenance & uninitialized memory checks on `vm_64`:
    const slot_alloc = try vm_64.allocMemory(16, 3, true, false, false, 0, Span.init(FileId.fromInt(2), 0, 0));
    const base_ptr = SymbolicPtr{ .alloc_id = slot_alloc, .byte_offset = 0 };
    var uninit_buf: [8]u8 = undefined;
    try std.testing.expectError(error.UninitializedRead, vm_64.readScalarBytes(base_ptr, 3, &uninit_buf));
    try std.testing.expectError(error.OutOfBounds, vm_64.readScalarBytes(
        .{ .alloc_id = slot_alloc, .byte_offset = 12 },
        0,
        &uninit_buf,
    ));

    // Write valid pointer at offset 0, then clobber byte 3 with scalar write (`E0503` provenance erased):
    const target_alloc = try vm_64.allocMemory(8, 3, true, false, true, 0, Span.init(FileId.fromInt(2), 0, 0));
    const target_ptr = SymbolicPtr{ .alloc_id = target_alloc, .byte_offset = 0 };
    try vm_64.writePointerAt(base_ptr, 3, target_ptr);
    try std.testing.expectError(error.ForbiddenOperation, vm_64.readScalarBytes(base_ptr, 3, &uninit_buf));
    try vm_64.writeScalarBytes(.{ .alloc_id = slot_alloc, .byte_offset = 3 }, 0, &.{0xAA});
    try std.testing.expectError(error.ForbiddenOperation, vm_64.readPointerAt(base_ptr, 3));
}

test "test_mir_vm_traps_step_budget_overflow_div_zero_assert_and_reflection" {
    const allocator = std.testing.allocator;
    const trap_source =
        \\pub fn spin_inner(count: i64): i64 {
        \\    var cur: i64 = count;
        \\    while cur > 0 {
        \\        cur = cur + 1;
        \\    }
        \\    return cur;
        \\}
        \\
        \\pub fn spin_outer(): i64 {
        \\    return spin_inner(1);
        \\}
        \\
        \\pub fn trigger_overflow(val: i64): i64 {
        \\    return val + 1;
        \\}
        \\
        \\pub fn trigger_div_zero(num: i64, den: i64): i64 {
        \\    return num / den;
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(4),
        trap_source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();

    // [1] Step budget `E0501` with multi-frame `LabeledSpan` trace + `--comptime-limit` help:
    var sink_step = DiagnosticSink.init(allocator);
    defer sink_step.deinit();
    var vm_step = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink_step,
        .{ .step_budget = 64 },
    );
    defer vm_step.deinit();

    var outer_idx: usize = 0;
    var ovf_idx: usize = 0;
    var div_idx: usize = 0;
    for (bundle.mir_bundle.bodies.items, 0..) |*body_ptr, idx| {
        _ = try vm_step.registerBody(body_ptr, .none);
        const name = bundle.hir_bundle.interner.get(body_ptr.name);
        if (std.mem.eql(u8, name, "spin_outer")) outer_idx = idx;
        if (std.mem.eql(u8, name, "trigger_overflow")) ovf_idx = idx;
        if (std.mem.eql(u8, name, "trigger_div_zero")) div_idx = idx;
    }

    try std.testing.expectError(
        error.StepLimitExceeded,
        vm_step.evalBody(&bundle.mir_bundle.bodies.items[outer_idx], &.{}),
    );
    try std.testing.expect(sink_step.diagnostics.items.len >= 1);
    const step_diag = sink_step.diagnostics.items[0];
    try std.testing.expectEqual(DiagnosticCode.e0501_comptime_step_limit_exceeded, step_diag.code);
    try std.testing.expect(step_diag.notes.len >= 1);
    try std.testing.expect(step_diag.labels.len >= 2);

    // [2] Integer overflow `E0502` and division-by-zero `E0507`:
    var sink_arith = DiagnosticSink.init(allocator);
    defer sink_arith.deinit();
    var vm_arith = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink_arith,
        .{},
    );
    defer vm_arith.deinit();

    try std.testing.expectError(
        error.IntegerOverflow,
        vm_arith.evalBody(
            &bundle.mir_bundle.bodies.items[ovf_idx],
            &.{.{ .scalar_i64 = std.math.maxInt(i64) }},
        ),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0502_integer_constant_overflow,
        sink_arith.diagnostics.items[0].code,
    );

    try std.testing.expectError(
        error.ArithmeticTrap,
        vm_arith.evalBody(
            &bundle.mir_bundle.bodies.items[div_idx],
            &.{ .{ .scalar_i64 = 10 }, .{ .scalar_i64 = 0 } },
        ),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0507_comptime_arithmetic_trap,
        sink_arith.diagnostics.items[1].code,
    );

    // [3] `@embed_bytes` sandbox rejection (`..` and drive letters -> `E0503`) & VFS success, plus reflection:
    var vfs_map: std.StringHashMapUnmanaged([]const u8) = .empty;
    defer vfs_map.deinit(allocator);
    try vfs_map.put(allocator, "assets/magic.bin", "COREX");

    var vm_refl = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink_arith,
        .{ .virtual_files = &vfs_map },
    );
    defer vm_refl.deinit();

    try std.testing.expectError(
        error.ForbiddenOperation,
        vm_refl.evalEmbedBytesSlot("../secret.txt", .str_ty),
    );
    try std.testing.expectError(
        error.ForbiddenOperation,
        vm_refl.evalEmbedBytesSlot("C:\\Windows\\win.ini", .str_ty),
    );
    const embed_slot = try vm_refl.evalEmbedBytesSlot("assets/magic.bin", .str_ty);
    const embed_bytes = try vm_refl.readStrSlotBytes(embed_slot);
    defer allocator.free(embed_bytes);
    try std.testing.expectEqualStrings("COREX", embed_bytes);

    const size_cv = try vm_refl.evalReflectionIntrinsic(.size_of, &.{.i64_ty}, &.{}, &.{}, null);
    try std.testing.expectEqual(@as(i128, 8), size_cv.int_val);
    const name_cv = try vm_refl.evalReflectionIntrinsic(.type_name, &.{.i64_ty}, &.{}, &.{}, null);
    try std.testing.expectEqualStrings("i64", bundle.hir_bundle.interner.get(name_cv.str_val));
}

test "test_mir_vm_pure_call_memo_pointer_offset_rodata_fn_ptr_and_slot_recycling" {
    const allocator = std.testing.allocator;
    const source =
        \\pub fn read_elem(ptr: &i64): i64 {
        \\    return ptr.*;
        \\}
        \\
        \\pub fn inc_one(val: i64): i64 {
        \\    return val + 1;
        \\}
        \\
        \\pub fn inc_ten(val: i64): i64 {
        \\    return val + 10;
        \\}
        \\
        \\pub fn apply_cb(cb: fn(i64): i64, val: i64): i64 {
        \\    return cb(val);
        \\}
        \\
        \\pub fn pure_double(val: i64): i64 {
        \\    return val * 2;
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(20),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var memo_cache = PureCallMemoCache.init(allocator);
    defer memo_cache.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        &memo_cache,
        &bundle.hir_bundle.diagnostics,
        .{ .target_layout = TargetLayout.NATIVE_64 },
    );
    defer vm.deinit();

    var read_elem_body: ?*const MirBody = null;
    var apply_cb_body: ?*const MirBody = null;
    var pure_double_body: ?*const MirBody = null;
    var inc_one_fn: ComptimeAllocId = .none;
    var inc_ten_fn: ComptimeAllocId = .none;

    for (bundle.mir_bundle.bodies.items) |*body_ptr| {
        const fn_alloc = try vm.registerBody(body_ptr, .none);
        const fn_name = bundle.hir_bundle.interner.get(body_ptr.name);
        if (std.mem.eql(u8, fn_name, "read_elem")) {
            read_elem_body = body_ptr;
        } else if (std.mem.eql(u8, fn_name, "apply_cb")) {
            apply_cb_body = body_ptr;
        } else if (std.mem.eql(u8, fn_name, "pure_double")) {
            pure_double_body = body_ptr;
        } else if (std.mem.eql(u8, fn_name, "inc_one")) {
            inc_one_fn = fn_alloc;
        } else if (std.mem.eql(u8, fn_name, "inc_ten")) {
            inc_ten_fn = fn_alloc;
        }
    }

    // Same `vm_alloc` at `byte_offset = 0` (`10`) vs `byte_offset = 8` (`20`) MUST NOT collide:
    const arr_alloc = try vm.allocMemory(16, 3, true, false, false, 0, Span.init(FileId.fromInt(20), 0, 0));
    var elem0_bytes: [8]u8 = undefined;
    var elem1_bytes: [8]u8 = undefined;
    std.mem.writeInt(i64, &elem0_bytes, 10, .little);
    std.mem.writeInt(i64, &elem1_bytes, 20, .little);
    try vm.writeScalarBytes(.{ .alloc_id = arr_alloc, .byte_offset = 0 }, 3, &elem0_bytes);
    try vm.writeScalarBytes(.{ .alloc_id = arr_alloc, .byte_offset = 8 }, 3, &elem1_bytes);

    const elem0_res = try vm.evalBody(
        read_elem_body.?,
        &.{.{ .sym_ptr = .{ .alloc_id = arr_alloc, .byte_offset = 0 } }},
    );
    const elem1_res = try vm.evalBody(
        read_elem_body.?,
        &.{.{ .sym_ptr = .{ .alloc_id = arr_alloc, .byte_offset = 8 } }},
    );
    try std.testing.expectEqual(@as(i64, 10), elem0_res.slot.scalar_i64);
    try std.testing.expectEqual(@as(i64, 20), elem1_res.slot.scalar_i64);

    // Distinct `.rodata_blob` pointees (`111` vs `222`) MUST NOT collide in `PureCallMemoCache`:
    var rodata_a_bytes: [8]u8 = undefined;
    var rodata_b_bytes: [8]u8 = undefined;
    std.mem.writeInt(i64, &rodata_a_bytes, 111, .little);
    std.mem.writeInt(i64, &rodata_b_bytes, 222, .little);
    const rodata_a = try rodata_pool.internBlob(&rodata_a_bytes, &.{}, 3);
    const rodata_b = try rodata_pool.internBlob(&rodata_b_bytes, &.{}, 3);

    const ro_res_a = try vm.evalBody(
        read_elem_body.?,
        &.{.{ .sym_ptr = .{ .alloc_id = rodata_a, .byte_offset = 0 } }},
    );
    const ro_res_b = try vm.evalBody(
        read_elem_body.?,
        &.{.{ .sym_ptr = .{ .alloc_id = rodata_b, .byte_offset = 0 } }},
    );
    try std.testing.expectEqual(@as(i64, 111), ro_res_a.slot.scalar_i64);
    try std.testing.expectEqual(@as(i64, 222), ro_res_b.slot.scalar_i64);

    // `.fn_or_none` function-pointer arguments disable `PureCallMemoCache` insertion:
    const inserts_before_fn_ptr = memo_cache.insert_count;
    const cb_res_one = try vm.evalBody(
        apply_cb_body.?,
        &.{ .{ .sym_ptr = .{ .alloc_id = inc_one_fn, .byte_offset = 0 } }, .{ .scalar_i64 = 5 } },
    );
    const cb_res_ten = try vm.evalBody(
        apply_cb_body.?,
        &.{ .{ .sym_ptr = .{ .alloc_id = inc_ten_fn, .byte_offset = 0 } }, .{ .scalar_i64 = 5 } },
    );
    try std.testing.expectEqual(@as(i64, 6), cb_res_one.slot.scalar_i64);
    try std.testing.expectEqual(@as(i64, 15), cb_res_ten.slot.scalar_i64);
    // `apply_cb` itself was NOT memoized (`inc_one` and `inc_ten` scalar subcalls were):
    try std.testing.expectEqual(inserts_before_fn_ptr + 2, memo_cache.insert_count);

    // Churning `5,000` distinct pure calls recycles `free_slots` so `entries.items.len <= MAX_MEMO_ENTRIES`:
    var call_idx: i64 = 0;
    while (call_idx < 5_000) : (call_idx += 1) {
        const dbl_res = try vm.evalBody(pure_double_body.?, &.{.{ .scalar_i64 = call_idx }});
        try std.testing.expectEqual(call_idx * 2, dbl_res.slot.scalar_i64);
    }
    try std.testing.expect(memo_cache.live_count <= MAX_MEMO_ENTRIES);
    try std.testing.expect(memo_cache.entries.items.len <= MAX_MEMO_ENTRIES);
}

test "test_mir_vm_embed_bytes_rejects_dot_windows_devices_and_prefix_escapes" {
    const allocator = std.testing.allocator;
    const forbidden_paths = [_][]const u8{
        "",
        ".",
        "./secret.bin",
        "assets/./secret.bin",
        "CON",
        "con.txt",
        "PRN",
        "aux.dat",
        "NUL",
        "com1.bin",
        "LPT9.rom",
        "assets/NUL.txt",
        "assets/com4.cfg",
    };
    for (forbidden_paths) |bad_path| {
        try std.testing.expect(!isValidSandboxedEmbedPath(bad_path));
    }
    try std.testing.expect(isValidSandboxedEmbedPath("assets/icon.png"));
    try std.testing.expect(isValidSandboxedEmbedPath("assets/console.bin"));

    // Sibling-prefix directory escape (`proj` vs `proj_evil`) MUST be rejected on component boundary:
    try std.testing.expect(!isCanonicalPathWithinRoot("/ws/proj", "/ws/proj"));
    try std.testing.expect(!isCanonicalPathWithinRoot("/ws/proj", "/ws/proj_evil/secret.bin"));
    try std.testing.expect(isCanonicalPathWithinRoot("/ws/proj", "/ws/proj/assets/data.bin"));

    var interner = try StringInterner.init(allocator);
    defer interner.deinit();
    var sym_table = try SymbolTable.init(allocator, &interner);
    defer sym_table.deinit();
    var pool = try InternPool.init(allocator);
    defer pool.deinit();
    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var diag_sink = DiagnosticSink.init(allocator);
    defer diag_sink.deinit();

    var vfs_map: std.StringHashMapUnmanaged([]const u8) = .empty;
    defer vfs_map.deinit(allocator);
    try vfs_map.put(allocator, "CON", "FORBIDDEN");
    try vfs_map.put(allocator, ".", "FORBIDDEN");

    var vm = try MirVm.init(
        allocator,
        &interner,
        &pool,
        &sym_table,
        &rodata_pool,
        null,
        &diag_sink,
        .{ .virtual_files = &vfs_map },
    );
    defer vm.deinit();

    try std.testing.expectError(error.ForbiddenOperation, vm.evalEmbedBytesSlot("CON", .str_ty));
    try std.testing.expectError(error.ForbiddenOperation, vm.evalEmbedBytesSlot(".", .str_ty));
    try std.testing.expectEqual(
        DiagnosticCode.e0326_embed_path_escape,
        diag_sink.diagnostics.items[0].code,
    );
}

test "test_mir_vm_array_repeat_provenance_linear_time_and_step_budget_e0501" {
    const allocator = std.testing.allocator;
    const source =
        \\pub fn build_repeated_refs(): i64 {
        \\    let target_val: i64 = 77;
        \\    let big_refs: [&i64; 50000] = [&target_val; 50000];
        \\    return big_refs[49999].*;
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(21),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();

    // Tight step budget (`500`) traps `[&target_val; 50000]` deterministically with `E0501`:
    var sink_limited = DiagnosticSink.init(allocator);
    defer sink_limited.deinit();
    var vm_limited = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink_limited,
        .{ .step_budget = 500 },
    );
    defer vm_limited.deinit();
    try std.testing.expectError(
        error.StepLimitExceeded,
        vm_limited.evalBody(&bundle.mir_bundle.bodies.items[0], &.{}),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0501_comptime_step_limit_exceeded,
        sink_limited.diagnostics.items[0].code,
    );

    // Monotonic tail fast-path completes `50,000` pointer elements in $O(N)$ linear time:
    var vm_fast = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        null,
        .{ .step_budget = 250_000 },
    );
    defer vm_fast.deinit();
    const fast_res = try vm_fast.evalBody(&bundle.mir_bundle.bodies.items[0], &.{});
    try std.testing.expectEqual(@as(i64, 77), fast_res.slot.scalar_i64);
}

test "test_mir_vm_advance_symbolic_ptr_u32_overflow_loop_uaf_e0506_and_alias_implements" {
    const allocator = std.testing.allocator;
    const source =
        \\type CounterAlias = i32;
        \\
        \\pub fn loop_uaf(): i64 {
        \\    var outer_val: i64 = 100;
        \\    var saved_ref: &i64 = &outer_val;
        \\    var iter: i64 = 0;
        \\    while iter < 2 {
        \\        let inner_val: i64 = 42;
        \\        if iter == 0 {
        \\            saved_ref = &inner_val;
        \\        } else {
        \\            return saved_ref.*;
        \\        }
        \\        iter = iter + 1;
        \\    }
        \\    return saved_ref.*;
        \\}
        \\
        \\pub fn check_alias_implements(): bool {
        \\    return @implements[CounterAlias, Number]();
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(22),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var diag_sink = DiagnosticSink.init(allocator);
    defer diag_sink.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &diag_sink,
        .{},
    );
    defer vm.deinit();

    // `advanceSymbolicPtr` traps with `E0504` on `u32` byte-offset overflow instead of wrapping:
    const dummy_alloc = try vm.allocMemory(32, 3, true, false, true, 0, Span.init(FileId.fromInt(22), 0, 0));
    try std.testing.expectError(
        error.OutOfBounds,
        vm.advanceSymbolicPtr(.{ .alloc_id = dummy_alloc, .byte_offset = 16 }, std.math.maxInt(u32)),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0504_comptime_out_of_bounds,
        diag_sink.diagnostics.items[0].code,
    );

    // Loop-scoped stack local invalidated on `ghost_storage_deinit` traps with `E0506` on next iteration:
    const uaf_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "loop_uaf").?;
    try std.testing.expectError(error.InvalidPointer, vm.evalBody(uaf_body, &.{}));
    try std.testing.expectEqual(
        DiagnosticCode.e0506_comptime_invalid_pointer,
        diag_sink.diagnostics.items[1].code,
    );

    // `@implements[CounterAlias, Number]()` unwraps `type` alias and evaluates to `true`:
    const impl_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "check_alias_implements").?;
    const impl_res = try vm.evalBody(impl_body, &.{});
    try std.testing.expectEqual(@as(u64, 1), impl_res.slot.scalar_u64);
}

test "test_mir_vm_rodata_promotion_uninit_leaf_e0505_padding_subslice_and_cycle_e0503" {
    const allocator = std.testing.allocator;
    const source =
        \\@repr(C)
        \\pub struct PaddedPair {
        \\    pub flag: u8,
        \\    pub count: u64,
        \\}
        \\
        \\pub struct NativePaddedPair {
        \\    pub flag: u8,
        \\    pub count: u64,
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(23),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var padded_ty: TypeId = .err_ty;
    var native_padded_ty: TypeId = .err_ty;
    for (bundle.hir_bundle.sym_table.symbols.items) |sym_item| {
        if (sym_item.kind == .struct_sym and std.mem.eql(u8, sym_item.name_text, "PaddedPair")) {
            padded_ty = sym_item.type_id;
        } else if (sym_item.kind == .struct_sym and std.mem.eql(u8, sym_item.name_text, "NativePaddedPair")) {
            native_padded_ty = sym_item.type_id;
        }
    }
    try std.testing.expect(!padded_ty.isError());
    try std.testing.expect(!native_padded_ty.isError());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var diag_sink = DiagnosticSink.init(allocator);
    defer diag_sink.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &diag_sink,
        .{},
    );
    defer vm.deinit();

    // [1] Uninitialized non-padding leaf field (`count` at offset `8..16`) MUST trap with `E0505`:
    const partial_alloc = try vm.allocMemory(16, 3, true, false, false, 0, Span.init(FileId.fromInt(23), 0, 0));
    try vm.writeScalarBytes(.{ .alloc_id = partial_alloc, .byte_offset = 0 }, 0, &.{9});
    try std.testing.expectError(
        error.UninitializedRead,
        vm.promoteSnapshotToRodata(.{ .alloc_id = partial_alloc, .byte_offset = 0 }, padded_ty),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0505_comptime_uninitialized_read,
        diag_sink.diagnostics.items[0].code,
    );

    // [2] Initialized leaf fields with uninitialized alignment padding (`1..8`) canonicalize padding to `0`:
    @memset(vm.allocations.items[partial_alloc.payloadIndex()].bytes[1..8], 0xAA);
    var count_bytes: [8]u8 = undefined;
    std.mem.writeInt(u64, &count_bytes, 99, .little);
    try vm.writeScalarBytes(.{ .alloc_id = partial_alloc, .byte_offset = 8 }, 3, &count_bytes);
    const promoted_pair = try vm.promoteSnapshotToRodata(.{ .alloc_id = partial_alloc, .byte_offset = 0 }, padded_ty);
    const pair_blob = rodata_pool.getBlob(promoted_pair.payloadIndex()).?;
    try std.testing.expectEqual(@as(u8, 9), pair_blob.bytes[0]);
    for (pair_blob.bytes[1..8]) |pad_byte| {
        try std.testing.expectEqual(@as(u8, 0), pad_byte);
    }
    try std.testing.expectEqual(@as(u64, 99), std.mem.readInt(u64, pair_blob.bytes[8..16], .little));

    // Companion native-reordered struct (`count: u64` at `0..8`, `flag: u8` at `8`, tail pad `9..16`):
    const nat_alloc = try vm.allocMemory(16, 3, true, false, false, 0, Span.init(FileId.fromInt(23), 0, 0));
    @memset(vm.allocations.items[nat_alloc.payloadIndex()].bytes[9..16], 0xCC);
    try vm.writeScalarBytes(.{ .alloc_id = nat_alloc, .byte_offset = 0 }, 3, &count_bytes);
    try vm.writeScalarBytes(.{ .alloc_id = nat_alloc, .byte_offset = 8 }, 0, &.{7});
    const promoted_nat = try vm.promoteSnapshotToRodata(.{ .alloc_id = nat_alloc, .byte_offset = 0 }, native_padded_ty);
    const nat_blob = rodata_pool.getBlob(promoted_nat.payloadIndex()).?;
    try std.testing.expectEqual(@as(u64, 99), std.mem.readInt(u64, nat_blob.bytes[0..8], .little));
    try std.testing.expectEqual(@as(u8, 7), nat_blob.bytes[8]);
    for (nat_blob.bytes[9..16]) |pad_byte| {
        try std.testing.expectEqual(@as(u8, 0), pad_byte);
    }

    // [3] `.string_lit` sub-slice promotion (`byte_offset = 2`, `[u8; 3]`) copies exact sub-slice bytes:
    const lit_sym = try bundle.hir_bundle.interner.intern("xxABCzz");
    const arr_u8_3 = try bundle.hir_bundle.pool.internArray(.u8_ty, 3, false);
    const sub_blob_id = try vm.promoteSnapshotToRodata(
        .{ .alloc_id = ComptimeAllocId.fromStringId(lit_sym), .byte_offset = 2 },
        arr_u8_3,
    );
    try std.testing.expectEqualStrings("ABC", rodata_pool.getBlob(sub_blob_id.payloadIndex()).?.bytes);

    // [4] Cyclic `vm_alloc` pointer provenance graph (`node_a <-> node_b`) traps cleanly with `E0503`:
    const ptr_u8_ty = try bundle.hir_bundle.pool.internRawPtr(.u8_ty, false);
    const node_a = try vm.allocMemory(8, 3, true, false, false, 0, Span.init(FileId.fromInt(23), 0, 0));
    const node_b = try vm.allocMemory(8, 3, true, false, false, 0, Span.init(FileId.fromInt(23), 0, 0));
    try vm.writePointerAt(.{ .alloc_id = node_a, .byte_offset = 0 }, 3, .{ .alloc_id = node_b, .byte_offset = 0 });
    try vm.writePointerAt(.{ .alloc_id = node_b, .byte_offset = 0 }, 3, .{ .alloc_id = node_a, .byte_offset = 0 });
    try std.testing.expectError(
        error.ForbiddenOperation,
        vm.promoteSnapshotToRodata(.{ .alloc_id = node_a, .byte_offset = 0 }, ptr_u8_ty),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0503_forbidden_comptime_operation,
        diag_sink.diagnostics.items[1].code,
    );
}

test "test_mir_vm_narrow_wire_zero_pad_drops_subscript_defer_and_e0326" {
    const allocator = std.testing.allocator;
    const source =
        \\@repr(C, zero_pad: true)
        \\pub struct WirePacket {
        \\    pub tag: u8,
        \\    pub payload: u32,
        \\}
        \\pub struct TrackedLeaf {
        \\    pub id: i64,
        \\}
        \\impl TrackedLeaf {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.id);
        \\    }
        \\}
        \\pub struct TrackedPair {
        \\    pub first: TrackedLeaf,
        \\    pub second: TrackedLeaf,
        \\}
        \\impl TrackedPair {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(900);
        \\    }
        \\}
        \\pub fn run_narrow(val: i32): u8 {
        \\    return val.narrow[u8]();
        \\}
        \\pub fn run_try_narrow(val: i32): i32 {
        \\    return match val.try_narrow[u8]() {
        \\        .Some(converted) => converted as i32,
        \\        .None => -1,
        \\    };
        \\}
        \\pub fn run_wire_roundtrip(tag_in: u8, pay_in: u32): u32 {
        \\    let pkt = WirePacket { tag: tag_in, payload: pay_in };
        \\    let raw_slice: &[u8] = pkt.as_bytes();
        \\    let pad_sum: u32 = (raw_slice[1] as u32) + (raw_slice[2] as u32) + (raw_slice[3] as u32);
        \\    let raw_u64: u64 = @bit_cast[u64](pkt);
        \\    let back_pkt: WirePacket = @bit_cast[WirePacket](raw_u64);
        \\    let parsed_opt: WirePacket? = @from_bytes[WirePacket](raw_slice);
        \\    let viewed_opt: (&WirePacket)? = @view_bytes[WirePacket](raw_slice);
        \\    let short_bytes: [u8; 3] = [1, 2, 3];
        \\    let short_slice: &[u8] = short_bytes.as_bytes();
        \\    let short_none: WirePacket? = @from_bytes[WirePacket](short_slice);
        \\    let short_penalty: u32 = match short_none {
        \\        .Some(_) => 9999,
        \\        .None => 0,
        \\    };
        \\    return short_penalty + match parsed_opt {
        \\        .Some(parsed) => match viewed_opt {
        \\            .Some(viewed) => pad_sum + (back_pkt.tag as u32) + parsed.payload + (viewed.tag as u32),
        \\            .None => 8888,
        \\        },
        \\        .None => 7777,
        \\    };
        \\}
        \\pub fn fallible_probe(should_fail: bool): i32!i32 {
        \\    if should_fail { return .Err(77); }
        \\    return .Ok(5);
        \\}
        \\pub struct LoggedArr {
        \\    pub arr: [i32; 2],
        \\}
        \\impl LoggedArr {
        \\    pub subscript(log_ptr: *mut i32, idx: usize): i32 {
        \\        let {
        \\            unsafe { log_ptr.* = log_ptr.* * 10 + 1; }
        \\            defer { unsafe { log_ptr.* = log_ptr.* * 10 + 2; } }
        \\            yield self.arr[idx];
        \\        }
        \\    }
        \\}
        \\pub fn test_subscript_defer_before_errdefer(out_obs: &mut i32): i32!i32 {
        \\    let holder = LoggedArr { arr: [10, 20] };
        \\    var trace_acc: i32 = 0;
        \\    errdefer { out_obs.* = trace_acc; }
        \\    let elem_ref: &i32 = &holder[&raw mut trace_acc, 0];
        \\    let probed: i32 = fallible_probe(true)?;
        \\    return .Ok(elem_ref.* + probed);
        \\}
        \\pub fn check_subscript_error_order(): i32 {
        \\    var observed_in_errdefer: i32 = -1;
        \\    let outcome: i32 = match test_subscript_defer_before_errdefer(&mut observed_in_errdefer) {
        \\        .Ok(val) => val,
        \\        .Err(_) => 0,
        \\    };
        \\    return observed_in_errdefer + outcome;
        \\}
        \\pub fn make_tracked_pair(): i64 {
        \\    var pair = TrackedPair {
        \\        first: TrackedLeaf { id: 10 },
        \\        second: TrackedLeaf { id: 20 },
        \\    };
        \\    let pair_ref: &TrackedPair = &pair;
        \\    return pair_ref.first.id + pair_ref.second.id;
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(92),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    // Inject `drop_in_place(pair)` into `make_tracked_pair` to exercise reverse-order destructor execution:
    for (bundle.mir_bundle.bodies.items) |*body_mut| {
        if (!std.mem.eql(u8, bundle.hir_bundle.interner.get(body_mut.name), "make_tracked_pair")) continue;
        var pair_lid: ?mir.LocalId = null;
        for (body_mut.locals.items, 0..) |loc_item, loc_idx| {
            if (loc_idx == 0 or !loc_item.flags().is_address_taken) continue;
            const node = bundle.hir_bundle.pool.getNode(bundle.hir_bundle.pool.unwrapUnderlyingType(loc_item.type_id));
            if (node.tag == .struct_ty) {
                const sym = bundle.hir_bundle.sym_table.getSymbol(SymbolIndex.fromInt(node.rhs));
                if (std.mem.eql(u8, sym.name_text, "TrackedPair")) {
                    pair_lid = mir.LocalId.fromInt(@intCast(loc_idx));
                    break;
                }
            }
        }
        if (pair_lid) |lid| {
            const pair_ty = body_mut.locals.items[lid.asInt()].type_id;
            const pair_place = PlaceId.fromInt(@intCast(body_mut.places.items.len));
            try body_mut.places.append(allocator, .{ .base = lid.asInt(), .proj_start = 0, .proj_len = 0 });
            const drop_inst = try body_mut.appendInst(.{
                .op = .intrinsic_op,
                .flags = .{ .has_side_effects = true, .is_synthetic = true },
                .aux_u16 = @backingInt(MirIntrinsicKind.drop_in_place),
                .type_id = pair_ty,
                .operands = .{ .lhs = pair_place.asInt(), .rhs = mir.NONE_U32 },
            }, .none);
            const last_bb = &body_mut.blocks.items[0];
            var insert_pos: usize = last_bb.inst_start + last_bb.inst_len;
            for (last_bb.inst_start..last_bb.inst_start + last_bb.inst_len) |scan_pos| {
                const scan_inst = body_mut.getInst(body_mut.block_insts.items[scan_pos]);
                if (scan_inst.op == .ghost_storage_deinit and scan_inst.operands.lhs == lid.asInt()) {
                    insert_pos = scan_pos;
                    break;
                }
            }
            try body_mut.block_insts.insert(allocator, insert_pos, drop_inst);
            last_bb.inst_len += 1;
        }
    }

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink,
        .{},
    );
    defer vm.deinit();
    for (bundle.mir_bundle.bodies.items) |*body_item| {
        _ = try vm.registerBody(body_item, body_item.symbol_index);
    }

    // [1] `.narrow` & `.try_narrow`:
    const narrow_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "run_narrow").?;
    const narrow_ok = try vm.evalBody(narrow_body, &[_]RegSlot{.{ .scalar_i64 = 200 }});
    try std.testing.expectEqual(@as(u64, 200), narrow_ok.slot.scalar_u64);
    try std.testing.expectError(
        error.IntegerOverflow,
        vm.evalBody(narrow_body, &[_]RegSlot{.{ .scalar_i64 = 300 }}),
    );
    try std.testing.expectEqual(
        DiagnosticCode.e0502_integer_constant_overflow,
        sink.diagnostics.items[0].code,
    );

    const try_narrow_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "run_try_narrow").?;
    const try_some = try vm.evalBody(try_narrow_body, &[_]RegSlot{.{ .scalar_i64 = 42 }});
    try std.testing.expectEqual(@as(i64, 42), try_some.slot.scalar_i64);
    const try_none = try vm.evalBody(try_narrow_body, &[_]RegSlot{.{ .scalar_i64 = -5 }});
    try std.testing.expectEqual(@as(i64, -1), try_none.slot.scalar_i64);

    // [2] `@zero_pad` + `.as_bytes()` + `@bit_cast` + `@from_bytes` + `@view_bytes`:
    const wire_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "run_wire_roundtrip").?;
    const wire_res = try vm.evalBody(
        wire_body,
        &[_]RegSlot{ .{ .scalar_u64 = 7 }, .{ .scalar_u64 = 100 } },
    );
    try std.testing.expectEqual(@as(u64, 0 + 7 + 100 + 7), wire_res.slot.scalar_u64);

    // [3] `Fix-06B`: `subscript` post-yield + `defer` execute BEFORE caller `errdefer` on `?` early return (`1 -> 12`):
    const sub_err_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "check_subscript_error_order").?;
    const sub_err_res = try vm.evalBody(sub_err_body, &.{});
    try std.testing.expectEqual(@as(i64, 12), sub_err_res.slot.scalar_i64);

    // [4] `drop_in_place` + `@drop_trace` outer-then-reverse-field order (`900`, `20`, `10`):
    const drop_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "make_tracked_pair").?;
    _ = try vm.evalBody(drop_body, &.{});
    try std.testing.expectEqualSlices(i64, &[_]i64{ 900, 20, 10 }, vm.asDropTraceSlice());

    // [5] Virtual heap leak ledger & `E0506` double-free / UAF traps:
    try std.testing.expectEqual(@as(u32, 0), vm.countUnfreedHeapAllocations());
    const heap_ptr = try vm.allocHeapMemory(16, 3, Span.init(FileId.fromInt(92), 0, 0));
    try std.testing.expectEqual(@as(u32, 1), vm.countUnfreedHeapAllocations());
    try vm.writeScalarBytes(heap_ptr, 0, &[_]u8{ 1, 2, 3, 4 });
    try vm.freeHeapMemory(heap_ptr);
    try std.testing.expectEqual(@as(u32, 0), vm.countUnfreedHeapAllocations());
    try std.testing.expectError(error.InvalidPointer, vm.freeHeapMemory(heap_ptr));
    var uaf_buf: [4]u8 = undefined;
    try std.testing.expectError(error.InvalidPointer, vm.readScalarBytes(heap_ptr, 0, &uaf_buf));

    // [6] `Fix-17` Gate D: `@embed_bytes` path escape emits `E0326`:
    sink.diagnostics.clearRetainingCapacity();
    try std.testing.expectError(error.ForbiddenOperation, vm.evalEmbedBytesSlot("../escape.bin", .str_ty));
    try std.testing.expectEqual(
        DiagnosticCode.e0326_embed_path_escape,
        sink.diagnostics.items[0].code,
    );
}

test "test_mir_vm_source_loc_fmt_atomics_bytes_and_simd_bit_not" {
    const allocator = std.testing.allocator;
    const source =
        \\pub enum MemoryOrder: u8 {
        \\    Relaxed = 0,
        \\    Consume = 1,
        \\    Acquire = 2,
        \\    Release = 3,
        \\    AcqRel = 4,
        \\    SeqCst = 5,
        \\}
        \\pub struct AtomicBox {
        \\    pub val: u32,
        \\}
        \\impl AtomicBox {
        \\    pub fn fetch_add(&self, delta: u32, order: MemoryOrder): u32 {
        \\        return unsafe { @atomic_rmw_add((&raw self.val) as *mut u32, delta, order as u8) };
        \\    }
        \\    pub fn load(&self, order: MemoryOrder): u32 {
        \\        return unsafe { @atomic_load(&raw self.val, order as u8) };
        \\    }
        \\}
        \\pub fn probe_source_loc(loc: SourceLoc = @caller_location()): u32 {
        \\    let file_len: u32 = loc.file.len() as u32;
        \\    return loc.line * 100 + (@caller_location().col) + file_len;
        \\}
        \\pub fn call_source_loc(): u32 {
        \\    return probe_source_loc();
        \\}
        \\pub fn static_fmt_args(): FmtArgs {
        \\    let msg: FmtArgs = "static-ok";
        \\    return msg;
        \\}
        \\pub enum SignedKind: i16 {
        \\    Low = -5,
        \\    High = 9,
        \\}
        \\pub fn render_specs(num: u32, label: str): str {
        \\    let neg: i32 = -1;
        \\    let sk: SignedKind = .Low;
        \\    let dyn_fa: FmtArgs = f"k={num:02x},{sk:?}";
        \\    return f"{num:08x}|{label:>6}|{num=}|{neg:x}|{dyn_fa}";
        \\}
        \\pub fn run_atomic_and_raw_and_bytes(): u32 {
        \\    let counter = AtomicBox { val: 10 };
        \\    let prev0: u32 = counter.fetch_add(5, .Relaxed);
        \\    let prev1: u32 = counter.fetch_add(7, .Consume);
        \\    let prev2: u32 = counter.fetch_add(3, .SeqCst);
        \\    let cur: u32 = counter.load(.Acquire);
        \\    var scratch: u32 = 1;
        \\    let raw_mut_p: *mut u32 = &raw mut scratch;
        \\    let opaque_p: *mut opaque = raw_mut_p as *mut opaque;
        \\    unsafe { (opaque_p as *mut u32).* = 9; }
        \\    let bytes_ref: &[u8; 3] = b"ABC";
        \\    let vec: [u8; 4] = [0xF0, 0x0F, 0xAA, 0x55];
        \\    let inv: [u8; 4] = ~vec;
        \\    let sk: SignedKind = .Low;
        \\    let sk_tag: u32 = match sk {
        \\        .Low => 1,
        \\        .High => 2,
        \\    };
        \\    return prev0 + prev1 + prev2 + cur + scratch + (bytes_ref[0] as u32) + (inv[0] as u32) + sk_tag;
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(96),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink,
        .{},
    );
    defer vm.deinit();
    for (bundle.mir_bundle.bodies.items) |*body_item| {
        _ = try vm.registerBody(body_item, body_item.symbol_index);
    }

    // [1] `SourceLoc` place `.field` projection (`loc.file`, `loc.line`) & RValue `aggregate_extract` (`@caller_location().col`):
    const loc_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "call_source_loc").?;
    const loc_res = try vm.evalBody(loc_body, &.{});
    try std.testing.expect(loc_res.slot.scalar_u64 > 2500);

    // [2] 0-hole `FmtArgs` returned across stack frame boundary without dangling stack pointer (`E0506`):
    const static_fmt_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "static_fmt_args").?;
    const static_fmt_res = try vm.evalBody(static_fmt_body, &.{});
    const static_fmt_bytes = try vm.readStrOrFmtArgsSlotBytes(.fmt_args_ty, static_fmt_res.slot);
    defer allocator.free(static_fmt_bytes);
    try std.testing.expectEqualStrings("static-ok", static_fmt_bytes);

    // [3] `MirIntrinsicKind.fmt_value` (`{num:08x}`, `{label:>6}`, `{num=}`):
    const specs_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "render_specs").?;
    const hi_sym = try bundle.hir_bundle.interner.intern("hi");
    const hi_slot = try vm.makeFatSliceSlot(
        .str_ty,
        .{ .alloc_id = ComptimeAllocId.fromStringId(hi_sym), .byte_offset = 0 },
        2,
    );
    const specs_res = try vm.evalBody(specs_body, &[_]RegSlot{ .{ .scalar_u64 = 0x2a }, hi_slot });
    const specs_bytes = try vm.readStrSlotBytes(specs_res.slot);
    defer allocator.free(specs_bytes);
    try std.testing.expectEqualStrings("0000002a|    hi|num=42|ffffffff|k=2a,Low", specs_bytes);

    // [4] `Atomic*` interior mutability on `let counter`, `MemoryOrder` `0..5`, `&raw mut` / `*mut opaque`, `b"ABC"`, and SIMD `~vec`:
    const atomic_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "run_atomic_and_raw_and_bytes").?;
    const atomic_res = try vm.evalBody(atomic_body, &.{});
    // `10 + 15 + 22 + 25 + 9 + 65 + 15 + 1 = 162`:
    try std.testing.expectEqual(@as(u64, 162), atomic_res.slot.scalar_u64);
}

test "test_mir_vm_zero_env_own_closure_uaf_cmpxchg_and_float_fmt" {
    const allocator = std.testing.allocator;
    const source =
        \\pub struct DropCounter {
        \\    pub tag_id: i64,
        \\}
        \\impl Drop for DropCounter {
        \\    pub fn drop(&mut self) {
        \\        @drop_trace(self.tag_id);
        \\    }
        \\}
        \\pub fn eval_zero_env_own_closure_niche(): i32 {
        \\    let some_cb: (own |i32|: i32)? = .Some(own |val: i32|: i32 { return val + 40; });
        \\    let none_cb: (own |i32|: i32)? = .None;
        \\    let hit_val: i32 = match some_cb {
        \\        .Some(cb_fn) => cb_fn(2),
        \\        .None => -100,
        \\    };
        \\    let miss_val: i32 = match none_cb {
        \\        .Some(cb_fn2) => cb_fn2(2),
        \\        .None => 7,
        \\    };
        \\    return hit_val + miss_val;
        \\}
        \\pub fn make_heap_own_closure(seed: i64): (own |i64|: i64) {
        \\    let guard = DropCounter { tag_id: seed };
        \\    return own |delta: i64|: i64 {
        \\        return guard.tag_id + delta;
        \\    };
        \\}
        \\pub fn run_heap_own_closure_scope(): i64 {
        \\    let heap_cb: own |i64|: i64 = make_heap_own_closure(30);
        \\    return heap_cb(12);
        \\}
        \\pub fn probe_cmpxchg_six_arg(weak_flag: u8): u32 {
        \\    var cell: u32 = 10;
        \\    let (prev_val, is_ok) = unsafe {
        \\        @atomic_cmpxchg(&raw mut cell, 10_u32, 25_u32, 5_u8, 5_u8, weak_flag != 0)
        \\    };
        \\    if is_ok {
        \\        return prev_val + cell;
        \\    }
        \\    return cell;
        \\}
        \\pub fn render_float_parity(seed_five: f64): str {
        \\    let f_tiny: f64 = 1.0e-13;
        \\    let f_small: f64 = 1.0e-5;
        \\    let f_big: f64 = 1.0e16;
        \\    let zero_f: f64 = seed_five - 5.0;
        \\    let f_nan: f64 = zero_f / zero_f;
        \\    let f_inf: f64 = 1.0 / zero_f;
        \\    let f_ninf: f64 = -1.0 / zero_f;
        \\    let part_a: str = f"{seed_five}|{seed_five:?}|{f_tiny}|{f_small}|{f_big}";
        \\    let part_b: str = f"{f_nan}|{f_nan:+}|{f_nan:E}|{f_inf}|{f_inf:+}|{f_ninf}|{f_inf:E}|{f_ninf:E}";
        \\    return f"{part_a}|{part_b}";
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(97),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    // Inject `drop_in_place(heap_cb)` into `run_heap_own_closure_scope` (`mir_vm` sits below `mir_sast`):
    for (bundle.mir_bundle.bodies.items) |*body_mut| {
        if (!std.mem.eql(u8, bundle.hir_bundle.interner.get(body_mut.name), "run_heap_own_closure_scope")) continue;
        for (body_mut.locals.items, 0..) |loc_item, loc_idx| {
            if (loc_idx == 0 or loc_item.type_id.isPrimitiveOrSentinel()) continue;
            if (bundle.hir_bundle.pool.getTag(loc_item.type_id) != .closure_ty) continue;
            const clos_place = PlaceId.fromInt(@intCast(body_mut.places.items.len));
            try body_mut.places.append(allocator, .{ .base = @intCast(loc_idx), .proj_start = 0, .proj_len = 0 });
            const drop_inst = try body_mut.appendInst(.{
                .op = .intrinsic_op,
                .flags = .{ .has_side_effects = true, .is_synthetic = true },
                .aux_u16 = @backingInt(MirIntrinsicKind.drop_in_place),
                .type_id = loc_item.type_id,
                .operands = .{ .lhs = clos_place.asInt(), .rhs = mir.NONE_U32 },
            }, .none);
            const last_bb = &body_mut.blocks.items[body_mut.blocks.items.len - 1];
            var insert_pos: usize = last_bb.inst_start + last_bb.inst_len;
            for (last_bb.inst_start..last_bb.inst_start + last_bb.inst_len) |scan_pos| {
                const scan_inst = body_mut.getInst(body_mut.block_insts.items[scan_pos]);
                if (scan_inst.op == .ghost_storage_deinit and scan_inst.operands.lhs == @as(u32, @intCast(loc_idx))) {
                    insert_pos = scan_pos;
                    break;
                }
            }
            try body_mut.block_insts.insert(allocator, insert_pos, drop_inst);
            last_bb.inst_len += 1;
            break;
        }
    }

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink,
        .{},
    );
    defer vm.deinit();
    for (bundle.mir_bundle.bodies.items) |*body_item| {
        _ = try vm.registerBody(body_item, body_item.symbol_index);
    }

    // [1] Verify 0-byte-env 3-word `own` closure inside `Option` niche (`42 + 7 = 49`):
    const niche_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "eval_zero_env_own_closure_niche").?;
    const niche_res = try vm.evalBody(niche_body, &.{});
    try std.testing.expectEqual(@as(i64, 49), niche_res.slot.scalar_i64);
    try std.testing.expectEqual(@as(u32, 0), vm.countUnfreedHeapAllocations());

    // [2] Verify 3-word heap closure drop trace, `live_heap_allocs` tracking, and `E0506` UAF invalidation:
    const scope_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "run_heap_own_closure_scope").?;
    const scope_res = try vm.evalBody(scope_body, &.{});
    try std.testing.expectEqual(@as(i64, 42), scope_res.slot.scalar_i64);
    try std.testing.expectEqualSlices(i64, &[_]i64{30}, vm.asDropTraceSlice());
    try std.testing.expectEqual(@as(u32, 0), vm.countUnfreedHeapAllocations());

    const make_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "make_heap_own_closure").?;
    const leaked_clos = try vm.evalBody(make_body, &[_]RegSlot{.{ .scalar_i64 = 77 }});
    try std.testing.expectEqual(@as(u32, 1), vm.countUnfreedHeapAllocations());
    const env_ptr = try vm.readPointerAt(leaked_clos.slot.sym_ptr, vm.options.target_layout.ptr_align_log2);
    try vm.dropPlaceInVm(leaked_clos.slot.sym_ptr, make_body.ret_ty);
    try std.testing.expectEqual(@as(u32, 0), vm.countUnfreedHeapAllocations());
    try std.testing.expectEqualSlices(i64, &[_]i64{ 30, 77 }, vm.asDropTraceSlice());
    try std.testing.expectError(error.InvalidPointer, vm.loadTypedSlotFromMemory(env_ptr, .i64_ty));

    // [3] Verify 6-arg `@atomic_cmpxchg(…, is_weak)` evaluation (`10 + 25 = 35`):
    const cmpxchg_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "probe_cmpxchg_six_arg").?;
    const cmpxchg_res = try vm.evalBody(cmpxchg_body, &[_]RegSlot{.{ .scalar_u64 = 1 }});
    try std.testing.expectEqual(@as(u64, 35), cmpxchg_res.slot.scalar_u64);

    // [4] Verify float `FmtSpec` parity (`5.0`, `1e-13`, `1e-5`, `1e16`, `NaN`, `Inf`):
    const flt_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "render_float_parity").?;
    const flt_res = try vm.evalBody(flt_body, &[_]RegSlot{.{ .scalar_f64 = 5.0 }});
    const flt_str = try vm.readStrSlotBytes(flt_res.slot);
    defer allocator.free(flt_str);
    try std.testing.expectEqualStrings(
        "5|5|1e-13|1e-5|1e16|nan|nan|NAN|inf|+inf|-inf|INF|-INF",
        flt_str,
    );
}

test "test_dr24_mir_vm_packed_cap_align_plain_braces_and_inline_if" {
    const allocator = std.testing.allocator;
    const source =
        \\@repr(C, packed: 2, align: 8, zero_pad: true)
        \\pub struct PackedHeader {
        \\    pub tag: u8,
        \\    pub word: u32,
        \\}
        \\pub fn eval_packed_and_inline_if(flag: bool, val: u32): u32 {
        \\    let hdr = PackedHeader { tag: 3, word: val };
        \\    let json_len: u32 = "{\"ok\": true}".len() as u32;
        \\    let picked: u32 = if flag => hdr.word + (hdr.tag as u32) else 99;
        \\    return (@size_of[PackedHeader]() as u32) + (@align_of[PackedHeader]() as u32) + json_len + picked;
        \\}
    ;

    var bundle = try mir.lowerSourceToMir(
        allocator,
        FileId.fromInt(98),
        source,
        TargetLayout.NATIVE_64,
        .{},
    );
    defer bundle.deinit();
    try std.testing.expect(!bundle.hir_bundle.diagnostics.hasErrors());

    var rodata_pool = RodataPool.init(allocator);
    defer rodata_pool.deinit();
    var sink = DiagnosticSink.init(allocator);
    defer sink.deinit();

    var vm = try MirVm.init(
        allocator,
        &bundle.hir_bundle.interner,
        &bundle.hir_bundle.pool,
        &bundle.hir_bundle.sym_table,
        &rodata_pool,
        null,
        &sink,
        .{},
    );
    defer vm.deinit();
    for (bundle.mir_bundle.bodies.items) |*body_item| {
        _ = try vm.registerBody(body_item, body_item.symbol_index);
    }

    const eval_body = bundle.mir_bundle.findBodyByName(&bundle.hir_bundle.interner, "eval_packed_and_inline_if").?;
    // `sizeof == 8`, `alignof == 8`, `json_len == 12`, `picked == 10 + 3 == 13` => `41`:
    const true_res = try vm.evalBody(
        eval_body,
        &[_]RegSlot{ .{ .scalar_u64 = 1 }, .{ .scalar_u64 = 10 } },
    );
    try std.testing.expectEqual(@as(u64, 41), true_res.slot.scalar_u64);

    // `8 + 8 + 12 + 99 == 127`:
    const false_res = try vm.evalBody(
        eval_body,
        &[_]RegSlot{ .{ .scalar_u64 = 0 }, .{ .scalar_u64 = 10 } },
    );
    try std.testing.expectEqual(@as(u64, 127), false_res.slot.scalar_u64);
}
