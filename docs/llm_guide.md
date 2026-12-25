# CoreX (.cx) v1.0 LLM & Agent Guide

> Zero-GC systems language: MVS, `T!E`/`T?`, SAST, `< 5 ms` CLI docs.

## 1. Agent CLI Workflow

-   `corex check --format=ndjson --max-errors=10` (`corex check --fix`, `corex check --fix-unsafe`, `corex check --fix-code=E0446`, `corex check --explain E0321`).
-   `corex doc cx/fs.write_atomic` (`corex doc --format=json`, `corex doc --signatures cx/fs`, `corex doc --search atomic`).
-   `corex test --format=ndjson` (`corex test --sim --seed=1`, `corex test --fuzz`, `corex test --fuzz-input=2d30`).
-   `corex fmt`: `100`-col, `4`-space formatter.

## 2. Negative-Transfer Contrast Table

| Domain | NEVER Write | ALWAYS Write in CoreX (`.cx`) |
| :--- | :--- | :--- |
| Modules | `mod m;`, `std::col`, `use a.{B}`, `use a as a.{B, C}` | `1 file = 1 mod`; `use cx/fs.File`, `use ./fs & .{A, B}`, `../up`, `pkg/a` |
| Generics | `Vec<u8>; any P` | `Vec[u8]; [T: Equatable & Hash]; &dyn P` |
| Booleans | `a && b; a \|\| b; !ok; ^m` | `a and b; a or b; not ok; ~m` |
| Bindings | `let mut x = 1; let _ = f();` | `let x = 1; var x = 1; const MAX: u32 = 8; _ = f();` |
| Functions | `fn f() -> T; { x }` | `fn f(): T => x; fn f(): T { return x; }` |
| Params | `mut x: &T; sink x` | `[var] x: T; &T; &mut T; own T (own v); &out T` |
| Pointers | `*ptr; p as usize` | `ptr.*; .null; as; as%; as\|; as?` |
| Errors | `Result<T, E>; x?: T; try x` | `T!E; T?; .Ok(v)/.Err(e); .Some(v)/.None; res?; catch; orelse` |
| Control | `if let; P if c =>` | `if x is .Some(v) and (n := f()) > 0; P where c =>; break ^lbl` |
| Strings | `"x={x}"; /* … */; ///; /\| ->` | `f"x={x}"; //; /#; /\|` |
| Layout | `pub impl; #soa; distinct` | `impl Hash for u16 \| u32; @soa; bit_field; struct Id(u32);` |

## 3. Lexical, MVS & `/|` Rules

-   **Casing & bodies:** `4` spaces (`\t` banned), `<= 100` cols. `PascalCase` types/traits/variants/`@constructor`; `snake_case` fns/vars/fields/modules/`@attrs` (`1`-char only `i`, `j`, `k`, `n`, `x`, `y`, `z`, `w`; `fn: bool` `is_`/`has_`/`can_`/`should_`); `SCREAMING_SNAKE_CASE` `const`s. Braced `{ … }` non-`unit` `fn` bodies require `return expr;`, while `fn f(): T => expr;` is for `1`-liners.
-   **Types & Atomics:** Scalars: `i8`, `i16`, `i32`, `i64`, `i128`, `isize`, `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `f32`, `f64`, `bool`, `char`, `str`, `unit`, `never`, `opaque`. Groups: `Number`, `Integer`, `Signed`, `Unsigned`, `Float`, `Scalar`, `Bytes`, `Equatable`, `Comparable`, `Hash`, `Copy`, `FromBytes`, `IntoBytes`. `MemoryOrder`: `Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`.
-   **MVS & `/|`:** `Copy`, `AutoDrop` (`Vec[T]`, `String`), `@linear` (`File`, `Arena`, `TaskHandle[T]` – consume via `own` or `errdefer`). Views: `as_*`, `to_*`, `into_*`; `@no_panic` `get(i)`. `/|` markers: `: param:`, `=>`, `! Variant:`, `?`, `unsafe:`, `[SymbolPath]`.

## 4. Canonical CoreX v1.0 Exemplars

```cx
/# Durable Save, Borrow `match`, Multi-Target `impl`, `@Type` & `async`
/#
/# Exercises MVS, `@linear` `errdefer`, `/|` docs, `@Type`, and `task_group`.

use cx/async.task_group;
use cx/fs.{DurabilityMode, File, FsError, metadata};
use cx/io.IoError;
use cx/mem.Arena;
use cx/path.Path;
use cx/str.String;

/| Errors from [`save_file`].
@derive(Copy, Equatable, Debug, From)
pub enum SaveError {
    /| Slice was empty.
    EmptyPayload,
    /| Open or sync failed.
    @from
    Fs(FsError),
    /| Write failed.
    @from
    Io(IoError),
}

/| Writes `buf` durably to `dst`.
/|
/| ! EmptyPayload: `buf` is empty.
/| ! Fs: Open or sync failed.
/| ! Io: Write failed.
pub fn save_file(dst: Path, buf: &[u8], /, *, mode: DurabilityMode = .CrashSafe): unit!SaveError {
    if buf.is_empty() {
        return .Err(.EmptyPayload);
    }
    var file = File.create(dst)?;
    errdefer file.close();
    file.write_all(buf)?;
    file.sync(mode)?;
    file.close();
    return .Ok(());
}

/| Borrowed or owned text.
pub enum CowStr {
    /| Borrowed slice.
    Borrowed(str),
    /| Owned `String`.
    Owned(String),
}

impl CowStr {
    /| Zero-alloc view.
    @no_alloc @no_panic @must_use
    pub fn as_str(&self): str => match self {
        .Borrowed(view) => view,
        .Owned(&owned) => owned.as_str(),
    };
}

impl u8 | u16 | u32 {
    /| Mixes `self` with `seed`.
    @no_alloc @no_panic @must_use
    pub fn mix(self, seed: u64, /): u64 => (seed ^ (self as u64)) *% 0x9E37_79B9_u64;
}

/| Counts unit variants on `E`.
@must_use
pub fn count_units[E](): u32 {
    var n = 0_u32;
    comptime for item in @type_info[E]().as_enum().variants {
        if @size_of[@Type(item.payload_ty_id)]() == 0_usize {
            n +|= 1_u32;
        }
    }
    return n;
}

/| Reads `target` byte size.
/|
/| : target: File inspected.
/| => Size in bytes.
async fn file_len(target: Path, /): u64!FsError => .Ok(metadata(target)?.len());

/| Sums two file sizes inside an `Arena`.
pub async fn sum_pair_sizes(left: Path, right: Path, /): u64!FsError {
    var arena = Arena.new();
    defer arena.release();
    with context.allocator = arena.as_handle() {
        return task_group(|grp|: u64!FsError {
            let left_task = grp.spawn(own file_len(left));
            let right_task = grp.spawn(own file_len(right));
            let left_res = left_task.join().await;
            let right_res = right_task.join().await;
            .Ok(left_res? +% right_res?)
        }).await;
    }
}
```
