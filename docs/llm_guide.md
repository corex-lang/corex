# CoreX (.cx) v1.0 LLM & Agent Guide

> Zero-GC systems language: MVS, `T!E`/`T?`, SAST, `< 5 ms` CLI docs.

## 1. Agent CLI Workflow

-   `corex check --format=ndjson --max-errors=10` (`corex check --fix`, `corex check --fix-unsafe`, `corex check --fix-code=E0446`, `corex check --explain E0321`).
-   `corex doc cx/path.Path.write_atomic` (`corex doc --format=json`, `corex doc --signatures cx/fs`, `corex doc --search atomic`).
-   `corex test --format=ndjson` (`corex test --sim --seed=1`, `corex test --fuzz`, `corex test --fuzz-input=2d30`).
-   `corex fmt`: `100`-col formatter.

## 2. Negative-Transfer Contrast Table

| Domain | NEVER Write | ALWAYS Write |
| :- | :- | :- |
| Modules | `mod m;`, `std::col`, `use a.{B}`, `use a as a.{B, C}`, `{self, *}` | `1 file = 1 mod`, `use cx/fs.File`, `use ./fs & .{A, B}`, `pkg/a` |
| Generics | `Vec<u8>`, `any P` | `Vec[u8]`, `[T: Copy & Hash]`, `&dyn P` |
| Booleans | `a && b`, `a \|\| b`, `!ok`, `^m` | `a and b`, `a or b`, `not ok`, `~m` |
| Bindings | `let mut x = 1`, `let _ = f()` | `let x = 1`, `var x = 1`, `const MAX: u32 = 8`, `_ = f()` |
| Functions | `fn f() -> T`, `{ x }` | `fn f(): T => x;`, `fn f(): T { return x; }` |
| Params | `mut x: &T`, `sink x` | `x: T`, `var x: T`, `&T`, `&mut T`, `own T` (`own v`), `&out T` |
| Pointers | `*ptr`, `p as usize` | `ptr.*`, `.null`, `as`, `as%`, `as\|`, `as?` |
| Errors | `Result<T, E>`, `x?: T`, `try x` | `T!E`, `T?`, `.Ok(v)`/`.Err(e)`, `.Some(v)`/`.None`, `res?`, `catch`, `orelse` |
| Control | `if let`, `P if c =>` | `if x is .Some(v) and (n := f()) > 0`, `P where c =>`, `^lbl` |
| Strings | `"x={x}"`, `/* … */`, `///`, `/\| ->`, `"a" / "b"` | `f"x={x}"`, `//`, `/#`, `/\|`, `Path("a") / "b"` |
| Layout | `pub impl`, `#soa`, `distinct` | `impl Hash for u8 \| u32`, `@soa`, `bit_field`, `struct Id(u32);` |

## 3. Lexical, MVS & `/|` Rules

-   **Style:** `4` spaces (no `\t`), `<= 100` cols; `PascalCase` types/traits/variants/`@constructor`, `snake_case` fns/vars/fields/mods/`@attrs` (`1`-char: `i`, `j`, `k`, `n`, `x`, `y`, `z`, `w`; `bool` fns: `is_`/`has_`/`can_`/`should_`), `SCREAMING_SNAKE_CASE` `const`s; braced `{ … }` value `fn`s need `return`, `1`-liners `=>`.
-   **Types:** Scalars: `i8`, `i16`, `i32`, `i64`, `i128`, `isize`, `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `f32`, `f64`, `bool`, `char`, `str`, `unit`, `never`, `opaque`. Groups: `Number`, `Integer`, `Signed`, `Unsigned`, `Float`, `Scalar`, `Bytes`, `Equatable`, `Comparable`, `Copy`, `FromBytes`, `IntoBytes`, `TrivialDrop`. `MemoryOrder`: `Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`.
-   **MVS & `/|`:** `Copy`, `AutoDrop` (`Vec[T]`, `String`), `@linear` (`File`, `Arena`, `TaskHandle[T]` – `own`/`errdefer`); `as_*`/`to_*`/`into_*`; `get(i)`. Non-barrel files start with `/#`; items/fields/variants need type-free `/|` outer docs (`W0214`). `/|` sigils: `: param:`, `=>`, `! Variant:`, `?`, `unsafe:` (links: `[SymbolPath]`).

## 4. Canonical CoreX v1.0 Exemplars

```cx
/# Durable Save, MVS `match`, `impl` Union, `@Type` & `async`
/#
/# Exercises MVS, `@linear` `errdefer`, `/|`, `@Type`, and `task_group`.

use cx/async.task_group;
use cx/fs.{DurabilityMode, FsError};
use cx/io.IoError;
use cx/mem.Arena;
use cx/path.Path;
use cx/str.String;

/| Errors from [`save_file`].
@derive(Copy, Equatable, Debug, From)
pub enum SaveError {
    /| Empty slice.
    Empty,
    /| Open/sync error.
    @from
    Fs(FsError),
    /| Write error.
    @from
    Io(IoError),
}

/| Writes `buf` durably to `dst`.
/|
/| ! Empty: `buf` empty.
/| ! Fs: Open/sync error.
/| ! Io: Write error.
pub fn save_file(dst: Path, buf: &[u8], /, *, mode: DurabilityMode = .CrashSafe): unit!SaveError {
    if buf.is_empty() {
        return .Err(.Empty);
    }
    var file = dst.create()?;
    errdefer file.close();
    file.write_all(buf)?;
    file.sync(mode)?;
    file.close();
    return .Ok(());
}

/| Text view.
pub enum CowStr {
    /| Slice.
    Borrowed(str),
    /| Owned.
    Owned(String),
}

impl CowStr {
    /| View.
    @no_alloc @no_panic @must_use
    pub fn as_str(&self): str => match self {
        .Borrowed(view) => view,
        .Owned(&owned) => owned.as_str(),
    };
}

impl u8 | u16 | u32 {
    /| Hash mix.
    @no_alloc @no_panic @must_use
    pub fn mix(self, seed: u64, /): u64 => (seed ^ (self as u64)) *% 0x9E37_79B9_u64;
}

/| Unit variant count.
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

/| File size.
async fn file_len(path: Path, /): u64!FsError => .Ok(path.metadata()?.len());

/| Sums two file sizes.
pub async fn sum_pair(lhs: Path, rhs: Path, /): u64!FsError {
    var arena = Arena.new();
    defer arena.release();
    with context.allocator = arena.as_handle() {
        return task_group(|grp|: u64!FsError {
            let lhs_job = grp.spawn(own file_len(lhs));
            let rhs_job = grp.spawn(own file_len(rhs));
            let lhs_len = lhs_job.join().await;
            let rhs_len = rhs_job.join().await;
            return .Ok(lhs_len? +% rhs_len?);
        }).await;
    }
}
```
