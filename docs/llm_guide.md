# CoreX (.cx) v1.0 LLM & Agent Guide

> Zero-GC systems language: MVS, `T!E`/`T?`, SAST.

## 1. Agent CLI Workflow

-   `corex check --format=ndjson --max-errors=10` (`corex check --fix`, `corex check --fix-unsafe`, `corex check --fix-code=E0446`, `corex check --explain E0321`).
-   `corex doc cx/path.Path.write_atomic` (`corex doc --format=json`, `corex doc --signatures cx/fs`, `corex doc --search atomic`).
-   `corex test --format=ndjson` (`corex test --sim --seed=1`, `corex test --fuzz`, `corex test --fuzz-input=2d30`); `corex fmt` (`100` cols).

## 2. Negative-Transfer Contrast Table

| Domain | NEVER Write | ALWAYS Write |
| :- | :- | :- |
| Modules | `mod m;`, `a::b`, `use a.{B}`, `{self, *}` | `1 file = 1 mod`, `mod M { … }`, `use cx/fs.File`, `use ./fs & .{A, B}` |
| Generics | `Vec<u8>`, `any P` | `Vec[u8]`, `[T: Copy & Hash]`, `&dyn P` |
| Booleans | `a && b`, `a \|\| b`, `!ok`, `^m` | `a and b`, `a or b`, `not ok`, `~m` |
| Bindings | `let mut x = 1`, `let _ = f()` | `let x = 1`, `var x = 1`, `const N: u32 = 8`, `_ = f()` |
| Functions | `fn f() -> T`, `{ x }` | `fn f(): T => x;`, `fn f(): T { return x; }` |
| Params | `mut x: &T`, `sink x` | `x: T`, `var x: T`, `&T`, `&mut T`, `own T` (`own v`), `&out T` |
| Pointers | `*ptr`, `p as usize` | `ptr.*`, `.null`, `UnsafeCell[T]`, `as`, `as%`, `as\|`, `as?` |
| Errors | `Result<T, E>`, `x?: T`, `try x` | `T!E`, `T?`, `.Ok(v)`/`.Err(e)`, `.Some(v)`/`.None`, `res?`, `catch`, `orelse` |
| Control | `if let`, `P if c =>` | `if x is .Some(v) and (n := f()) > 0`, `with r := f()? { … }`, `P where c =>`, `^lbl` |
| Calls | `f(k: 1)`, `@a(k: 1)`, `S { x = 1 }` | `f(a, /, *, k=1, loc=)`, `@a(k=1)`, `S { x: 1, y }` |
| Arrays | `T[N]`, `[N]T`, `[T, N]` | `[T; N]`, `[T; _]`, `[v; N]`, `@soa [T; N]`, `&[T]`, `s[..$-1]` |
| Strings | `"x={x}"`, `/* … */`, `///`, `/\| =>`, `"a" / "b"` | `f"x={x}"`, `//`, `/#`, `/\|`, `Path("a") / "b"` |
| Layout | `pub impl`, `#soa`, `distinct` | `impl Hash for u8 \| u32`, `@soa`, `bit_field`, `struct Id(u32);`, `@compile_assert(…);` |

## 3. Lexical, MVS & `/|` Rules

-   **Style:** 4 spaces, `<= 100` cols; `PascalCase` types/traits/variants, `snake_case` fns/vars/fields/mods/`@attrs` (`i,j,k,n,x,y,z,w`; `bool` fns: `is_/has_/can_/should_`), `SCREAMING_SNAKE_CASE` `const`s; block `fn`s `return`, 1-line `=>`.
-   **Types:** Scalars: `i8`, `i16`, `i32`, `i64`, `i128`, `isize`, `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `f32`, `f64`, `bool`, `char`, `str`, `unit`, `never`, `opaque`. Groups: `Number`, `Integer`, `Signed`, `Unsigned`, `Float`, `Scalar`, `Bytes`, `Equatable`, `Comparable`, `Copy`, `FromBytes`, `IntoBytes`, `TrivialDrop`. `MemoryOrder`: `Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`.
-   **MVS & `/|`:** `Copy`, `AutoDrop` (`Vec[T]`, `String`), `@linear` (`File`, `Arena`, `TaskHandle[T]` – `with/own/errdefer`); `as_*/to_*/into_*`; `get(i)`. Top `/#`; items need `/|` docs. `/|` sigils: `: param:`, `=`, `! Variant:`, `?`, `unsafe:` (links: `[SymbolPath]`).

## 4. Canonical CoreX v1.0 Exemplars

```cx
/# CoreX v1.0 – MVS, `[T; _]`, `key=`, `/|`, `@Type` & `async`
/#
/# Durable I/O, `match`, `impl` union, and `task_group`.

use cx/async.task_group;
use cx/fs.FsError;
use cx/io.IoError;
use cx/mem.Arena;
use cx/path.Path;

@compile_assert(@size_of[usize]() >= 4_usize, "32b");

/| Seeds.
const SEEDS: [u32; _] = [31_u32, 37_u32];

/| Errors from [`save`].
@derive(Copy, Equatable, Debug, From)
pub enum SaveErr {
    /| FS error.
    @from
    Fs(FsError),
    /| I/O error.
    @from
    Io(IoError),
}

impl SaveErr {
    /| Borrows `FsError`.
    @no_alloc @no_panic @must_use
    pub fn as_fs(&self): (&FsError)? => match self {
        .Fs(&err) => .Some(err),
        .Io(_) => .None,
    };
}

/| Writes `buf` to `dst`.
pub fn save(dst: Path, buf: &[u8], /): unit!SaveErr {
    with mut file := dst.create()? {
        file.write_all(buf)?;
        file.sync(.CrashSafe)?;
    }
    return .Ok(());
}

impl u8 | u32 {
    /| Mixes `self`.
    /|
    /| : seed: State.
    /| = Hash.
    @no_alloc @no_panic @must_use
    pub fn mix(self, *, seed: u64 = SEEDS[0] as u64): u64 => (seed ^ (self as u64)) *% 31_u64;
}

/| Mixes `val` with unit variant count of `E`.
@must_use
pub fn mix_units[E](val: u32, /): u64 {
    var n = 0_u32;
    comptime for item in @type_info[E]().as_enum().variants {
        if @size_of[@Type(item.payload_ty_id)]() == 0_usize {
            n +|= 1_u32;
        }
    }
    let seed = val.mix();
    return n.mix(seed=);
}

/| Size.
async fn flen(path: Path, /): u64!FsError => .Ok(path.metadata()?.len());

/| Sums file sizes.
pub async fn sum2(lhs: Path, rhs: Path, /): u64!FsError {
    with mut arena := Arena.new(), context.allocator = arena.as_handle() {
        return task_group(|grp|: u64!FsError {
            let job1 = grp.spawn(own flen(lhs));
            let job2 = grp.spawn(own flen(rhs));
            let len1 = job1.join().await;
            let len2 = job2.join().await;
            return .Ok(len1? +% len2?);
        }).await;
    }
}
```
