# A field written in a loop that may raise, then again after it, hangs the compiler

**What goes wrong:** `mojo build` never finishes on `repro.mojo`, at -O0
or -O3. The compiler spins at 100% CPU with flat memory (about 190 MB).
The function writes a struct field inside a loop, calls a raising
function after the write, and writes the field again after the loop:

```mojo
def f() raises:
    var s = S(0)
    for _ in range(1):
        s.x = 1
        may_raise()
    s.x = 2
    print(s.x)
```

**Expected:** it builds (in about 2 s) and prints `2`.

**What it needs:** each of these alone makes it build:

- a plain local (`var x = 0`, `x = 1`, `x = 2`) instead of a field;
- no loop (the same three statements in straight-line code);
- no write after the loop;
- no write in the loop, or a write only after the raising call.

A `raise` under an `if` in the loop does the same as the raising call.
A `while` loop does the same as the `for` loop. So do a struct-valued
field (`o.inner = Inner(1)`) and a field self-assignment (`w.h = w.h`)
of an `ImplicitlyCopyable` struct. The field's struct can be `Movable`,
`Copyable` or `ImplicitlyCopyable`. Reading the field afterwards
(`print`) doesn't matter.

**Command:** `timeout 60 mojo build -o /tmp/repro mojo-bugs/unfiled/loop-raise-field-hang/repro.mojo; echo $?`
(prints 124).

**Versions:** hangs on 1.3.0.dev2026113005, 1.3.0.dev2026111905 and
1.3.0.dev2026111316 (not a regression).

**Found by:** decl_fuzz, round 45 (all near misses, seed 14563),
2026-12-04: BUILD_TIMEOUT on a 473-line ref_reinit near miss. The
hang was in a generic function nothing called (`g0`), which writes a
holder field (`w0.h = w0.h`) in a `while` loop that may raise, then
again after it.

**Workaround:** none in decl_fuzz yet. It's rare: one program in about
6,900 in round 45.
