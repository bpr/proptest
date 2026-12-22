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
- a `mut` parameter, or `self` in a `mut self` method, instead of a
  local variable;
- another field, or the whole variable (`s = S(2)`), assigned after the
  loop;
- no loop (the same three statements in straight-line code);
- no write after the loop;
- no write in the loop, or a write only after the raising call;
- a `try` that catches the raise, inside the loop or around both the
  loop and the later write (in a function that doesn't raise);
- another kind of write in the loop or after it: `s.l.append(e)`,
  `s.l[0] = e`, `s.x_mut() = e`, or `g(s.x)` with a `mut` parameter;
- the write in the loop, or the one after it, under an `if`.

A `raise` under an `if` in the loop does the same as the raising call,
and so does a call in an inner loop. A `while` loop does the same as the
`for` loop. So do a nested field (`s.i.x`), a struct-valued field
(`o.inner = Inner(1)`) and a field self-assignment (`w.h = w.h`) of an
`ImplicitlyCopyable` struct. The field's struct can be `Movable`,
`Copyable` or `ImplicitlyCopyable`, and can have a `List` field.
Reading the field afterwards (`print`) doesn't matter.

**Command:** `timeout 60 mojo build -o /tmp/repro mojo-bugs/unfiled/loop-raise-field-hang/repro.mojo; echo $?`
(prints 124).

**Versions:** hangs on 1.3.0.dev2026113005, 1.3.0.dev2026111905 and
1.3.0.dev2026111316 (not a regression).

**Found by:** decl_fuzz, round 45 (all near misses, seed 14563),
2026-12-04: BUILD_TIMEOUT on a 473-line ref_reinit near miss. The
hang was in a generic function nothing called (`g0`), which writes a
holder field (`w0.h = w0.h`) in a `while` loop that may raise, then
again after it.

**Workaround:** in a function that raises, a field a loop assigns
(`x.f = e`, a partial move's reassignment, or a wrapper holder's
`wN.h = ...`) isn't assigned again after the loop (Ctx.lf_loop and
lf_block, lf_blocked; stat loop_field).
DECL_FUZZ_NO_LOOP_FIELD_WORKAROUND=1 lifts it. It's broader than the bug:
it ignores where the raise is, any `try` around it, the kind of variable
and an `if` around the writes.

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): builds on both release candidates
(prints 2: fixed there); the nightly still hangs (timeout after 120 s at
-O0, -O3 and the default level).
