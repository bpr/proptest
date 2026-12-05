# Featherweight Mojo

Featherweight Mojo (FM) is a small calculus of Mojo's traits, structs and
generics. It exists to generate random well-typed Mojo programs for
testing the compiler (`examples/decl_fuzz/`). It follows the approach of
Feitosa, Ribeiro and Du Bois, *Generating Random Well-Typed Featherweight
Java Programs Using QuickCheck* (CLEI 2018; code at
https://github.com/sfeitosa/fj-qc). They read each typing rule of
Featherweight Java backwards as a generation rule, generate a class
table and then expressions of a type wanted, and so produce only
well-typed programs.

FM is to the declaration side of Mojo what FJ is to Java: traits with
refinement, required and default methods, static constructors and
associated constants; concrete and generic structs conforming to them;
and generic functions over trait bounds. Every program terminates.

FM comes in four stages, all implemented:
- **Stage 1** (the sections from "Syntax" to "Differences from fj-qc")
  is the purely functional core. Every type is `ImplicitlyCopyable`.
- **Stage 2** ("Stage 2: ownership") adds ownership on top:
  - `Copyable` and `Movable`-only types, with `.copy()` and moves (`^`);
  - `mut` and `var` arguments and `mut self`;
  - statements that assign variables and fields, `if`, and bounded `for`;
  - a resource type that counts its destructions.

- **Stage 3** ("Stage 3: ill-typed mutants") turns the generator around:
  each program gets exactly one error, and the compiler must reject it,
  on the line of the error, without crashing.
- **Stage 4** ("Stage 4: near misses") is stage 3's converse: each
  program gets one valid construct close to an error, and the compiler
  must accept it and run it correctly.

"Paths" adds mutants and near misses whose variable is initialized on
some paths only, after an `if`. "Deferred initialization" does the same
for variables declared without a value (`var x: T`), and "Early
returns" for `return` in a branch, and "Loops: `while`, `break` and
`continue`" for the other exits. "Partial moves and counted structs"
moves fields out and gives structs their own `__deinit__`.

Stage 2 found two compiler bugs in its first rounds, stage 3 two more,
stage 4 a new form of one of stage 2's, and the path kinds an -O3 crash
(see each section's "Findings").

## Syntax

```text
P  ::= TD* SD* FD* E*                                   program

TD ::= trait Tr_t(ImplicitlyCopyable, Deinitable | Tr_p, ...):
           [comptime K_t: Int]
           [@staticmethod def make_t(x: Int) -> Self: ...]
           MS*                                          trait

MS ::= def m_i(self, p0: τ, ...) -> τ: ...              required method
     | def m_i(self, p0: τ, ...) -> τ: BODY             default method

SD ::= @fieldwise_init
       struct S_s(Tr_t, ... | ImplicitlyCopyable):      concrete struct
           var f0: τ ...
           comptime K_t = n ...
           M*
     | @fieldwise_init
       struct B_s[T: Tr_b](Tr_t, ... | ImplicitlyCopyable):   generic struct
           var f0: Self.T
           var f1: τ ...
           comptime K_t = n | Self.T.K_u + n ...
           M*

M  ::= def m_i(self, p0: τ, ...) -> τ: BODY             method
     | @staticmethod def make_t(x: Int) -> Self: BODY   static constructor

FD ::= def g_f[T: Tr_t, U: Tr_u](p0: T, p1: U, p2: τ, ...) -> τ: BODY
                                                        0 to 2 type parameters

E  ::= def run_fN(a: Int, b: Int, c: Int) -> Int: BODY  entry point

BODY ::= var v0 = e  ...  return e

τ  ::= Int | S | B[τ] | X           X: T, U, Self, Self.T

e  ::= x | n | (e ⊕ e) | (e if e ⋈ e else e)
     | e.f_k | e.m_i(e, ...) | τ.make_t(e) | τ.K_t
     | S(e, ...) | B[τ](e, ...) | g_f(e, ...) | g_f[τ, ...](e, ...)

⊕  ::= + | - | * | & | | | ^        ⋈ ::= < | == | !=
```

Every name is unique (`m_i` is numbered across the program, and `make_t`
and `K_t` carry their trait's number). So there is no overloading and no
shadowing. fj-qc does the same by appending the class name to each
method name.

## Auxiliary definitions

**Refinement.** `R ≤ R'` is the reflexive, transitive closure of the
trait parent lists.

**Conformance.** `Δ ⊢ τ ◁ R`, where Δ maps the type parameters in scope
to their bounds:

```text
  S (or B) declares conformance to R_1..R_n,  R_i ≤ R
  --------------------------------------------------- [C-Struct]
       Δ ⊢ S ◁ R        Δ ⊢ B[σ] ◁ R   (for every σ)

        Δ(X) ≤ R
  ------------------ [C-Param]
      Δ ⊢ X ◁ R
```

`Int` conforms to nothing. Conformance of a generic struct does not
depend on its argument (no `where` clauses in stage 1).

**Fields.** `fields(S)` is S's field types. `fields(B[σ])` is
`[T ↦ σ]` applied to B's field types.

**Method types.** `mtype(m, τ)`:
- for an own method of `S`: its signature;
- for an own method of `B`, with τ = `B[σ]`: `[T ↦ σ]` applied to its
  signature;
- for a method declared in trait R, with `Δ ⊢ τ ◁ R`: `[Self ↦ τ]`
  applied to its signature.

**Associated constants.** `kval(K_t, τ)` for a struct type τ:
- `n` when τ's struct defines `comptime K_t = n`;
- `kval(K_u, σ) + n` when τ = `B[σ]` and B defines
  `comptime K_t = Self.T.K_u + n`.

**Method bodies.** `mbody(m, τ)` for a closed struct type τ:
- own methods: their body;
- trait methods: the body in τ's struct if it implements m (required, or
  an override of a default), otherwise the trait's default.

## Well-formed programs

1. **Traits come in order.** A trait's parents are earlier traits, so `≤`
   is acyclic (FJ: no cycles in `<:`). A root trait refines
   `ImplicitlyCopyable, Deinitable`. Copyable lets values be reused
   without `^`, which keeps the calculus pure. `Deinitable` is needed
   for a generic struct to hold a `Self.T` field.
2. **Struct fields mention only earlier structs.** So the types have
   finite values and `T-New` terminates at size 0 (FJ's `genAttrs` picks
   field types from the classes generated so far). Field 0 of a generic
   struct has type `Self.T`.
3. **Conformance is complete.** A struct conforming to `R_1..R_n`
   implements every method that has no default (including `make_t`) in
   every trait `R` with `R_i ≤ R`. It defines `K_t` for every such trait
   that declares one. It may override any default.
4. **Bodies are well typed.** Each body types with the judgment below,
   at the result type of its signature. Its context is:

   | Body | Δ | Γ |
   |---|---|---|
   | trait default | `Self: Tr_t` | `self: Self`, `p_i` |
   | concrete struct method | (empty) | `self: S`, `p_i` (`x: Int` for make) |
   | generic struct method | `Self.T: Tr_b` | `self: B[Self.T]`, `p_i` (`x: Int` for make) |
   | function | `T: Tr_t, U: Tr_u` | `p_i` |
   | entry point | (empty) | `a, b, c: Int` |

   In a struct, a trait signature's `Self` becomes the struct's type
   (`S` or `B[Self.T]`). The generator writes that type either as
   `Self` or by name.
5. **Ranks.** Every method signature and function has a rank in
   `0..MAX_RANK`, and entry points rank above. A body of rank r calls
   only methods and functions of rank < r (`T-Invk`, `T-Static` and
   `T-Call` check this). A trait method's implementations and its
   default all share its rank. So every call lowers the rank, the call
   depth is at most `MAX_RANK + 1`, and every program terminates. fj-qc
   gets termination differently: a method body sees only the classes
   before it, plus its own class without methods.
6. **Static constructors of generic structs.** `B[T: Tr_b]` conforms to a
   trait that requires `make_t` only if some trait `R` with
   `Tr_b ≤ R` declares a `make_u` of lower rank than `make_t`. `make_t`
   has no `self` to take a `T` from, so it must build its `Self.T` field
   with `Self.T.make_u(...)`.

## Typing

`Δ; Γ; r ⊢ e : τ`, where r is the rank of the body:

```text
  Γ(x) = τ                          n an Int literal
  -------------- [T-Var]            ------------------ [T-Lit]
  Δ;Γ;r ⊢ x : τ                     Δ;Γ;r ⊢ n : Int

  e1, e2 : Int                      e1, e2 : Int    e3, e4 : τ
  ----------------- [T-Bin]         ---------------------------- [T-Cond]
  (e1 ⊕ e2) : Int                   (e3 if e1 ⋈ e2 else e4) : τ

  e : τ0    fields(τ0) = τ̄          τ ∈ {S, B[σ]}   fields(τ) = τ̄   ē : τ̄
  -------------------- [T-Field]    -------------------------------------- [T-New]
  e.f_k : τ_k                                 τ(ē) : τ

  e0 : τ0   mtype(m, τ0) = τ̄ → τ   ē : τ̄   rank(m) < r
  ------------------------------------------------------ [T-Invk]
                    e0.m(ē) : τ

  Δ ⊢ τ ◁ Tr_t   Tr_t declares make_t   e : Int   rank(make_t) < r
  ---------------------------------------------------------------- [T-Static]
                       τ.make_t(e) : τ

  Δ ⊢ τ ◁ Tr_t   Tr_t declares K_t
  -------------------------------- [T-K]
           τ.K_t : Int

  g[X̄: R̄](τ̄) -> τ0   Δ ⊢ σ̄ ◁ R̄   ē : [X̄ ↦ σ̄]τ̄   rank(g) < r
  ----------------------------------------------------------- [T-Call]
     g[σ̄](ē) : [X̄ ↦ σ̄]τ0       (also written g(ē): σ̄ inferred)
```

There is no subsumption rule. Mojo has no subtyping between these
types. FJ's `T-UCast` turns into the conformance premise of `T-Call`:
passing an `S` where a `T: Tr` is expected is what passing an object
where a superclass is expected is in FJ. FJ's downcasts and "stupid
casts" have no counterpart in stage 1. (fj-qc doesn't generate them
either.)

## Evaluation

FM is big-step and call by value. Values are `n` (a 64-bit Int that
wraps on overflow, as Mojo's does) and `S(v̄)`. ρ maps variables to
values. θ maps the type parameters in scope to closed types.

One exception to wrapping: Mojo computes an expression built only from
literals exactly (`IntLiteral`), and truncates it when it becomes an
`Int`. Truncation commutes with `+`, `-`, `*` and the bitwise operators,
so wrapping at each step gives the same `Int`. A comparison whose two
sides are both such expressions compares the exact values, though:
`(100 * 2) < (100 * 4611686018427387904)` is true. The evaluator compares
those exactly, in `Int128`. An associated constant is a literal on a
concrete struct (`S0.K0 * 2^62 > 0` is true) but an `Int` on a type
parameter (`T.K0 * 2^62 > 0` is false). A program where that or `Int128`
overflow could change a comparison is rejected.

```text
  ρ,θ ⊢ e.f_k      ⇓ v_k                 if e ⇓ S(v̄)
  ρ,θ ⊢ τ(ē)       ⇓ S(v̄)                if ē ⇓ v̄
  ρ,θ ⊢ e0.m(ē)    ⇓ v    where e0 ⇓ v0, ē ⇓ v̄, τ0 = θ(type of e0),
                          and BODY = mbody(m, τ0) runs with
                          ρ' = [self ↦ v0, p ↦ v̄] and
                          θ' = [T ↦ σ] if τ0 = B[σ], or
                               [Self ↦ τ0] for a trait default
  ρ,θ ⊢ τ.make_t(e) ⇓ v   the same, with τ0 = θ(τ) and ρ' = [x ↦ v]
  ρ,θ ⊢ τ.K_t      ⇓ kval(K_t, θ(τ))
  ρ,θ ⊢ g[σ̄](ē)    ⇓ v    g's BODY with ρ' = [p ↦ v̄], θ' = [X̄ ↦ θ(σ̄)]
  ρ,θ ⊢ var v = e; BODY ⇓ the body with ρ[v ↦ value of e]
```

Dispatch is resolved from the static type of the receiver under θ, not
from the value. Mojo monomorphizes generics, so the two agree. Entry
points return Ints, which `main` prints.

## Generation

Generation runs in the order of the well-formedness conditions:

1. **Trait headers:** parents (among earlier traits), whether there is
   a `K_t`, and whether there is a `make_t` and its rank.
2. **Struct headers, in order:** generic or not, the bound, fields over
   earlier structs, and conformances. Each trait is picked with
   probability 1/2, subject to condition 6. Then the `K_t` definitions.
3. **Trait method signatures:** whether each has a default, and its rank.
4. **Struct own method signatures.**
5. **Function signatures.**
6. **Bodies:** trait defaults, then each struct's implementations
   (required, plus overrides drawn with probability 1/2), then own
   methods, then functions, then 1 to 4 entry points.

Signatures (steps 3 to 5) come before all bodies, so any body can call
any method or function of lower rank, whichever struct it belongs to.

Parameter and result types are `Int` a third of the time and the
declaration's own type (`Self`, the struct's type, `T`) a third of the
time. The rest come from the context's *type pool*: `Int`, the concrete
structs, the type parameters in scope, and generic structs applied to
conforming types, two levels deep, capped at 40 types. The bias makes
calls returning the type wanted common.

**Expressions.** `gen(Δ, Γ, r, τ, size)` reads the typing rules
backwards. For each rule it collects the candidates that produce a τ:
- `T-Var`: the variables of type τ, and fields of variables of type τ;
- `T-Field`: (type, field) pairs from the pool with a field of type τ;
- `T-Invk`: (receiver type, method) pairs whose `mtype` result is τ;
- `T-Call`: functions whose result unifies with τ, with conforming type
  arguments for the parameters it doesn't fix;
- and so on for the other rules.

It keeps the rules that have a candidate, picks one, picks a candidate,
and generates the premises recursively. Like fj-qc, it never
backtracks.

It differs from fj-qc in three ways:
- **Weights.** fj-qc picks among the possible rules uniformly. Here a
  rule appears in the list as many times as its weight: `T-Invk` 4,
  `T-Call` 3, `T-Static` and `T-K` 2, the rest 1. With uniform choice,
  the dispatch paths were rarely reached (see "Coverage").
- **Order.** The rule list starts with the simplest rules (variables and
  literals, then `T-New`). proptest shrinks the choice toward 0, so
  shrinking leads to simple programs.
- **Entry roots.** At the root of an entry point, only `T-Invk`,
  `T-Call` and `T-K` are allowed when they have candidates. Otherwise
  many entry points were just `return a`.

**Size.** Receivers get `size - 1`. Operands, arguments and branches get
`size / 2`. Bodies start at size 4 and entry points at 6. At size 0 only
the ground rules apply:
- **Int:** a literal or a variable;
- **struct type:** `T-New`, finite by condition 2;
- **type parameter:** a variable, a field of one (`self.f0` in a generic
  struct), or `T-Static`.

Every context has a ground term of every type in its pool. Functions
have a parameter of each type parameter's type. Trait defaults and
methods have `self`. A static make of a generic struct has
`Self.T.make_u`, by condition 6.

**Shrinking keeps programs well typed.** proptest shrinks the generator's
choice sequence and replays the generator. So every shrunk program is
one the generator could have drawn, and is well typed by construction.
QuickCheck would need a type-aware shrinker on the AST, and fj-qc has
none.

## Oracles

`examples/decl_fuzz/build_and_compare.sh` builds the program at -O0 and
-O3, and builds a twin that evaluates the entry points with `comptime`.
It runs all three and compares them with the generator's own
evaluation:

| Verdict | Meaning |
|---|---|
| `BUILD_FAIL` | The compiler rejected the program: a generator bug, or a front-end bug rejecting a well-typed program |
| `BUILD_CRASH`, `BUILD_TIMEOUT` | The compiler crashed or ran too long |
| `KNOWN #<issue> ...` | It crashed the way a filed bug does (`known_crashes.txt`); not a failure |
| `RUN_FAIL` | A build crashed or hung |
| `UNBALANCED` | (Stage 2) A `Res` was destroyed fewer or more times than it was made |
| `DIFF_O3` | -O0 and -O3 disagree: an optimizer bug |
| `DIFF_COMPTIME` | The compile-time interpreter disagrees with -O0 |
| `DIFF_EXPECTED` | All three builds agree, but with each other, not with the reference semantics |

`DIFF_EXPECTED` is what FM adds over `examples/compiler_fuzz`. A
front-end bug in dispatch, parameter substitution or associated
constants happens before optimization. So -O0, -O3 and probably
`comptime` agree on the wrong answer, and only an independent evaluator
sees it. The generator's own type checker plays no part. The compiler is
the type checker, and fj-qc's `prop_genwelltypedexpr` corresponds to
"every program builds".

## Coverage

FJ's authors measured coverage of their interpreter with HPC. Here,
`DECL_FUZZ_STATS=1` prints for each program how often evaluation reached
each path: own methods, required implementations, overrides, trait
defaults, static constructors, generic functions, associated constants,
and constants defined through `Self.T`.

Number of programs, out of 200 (seed 1), reaching each path:

| Path | Uniform rules (fj-qc) | Weighted, call roots | Plus biased signatures |
|---|---|---|---|
| own method | 65 | 121 | 110 |
| required impl | 59 | 89 | 102 |
| override | 11 | 21 | 32 |
| trait default | 15 | 7 | 33 |
| static make | 47 | 65 | 76 |
| generic fn | 33 | 31 | 35 |
| `τ.K_t` | 42 | 54 | 86 |
| `Self.T.K_u` | 0 | 0 | 14 |

Each column is a single run, so the numbers are noisy: one generator
change alters every program drawn from the seed. The first column also
drew conformances differently (0 to 2 traits instead of each trait with
probability 1/2).

**Validation.** An evaluator broken on purpose, which ignores overrides,
was caught as `DIFF_EXPECTED` within 200 programs. The program shrank to
an entry point `S1(a, a).m0(a)`, where `S1` overrides `m0`'s default.
With uniform rules, the same broken evaluator went unnoticed in 100
programs.

**First rounds.** 210 programs on the pinned 1.3.0.dev2026111705, and 600
(seeds 101 to 103) on nightly 1.3.0.dev2026112316: all built, and all four
results agreed.

## Differences from fj-qc

- fj-qc never prints Java or runs `javac`. It tests its own interpreter
  against progress and preservation. FM programs are compiled and run.
- fj-qc never overrides methods, so dynamic dispatch is never exercised.
  FM structs override trait defaults half the time.
- fj-qc picks among the possible rules uniformly. FM weights them and
  forces calls at the roots of entry points.
- fj-qc doesn't shrink. FM programs shrink through proptest's choice
  sequence and stay well typed.
- fj-qc's `T-DCast` and `T-SCast` candidates are computed but never used.
  FM has no casts.

## Stage 2: ownership

Stage 2 extends every part of stage 1: the syntax, Γ, the typing rules,
the evaluator and the generator. Its environment is close to the
effect-tracking one of Midtgaard et al., *Effect-driven QuickChecking of
compilers* (ICFP 2017): the generator knows, at each point, which
variables are live and what the current statement has done with them.

### Syntax

```text
TD  ::= trait Tr_t(Copyable, Deinitable | ImplicitlyCopyable, Deinitable
                   | Tr_p, ... [, ImplicitlyCopyable]): ...
SD  ::= @fieldwise_init struct S_s(κ, Tr_t, ...): ...
κ   ::= Movable | Copyable | ImplicitlyCopyable          capability

MS, M ::= def m_i(ς self, c p0: τ, ...) -> τ: ...
ς   ::= (read) | mut                                    self convention
c   ::= (read) | mut | var                              argument convention

τ   ::= ... | Res          prelude: Copyable, one field `val: Int`

BODY ::= s* return e
s   ::= var v = e | x = e | x.f_k = e | _ = e
      | if e ⋈ e: s* else: s*
      | for i in range(n): s*                            n in 0..3

e   ::= ... | x^ | e.copy() | Res(e)
```

### Capabilities

A type's capability is one of `Movable`, `Copyable` and
`ImplicitlyCopyable`, ordered from weakest to strongest:
- `Int` is `ImplicitlyCopyable` and `Res` is `Copyable`;
- a struct has the capability it declares;
- a type parameter has its bound's.

Well-formedness gains three conditions:

7. **Traits are copyable.** A root trait refines `Copyable` or
   `ImplicitlyCopyable` (and `Deinitable`). A refining trait inherits
   the strongest capability of its parents and may add
   `ImplicitlyCopyable`. So type parameters are always at least
   `Copyable`: a read variable of type `T` gives a `T` with `.copy()`,
   and every context has ground terms of its type parameters.
8. **Fields are at least as capable as their struct.** A struct's field
   types have its capability or a stronger one. A generic struct is at
   most as capable as its bound.
9. **Conformance needs capability.** A struct conforms only to traits
   whose capability is no stronger than its own. So `Movable` structs
   conform to no trait, and are never type arguments.

### Γ and positions

Γ maps each variable to its type, a **kind** and a **liveness**:

| Kind | Variables | Assignable | Movable |
|---|---|---|---|
| read | read arguments, read `self`, loop variables | no | no |
| mut | `mut` arguments, `mut self` | yes | no |
| owned | `var` locals, `var` arguments | yes | yes |

Every expression is drawn for a **position**:
- **read (borrowed):** a read argument, a receiver, an operand.
- **owned (consumed):** a `var` argument, a field of `τ(ē)`, the value
  of a `var` or an assignment, a result, or a ternary branch.

A place `x` or `x.f_k` of type τ can be used as follows:

| Position | `ImplicitlyCopyable` | `Copyable` | `Movable` |
|---|---|---|---|
| read | `x` | `x` | `x` |
| owned | `x` | `x.copy()` or `x^` | `x^` |

Only a live variable of kind owned can be moved, and only as a whole
(no partial moves in stage 2). Moving it makes it dead. Assigning a dead
variable makes it live again.

### Exclusivity within a statement

Each statement keeps two sets: the variables it has **touched**
(used in any way), and the ones it has passed as **`mut`**. Arguments
are drawn left to right, receiver first, the same order Mojo evaluates
them in. The rules:
- **Reading** `x` needs x live and not passed as `mut`.
- **Moving** `x` needs x untouched (and then kills it).
- **Passing** `x` or `x.f_k` as `mut` needs x untouched. It then marks
  x as passed, so the rest of the statement can't use it.

So `g(x, x^)`, `x.m(x^)` and `g(x.f0, x)` with a `mut x` are never
generated. A call with a `mut` argument (or `mut self`) appears only at
the root of a statement, so its arguments contain no other `mut` calls.

Moves happen only where they're unconditional: never inside a ternary
branch.

### Statements

- `var v = e`: e is owned; v enters Γ as owned and live.
- `x = e`: x is assignable, and live (or moved in the current block). e
  may use x, and even move it (`x = g(x^)`). Then x is live.
- `x.f_k = e`: x is live and assignable. Before e is drawn, x is marked
  touched, so e may read x but not move it or pass it as `mut`.
- `_ = e`: drawn as a call with `mut` arguments when one is possible.
- **Blocks** (`if` branches and `for` bodies, nested at most twice):
  - their locals go out of scope at the end;
  - an outer variable live at a block's start is live at its end: a
    variable the block moved gets reassigned at its end;
  - outer variables that were dead at the start can't be reassigned in
    the block.

  So after an `if` every variable is either surely live or surely dead.
  Mojo would have to track a "maybe moved" state, which FM avoids.

### Evaluation with a store

The evaluator keeps a frame of variable slots, with a hole for a moved
variable. Values are immutable trees, so a field assignment rebuilds
the path to the field.
- **`mut` arguments:** the callee gets a copy, and when it returns,
  the copy is written back to the caller's place (copy-in/copy-out).
  Mojo's exclusivity rules make that the same as passing by reference.
- **`var` arguments and `.copy()`** just pass the value. With value
  semantics, a copy is indistinguishable from the original.
- **Block locals** are popped at the end of the block.
- **Moves** read the slot and empty it, so a generator bug that uses a
  moved variable shows up as an evaluator error.

**Checksums.** An entry point keeps its result in a variable. It then
returns that result plus every Int reachable from its live owned
variables (field paths up to 3 deep, at most 8 per variable), as Csmith
does. Without this, `mut` calls and field assignments rarely reached the
printed output: an evaluator that never wrote `mut` arguments back went
unnoticed in 400 programs.

**Destruction.** The evaluator doesn't model destruction. `Res`
counts its constructions and copies minus its destructions, at a fixed
address (`mmap`, since Mojo has no globals). `main` checks the count
after each entry point and prints `UNBALANCED` if it isn't zero. The
`comptime` twin gets a `Res` without the count. The address,
0x180000000000, has 6 in bits 42-44: tcmalloc, Mojo's allocator, puts
its regions at random addresses whose bits 42-44 are its tag for them
(0 sampled, 3 metadata, 4 normal), and the kernel maps far higher. If
the mapping fails anyway, the program exits with status 75 and
LEDGER_MAP_FAILED; the oracle runs it again (in a new address space)
up to three times, then gives SKIP, which isn't a failure.

### Generation

Stage 2 adds the following to the generator:
- **Capabilities:** a struct's capability is drawn first (its
  strongest possible one is where shrinking leads), then its fields and
  conformances to match.
- **Conventions:** read 1/2, `var` 1/3 and `mut` 1/6 for arguments,
  and `mut self` 1/4. `mut` arguments are rarer because they confine a
  call to the roots of statements.
- **Statements:** bodies have 0 to 3 statements before the result, and
  entry points up to 5. A `var` picks a type with `mut` methods half
  the time. `_ = e` statements are weighted up when a `mut` call is
  possible.
- **Backtracking:** after a statement has moved or `mut`-borrowed the
  only variable of some type, a later argument of that type can get
  stuck. `gen` then restores Γ and tries another rule; a statement that
  still gets stuck becomes `var vN = <an Int>`. This is the backtracking
  fj-qc avoids and Pałka et al. use. It brought rejected test cases
  from 22% down to 1 to 3%.

Coverage, number of programs out of 200 (seed 1) whose evaluation
reached each path (`DECL_FUZZ_STATS=1`), after the tuning above:

| own | required | override | default | static | generic | K | `mut` call | move | copy | assign | loop | Res |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 92 | 55 | 12 | 16 | 33 | 4 | 47 | 38 | 60 | 81 | 101 | 101 | 138 |

### Findings

**Loop field-store double destroy.** The first stage-2 round on nightly
1.3.0.dev2026112316 printed `UNBALANCED 0 -3`. Reduced by hand:

```mojo
def f():
    var v = Res(1)
    for i in range(2):
        v.val = i + 10      # last use of v
```

When a variable's last use is a field assignment in a loop, Mojo
destroys it at the end of every iteration and once more after the loop.
A struct holding a `List` gets a double free (AddressSanitizer
confirms). It happens at -O0 and -O3 and on 1.3.0.dev2026111705 too.
Filed as [#7759](https://github.com/modular/modular/issues/7759).

The generator works around it: each `for` loop is followed by
`_use(v)` (a no-op generic function) for every live owned or `mut`
variable. `DECL_FUZZ_NO_LOOP_STORE_WORKAROUND=1` turns this off.

At first the workaround covered owned variables only. Two rounds later
(stage 2, seed 821) it gave `UNBALANCED 1 -3` again, through a `mut
self`: a method stored a field of `self` in a loop, then assigned
`self` whole after it. The stored values are destroyed twice each, and
the same happens to a local assigned whole after the loop:

```mojo
def f(mut s: S):            # S has one field f0: R
    for i in range(3):
        s.f0 = R(i)         # each R(i) is destroyed twice
    s = S(R(7))
```

That is #7759's bug, in forms the issue doesn't show (a `mut` argument,
and a reassignment after the loop), posted as a
[comment](https://github.com/modular/modular/issues/7759#issuecomment-7170310106)
on it. Now the workaround reads `mut` variables too.

**Self-assignment.** With that workaround off, the next round found a
`DIFF_O3` instead (-O3 printed 3 and 0, -O0 and the evaluator 4):

```mojo
@fieldwise_init
struct P1(ImplicitlyCopyable):
    var x: Int


def f1(a: Int) -> Int:
    var v = P1(a)
    v = v               # garbage at -O1 and above
    return v.x
```

Only a whole local variable of a struct type is affected. `Int`,
`v = v.copy()`, `v = w`, `o.p = o.p`, a `mut` argument, and generic code
are fine. Filed as [#7760](https://github.com/modular/modular/issues/7760).
The generator writes `_use(v)` instead of `v = v`;
`DECL_FUZZ_NO_SELF_ASSIGN_WORKAROUND=1` turns this off.

With both workarounds on, 600 more programs (seeds 201 to 203, nightly
1.3.0.dev2026112316) were clean.

## Stage 3: ill-typed mutants

Stages 1 and 2 test that the compiler accepts every well-typed program
and runs it correctly. Stage 3 tests the converse: that it rejects
ill-typed ones. A soundness hole in the type or ownership checker, such
as a missed use after `^` or an aliased `mut` argument, lets through a
program with undefined behavior. A well-typed generator never produces
one.

A **mutant** is a stage-2 program with exactly one error. Its kind is
drawn first. The generator then draws the program as usual, and at each
place where it could make that error, it does so with probability 1/6
(`MU_ODDS`), at most once. Reading the typing rules backwards also
tells it which places those are. This follows the type-overwriting
mutations of Hephaestus (Chaliasos et al., *Finding typing compiler
bugs*, PLDI 2022), but the generator makes the error while it draws the
program, so it knows Γ at the mutation. A program where no chance came
up is rejected (`assume(False)`), at no compile cost. The shrinker moves
the mutation to the first chance and shrinks the rest of the program
around it, as in stage 2.

### Mutation kinds

Each kind breaks one rule from stages 1 and 2:

| Kind | Rule broken | Example | Mojo's error |
|---|---|---|---|
| `type` | an expression of type τ where τ' ≠ τ is expected (argument, field, operand, condition, ternary branch, result, assigned value, `mut` place) | `g0(S1(1))` for `p0: S0` | cannot be converted from 'S1' to 'S0' |
| `use_moved` | use of a dead variable | `var y = x^` then `_use(x)` | use of uninitialized value 'x' |
| `implicit_copy` | an owned place of a type that isn't `ImplicitlyCopyable`, without `.copy()` or `^` | `var y = x` for a `Copyable` x | cannot be implicitly copied |
| `assign_read` | assignment to a read variable or its field | `p0.f0 = 1` for a read `p0` | expression must be mutable in assignment |
| `mut_read` | a read variable passed as `mut` (or as `mut self`) | `h(p0)` | value passed to mutable argument must be mutable |
| `alias` | an argument overlapping a `mut` argument of the same call | `hm(x, x)`, `h(x, x.f1)` | aliasing values passed mutably to 'a' argument and ... to 'b' argument |
| `move_read` | `^` on a read variable | `var y = p0^` | cannot transfer out of immutable reference |
| `loop_move` | a loop moves an outer variable without reinitializing it | `for i in range(2): var y = x^` | use of uninitialized value 'x' |
| `no_method` | a method the receiver's type doesn't have (for a type parameter: one its bound doesn't give) | `p0.m1()` for `p0: T`, `T: Tr0` | 'T' value has no attribute 'm1' |
| `bound` | a type argument that doesn't conform to its bound | `g0[S1](...)`, `B0[Res](...)` | parameter 'T' has 'Tr0' type, but value has type ... |
| `missing` | a struct without a required method or associated constant | `S0` conforming to `Tr0` without `m0` | 'S0' does not implement all requirements for 'Tr0' |
| `sig` | an implementation whose result type, parameter type, or convention of `self` or a parameter differs from the trait's | `def m0(mut self, ...)` for a read `self` | 'S0' does not implement all requirements for 'Tr0' |
| `cap` | a struct declared more capable than a field | `struct S0(Copyable)` with a `Movable` field | cannot synthesize copy constructor because field 'f0' has non-copyable type |

A mutant is only useful where FM is no stricter than Mojo: a program FM
rejects and Mojo rightly accepts says nothing. Small probes settled the
first rules below before any mutant was made. The `ACCEPTED` verdicts of
the first rounds found the rest, each time a rule of Mojo's that FM
didn't have:
- **A read `Int` is passed by value.** So `h(x, x.f0)` with `mut x` and
  a read `Int` parameter is accepted, and `a^` on a read `Int` argument
  too. `alias` and `move_read` leave `Int` out.
- **Disjoint fields don't alias.** `f(q.a, q.b)`, with `q.a` passed as
  `mut`, is accepted. Stage 2 never generates it (it treats a `mut`
  argument as using its whole root variable). `alias` overlaps only a
  whole variable with its fields, or a field with itself.
- **Type inference.** `g0(S2(1))` is well typed for `g0[T: Tr0](p0: T)`
  when `S2` conforms to `Tr0`. A generic call with a mutated argument is
  always written with explicit type arguments.
- **Receivers.** Another type's receiver may well have the same method
  (two structs conforming to one trait), so `type` never changes a
  receiver.
- **No implicit conversions.** None of the types in a pool converts to
  another: Int's `@implicit` constructors take only literals, `Bool` and
  SIMD values.
- **An implementation may take read where its trait says `mut` or
  `var`**, for a parameter or for `self` (found by `ACCEPTED`). A read
  parameter can take a `mut` reference or an owned value, so this is
  sound, though the manual doesn't say so. `sig` changes a convention
  only to `mut` or `var`.
- **A method with another signature than a trait default is an
  overload** (`ACCEPTED`), and the default still satisfies the trait.
  `sig` changes only methods without defaults. (When it differs only in
  conventions or `raises`, it's no overload: it's never called at all,
  as found with raising methods below.)
- **`^` on an `Int` has no effect** (`ACCEPTED`; Mojo warns "transfer
  from a value of trivial register type 'Int' has no effect"). The
  variable stays initialized, so `use_moved` and `loop_move` leave Ints
  out.
- **`_ = x^` doesn't move x** (`ACCEPTED`). The manual says so: "`_ =
  t^` keeps `t` alive exactly as `_ = t` does." For the same reason,
  `_ = x.f` needs no `.copy()`. Mutants have no moves, and no
  `implicit_copy`, at the root of `_ = e`.
- **An argument `x^` is moved at the call**, after the other arguments
  are evaluated (`ACCEPTED`). So `f(x^, x.copy())` is fine, and
  `use_moved` leaves out variables moved in the current statement.
- **The dead branch of a constant `if` isn't checked for uses of moved
  values** (`ACCEPTED`), as for a ternary (see Findings). With a
  condition of literals and associated constants (`if S0.K1 ==
  S0.K1:`), Mojo drops the dead branch first. `x < x` and `Res(1).val <
  0` aren't folded. `use_moved` and `loop_move` mutants aren't made
  inside either branch of such an `if`. An `implicit_copy` there is
  still rejected.

Other things that are errors in FM proved to be errors in Mojo too:
`return x` of a local `Copyable` variable (no implicit move on return),
and comparing two structs (no synthesized `__eq__`).

### Oracle

`examples/decl_fuzz/check_rejected.sh` builds the mutant at -O0 (where
an error is found doesn't depend on optimization). The generator marks
the mutation's line by putting a marker in the mutated expression's
text, which then appears in every expression that contains it. When the
program is printed, each line holding the marker gets a `# MUTANT`
comment. A `loop_move` marks the whole loop, since Mojo reports the
first use in the next iteration, which may be on any line of the body.
Declaration kinds mark the struct's header, plus its fields (`cap`) or
the changed signature (`sig`).

| Verdict | Meaning |
|---|---|
| `OK` | Rejected, with an error on a marked line |
| `ACCEPTED` | The compiler accepted the mutant: a soundness bug, or a rule FM has that Mojo doesn't |
| `BUILD_CRASH`, `BUILD_TIMEOUT` | The compiler crashed or ran too long |
| `KNOWN #<issue> ...` | It crashed the way a filed bug does (`known_crashes.txt`); not a failure |
| `WRONG_LINE` | Rejected, but with no error on a marked line: a generator bug, or a misplaced error |
| `NO_MARK` | No line is marked: a generator bug |

`DECL_FUZZ_MUTANTS=1` turns stage 3 on, and `DECL_FUZZ_MUTANTS=alias,sig`
restricts it to the kinds named. `DECL_FUZZ_STATS=1` prints each
program's kind and whether a chance came up. Each program starts with a
`# FM mutant: <kind>` comment.

Mutants are cheap: the compiler rejects most of them while parsing, so
600 take about a minute on 16 cores. Rejected programs (no chance
came up) cost no build.

Four kinds need a `mut` call (`alias`, `mut_read`) or a moved non-Int
variable (`use_moved`, `loop_move`). Few stage-2 bodies have those: at
first, only 4 to 13% of programs of these kinds got their mutation, and
nearly all the others had no chance at all. A mutant of these kinds now
steers the program toward them:
- **`alias`, `mut_read`:** `mut` parameters and `mut self` are drawn
  half the time (instead of 1/6 and 1/4). A call with `mut` arguments
  may go ahead with one `mut` place missing, if a read place of its type
  (`mut_read`) or one overlapping another argument (`alias`) is there
  instead; that argument is then the mutation.
- **`use_moved`:** a block may move a live owned variable itself (`var
  vN = x^`, and x isn't reinitialized before the block's end). If no
  chance to use x was taken when the block ends, a use of it goes there.
- **`loop_move`:** loops are drawn more often where an outer owned
  variable is live. If no chance was taken in a loop body, a move goes
  at its end. It never moves a variable the body assigns before the move
  (the assignment would reinitialize it on every iteration).
- **`use_moved`, `loop_move`:** a new local variable isn't an `Int`
  (redrawn once).

`DECL_FUZZ_STATS=1` prints how many chances each program had. In 3000
mutants (seeds 305 to 309), the number of programs of each kind that
got their mutation, and the number rejected (with the share made before
tuning):

| Kind | Made | No chance | Made, before |
|---|---|---|---|
| `type` | 372 | 7 | 89% |
| `cap` | 316 | 95 | 76% |
| `assign_read` | 310 | 25 | 89% |
| `loop_move` | 279 | 100 | 13% |
| `no_method` | 253 | 141 | 66% |
| `move_read` | 248 | 49 | 81% |
| `bound` | 223 | 164 | 51% |
| `implicit_copy` | 199 | 124 | 54% |
| `missing` | 195 | 137 | 66% |
| `mut_read` | 188 | 143 | 11% |
| `use_moved` | 188 | 66 | 4% |
| `sig` | 179 | 244 | 48% |
| `alias` | 81 | 201 | 5% |

A run restricted to a few kinds rejects many programs, so stage 3 turns
off proptest's `filter_too_much` health check.

**Validation.** The oracle found two generator bugs on its own. The
first was a `WRONG_LINE`: an outer loop's `loop_move` marked a loop
nested in its body instead. The second was a `NO_MARK`: stage 2's
`v = v` workaround (#7760) dropped a mutated `v = v` (`implicit_copy`),
taking the mark with it. The `ACCEPTED` verdicts above found the five
rules FM lacked. With all of them fixed, 4200 mutants (seeds 305 to
311, nightly 1.3.0.dev2026112316) were all rejected on a marked line.

Tuning the rare kinds made them common enough to show two more
problems. `ACCEPTED` verdicts showed the constant `if` rule above, and
`loop_move` mutants whose body assigned the variable before moving it.
A `WRONG_LINE` showed a compiler bug in the well-typed part of a
program (see Findings). With these fixed, 1200 mutants of the four tuned
kinds (seeds 601 and 602), 900 `loop_move` mutants (seeds 601 to 603)
and 2400 of all kinds (seeds 621 to 624) were all rejected on a marked
line. 200 well-typed programs (seed 221) passed stage 2.

### Findings

**A generic implicit copy in a dead ternary branch.** Among the first
`ACCEPTED` verdicts were two `implicit_copy` mutants that matched none
of the rules above. Reduced by hand:

```mojo
def take[T: Tr](var x: T) -> T:
    return x^


def g[T: Tr](p: T) -> T:       # Tr refines only Copyable
    return T.make(1) if 1 == 1 else take(p)   # accepted
```

Passing `p` to a `var T` parameter implicitly copies a value that isn't
`ImplicitlyCopyable`. Mojo accepts this, warning only that the branch
is dead. The same call is rejected in a live branch, in a dead `if 1 ==
0:` statement, and for a concrete type. A generic struct's constructor
in the dead branch (`B[T](p)`) is accepted too: the generator's own
shrunk program has `B3[Self](self)` in a trait default method. Filed as
[#7770](https://github.com/modular/modular/issues/7770). #7664 is the
same construct the other way around: there, valid code in the dead
branch is rejected.

Uses of a moved variable in a dead branch are accepted for any type,
which may be by design. The generator makes neither `use_moved` nor
`implicit_copy` mutants inside ternary branches.
`DECL_FUZZ_NO_DEAD_BRANCH_WORKAROUND=1` lets it. With that set,
`DECL_FUZZ_MUTANTS=implicit_copy` found and shrank the bug in six
minutes (seed 401).

**A ternary of two places is taken for a `mut` argument.** A
`loop_move` mutant was rejected for the wrong reason (`WRONG_LINE`).
The error was on an unmarked line, in a well-typed method body. Reduced
(first with a line-deletion script, then by hand):

```mojo
def h(x: B, y: String) -> Int:   # both read
    return 0


def main():
    var q = B("a", "b")             # B: two String fields
    var c = q.f0.byte_length()
    print(h(q, q.f1 if c < 0 else q.f0))
    # error: aliasing values passed immutably to 'x' argument and
    # passed mutably to 'y' argument in 'h' call
```

It needs both branches to be different places, one of them overlapping
another argument, and a read parameter: the same place twice, an
rvalue branch (`.copy()`), a `var` parameter or `Int` fields all
compile. It happens on 1117 and 1123, for a concrete struct, an
`ImplicitlyCopyable` struct, a type parameter, and with `self` as the
overlapping argument. Filed as
[#7781](https://github.com/modular/modular/issues/7781). In stage 2,
only branches of an `ImplicitlyCopyable` type other than `Int` can both
be places. The generator copied the else branch when both were, until
the fix reached 1.3.0.dev2026113005.

## Stage 4: near misses

Stage 2 plays safe: it treats a `mut` argument as using its whole root
variable, never reads a variable in the call that moves it, and treats
`_ = x^` as a move. A checker that is too strict in those places goes
unnoticed, since stage 2 never writes the valid programs it would
reject. #7781, found by luck in stage 3, is such a false rejection.

A **near miss** is a stage-2 program with one construct that is valid
but close to an error, made as a mutant is (its kind drawn first, then
made at a chance, 1/6 each). Unlike a mutant, it is still well typed,
so the evaluator gives its meaning and `build_and_compare.sh` checks it
as in stage 2: `BUILD_FAIL` is a false rejection, and the differences
are miscompiles. The near miss's line is marked `# NEAR`, and the
program starts with `# FM near miss: <kind>`. `DECL_FUZZ_NEAR=1` (or
`=disjoint,reinit`) turns stage 4 on.

| Kind | Construct | Next to the error |
|---|---|---|
| `disjoint` | `g(v.f0, v.f1)`, a `mut` field and another field (`mut` or read), or `v.f1.m(v.f0)` | `alias`: `g(v, v.f0)` |
| `read_alias` | `g(x, x)`, `g(x, x.f)`, `x.m(x)`, all read (not Ints, which are passed by value) | `alias` with a `mut` argument |
| `reinit` | `var y = x^` then, later in the block, `x = e` and a use of x; in a loop, of an outer x in one iteration | `use_moved`, `loop_move` |
| `move_copy` | `g(x^, x.copy())`, `g(x^, x.f)` (an Int field), `S(x^, x.f.copy())`: x moves at the call, after the other arguments are evaluated | `g(x^, x)`, which borrows x: an aliasing error |
| `discard_move` | `_ = x^` then a use of x: Mojo keeps x alive | `use_moved` |

Probes settled each construct (and the errors beside them) before the
generator made any. Two changes to the evaluator follow Mojo:
- An argument `x^` moves x only when the call is made, so arguments
  after it may still read x.
- `_ = x^` leaves x alive.

Neither changes the meaning of a stage 2 program, which never reads x
afterwards.

Waiting for a chance was enough for `reinit` and `discard_move`, but
not for the three that need a call. The calls, the variables and their
types they need seldom meet in a body: at first, 9 to 18% of programs
got the near miss. For those three, a block may build the statement:
`_ = g(...)` with the near miss's two arguments fixed and the others
drawn as usual, none of them using its variable. It picks a function
that isn't generic, a method with a read receiver, or (for `move_copy`)
a constructor, and writes `var vN = e` first if no variable of the type
it needs is there. In 3000 programs (seeds 305 to 309), the number of
each kind that got its near miss, and the number rejected:

| Kind | Made | No chance |
|---|---|---|
| `reinit` | 974 | 268 |
| `discard_move` | 891 | 226 |
| `move_copy` | 790 | 380 |
| `read_alias` | 522 | 730 |
| `disjoint` | 181 | 930 |

`disjoint` needs a struct with two fields of a callee's parameter
types, which few programs declare. Later, its callees grew to include
generic functions (instantiated with each choice of conforming types
from the pool, up to 64, with the type arguments written out) and
methods with a `mut self` receiver, which is then one of the two
fields (`v.f0.m(v.f1)`). That barely changed how often it's made (18%
of 1135 programs, seed 902) but varied the calls: of 60 near misses
(seed 901), 9 called a generic function and 33 a `mut self` method.

**Validation.** The first round, 600 programs of all kinds (seed 743,
nightly), gave one `DIFF_EXPECTED`. It was an evaluator bug, not a near
miss: the evaluator wrapped `100 * 4611686018427387904` in a comparison
of two literal expressions, which Mojo computes exactly (see
"Evaluation"). Stages 1 and 2 had never hit it. With the evaluator
fixed, seed 743 and 600 more (seed 744) gave no differences, and nor
did 300 on 1117 (seed 742). 400 well-typed programs (seeds 223 and 224)
and 600 mutants (seed 632) passed too.

### Findings

**`v = v if c else w` (#7760 again).** On 1117, a `move_copy` program
gave a `DIFF_O3`. The near miss had nothing to do with it: the cause was
`v0 = (v0 if a == a else v0)` on an `ImplicitlyCopyable` struct, the
self-assignment of #7760 through a ternary, which stage 2's `v = v`
workaround didn't catch. Reduced:
- `v = v if c else w` gives garbage at -O3 when `c` is true, as `v = v`
  does.
- `v = v if c else w.copy()` and `v = v if c else P(9, 9)` give the
  other branch's value instead, though `c` is true.
- `v = w if c else v` with `c` false is wrong too.

`v.copy()` in the branch, or a temporary, gives the right value. Both
1117 and 1123 do this. Reported in a
[comment on #7760](https://github.com/modular/modular/issues/7760#issuecomment-7153833750)
(11-24). The generator now copies a branch that is the assigned variable
itself (under the same `DECL_FUZZ_NO_SELF_ASSIGN_WORKAROUND`).

## Paths: errors on some paths only

Stage 2 keeps every variable's state the same on all paths: a block
that moves a variable live at its start reinitializes it at its end, so
after an `if` each variable is either live or moved, whichever branch
ran. Mojo's checker is path-sensitive. After an `if`, a variable can be
initialized on some paths and not others, and a `mut` argument has to
be initialized on every path to the return. Two mutant kinds and three
near-miss kinds test this. They are made by a **plan** that an `if`
draws for one variable, before its branches. In the plan, the branches
either move the variable (it was live), or reinitialize it (it was
moved). They do so in the then branch, the else branch, or both, at a
drawn point in the branch (or wherever a statement of the branch
already does).

Probes on the nightly settled Mojo's rules first:
- A use after an `if` that moved x on only some paths is an error at
  the use ("use of uninitialized value"), as after a move on all paths.
- `x = e` after such an `if` is fine, and so is never using x again.
  Mojo then destroys x at the end of the `if` on the paths that didn't
  move it.
- A field assignment `x.f = e` after such an `if` is an error at the
  move ("cannot be consumed, because 'x.f' is used later"). The plans
  never write one.
- A `mut` argument (or `mut self`) may be moved out (`var y = p0^`)
  if it's reinitialized on every path. Otherwise the error is at the
  `return` ("'p0' is uninitialized at return from this function"),
  or at the `def` line when there is no `return`.
- In a loop, a move on some paths of a variable from outside the loop
  is an error at the move, from the next iteration. Mutant plans are
  made only on variables declared inside the innermost loop body.

| Kind | Construct | Mojo's error |
|---|---|---|
| mutant `maybe_moved` | an `if` moves x in some branches (or reinitializes a moved x in one), then `_use(x)` | use of uninitialized value 'x' |
| mutant `mut_uninit` | a `mut` argument moved out and not reinitialized: in some branches, or after a move and reinitialized in one branch, or not at all; the `return` is marked | 'p0' is uninitialized at return from this function |
| near `maybe_moved` | an `if` moves x (owned or `mut`) in some branches, then perhaps `x = e` and a use; otherwise x is left alone, to be reinitialized later or destroyed on the other paths | |
| near `reinit_paths` | x moved before an `if` that reinitializes it in both branches, or in one and then after the `if`, then a use | |
| near `mut_reinit` | a `mut` argument moved out, then reinitialized on every path: in the same branch, in both branches, after the `if`, or at the end of the body | |

Mutants and near misses on these kinds use `DECL_FUZZ_MUTANTS` and
`DECL_FUZZ_NEAR` as before (`DECL_FUZZ_MUTANTS=maybe_moved,mut_uninit`).
As for the other kinds, a mutant plan isn't made in an `if` with a
constant condition or inside one. The near misses check destruction on
every path through the `Res` ledger: a compiler that destroys a
maybe-moved `Res` on the wrong paths gives `UNBALANCED`.

To give the plans something to reinitialize, these kinds sometimes move
a variable at the start of a statement (an owned one, or a `mut` one
for `mut_uninit` and `mut_reinit`). A plan can also move one itself just
before its `if`, if the condition doesn't use it. A body ends by
reinitializing each `mut` argument that is still moved. That is a
`mut_reinit` near miss, or for `mut_uninit` a chance to leave it moved.
Stage 2 never moves a `mut` argument. In 400 to 1400 programs per kind
(seeds 305 and 306), the share that got the construct:

| Kind | Made |
|---|---|
| near `mut_reinit` | 61% |
| near `maybe_moved` | 54% |
| mutant `mut_uninit` | 43% |
| mutant `maybe_moved` | 40% |
| near `reinit_paths` | 33% |

**Validation.** On the nightly, after the fix below:
- 400 path near misses (seed 502) and 300 path mutants (seed 502) were
  all OK.
- So were 200 stage 2 programs (seed 225), 300 mutants of all kinds
  (seed 633), and 200 near misses of the stage 4 kinds (seed 745).

Before the fix, the first round (seed 501) gave 300 OK mutants, and 9
`BUILD_FAIL`s and 3 `BUILD_CRASH`es among 300 near misses.

The first round showed that a plan can't simply assume its outcome. A
branch ends by reinitializing the variables it moved, and the value it
assigns one of them can move another, even the plan's variable after
the plan reinitialized it (`v2 = v3^`, then `v3 = v2^`). After the `if`,
the generator now takes the state each branch actually left: the
variable is live only if both branches left it live.

### Findings

**An -O3 crash.** Three `mut_reinit` programs of the first round, all
variants of one program, crashed the compiler at -O3 (a segmentation
fault, with no pass named in the backtrace). The near miss had nothing
to do with it: it was in a method no entry point called. Reduced, the
crash needs a method whose `if` condition is known only after inlining
(a call of a function returning `False`), a dead branch that copies a
two-level `ImplicitlyCopyable` struct argument into a local, a live
branch that builds and drops a value with a `__deinit__`, and three
chained calls of the method. -O0 to -O2 are fine. Both 1117 and 1123
crash. Filed as
[#7783](https://github.com/modular/modular/issues/7783). The generator
has no workaround. The crash is rare, and the program it needs is too
specific to avoid.

## Deferred initialization

A variable can be declared without a value (`var x: T`) and assigned
later. Until then it's like a moved variable. Two more kinds test
this, using the same plans as the path kinds: a plan whose `if`
declares x just before it (`PRE_DECL`), and assigns it in the then
branch, the else branch, or both. A `for` loop can also declare x
before it and assign it in its body. A third of the time the
assignment is itself an `if` with an assignment in each branch
(`if c: x = e1 else: x = e2`).

Probes on the nightly:
- After an `if` that assigns x in only some branches, a use is an
  error at the use ("use of uninitialized value 'x'"). Assigning x
  after the `if`, or never using x, is fine. Mojo then destroys x on
  the paths that assigned it.
- An assignment in a loop's body leaves x uninitialized after the
  loop, even with a constant count (`range(3)`). In the body, after
  the assignment, x is initialized, and the next iteration's
  assignment destroys the old value.
- Deferred variables of a type parameter (`var x: T`) and of `Int`
  behave the same.
- A field assignment to a variable without a value (`var x: Q;
  x.f0 = R(1)`) is accepted, and then destroys the fields never set.
  See "Findings" below. The generator assigns fields of live variables
  only.

| Kind | Construct | Mojo's error |
|---|---|---|
| mutant `uninit` | `var x: T`, assigned in one branch of an `if` (or in a loop's body), then `_use(x)` | use of uninitialized value 'x' |
| near `deferred` | `var x: T` (marked), assigned in both branches of an `if` and then used; or in one, then perhaps `x = e` and a use; or in a loop's body, used there, and perhaps assigned and used after the loop | |

`DECL_FUZZ_MUTANTS=uninit` and `DECL_FUZZ_NEAR=deferred` ask for them.
In 200 programs of each (seed 801), 63% of the mutants and 64% of the
near misses got the construct.

**Validation.** On the nightly, 300 `uninit` mutants and 400
`deferred` near misses (seed 811) were all OK. With the same build, so
were 300 mutants and 300 near misses of all kinds (seed 821). Of 200
stage 2 programs (seed 821), one was `UNBALANCED`, which was #7759
through a `mut self` that the workaround didn't cover yet (see stage
2's "Findings").

### Findings

**Field-by-field initialization destroys uninitialized fields.** The
probes found this before the generator did. `var x: Q; x.f0 = R(1)`
is accepted when the other fields are never set. When x goes out of
scope, Mojo destroys every field of Q, including `x.f1`, which was
never initialized (`R.__deinit__` prints garbage; with `List` fields
the program segfaults at -O0). If the struct has a custom
`__deinit__`, it runs on a value no `__init__` built. After `if c: x =
Q(...)` on some paths, a later `x.f0 = R(3)` makes the assignment in
the branch destroy the uninitialized x it replaces first. Mojo does
reject the case where every field is set this way ("used with all
fields manually initialized but without calling an '__init__'
method"). Both 1117 and 1123 do this. Filed as
[#7785](https://github.com/modular/modular/issues/7785).

## Early returns

A branch of an `if` can end with `return e`, of the body's result type.
One `if` in six gets one, in any mode. Before it, the branch
reinitializes every `mut` argument still moved. To the generator, the
branch then doesn't fall through: after the `if`, each variable is as
the other branch left it. The evaluator stops the body at the `return`,
from inside any loops.

Probes on the nightly:
- A `mut` argument still moved at an early `return` is an error at
  that `return` ("'p' is uninitialized at return from this function").
- A variable moved only on the returning path is live after the `if`,
  and so is one assigned only on the other path. One assigned only on
  the returning path is uninitialized after the `if`.
- A statement after a `return` in the same block only gets a warning
  ("unreachable code"). The generator never writes one.

An `if` with a constant condition never returns early: if its live
branch returned, Mojo would drop the code after it, and with it the
errors of a mutant placed there. The path kinds' plans pick the
returning branch so that the mutant stays a mutant: when the plan
moves x in one branch, the other branch may return, and when it
reinitializes x in one branch, that branch may return.

| Kind | Construct | Mojo's error |
|---|---|---|
| mutant `ret_uninit` | an early `return` (marked) with a `mut` argument moved out: moved just before it, or earlier | 'p0' is uninitialized at return from this function |
| near `early_return` | a plan whose returning branch is the one that leaves x moved: x moved in that branch, or reinitialized in the other; then a use of x after the `if` | |

`DECL_FUZZ_MUTANTS=ret_uninit` and `DECL_FUZZ_NEAR=early_return` ask
for them. Both make the early returns more frequent (one `if` in two)
and `mut` arguments more common. `ret_uninit` also gets a chance at
every statement: an `if` (on a condition that isn't constant) whose
branch moves a `mut` argument and returns. In 200 programs of each
(seeds 831 and 851), 70% of the mutants and 45% of the near misses got
the construct, and 10% of stage 2 programs executed an early return.

**Validation.** On the nightly, all OK: 300 `ret_uninit` mutants and
400 `early_return` near misses (seed 841), 300 stage 2 programs (seed
842) and 200 more of seed 821 (the round of the `mut self` form of
#7759, now clean), 400 mutants and 400 near misses of all kinds (seed
843).

## Loops: `while`, `break` and `continue`

A third of the loops are now `while` loops on a counter, a `var`
incremented first, so that a `continue` can't loop forever:

```mojo
var i2 = 0
while i2 < 3:
    i2 = i2 + 1
    ...
```

Inside a loop, the exit that ends a branch of an `if` can also be
`break` or `continue`. Before either, the branch reinitializes every
variable from outside the loop that was live at the start of the body
and has been moved since. The evaluator runs both, and a `while`
loop's counter starts at 1 in the body.

Probes on the nightly:
- A variable moved before a `break` is maybe-moved after the loop: a
  use there is an error at the use, and `x = e` or no use is fine.
- A variable moved before a `continue` (and not reinitialized) is an
  error at the first use the next iteration reaches, which may be the
  move itself. The same holds for a move in a branch of an `if` in the
  loop.
- Reinitializing before the `continue` or `break` is fine, and so is
  a `break` from an inner loop followed by `x = e` in the outer one.

| Kind | Construct | Mojo's error |
|---|---|---|
| mutant `break_moved` | x, from outside the loop (and not used by an enclosing loop), moved before a `break`; `_use(x)` after the loop | use of uninitialized value 'x' |
| mutant `loop_move` (extended) | the loop's move of an outer x can now be `if i == k: var v = x^`, perhaps followed by `continue` | as before, the whole loop is marked |
| near `loop_exit` | x moved (marked) before a `break`, then perhaps `x = e` and a use after the loop; or x moved and reinitialized before a `continue` | |

The mutants that assign or mut-borrow a read variable make no `while`
loops: the counter is a `var`, and would look like a read variable to
them. `break_moved` and `loop_exit` get a chance at every statement of
a loop's body (an `if` on the loop variable whose branch moves x and
exits), and a non-`Int` variable before the loop if it has none. In 200
programs of each (seed 851), 55% of the `break_moved` mutants, 64% of
the `loop_move` mutants and 64% of the `loop_exit` near misses got the
construct.

**Validation.** The first round (seed 861, nightly) gave 300 OK
`loop_move` mutants, 200 OK `ret_uninit` mutants, 300 OK stage 2
programs and 400 OK mutants of all kinds, but 57 `WRONG_LINE`s among
300 `break_moved` mutants and 14 build failures among 400 `loop_exit`
near misses. Both were one generator bug: the variable moved before a
`break` was recorded in the context, and a loop nested in the same
body, drawn after the `break`, took it as its own, so the outer loop
treated it as live after it. Each loop now keeps the outer loop's
record aside while it draws its body. After the fix, 300 `break_moved`
mutants and 400 `loop_exit` near misses (seed 881) were all OK, and so
were 400 near misses of all kinds (seed 882).

## Partial moves and counted structs

A field can be moved out of a variable (`var v = x.f^`). Probes on the
nightly settled the rules:
- The field has to be reassigned (`x.f = e`) on every path before x is
  used whole, before the field is read, and before x's lifetime ends or
  x is assigned whole. Otherwise the error is at the use ("use of
  uninitialized value 'x.f0'"), or at the move ("field 'x.f0' destroyed
  out of the middle of a value, preventing the overall value from being
  destroyed"), or at the `if` whose branches disagree.
- Reading another field in between is fine, and so is reassigning the
  field in both branches of an `if`, in a loop, or for a `mut` argument.
- `^` moves an `ImplicitlyCopyable` field too. A struct with its own
  `__deinit__` allows a partial move if the field is reassigned.
- A `deinit self` method replaces the destructor: the struct's
  `__deinit__` doesn't run, its remaining fields are destroyed.

| Kind | Construct | Mojo's error |
|---|---|---|
| mutant `partial_use` | `var v = x.f^` (marked), then `_use(x)` or `_use(x.f)` (marked) | use of uninitialized value 'x.f' |
| near `partial_move` | `var v = x.f^` (marked), up to two statements that don't use x, `x.f = e` (a third of the time in both branches of an `if`), then a use of x | |

x is a live owned or `mut` variable, and the field isn't an `Int`. The
statements in between don't exit: a `return`, `break` or `continue`
would reassign x whole, which is an error with a field moved out. A
mutant's x is declared in the innermost loop body. Each kind gets a
chance at every statement. In 200 programs of each (seed 871), 50% of
the mutants and 41% of the near misses got the construct.

A third kind, a mutant that never reassigns the field, didn't work.
Mojo reports "destroyed out of the middle of a value" where x would
otherwise have been destroyed, which is often at x's last use before
the move, on another line: 294 of 300 such mutants were `WRONG_LINE`.
And when the field moved is x's only one with a destructor, the rest
of x needs no destruction, so the program is valid: the other 6 were
`ACCEPTED`.

Half of the `Movable` and `Copyable` structs are now **counted**: they
have their own field-wise `__init__`, a copy constructor if they are
`Copyable`, and a `__deinit__`. These call `_born()` and `_died()`,
which keep the same ledger as `Res`, so a struct value destroyed twice
or never gives `UNBALANCED` as a `Res` would. (In the comptime twin
they do nothing.) A struct that a mutant marks isn't counted: its copy
constructor would fail on an unmarked line.

**Validation.** On the nightly, with the workaround below and counted
structs, all OK: 400 `partial_move` near misses (seed 881), 200
`partial_use` mutants (seed 914), 400 `disjoint` near misses (seed
911), 400 stage 2 programs (seed 912), 400 mutants and 400 near misses
of all kinds (seed 913). With the workaround off, 200 `partial_move`
near misses (seed 881) were OK too: counted structs change what a seed
draws, and the nested loop the bug needs is rare (18 in the 400 of the
first round).

### Findings

**A nested loop after a partial move.** The first round of 400
`partial_move` near misses (seed 881) gave 18 build failures, all
"value 'self.f1' cannot be consumed, because 'self' is used later" at
the move, though the field was reassigned before any use. Reduced:

```mojo
var q = Q(R(1), R(2))
var v = q.f0^
for i in range(2):
    for j in range(1):
        pass
q.f0 = R(5)
```

A single loop in between is fine, and so is a loop in an `if` or an
`if` in a loop; a loop nested in a loop (`for` or `while`) is
rejected, for locals, `mut` arguments and `mut self`. Both 1117 and
1123 reject it. Filed as
[#7787](https://github.com/modular/modular/issues/7787). The generator works
around it: a loop drawn while a field is moved out gets no loop inside
it. `DECL_FUZZ_NO_PARTIAL_LOOP_WORKAROUND=1` turns this off.

## An all-kinds campaign

With every kind above in place, a longer run on nightly
1.3.0.dev2026112505, without shrinking: three rounds of 2,000 stage 2
programs, 2,000 near misses of all kinds and 3,000 mutants of all kinds
(seeds 100i, 101i and 102i for round i), 2.5 hours in all.

| Run | Programs | Result |
|---|---|---|
| Stage 2 | 6,000 | all OK |
| Near misses | 3,204 | 3,201 OK; 3 `BUILD_CRASH` at -O3 (round 1); round 3 stopped by a generator error |
| Mutants | 9,000 | 8,992 OK; 8 `ACCEPTED` (round 3) |

A near-miss run stops at its first failure, so rounds 1 and 3 made 562
and 642 programs.

- **The -O3 crashes** are one program, tried three times. Its
  backtrace is the one of
  [#7783](https://github.com/modular/modular/issues/7783), at the same
  place in `mojo`, and it has a method chain like the one in that issue.
- **The accepted mutants** were all `mut_uninit`, in three distinct
  programs, and all valid: a generator bug. The plan's `if` left the
  `mut` argument moved inside a branch of an outer `if`. That branch then
  ended with an early return, which reinitialized the argument before
  the `return`. A block that returns leaves the variables as they were
  before it, so the argument was live at the body's marked `return`.
  Now an early return leaves the mutant's argument moved and is
  marked too, since Mojo reports the error there.
- **The generator error** ("evaluator: read of a moved variable") was a
  `loop_exit` near miss. Before its `continue`, the reinitialization of
  one variable moved another (`S0(p0^, ...)`) that the loop had already
  passed over. For Mojo, `^` on an `Int` is a copy; for the evaluator,
  `p0` was moved, and the code after the loop read it. The
  reinitializations before a `break` or `continue`, and at the end of a
  loop's body, now make no moves.

`DECL_FUZZ_REPRODUCE=<blob>` replays a failure from the `reproduce=`
blob it printed. An evaluator error now prints the program.

**Going on past failures.** The rounds that stopped early did so because
a run ends at its first failure. (The mutant runs only went on because
the wrapper script around the oracle printed `OK` for every verdict; for
the -O3 crash, bash's "Segmentation fault" message got past it on
stderr.) Three changes make a campaign count in full:
- `DECL_FUZZ_LOG=<file>` makes a run a campaign. Each program's
  verdict's first line is appended to the file, and each case that
  isn't OK is kept in `<file>.bad/` with its program and verdict. An
  error in the generator is logged as `GEN_ERROR`, with the program, and
  the run goes on.
- `known_crashes.txt` lists filed crashes, each as an issue, a build (O0,
  O3 or comptime) and a pattern in the build log. The oracles report a
  crash that matches as `KNOWN #<issue> ...`, which isn't a failure, so
  an ordinary run doesn't stop at it either. A campaign keeps those
  cases in `<file>.known/`. A pattern could also match a new bug with
  the same top frames, so the kept cases are worth a look now and then.
  `DECL_FUZZ_NO_KNOWN=1` turns the list off. For now it holds #7783,
  matched on its top frame at -O3.
- The oracles send their own stderr to `oracle_stderr.txt` in the case's
  directory, so only the verdict is printed.

`examples/decl_fuzz/campaign.sh BINARY OUT [ROUNDS]` runs the rounds
above. It writes the logs and kept cases to OUT, and prints each run's
verdict counts. A one-round smoke test on the nightly (60 programs of
each, seed 2000) was all OK. With fake oracles, campaign runs logged
and kept every case, a `KNOWN` verdict didn't stop an ordinary run,
and a generator with the loop fix reverted logged `GEN_ERROR` for the
near_3 program and kept it.

**Validation.** After both fixes, on the same nightly, all OK:
2,000 `mut_uninit` mutants (seed 1023, round 3's mutant seed), 2,000
near misses of all kinds (seed 1013, round 3's near-miss seed), 600
`loop_exit` near misses (seed 1041), 1,000 mutants of all kinds (seed
1042) and 600 stage 2 programs (seed 1043).

## Consuming methods (`deinit self`)

A method can take `deinit self`: it consumes its receiver, and the
struct's `__deinit__` doesn't run for it. Probes on the nightly:
- The receiver must be owned: `x^.m()`, `x.copy().m()` or `S(...).m()`;
  `x.m()` copies x implicitly if the type is `ImplicitlyCopyable`, and is
  an error ("cannot be implicitly copied") otherwise. On a `read`
  argument, `p^.m()` is "cannot transfer out of immutable reference".
- After `x^.m()`, a use of x is "use of uninitialized value 'x'", and
  `x = e` makes it live again. A `mut` argument consumed this way must be
  reassigned before the return. In one call, `h(x.f, x^.m())` and
  `h(x^.m(), x.f)` are both errors, as they are with `x^`.
- In the body, self is like an owned variable: its fields can be
  assigned, mut-borrowed and moved out, and `mut self` methods called.
  A field moved out needn't be reassigned: the remaining fields are
  destroyed at the end. Even `var v = self^` is fine; v is then a value
  like any other, destroyed with the struct's `__deinit__`.
- `deinit self` works in a trait requirement, and a generic function can
  call it (`x^.m()` with `x: T`). In a generic struct, the fields of type
  `T` need `Deinitable` (every FM trait refines it).

FM declares 1/6 of the methods that would take `self` with `deinit
self` instead, both a struct's own methods and trait requirements (with
no default body). A call's receiver is drawn as an owned value, so it is
`x^`, a copy, a new value, or an implicit copy, and the evaluator moves
x for `x^`. In the body, self has the kind of a `mut` argument, so the
generator assigns, borrows and moves it as it would one, and
reinitializes it before each return (not needed, but valid). The
mut_uninit and ret_uninit mutants leave self alone there, since a moved
self isn't an error.

A counted struct's `deinit self` method calls `_died()` before each
return, because its `__deinit__` won't. If Mojo ran both, or neither,
the ledger would be off and `main` would print `UNBALANCED`.

Two near misses do what only a `deinit self` method may, at the end of
its body:

| Kind | Construct | Why it's valid |
|---|---|---|
| near `deinit_drop` | `var v = self.f^` (marked), never reassigned; the return doesn't use self | the rest of self is destroyed field by field |
| near `deinit_move` | `var v = self^` (marked), never reassigned; no `_died()` | v is destroyed with `__deinit__` |

Their mutant counterparts in any other method are the ones of the
partial-moves and paths sections: `partial_drop` (dropped, since Mojo's
line for it is unpredictable) and `mut_uninit`. For these two near
misses, half of the methods take `deinit self`.

In 300 stage 2 programs (seed 3001), 41 evaluated a `deinit self`
call, 990 in all.

**Validation.** The first round gave `UNBALANCED` in 3 of 300 stage 2
programs and 20 of 200 near misses, with more deaths than births. That
was the generator: it decided whether a struct was counted from the
drawn flag alone, while the printer also requires `Movable` or
`Copyable`, so `ImplicitlyCopyable` structs' `deinit self` methods
called `_died()`. After the fix (`is_counted`, used by both), on
nightly 1.3.0.dev2026112505, all OK:
- 300 stage 2 programs, 200 deinit near misses and 300 mutants of all
  kinds (seeds 3002-3004);
- 1,000 stage 2 programs, 1,000 near misses of all kinds, 400 deinit
  near misses and 1,000 mutants of all kinds (seeds 3021-3024).

No compiler bugs so far: Mojo destroyed every consumed value exactly
once, at -O0, at -O3 and at compile time.

## `ref` results and bindings

A method can return a reference, `-> ref[origin] T`, and `ref r = e`
binds a name to a place. Probes on the nightly:
- The origin must be exactly the returned place's: `def get(ref self)
  -> ref[self] Int: return self.f1` is "cannot return reference with
  incompatible origin: 'origin_of(self.f1)' vs 'origin_of(self)'", and
  so is `ref[self.f2]`. `ref[self.f1]` is right.
- With `ref self`, the result is as mutable as the receiver: through a
  `read` argument or a temporary (`S(1, 2).get() = 5`), an assignment is
  "expression must be mutable in assignment", and passing it `mut` is
  "value passed to mutable argument must be mutable".
- A binding is to the place, not to its value. After `ref r = x.get()`,
  `x = S(5, 6)` makes r read 5. If x is moved and then reassigned, r
  reads the new value, even when the move is in a branch. A use of r
  while x is moved is "use of uninitialized value 'x'", and so is an
  assignment through r, though `x = e` would be fine there. If x's
  field `s` is moved out, a binding to `x.s.f1` is "use of uninitialized
  value 'x.s.f1'", and one to another field is fine.
- `r^` and `x.get()^` are "expression does not designate a value with
  an origin": nothing moves through a ref.
- Exclusivity is checked through refs, and precisely: `f(w, t)` with
  `ref t = w.s` (w passed `mut`, t read) is "aliasing values passed
  mutably ... and passed immutably", as `f(w, w.s)` is, and so is
  `f(w, w.s_ref())`. Disjoint fields through two bindings, or two
  accessors, are fine. (Ints passed read are copies, so they never
  alias.)
- Copies are as for the place itself: `var y = r` of a type that isn't
  `ImplicitlyCopyable` is "cannot be implicitly copied", and
  `r.copy()` is fine.
- A read Int argument has no memory: `ref r = a` is "value of type
  'Int' doesn't have a memory origin in 'ref' binding". Read struct
  arguments, even `ImplicitlyCopyable` ones, and loop variables can be
  bound.
- Bindings work in `deinit self` methods, in generic functions and on a
  generic struct's `Self.T` field.

Since a binding names a place, FM treats `ref` as spelling. Half of the
fields have an accessor `def fK_ref(ref self) -> ref[self.fK] T: return
self.fK`, and before each statement of a block there is a 1 in 6 chance
of `ref rN = <place>`, for a place of a live variable (the variable, or
one of its fields). The binding is in scope until the end of its block.
Where the generator would write a place of a live variable, `spell`
may write it another way: `x.fK_ref()`, a binding to the place, or a
binding to x followed by `.fK` or `.fK_ref()`. R_FIELD also uses an
accessor on any receiver, half the time. This applies to reads, copies,
`mut` arguments and receivers, assignment targets, and the near-miss
and mutant places, but not to:
- moves, which go through a ref by name only;
- assignments to a moved variable;
- the paths' reinitializations and uses.

The expression stays a variable or a field to the generator and the
evaluator. So Γ, exclusivity within a statement, the paths and the
evaluator need no change, and the probes show that Mojo agrees: it
checks a use through a ref as a use of the place.

Mutants and near misses then come almost for free. Through a binding to
a moved variable, a use_moved mutant is a ref used after its origin
moved. Through a binding to a read argument, mut_read and assign_read
mutate through an immutable ref. An alias mutant may alias through a
binding. Three new mutants and one near miss cover the rest:

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `ref_origin` | an accessor declared `-> ref[self]`, or another field's origin | cannot return reference with incompatible origin |
| `ref_move` | `rN^`, `rN.fK^` or `x.fK_ref()^` in an owned position | expression does not designate a value with an origin |
| `ref_rvalue` | `T(...).fK_ref() = e` (or a copy's, or `x^`'s) | expression must be mutable in assignment |
| near `ref_reinit` | `ref rN = x` (or `x.fK`), `var v = x^`, `x = e`, then `_use(rN)` | the binding is to the place, which is initialized again |

In 1,000 stage 2 programs (seed 5201), 597 evaluated a place spelled
through a ref, 65,804 in all.

**Validation.** At first, 26 of 60 stage 2 programs failed to build:
`ref rN = a` on read Int arguments (the generator's mistake; see the
last probe). After the fix, on nightly 1.3.0.dev2026112505, all OK:
- 1,000 stage 2 programs, 400 ref_reinit near misses and 600 ref
  mutants (seeds 5201-5203);
- 1,000 near misses and 1,000 mutants of all kinds (seeds 5204-5205).

No compiler bugs so far: through accessors and bindings, Mojo's
initialization, mutability and exclusivity checks matched the
generator's, and every program computed the evaluator's result.

## Value parameters

A struct can take a comptime value, `struct V[n: Int]`; `V[3]` and
`V[4]` are different types. Probes on the nightly:
- Arguments are folded: `V[1 + 2]`, `V[(5 - 2)]` and `V[6 // 2]` are all
  `V[3]`, as an argument, a field's type or a type argument
  (`B[V[2 * 1 + 1]]`).
- Symbolic arguments are canonicalized: in V's body, `V[Self.n + 0]`,
  `V[0 + Self.n]` and `V[Self.n * 1]` are `Self`, and `V[1 + Self.n]` is
  `V[Self.n + 1]`.
- Mismatches are errors: `take3(V[4](1))` with `take3(x: V[3])` is
  "cannot be converted from 'V[Int(4)]' to 'V[Int(3)]'", and returning
  `W[Self.n + 1](...)` as Self is "cannot implicitly convert 'W[(n +
  Int(1))]' value to 'W[n]'".
- `Self.n` and `V[3].n` are Int expressions, also in static methods and
  in associated constants (`comptime K0 = Self.n + (5)`), which a generic
  function reads through `T.K0`.

In FM a quarter of the structs that aren't generic take `[n: Int]`
(three quarters for the value kinds), with one or two values from -2 to
5. Types outside V's bodies are `V[k]` for those values; in its bodies,
Self is `V[Self.n]`. A value is a type of its own kind (VAL), so `V[3]`
is the type `STRUCT V` with argument `VAL 3`, and substitution,
unification and dispatch work as they do for `B[T]`: a call on a `V[3]`
runs V's bodies with `Self.n = 3`. An Int position can be `V[k].n` or
`Self.n` (rule R_VALN), and half of V's associated constants are
`Self.n + (v)`.

The printer writes each value as a marker, which `resolve_values`
replaces, occurrence by occurrence, with an expression equal to it:
`3`, `(1 + 2)`, `(5 - 2)` or `(3 * 1)`. So one program names the same
type several ways, and Mojo has to fold each one to see that they're
the same.

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `value` | `V[k + d](...)` where `V[k]` is expected, or `V[Self.n + d](...)` where Self is (d from 1 to 3) | cannot be converted, or cannot implicitly convert |
| near `value_expr` | Self written `V[e](...)` with e `Self.n + 0`, `0 + Self.n`, `Self.n * 1`, `1 * Self.n`, `Self.n - 0`, `(Self.n + 2) - 2` or `2 + Self.n - 2` | e is canonicalized to `Self.n` |

In 1,000 stage 2 programs (seed 6201), 300 read a value parameter,
144,999 times in all.

**Validation.** On nightly 1.3.0.dev2026112505 the results were:
- 1,000 stage 2 programs, 400 value mutants, and 1,000 near misses and
  1,000 mutants of all kinds (seeds 6201, 6203-6205): all OK;
- 400 value_expr near misses (seed 6202): 398 OK, and 2
  `DIFF_COMPTIME` (the same program twice).

**Found: a compile-time Int loses its upper 32 bits** (filed as
[#7798](https://github.com/modular/modular/issues/7798)). In that
program, `run_f1(-3, 0, 17)` printed 4611686027017322496 at compile time
instead of 4611686018427387904: two fields that held `a = -3` read as
4294967293 (0xFFFFFFFD). The trigger was an uncalled function, `run_f0`,
with the condition `(9223372036854775807 * V0[(3 * 1)].n) !=
V0[(1 + 2)].K0`. Reduced by hand to 20 lines, with no value parameter
left:

```mojo
struct S(Copyable):
    var x: Int

    def __init__(out self, var x: Int):
        self.x = x


comptime N: Int = 3


def unused() -> Int:
    if (9223372036854775807 * N) != 11:
        return 1
    return 0


def f(a: Int) -> Int:
    return S(a).x


def main():
    comptime k = f(-3)
    print(k, f(-3))  # 4294967293 -3
```

The wrapped product, 0x7FFFFFFFFFFFFFFD, has the low 32 bits of -3. With
`N = 5`, `f(-5)` is the one that's wrong. `N = 2`, `< 0` instead of
`!= 11`, returning the product instead of comparing it,
`@fieldwise_init` instead of the explicit `__init__`, or removing
`unused` or `S` each make it right. Nightly 1117 has it too. The value
parameters only brought the overflowing product into a condition that
folds.

### On functions, and arithmetic

Functions take value parameters too, next to type parameters, and
types can do arithmetic on them. Probes on the nightly:
- `def h[n: Int](p0: V[n], p1: V[n]) -> Int` infers n from its
  arguments: `h(V[3](1), V[(1 + 2)](2))` is fine, and `h(V[3](1),
  V[4](2))` is "cannot be converted from 'V[Int(4)]' to 'V[Int(3)]'". So
  is an explicit `h[4](V[3](1), ...)`.
- `def g[T: Tr0, n: Int](p0: T, p1: V[n]) -> V[n]` mixes the two kinds.
- A result can be `V[n + 1]`: `succ(succ(V[1](0)))` is a `V[3]`, and a
  method `-> V[Self.n + 1]` chains (`V[3](7).up().up()` is a `V[5]`).
  `V[1 + n + 1]` and `V[(n + 1) + 1]` are the same type.
- A parameter `p0: V[n + 0]` (or `V[n * 1]`) still lets Mojo infer n, but
  `p0: V[n + 1]` doesn't: "it depends on an unresolved parameter 'n'".

In FM a third of the functions (two thirds for the value kinds) have a
value parameter `n` over one struct V with one, at position 0 or 1 of
their parameters; its first argument has type `V[n]`, from which Mojo
infers it. Their signatures and bodies draw from `V[n]`, `V[n + 1]` and
`V[n - 1]` as well as the usual types, and so do V's own methods and
bodies, with `Self.n`. A new type kind OFF is `n + c`: substituting a
value k for n gives `V[k + c]`, and substituting another parameter m
(the caller's) gives `V[m + c]`, folded (`(m - 1) + 1` is m). To call a
function for a wanted result `V[n + 1]` in a context where that's
`V[k]`, unification solves n = k - 1; where it's `V[m]`, n = m - 1, so
the argument is a `V[m - 1]` and Mojo must see that the result `V[(m -
1) + 1]` is `V[m]`. Where nothing fixes n, it's drawn from the
arguments of V in the context's pool. A second value of a struct is
often a neighbor of the first, so that results `V[k + 1]` are wanted.

`n + c` is printed `n + c`, `c + n`, `(n + a) + (c - a)` or `n - (-c)`,
drawn per occurrence, and Int positions can read `n`, `(n + 1)` or
`V[n + 1].n`. A call prints its parameters explicitly half the time
(`g0[(1 + 2), S1](...)`).

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `value` | also `V[n + d](...)` where `V[n]` is expected, and a call with another value explicitly, `g0[4](V[3](...))` or `g0[n + 1](p0)` | cannot be converted |
| near `value_expr` | also, anywhere `V[n]` or `V[Self.n]` is written (signatures too, including the parameter n is inferred from): `V[n * 1]`, `V[2 + n - 2]`, ... | canonicalized to n |

A function gets a value parameter only when some struct has one, so in
1,000 stage 2 programs (seed 7211) 61 called one while running, 1,643
times in all; for the value kinds, struct and function odds are higher.
In 400 value mutants (seed 7223), 68 were an explicit call.

**Validation.** On nightly 1.3.0.dev2026112505 everything was OK: 2,200
stage 2 programs, 1,000 value_expr near misses and 1,000 value mutants
(seeds 7201-7203, 7211-7213, 7221-7223), and 1,000 near misses and 1,000
mutants of all kinds (seeds 7214, 7215). No new compiler bug: Mojo
folded every `(m - 1) + 1`, and inferred every n.

## Generic methods

A method can have type parameters of its own, in a trait or a struct:
`def m1[U: Tr0](self, p0: U, p1: Int) -> U`. Probes on the nightly:
- Calls infer U from the arguments (`s.m1(S0(1), 2)`) or write it
  (`s.m1[S0](S0(1), 2)`), also through a type parameter (`x.m1[S0](...)`
  with `x: T`, `T: Tr1`), and at compile time.
- A struct's implementation of a generic trait method must repeat the
  bound exactly. A stricter bound (`U: Tr2` for `U: Tr0`, Tr2 refining
  Tr0) or a looser one is "'S0' does not implement all requirements for
  'Tr1'". Renaming the parameter (`[V: Tr0]`) is fine.
- A type argument that doesn't conform is "'m1' parameter 'U' has 'Tr0'
  type, but value has type 'AnyStruct[B[S0]]'".

In FM a quarter of the methods that aren't static, in traits and structs
(half for the rename near miss), take `[U: TrN]` with any trait N. U is
PARAM 1 in every context: in a trait, PARAM 0 is Self; in a generic
struct, `Self.T`; in a struct with a value parameter, `Self.n`; in other
structs PARAM 0 is unused (its bound is -1, like a value parameter's,
so the pool leaves it out). The first parameter has type U, so that
Mojo can infer it, and the other parameters and the result are often U
too. Parameters whose types mention U are never `mut`.

A call's U comes from the result type wanted. The method's signature,
instantiated for the receiver, has a new kind HOLE where U is, and
`match_hole` matches it against the type wanted (everything else in the
signature is fixed, unlike in `unify`, where a function's parameters are
variables). If nothing fixes U it's drawn from the types that conform to
the bound. The call writes `[U]` half the time, and always when a mutant
changed an argument's type. The evaluator adds U to the callee's type
arguments (`[Self, U]`, `[T, U]`, or `[_, U]`).

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `bound` | also `x.m[X](...)` with X not conforming to m's bound | parameter 'U' has 'TrN' type, but value has type |
| `sig` | also an implementation of a generic method with another trait as its bound | does not implement all requirements |
| near `rename` | an implementation of a generic trait method names its parameter W | the name isn't part of the signature |

In 1,000 stage 2 programs (seed 7311), 139 called a generic method
while running, 8,580 times in all. Of 200 sig mutants, 21 were on a
generic method, and of 200 bound mutants, 43 (seed 7303).

**Validation.** On nightly 1.3.0.dev2026112505 everything was OK: 1,300
stage 2 programs, 600 rename near misses, 200 sig, 200 bound and 400
bound-or-sig mutants (seeds 7301-7304, 7311, 7312, 7316), and 1,000 near
misses and 1,000 mutants of all kinds (seeds 7314, 7315). No new
compiler bug.

## Conditional conformance

A generic struct can conform to a trait only for some type arguments:
`struct B[T: Tr0](Tr0, Tr1 where conforms_to(T, Tr2))`. Probes on the
nightly:
- `B[A]` conforms to Tr1 when A conforms to Tr2, also through a
  refinement, and in a generic context when T's bound refines Tr2 (Mojo
  proves it from the bound). Tr1's defaults then apply to `B[A]`.
- `B[C]` with C not conforming to Tr2 doesn't: passing it for a `T: Tr1`
  is "argument type 'B[C]' does not conform to trait 'Tr1'", and so is
  `B[T]` with T's bound not implying Tr2.
- The methods only Tr1 needs may be gated by the same condition, `def
  m1(self) -> Int where conforms_to(Self.T, Tr2)`, or not (then their
  bodies can't use it). Calling a gated method on `B[C]` is "violated
  constraint", or in a generic context "lacking evidence to prove
  correctness". A stricter condition on the method than on the
  conformance is "'B[T]' does not implement all requirements for 'Tr1'".
- Tr1's parents need implementations too, gated as well; a constant
  (`comptime K1 = 9`) needs no condition. A missing implementation or
  constant is reported at the struct even if nothing uses it.
- In the struct's header the condition names `T`; `Self.T` is "'Self'
  type is not available in this context".
- A function can have conditions too, `def w[T: Tr0, U: Tr0](x: T, y: U)
  -> Int where conforms_to(T, Tr1) and conforms_to(U, Tr2)`, joined with
  `and` (a comma is a syntax error), and its body can use them. A call
  that fails one is "violated constraint".

In FM a third of the generic structs (all of them for the where kinds,
which also make more structs generic and give them fewer unconditional
traits) get one conditional conformance, to a trait not already implied
by their unconditional ones, with a condition the bound usually doesn't
imply. They implement the methods of that trait and its parents that
their other conformances don't need, gated (half the time, always for
the where kinds) by the same condition. A quarter of the type
parameters of functions (half for the where kinds) get a `where
conforms_to(T, TrN)` with a trait the bound doesn't imply.

A body with a `where` (a gated implementation's, or a function's) uses
its condition: while it's drawn, `Program.facts` holds "PARAM p conforms
to TrN", which `conforms` consults besides the bound, so T values get
the condition trait's methods, static methods and constants, and
`B2[T]` types whose bound only the condition gives. That also keeps the
where mutant honest: inside a gated method, a gated call on `self`
isn't a violation (a first version counted it as one, and Mojo rightly
accepted those 7 "mutants"). A gated implementation whose signature has
Self as a type argument (`-> B2[Self]`, with Self substituted by
`B[Self.T]`) needs the condition to be well formed, so it always prints
its `where`.

`conforms(B[X], t)` is true if an unconditional conformance gives t, or
if the conditional one does and `conforms(X, Y)`; for X a type parameter
that's whether its bound refines Y, as Mojo proves it. Everything that
draws a type or a method goes through `conforms` and `methods_on`, so a
gated method is only called on receivers whose condition holds, and a
function's type arguments are drawn from the types that meet both its
bound and its `where`.

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `where` | a gated method called on `B[X]` with X failing the condition; `B[X]` (explicitly) as the type argument of a function or generic method whose bound only the conditional conformance would give; a type argument meeting a function's bound but not its `where`. Never in a ternary's branch or a constant `if` (Mojo drops a dead branch before checking constraints: 2 of 400 were accepted there) | violated constraint, lacking evidence, or does not conform |
| `where_impl` | a gated implementation of a required method, with a condition on a trait refining the conformance's (and not implied by the bound) | does not implement all requirements |
| near `where` | a gated method called on `B[X]` with X meeting the condition (half the time, a condition the bound implies) | the condition holds |

**Found: Mojo gives T a refined type under a `where` that it doesn't
identify with T** (filed as
[#7811](https://github.com/modular/modular/issues/7811)).
The first stage 2 and near miss rounds failed to build with "cannot
implicitly convert 'T(Tr3)' value to 'T(Tr3)'". Reduced, in `def f[T:
Tr0](p: T) -> Int where conforms_to(T, Tr1)`:
- `B[T](p)`, an implicit copy into a struct's constructor, is "cannot
  implicitly convert 'T(Tr1)' value to 'T(Tr1)'" (`B(p)`, `B[T](p.copy())`
  and `take(p)` are fine);
- `p if True else b.f0` is "ambiguous merge: left value has type 'T(Tr1)'
  and right value has type 'T'";
- `T.make1(1) if True else T.make1(2)`, with make1 a static method of
  Tr1, is "'Tr0' value has no attribute 'make1'", as if the second
  branch were checked without the `where`; so is an Int ternary `1 if
  True else T.make1(2).m()`.

The same happens in gated methods. The first is on 1117 too; the
ternaries compile on 1117, so they're a regression in 2026112505
(still there in 2026112605). The
workaround (`where_workaround`; DECL_FUZZ_NO_WHERE_WORKAROUND=1
disables it) draws no ternaries in bodies with a `where`, and passes
variables and fields whose types mention a type parameter with
`.copy()` there, to constructors and to every non-`mut` argument (the
generated programs also hit it through ref accessors in calls with
explicit type arguments, `g1[Self.T](self.f0_ref())`).

Two more generator bugs showed up as accepted mutants: an
implicit_copy mutant that the workaround's `.copy()` undid (it now
leaves marked expressions alone), and one that wasn't a mutant at all,
an implicit copy of a T whose bound is only `Copyable` but whose `where`
trait is `ImplicitlyCopyable` (`cap_of` now consults the facts too).

In 1,000 stage 2 programs (seed 7442), 15 called a gated method or a
function with a `where` while running, 2,220 times in all; the where
kinds make most of these constructs. With the final generator, on
nightly 1.3.0.dev2026112505, everything was OK: 1,000 stage 2 programs,
400 where near misses, 400 where, 267 where_impl and 300
implicit_copy-or-where mutants, and 1,000 near misses and 1,000 mutants
of all kinds (seeds 7436, 7441-7446). Without the workaround, 34 of 100
where near misses failed to build (seed 7437).

## Associated types

A trait can require a type, `comptime E0: Tr1`, and use it in its
signatures as `Self.E0`. Probes on the nightly:
- A struct binds it with `comptime E0 = A` (or `Self.T`, or `Self`); its
  implementations can write either `A` or `Self.E0`, and `S.E0(3)` and
  `var z: S.E0` work outside it.
- Generic code uses `T.E0` as a type (`def g[T: Tr0](x: T) -> T.E0`,
  `y: T.E0`), with Tr1's methods, static methods and constants
  (`T.E0.make1(3)`, `T.E0.K1`), at compile time too.
- A binding that doesn't conform to the bound (`comptime E0 = Int`, or a
  struct without Tr1), or a missing one, is "'S' does not implement all
  requirements for 'Tr0'". `T.E0` where T is wanted is "cannot implicitly
  convert 'T.E0' value to 'T'"; a C passed for `y: T.E0` with T = S is
  "cannot be converted from 'C' to 'S.E0'".

In FM a third of the traits (two thirds for the assoc kinds) declare
`comptime E<t>: TrU`, with any trait as the bound. A new type kind ASSOC
is `X.E<t>`, and `assoc(t, X)` normalizes it: for a struct X, it's X's
binding (substituted for a generic struct's argument), so `B[A].E0` and
`A` are the same type id; for a type parameter (or HOLE) it stays
symbolic. Substitution goes through `assoc`, so a trait method's
`Self.E0` becomes the binding for a receiver, and `T.E0` in a generic
function becomes the binding of the type argument. An ASSOC type
conforms to its bound's refinements, has the bound's capability, and has
no fields, so it's used like a type parameter: through the bound's
methods, makes and constants, never `X.E0(...)`. The pool of a context
holds `T.E<x>` for each type parameter T and each trait x its bound
implies that has one; signatures, fields of generic structs
(`Self.T.E0`) and bodies draw from it.

After the struct headers, each struct binds the associated types of
every trait it conforms to (conditionally too), to a type of its pool
that conforms to the bound, Self included. A struct with no such type
gives up the conformances that need it, repeated until nothing changes
(giving one up can leave another struct without candidates), and its
constants for those traits. A call of a function with result `T.E0`
can't infer T from the result type: unification records the pair, and
`call_assignment` takes the first T allowed whose E0 is the type wanted
(Mojo then infers T from the arguments).

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `assoc` | a struct binding E<t> to a concrete type that doesn't conform to the bound | does not implement all requirements |
| `missing` | also a binding left out | does not implement all requirements |
| near `assoc` | one struct writes one of its bindings as `Self.E<t>` in its signatures, fields and bodies | it's the same type |

Three generator bugs showed up on the way:
- Dropping a conformance in the binding pass could leave a field type
  drawn earlier ill formed (`B0[S2]` with S2 no longer conforming to
  B0's bound): 5 BUILD_FAILs and 2 evaluator errors. Such programs are
  now discarded.
- A missing mutant that left out a binding named by an implementation's
  signature (`-> Self.E0`) made Mojo stop at "'V1[n]' value has no
  attribute 'E0'" on that line, before reporting the struct: it now
  leaves out only bindings no signature names.
- A near miss whose alias was never printed wasn't one; such programs are
  discarded.

In 1,000 stage 2 programs (seed 7511), 565 declare an associated type
and 310 write one (`T.E0`, `Self.T.E0`, `Self.E0`), but only 14 call a
method, a make or a constant through one while running, 568 times in
all.

**Validation.** On nightly 1.3.0.dev2026112605 everything was OK, over
the last three versions of the generator (each fixing one of the bugs
above): 1,900 stage 2 programs, 700 assoc near misses, 400 assoc, 900
missing, 600 assoc-or-missing and 300 missing-or-type mutants, and
1,000 near misses and 1,000 mutants of all kinds (seeds 7511-7516,
7521-7523, 7531, 7532). No new compiler bug.

**Found later: a stack overflow on a nested recursive binding** (filed
as [#7814](https://github.com/modular/modular/issues/7814)). In the exceptions
step's rounds, 5 maybe_moved near misses (without any `try`) crashed the
compiler after parsing, with 256 frames cycling through the same
addresses. Reduced: `struct B1[T: Tr0](ImplicitlyCopyable, Tr0)` with a
field `var f1: Self.T.E0` and `comptime E0 = B1[B1[Self.T.E0]]` (one
level, `B1[Self.T.E0]`, compiles), on 1117, 1125 and 1126. The
workaround: a binding doesn't nest its own struct twice around an
associated type (DECL_FUZZ_NO_ASSOC_NEST_WORKAROUND=1 disables it).

## Value parameters on methods

Like a generic method's `U`, a method's own value parameter `[k: Int]`
is PARAM 1 (`k`, so it can't clash with a struct's `n`), and its first
parameter is `V[k]`, from which Mojo infers it. Signatures and bodies
also use `V[k + 1]` and `V[k - 1]`; `match_hole` solves `k + c = ty`
for the result type wanted. A call writes `x.m[k]` half the time, and
the value mutant also gives one explicitly another value. An eighth of
the methods take one (more for the value kinds) when some struct has a
value parameter. Validation on nightly 1.3.0.dev2026112605: 300 stage 2
programs, 300 value_expr near misses, 300 value mutants and 200 rename
near misses, all OK (seeds 7601-7604). One generator bug on the way: a
value method's `k` made `sig_text` mark its signature as a rename near
miss.

## Exceptions: typed `raises` and multiple `except` clauses

The nightly changelog adds experimental typed errors: `def f() raises
E1 -> Int`, and `try` blocks with several typed handlers, `except E1
__as e:`, then perhaps an untyped one. Probes on 2026112605 (1117 doesn't
parse `__as`):
- The first handler whose type matches runs; nested `try`s, `else`,
  `finally`, `continue`/`break` in handlers, re-raising `e^` and moving
  `e` out all agree at -O0, -O3 and compile time, and error values with
  destructors are destroyed exactly once.
- A typed `try` must be exhaustive, even in a function that could let
  the error propagate (`raises E2`), and even when an outer `try` would
  catch it: "unhandled error types in try body: 'E2'". A handler for a
  type the body doesn't raise, a duplicate, or anything after `except:`
  is "unreachable 'except' clause" (a warning).
- Error types needn't be Writable, except to become an `Error`: an
  untyped `raises` function lets an E1 out as an Error (which only an
  untyped handler catches), and that needs E1 Writable ("cannot
  implicitly convert 'X0' value to 'Error'").
- A function that `raises E2` can't raise or propagate an E1: "cannot
  implicitly convert 'E1' value to 'E2'". A `mut` argument must be
  initialized at every raise point, and what the callee did to it before
  raising stays.

In FM, error types X0 and X1 are counted structs (`_born`/`_died`, so the
ledger checks that every error is destroyed once) with one field `code`.
A new type kind ERR is the type of a handler's binding; it's in no pool.
Half of the functions raise (none for the kinds that move `mut`
arguments, which a raise would leave uninitialized), `raises` or `raises
Xk`, and their bodies get `if c: raise Xk(e)` statements. A raising call
goes only where its error goes somewhere (`raise_ok`): a `try` body, or
a function raising Error or the same Xk, and not where a field is moved
out (unless a `try` begun inside that region catches it). A `try`
statement freezes the variables from outside it (read-only: a raise can
come anywhere, so a move would leave them maybe moved), and its body may
also `raise` directly. Its handlers cover exactly the types the body
raised (`Ctx.raised`): typed handlers in a random order, then `except:`
for the rest (at least one, and always for Error). A `try` whose body
raises nothing is printed as its statements.

The evaluator raises an Error "RAISE" (with `err_type`, `err_value`):
`call` writes `mut` arguments back first, and retypes the error as Error
when it leaves a `raises` function; `S_TRY` runs the first matching
handler with the error bound.

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `unhandled` | a `try` with typed handlers only, one left out | unhandled error types in try body |
| `raise_ctx` | a call of a raising function where nothing catches it | cannot call function that may raise in a context that cannot raise, or cannot implicitly convert |
| `raise_type` | `raise Xj(...)` in a function that `raises Xk` | cannot implicitly convert 'X1' value to 'X0' |
| near `unreachable` | a handler for a type caught before, or not raised, or after `except:` (body `pass`) | a warning only |

**Found: an unreachable handler can't use anything** (filed as
[#7812](https://github.com/modular/modular/issues/7812)). A handler
Mojo warns is unreachable, whose body uses its binding `e` or a local
variable from before the `try`, is rejected with "use of uninitialized
value". The generator hit it with a bare `except:` after handlers for
every raised type, and with a `try` whose body raised nothing. The
workaround: a bare handler always catches at least one type, a `try`
needs a raising body, and the near miss's handler is `pass`
(DECL_FUZZ_NO_UNREACHABLE_WORKAROUND=1 lets it use its binding).

**Found: a compiler crash on a `try` with a raising call in a dead
branch** (filed as
[#7813](https://github.com/modular/modular/issues/7813)). The
compiler segfaults ("Crash parsing statement" at the `try`, in
`mlir::Attribute::getContext`) when a `try` body's raising call is in an
`if False:` (or `if 1 != 1:`, or the `else` of `if True:`) and another
statement follows. Plain `raises` and `except e:` crash too, on 1125 and
1126 but not 1117: a regression. Reduced from 9 crashes in the first
rounds (valid programs and mutants) with a statement-level reducer
(scratchpad `red/reduce.py`, which also needs the crash to come without
errors, or it reduces to a broken program). The workaround: no raising
calls in a constant `if` or a ternary's branch inside a `try`
(DECL_FUZZ_NO_DEAD_RAISE_WORKAROUND=1 disables it).

In 1,000 stage 2 programs (seed 7771), 184 raise and catch while
running: 961 `raise` statements executed and 955 handlers run (a raise
whose code expression raises first counts, but isn't the one caught).

**Validation.** With the final generator on nightly 1.3.0.dev2026112605
everything was OK: 1,000 stage 2 programs, 2,600 near misses and 1,000
mutants of all kinds, 300 unreachable and 300 assoc near misses, and 400
unhandled-raise_ctx-raise_type mutants (seeds 7762, 7771-7776). Without
the dead-raise workaround, 100 stage 2 programs were OK too (seed 7756,
an earlier version): the crash needs a raise point in a constant branch
followed by a statement, which the stage 2 odds rarely make.

Generator bugs found on the way: X0 and X1 weren't Writable; a `try`
printed as a group kept its locals in the evaluator's frame (variable
slots shifted: an evaluator crash, and DIFF_EXPECTEDs); an empty group
printed `pass` (not allowed alone in a block, nor in a trait method
with a result); the evaluator kept an error's type through a `raises`
function (a DIFF_EXPECTED: Mojo was right); raising calls between a
partial move and the field's reassignment, including in the
reassignment's value.

## `where` on value parameters

Mojo's constraints (`where n > 0` on a function, a method or a struct)
are checked symbolically ([the manual's constraints
page](https://docs.modular.com/mojo/manual/metaprogramming/constraints)).
A call with a value is evaluated ("violated constraint" if it's false).
A call with a symbolic value needs evidence, a known proposition: the
caller's own `where`, a `comptime assert` before the call, or a
`comptime if`. Probes on nightly 1.3.0.dev2026112605 pinned down which
known propositions count as evidence:
- Both sides are canonicalized: `1 + n`, `(n + 2) + (-1)` and `n + 1` are
  the same, so are `n * 2` and `n + n`, and constants fold (`n > (1 -
  1)` is `n > 0`).
- `>` and `>=` (and `<`, `<=`) are related by one: `n > 0` is `n >= 1`,
  `n <= 4` is `n < 5`, and the sides can be swapped (`0 < n`).
- A conjunct of a known `and` counts, and a known A gives `A or B`.
- Nothing else does: the constant doesn't move across (`n > 1` doesn't
  give `n - 1 > 0`), there's no deduction (`n >= 3` doesn't give `n >=
  1`; `n == 3` doesn't give `n > 0`), and negation isn't normalized
  (`-n < 0`, `not (n <= 0)`). The error is "lacking evidence to prove
  correctness", noting the proposition needed (`((n - Int(1)) > Int(0))`).
- Constraints are checked in dead code too (`if False:`, a branch of a
  ternary), except in the dead branch of a ternary with a constant
  condition (found later, below).

So in FM a proposition about a value parameter n is `n + c >= k` or `n
+ c <= k` (`Prop`), which is its canonical form: `c` stays on the left.
Half of the functions with a value parameter get one or two in their
`where` (joined by `and`, after any `conforms_to`), each written in one of
four forms (`n + c > k - 1`, `k <= n + c`, ...) with both sides spelled
as `resolve_values` draws them. Half of them are copied from another
function over the same V, with n + d for n (d in 0, 1, -1), so that this
one can call that one with `V[n + d]`; the others are true of one of V's
values. A third of them (two thirds for the vwhere kinds) start their
body with a `comptime assert` their `where` implies arithmetically, but
not equal to any of it: it never fails, since every instantiation meets
the `where`.

While a function's body is drawn, `vfacts` holds the keys of what it
knows. `vw_holds` checks a call: a value must make each proposition
true; `n + d` needs each one, with n + d for n, among the keys. It
filters the value choices (`targ_choices`, also for the near misses'
callees) and the values unification fixes (`call_assignment`). A
struct's own methods and value methods know nothing, so they call these
functions only with values.

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `vwhere` | a call whose value fails the `where`, or whose symbolic value has no evidence (often a stronger known proposition) | violated constraint; lacking evidence to prove correctness |
| near `vwhere` | a call whose only evidence is the `comptime assert` (the `where` is stronger) | the assert is a known proposition |

For the vwhere kinds, functions' ranks rise with their index, so that
each can call the ones whose requirements its `where` copied; for the
near miss the first proposition is a strictly stronger form of one,
and the assert is that one.

### Parameters Mojo can't infer

A quarter of the value parameters (half for the infer mutant) aren't
inferable: the function's first parameter is `V[n + 1]` or `V[n - 1]`
(Mojo doesn't solve through the arithmetic, "it depends on an
unresolved parameter 'n'"), so every call writes the value,
`g0[2](V[3](...))`. `targ_choices` gives n = the argument's value - c.
The infer mutant leaves the brackets out, only where the argument is a
value: the first round's 8 accepted infer mutants showed that Mojo does
infer through the arithmetic when the argument's type has the same
shape, `g1(V[k + 1](...))` for `p0: V[n + 1]` (n = k), or a result typed
`V1[Self.n - 1]` for `p0: V1[n - 1]`. It matches operand by operand:
the equal type `V[1 + k]` gives n = 1 and then "cannot be converted from
'V[(Int(1) + k)]' to 'V[Int(2)]'", and `V[k - (-1)]`, `V[(k + 2) +
(-1)]`, `V[k]` and any value fail ("it depends on an unresolved
parameter"). Sound, but it depends on the spelling of equal types, and
the message names a value nobody wrote (filed as
[#7816](https://github.com/modular/modular/issues/7816)):

```mojo
def g1[n: Int](p0: V[n + 1]) -> Int:
    return n

def h[k: Int](p0: V[k]) -> Int:
    var a = g1(V[k + 1](p0.f0))  # n = k
    var b = g1(V[1 + k](p0.f0))  # error: ... to 'V[Int(2)]'
    return a + b
```

### Nested associated types

A bound's associated type can have one of its own: with `trait Tr0:
comptime E0: Tr1` and `trait Tr1: comptime E1: Tr2`, `T.E0.E1` is a
type with Tr2's methods, makes and constants (probed on the nightly,
at compile time too). ASSOC already allowed any owner; the pools now
hold `T.E<x>.E<y>` for each y the bound of x implies, so signatures
(`Self.E0.E1` in a trait), fields (`Self.T.E0.E1`) and bindings
(`comptime E0 = Self.T.E1.E1`) use them, and substitution makes deeper
ones (`U.E1.E1.E1`). Unification records the pattern with its type
parameter at the root of the chain, and `call_assignment` substitutes
each candidate into it.

In 1,000 stage 2 programs (seed 7801), 92 have a `where` on a value
parameter, 56 a `comptime assert`, 34 a parameter Mojo can't infer, and
177 a nested associated type; while running, 19 call a function with a
value `where` (188 calls), and 14 use a nested type (367 times).

**Validation.** With the final generator on nightly
1.3.0.dev2026112605 everything was OK: 500 stage 2 programs, 81 vwhere
near misses, 300 vwhere, 134 infer and 300 assoc-or-missing mutants,
and 400 near misses and 400 mutants of all kinds (seeds 31-37; the
near misses and infer mutants are filtered hard, so fewer than asked
for). Before that, 376 stage 2 programs, 225 vwhere mutants and 580
near misses and mutants of all kinds were OK too (seeds 21-26). No
compiler crash or miscompilation; the inference quirk above
(#7816) is the only finding.

Generator bugs found on the way:
- The 8 accepted infer mutants above (Mojo was right).
- An infinite type: a binding with a nested associated type,
  `comptime E0 = B[Self.T.E0.E0]` with S binding E0 to `B[S]`, makes
  `B[S].E0` the type `B[B[S].E0]`, and normalizing it never ended (a
  stack overflow in `subst`, worker processes killed by SIGSEGV). A
  binding with one level, `B[Self.T.E0]`, recurses on a smaller
  argument, so bindings now leave out types with a nested associated
  type in them.
- A struct that contains itself through associated types (B's field
  `Self.T.E0.E0` in `B[S]`, with S.E0 = C and C.E0 = B[S]) made drawing
  one of its values recurse until the data ran out; with nested fields
  it got deep enough to overflow the stack first. Argument lists now
  nest at most MAX_NEST (24) deep, and a deeper draw is STUCK.
  `DECL_FUZZ_FORK=1` (each test case in a child process) shrinks such
  crashes of the generator.
- The vwhere near miss was rare (7 in 200): a call needing only the
  assert needs an earlier function, of lower rank, whose need the
  caller's `where` strengthens. For the vwhere kinds ranks now rise
  with the index, and the near miss draws that structure on purpose;
  the overruns of their bigger programs no longer fail the
  `data_too_large` health check.

## Two own parameters, `comptime if`, gated methods, and W

**Two parameters of their own.** A third of the generic methods (two
thirds for the own2 kinds) have both a type and a value parameter, `def
m[U: TrN, k: Int](self, p0: U, p1: V[k], ...)`, in traits and structs:
U is PARAM 1 and k PARAM 2, and HOLE i stands for own parameter i, so
`match_hole` solves both from the result type (`method_assign`). Probes
on the nightly: a call can write both (`x.m[S1, 3]`), U alone (k is
inferred), `k=` alone, or both by keyword in either order, on concrete
and generic receivers; both swapped, `x.m[3, S1]`, is "parameter 'U' has
'Tr0' type, but value has type 'IntLiteral[3]'". Calls draw one of the
forms; the own2 mutant writes them swapped, the own2 near miss by
keyword with k first (`x.m[k=3, U=S1]`).

**`comptime if` as evidence.** In a function over n, a statement
`comptime if <prop>:` (an `else` half the time) gives its first branch
the proposition, so calls there can need it. It's mostly what another
function on V needs with n + d for n and isn't known yet, and goes into
`vfacts_assert`, so the vwhere near miss covers it too. Mojo
instantiates one branch per n and checks moves per instantiation, so
the outer variables are read-only in both branches (as in a `try`),
which are drawn as a constant `if`'s (no use_moved, loop_move or where
mutants there, no raises in a `try`). The evaluator tests the
proposition with n's value.

**Gated methods.** Trait methods can't have a `where` ("'where' clauses
on trait methods are not supported"), but a struct's own methods can,
on the struct's value: a quarter of a valued struct's own methods (half
for the vwhere kinds) get `where Self.n + c >= k` (or `<=`). The model
is the functions': PARAM 0 is `Self.n` in the method's body, which knows
its `where`; `methods_on` leaves out a method whose `where` fails for the
receiver (`V[3]`, or `V[n + 1]` without evidence), so no call, near-miss
callee or `mut` call sees it. For the vwhere mutant, failing (receiver,
method) pairs are candidates too, and choosing one is a chance (if it
isn't taken, the rule is stuck and another one is tried).

**Non-inferable type parameters.** A sixth of the functions (half for
the infer mutant) get one more type parameter, W, that no parameter's
type mentions (`def g0[T: Tr0, W: Tr1](p0: T) -> W`), with a bound whose
closure has a make of lower rank than the function, so that its body can
build W values (`W.make1(...)`) and its result can be W. Calls write
all the type arguments, or just `g0[W=S1](x)` by keyword; the infer
mutant leaves them out ("failed to infer parameter 'W'"). Functions'
third type parameter is named W (`fn_names`).

In 1,000 stage 2 programs (seed 7911), 119 declare a method with two
own parameters, 66 have a `comptime if`, 62 a gated method, and 106 a
non-inferable type parameter; while running, 31 call a two-parameter
method (277 calls), 17 run a `comptime if` (1,739 times), and 11 call a
function with a value `where` (752 calls; gated methods' calls
aren't counted).

**Validation.** On nightly 1.3.0.dev2026112605, everything was OK but
2 accepted vwhere mutants (the same program twice): 500 stage 2
programs, 296 infer, 298 vwhere, 200 own2 and 200 no_method-bound-where
mutants, 78 vwhere and 200 own2 near misses, and 400 near misses and 400
mutants of all kinds (seeds 81-89); before that, the two-parameter
methods alone: 400 stage 2 programs, 300 own2 mutants and near misses,
300 bound-sig-value mutants and 200 rename-value_expr near misses (seeds
41-45). After the fix below, 500 vwhere mutants, 300 stage 2 programs and
65 vwhere near misses were OK (seeds 91-93).

**Found: constraints aren't checked in a constant ternary's dead
branch.** The accepted mutant called a gated method without evidence in
`(... if V1[3].n < V1[(2 * 1)].n else ...)`, a ternary whose condition
is constant (false). Probes: in the dead branch of `x if 3 < 2 else y`,
neither a call lacking evidence (`g0(p0)` for `where n > 0`) nor one
violating the constraint (`g0(V[0](1))`, `V[0](1).m()`) is rejected,
for functions and gated methods alike, while ordinary type errors there
are (a wrong type, an unexpected argument, a missing attribute), and the
same calls in an `if 3 < 2:` statement or in the live branch are
rejected. It's the same mechanism as
[#7770](https://github.com/modular/modular/issues/7770) (implicit copies
in that branch), where the maintainers explain that the dead branch is
checked under the assumption `not True`, which proves every constraint.
We added it there as a
[comment](https://github.com/modular/modular/issues/7770#issuecomment-7209558100). The generator makes no vwhere mutants in ternary
branches (`in_branch`), as for the other dead-branch kinds.

## More exceptions: raising methods, `else`, `finally`, re-raising, carried values

Probes on 2026112605:
- **Trait methods.** A struct's implementation of a trait method has to
  raise what the declaration does, or nothing: for `raises X0`, `raises
  X0` or no `raises`; for `raises`, `raises` or none. Anything else
  (`raises X1`, `raises` for `raises X0`, `raises X0` for `raises`, or
  raising for a method that doesn't) is "'S' does not implement all
  requirements for 'Tr'", with a note naming both error types. A call
  on the struct itself goes by the implementation (one that doesn't
  raise needs no `try`); a call through `T: Tr`, by the trait.
- **`else` and `finally`** work as in Python: `else` runs when the body
  finishes without raising and without `return`, `break` or `continue`,
  and an error raised in it isn't caught by the same `try`'s handlers;
  `finally` always runs, last, and a `return` in it drops an error on
  its way out. Neither can see the body's variables ("use of unknown
  declaration"). For moves, Mojo treats the handlers and `else` as
  branches that join before `finally`: an outer variable moved in `else`
  and not reinitialized is "use of uninitialized value" in `finally`,
  and fine if `else` reinitializes it.
- **Re-raising.** A typed handler's binding is owned: it can be
  assigned, moved, and re-raised with `raise e^`, as its type (to an
  outer `try`'s handler, or out of a function raising it or Error). A
  bare `except e:` binds the errors left after the typed handlers as
  their common type: with one type left, e is of that type (`e.code`
  works, and `raise e^` raises it), else an Error (as the changelog
  says). It's borrowed: `raise e^` works, with a warning that the
  transfer has no effect.
- **Carried values.** An error type can carry a struct value, but to
  become an Error it must be Writable, and the default `write_to`
  derived from the fields fails when one isn't ("Could not derive
  Writable for X2 - member field `val: S` does not implement Writable",
  when the conversion is instantiated), so it needs one written by
  hand.

In FM:
- **Raising methods.** A third of the non-static methods (half for the
  exception kinds), not `deinit self` ones (a counted struct's must call
  `_died()`), raise: `raises` or `raises Xk` (MethodDecl.raise_ty).
  Which trait methods each struct implements is drawn before the bodies
  (`plan_impls`), with what each implementation raises (`impl_raises`: a
  quarter of a raising method's raise nothing), so that a call's error
  type is known where it's drawn: `method_raise` gives the
  implementation's for a struct receiver, the trait's for a type
  parameter (or an associated type of one). Method calls go only where
  `raise_ok` allows, and `try` bodies record what they raise, as for
  functions; near misses' callees don't raise. The evaluator retypes an
  error leaving a `raises` body as an Error (`run_raising`).
- **X2** (half the programs, 3/4 for the exception kinds) is a third
  error type, with a second field `val` of a concrete Copyable struct
  (`Program.carry_ty`) and a hand-written `write_to`. `raise X2(code,
  val)` draws an owned value; handlers read `eN.val` (or copy it).
- **Handlers.** Half the bare handlers bind the error, `except eN:`,
  typed as Mojo does: the one type left, or Error (ERR -2, with no
  fields). A third of the handlers with a binding end with `raise eN^`
  where the error goes (`raise_ok` for that type), not after an exit.
  The read-only mutants (assign_read, mut_read) leave bindings out: a
  typed handler owns its error.
- **`else` and `finally`** clauses come a quarter of the time each (half
  for the try kinds), as S_HANDLER statements with target H_ELSE and
  H_FINALLY, last in the `try`'s handler list. They're drawn like
  handlers, with the outer variables read-only and the enclosing
  context's `raise_ok`: an error from either goes outward. The evaluator
  (`try_part`) runs `else` only after a body with no exit, and `finally`
  on every way out, keeping a pending error or `return` value unless
  `finally` exits itself.

| Kind | Construct | Mojo's error, or why it's valid |
|---|---|---|
| `raise_impl` | a struct's implementation raising other than its trait's declaration allows | does not implement all requirements |
| `try_scope` | `_use(vN)` in `finally`, for a variable the `try` body declared | use of unknown declaration |
| `try_move` | `var vM = v^` in `else` for an outer variable, `_use(v)` in `finally` | use of uninitialized value |
| near `try_move` | the same, with `v = ...` after the move in `else` | valid: `v` is initialized on every path into `finally` |

raise_ctx also calls raising methods where nothing catches them, and
raise_type also re-raises a handler's error (of the wrong type, or an
Error) in a function raising another type.

In 1,000 stage 2 programs (seed 7901), 162 run a `finally` (738
times), 91 an `else` (376), 19 re-raise (36), 39 raise an X2 (73), and
13 have an error leave a method (67); 251 raise and catch.

**Found: an "override" of a trait default that raises more is ignored**
([#6854](https://github.com/modular/modular/issues/6854), filed by someone
else for the `raises` case;
[commented](https://github.com/modular/modular/issues/6854#issuecomment-7223673505)
with the conventions and error type cases). A struct method differing from a trait's default only
in its argument conventions or in raising more (`raises` for a method
that doesn't, `raises X1` for `raises X0`) is accepted without a
warning, and never called: calls through a type parameter, and direct
calls on the struct when the default doesn't raise, run the default
(when it raises, a direct call is "ambiguous"). Without a default it's
"does not implement all requirements"; two such methods in a struct are
"cannot overload on argument conventions". The raise_impl mutant was
accepted 15 times out of 200 for that reason: it now changes only
implementations of methods without a default, as `sig` does.

**Found: a reference in a `finally`**
([#7818](https://github.com/modular/modular/issues/7818)). In the `finally`
of a `try` whose body can raise, a reference to a value (a `ref` result
taken from a temporary or a local, or `print`'s arguments) is "use of
uninitialized value" in two situations, on 1117, 1125 and 1126: inside
the `finally` of another `try` nested in it (whose body can raise), and
in the live branch of a ternary with a constant condition. The
workaround: no `finally` clause inside a `finally`, and no ternary with
a constant condition in one (it's drawn as one of its values instead;
DECL_FUZZ_NO_NESTED_FINALLY_WORKAROUND=1 lifts both).

**Found: errors leaving a `try` with a `finally` lose their type**
([#7819](https://github.com/modular/modular/issues/7819)). When a
handler raises and the `finally` can raise two types, Mojo unifies the
error types leaving the `try`: "cannot find a unified error type", or
with Writable types an Error, which the outer `try`'s typed handlers
then don't catch ("unhandled error types in try body: 'Error'"). And in
a `try` with only a `finally` and a body that can't raise, a typed error
raised in the `finally` is an Error ("cannot implicitly convert 'Error'
value to 'X0'"); FM never makes such a `try`. The workaround: a
`finally` raises one error type, drawn when it's begun among those its
context lets out (`Ctx.fin_type`;
DECL_FUZZ_NO_FINALLY_UNIFY_WORKAROUND=1 lifts it), and no raise_ctx or
raise_type mutants in one (a wrongly typed raise in a `finally` is also
reported at the `try`, not at the `raise`).

**Found: a `return` in a `deinit self` method's `try` leaves self
uninitialized in the `finally`**
([#7820](https://github.com/modular/modular/issues/7820)): "use of uninitialized
value 'self'" at a use of a field there, on 1117, 1125 and 1126; with a
`var` parameter instead, it's accepted. The workaround: no `finally` in
`deinit self` methods (DECL_FUZZ_NO_DEINIT_FINALLY_WORKAROUND=1 allows
it).

**Found: #7812 reaches the `finally`**
([comment](https://github.com/modular/modular/issues/7812#issuecomment-7218657873)). With an unreachable handler (the
unreachable near miss, whose body is `pass`), a `finally` clause of the
same `try` can't use local variables either: "use of uninitialized
value". The workaround: no `finally` on a `try` with the near miss's
handler (lifted with DECL_FUZZ_NO_UNREACHABLE_WORKAROUND=1).

Generator bugs found on the way: the try_move near miss's reinitializing
value could call a raising function, so that the `finally` could see
the variable moved (Mojo was right: it's now drawn with no raising
calls); a bare handler's binding was typed Error even when one error
type was left, so that a re-raise of it was taken for an Error (an outer
bare handler then unreachable, with #7812's symptom); assign_read used
a typed handler's binding, which it owns (2 accepted mutants; it and
mut_read now leave bindings out); and the first version of the
one-type `finally` returned from `raise_if` after raising `Ctx.depth`,
so that an entry point's top-level block took itself for a nested one
and dropped its locals (DIFF_EXPECTED: the result read another
variable's slot; and "use of unknown declaration" for `ref` bindings).
Found with an evaluator trace of a replayed case (a fake oracle failing
only on the program's text gave the reproduce blob).

**Validation.** With the final generator on nightly 1.3.0.dev2026112605
everything was OK: 800 stage 2 programs, 600 near misses and 400
mutants of all kinds, 300 deinit_drop, deinit_move and try_move near
misses, and 300 mutants of the exception kinds (seeds 111-115). Before
the last two fixes, a round of 2,800 programs of the same mix (seeds
81-86) was all OK; one of 2,300 (seeds 91-96) had 6 near misses failing
from the rename-`U=` interplay below, and 1,000 more (seeds 101-103) the
one `deinit self` case. A keyword call `x.m[U=S1, k=3]` on a struct
whose implementation renamed U (the rename near miss) is "unexpected
keyword parameter 'U'": a concrete receiver's call uses the
implementation's names, so the rename near miss makes no `U=` calls.


## Patterns: `match`, `case` clauses, `guard`, tuple bindings

The 2026112705 nightly has `match` with literal, `|`, `== e`, name,
`var`/`ref` name, struct, tuple, enum-case and list patterns and `if`
guards; `if case`; `if`, `comptime if` and `guard` with
semicolon-separated clauses mixing Boolean conditions and `case
<pattern> = <subject>`, each seeing the bindings of those before it;
`guard ... else:`, whose `else` must not fall through and whose bindings
stay in scope after it; and `var` bindings that move out of a temporary
tuple (or enum).

Probes on 2026112705:
- **Struct patterns** name fields (`S1(f0=x, f2=_)`, any subset, not
  positionally: "struct patterns do not support positional or unpacked
  arguments"); the head is any spelling of the type, `Self`, `B[T]`,
  `V[(n + 1)]`, `Self.E0`, but a generic struct needs its argument (`B(...)`
  is "'B[_]' is not concrete"). A field's `== e` is written `f= == e`
  (`f=== e` doesn't parse); `as` isn't allowed in a field.
- **Bindings to a variable's fields are references.** After `case
  P(x=x, y=_)` on a variable v, `v.x = 100` then `x` reads 100; after
  `v` is reassigned whole, the new value; after `var w = v^`, `x` is "use
  of uninitialized value 'v'". They're immutable: assigning one is
  "expression must be mutable in assignment", passing it `mut` "must be
  mutable", `x^` "expression does not designate a value with an origin".
  A `var` binding is a copy, so its type must be ImplicitlyCopyable
  ("cannot be implicitly copied", also out of a temporary struct, #7659);
  out of a temporary tuple it moves (`case (var a, var b) = (R(1),
  R(2))` with R only Movable). Out of scope (an `if case`'s `else`, after
  it) a binding is "use of unknown declaration".
- **Errors:** a field the struct doesn't have, "'z' is not a field of
  'P'"; another struct type, "cannot match value of type 'P' against
  pattern type 'C'"; a literal for a struct field, "'C' does not
  implement the '__eq__' method"; a `guard` whose `else` falls through,
  "guard 'else' block must not fall through" (not checked when the
  `else` is dead: its patterns always match).
- `match`, `guard`, the clauses and tuple bindings work at compile time
  (`comptime k = f(...)`) as at run time.

In FM: S_MATCH (with S_CASE cases), S_IFC (`if` with clauses), S_GUARD
and S_DESTR (`var (bA, bB) = (e1, e2)`), with a clause set (CL_BOOL
comparisons and CL_CASE patterns, `Program.clauses` and `csets`) and
patterns as trees (`PatNode`, PK_*):
- **Subjects:** a live variable of a struct type with fields (the
  pattern's names then bind its fields), a temporary struct (a place is
  copied, `v.copy()`), a tuple of two or three temporaries (owned, so
  moves happen here: only in the first clause, which always runs), or
  for `match` an Int (`Int(v)` for a place).
- **Patterns:** a struct pattern names a random nonempty subset of the
  fields; a field's pattern is `_`, a name, `var` name (ImplicitlyCopyable
  fields), a literal, `l1 | l2` or `== e` (Int fields), or a struct
  pattern one level down (on a variable subject without names: they
  would be deeper places). A tuple's elements are `var` names (all of
  them, see below), or `_`, names and tests.
- **Bindings** of a variable's fields go with the `ref` bindings: a name
  is another spelling of the place `v.fK`, used where it would be read
  (`spell`), never written, borrowed `mut`, or bound by a `ref` (the
  write spellings skip read-only bindings, `Ctx.ref_ro`). That gives
  Mojo's reference semantics for free: the evaluator reads the place.
  The other bindings are locals: read ones (a name on a temporary,
  holding the value) or owned ones (`var`). The evaluator matches
  values (`match_pat`, `run_clauses`) and pushes the locals in the order
  the generator did.
- **Statements:** a `match` has one to three cases (a third guarded) and
  perhaps a last `case _:`, and stops after a case that matches
  everything (no unreachable cases); an `if` has one to three clauses
  (at least one `case`) and perhaps an `else`; a `guard` (where the
  body can exit) has an `else` that returns, or in a loop breaks or
  continues, drawn without the bindings, which come back after it.

| Kind | What |
|---|---|
| pat_field | a struct pattern names a field `z` its struct doesn't have |
| pat_type | a struct pattern for another struct type than the subject's |
| pat_scope | `_use(bN)` of a binding in the `else` of the `if` or `guard` that binds it |
| guard_fall | a `guard`'s `else` falls through (not a dead one) |
| pat_var | `var` binding of a variable's field that isn't ImplicitlyCopyable |

The existing read-variable mutants reach the bindings too: assign_read
assigns a read local, move_read and ref_move move one or a read-only
binding.

**Found: a negative literal in two cases makes a `match` exhaustive**
(filed as [#7828](https://github.com/modular/modular/issues/7828)). `match a:` with `case -1:` twice (or `(-1000003)`, not
adjacent either) is taken to cover every value: the code after the
`match` is compiled as a trap (SIGILL, at -O0 and -O3; at compile time
"failed to fold operation hlcf.unreachable"), later cases don't run,
and a missing `return` after it isn't diagnosed. A positive literal or
0 twice, two different negative ones, `-1 | -1`, or a struct field's
`-1` twice work. Found as a BUILD_FAIL of the compile-time twin, then a
SIGILL at run time, reduced with the statement reducer and by hand. The
workaround: no literal in two cases of an Int's `match`
(`fresh_literals`; DECL_FUZZ_NO_DUP_CASE_WORKAROUND=1 lifts it).

**Found: #7767 without a `ref`** ([comment](https://github.com/modular/modular/issues/7767#issuecomment-7229729195)). A `var` binding in a
temporary tuple beside an element pattern that can fail (`case (var z,
3) = (a + 1, a)`, also `(3, var z)`, `(var z, == a)`, `(var z, (3,
_))`) is "use of uninitialized value '(tuple element)'" in `if case`,
`match` and `guard`; so is `ref r = z` after `(var z, w)` or `(var z,
_)`, in `if case` and `match`, or after `(var z, var w)` once w is
moved; and two of them passed `mut` to one call, `g(z, w)`, are
"aliasing values passed mutably" (the pieces share the tuple's origin).
And **in a `guard`, a tuple clause after the
first copies its elements** ([comment](https://github.com/modular/modular/issues/7659#issuecomment-7229728751) on #7659): `guard a > 0;
case (var z, var w) = (R(1), R(2)) else:` with R only Movable is
"cannot be implicitly copied" (first, or in an `if`, it moves). The
workarounds: a temporary tuple with a `var` element has only `var`
elements, which no `ref` binds, none is passed `mut`, and none is
moved (a move of one could make another "uninitialized", with no `ref`
in sight) (`Ctx.from_tuple`; DECL_FUZZ_NO_TUPLE_VAR_WORKAROUND=1 lifts these), and
none after a `guard`'s first clause
(DECL_FUZZ_NO_GUARD_VAR_WORKAROUND=1).

**Found: #7813 through an unreachable case** ([comment](https://github.com/modular/modular/issues/7813#issuecomment-7229730079)). A
`raise` in a case that can't run (after one matching everything, or a
repeated literal) in a `try` is "'hlcf.unreachable' op attribute
'fallthroughError' failed to satisfy constraint" (and generated
programs with one segfaulted at the `try`, as in #7813). Mojo also
took the `else` of an `if` or `guard` whose patterns always match for
dead, ignoring Boolean clauses (it warned "unreachable code after match
that always completes" for `guard a > 0; case P(x=x, y=_) = ... else:`,
whose `else` does run when `a <= 0`: filed as [#7829](https://github.com/modular/modular/issues/7829),
fixed in 1.3.0.dev2026113005), so a raising call there made the
enclosing `try`'s handler for it unreachable (#7812). The workaround: no
unreachable cases, and an `else` Mojo takes for dead (every clause an
irrefutable pattern) is drawn as a constant `if`'s dead branch, without
raise points or mutants (`dead_else`). Constant subjects and comparisons (`match
100:`, `if c; S2.K2 == (-3); ...`, a case's `if 1 < 2`) fold the same way
(`const_clauses`): their branches are drawn as dead ones, and a `guard`
with one isn't drawn (a false one would leave the rest of its block
dead).

**A generator bug that looked like an accepted invalid program.** A
try_move mutant (`else: var v = p0^`, then `p0` used after the `try`)
was accepted when the `try` body ended in a `guard case (...) = (...);
7 < (-3) else: return ...`. The constant clause is false, so the
`guard` always returns, the `try`'s `else` never runs, and the program
is valid: Mojo folds the constant, as it does `if` (`guard 7 < (-3)
else:` alone gives the same result, `guard a < 9 else:` the expected
"use of uninitialized value 'p0'"). Constant clauses (`const_clauses`,
above) now keep such a `guard` out. A stopgap that kept every `guard`
with a dead `else` out of `try` bodies is gone: 600 try_move mutants,
400 mutants of all kinds and 300 stage 2 programs were OK without it
(seeds 2901-2903).

**Found: #7818 in a `comptime if`** ([comment](https://github.com/modular/modular/issues/7818#issuecomment-7229730998)): a reference in a
branch of a `comptime if` in a `finally` is "use of uninitialized
value"; the nested-finally workaround now draws no `comptime if` in a
`finally`. And **#7811 in a pattern** ([comment](https://github.com/modular/modular/issues/7811#issuecomment-7229729567)): in a body with
`where conforms_to(T, Tr1)`, a value of type `B[T(Tr0 & Tr1)]` (from a
method of T returning `B[Self]`) doesn't match `case B[T](...)`: "cannot
match value of type"; under the where workaround, patterns skip types
that mention a type parameter.

Generator bugs on the way: a case's clause set was looked up after its
body was drawn (a nested pattern statement had added others); `f=== e`;
the guard_fall mutant in a dead `else` (47 accepted); pat_var on a
temporary struct, which #7659 would make a move; and an `if`'s clauses
drawn one block deeper than the `if`, so that a move in a clause looked
like one in a block that a later loop's assignment reinitialized
(BUILD_FAIL "use of uninitialized value", and the move_copy near miss's
evaluator reading a moved variable); a move in an `== e` pattern or a
case's guard, which runs only if what comes before matched (an Int's
`v^`, which Mojo ignores, left the evaluator's v moved); the type
mutant in a tuple's elements, whose types are free (4 accepted); and
an implicit_copy mutant's place as a subject, which the subject's
`.copy()` made valid (1 accepted); and a constant subject (`match
100:`), which Mojo folds, so that a ret_uninit mutant in its dead case
was accepted: a constant subject's branches are now drawn like a
constant `if`'s (`const_clauses`). Two older ones the rounds showed: a
raise point that leaves the function while a `mut` argument is moved
(`mut_moved`; Mojo says "use of uninitialized value" at the raise, as at
a `return`), and the harness's `Res` ledger at 0x7E5500000000, where
mmap can place a malloc arena under ASLR: the MAP_FIXED_NOREPLACE
mapping then failed, unchecked, and the counts corrupted the heap (an
UNBALANCED with a pointer for a count, then a glibc assertion, at -O3,
once in 600 programs). It's now at 0x100000000000, and checked. (That
address was tcmalloc's normal range: its region took the page in about
one run in 10,000, LEDGER_MAP_FAILED; it moved to 0x180000000000, see
**Destruction** above.) And
the reinitializations at the end of a nested block could move a
variable the loop over them had passed (`v0 = p0^`), which the next case
of a `match` then reassigned, so that it looked live after the `match`
on every path: they now never move (as in loops before). And an older one the round showed:
the assoc mutant rebinding an associated type that a nested `Self.E0.E1`
or an implementation's signature (`B2[Self.E1]`, written with the
binding) uses, which Mojo reports there first (WRONG_LINE, 1 in 40 assoc
mutants on some seeds, on 2026112605 too); it now rebinds only unused
ones.

Conditional types and mixed packs, probed here too, are generated in
the next section.

In 1,000 stage 2 programs (seed 7911), 485 execute a pattern statement
(11,538 times), 466 have a pattern match (10,438 times), and 273 run a
`guard`'s `else` (3,821 times).

**Validation**, on nightly 1.3.0.dev2026112705. With the final
generator, everything was OK: 600 stage 2 programs, 600 near misses,
1,400 mutants of all kinds and 300 of the pattern kinds (seeds
2851-2863). The rounds before it (about 9,000 programs, seeds
2701-2842) found the bugs and generator bugs above. Two generated
programs (of 600) overflowed the compiler's stack with no location (a
recursion in MLIR's `CyclicAttrTypeReplacer`). Reduced, it is #7814 with
another trigger: `comptime E2 = B1[Self]` in a `B1` with a field of type
`Self.T.E2.E2` ([comment](https://github.com/modular/modular/issues/7814#issuecomment-7229730460)). The #7814 workaround now also keeps a
struct out of its own bindings twice (`B1[Self]`) when one of its fields
has a nested associated type. With it, 600 stage 2 programs, 300
near misses and 300 mutants (seeds 2881-2883) were OK but for one
`-O3` build crash in `mlir::Operation::fold`, seen in five of its first ten
builds, while the machine was loaded (load average 47 on 16 CPUs), and
in none of the 40 after, even under CPU load: not reduced or filed. A baseline of 900 programs with
the generator before this step was all OK on 2026112705.


## Conditional types and variadic packs

The 2026112705 nightly refines a conditional type `A if c else B` to
the selected arm inside `comptime if c:`, in its `else`, and after
`comptime assert c`, and converts a value of the selected arm to it. A
call to a function over a pack (`*args: *Ts`) can mix arguments and
unpacked packs (`show("[", *args, "]")`, `show(*args, *args)`).

Probes on 2026112705, with `p1: V[m] if m > 2 else W`:
- **Calls** with a value pick the arm (`g(V[3](1), V[3](5))`, `g(V[1](1),
  W(2))`); the other arm is "cannot be converted from 'W' to 'V[3]'".
  A function over m passes its own `p1` on to one over n, also shifted:
  `p1: V[m + 1] if m + 1 > 2 else W` to `g(V[m + 1](...), p1)`. The
  conditions are compared in the canonical form of `where`'s
  propositions: `m >= 3`, `2 < m` and `(m + 2) + (-2) > (1 + 1)` are `m >
  2`, but `m >= 2` isn't `m + 1 > 2` ("cannot be converted from 'V[(m +
  Int(1))] if (m >= Int(2)) else W' to 'V[(m + Int(1))] if ((m + Int(1))
  > Int(2)) else W'").
- **Refinement:** in `comptime if m > 2:` (or `2 < m`, `m >= 3`, a
  conjunct `m > 2 and m < 9`, a nested `comptime if`), with `where m >
  2` or after `comptime assert m > 2`, `p1` is a `V[m]`: `p1.x`, `var t:
  V[m] = p1`, `g(p0, p0)` for the conditional parameter; in the `else`,
  a W. Elsewhere it's neither: `p1.x` is "'V[m] if (m > Int(2)) else W'
  value has no attribute 'x'", `q = p1` with q a `V[m]` "cannot
  implicitly convert", `g(p0, p0)` "cannot be converted from 'V[m]'".
  Code after `comptime if m > 2: return ...` isn't refined to W.
- **Values** of a conditional type copy (`.copy()`, implicitly when both
  arms are ImplicitlyCopyable), move (`p1^`), go `mut` (assigned an arm
  in a refined branch), take Int as an arm, and are written in
  parentheses. Unrefined, they work through a trait both arms conform
  to (`id(p1).get()`, `p1.get()`).
- **Packs:** `total(A(1), *args, B(2))`, `total(*args, *args)` and
  `count(*args, A(0), *args)` work, with an empty pack too, and so do
  `mut` packs, except one unpacked twice into a `mut` pack argument
  ("aliasing values passed mutably", as documented).

In FM:
- **A conditional type** is a type kind COND, `(A if n + c >= k else
  B)` (or `<=`), with its parts in `Program.conds`: the proposition is a
  Prop (as for `where`), A is `V[n + d]` (d in -1 to 1) and B a concrete
  type. Substituting a value for n gives the arm it selects;
  substituting `m + d` shifts the proposition. A third of the functions
  with a value parameter (2/3 for the cond kinds) take one more
  parameter of a conditional type, its proposition drawn as for a
  `where` (half the time one another function on V needs). It
  conforms to no trait, has no fields or methods, and is as capable as
  its weaker arm.
- **Refinement** (`refine`): a body knows propositions (`vfacts`, its
  `where`, asserts and the `comptime if`s it's in) and their negations
  (`vnot`, the `else`s); a conditional type whose proposition (or
  negation) it knows is that arm. A wanted type is refined, and so are
  the variables of the context, at the start of a body and of each
  `comptime if` branch (`refine_ctx`, undone after). Two thirds of a
  function's `comptime if`s (when it has a conditional-type variable)
  are on that type's proposition, written in any of the four forms.
  Elsewhere, only a variable of the same conditional type (or a
  ternary of them) makes one, so a call that needs one may get stuck
  and another rule is drawn.
- **Packs:** 3/4 of the programs have one or two pack functions
  (`PackDecl`), `def pk0[*Ts: TrN](*args: *Ts) -> Int`: one combines
  `t = t * 7 + args[i].mK(...)` over the pack in a `comptime for` (mK
  a method of TrN or a parent called on a read receiver, returning Int,
  raising nothing, with arguments of concrete types drawn once; when
  there's none, `t * 7 + 1`), another forwards its pack to an earlier
  one, `return pk0(S1(...), *args, *args)`, with a bound refining that
  one's. Calls (rule R_PACK, for Int positions) pass zero to three
  values of types in the pool that conform to the bound, type
  parameters too; the evaluator folds the method over the values
  (`pack_eval`).

| Kind | What | Mojo's error |
|---|---|---|
| cond_arm | a call's argument for a conditional-type parameter of the arm the value (or what the caller knows) doesn't pick | cannot be converted |
| cond_use | a variable of an undecided conditional type passed for a parameter (not of a type parameter's type, which Mojo would infer as the conditional type), or returned, where an arm's type is expected | cannot be converted, cannot implicitly convert |
| near cond_refine | a refined variable used as its arm under a `comptime if` written in another form than the type's condition, or with a `where` or assert equal to it | refined |
| pack_bound | a pack call with an argument whose type doesn't conform to the pack's bound | does not conform to trait |

cond_use first went into any position wanting an arm's type, and was
accepted at `_ = p2`, in a tuple subject `case (var b1, var b2) = (...,
p1.copy())` and reported late at `var v2 = p3` (WRONG_LINE): there the
type is inferred, not checked.

**Found: in a constant ternary's dead branch, a conditional type is
refined to its first arm** (commented on
[#7770](https://github.com/modular/modular/issues/7770)). With `p: V[n]
if n > 2 else W`, `var q = p if 3 > 2 else p` is "value of type 'V[n] if
(n > Int(2)) else W' is not compatible with value of type 'V[n]'": the
dead branch is checked assuming `not True`, which proves `n > 2`, so
there `p` is a `V[n]`, while the live one is unrefined. In that branch
`p.x` compiles and `p.y` is "'V[n]' value has no attribute 'y'", and the
`else` of `comptime if 3 > 2:` rejects `var q: W = p`. It overrides a refinement too: in the `else` of `comptime if n > 2:`, where `p` is a W, `1 if 3 > 2 else p.y` is "'V[n]' value has no attribute 'y'". A runtime
condition (`p if c else p`) compiles. On 2026112605 too. The workaround
(`assume_dead`): no values or positions of a conditional type in a
constant ternary's branches (`Ctx.const_tern`;
DECL_FUZZ_NO_COND_DEAD_WORKAROUND=1 lifts it), and no `comptime if`
branch the body knows to be dead (on a proposition it knows true, or in
the `else` of one on it), where both arms would be provable.

**Found: an owned value of a conditional type that a body reads as its
arm is never destroyed**
([#7830](https://github.com/modular/modular/issues/7830)). In 4 of 300
cond_refine near misses the runtime check reported two `Res` values
live after a call (UNBALANCED). Reduced (by statements, then by hand):
with `def g[n: Int](var p: V[n] if n > 0 else R) -> Int`, a body that
reads `p.x` under `comptime if n > 0:` (or after `comptime assert n >
0`) never destroys `p` in that instantiation; one that doesn't read it,
or reads it in the other branch only, does, as does one that moves it
out there (`var t = p^`). A local of the type (`var q = p^`) leaks the
same way; a read parameter doesn't (its caller destroys the value).
`-O0` and `-O3` alike, 2026112605 too. The workaround, until the fix
reached 1.3.0.dev2026113005: parameters of a conditional type were never
`var` (no local has one: locals' types come from the pool).
The first reduction, with a predicate that only looked for
"UNBALANCED", deleted the check's condition; the second kept the prelude
and the count of `_born()`/`_died()` calls fixed.

A generator bug from before: a type mutant inside a `match`'s Int
subject (a ternary branch made a Res) is reported at a `case` (Mojo
infers the subject's type), WRONG_LINE in 6 of 600 mutants; subjects now
have no type mutants.

In 1,000 stage 2 programs (seed 7911), 81 declare a function with a
conditional-type parameter, and 10 call one while running (212 calls;
calls of functions over a value are rare at run time, 95 programs);
713 declare a pack function, 260 a forwarding one, and 694 call one
(10,427 calls).

**Validation**, on nightly 1.3.0.dev2026112705, with the final
generator: everything OK, 600 stage 2 programs, 600 near misses and 600
mutants of all kinds, 300 cond_arm, 238 cond_use and 300 pack_bound
mutants and 216 cond_refine near misses (seeds 3501-3507; kinds with
fewer than 300 lacked a chance in the others). With the dead-branch
workaround lifted, 14 of 269 cond_refine near misses failed to build
(seed 3511: "'V2[...]' value has no attribute 'f0_ref'", "no matching
function in initialization", an aliasing error), as above. The rounds
before (about 6,000 programs, seeds 3001-3404) found the bugs and
generator bugs above; the packs alone found nothing (2,100 programs,
seeds 3301-3304).


## More constraints: struct `where`, `where` on `k`, type equalities

Probes on 2026112705:
- **`where` on a method's own value parameter** works as on a
  function's: `s.m(V[0](3))` for `def m[k: Int](self, p: V[k]) -> Int
  where k > 0` is "violated constraint"; with a symbolic k, the caller
  needs evidence (its `where`, an assert or a `comptime if`). Trait
  methods can't have one ("'where' clauses on trait methods are not
  supported"), and an implementation can't add one the trait lacks
  ("lacking evidence" at the trait's declaration). A `where` can relate
  k to `Self.n` (`where k > Self.n`).
- **A struct's own `where`** (`struct W[n: Int] where n > 0`) is checked
  on every `W[x]`: `W[0](3)` and `var y: W[0]` are "violated
  constraint", and a signature mentioning `W[n]`, `W[n - 1]` or `B[W[n]]`
  needs evidence for each ("invalid bindings in signature: lacking
  evidence"), from the function's `where` only (a body's assert or
  `comptime if` gives evidence for the types in the body, not the
  signature). Inside W, `n > 0` is known for `Self.n` but not for
  `Self.n + 1` (`-> W2[Self.n + 1]` needs `where Self.n + 1 > 0`). A
  conditional type's condition is evidence for its first arm (`p: W[n] if
  n > 0 else B` is valid), but `n > 2` isn't for `W[n + 1]`. A trait
  method can't take a `W[k]` at all, having no `where`.
- **Type equality**, `where T.E0 == C` (or `C == T.E0`, the same
  proposition), is a gate, not a refinement: in the body `T.E0` stays
  `T.E0` ("'T.E0' value has no attribute 'c'", "cannot implicitly
  convert 'T.E0' value to 'C'"), and `where T == S` doesn't make a T an
  S. A call with a struct for T compares its binding, normalized through
  generic bindings (`B[T].E0 = Self.T.E0` gives T's, and `B[T].E0 = C`
  is C even for a symbolic T): "violated constraint ... expected
  'Bool(identical(T.E0, C))'". A symbolic T needs the identical
  proposition known: from a `where`, a `comptime assert` or a `comptime
  if`; `T == S` doesn't give `T.E0 == C`, and nothing is deduced.

In FM:
- **A quarter of the valued structs** (3/4 for the swhere kinds) get a
  `where` of their own, a Prop true of each value they're used with
  (`StructDecl.swhere`). A type `V[x]` is valid (`type_ok`) if x is a
  value meeting it or the known propositions (keys) include it, with x
  for n. A function over a constrained V draws the offsets d it may use
  (`draw_dset`: 0, and each of 1 and -1 half the time), its pool keeps
  only `V[n + d]` for those, and its `where` gets the struct's
  proposition shifted by each (`n + 1 + 1 <= 3` for `V[n + 1]`, with
  `where n + 1 <= 3`). V's bodies know the proposition for Self.n
  (`body_keys`); an own method of V that uses `V[Self.n + d]` (d != 0)
  gets it in its `where`. Trait methods don't take a constrained V's
  `V[k]`, and a conditional type's first arm is `V[n]` unless the
  `where` gives `V[n + d]`.
- **A third of a struct's own methods with a value parameter k** (2/3
  for the vwhere kinds) get a proposition on k too (`kwhere`), and, for
  a constrained V, the struct's for each `V[k + d]`. Calls choose k
  among the values meeting it (`own_choices`, `kw_holds`), as for a
  function's `where`; the vwhere mutant and near miss cover them too.
- **A quarter of the type parameters** whose bound implies an
  associated type (all of them for the teq kinds) get `where T.E<x> ==
  A` (`FnDecl.teq_*`), A the binding of a concrete type that conforms
  (or half the time one another function's equality has, so that it can
  call that one with T), written either way round. `teq_holds` checks a
  call's type argument: its binding (`assoc`) must be A, or, if it's
  symbolic (`U.E0`), the caller must know the equality (`tfacts`, from
  its own `where`).

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| swhere | a function's (or own method's) `where` leaves out a proposition a type written in its signature needs (`p: V[n + 1]` without `n + 1 > 0`) | invalid bindings in signature: lacking evidence |
| near swhere | a parameter `V[n + d]` (d != 0) with the shifted proposition in the `where` | evidence |
| teq | a call whose type argument's binding isn't A, or a type parameter without the equality known | violated constraint, lacking evidence |
| near teq | a call whose evidence is the caller's equality written the other way round (`S0 == T.E0` for `T.E0 == S0`) | the same proposition |

## Extensions: `__extension`

Probes on 2026112705: `__extension S(Tr0):` makes S conform to Tr0 with
the methods it defines (a generic or valued struct's too, using `Self.T`
and `Self.n`); a bare `__extension S:` adds methods; static methods,
`raises`, generic methods and `deinit self` work there, and calls of
them fold at compile time. What doesn't:
- `Int` can't be extended: "can't find a struct named 'Int'" (it's an
  alias of `SIMD` now; #5607's reporter extended it in 2025).
- A conformance in an extension doesn't get the trait's defaults, nor
  can the extension give a `comptime` member (a constant or an
  associated type binding, with or without a default): "'S' does not
  implement all requirements for 'Td' ... required function 'get' is not
  implemented", or "required member 'K' is not specified". Known:
  [#5607](https://github.com/modular/modular/issues/5607) (open since
  2025-11; extensions are deprioritized, a maintainer wrote).
- `where` in an extension's conformance list: "only supported on
  structs".
- Errors in a conformance an extension gives (a missing method, another
  signature) are reported at the struct, not the extension.
- Two definitions of a method, in the struct and an extension, make
  calls ambiguous.

In FM, half the structs move each of their declared conformances to an
eligible trait (no trait it implies has a constant or an associated
type) into an `__extension` block 3/4 of the time (`StructDecl.ext`);
the implementations of the methods only those traits give go in the
block (`ext_block`), and the struct overrides every default of such a
trait (`plan_impls`). A quarter of the structs put their own methods in
a bare `__extension` block (`own_ext`). Nothing else changes, so the
existing kinds cover them; the header of each block is marked when the
struct is, since a conformance error is reported at the struct.

**Found: an extension of a struct with a `where` doesn't know it**
([#7832](https://github.com/modular/modular/issues/7832)). In 11 of the first 300 stage 2 programs (seed 8401, three
programs) and 8 of 300 near misses (one), a method in `__extension V0:`
failed with "lacking
evidence" for V0's own `where`: calling one of V0's methods on `self`,
`Self(...)` and `V0[Self.n]` in a signature all need it, while V0's own
bodies know it. Repeating the proposition on the method works around
it. The generator's workaround: no extensions of a constrained struct
(DECL_FUZZ_NO_EXT_WHERE_WORKAROUND=1 lifts it).

**Found: `conforms_to` ignores a conformance an extension gives**
([#7833](https://github.com/modular/modular/issues/7833)). Four kwarg near misses (seed 8603, one program) failed with
"violated constraint ... expected 'conforms_to(T, Tr1)'" for a call
whose T was S0, which conforms to Tr1 through `__extension S0(Tr1):`.
S0 meets a bound `T: Tr1`, and inside a generic function
`conforms_to(T, Tr1)` is True for it, but `conforms_to(S0, Tr1)` is
False, a `where conforms_to(T, Tr1)` rejects it, and so does a
conditional conformance on that condition (`B[S0]` doesn't get `Tr1
where conforms_to(T, Tr1)`). The workaround (`cond_conforms`): the
generator checks a `where` or a conditional conformance's condition
without a struct's extensions (DECL_FUZZ_NO_EXT_CONFORMS_WORKAROUND=1
lifts it).

## Keyword and default arguments

Probes on 2026112705, with `def f(a: Int, b: Int = 3, c: Int = 4)`:
- `f(1)`, `f(1, c=5)`, `f(c=5, a=1)` and `f(1, c=6, b=7)` work; `f(1,
  a=2)` and `f(1, d=2)` are "unexpected keyword argument", `f(b=2)`
  "missing required argument: 'a'", `f(1, 2, 3, 4)` "unexpected
  argument", and `f(a=1, 2)` "positional argument must not follow a
  keyword argument" (a syntax error). After `*,` parameters are
  keyword-only (`g(1, 2)` for `g(a, *, b)` is "missing required argument:
  'b'"); before `/`, positional-only.
- **Arguments are evaluated as written**, not in the parameters' order:
  `f(c=t(1), a=t(2), b=t(3))` evaluates t(1) first. Moves happen at the
  call (`g(a=x^, b=x.y)` is valid), as for positional arguments.
- **A default is evaluated once, at compile time** ("cannot use a dynamic
  value in default argument"; a raising call is "cannot call raising
  function in default argument"): `b: Int = h(5)` runs h at compile time
  (its `print` shows during the build), and a struct default is
  materialized at each call without its constructor running, while its
  destructor does run: with `b: D = D(9)`, two calls print "init 9" once
  (at build time) and "deinit 9" twice, as `materialize[K]()` of a
  `comptime K = D(9)` does. Defaults can use a function's parameters (`x:
  Int = n * 2`), not its arguments; `mut` arguments can't have one;
  `List` defaults are fresh at each call.
- Through a trait, a method's defaults are the trait's: with `m(self, x:
  Int = 5)` in the trait and `= 6` in an implementation, a generic call
  `t.m()` passes 5 and `S(1).m()` 6; keyword names are the declaration's
  called (an implementation may rename `x` to `y`).

In FM, a third of the functions (2/3 for the kwarg kinds) give one to
three of their last parameters defaults, stopping at a `mut` one, one
whose type mentions a parameter, or one of a type a default can't be
made of (`default_expr`: an Int literal, or a constructor of a struct
that isn't counted, over defaults of its fields: a counted struct's
ledger would see the destructor at each call but the constructor only
at build time); a third of those make them keyword-only. Half the calls
leave out half the defaulted parameters; the arguments are written as a
positional prefix (up to the first left out or keyword-only parameter)
and the rest by keyword, in a quarter of the calls (half for the kwarg
kinds, and whenever a later parameter is given) at a random split, half
the time shuffled (`call_order`). The call's arguments are kept in the
order written, with each one's parameter (`Program.kw_order`); the
evaluator evaluates them in that order and the defaults of the others
(`call`).

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| kwarg | an unknown keyword (`p4=1`), a positional argument given by keyword too, a required one left out, or a keyword argument written last without its name | unexpected keyword argument, missing required argument, positional argument must not follow a keyword argument |
| near kwarg | keyword arguments out of the parameters' order, or after a left-out default | evaluated as written |

**Found: a `guard`'s later clause on a field of a temporary fails to
build at -O0** (commented on
[#7690](https://github.com/modular/modular/issues/7690)). In 5 of the
first 300 stage 2 programs (seed 8401, one program), "operand #0 does
not dominate this use" ("failed to run the pass manager") for a method
whose `guard` had a Boolean clause, then `case Self(f0=b1, f1=var b2) =
(B2[Self](...) if ... else B2[Self](...)).f1_ref()`, with b1 used after
the `guard`. Reduced: `guard c == 0; case P(a=b1) = Q(P(c, 1), P(2,
3)).y else: return -1` then `return b1`, at -O0 only; also after a
`case` clause, or followed by another clause. The first clause, a
temporary itself, a variable's field, `var b1` and register-passable
structs all build. #7690's own repro (a later clause on a temporary,
`maybe(x)`) was fixed in a later nightly and passes on 2026112705. The
workaround: such a subject is copied (`.copy()`) in a `guard`'s later
clause (DECL_FUZZ_NO_GUARD_FIELD_WORKAROUND=1 lifts it).

Generator bugs on the way: a value mutant inside a pack call's argument
(`V0[6](...)` for a `V0[4]`) was accepted, 6 of 150 value mutants: a pack
takes any type conforming to its bound, so pack arguments have no
value or type mutants now. A call leaving out every argument (`g2()`
with only defaults) was taken for one without keyword order (an empty
list), and the evaluator read its parameter from an empty frame.

In 1,000 stage 2 programs (seed 8801), 55 declare a struct with a
`where` of its own, 46 an own method with a `where` on k, and 7 a
function with a type equality (the teq kinds have them in every
function they can); 77 have an extension giving a conformance and 277 a
bare one (4,243 calls of methods in extensions, in 86 programs); 126
declare a function with defaults (66 keyword-only ones) and 108 write a
call with keywords. Few of these calls run (calls of functions over a
value are rare at run time: 6 programs call a constrained V's function,
9 a method with a `where` on k, 1 a function with a type equality), but
each call site is checked when the program builds.

**Validation**, on nightly 1.3.0.dev2026112705, with the workarounds:
everything OK. With the final generator: 600 stage 2 programs, 200
kwarg mutants and 200 kwarg near misses (seeds 8901-8903). With the
generator before the last fix (the empty keyword order, which only
crashes the evaluator): 600 stage 2 programs (one -O3 run failed to map
the ledger, LEDGER_MAP_FAILED, and passed when rerun), 600 mutants and
528 near misses of all kinds, 200 swhere, 171 teq, 200 kwarg, 200
vwhere and 200 guard_fall mutants, and 200 swhere, 100 teq and 173
kwarg near misses (seeds 8701-8711). The rounds before (about 5,000
programs, seeds 8101-8606) found the bugs and generator bugs above; the
constraints alone found nothing (1,500 programs, seeds 8101-8110).

## `Variant` and `isa`

`std.utils.Variant[*Ts]` is FJ's downcast in Mojo: a value of one of
several types, tested with `isa[T]()` and read with `v[T]`. Probes on
2026112705:
- `Variant[A, B](A(1))`, `v.isa[A]()`, `v[A]` (a reference: `v[A].a`,
  passing it, `v[A].copy()`), `v.set[B](B(5))` (on a `mut` parameter
  too), `v^.unwrap[B]()` and `v.replace[A, B](A(3))` work, with valued
  and generic alternatives (`Variant[V[3], B[A]]`), through a `ref`, in
  a ternary, in a generic function's parameter (`Variant[A, T]`). A
  Variant is ImplicitlyCopyable (or Copyable) when all its alternatives
  are; copies, `set` and destruction run the payload's copy constructor
  and destructor as they should.
- `v[B]` when v holds an A aborts at run time ("get: wrong variant
  type").
- A type that isn't an alternative (`Variant[A, B](C(1))`, `v.isa[C]()`,
  `v[C]`) is an error only when the function is instantiated: "function
  instantiation failed", at the enclosing function's `def` (the call is a
  note), and nothing in a function that's never called. The constructor
  is `@implicit` over any `T: Movable` and checks T then
  (`Self._check[T]()`), so any value converts to any Variant type until
  then: `Variant[S0, B1[S0]](...)` returned as a `Variant[B1[S0], S0]`
  compiles in an uncalled method, and fails at its `def` in a called
  one.

In FM, half the programs (all for the variant kinds) declare one or two
Variant types (VARIANT, `Program.variants`) over two or three distinct
concrete struct types, which join the type pools; a quarter of the
locals declared (half for the variant kinds) are of one. Values are made
with `Variant[A, B](e)` (rule R_VNEW, E_VNEW), tested with `if
v.isa[A]():` (S_ISA, `isa_statement`), whose body knows v holds an A
(`Ctx.isa`) and so can read `v[A]` (R_VGET, E_VGET; `.copy()` when
owned and not ImplicitlyCopyable), as can the `else` with two
alternatives; v and the `ref`s to it are read-only in both branches. `v.set[A](e)`
(S_VSET) resets a variable that isn't read-only (v isn't used in e:
`set` takes it `mut`). The evaluator keeps a Variant as a value with the
alternative and the payload, and an E_VGET of the wrong one is an
evaluator error (a generator bug).

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| variant | `v[A]` where another type than A is expected (not a Variant) | cannot be converted |
| near variant | `v[A]` in the `else` of `if v.isa[B]():` with two alternatives | v holds an A there |

The first variant mutant also wrote a Variant's alternatives in another
order (`Variant[S0, S1](S0(...))` for a `Variant[S1, S0]`): 16 of 150
were accepted and 11 reported at a `def` ("function instantiation
failed"), as the `@implicit` constructor explains. It's gone, and no
mutant changes the type of a Variant position (type) or of a payload
(type, value, variant: another alternative is valid).

In 1,000 stage 2 programs (seed 9201), 246 use a Variant, 63 test one
with `isa` and 43 `set` one; the tests run 56 times, in 27 programs.

**Validation**, on nightly 1.3.0.dev2026112705, with the final generator:
everything OK, 600 stage 2 programs, 600 mutants and 600 near misses of
all kinds, 200 variant, 200 type and 150 value mutants and 194 variant
near misses (seeds 9121-9127). The first rounds (seeds 9101-9105: 300
stage 2 programs, 150 variant mutants, 350 near misses, 200 mutants)
found only the mutant design problem above; no Mojo bug.

## Overloading and `@implicit` conversions

A struct's `@implicit` constructor from A lets a value of type A stand
where the struct is expected; functions of one name with different
parameter types are overloads, and a call picks one. Neither is FJ's
(it has no overloading), and the manual doesn't specify the resolution
rules, so FM probed them on 2026112705 and models what it found:
- Conversions apply to an argument passed read or `var` (the
  constructor reads it: a variable of A passed for a `var b: B` isn't
  moved, and stays usable), to a field-wise constructor's arguments, to
  a returned value, an assignment, and a typed `var`. Not to a `mut` or
  `ref` parameter ("l-value of type 'A' cannot be converted to
  reference"), nor to a type parameter's (T is inferred as A).
- One conversion per argument: with `@implicit` B from A and C from B,
  an A passed for a C "cannot be converted from 'A' to 'C'".
- Resolution counts the conversions each candidate needs and picks the
  one needing the fewest: an exact overload beats one that converts, and
  a generic one that takes the type exactly (`k[T: Tr](t: T)`) beats a
  concrete one that converts; of two exact ones, the concrete one wins.
  Candidates that tie are "ambiguous call to 'f', each candidate
  requires 1 implicit conversion", unless a tie break decides, none of
  which the changelog mentions:
  - among constructors, the one that isn't `@implicit` beats
    `@implicit` ones (`E(a)` with `E(q: B)` field-wise and `@implicit
    E(p0: D)`, A converting to both, calls the field-wise one; two
    `@implicit` ones, or two that aren't, tie);
  - one that doesn't raise beats one that does, even where raising is
    allowed;
  - an argument that isn't converted prefers a `var` parameter if it's
    a value (a call, `x^`, `x.copy()`) and a read one if it's a place
    (`f(var a: A, b: B)` against `f(a: A, d: D)`, with B and D from
    A: `f(A(1), A(2))` calls the first, `f(x, A(2))` the second); a
    converted argument's convention doesn't count.
- A `Variant` parameter takes any type with one conversion (its
  constructor is `@implicit` over any T, checked when the function is
  instantiated): `f(v: Variant[B, C])` and `f(d: D)` with D from A make
  `f(a)` ambiguous.
- Functions can't overload on the return type ("cannot overload on
  return type"), nor on a parameter read in one and `mut` in the other
  ("cannot overload on argument conventions"); read and `var`, or
  `var` and `mut`, can (`f(x)` calls the read or `mut` one, `f(A(1))`
  and `f(x^)` the `var` one; for an Int, `f(3)` calls the read one).
  And a `@fieldwise_init` struct can't also
  declare an initializer with the fields' signature ("has an explicitly
  declared fieldwise initializer").
- A candidate whose `mut` parameter is given a value (not a place)
  isn't viable, whatever the types.
- A raising `@implicit` constructor makes the converting call raise.

In FM, 2/3 of the programs (all for the conversion kinds, which also get
three to five structs, mostly without parameters) declare one to four
`@implicit` constructors between struct types without parameters (not
B from A when B's only field is an A). Each is a function of the program
(`FnDecl.conv`, named after its struct, ranked like a function, its body
drawn like one) written in its struct as `@implicit def __init__(out
self, p0: A):`, its returns `self = e` (`return` after an early one).
Half of them start from a type that already converts to another, or
that another converts to, so that candidates can tie and chains form.
An argument of a non-generic function or of a field-wise constructor
(not `mut`), or a returned value, of a type B may be an A then (E_CONV,
the constructor reading it: no copy, no move); `B(a)` calls the
constructor explicitly (R_CALL). In 2/3 of the programs a function
without parameters of its own is overloaded by one or two functions of
its name with other parameter types; none of them has defaults (the
first one's are dropped), so that a call's arguments are all positional
or all named alike.

`resolve` models the rules above; where tied candidates differ in a way
it doesn't model, it takes the call as resolved, so that a mutant isn't
counted on being ambiguous. A call of an overloaded function or a
constructor of a struct with `@implicit` ones is checked: if its
arguments make it pick another candidate, or tie (even where a tie
break would pick the intended one), they're drawn again without
conversions, which always resolves (the candidates' types differ, and
an exact one is the only one needing none). For a
mutant, an argument of another type than its parameter's mustn't be
taken by any candidate (STUCK if it is), and no mutant changes a type to
one that converts to the type expected (type, variant), nor the type of
a converted value. The kwarg mutant leaves overloaded functions alone
(another might take a call missing an argument). The evaluator runs a
conversion as a call of its constructor.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| conv | an A for a C, C converting from a B that converts from A but not from A; or a place of type A for a `mut` B, B converting from A | cannot be converted; l-value cannot be converted to reference |
| ambiguous | a call whose arguments' types make candidates tie for the fewest conversions, alike (no tie break applies, none has a `mut` parameter: that takes only a place) | ambiguous call |
| overload | a function's copy with the same parameter types, perhaps another return type or one parameter read instead of `mut` (or the other way round) | redefinition of function |
| near conv | a variable that isn't ImplicitlyCopyable passed by conversion for a `var` parameter (or returned), without `^` or `.copy()` | the constructor only reads it |
| near overload | a call (or constructor call) that another candidate could take too, with more conversions | the fewest conversions win |

In 1,000 stage 2 programs (seed 9341), 161 declare an `@implicit`
constructor and 160 overload a function; conversions run 668 times, in
44 programs, and calls of overloaded functions or of constructors with
`@implicit` ones 10,868 times, in 157. (Conversions need two struct
types without parameters, which only the conversion kinds ask for.)

The first rounds' mutants found what the rules above say beyond the
count of conversions: of 93 ambiguous mutants, 27 were accepted and 4
reported at a `def` ("function instantiation failed": a Variant
overload picked); they tied a raising candidate with one that doesn't,
a `var` parameter with a read one for a value or a place, or a
candidate whose `mut` parameter can't take the argument passed (a
value). And 20 of 100 overload mutants changed a parameter between read
and `var`, which Mojo accepts as an overload. The
generator had a bug of its own there too: the field-wise constructor's
candidate number collided with `resolve`'s -1 and -2 for the first two
structs.

**Validation**, on nightly 1.3.0.dev2026112705, with the final generator:
everything OK, 500 stage 2 programs, 300 mutants and 300 near misses of
all kinds, 103 ambiguous, 150 conv, 150 overload, 150 type, 150 variant
and 150 kwarg mutants, and 150 conv and 150 overload near misses (seeds
9331-9337, 9351-9355). The earlier rounds (seeds 9311-9324: 350 stage 2
programs, 743 mutants, 200 near misses) found only the generator's
problems above; no Mojo bug.

## Union origins and `mut self` accessors

A function can return a reference to one of several arguments, with
their union as its origin: the manual's `pick_one`, `def pick_one(cond:
Bool, ref a: String, ref b: String) -> ref[a, b] String`. The result
keeps both alive and is mutable only if both are. An accessor can also
take `mut self` instead of `ref self`. Probes on 2026112705 and
2026112805:
- `u(x, y, c)` with `def u[T: AnyType](ref p0: T, ref p1: T, p2: Int)
  -> ref[p0, p1] T` reads, copies (`.copy()`), passes `mut` and assigns
  (`u(x, y, 1).f1 = 9`, `u(x, y, 1) = S(7, 7)`) the place it returns,
  for struct and Int places, fields of one variable (`u(q.a, q.b, 1)`)
  included; the body can be `if`/`return` or a ternary of the two.
- Declaring one origin, `-> ref[p0] T`, and returning p1 is "cannot
  return reference with incompatible origin" at that `return`, even in a
  function never called.
- A moved argument is "use of uninitialized value 'y'", a read-only one
  makes the result immutable ("value passed to mutable argument 'a' must
  be mutable" for a `mut` parameter), and `u(x, y, 1)^` is "expression
  does not designate a value with an origin".
- 2026112705 rejects the same mutable place for two `ref` parameters,
  `u(x, x, 1)` or `ra(x, x)` with `def ra(ref a: S, ref b: S)`, as
  "aliasing values passed mutably"; 2026112805 accepts it (a plain `ref`
  parameter can't be written through), and the changelog doesn't say.
  Two `mut` parameters, or `mut` and read, still alias.
- Mojo's bug (fixed in 1.3.0.dev2026113005): a mutable union-origin
  reference passed read counts as passed mutably, so `rs(u(x, y, 1), x)` (rs reading both) is "aliasing
  values passed mutably to 'a' argument and passed immutably to 'b'",
  while `rs(one(x), x)` with a single origin compiles; so is `print(u(x,
  y, 1).f0, x.f0)` and `rs(u(x, y, 1), u(x, y, 5))`. A `ref` binding of
  the result doesn't help. When one argument is read-only the result is
  immutable and it compiles. The maintainers' explanation of #7781 (a
  ternary of places, whose origin is a union too) covers it: the check
  compares each member of the union against the whole union. Posted as
  a comment there.
- `def f1_mut(mut self) -> ref[self.f1] Int` works like a `ref self`
  accessor on a mutable variable, alongside reads of the variable in the
  same call (`h(x.f1_mut(), x.f0)`, `rs(p.s, p.s_mut())`). On a read
  parameter or a temporary it's "invalid use of mutating method on
  rvalue".

In FM, 2/3 of the programs (all for the ref_union kinds) declare one or
two such functions, `uJ`, returning p0 if p2 < k for their own k. As
with the bindings, the union is a spelling: where a place x is read (or
copied) or passed `mut`, a quarter of the time it may be written `uJ(x,
d, c)` or `uJ(d, x, c)`, d a decoy place of the same type and c a
literal that makes uJ return x. The generator and the evaluator still
see x; Mojo sees a reference to x or d, checking d's initialization,
mutability and exclusivity too. So d is live and not used before in the
statement, mutable for a `mut` argument, and touched (later arguments
don't move it or pass it `mut`); for a `mut` argument it's excluded from
the rest of the statement, and so is x. Until 1.3.0.dev2026113005 fixed
the bug above, that held whenever the result was mutable too (and x
wasn't used before in the statement), as its workaround: without it 7
of 400 stage 2 programs failed to build, as `self.m5(u0(self, v2,
(-1)), v2)` did. Only read parameters and `self`
count as read-only (`Ctx.fixed`): other variables the generator makes
read-only for a while (in a `try` body, a `comptime if`) are mutable to
Mojo. A third of the fields (2/3 for ref_mut) get a `mut self` accessor
`fK_mut()`, one more spelling of `x.fK` for a mutable x.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| ref_union | a read parameter as the decoy of a `mut` argument; a moved variable as a decoy; `uJ` declared `-> ref[p0] T` | must be mutable; use of uninitialized value; incompatible origin |
| ref_mut | `p.fK_mut()` on a read parameter | invalid use of mutating method on rvalue |
| near ref_union | `uJ(x.f0, x.f1, c)` (disjoint fields), a read-only decoy for a read, or `uJ(x, x, c)` | disjoint; an immutable union; two `ref` parameters may share a place (2026112805) |

The first ref_union mutants included `uJ(x, x, c)` for a mutable x,
rejected on 2026112705: all 81 of the 150 were accepted on 2026112805,
which is how the change above showed up. It's a near miss now. The
first ref_mut mutants called `fK_mut()` on variables a `try` body had
made read-only to the generator only (8 of 150 accepted), hence
`Ctx.fixed`.

In 1,000 stage 2 programs (seed 9451), places spelled through a union
are evaluated 5,225 times, in 208 programs, and through a `mut self`
accessor 1,737 times, in 80.

**Validation**, on nightly 1.3.0.dev2026112805, with the final generator:
everything OK, 600 stage 2 programs, 300 mutants and 300 near misses of
all kinds, 300 ref_union and 300 ref_mut mutants, 300 ref_union near
misses, 150 ambiguous, conv and overload mutants and 150 conv and
overload near misses (the last step's kinds, first validated on
2026112705), 150 of the older ref, alias and mut_read mutants and 150
ref_reinit, disjoint and read_alias near misses (seeds 9431-9448). One
of those near misses was a RUN_FAIL at -O0, `LEDGER_MAP_FAILED`: the
ledger's fixed address was taken in that process, and the program was
OK when run again. Without the workaround, 7 of 400 stage 2 programs
fail to build as above. The first rounds (seeds 9411-9417, 1,350
programs) found the two generator problems above, the bug, and the
change in 2026112805.

## References in structs: a `Pointer` holder

A struct can hold a reference as a `Pointer` field, the struct then
parametric over its origin:

```mojo
@fieldwise_init
struct H[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](ImplicitlyCopyable):
    var p: Pointer[Self.T, Self.o]


def at[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](h: H[T, o]) -> ref[o] T:
    return h.p[]
```

Probes on 2026112805:
- `var h = H(Pointer(to=x))` infers T and o; `h.p[]` and `at(h)` read
  and write x (`at(h).f0 = 5`, `at(hi) = 9` for a holder of the Int
  `x.f1`), and a copy `var h2 = h` points at x too. It all works at
  compile time as well.
- Mojo checks a use through the holder as a use of x: after `var y =
  x^`, `h.p[].f0` is "use of uninitialized value 'x'" (and fine once x is
  assigned again: it reads the new value); `g(x, h.p[])` with g's first
  parameter `mut` is "aliasing values passed mutably ... and passed
  immutably", and so is `g(at(h), x)`; a holder of a read parameter is
  immutable ("expression must be mutable in assignment").
- The holder value itself carries the origin: `gh(x, h)`, gh taking a
  `mut` S and an H, is "aliasing values passed mutably to 'a' argument
  and passed mutably to 'h' argument" (a read H can write through its
  pointer).
- A holder of a temporary, `H(Pointer(to=S(1, 2)))` or of a read Int
  argument (which a `ref` binding rejects: no memory origin), compiles;
  the temporary lives as long as the pointer is used, as with a `ref`
  binding (a destructor that prints shows it).

In FM, 2/3 of the programs declare H and `at`. Half of the `ref`
statements are holders instead: `var hN = H(Pointer(to=<place>))`, or,
when a holder of the same place is in scope, a copy of it, `var hN =
hM`. Each adds two bindings to the place, `hN.p[]` and `at(hN)`, which
`spell` uses like `rN`: with `.fK`, `.fK_ref()`, in reads, copies, `mut`
arguments and assignments. So the binding mutants (use_moved through a
binding, mut_read and assign_read through a read one, alias, ref_move)
and the ref_reinit near miss reach references embedded in values
without new kinds.

In 1,000 stage 2 programs (seed 9481), 2,791 holders are made, in 104
programs.

**Validation**, on nightly 1.3.0.dev2026112805: everything OK, 300 stage
2 programs, 300 mutants and 300 near misses of all kinds, 200 ref,
use_moved, mut_read, assign_read and alias mutants, and 200 ref_reinit,
disjoint, read_alias and reinit near misses (seeds 9471-9475), then
with the formatted generator 300 stage 2 programs, 200 mutants and 200
near misses of all kinds (seeds 9491-9493). No new bug: through holders, Mojo's initialization, mutability
and exclusivity checks matched the generator's, as through bindings.

## More patterns: `ref` names, `Optional`, `comptime match`

The reference ("Compound statements") lists the patterns Mojo has:
literals, `_`, names, `|`, `== e`, tuples, struct and initializer-list
patterns, enum cases (`.Some(x)`, `.None`) and lists
(`[first, *middle, last]`), with `as` and `var`/`ref` names; `if case`,
`while case`; and `comptime match`, whose subject is a compile-time
value. Probes on 2026112805:
- **`ref` names.** `case S(f0=ref x, f1=_) = v` (or in a `match v:`)
  binds a reference to `v.f0` that writes through (`x = 5` changes
  `v.f0`), where a plain name is read-only. On a read parameter it's
  immutable ("expression must be mutable in assignment"); after `var w
  = v^` it's "use of uninitialized value 'v'", like a `ref` binding.
- **Optional.** `match Optional[S](e):` with `case .Some(S(f0=x, f1=_)):`
  and `case .None:`, `if case .Some(s) = f(...)`, `.Some(3)`, `.Some(==
  3 | 4)`, `.Some(var r)` (moving a Movable payload out of a temporary),
  `.Some(ref s)` on a variable, all work. A case Optional doesn't have
  is "'Nope' is not a case of 'Optional[S]'"; `.Some(s)` on a struct is
  "cannot resolve inferred member without a contextual type".
- **`comptime match`** works on a function's value parameter and on
  `Self.n` (`comptime match Self.n - 1:` with `case 2:`, `case 3 | -1:`,
  `case _:`), at compile time too. The cases that aren't selected are
  still checked (a use after a move in one is reported), as `comptime
  if`'s dead branch is here. A name case binds the value (`case x:
  return x`).

In FM:
- **`ref` names:** a struct pattern on a variable may bind a field with
  `ref bK` (PK_REF), a binding that isn't read-only (`Ctx.ref_ro`), so
  the write spellings use it too.
- **Optional subjects:** a `case` clause or a `match` may take a
  temporary `Optional[T](e)`, `Optional[T](None)` (a quarter of the
  time) or a ternary of the two (E_OPT; the evaluator keeps a value
  with whether it's Some), with cases `.Some(p)` (p any pattern for T)
  and `.None` (PK_SOME, PK_NONE). A `match` has `.None` once, and after
  `.Some(<irrefutable>)` only `.None`: no unreachable cases, as for the
  other subjects; nor a literal twice inside `.Some` (#7828).
- **`comptime match n + d:`** (S_CMATCH, d in -1..1) on the function's
  value parameter or, in a body of a struct with one, on `Self.n`, with
  one to three cases of distinct literals, mostly near the values the
  struct is used with, and perhaps `case _:`. As in a `comptime if`,
  outer variables are read-only in the cases, which are drawn like a
  constant `if`'s branches (no mutants), and not where conditional types
  are (a case might decide one).

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| pat_ro | an assignment or `mut` argument through a name binding of a variable's field | expression must be mutable |
| pat_enum | `.Nope(p)` (or `.Value`, `.none`, `.some`) on an Optional; `.Some(_)` on a struct | not a case of 'Optional[...]'; cannot resolve inferred member |
| near pat_ref | a write through a `ref` name binding | it writes the subject's field |

**Found: a `var` payload in a later case of a `match` on a temporary.**
`match Optional[Int](3):` with `case .Some(100):` then `case
.Some(var b):` is "use of uninitialized value '(pattern child)'" at the
first case; `match (3, 4):` with `case (100, _):` then `case (var b,
_):` is "use of uninitialized value '(tuple element)'". A plain name, a
variable subject, a temporary struct, or `if case` / `elif case` work.
It's #7767's family (a `var` moving part of a temporary while another
pattern tests it), in a form that issue and its comments don't show
([comment](https://github.com/modular/modular/issues/7767#issuecomment-7244837645)). The workaround: no `var` payload in a
`match` on an Optional (DECL_FUZZ_NO_ENUM_VAR_WORKAROUND=1 lifts it: 6
of 300 stage 2 programs then fail to build).

**Found: #7609 more widely.** `guard case .Some(b) = Optional[T](x.copy())
else:` in `def g[T: Copyable & Deinitable](x: T) -> Int where
conforms_to(T, Writable)` crashes the compiler ("Crash parsing
statement"), even when g is never called, on 2026112705 and 2026112805.
#7609 (open, accepted) has `where conforms_to(T, Deinitable)` and a `var`
binding of an argument; here the trait is any, the binding a plain name,
the subject a temporary. `.Some(_)`, `if case`, or the trait in the bound
compile ([comment](https://github.com/modular/modular/issues/7609#issuecomment-7244838095)). It came up as 4 BUILD_CRASHes
among 150 pattern mutants, before the workaround for #7811 kept
Optional payloads off types mentioning a type parameter in bodies with
a `where` (which also avoids this).

In 1,000 stage 2 programs (seed 9561), 117 write a `ref` name, 341 an
Optional pattern and 108 a `comptime match`; Optional subjects are
matched 1,823 times, in 180 programs, and `comptime match` runs 651
times, in 24 (few functions with value parameters are called).

**Validation**, on nightly 1.3.0.dev2026112805, with the final generator:
everything OK, 400 stage 2 programs, 300 mutants and 300 near misses of
all kinds, 200 of the older pattern mutants, 150 pat_enum and 217 pat_ro
mutants, and 125 pat_ref near misses (seeds 9541-9559; those two kinds
need a write to a bound field, which few attempts reach, so proptest
gives up early). The rounds before (seeds 9511-9538) found the two
bugs above and a generator bug: a `try` around a draw in `opt_type`
caught proptest's stop, which then drew from a frozen test case.

## More conditional types and packs: results, traits, `mut` packs

Probes on 2026112805, with `V[n]` and `W` both conforming to a trait Tr
(`get`, `bump(mut self, d)`, a generic `two[U: Tr0](self, u: U)`, a
`comptime K`):
- **A conditional result type**, `def mk[n: Int](a: Int) -> (V[n] if n
  > 2 else W)`, needs each arm returned under a `comptime if` on the
  proposition (`comptime if n > 2: return V[n](a)` / `else: return
  W(a)`); `return V[n](a)` alone is "cannot implicitly convert 'V[n]'
  value to 'V[n] if (n > Int(2)) else W'". A caller with a value gets
  the arm (`mk[3](4).x`, `var t: V[5] = mk[5](2)`), also with n
  inferred, and through shifted conditions (`mk(V[m - 1](0), 5)` for a
  result `(V[m] if m >= 3 else W)`, the canonical forms again). A
  generic caller gets the conditional type: it returns it as is (`->
  (V[m] if m > 2 else W)` returning `mk[m](5)`), passes it to a
  parameter of that type, and refines it like any value (`comptime if m
  > 2: return mk[m](1).x`, or with `where m > 2`); elsewhere `q.x` is
  "value has no attribute".
- **Undecided values through a trait**: `p.get()`, `p.bump(3)` on a `mut`
  parameter, `p.two(q)`, `id(p)` for `id[T: Tr0]` (T inferred, or
  written `id[(V[n] if n > 2 else W)](p)`), `pair(p, q)` with both of
  type T, and `type_of(p).K` all work, dispatching to the arm the
  instantiation picks.
- **`mut` packs**: `def pm[*Ts: Tr](mut *args: *Ts)` may call `mut self`
  methods on `args[i]` and forward `pm(*args)`; calls take mutable
  places, two disjoint fields of one variable too (`pm(s.f0, s.f1)`);
  `pm(a, a)` and `pk(*args, *args)` into a `mut` pack are "aliasing
  values passed mutably to 'args' argument and passed mutably to 'args'
  argument", and `pm(A(1))` is "value passed to mutable argument 'args'
  must be mutable".

In FM:
- **Conditional results:** half of the functions with a value parameter
  (3/4 for cond_ret) return a conditional type, drawn as a parameter's
  is. Its body, unless it decides the proposition (a `where` or an
  assert), ends with a `comptime if` on it, in any of the four forms,
  whose branches are drawn like `comptime if`'s (outer variables
  read-only) and end returning their arm; a quarter of the time it
  first tries a value of the conditional type (a parameter of it, a
  call), falling back to the `comptime if`. The body then has no final
  `return`. A call's assignment solves for the value parameter as for
  `-> T.E0`: `unify` defers the conditional type, and a value argument
  is drawn whose result is the type wanted, an arm or (in a generic
  caller) the same conditional type. Calls of such functions are rare,
  so where one fits it's mostly the one called.
- **Through traits:** a conditional type conforms to what both arms
  conform to, so its values are receivers of those traits' methods
  (not ones whose signature has an associated type, whose binding the
  arms decide) and arguments for type parameters, as are the
  conditional results of calls in a generic caller, but not of static
  methods: `(V[n] if n > 2 else W).make0(1)` is a run-time ternary of
  types ("dynamic type values not permitted yet"). B shares a trait
  with V 3/4 of the time (mostly one with a non-generic method
  returning Int), and a valued struct with no trait gets one.
- **`mut` packs:** a third of the pack functions (3/4 for the pack_mut
  kinds) are `mut *args`; a combining one may use a `mut self` Int
  method, a forwarding one passes `*args` once to another `mut` one (or
  anything to a read one; a read one never forwards to a `mut` one).
  Calls go at a statement's root and take places as `mut` arguments do
  (`take_place`), so the mut_read and alias mutants reach them; the
  evaluator writes the elements back.

| Kind | What | Mojo's error |
|---|---|---|
| cond_ret | a branch of the result's `comptime if` returning the other arm | cannot implicitly convert |
| cond_meth | on an undecided value, a method only one arm has | value has no attribute |
| pack_mut | a `mut` pack call given an rvalue (a new value, a copy) or one place twice | must be mutable; aliasing values passed mutably |
| near pack_mut | a `mut` pack call given two disjoint fields of one variable | (accepted) |

cond_ret first returned a V where the other arm was a `Variant`, and Mojo
accepted it: Variant's constructor takes any type, checked only when
instantiated (as found with overloading). It isn't drawn there now.

**Found: a refined field read of a conditional temporary isn't
destroyed**, as in [#7830](https://github.com/modular/modular/issues/7830)
(closed on 11-28 as completed; 2026112805 still had it, 2026113005
fixes both forms). With `def
mk[n: Int](a: Int) -> (R if n > 2 else W)`, R printing in its
destructor, `comptime if m > 2: return mk[m](1).x` (or `where m > 2`, or
`var t = mk[m](7).x`) never destroys the R; `takeR(mk[m](1))`,
`mk[m](1).get()` (refined or not) and a concrete caller's `mk[3](4).x`
do. The workaround, until 1.3.0.dev2026113005: a generic caller only
took a conditional result as the conditional type, never refined to an
arm.

**Found: an implicit copy into a conditional result type refined to
an `ImplicitlyCopyable` arm needs the whole type to be
`ImplicitlyCopyable`.** In `def f[n: Int](p: Int) -> (V[n] if n > 2 else
Int)`, the `else` of `comptime if n > 2:` can't `return p` ("value of
type 'V[n] if (n > Int(2)) else Int' cannot be implicitly copied"), nor
`return q^` from a local Int, nor `return 5` ("cannot materialize comptime
value"); `return p.copy()`, `p + 0`, `Int(p)` and `(5).copy()` compile. A
`where` that decides the condition fails the same way with an
ImplicitlyCopyable struct arm, unless the other arm is ImplicitlyCopyable
too. And an ImplicitlyCopyable place passed to a `var` parameter of a
conditional type is "cannot implicitly convert 'V[n]' value to 'V[n]'".
Moves of non-copyable arms work. On 2026112705 and 2026112805
([#7835](https://github.com/modular/modular/issues/7835)). The workaround: a returned value
of an ImplicitlyCopyable arm, where the conditional result type isn't,
gets `.copy()` (DECL_FUZZ_NO_COND_COPY_WORKAROUND=1 lifts it: 11 of 300
stage 2 programs then fail to build).

In 1,000 stage 2 programs (seed 9671), 100 declare a function with a
conditional result type (129 in all) and 256 a `mut` pack function (276);
conditional results are returned 198 times, in 9 programs, and `mut`
pack calls run 963 times, in 196. Values of conditional types used
through traits are rarer, since only functions with a value parameter
have them, and few of those are called: in 402 cond_refine near misses
(which draw conditional types more), 25 programs call methods on
parameters of conditional types (51 calls) and 50 pass them to generic
functions (64), though only one program runs such a call.

**Validation**, on nightly 1.3.0.dev2026112805, with the final generator:
everything OK, 400 stage 2 programs, 300 mutants and 300 near misses of
all kinds, 150 cond_ret, 31 cond_meth and 150 pack_mut mutants, 300 of
the older conditional and pack mutants (cond_arm, cond_use, pack_bound,
alias, mut_read), 29 pack_mut and 285 cond_refine near misses (seeds
9681-9689; cond_meth and the pack_mut near miss need a rare position, so
proptest gives up early). The rounds before (seeds 9661-9669) found the
bug above, static calls on conditional types (a generator bug), and
another: a union's decoy (`uJ(d, x, c)`) was invisible to `uses_var`, so
an `if`'s plan could move it before the condition (6 WRONG_LINE
mutants).

## More of `Variant`: `unwrap`, `replace`, ternaries, fields

Probes on 2026112805, with `Variant[A, B]` over Copyable structs:
- `var x = p^.unwrap[A]()` in the body of `if p.isa[A]():` (and
  `p^.unwrap[B]()` in the `else`) consumes p: a use of p after it is "use
  of uninitialized value 'p'", also when only one branch unwraps (p is
  then perhaps moved), and so is an unwrap in a loop of a variable from
  outside it. Without the `^`, `p.unwrap[A]()` is "value of type
  'Variant[A, B]' cannot be implicitly copied" (unwrap takes `deinit
  self`; an ImplicitlyCopyable Variant is copied); on a read parameter,
  `p^` is "cannot transfer out of immutable reference"; on a `mut`
  parameter, "'p' is uninitialized at return".
- `var old = p.replace[B, A](B(9))` returns the A and leaves p holding the
  B (`p[B]` reads it); on a read parameter it's "invalid use of mutating
  method on rvalue", and through a `ref` to a variable it works. A wrong
  `Tout` aborts at run time; a type that isn't an alternative is an
  instantiation error, as for the constructor.
- `(v[A].a if v.isa[A]() else 0)` works, and so does a field of a Variant
  type (`s.f1[B].b`, `s.f1.isa[A]()`, copies of the struct).
- Equality needs every alternative Equatable (`__eq__` has `where
  Self.Ts.all_conforms_to[Equatable]()`), which FM's structs aren't, and a
  Variant conforms to none of FM's traits, so it can't be an argument
  for a type parameter: FM has neither.

In FM:
- **`unwrap`:** a third of the `isa` tests (half for the variant kinds)
  consume v where they may (`consumable`: an owned, live variable, not
  `deinit self`, not from outside the innermost loop or the `try` being
  drawn, not bound out of a tuple, with no `ref` binding to it in
  scope): the body begins with `var xN = v^.unwrap[A]()` (E_VUNWRAP over
  the move of v), and the `else`, with two alternatives, with the other
  one's; v is moved after the statement (perhaps only on some paths,
  with three alternatives, which Mojo allows while it isn't used), as a
  move statement leaves it.
- **`replace`:** otherwise, on a mutable v, the body may begin with `var
  xN = v.replace[B, A](e)` (E_VREPL; v isn't used in e), after which the
  body knows v holds a B (B any alternative, A again too).
- **Ternaries:** a quarter of the ternaries (half for the variant kinds)
  where a Variant variable can be read are `(t if v.isa[A]() else e)`
  (an E_TERN with op OP_ISA, its condition an E_ISA), drawn like the
  statement: t knows v holds an A, e (two alternatives) the other, and v
  and its `ref`s are read-only in both.
- **Fields:** a quarter of the structs (half for the variant kinds) get
  a field of a new Variant type over two earlier concrete structs, when
  it's as capable as the struct; the type joins the pools.

The evaluator moves v at an unwrap (an unwrap or a replace of another
alternative than v holds is an evaluator error) and makes a new Variant
value at a replace, as for `set`.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| unwrap | `p^.unwrap[A]()` on a read parameter, or `v.unwrap[A]()` without the `^` (v not ImplicitlyCopyable) | cannot transfer out of immutable reference; cannot be implicitly copied |
| vreplace | `p.replace[B, A](e)` on a read parameter | invalid use of mutating method on rvalue |
| near vreplace | after `v.replace[B, A](e)` in the body of `if v.isa[A]():`, `v[B]` | v holds a B there |

A use of v after an unwrap is the use_moved mutant's, which reaches it.

In 1,000 stage 2 programs (seed 9731), 131 write an `isa` ternary (293
in all), 51 a Variant field (58), 22 a `replace` and 3 an `unwrap`;
ternaries on `isa` run 444 times, in 84 programs, and the tests 407
times, in 45. The variant kinds draw them more: in 500 variant near
misses (seed 9712), unwraps run 345 times in 38 programs, replaces 828
times in 75 and `isa` ternaries 8,967 times in 300.

**Validation**, on nightly 1.3.0.dev2026112805: everything OK, 700 stage
2 programs, 300 mutants of all kinds, 148 unwrap, 96 vreplace, 150
variant and 200 type and value mutants, and 600 near misses of all
kinds, 350 variant and 64 vreplace near misses (seeds 9721-9729,
9741-9742; vreplace needs a replace in a mutable variable's test, so
proptest gives up early). The rounds before (seeds 9711-9718, all OK but
one) and seed 9723 found one generator bug and no Mojo bug: a Variant
field's type over `B0[S1]` was drawn before draw_bindings made S1 give
up the conformance B0 needs, and `well_formed` didn't look inside
Variant types.

## More of the type system: method defaults, `/`, `k` against `Self.n`, extending SIMD

Probes on 2026112805:
- **Method defaults** are the receiver's static type's. With `m0(self,
  p0: Int, p1: Int = 5)` in a trait, S0 implementing it with `p1: Int =
  6` and S1 with no default, `s.m0(1)` passes 6 on an S0, `S1(2).m0(1)` is
  "missing required argument", and a generic `t.m0(1)` passes 5 for
  both. An implementation may add a default the trait doesn't have
  (`m2(self, p0: Int = 8)`: `s.m2()` on the struct only), and a struct
  that inherits a default method gets the trait's defaults (`s.m1()`).
  Keyword arguments work on methods as on functions.
- **Positional-only parameters** (`def f(p0: Int, p1: Int, /, p2: Int =
  3)`): `f(1, p1=2)` is "missing required argument: 'p1'".
- **`where` relating two value parameters**, `def m[k: Int](self, p0:
  Int) -> Int where k > Self.n`, checks concrete calls (`V[2](0).m[5](1)`)
  and, in a generic caller, needs evidence in the canonical form: under
  `where n < 3`, `v.m[3](1)` is accepted, `v.m[n + 1](0)` is "lacking
  evidence" for `(n + 1) > n`.
- **Extending a library type**: `__extension Int(Tr1)` is "can't find a
  struct named 'Int'" (Int is `comptime Int = Scalar[DType.int]`), but
  `__extension SIMD(Tr1)` works: Ints then have the methods, are
  arguments for `T: Tr1` (`B[Int](9)`, `useB(x)`, packs), and a literal
  argument infers Int (`g(5)`, `pk(3)`), though a literal receiver
  doesn't (`(3).get()` is "'IntLiteral[3]' value has no attribute"). The
  bodies must compile for every SIMD type: `Int(self[0])`, `Self(d)`,
  `self += Self(d)` do. As for structs, an extension gets none of the
  trait's default methods (#5607) and can't define its `comptime`
  members ("required member 'K1' is not specified"), and `conforms_to(Int,
  Tr1)` is False in a `where` ("violated constraint"), as #7833 found
  for structs
  ([comment](https://github.com/modular/modular/issues/7833#issuecomment-7248145528)).

In FM:
- **Positional-only:** a quarter of the functions (half for the kwarg
  kinds) put `/` after one or more of their first required parameters
  (before any keyword-only one); calls write those positionally, and the
  kwarg mutant's new form writes one by keyword.
- **Method defaults:** a quarter of the trait and own methods (half for
  the kwarg kinds) give their last parameters defaults, as functions do
  (`dflt_suffix`); each implementation of a trait method keeps the
  trait's (half the time), draws its own for the same parameters (a
  quarter), or has none, and one of a method without them adds some a
  quarter of the time (`draw_method_defaults`, `Program.mdflt` and
  `idflt`). A call takes the defaults of its receiver's static type
  (`call_dflts`): on a struct that implements the method, the
  implementation's; otherwise (an inherited default body, a type
  parameter, an associated or conditional type) the trait's. Half the
  calls leave out half of those; the arguments after the first left out
  go by keyword (and in a quarter of the calls from an earlier one),
  half the time shuffled. The call records its defaults
  (`Program.call_dflt`), which the evaluator uses. The kwarg mutant may
  write an unknown keyword or leave out a required one; the near miss
  writes keywords out of order.
- **`k` against `Self.n`:** a third of a valued struct's own methods with
  a value parameter (2/3 for the vwhere kinds) add `where k + c >=
  Self.n + d` (or `<=`, either side first; `Program.mrel`), called only
  where the receiver's n and k are both values (`rel_holds`); the vwhere
  mutant passes a k that breaks it, or calls it where one is symbolic.
- **SIMD:** in a third of the programs, a trait that qualifies (`simd_ok`:
  no constants or associated types in it or its parents, no generic or
  `deinit self` methods, results Int or Self) and its parents get
  `__extension SIMD(TrX)` blocks, each method with the trait's signature
  (its `raises` and defaults too) and a fixed body, `return Int(self[0])
  + c` or `return Self(Int(self[0]) + c)`, after `self = Self(Int(self[0])
  + c2)` for a `mut self` one (`Program.simd_c`, which the evaluator
  applies to an Int receiver). Int then conforms to those traits (not to
  `conforms_to`, `cond_conforms`): it's a type argument (`B0[Int]`), a
  receiver of their methods (a literal one written `Int(3)`), and a pack
  element. DECL_FUZZ_SIMD=1 draws the extension whenever a trait
  qualifies.

No new kinds: the kwarg and vwhere mutants and the kwarg near miss
reach the new forms.

In 1,000 stage 2 programs (seed 9801), 233 declare a function with
positional-only parameters (257 in all), 261 a method with defaults
(387), 82 the SIMD extension and 18 a method relating k to Self.n (whose
calls need two values, which the vwhere kinds draw: 77 of 490 vwhere
mutants call one, seed 9771); method calls with defaults run 238 times, in 22
programs, and trait methods on Ints 1,443 times, in 31.

**Validation**, on nightly 1.3.0.dev2026112805: everything OK. With the
final generator: 200 stage 2 programs and 600 kwarg mutants (seeds
9814, 9817-9818). With the one before it (which made the kwarg mutant
fixed below): 400 stage 2 programs, 300 mutants and 300 near misses of
all kinds, 150 kwarg near misses and 150 vwhere mutants (seeds
9811-9816), and, with DECL_FUZZ_SIMD=1, 300 programs, 200 mutants and
200 near misses (seeds 9793-9795). The rounds for each part on the way
(seeds 9751-9786: about 2,400 programs) were all OK. The only failure was a
generator bug: the kwarg mutant left out a required method argument
before a positional one, which then took its place, and with a default
for the last parameter the call was valid (`self.m7(x)` for `m7(deinit
self, var p0: Int, p1: Int = 0)`); it now leaves out one only where no
positional argument follows. No Mojo bug found.

## More conversions: from Int, `var` and raising constructors, convention overloads

Probes on 2026112805:
- **From Int:** with `@implicit def __init__(out self, p0: Int)` in S, an
  Int converts to S: `f(i)`, `f(5)` (a literal too), `f(i + 1)`, `var t:
  S = 6`, `t = i`. With `f(x: Int)` and `f(s: S)`, an Int (or a literal)
  calls the first.
- **`var` constructors:** `@implicit def __init__(out self, var p0: A)`
  takes a value converted (`g(A(8))`), but a place of a type that isn't
  ImplicitlyCopyable is "value of type 'A' cannot be implicitly copied"
  (`g(a)`, `var u: B = a`): it needs `a.copy()` or `a^`.
- **Raising constructors:** `@implicit def __init__(out self, p0: S)
  raises` makes the converting expression raise (`g(s)`, `var w: B =
  S(2)` in a function that raises).
- **Typed declarations and assignments** convert: `var u: B = A(1)`, `u =
  A(1)`.
- **Convention-only overloads:** `c(x: A)` with `c(var x: A)` (another
  return type is fine) and `d(var x: A)` with `d(mut x: A)`: a place
  (`h.f0`, an accessor `h.f0_ref()`) takes read or `mut`, a value
  (`A(2)`, `x.copy()`, `x^`) takes `var`. For an Int, a variable or a
  literal takes read (`e(i)`, `e(3)`), but `e(i + 1)` is "ambiguous call";
  a Variant value is ambiguous too (its constructor takes any type).
  And a converted argument picks one (Mojo accepted `g0(S3(self))` for
  `g0(p0: S2)` and `g0(var p0: S2)`, S2 converting from S3).
- **FOUND:** a value is "ambiguous call" between read and `var` when
  the `var` overload raises and returns Int (or another register-passable
  type) and the read one doesn't raise or returns a struct: `f(p0: A)
  raises -> B` with `f(var p0: A) raises -> Int` (typed raises too),
  `f(p0: A) -> Int` with `f(var p0: A) raises -> Int`. With the return
  types the other way round, both Int, both structs, or neither raising,
  it picks `var`; a place always picks read, and `mut` against `var` is
  unaffected (filed
  [#7836](https://github.com/modular/modular/issues/7836)). Workaround:
  `conv_tie` leaves such a tie undecided (`raising_int_tie`;
  DECL_FUZZ_NO_RAISING_TIE_WORKAROUND: 13 of 250 overload near misses
  fail, seed 9836). Once the program's own enums came in, a `var`
  overload returning one tied the same way (1 of 600 near misses on
  1.3.0.dev2026113005), so `raising_int_tie` takes enum results too.
- **FOUND (not new to this section, met in its rounds):** in a branch
  Mojo knows is dead (of a `comptime if` on a constant or on a
  proposition the `where` states, or of a constant ternary; the `then`
  as well as the `else`), a `where conforms_to(U, Tr0)` doesn't refine
  U: `U.K0` is "'Tr1' value has no attribute 'K0'". A runtime `if 3 >
  2:` and live branches are fine. Same cause as
  [#7770](https://github.com/modular/modular/issues/7770) (checked
  assuming `not True`;
  [commented](https://github.com/modular/modular/issues/7770#issuecomment-7250101737)).
  Workaround: `hide_facts` hides the `where`'s facts in a constant
  ternary's branches and in the `else` of a `comptime if` on a known
  proposition (DECL_FUZZ_NO_DEAD_WHERE_WORKAROUND: 2 of 400 stage 2
  programs fail, seed 9841).
- **A struct's bound proves its condition:** for `B1[T: Tr0]` with a
  method `where conforms_to(Self.T, Tr0)` (or a conformance `Tr1 where
  conforms_to(T, Tr0)`), Mojo proves the `where` from the bound, even
  for a type argument that conforms to Tr0 only through an extension
  (where `conforms_to` is otherwise False, #7833). The generator now
  says so (`cond_holds`); before, the where mutant counted on a
  rejection (2 of 200 accepted, seed 9851).
- **Overloaded methods** resolve like functions (`m(self, p: B)`, `m(self,
  p: S)`: `mm.m(a)` converts the A to a B, `mm.m(i)` the Int to an S), and
  a generic overload taking the type exactly (`k[T: Tr](t: T)`) beats a
  concrete one converting (`k(b: B)`), as the section above found.

In FM:
- A quarter of the `@implicit` constructors convert **from Int**; a third
  of the others take their parameter **`var`**, so that a value converted
  is owned (`conv_arg`: a place copied or moved); a quarter **raise**
  (Error or Xk, in programs with exceptions), so that a conversion goes
  only where its error may (`raise_ok`, recorded in a `try`'s raised
  types), and the raise_ctx mutant uses one where it can't.
- A third of the `var` declarations of a type with `@implicit`
  constructors write the type and **convert** (`var vN: S2 = e`, the type
  in `Stmt.e2`), and so do a third of the assignments to one.
- A third of the overloads have the first function's types and differ in
  one parameter's **convention** (read or `mut` against `var`; not a
  parameter of an ImplicitlyCopyable or Variant type), raising as it
  does. `resolution` breaks their tie as Mojo does (`conv_tie`: a place
  takes read or `mut`, a value `var`; a ternary undecided), and
  `checked_args` tries three draws for a call's arguments before
  dropping conversions (the argument has to be a place, or a value).
  `resolve` takes candidates with the same types as resolved, so the
  ambiguous mutant never counts on them.

| Kind | What | Mojo's error |
|---|---|---|
| conv (new form) | a place of a type that isn't ImplicitlyCopyable, converted by a constructor taking it `var`, as is | cannot be implicitly copied |
| raise_ctx (new form) | a raising conversion where nothing catches its error | cannot call function that may raise |

The conv near miss (a place converted by a read constructor, for an
owned parameter) skips `var` constructors, where it would be an error.

In 1,000 stage 2 programs (seed 9851), 57 declare a constructor from Int
(78 in all), 39 one taking `var`, 34 a raising one (40) and 12 a
convention-only overload; calls of overloaded functions or of
constructors with `@implicit` ones run 4,986 times, in 153 programs, and
conversions 50 times, in 12. Typed declarations that convert are rare
(1 in 1,000): they need a variable of a type with an `@implicit`
constructor and a value of the other type at hand.

**Validation**, on nightly 1.3.0.dev2026112805: everything OK. With the
final generator: 400 stage 2 programs, 300 mutants of all kinds, 200
move_read mutants and 200 assoc near misses (seeds 9855, 9860,
9863-9864). With the one before it (which made the last two generator
bugs below): 400 stage 2 programs (one failure), 250 overload and 132
conv near misses, 200 conv, 118 ambiguous and 150 type and overload
mutants, 300 mutants of all kinds (one failure) and 300 near misses of
all kinds (seeds 9855-9862; ambiguous mutants and conv near misses need
candidates at hand, so proptest gives up early). The rounds on the way
(seeds 9836-9854, about 4,000 programs) found the Mojo bug above
([#7836](https://github.com/modular/modular/issues/7836)), the dead
branch case of #7770 and five generator bugs:
- the conv mutant passed an A where ty's `@implicit` constructor wants a
  B (A converting to B), though ty has a constructor of its own taking
  an A (`S2(i)` with `S2.__init__(out self, var f0: Int)`): valid;
- two `Variant` types over the same alternatives got different type
  ids, so `resolve` saw a conversion where Mojo saw the same signature,
  and an Int value was "ambiguous call";
- the where mutant counted on a struct's `where conforms_to(Self.T,
  Tr0)` failing for a type argument conforming only through an
  extension, which a bound `T: Tr0` proves anyway (`cond_holds`);
- a binding made a struct hold itself by value: `B1.E0 = B2[B2[Self.T]]`
  with a field `Self.T.E0` in B1 and `B1[B1[Self.T.E0]]` in B2 is an
  infinite type, "attempt to resolve a recursive reference to
  declaration" (`holds_in`: no such binding when a field of the struct
  has `Self.T.E<u>`);
- the move_read mutant moved an `isa` test's subject, read-only by FM's
  rule but owned (`(t if r.isa[A]() else v^)`): valid, and Mojo's error
  was a later read of v (`Ctx.isa_ro`).

## More ownership: holders through functions and structs, reassigned

A holder's origin is part of its type, `H[S, origin_of(x)]`, so it goes
through signatures (`-> H[T, o]`) and fields like any type:

```mojo
def hold[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](ref[o] x: T) -> H[T, o]:
    return H(Pointer(to=x))


def pass_h[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](h: H[T, o]) -> H[T, o]:
    return h


@fieldwise_init
struct HW[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](ImplicitlyCopyable):
    var h: H[Self.T, Self.o]
```

Probes on 2026112805:
- `hold(x)`, `pass_h(h)` and `HW(h).h` read and write x (`at(pass_h(h)).f1
  = 20`, `w.h.p[].f0 += 1`), for a field too (`hold(x.f1)`), and Mojo
  checks uses through them as uses of x: after `x^`, `at(w.h)` is "use
  of uninitialized value 'x'"; `mut_s(x, w.h.p[])` is "aliasing values
  passed mutably"; a holder made by `hold` of a read parameter is
  immutable.
- After `x^`, a copy `var h2 = h` compiles, but passing the holder
  (`pass_h(h)`, `HW(h)`) is "use of uninitialized value 'x'", and
  assigning it (`h = h2`) makes the move "value 'x' cannot be consumed,
  because it is used later": both use x.
- Reassigning a holder of x a holder of another place is a type error,
  "cannot implicitly convert 'H[S, origin_of(y)]' value to 'H[S,
  origin_of(x)]'", for fields too (`origin_of(x.f1)` against
  `origin_of(x.f0)`) and for a wrapped one (`w.h = hold(y)`).
- Every spelling of x has its origin: `h = hold(r)` (`ref r = x`),
  `hold(at(h2))`, `hold(h2.p[])`, `hold(x.f0_ref())`, `hold(x.f0_mut())`,
  `hold(u(x, x, 1))`, and `H(Pointer(to=x))` against `hold(x)`, also for
  a read parameter.
- A holder of a union, `hold(u(x, y, 1))`, keeps both: after `y^`, a use
  is "use of uninitialized value 'y'". But a `ref` binding of a union
  result, or a union method (`def pk(ref self, ref other: Self, c: Int)
  -> ref[self, other] Self`), passed or printed next to one of its places
  is "aliasing values" (`print(r.f0, x.f0)`, `rq(x.pk(y, 1), x)`): the
  bug of #7781's comment (fixed in 1.3.0.dev2026113005; FM leaves these
  out).

In FM, the programs with H (2/3, all for the hold_set kinds) declare
`hold`, `pass_h` and `HW` too. A holder statement is, half the time
each, made from the place (`H(Pointer(to=e))` or `hold(e)`) or from a
holder of it in scope (`var hN = hM` or `pass_h(hM)`), and a quarter of
them are wrapped (`var wN = HW(hM)` or `HW(hold(e))`). Each holder (`hN`
or `wN.h`) gives three bindings: `<h>.p[]`, `at(<h>)` and
`at(pass_h(<h>))`. A new statement reassigns a holder of a live
variable's place (S_HSET): another holder of the place (not itself:
#7760), or `hold` of the place spelled as a binding spells it. The
evaluator does nothing: the place stays.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| hold_set | a holder reassigned a holder of another place of the same type, or `hold` of one | cannot implicitly convert 'H[S, origin_of(y)]' value to 'H[S, origin_of(x)]' |
| near hold_set | a holder reassigned another holder of its place, or `hold` of another spelling of it | the same origin |

In 1,000 stage 2 programs (seed 9881), 2,810 holders are made, in 142
programs, 2,457 of them through `hold`, `pass_h` or `HW` (in 98), and
holders are reassigned 1,097 times, in 45 (the statement is in 202
programs, often in functions no test calls). Every one of 200 hold_set
mutants and near misses (seeds 9872-9873) got its mutation.

**Validation**, on nightly 1.3.0.dev2026112805, with the final
(formatted) generator: everything OK, 400 stage 2 programs, 200 hold_set
mutants and 200 hold_set near misses, 300 mutants and 300 near misses of
all kinds, 200 ref_origin, ref_move, ref_rvalue, use_moved, mut_read,
assign_read and alias mutants (which reach the new bindings) and 200
ref_reinit, disjoint and read_alias near misses (seeds 9891-9897). The
round before (seeds 9871-9873: 300 stage 2 programs, 200 mutants and 200
near misses of the new kind) was OK too. No new bug: through `hold`,
`pass_h` and `HW`, and across reassignments, Mojo's initialization,
mutability, exclusivity and origin checks matched the generator's. Not
emitting `hN = hN` (#7760) was decided before any round.

## More patterns: the program's own unions and enums, `as`, `while case`, type cases

Mojo 1.3 has sum types of a program's own: `__union` (cases with
payloads, `case k1(S1, Int)`, made with `U0.k1(e, 3)`) and `__enum`
(cases without, `case e0`, values `N0.e0`). Probes on 2026112805:
- **Cases.** `.k1(p, q)` matches a union's case with patterns for its
  payloads (any pattern: literals, struct patterns, names, `var` names),
  `.k0()` one without; an enum's case is `.e1`, and `.e0 | .e2` (or
  `.k0() | .k1(_)`) either. A `match` over every case is exhaustive (the
  code after one whose cases all return is "unreachable"). A case the
  type doesn't have is "'nope' is not a case of 'U0'"; a payload pattern
  too many or too few, "expected 1 subpattern for union case 'k1',
  found 0"; an enum case with parentheses, "enum case 'e1' has no
  associated value". A union needs no traits to be matched as a
  temporary, and its payloads are destroyed once (a counting payload's
  destructor runs as it should).
- **`var` payloads** out of a temporary union copy, as #7659 has for
  temporary structs (`case .r(var q)` with R only Movable is "cannot be
  implicitly copied"; Optional's `.Some(var r)` moves); and unlike
  Optional's (#7767's comment), a `var` payload in a later case of a
  `match` on a temporary union, after a refutable one, works.
- **`as`** binds what a pattern matched: `case S1(f0=1, f1=_) as w` on
  a variable is a reference to it, which writes through when the
  variable is mutable (`w.f0 = 5` changes it; on a read parameter
  "expression must be mutable"); on a temporary it's a reference to the
  temporary, mutable (`w.f0 = 5` and `w.m()` for a `mut` method
  compile), and the pattern's other names refer into it too (after
  `w.f1 = 3`, `f1=x` reads 3). It can't be moved ("expression does not
  designate a value with an origin"), and the other names are read-only.
  It goes on a case's top level and inside tuple elements and payloads
  (`.k2(S(f0=x, f1=_) as w, y)`, `(3 as z, _)`), not in a struct
  field ("expected ')' in call argument list").
- **`while case p = e:`** tests e before each iteration, and its `else`
  runs when the test fails (not after a `break`). A move in e, `(U0.k2(s^,
  1) if i < 3 else U0.k0())`, is "use of uninitialized value 's'" at
  the move unless the body reinitializes s on every way back to the
  test.
- **`comptime match T:`** with `case == Int:` cases is a type switch
  on a type parameter (`Self.T` too); the cases' types needn't satisfy
  T's bound, and a case doesn't refine T (`x.f0` in `case == S:` is "'T'
  value has no attribute 'f0'"). As for `comptime match n:`, the cases
  not selected are checked too (a use after a move in one is reported).

In FM, half the programs (all for the sum kinds) declare one or two sum
types (SUM, `Program.sums`): a third enums of two to four cases, the
others unions of two to four cases with zero to two payloads each, of
concrete types. They are only the types of patterns' temporary subjects
(E_SUM), not in the pools:
- **Subjects and cases:** a `match`, an `if`'s or `guard`'s `case`
  clause takes a third of the time (half for the sum kinds) a case's
  value, or (half the time, 3/4 for an enum, whose values are
  constants) a ternary of two cases' values (drawn without moves), with
  case patterns (PK_CASE; `|` of cases without payloads, never all of
  them). A `match` stops once its cases cover every case (no unreachable
  ones), and has no literal twice in its payloads (#7828).
- **`as`** (PK_AS): a quarter of the top-level patterns on structs and
  Ints, and an element's or payload's pattern of a temporary, are `p as
  bN` (not beside a `var` binding of a temporary; a name, `l1 | l2` or
  `== e` under it becomes `_` or a literal: `1 | 2 as b` would be
  ambiguous). On a variable it's a `ref` binding to the whole variable
  that writes through, so the write spellings and pat_ro reach it; else
  a local FM keeps read-only (in `isa_ro`, so that no mut_read mutant
  takes it: Mojo lets it be written, and FM's other names are copies).
- **`while case`:** half of the `while` loops (all for the while_move
  kinds) are `while case p = (A if iN < k else B)` on the loop's counter,
  A an Optional's or a case's value that p matches, B one it never does
  (`.None`, another case), so that the loop stops; p's bindings are in
  scope in the body, and the `else` (half of them) sees the variables
  as after the loop.
- **Type cases:** in a body with type parameters, `comptime match T:`
  with one to three `case == A:` of distinct concrete types and perhaps
  `case _:`, drawn like `comptime match n:` (outer variables read-only,
  the cases like a constant `if`'s branches); the evaluator picks the
  case of T's argument. A nested one on T never contradicts an
  enclosing case (inside `case == A`, only `case == A`; inside a
  `case _` after `case == B`, no `case == B`): in such a case, which is
  never selected, T loses what the function's `where conforms_to(T, Tr)`
  says ("'Tr1' value has no attribute 'K0'",
  [modular/modular#7842](https://github.com/modular/modular/issues/7842)), unless
  DECL_FUZZ_NO_NESTED_TMATCH_WORKAROUND=1.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| pat_arity | a union case pattern with a payload pattern too many or too few; an enum case with `()` | expected 1 subpattern for union case 'k1', found 0; enum case 'e1' has no associated value |
| pat_enum (extended) | a case the union or enum doesn't have (`.nope(...)`, `.e9`) | 'nope' is not a case of 'U0' |
| while_move | a `while case` subject that moves an outer variable, `(Optional[T](v^) if i2 < 3 else ...)`, not reinitialized in the body | use of uninitialized value 'v' (at the move, which the next test reaches) |
| near while_move | the same, with the body reinitializing v (at its end and before each `continue` or `break`); v maybe-moved after the loop | every way back to the test reinitializes v |

In 1,000 stage 2 programs (seed 9911), 382 declare a sum type and 247
match one; values of them are matched 2,238 times, in 110 programs. 222
have a `while case` (736 iterations run, in 56), 507 an `as` binding
(bound 2,991 times, in 154), and 335 type cases (1,131 `comptime match
T:` run, in 28: few generic bodies are called). Every one of 200
pat_arity and while_move mutants and while_move near misses (seed 9921)
got its mutation.

**Found: a generic type over a conditional type isn't refined**
([#7838](https://github.com/modular/modular/issues/7838)). In a branch that decides `C = (V[n] if n <= 4 else V[4])`, a
value of type C is its arm's, but `B[C]` is never taken for `B[V[n]]`,
either way: `var b = B(p)` then `b = B(p)` in the branch is "cannot
implicitly convert 'B[V[n]]' value to 'B[V[n] if (n <= Int(4)) else
V[Int(4)]]'", and `B[C](p)` there is "cannot implicitly convert 'V[n]'
value to 'V[n]'" (#7835's message); the same for `Optional`, for a body
whose `where` decides C, and for holders: a holder of a parameter of
type C, made before a `comptime if` on its condition, reassigned
`hold(p)` in a branch (`H[V[n], origin_of(p)]` against `H[C,
origin_of(p)]`). It came up as a WRONG_LINE among 300 mutants of all
kinds, where a valid hold_set statement of the step before failed. The
workaround: no holder of a place of a conditional type is reassigned
(DECL_FUZZ_NO_COND_HOLD_WORKAROUND=1 allows it; 200 hold_set and
cond_refine near misses were OK without it: it takes a holder of such a
place and a `comptime if` deciding its type between the holder and the
reassignment).

**Validation**, on nightly 1.3.0.dev2026112805. The first round (seeds
9901-9909: 400 stage 2 programs, 100 pat_arity, while_move, pat_enum
mutants and while_move near misses each, 150 mutants and 150 near misses
of all kinds) found two generator bugs: `as` in a nested struct
pattern's field (20 of the first 100 stage 2 programs, "expected ')' in
call argument list"; nested struct patterns pass no field index), and a
while_move near miss whose pattern's `== e` read the variable the
subject had just moved (Mojo tests the pattern after the move). The
second (seeds 9931-9940: 400 stage 2 programs, 200 each of pat_arity,
while_move, pat_enum mutants and while_move near misses, 300 mutants and
300 near misses of all kinds, 200 older pattern mutants, 200 loop_move,
break_moved and use_moved mutants, 200 loop_exit, pat_ref, reinit and
deferred near misses) was OK but for the bug above and an older
generator bug: the path kinds' moves (maybe_moved, reinit_paths,
early_return and the `mut` ones, try_move) could take a `var` bound out
of a temporary tuple, which #7767's workaround keeps unmoved ("use of
uninitialized value '(tuple element)'", 1 of 300 near misses). With the
final generator everything was OK: 300 mutants and 300 near misses of
all kinds, 200 path near misses and 200 path mutants, 300 stage 2
programs, 200 hold_set and cond_refine near misses with the holder
workaround off, and 200 hold_set, cond_arm and cond_use mutants (seeds
9951-9957). The rest matched Mojo: unions' and enums' cases, payload
arity, `as` references and their mutability, `while case` (moves in the
test, `else` after a failed test), and type cases.

## Sum-typed places: variables, fields and parameters of unions and enums, `while case` on a variable

The step before kept the program's own unions and enums to temporaries.
Probes on 2026112805 for places of them:
- **Capabilities.** An `__enum` is ImplicitlyCopyable (`var m = n`
  copies, `ic[T: ImplicitlyCopyable](n)` takes it) and has `==`. A
  `__union` declared with no traits is only Movable ("'U' value has no
  attribute 'copy'", "cannot be implicitly copied"); `__union
  U0(Copyable):` and `__union U0(ImplicitlyCopyable):` work when every
  payload type is as capable. Otherwise the error is on the case: "case
  'k1' has non-'Copyable' payload type 'S'" (or non-'ImplicitlyCopyable').
  Unions and enums can be struct fields (declared before or after the
  struct), parameters with any convention, and results.
- **Patterns on a place.** `match u:`, `if case .k1(s, i) = u:`, `match
  t.f1:` and `while case .k1(s, j) = w:` match a variable, a parameter or
  a field in place. The names are read-only references to the payloads
  ("expression must be mutable in assignment" when written to); `ref s`
  writes through (on a mutable place); `var i` copies, and needs an
  ImplicitlyCopyable payload type ("value of type 'S' cannot be
  implicitly copied", even for a Copyable S).
- **`while case` on a variable** the body reassigns tests it again
  after the body: `while case .k1(s, j) = w:` whose body ends with `w =
  (U0.k1(S(i), i) if i < 2 else U0.k0())` runs until the test fails, and
  its `else` then runs.

In FM, unions and enums are in the type pools (DECL_FUZZ_NO_SUM_PLACES=1
keeps them to temporaries), so they are the types of variables (a
quarter of the `var` statements take one when the pool has one, half for
the sum kinds), parameters, results and fields:
- **Declarations.** A union is declared with no traits, or (half the time,
  when its payloads allow) `(Copyable)` or `(ImplicitlyCopyable)`, at most
  as capable as its least payload type; that is its capability (SUM's
  `sum_cap`), and an enum's is ImplicitlyCopyable. A quarter of the
  structs (half for the sum kinds) get a field of a new union or enum
  over earlier types, with payloads at least as capable as the struct.
  Values are built by a rule of their own (R_SUM, a case's value,
  `U0.k1(e, ...)`, `N0.e1`); conditional types have no sum arm.
- **Subjects.** A `match` or an `if`'s `case` clause takes a third of the
  time (half for the sum kinds) a live variable or a field of one of a
  sum type as its subject, with the same case patterns as for
  temporaries. Their names are read-only locals to FM (a binding is a
  reference to a payload, but nothing changes the place while it's in
  scope, see below); `var` names copy ImplicitlyCopyable payloads.
  Not in a `guard`, whose names stay in scope after it.
- **Frozen places.** While a pattern's names refer into a variable (the
  arm or the `if`'s first branch, the loop's body), FM makes the
  variable read-only (`freeze`: its kind read, its `ref` bindings and
  holders read-only, and listed in `Ctx.isa_ro`, which keeps
  assign_read, mut_read, move_read and pat_ro from taking it for a read
  variable, which Mojo would accept assigning). This is the workaround
  for the bug below.
- **`while case` on a variable.** Half the `while` loops when an
  assignable (owned or `mut`) variable of a sum type is in scope are
  `while case p = v:`, p a pattern of one case (half of them `while
  case` loops on the counter otherwise). The body ends with `v = (A if
  iN < k else B)` (A of p's case, B of another, so the loop stops), and
  so does every other way back to the test: before each `continue`
  (`loop_exit_end`; not before a `break`, after which a variable moved
  for break_moved or loop_exit stays moved). A and B don't read v. That
  is after the last use of p's names, whose place v is frozen in the
  body. Three quarters of
  the loops follow `v = A'` (another value of p's case), so that they
  run.

| Kind | What | Mojo's error |
|---|---|---|
| sum_cap | a union declared `Copyable` or `ImplicitlyCopyable` with a payload type that isn't (the case lines with one are marked) | case 'k1' has non-'Copyable' payload type 'S' |
| pat_var (extended) | `var bN` for a payload of a place that isn't ImplicitlyCopyable | value of type 'S' cannot be implicitly copied |

In 1,000 stage 2 programs (seed 9911), 519 have struct fields of a
union or enum type (891 fields), 264 declare a union `Copyable` or
`ImplicitlyCopyable`, and 80 have functions with a parameter of one
(112). 82 `match` such a place, 93 have `case` clauses on one, and 37 a
`while case` on a variable; places are matched 495 times when run, in 30
programs, and `while case` on a variable iterates 258 times, in 7 (few
of the functions holding one are called).

**Found: a pattern's names aren't invalidated when its place is
assigned** ([#7840](https://github.com/modular/modular/issues/7840)). `match u: case .a(p):` then `u =
U.b(String("hello, world"))` and `print(p.x, p.y)` in the arm compiles
and prints the String's pointer and length as P's fields; with a payload
that has a destructor, the arm prints "del" at the assignment and then
reads the destroyed payload. The same for `case .a(ref p):`, for a `mut`
parameter, and for `Optional` (`if case .Some(p) = o:` then `o = None`).
A reference returned by a method is invalidated: `ref r = o.value()`,
`o = None`, `print(r.x)` is "use of invalidated interior reference
'o["value"]'". The names seem to get the whole subject's origin, not an
interior one (as #6846 has for `for ref x in list`). The workaround is
the freeze above: nothing assigns, moves or passes `mut` a place while
names bound into it are in scope, but the `while case` reset after their
last use.

**Validation**, on nightly 1.3.0.dev2026112805. Generator runs found
three generator bugs before any program was built: `thaw` of a variable
a clause bound that a later clause froze (out of scope by then),
`unify` taking a sum type for the struct with the same index (a union's
call result read as `B0[S1]`, `.f0` on a `U0`), and too few `while case`
loops on a variable that ran (now usually preceded by `v = A'`). The
first round (seeds 9971-9974: 300 stage 2 programs, 300 mutants and 300
near misses of all kinds, 300 sum_cap, pat_var, pat_arity, pat_enum,
pat_ro, assign_read, mut_read and move_read mutants) found two: `^` on
an enum copies it, as on an Int (a trivial register type, "transfer
... has no effect"), so a use_moved mutant using an enum after `v^` was
accepted (7 of 300 mutants; enums are now `trivial` wherever Ints are
for moves, but an ImplicitlyCopyable union isn't); and `ref r0 = p0` of
a read enum parameter, passed by value, is "doesn't have a memory
origin in 'ref' binding" (1 near miss). The second (seeds 9981-9986:
400 stage 2 programs, 400 mutants and 400 near misses of all kinds, 300
move mutants, 200 sum_cap mutants, 300 path and reinit near misses)
found one: the `v = A'` before a `while case` reading the loop's
counter, declared after it (14 near misses, "use of unknown
declaration"). With the final generator everything was OK (seeds
9991-9996): 700 stage 2 programs, 400 mutants and 400 near misses of all
kinds, 300 path and reinit near misses, and 300 pattern and move
mutants, but for one run of a program at -O3 that failed to map its
ledger under load (`LEDGER_MAP_FAILED`, as once in the first round)
and passed when run again. The rest matched Mojo: unions' and enums'
capabilities and declared conformances, place subjects and their names,
`var` names of payloads, and `while case` on a variable.

## More patterns: `ref` names into union places, nested case patterns, enum equality

Probes on 2026112805:
- **`ref` names** in a case pattern on a union place (`case .k1(ref s,
  ref i):` on a variable or a field) write through to the payload when
  the place is mutable (`s.a = 50`, `s = S(7)`, `bumpi(i)`: matching the
  place again sees them); on a read place a write is "expression must be
  mutable in assignment". A name shares the place's origin: `bump(s, u)`
  with s `mut` is "aliasing values passed mutably to 's' argument and
  passed immutably to 'u' argument" (and two names of one pattern alias
  each other likewise). Nothing moves out of one: `var x = r^` and `var x
  = p.r^` (a field) are "expression does not designate a value with an
  origin".
- **Nested case patterns:** a field's or an element's pattern can be a
  case pattern (`case T(f0=.k1(S(a=x), y), f1=z):`, `case (.k1(_, w),
  3):`), on temporaries as on anything else.
- **Enums** have `==` and `!=` (`if n == N0.e1:`) but no ordering: `n <
  m` is "'N0' does not implement the '__lt__' method", even on two
  constants. Unlike an Int comparison of constants, `N0.e1 == N0.e0`
  isn't folded: a move in its `if`'s branch counts after the `if`.

In FM:
- **`ref` names:** in a `match` or `if` case pattern on a union place,
  half of the payloads (all for the near miss) are `ref bN`. Not on a
  place frozen already (an outer pattern's names, FM's snapshots, would
  see the writes), and only where FM and Mojo agree on the variable's
  mutability (not one FM makes read-only for a while, in a `try` or a
  `comptime if`). A name into a mutable place is a `mut` variable to FM,
  else a read one (which assign_read and mut_read then write). Its
  `Ctx.alias_of` is the variable: passing one `mut` makes the variable
  and its other names unusable in the statement (mut_places,
  take_place and the other places that take a variable `mut`), and none
  is moved (the path kinds and partial moves leave them out). An arm
  with a `mut` name begins assigning it. The evaluator gives the name a
  slot of its own and an entry in `aliases` (slot, place, payload): a
  write to the slot (write_place) writes the payload into the place
  too; the entries go at the end of the arm (or the `if`'s branch, or a
  raise out of it), and a call's frame has its own.
- **Nested case patterns:** a field's, element's or payload's pattern of
  a temporary of a sum type is a case pattern twice as often as the
  other kinds (not in a place, whose nested patterns bind nothing).
- **Enum comparisons:** a quarter of the conditions of `if`s and
  Boolean clauses (half for the sum kinds), when the pool has an enum,
  compare two of its values with `==` or `!=`; `const_cmp` keeps them
  from counting as constant.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| enum_cmp | `<` on two enum values | 'N0' does not implement the '__lt__' method |
| near ref_payload | `bN = e` through a `ref` name into a union place's payload | the place is mutable, the name the only one used in the statement |

In 1,000 stage 2 programs (seed 9911), 27 have `ref` names into union
places, 201 nested case patterns (272), and 193 enum comparisons (371;
620 run, in 97 programs). Writes through the names seldom run (2, in 2
programs: few functions with them are called); 300 ref_payload near
misses (seed 9911) run 107, in 23.

**Validation**, on nightly 1.3.0.dev2026112805. The first round (seeds
10001-10007: 400 stage 2 programs, 400 mutants and 400 near misses of
all kinds, 300 ref_payload near misses, 200 enum_cmp mutants, 300
pattern and move mutants, 300 pattern and path near misses) found four
generator bugs and a Mojo bug:
- `u0(b4.f0, b3, 0)`, two names into one union place passed to a
  union-origin function: "aliasing values passed mutably" (union_wrap
  now leaves out a partner aliased with the place, `aliased`);
- a `while case` on a variable whose body moved it before a `break`
  (loop_exit), the reset there reading it: no reset before a `break`,
  and the reset's values don't read the variable;
- the holder workaround for #7838 missed a place whose variable a
  `comptime if` had refined to an arm (hset_stmt now skips refined
  variables);
- one mutant had no mark (no pattern statements in it; found in round
  2, below);
- **Found** (a [comment on #7833](https://github.com/modular/modular/issues/7833#issuecomment-7264718047)): a conditional
  type doesn't have a trait's methods when an arm conforms to it only
  through an `__extension` (`p.m1()` on `(V2[n] if 2 > n else S1)` with
  `__extension S1(Tr0)` is "value has no attribute 'm1'"). The
  workaround: a conditional type conforms to what both arms conform to
  without extensions (`cond_conforms`), unless
  DECL_FUZZ_NO_EXT_CONFORMS_WORKAROUND=1.

With the fixed generator, a second round (seeds 10011-10018: 400
stage 2 programs, 400 mutants and 400 near misses of all kinds, 300
ref_payload near misses, 150 enum_cmp mutants, 300 pattern and move
mutants, 300 path near misses, 200 cond_refine and hold_set near
misses) found four more generator bugs and two Mojo bugs:
- **Unmarked mutants** (the one above): with an oracle that only looks
  for a mark, 33 of 9,000 type mutants had none. A type mutant in a
  value then dropped without undoing the mutation: `raise_if` and
  `exit_if` drop a comparison of constants (an enum value or a union's
  case without payloads is a constant), and `as_pattern` turns an `==
  e` under `as` into a literal. Both now undo it (none in 12,000 type
  mutants and 8,000 of all kinds).
- **`as` names of temporaries** are mutable references to the
  temporary (see "More patterns" above): 4 mut_read mutants calling a
  `mut` method through a holder of one were accepted. FM keeps them
  read-only, out of mut_read's reach.
- **`guard`** put its bindings back in scope without their union
  places (`Ctx.alias_of`), so a name and its place could be passed
  together; found reading the code, not yet seen in a program.
- **Found** (a [comment on #7814](https://github.com/modular/modular/issues/7814#issuecomment-7266121468)):
  a third form of #7814's stack overflow, `B0.E0 = B1[B1[Self.T]]` with
  `B1.f1: B0[Self.T.E0.E0]` and `B1.E0 = B0[B0[Self.T]]` (each struct
  nests the other twice): a segfault in one of 300 move mutants. The
  workaround now checks every struct's nesting in a binding, not only
  its own.
- **Found** ([#7842](https://github.com/modular/modular/issues/7842)):
  the nested `comptime match` case above, in 2 programs in 600 stage 2
  programs and near misses (a new seed).

Then, with the fixes (seeds 10016, 10021-10025, 10031-10033,
10041-10043): 300 pattern and move mutants, 200 mut_read, move_read and
pat_var mutants, 1,100 mutants of all kinds and 200 type mutants,
1,400 stage 2 programs, 700 near misses of all kinds and 300 path
near misses were OK, but for 3 sig mutants rejected away from their
marks and one binary whose ledger `mmap` failed (exit 3,
LEDGER_MAP_FAILED: the address was taken, not a miscompile). The sig
mutants found one more:
- **Found** ([#7843](https://github.com/modular/modular/issues/7843)):
  Mojo takes `make3(x: Int) -> S0` for a requirement `-> Self` when
  Self has an `@implicit` constructor from S0 (a call through the trait
  converts the result), and then reports only the body's `return S1(...)`
  ("cannot implicitly convert 'S1' value to 'S0'"), not the
  conformance; when that constructor `raises`, the compiler segfaults.
  A sig mutant's new type now never converts to the old one (for a
  parameter, the old one to it).

With that fix, 300 mutants of all kinds (seed 10032 again), 300 sig
mutants, 300 stage 2 programs and 300 near misses were OK (seeds
10051-10053), but for another LEDGER_MAP_FAILED.

## Initializer-list patterns

Mojo's reference lists one more struct pattern, `case {x = 0, y = 0}:`,
which names fields like `Point(x=0, y=0)` but takes its type from the
subject. Probes on 1.3.0.dev2026112905:
- **Where:** anywhere a struct pattern goes: a `match`, `if case` and
  `guard case`, nested in a struct pattern or another initializer list
  (`{s = {f0 = 1, f1 = x}, n = y}`, `P(s={f1 = 3}, n=_)`), in union
  payloads (`.k1({f0 = 1, f1 = x}, y)`), tuple elements and `.Some(...)`,
  with `as`, on variables (`ref` names write through, `var` names copy)
  and temporaries, on structs with value parameters or their own
  `__init__` (it matches fields, not an initializer). Spaces around `=`
  are optional.
- **Like a struct pattern:** some fields, in any order (so does
  `S(f1=x, f0=1)`); `_`, names, literals, `|`, `== e` (`{f0 = == 1}`,
  and `S(f0= == 1)` with a space); plain names read-only ("expression
  must be mutable"); `var` out of a temporary copies (a field that isn't
  ImplicitlyCopyable: "cannot be implicitly copied", as for #7659); one
  that matches every value makes a `match` exhaustive, and an `if case`'s
  `else` unreachable (#7829's warning).
- **Errors:** `{1, x}`, "initializer-list patterns require field
  names"; `{f0 = 1, f0 = _}`, "duplicate field 'f0' in
  initializer-list pattern"; `{g = 1}`, "'g' is not a field of 'S'"; on
  an Int (a subject, field or element), "'f0' is not a field of 'Int'";
  `{}`, "expression is not a valid match pattern"; `== k + 1` (an
  unparenthesized operation) too.

In FM, a third of the struct patterns (all for the init kinds) are
initializer lists (`PatNode.a = 1`; DECL_FUZZ_NO_INIT_PAT=1 turns them
off), printed `{f0 = p0, ...}`; the evaluator matches them as struct
patterns. A pat_type mutant keeps its head (an initializer list's type
is the subject's), and a pat_field mutant's `z` works in both forms.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| init_pat | an initializer-list pattern positional (`{1, x}`), with a field twice (`{f0 = 1, f0 = _}`), or for an Int (`{f0 = _}`) | initializer-list patterns require field names; duplicate field 'f0' in initializer-list pattern; 'f0' is not a field of 'Int' |
| near init_order | a struct or initializer-list pattern with its fields rotated out of declaration order | fields match by name |

In 1,000 stage 2 programs (seed 9911), 169 match values against
initializer-list patterns (1,418 times).

**Validation**, on 1.3.0.dev2026112905: a first round (seeds
10101-10104: 200 stage 2 programs, 200 init_pat mutants, 200 init_order
near misses, 200 pattern mutants), then a second (seeds 10111-10117:
400 stage 2 programs, 400 mutants and 400 near misses of all kinds, 300
init_pat mutants, 300 init_order near misses, 300 pattern and move
mutants, 300 pattern and path near misses) were all OK: no generator
bug, and no Mojo bug. All three of init_pat's forms occur (on the
marked lines of 300 mutants, seed 777), and the moved ledger gave no
LEDGER_MAP_FAILED.

## Lists and list patterns

`List[E]` and the list patterns of Mojo's reference (`[first, *middle,
last]`). Probes on 1.3.0.dev2026112905:
- **Values:** a literal `[1, 2]` is a List only where the context says
  so (`var l: List[Int] = [...]`, an argument, a `return`); elsewhere
  it's an `Array[Int, 2]` (a ternary of two in an argument: "'Array[Int,
  Int(2)]' is not compatible with value of type 'Array[Int, Int(1)]'").
  `List[E]([...])` is a List anywhere, `List[E]()` an empty one;
  `List[Int](3, 4)` isn't a constructor. A List is Copyable, not
  ImplicitlyCopyable (`var k = l`: "cannot be implicitly copied"):
  `.copy()` or a move. `len`, `append`, `for x in l` and patterns work
  at compile time too.
- **Patterns:** `[]`, `[x]`, `[a, *_]`, `[*_, z]`, `[first, *mid,
  last]` in a `match`, `if case` and `guard`; elements `_`, names, `ref`
  and `var` names, literals, `|`, `== e`. Element names are references
  into the list, read-only ("expression must be mutable"), `ref` ones
  writing through; `var` copies (a Movable element: "cannot be
  implicitly copied"); `*mid` is a read-only view (iterable, indexed,
  `len`). Two stars: "multiple starred expressions in list pattern". A
  `match` on a list is never exhaustive to Mojo, not even with `[*x]`,
  or `[]` and `[x, *_]` ("'match' is not exhaustive; add a '_' case").
- **Invalidation:** while names bound into a list are in scope, an
  `append` to it, its reassignment or its move makes their next use
  "use of invalidated interior reference 'l["element"]'" (unlike a
  union's, #7840); a write `l[0] = 7` shows through them.
- **Found** ([#7844](https://github.com/modular/modular/issues/7844)):
  an element pattern that needs the element type doesn't get it. On
  `List[S]`, `[S(f0=1, f1=x)]` is "cannot match value of type <<NULL
  TYPE>> against pattern type 'S'", `[{f0 = 1, f1 = x}]` crashes the
  compiler, `[.Some(x)]` on `List[Optional[Int]]` is "cannot resolve
  inferred member without a contextual type", `[[a, *_], *_]` "value of
  type <<NULL TYPE>> does not conform to 'Sized'". A list pattern in a
  tuple pattern works.

In FM, half the programs (all for the list kinds) declare one or two
list types (LIST, `Program.lists`) over Int (half the time), Res or a
concrete Copyable struct, unless DECL_FUZZ_NO_LISTS=1. They're types of
functions' parameters and results and of locals (a quarter of the `var`
statements, half for the list kinds), not of fields (until "More of
lists" below):
- **Values:** `List[E]([e, ...])` or `List[E]()` (E_LIST), copies and
  moves as for a Copyable struct, `len(x)` an Int (E_LEN, also in the
  checksum), and the statement `x.append(e)` on a mutable list place
  (E_APPEND, through take_place, so mut_read and alias reach it).
- **Patterns:** a quarter of the `match` statements (half for the list
  kinds) are on a list, a variable or a temporary, with list patterns
  (PK_LIST) of zero to three flat element patterns and, two thirds of
  the time, `*_` or `*bN` (a SPAN, read only through `len`), and always
  a last `case _:`. A variable subject is frozen while the names are in
  scope (see `freeze`). Element patterns that need the type are left
  out (the bug above), unless DECL_FUZZ_NO_LIST_ELEM_WORKAROUND=1.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| list_star | a list pattern with two stars, `[*_, x, *_]` | multiple starred expressions in list pattern |
| list_inval | in a case of a `match` on a list variable, `l.append(e)`, then a use of a name the pattern bound into l (both marked) | use of invalidated interior reference |
| near list_copy | the same with `var vN = l.copy()` and `vN.append(e)` | the names still refer to l, unchanged |

A frozen list is never held or read through a holder: a pointer to it
(`H(Pointer(to=l))`), or a read through one made before (`len(at(h))`),
also makes the names' next use "use of invalidated interior reference"
(a mutable origin; `ref r = l` is fine), so `ref_places`, `spell` and
`hset_stmt` leave it out (`list_frozen`).

In 1,000 stage 2 programs (seed 9911), 30 match lists against list
patterns (106 times), and 75 append to lists (276 times).

**Validation**, on 1.3.0.dev2026112905. A first round (seeds
10201-10206: 300 stage 2 programs, 150 list_star and 100 list_inval
mutants, 100 list_copy near misses, 300 mutants and 300 near misses of
all kinds) found one generator bug: a list_inval mutant and a list_copy
near miss whose case also held (or re-held) the frozen list through a
holder, which Mojo reported first, at a name's use (the holder rule
above). With it fixed, a second round (seeds 10203, 10204, 10211-10218:
400 stage 2 programs, 400 mutants and 400 near misses of all kinds, 200
list_star and 143 list_inval mutants, 218 list_copy near misses, 300
move, mutability, pattern and holder mutants, 300 path near misses) was
all OK. (list_inval and list_copy get fewer programs than asked for:
most drawn programs have no case for them, and are discarded.)

## Optional variables, parameters and results

Until now an Optional was only a pattern's temporary subject. Probes on
1.3.0.dev2026112905:
- **Values:** `Optional[S](e)`, `Optional[S](None)`; where Mojo converts
  (arguments, a `return`, `var o: Optional[S] = ...`, an assignment) a
  plain S or `None` too, through `@implicit` constructors. The one from S
  takes an owned value: `g(s)` with a variable `s` of a type that isn't
  ImplicitlyCopyable is "value of type 'S' cannot be implicitly copied"
  (a temporary, `s.copy()` or `s^` works). An Optional of another type
  is "cannot be converted from 'T' to 'Optional[S]'"; `var s: S = o`,
  "cannot implicitly convert 'Optional[S]' value to 'S'".
- **Capabilities:** `Optional[T]` has T's (`Optional[Int]` is
  ImplicitlyCopyable; `var p = o` on an `Optional[S]` is "cannot be
  implicitly copied"), and `o^` moves even an `Optional[Int]` (unlike an
  enum's `^`, which copies).
- **`or_else`** is `deinit self`: `o.or_else(d)` consumes o, so on a
  variable or a read parameter of a type that isn't ImplicitlyCopyable
  it's "cannot be implicitly copied", and `o.copy().or_else(d)` or
  `o^.or_else(d)` work. `(1 if o else 0)` tests it. `value()` and `take()`
  abort on an empty one at run time.
- **Patterns on a variable:** `.Some(x)` names are read-only, `.Some(ref
  x)` writes through; reassigning the variable while they're in scope
  isn't caught (#7840). All of it works at compile time.

In FM, half the programs (all for the Optional kinds) declare one or two
Optional types (OPT, `Program.opts`) over Int (a third of the time), Res
or a concrete Copyable struct (only ones that aren't ImplicitlyCopyable
for the Optional kinds), unless DECL_FUZZ_NO_OPTIONALS=1. Like lists,
they're types of functions' parameters and results and of locals (a
quarter of the `var` statements, half for the Optional kinds), not of
fields:
- **Values:** `Optional[T](e)` and `Optional[T](None)` (E_OPT, now also
  with the OPT type), copies and moves by T's capability, `o.or_else(d)`
  (E_ORELSE, o drawn as an owned value: a copy, a move, or a temporary),
  and in the checksum `(1 if o else 0)` (E_ISSOME).
- **Implicit conversions:** an argument for an Optional parameter of a
  call that isn't overloaded (a plain T could pick another overload)
  is, a quarter of the time, an owned T or `None`. A type mutant never
  puts a T where an `Optional[T]` goes, nor an `Optional[T]` where a T
  goes: in a ternary or a comparison Mojo converts the other operand, so
  `100 == (Optional[Int](p0) if c else p0)` compiles (1 of 600 mutants
  on 1.3.0.dev2026113005).
- **Patterns:** a `match` takes a live Optional variable as its subject
  (try_stmt starts one now and then: `or_else` often moves them before
  a `match` would), or another Optional value (a call's), with
  `.Some(p)` and `.None` cases; a variable is frozen while the names are
  in scope (#7840).

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| opt_implicit | an argument for an `Optional[S]` parameter that is a place of S, S not ImplicitlyCopyable | value of type 'S' cannot be implicitly copied |
| near opt_implicit | the argument an owned S (a temporary or a move), any T for an ImplicitlyCopyable one, or `None` | converted implicitly |

In 1,000 stage 2 programs (seed 9911), `or_else` runs 16,647 times in
261 programs, a `match` on an Optional variable 1,407 times in 68, and
Optional patterns 3,024 times in 239.

**Validation**, on 1.3.0.dev2026112905. A first round (seeds
10301-10306: 400 stage 2 programs, 22 opt_implicit mutants (few
programs give it a chance: it needs a place of the payload type where
an argument converts), 110 opt_implicit near misses, 400 mutants and
400 near misses of all kinds, 300 type, copy, move and pattern mutants)
found one generator bug, older than this step: a union's payload type
`B0[S1]`, drawn before S1 gave up a conformance (draw_bindings), wasn't
checked again ("'B0' parameter 'T' has 'Tr2' type, but value has type
'AnyStruct[S1]'", 7 near misses); `well_formed` now looks into unions'
payloads. With it fixed, 400 stage 2 programs, 400 mutants and 800 near
misses of all kinds (seeds 10305, 10311-10313) were OK, and so was the
rest of that round, run after the machine ran low on memory (seeds
10314-10320): 159 opt_implicit mutants, 68 opt_implicit near misses,
300 type, copy, move and pattern mutants, 200 list_star, list_inval and
init_pat mutants, and 300 pattern, path, list_copy and init_order near
misses.

## More of Optional: `ref` payloads, `value()` and `take()`, `==`, conversions in returns and assignments

Probes on 1.3.0.dev2026113005:
- **`value()` and `take()`** abort on an empty Optional, so FM tests
  first: `(o.value() if o else d)` and `(o.take() if o else d)`.
  `value()` returns a reference: a payload that isn't ImplicitlyCopyable
  needs `o.value().copy()` ("value of type 'S' cannot be implicitly
  copied"). `take()` is `mut self`, so it needs a mutable Optional: on a
  read parameter it's "invalid use of mutating method on rvalue of type
  'Optional[S]'". It leaves o empty.
- **`==` and `!=`** need an Equatable payload: `Optional[Int]`s compare
  (also with `None`), and Optionals of a struct are "no matching method
  in call to '__eq__'".
- **Conversions:** `return s` and `o = s` convert S like an argument
  does, and like an argument they take an owned value: `return s` of a
  local `s` is "cannot be implicitly copied" (a `return` moves nothing
  implicitly, converted or not), as is `o = s`.
  `var o: Optional[S] = s` too.
- **`.Some(ref x)`** on a variable writes through to its payload; on a
  read parameter a write is "expression must be mutable in assignment".

In FM:
- **Values:** `(o.value() if o else d)` and `(o.take() if o else d)`
  (E_OGET), for an expression of an Optional variable's payload type.
  `o` is a place (read through a `ref` name now and then), and `d` runs
  only when o is empty, so nothing is moved in it. `take()` needs a
  mutable variable (not frozen by a pattern, a `try` or a `comptime if`)
  untouched in the statement, which it then makes exclusive, as passing
  it `mut` would; it isn't made where a guard or a pattern's `==` runs.
  The evaluator empties o's place (through the `ref` names aliasing it).
- **`==` and `!=`** of two `Optional[Int]` values, read (E_OEQ), as
  `(1 if x == y else 0)`.
- **Conversions:** `opt_implicit` (see above) now also draws the value
  of a `return` of an Optional result, of an assignment to an Optional
  place, and of a `var` of an Optional type (written `var vN:
  Optional[S] = e`).
- **Patterns:** in a `match` on an Optional variable, `.Some(ref bN)`
  half of the time, as for a union place; a write through it (FM begins
  the case's block with one, `ref_writes`) updates the variable's
  payload.
- For the Optional kinds, half of the signatures' pool types are
  Optional types, so that read parameters of them are common.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| opt_copy | `(o.value() if o else d)` for a payload that isn't ImplicitlyCopyable, without `.copy()` | value of type 'S' cannot be implicitly copied |
| opt_take | `(o.take() if o else d)` on a read parameter | invalid use of mutating method on rvalue |
| opt_eq | `==` or `!=` between Optionals of a struct | no matching method in call to '__eq__' |
| opt_implicit | (now also) a `return`, an assignment or a typed `var` of an Optional type whose value is a place of S | value of type 'S' cannot be implicitly copied |
| near ref_payload | (now also) a write through `.Some(ref bN)` | writes the variable's payload |

The mutants aren't made in a ternary's branch or a constant `if`'s,
which Mojo may drop unchecked.

**Validation**, on 1.3.0.dev2026113005. A first round (seeds
13001-13005: 400 stage 2 programs, 300 mutants of the Optional kinds,
200 ref_payload and opt_implicit near misses, 300 mutants and 300 near
misses of all kinds) was OK. In a second (seeds 13021-13024), two
programs failed, both on generator bugs older than this step:
- `p.isa[S1]()` on a parameter of conditional type, refined to its
  Variant arm by a `comptime if`, in the dead branch of a ternary whose
  condition only looks variable: `V2[n - 1].n - (n + 1) != V2[0].n` is
  constant, so Mojo takes p for the first arm there (#7770). FM already
  keeps conditional values out of such branches (`assume_dead`), but
  missed refined variables in the `isa` ternary's subjects;
  `dead_hidden` covers them, and Optional variables.
- `B3[U](...).m1(...)`, m1 a default method of Tr0, where B3 conforms
  to Tr1 (which refines Tr0) only `where conforms_to(T, Tr2)` and to
  Tr0 through an `__extension`: Mojo ignores the extension, "lacking
  evidence to prove correctness" (also on 1.3.0.dev2026111705; recorded
  in `mojo-bugs/unfiled/ext-refined-cond`). FM no longer declares a
  trait in an extension when the struct's conditional conformance's
  trait refines it, unless DECL_FUZZ_NO_EXT_COND_WORKAROUND=1.

With both fixed, a third round (seeds 13031-13035) was OK: 600 stage 2
programs (`value()` 72 times and `take()` 101 times on present values,
Optionals compared 1,667 times, `ref` payloads written 50 times), 400
mutants of all kinds, 300 of the Optional kinds (231 opt_eq, 38
opt_copy, 35 opt_implicit, 2 opt_take), 400 near misses of all kinds and
300 ref_payload and opt_implicit near misses.

## More of Optional: `if o:`, tests against `None`, known values

Probes on 1.3.0.dev2026113005:
- **Tests:** `if o:`, `if not o:`, `o is None`, `o is not None`, `o ==
  None`, `o != None`, `None == o`, `None != o` and `~o` (`__invert__`,
  true when empty) work on an Optional of any payload: `__eq__` and
  `__ne__` with None need nothing of it, unlike `==` of two Optionals
  (opt_eq). `None is o` is "'None' does not implement the '__is__'
  method".
- **Known values:** Mojo doesn't track what a test says: `o.value()` in
  `if o:`'s body is a plain call (it would abort on an empty one), and
  so is `o.take()`, which needs a mutable o as before ("invalid use of
  mutating method on rvalue of type 'Optional[S]'" on a read parameter)
  and leaves it empty. `var x = o.value()` of a payload that isn't
  ImplicitlyCopyable is "value of type 'S' cannot be implicitly copied".
  In a `.Some(ref x)` case of a `match` on o, `o.value()` sees the writes
  through x.

In FM:
- **`if o:`** (S_IFSOME) on a live Optional variable (two chances in the
  statement kinds, four for the Optional kinds), spelled in one of nine
  ways (IFSOME_TEXTS), the negated ones with the branches the other way
  round. As in `if v.isa[A]():`, o and the `ref`s to it are read-only in
  both branches (`isa_ro`), so the branch where o holds a value knows it
  throughout (Ctx.some). A third of the time (half for the Optional
  kinds), where o is mutable, that branch begins with `var vN =
  o.take()` (E_OGET, a = 3) instead, and then knows nothing.
- **Known values:** where the context knows o holds a value (that
  branch, or a `.Some` case of a `match` on o that froze it), an
  expression of the payload type may be `o.value()` (E_OGET, a = 2;
  `.copy()` when owned and not ImplicitlyCopyable), at any size. The
  evaluator rejects the program (a generator bug) if o is empty there.
- **Tests against None:** half the `R_OEQ` comparisons (all when the
  pool has no `Optional[Int]`) test an Optional of any type against
  None: `(1 if x == None else 0)`, `None != x`, `x is None`, `x is not
  None`, ... (E_OEQ, a + 2). The checksum's test of an Optional variable
  is spelled four ways.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| opt_take | (now also) `var vN = o.take()` beginning `if o:`'s branch, o a read parameter | invalid use of mutating method on rvalue |
| opt_copy | (now also) `o.value()` without `.copy()` where o is known to hold a value | value of type 'S' cannot be implicitly copied |
| near opt_none | `x == None`, `x != None`, `None == x` or `None != x` for an Optional of a struct | `__eq__` with None needs nothing of the payload |

**Found** (not filed, `mojo-bugs/unfiled/some-ref-copy`): in a
`.Some(ref b)` case of a `match` on o, `b = o.value().copy()` is
"aliasing values passed immutably to 'self' argument and constructed as
a result in 'copy' call", a regression since 1.3.0.dev2026111316 (it
compiles on 1.3.0.dev2026110305). Every other spelling of the same copy
compiles: through `ref v = o.value()`, `b = b.copy()`, in a ternary,
`o.value() = o.value().copy()`, or without `.copy()` for an
ImplicitlyCopyable payload. FM doesn't write `o.value().copy()` while a
`.Some(ref bN)` name into o is in scope, unless
DECL_FUZZ_NO_SOME_REF_COPY_WORKAROUND=1.

**Validation**, on 1.3.0.dev2026113005. A first round (seeds
14001-14005: 400 stage 2 programs, 300 mutants of the Optional kinds,
300 opt_none, ref_payload and opt_implicit near misses, 300 mutants and
300 near misses of all kinds) found the bug above, in 4 near misses.
With the workaround, a second round (seeds 14003, 14011-14015) was all
OK: 600 stage 2 programs (`if o:` run 88 times in 10 programs, known
values read 251 times in 14, Optionals compared with None 3,658 times in
146), 400 mutants of the Optional kinds (307 opt_eq, 77 opt_copy, 27
opt_take, against 2 opt_take in 300 before), 800 opt_none, ref_payload
and opt_implicit near misses (492 opt_none), 400 mutants and 400 near
misses of all kinds.

## More of Optional: fields, payloads that are only Movable

Probes on 1.3.0.dev2026113005:
- **Fields:** a struct field `var f1: Optional[S]` works like an Optional
  variable: `if t.f1:`, `t.f1.value()`, `t.f1.or_else(d)` (a copy of a
  read field, `w.f1^.or_else(d)` moving it out, after which `w.f1 = e`
  reinitializes it), `u.f1.take()` on a mutable variable, assignments
  converting S and None (`u.f1 = S(3)`, `u.f1 = None`), and `match
  u.f1:` with `.Some(ref x)`, which writes through to the field. In a
  struct pattern, a field's pattern may be `.Some(p)` or `.None`
  (`T(f1=.Some(x), f2=.Some(7))`), on a variable or a temporary.
- **Movable payloads:** `Optional[M]` of a struct that is only Movable is
  only Movable: `var p = o` and `own(o)` (a `var` parameter) are "value
  of type 'Optional[M]' cannot be implicitly copied", `o.copy()` is
  "invalid call to 'copy': violated constraint", and so is `o.or_else(d)`
  without `^`. `o.value()` is a reference: reading through it works,
  `var x = o.value()` and `(o.value() if o else M(2))` are "value of type
  'M' cannot be implicitly copied". `o.take()`, `o^.or_else(d)`, `.Some(x)`
  and `.Some(ref x)` (in a `match` on a variable), and conversions from
  `m^` work; a `.Some(var x)` is "cannot be implicitly copied".

In FM:
- **Fields:** a quarter of the structs (half for the Optional kinds) get
  a field of a new Optional type over an earlier type (Int, Res or a
  concrete struct) at least as capable as the struct, unless
  DECL_FUZZ_NO_OPT_FIELDS=1. An Optional place is now a variable or a
  field of a live variable (`opt_places`, v * 64 + f + 1, as for sum
  places): `(o.value() if o else d)`, `(o.take() if o else d)` (of a
  mutable variable's field), `if o:` (S_IFSOME: the variable is read-only
  in both branches, and the known place is recorded, Ctx.some) and
  `match` subjects (a field's subject is its place expression; `.Some(ref
  bN)` writes through it, and the variable is frozen while names are in
  scope) all take fields. In a struct pattern, an Optional field's
  pattern may be `.Some(p)` or `.None` (`opt_sub_pattern`), p any
  refutable pattern but a `var` name; on a variable subject, binding
  nothing (`_`, or an Int's literal). The checksum counts the presence of
  Optional fields, `(1 if x.f1 else 0)`.
- **Movable payloads:** Optional types' payloads may be only Movable,
  unless DECL_FUZZ_NO_OPT_MOVABLE=1 (and so may the Optional fields of
  Movable structs). The existing capability rules then move them (`o^`)
  rather than copy them. `(o.value() if o else d)` and an owned
  `o.value()` aren't made for them (only taken, or read through), but
  for the opt_copy mutant.

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| opt_copy | (now also) `(o.value() if o else d)` or an owned `o.value()` for a payload that is only Movable | value of type 'M' cannot be implicitly copied |
| opt_take | (now also) on a read parameter's field | invalid use of mutating method on rvalue |
| opt_implicit | (now also) a place of a payload that is only Movable converted | value of type 'M' cannot be implicitly copied |

**Found** (not filed, `mojo-bugs/unfiled/holder-interior-twice`): two
reads of an Optional's payload through a holder in one call's arguments,
`add(at(h).value(), at(h).value())`, are "use of invalidated interior
reference 'v1["value"]'" since 1.3.0.dev2026113005 (they compile on
1.3.0.dev2026111905); so are a Variant's, `add(at(h)[Int], at(h)[Int])`.
The same reads through the variable or a `ref` binding compile, and so
do a list element's through the holder. Known values and fields made
such reads common. FM spells no Optional or Variant place through a
holder, unless DECL_FUZZ_NO_HOLDER_INTERIOR_WORKAROUND=1.

The validation also found older generator bugs, which the new forms made
reachable or more frequent:
- **sig mutants:** an implementation's result type changed to S where
  the trait's was `Variant[S, ...]` or `Optional[S]`: both convert S
  implicitly, so Mojo accepts the signature and reports the body's
  return. No result type changes for a Variant result now, and none to
  an Optional's payload.
- **type mutants:** a Variant in place of a value of another type, in a
  ternary's branch: Mojo converts the other branch with Variant's
  `@implicit` constructor (ACCEPTED). No Variant replaces another type
  now.
- **Infinite types:** a struct `B1[T]` with a field of type
  `Self.T.E0.E0` binding `E0 = B1[B3[Self.T.E0]]` (B3 the same): the
  field of `B1[B1[X]]` grows at each expansion, and Mojo overflows its
  stack (#7814). With a field of a nested associated type around, a
  binding has at most one struct around an associated type now
  (`assoc_depth`).
- **Constant ternaries:** `sum_subject` and `opt_subject` drew a
  ternary's branches before its condition, so with a constant one they
  missed `hide_facts` (`U.make0` through a `where` in the dead branch is
  "'Tr3' value has no attribute 'make0'", the #7770 comment); they draw
  the condition first now. `opt_subject`'s payload was drawn as if
  moves could happen there, too.
- **A moved `mut` in a `try`'s handlers:** `mut_moved`, which keeps
  raising calls and `raise` from leaving a function while a `mut`
  argument is moved, took a `try`'s outer variables for read ones (the
  `try` makes them read-only while it's drawn), so a handler could call
  a raising method there ("use of uninitialized value 'self'", a
  mut_reinit near miss); `Ctx.was_mut` keeps the declared convention
  (an early return in a handler reinitializes such an argument now,
  too).
- **opt_copy at a discard:** `_ = o.value()` without `.copy()` isn't an
  error (Mojo discards the reference), so no opt_copy mutant goes at the
  root of `_ = e`.

In 400 generated programs (seed 3), 185 have an Optional field and 33
an Optional of a struct that is only Movable; `take()` and `value()`
read a field 316 times.

**Validation**, on 1.3.0.dev2026113005, in six rounds (seeds
14021-14066). The first five found the bug and the generator bugs above
(each failing configuration was run again after its fix). The sixth was
all OK: 600 stage 2 programs (`if o:` run 479 times in 56 programs,
known values read 615 times in 37, `take()` 86 times, `ref` payloads
written 87 times, Optionals compared with None 4,323 times in 219), 400
mutants of the Optional kinds (195 opt_eq, 80 opt_take, 71
opt_implicit, 69 opt_copy), 400 opt_none, ref_payload and opt_implicit
near misses, 400 mut_reinit, maybe_moved and early_return near misses,
and 400 mutants and 800 near misses of all kinds.

## More of Optional: `for x in o`, `o[]`, defaults, enums, names in struct patterns

Probes on 1.3.0.dev2026113005:
- **`for x in o`** runs zero or one times. The borrowing form iterates
  over a copy of o (`Optional.__iter__(ref self)` returns an iterator
  over `self.copy()`), so the body may assign or move o (`o = None`,
  `own(o^)`), and x keeps the old payload; it needs a Copyable payload
  ("constraint failed: Cannot iterate over a non-copyable or non-movable
  Optional"). x is read-only ("expression must be mutable in
  assignment"), `for var x in o` an owned copy, and `for x in o^`
  consumes o (any payload). `for ref y in o` compiles, but writes go to
  the copy (`optional-for-ref-copy` below).
- **`o[]`** is `o.value()` that raises `EmptyOptionalError[T]` (Writable,
  so it converts to Error) on an empty Optional: in a function that
  doesn't raise it's "cannot call function that may raise in a context
  that cannot raise", in one that `raises X0` "cannot implicitly convert
  'EmptyOptionalError[Int]' value to 'X0'", and in a `try` with only
  typed handlers "unhandled error types in try body:
  'EmptyOptionalError[Int]'". It's a reference, like `value()`.
- **Defaults:** `o: Optional[S] = None`, `= S(4)` (converted),
  `= Optional[S](S(5))`, and for a payload that is only Movable `= M(3)`
  (materialized at each call, as other defaults are).
- **Enums:** `Optional[N0]` of an `__enum` is Equatable (`n == N0.e1`,
  `n != Optional[N0](N0.e0)`).
- **Struct patterns on a variable:** `case T(f0=1, f1=.Some(z))` binds z
  to the field's payload (read-only), and `.Some(ref z)` writes through
  (`z.a = 8` changes `t.f1`).

In FM:
- **`for` over an Optional:** a quarter of the `for` loops (half for the
  Optional kinds) are `for bN in o:` (S_FOR, target 3, unless
  DECL_FUZZ_NO_OPT_FOR=1), o half the time a place of a Copyable
  payload (any spelling), else an owned value (a copy, a move or a
  temporary, drawn before the loop); half the time `for var bN`, which
  the body may move (and then reinitializes). The loop variable is a
  snapshot, as Mojo's copy makes it, and the place isn't frozen. The
  evaluator runs the body once for a value. A loop exit drawn on the
  loop variable (`if iN == k: break`) uses an Int of the body instead.
- **`o[]`:** half the reads of a known value (`value_known`; all for
  the Optional kinds) are `o[]` where an Error can go (a function that `raises`, or a `try` body,
  whose handlers then end with `except:`), unless
  DECL_FUZZ_NO_OPT_SUBSCRIPT=1; it never raises (E_OGET a = 4). Where no
  Error can go, it's a raise_ctx mutant.
- **Defaults:** `default_expr` makes an Optional's: `None`, or the
  payload's default (a literal, or a constructor of a struct that isn't
  counted), converted or as `Optional[T](d)` (unless
  DECL_FUZZ_NO_OPT_DEFAULTS=1). Parameters of Optional types no longer
  stop a function's defaults.
- **Unions and enums as payloads:** the Optional types' payloads may be
  the program's own unions and enums (declared before them; not for
  fields, declared before the sums), unless DECL_FUZZ_NO_OPT_SUMS=1; a
  sixth of them (outside the Optional kinds) are enums, which make
  `x == y` (E_OEQ) on Optionals of enums as well as of Int, and opt_eq
  mutants on Optionals of unions.
- **Names in struct patterns:** a struct pattern's variable subject is,
  half the time (always for the Optional kinds), one with an Optional
  field (`pattern_var`); the pattern then has all its Optional fields
  and a third of the others, and 3/4 of the Optional fields' patterns
  are `.Some(p)` or `.None`. In such a pattern (not in a `guard`), an
  Optional field's `.Some(p)` binds a name to the payload half the time
  (unless DECL_FUZZ_NO_OPT_FIELD_BINDS=1): `ref
  bN`, writing through like a `.Some(ref bN)` on a variable (an alias
  the evaluator writes back), or a read-only name FM takes for a
  snapshot. The variable is frozen while they're in scope (#7840), and
  is their alias (a `mut` use of `ref bN` excludes it).

**Found** (not filed, `mojo-bugs/unfiled/optional-for-ref-copy`): `for
ref y in o` over an Optional variable compiles and binds a reference to
a copy, so `y.a = 9` is lost (over a List it writes through); the same
on every nightly back to 1.3.0.dev2026110305. It may be deliberate, but
nothing warns. FM doesn't write `for ref` over an Optional.

**Found** (not filed, `mojo-bugs/unfiled/guard-temp-accessor`): a
`guard case` whose subject is a reference into a temporary through an
accessor, `guard case S(f1=b) = g(x).f0_ref() else: ...` (or
`g(x).f0_ref().f1`), fails to build at every optimization level:
"operand #0 does not dominate this use" (at a
`pop.stack_alloc.lifetime.end`). A value made from it, a plain field
`g(x).f0`, and `if case` all build. It looks like #7690's family (a
later clause on a temporary's field, at -O0), which FM already worked
around by copying such a subject; the copy now covers this form in every
clause (DECL_FUZZ_NO_GUARD_FIELD_WORKAROUND=1 lifts both). It turned up
in a loop_exit/kwarg/deferred/pat_ref near-miss round (one program, a
stage 2 part of it), so it's older than this step's forms; the cached
nightlies before `guard` existed can't tell whether it's a regression.

**Validation**, on 1.3.0.dev2026113005. A smoke round (180 programs,
seeds 14071-14073) and round 8 (3,100 programs, seeds 14081-14087)
were OK but for the guard-temp-accessor program (3 BUILD_FAILs, one
program). Round 9, with the workaround and the odds above (seeds
14101-14108), was all OK: 600 stage 2 programs (`for` over an Optional
run 117 times in 36 programs), 400 mutants of the Optional kinds and
raise_ctx (96 raise_ctx, 161 opt_eq on Optionals of structs and
unions), 400 opt_none, ref_payload, opt_implicit and pat_ref near
misses, 300 loop_exit, kwarg, deferred and pat_ref near misses, 400
mutants and 400 near misses of all kinds, and 8,000 programs (stage 2
and Optional near misses) of which only those binding `ref bN` into an
Optional field were compiled. `o[]` runs rarely (in 3,000 generated
stage 2 programs, 50 to 100 times in 8 to 21 programs: a known value in
a function that raises Error), and names bound into an Optional field
by a struct pattern on a variable rarer still (generated in 1-2% of
programs, hardly ever matched when run): they're checked mostly by the
compiler.

## More of Optional: `o[]` that raises, Optional fields of unions, deeper names, `for ref`

Probes on 1.3.0.dev2026113005:
- **`EmptyOptionalError`:** `o[]` on an empty Optional raises
  `EmptyOptionalError[T]` (in `std.collections.optional`, which a
  program imports to name it). A typed handler needs a name, `except
  EmptyOptionalError[Int] __as e:` (`except EmptyOptionalError[Int]:`
  parses as a bare handler binding a name: "'for' loop variables must be
  identifiers"). A bare `except e:` binds the error as its own type when
  the body raises only it (`raise e^` then reaches an outer typed
  handler), and as an Error when the body raises other types too. Out of
  a function that `raises`, it's an Error: a typed handler around the
  call is "unreachable 'except' clause" (a warning).
- **Optional fields of unions and enums:** `var f2: Optional[U0]` works
  like other Optional fields; in a struct pattern on a variable,
  `T(f2=.Some(.k1(ref z, S(a=ref w))))` binds `ref` names into the
  union's payloads, and writes through them change `t.f2`.
- **Deeper names:** `T(f1=.Some(S(a=ref x, b=y)))` on a variable binds x
  to the payload's field (writing through) and y read-only; so does the
  initializer-list form `.Some({a = ref x, b = 3})`, and the same on a
  field of a payload that is only Movable.
- **`for ref y in o`** compiles over a variable, a read-only parameter
  and a temporary, but y refers to a copy (`optional-for-ref-copy`
  above); a payload that is only Movable is "Cannot iterate over a
  non-copyable or non-movable Optional", as for `for y in o`.

In FM:
- **`o[]` that raises:** a third of the reads `(o.value() if o else d)`
  of a Copyable payload (two thirds for the Optional kinds) are `o[]`
  (`.copy()` when the payload isn't ImplicitlyCopyable) where its error
  can go (E_OGET a = 5), unless DECL_FUZZ_NO_OPT_RAISE=1; where it can't,
  it's a raise_ctx mutant. Such reads are mostly in code that doesn't
  run, so half the `try` bodies (all for the Optional kinds) also start
  with `var vN = o[]` of an Optional place (`opt_raise_stmt`). The
  reference `o[]` returns lives to the end of its expression, and a
  later `v.fN_mut()` there is "use of invalidated interior reference
  'v.f4["value"]'" (Mojo is right: the `mut self` accessor could empty
  the Optional), so v is exclusive for the rest of the statement, as for
  `take()`. The error has its own raise code,
  `eoe_code(T)` (`EOE_BASE - T`, below the Error's -2): `raise_ok` lets
  it go into a `try` body or out of a function that `raises`, and a
  `try` gets a typed handler for it, `except EmptyOptionalError[T] __as
  eN:`, or leaves it to `except:` (whose name is then of its type if it's
  the only one left, else an Error), as for X0 and X1; handlers re-raise
  it (`raise eN^`) and unhandled mutants leave its handler out. Known
  values' `o[]` (which never raise) record the same code now, so their
  `try`s get typed handlers too. The evaluator raises it when the
  Optional is empty; out of a `raises` function it becomes an Error, as
  other errors do.
- **Optional fields of unions and enums:** a struct's Optional field may
  be over one of the program's unions and enums made before it, as
  capable as the struct (unless DECL_FUZZ_NO_OPT_SUMS=1).
- **Deeper names:** where an Optional field's `.Some(p)` would bind a
  name (`opt_sub_pattern`, on a variable), half the time for a payload
  of a struct or sum type p is instead a struct pattern or a case
  pattern on the payload (unless DECL_FUZZ_NO_OPT_DEEP_BINDS=1). Its
  names are read-only snapshots, as for a case pattern on a place, or
  (a third of a struct's fields, half of a case's payloads) `ref bN`
  into the payload's place: the field's `v.f1.value()`, an E_FIELD 0 of
  the field, which the evaluator's aliases write back through. The
  variable is frozen while they're in scope, as before.
- **`for ref`:** a third of the `for bN in o` loops that aren't `for
  var` (over a Copyable payload) are `for ref bN in o`, unless
  DECL_FUZZ_NO_OPT_FOR_REF=1. FM only reads bN (writes would be lost), and
  keeps it out of the mutants that take a read-only name for one Mojo
  rejects writes to (`isa_ro`).

The validation found three generator bugs, each in the first form of
`o[]` that can run anywhere:
- **A `mut self` accessor after `o[]`:** `self.f4_ref()[] <
  self.f4_mut().or_else(100)` and `b2.f0_mut()[] != b2.f2_mut()...` are
  "use of invalidated interior reference": the reference into the
  payload is live to the end of the expression. A raising `o[]` makes
  its variable exclusive for the rest of the statement.
- **A holder call after a payload read:** `add(s.f1.value(), at(h).f0)`
  (h a holder of s) is rejected the same way, on 1.3.0.dev2026111905
  too: `at` is given s's mutable origin. Known values' reads made it
  reachable before, but it needed a holder of the variable declared
  where the value is known. After any bare read into an Optional
  payload of v, `spell` makes neither a `v.fN_mut()` nor a holder
  spelling of v in that statement (Ctx.interior). This also suggests
  that `holder-interior-twice` above may be Mojo's rule rather than a
  bug (its README has the details).
- **some-ref-copy:** `b18 = p1[].copy()` with `.Some(ref b18)` of p1 in
  scope is the some-ref-copy regression above, which `value_known`
  already avoided for `o.value().copy()`; the raising `o[]` avoids it
  too.

The evaluator also forgets the `ref` payload names of patterns an error
left (a `try` that catches it truncates `aliases`), which could have
written a later variable in the same slot back into an old place.

**Validation**, on 1.3.0.dev2026113005. Smoke rounds 10 and 11 found
the three bugs above (5 and 19 BUILD_FAILs, in 1,200 and 1,250
programs). Round 12 (seeds 14131-14133) and round 13 (seeds
14141-14148) were all OK:
- 600 stage 2 programs;
- 5,000 programs (3,000 of the Optional near-miss kinds, 2,000 of stage
  2) of which only those with this step's forms were compiled. `o[]`
  raised 226 times in 82 programs, and its own typed handler caught 142
  of those errors, in 48 programs;
- 400 mutants of the Optional kinds, raise_ctx and unhandled;
- 400 opt_none, ref_payload, opt_implicit and pat_ref near misses, and
  300 unreachable, try_move and loop_exit ones;
- 400 mutants and 400 near misses of all kinds.

Deeper names in an Optional field's payload are rare (such pattern
forms, some of them on temporaries, are in 21 of 1,000 generated
programs of the Optional kinds) and were never tried on a field holding
a value in these rounds: they're checked by the compiler only.

## More of Optional: Optional payloads of unions, names deeper in a payload

Probes on 1.3.0.dev2026113005:
- **Optional payloads of unions:** `case k1(Optional[Int], S)` and
  `case m0(Optional[M])` (M only Movable, in a Movable union) work. Case
  patterns take `.Some(p)` and `.None` for them, nested
  (`.k2(.Some(S(b=.Some(z))))`), on a temporary or a variable. On a
  variable, `.k1(.Some(ref x), S(b=.Some(ref y)))` and `.m0(.Some(M(a=ref
  q)))` write through.
- **Names deeper in a payload:** `T(f1=.Some(S(a=ref x, b=.Some(ref
  y))))` binds y to the payload of the payload's Optional field, and
  writes through it change `t.f1.value().b`. So does a third level,
  `T2(f0=.Some(T(f1=.Some(S(b=.Some(ref w))))))`, and the
  initializer-list form `.Some({f1 = .Some(S(b = .None))})`.

In FM:
- **Optional payloads of unions:** a union's payloads may be of the
  Optional types made before it: an earlier struct's Optional fields'
  types, and, for the program's top-level unions, half the time (always
  for the Optional kinds) a new `Optional` over Int, Res or a concrete
  struct (unless DECL_FUZZ_NO_UNION_OPTS=1). Nothing else changes:
  `sum_value` builds such a payload as any Optional value, and a case
  pattern's payload pattern is already `.Some(p)` or `.None` for an
  Optional (`opt_sub_pattern`; on a place, its names are read-only
  snapshots, as for other payloads). Statistic `union_opt` counts the
  Optional payloads that case patterns tried.
- **Names deeper in a payload:** in the struct pattern on an Optional
  field's payload (the previous step's deeper names), every Optional
  field of the payload is in the pattern, and two thirds of those that
  aren't `ref bN` get an `opt_sub_pattern` of their own whose name binds
  the same way: a snapshot, `ref bN` into its place (`v.f1.value().f0`,
  an E_FIELD of the payload's E_FIELD 0, which the evaluator's aliases
  write back through), or, for a struct or union payload, a pattern
  deeper still (unless DECL_FUZZ_NO_OPT_DEEPER=1). Statistic
  `opt_deeper` counts them tried on a field holding a value.
- **More of both, for the Optional kinds:** such names need an Optional
  field over a struct that has one, which was rare, so for the Optional
  kinds a struct gets an Optional field whenever an earlier struct has
  one, over such a struct half the time, and the pattern on an Optional
  field's payload with an Optional field is always a struct pattern.

The smoke round found a generator bug that wasn't about Optional, made
reachable by compiling more programs with unions: in a body with a
`where`, the dead branch of a constant ternary (where `hide_facts`
hides the facts, #7770's form) turned the #7811 workaround off with
them, so `B0[T](p0, p0, ...)` went without `.copy()` and Int ternaries
were drawn there: "cannot implicitly convert 'T(Tr1)' value to 'T'".
The places keep their refined type in such a branch, so
`where_workaround` now holds while facts are hidden (`where_hidden`).

The first round found one from the previous step: a typed `except
EmptyOptionalError[T] __as eN:` handler could be drawn as if it were a
bare one binding the error (the test was `target < 0`, from before
negative codes other than -1), so the error took the Error type when
other types were left, and its `raise eN^` recorded an Error that Mojo
doesn't see. The outer `try` then got an `except:` for it that Mojo
finds unreachable, and one that uses a variable is "use of
uninitialized value" (#7812). Seven BUILD_FAILs in 600 programs, one
program; the test is `target == -1` now.

Round 16 found the "invalidated interior reference" rule of the previous
step through a pattern's name: `S1(v0[], at(pass_h(h6)), ...)` and
`at(pass_h(h1)) = p2.value()`, where the holder holds a `.Some(ref bN)`
name into the Optional (so it has the Optional's origin), and a raising
`o[]` hadn't marked its variable either. `spell` now treats a name whose
`Ctx.alias_of` variable has a live payload reference as that variable
(no holder, no `_mut()` accessor), and the raising `o[]` adds its
variable to `Ctx.interior`. (An assignment's value is drawn before its
target, so `at(h) = p.value()` is covered.) Nine BUILD_FAILs in 3,000
programs, seven programs.

**Found** (not filed, `mojo-bugs/unfiled/tmatch-dead-else`): in a
function `where n < 2`, a `comptime match T:` on a type parameter in the
`else` of `comptime if n <= 1:` (dead, by the `where`) is "'Tr0' value
has no attribute '_enum_case_names'", on 1.3.0.dev2026111905 too. The
same match is fine in a live branch and in the dead `else` of a literal
condition, and a `comptime match n + 1:` there compiles. One stage 2
program in 600 (round 16). The generator draws no type match in such an
`else` (`Program.in_dead_else`; DECL_FUZZ_NO_DEAD_TMATCH_WORKAROUND=1
lifts it).

**Validation**, on 1.3.0.dev2026113005, rounds 14 to 18 (seeds
14161-14204); `build/only_new.sh` compiles only the programs with a
union over an Optional, a name in an Optional field's payload pattern,
or a deeper one, and `build/only_deeper.sh` only those with a deeper
one. The rounds found the four bugs above, each fixed and its round
re-run with the same seed (all OK). Round 18 and the parts of rounds 15
to 17 the fixes didn't touch were all OK:
- 2,400 stage 2 programs;
- 12,000 filtered programs of the Optional near-miss kinds (unions with
  an Optional payload are in about a quarter of them: case patterns
  tried 2,000 such payloads in 20,000 programs);
- 20,000 more of which only the 14 with a deeper name were compiled;
- 1,200 Optional and pattern mutants and 800 near misses, 400
  unreachable, try_move and loop_exit near misses and 400 raise_ctx,
  unhandled and raise_type mutants;
- 1,200 mutants and 1,200 near misses of all kinds.

Deeper names are rare even for the Optional kinds (about one program in
1,400, in three distinct forms, none with a `ref` name) and never ran
on a field holding a value: the compiler checks them, the evaluator
doesn't. Names one level down (`.Some(S(...))` on a field) ran 54 times.

## More of lists: List fields, `ref` names in list patterns, indexing, `if case` and `guard`

Probes on 1.3.0.dev2026113005:
- **List fields:** a struct with a `List[E]` field is Copyable (not
  ImplicitlyCopyable); `copy()` copies the list, `==` (Equatable)
  compares it, and `s.f1.append(e)`, `len(s.f1)` and a `mut` argument
  `s.f1` work. A struct pattern takes a list pattern for the field,
  `S(f0=1, f1=[a, *_])`, and `match s.f1:` matches it in place.
- **`ref` names:** on a list place (a variable or a field),
  `[ref a, ref b, *m]` writes through; a `ref` name into a temporary
  list is read-only ("expression must be mutable in assignment").
  Reading the list while they're in scope (`l[0]`, `len(l)`) and
  writing its other fields are fine; `a = l[1].copy()` compiles (the
  Optional form, `b = o.value().copy()`, is some-ref-copy).
- **Indexing:** `l[k]` reads and writes an element, `l[k].f0 = e` its
  field, `ref r = s.f1[0]` binds it; an append while such a reference
  is live is "use of invalidated interior reference". An index out of
  bounds aborts at run time ("index 5 is out of bounds"); a negative
  literal is a compile error ("call expansion failed"). Iterating a
  list (`for x in l:`, which FM doesn't draw) gives references: a write
  `l[0] = ...` in the body shows through x.
- **`if case` and `guard`:** `if case [a, *_] = l:` works like `match`.

**Found** (not filed, `mojo-bugs/unfiled/guard-list-name`): in a
`guard`, a list pattern that binds a name by reference (`[a, *_]`,
`[*_, a]`, `ref a`, nested `S(f1=[a, *_])`) is "use of invalidated
interior reference 'l["element"]'" ("origin was defined here, after the
reference was formed"), whether or not the name is used, on a variable
or a temporary. `var a` and patterns binding nothing compile, and names
a `guard` binds into fields or an Optional's payload are fine.
And (`mojo-bugs/unfiled/guard-list-star-crash`) a `guard` list pattern
with `*m` crashes the parser. Both found probing before generating
them; the first smoke round also hit both through the generator's own
`guard`s (a list pattern in a struct pattern, `.Some([*b14])`).

In FM:
- **List fields:** a quarter of the structs that aren't
  ImplicitlyCopyable (half for the list kinds) get a field of a new
  `List` type over an earlier type (Int half the time, Res or a
  concrete Copyable struct), unless DECL_FUZZ_NO_LIST_FIELDS=1 (or
  DECL_FUZZ_NO_LISTS=1); later structs can draw it like any field
  type. The checksum adds such a field's `len`. `list_places` (as
  `opt_places`) gives the variables and fields `len`, `match`, `if
  case` and `if k < len(l):` take; appends and `mut` arguments reach
  fields through `mut_places` already. `list_frozen` covers a frozen
  variable with a List field too.
- **List patterns in place:** a list `match`'s subject is a list place
  (a field half the time there's one) or a temporary; a struct pattern on
  a variable (opt_bind_subj) or a temporary takes a list pattern for a
  List field (`list_field_pattern`; on a variable its names freeze it,
  `opt_bound`). On a place whose variable isn't frozen already
  (`ref_payload_ok`), a third of the element patterns (half for the
  list kinds) are `ref bN`, `V_MUT` when the place is mutable, with
  `alias_of` the variable; the evaluator records the element's index
  when it matches (`list_ref_alias`, after the star from the end) and
  writes `bN`'s assignments back into the list. list_inval mutants use
  `ref` names too. Statistics `list_field` (in-place matches of a
  field) and `list_ref`.
- **Known lengths and indexing:** `Ctx.lens` holds the list places the
  context knows have at least n elements: in a case whose list pattern
  has n elements besides the star (the subject's variable is frozen
  then even when the pattern binds nothing), in an `if case`'s then
  branch for its list clauses (`Program.clause_lens`), and in the then
  branch of the new `if k < len(l):` (k 0 to 2; S_IFLEN is only a
  choice: an S_IF with `k < len(l)`, freezing l's variable there). R_INDEX
  reads `l[k]` (`.copy()` when owned and only Copyable) or `l[k].fN`
  (ImplicitlyCopyable fields), adding the variable to `Ctx.interior`.
  S_ISET (also a choice) assigns `l[k] = e` or `l[k].fN = e`, by name, an
  S_ASSIGN with an E_INDEX target: only where the variable was mutable
  when frozen, is from inside the innermost `try` or `comptime if`, and
  has no pattern's names in scope (FM takes them for snapshots; Mojo's
  would see the write); half the `if k < len(l):` branches begin with
  one. The evaluator's `read_place` and `write_place` take E_INDEX as a
  path step and raise on an index out of bounds. DECL_FUZZ_NO_INDEX=1
  turns them off. Statistics `index` and `index_set`.
- **`if case` and `guard`:** a quarter of the `case` clauses (half for
  the list kinds) are on a list: a place (frozen, as for unions; not in
  a `guard`, whose bindings outlive it) or a temporary. In a `guard`,
  list patterns bind no names by reference: elements are `_`, Int
  literal patterns or `var` names, stars `*_` (the bugs above; unless
  DECL_FUZZ_NO_GUARD_LIST_WORKAROUND=1).
- **DECL_FUZZ_LISTS=1** draws every program with the list kinds'
  weights. In 2,000 stage 2 programs with it (seed 14214) 968 have a
  List field, and at run time 54 field lists were matched in place (6
  programs), 50 `ref` names bound into lists (6), 1,554 elements read
  by index (38) and 154 assigned (14); without it, in 2,000 (seed
  14213), only 13 programs index a list at run time and one binds a
  `ref` name.

**Found by validation and the soak.**
- A list pattern can now be a tuple element. In a temporary tuple, a
  `var` name in it is "use of uninitialized value '(tuple element)'"
  (`case (_, [var b, *_]) = (1, l.copy())`, in `if case`, `match`
  and `guard`; also on 1.3.0.dev2026111316). This is #7767's family:
  a `var` moving part of a temporary while another pattern tests it.
  A plain name, or a tuple variable as the subject, compiles. The fix
  in the generator is that `tuple_var_workaround`'s `allow_var` now
  reaches the list's element patterns.
- In a soak of the committed generator (stage 2, mutants and near
  misses, 1,500 programs each, seeds from 15001), four generator
  bugs, each one program reported several times:
  - `Ctx.interior` only looked one way. A payload read through a name
    (`b2.value()`) followed by a holder of the variable the name points
    into (`at(w4.h)`, w4 holding `b3`) is "use of invalidated interior
    reference '__call_result_tmp__.f3["value"]'". `interior_hit` now
    checks both directions, and a temporary's `as` name is the
    `alias_of` of the pattern's other names
    (`{f3 = b2} as b3 = S0(...)`).
  - Inside a case of `comptime match n:`, Mojo knows n. A `comptime
    match n:` nested in it can then have cases dead to Mojo, such as
    `case _:` after `case 1 | 0:` inside `case 1:`, or `case 1:` inside
    the outer `case _:`. There, as in #7770's other dead branches,
    `where conforms_to(T, Tr2)` doesn't refine T ("'Tr0' value has no
    attribute 'K2'"). This doesn't happen with a different offset
    (`n + 1` inside `n`). The cases of a nested match on the same
    subject now hide the facts (`Program.cmatch_subjs`; lifted by
    DECL_FUZZ_NO_DEAD_WHERE_WORKAROUND=1).
  - The loop_move mutant moved a `for var bN in o:` loop's own
    variable. That variable is new on every iteration, so Mojo accepts
    the move (6 ACCEPTED). `loop_movable` now takes only variables
    declared before the loop.
  - A `match` case that an earlier unguarded case covers is dead to
    Mojo (`case {f1 = .k3(_)}:` then `case S0(f1=.k3(_)):`). Mojo
    warns "unreachable code after match case that always completes"
    when the later case has code to flag: an extra test (`.k3(_)` then
    `.k3(5)`) or a body that isn't `pass`. If the later case was the
    only place the `try` body raised X0, `except X0 __as e:` is
    unreachable, and reading a variable there is #7812's "use of
    uninitialized value '(expression temporary)'". Mojo's check is
    narrower than coverage: `case S0(f1=.k3(b)):` then `case S0(f0=1,
    f1=.k3(_)):` isn't flagged. The generator draws a case that an
    earlier unguarded one covers (`pat_covers`, which is conservative)
    like a constant `if`'s dead branch, without raise points
    (DECL_FUZZ_NO_COVERED_CASE_WORKAROUND=1 lifts it).
- Round 21 (seeds 14218-14222) and the soak's later runs, on the fixed
  build, found more. Three generator bugs:
  - loop_move also moved a `while case` loop's subject. The body
    reassigns it at its end, after `loop_movable` has looked (9 + 11
    ACCEPTED). The subject (`Ctx.wvar`) is now skipped too.
  - The hold_set mutant reassigned a holder of one name bound by a list
    pattern to a holder of another (`h2 = hold(b0.f0)` to
    `hold(b1.f0)`). The two share the list's origin, so the types are
    equal and Mojo accepts it (7 ACCEPTED). `Program.elem_names`
    records the names list patterns bind, and the mutant doesn't use
    one of them for another.
  - Assigning a whole `ref` name into an Optional's payload with a
    call that reads the payload, `b0 = x.m3(p1.f2.value(), ...)` with
    `case .Some(ref b0)` on `p1.f2`, is "aliasing values passed
    immutably to 'p0' argument and constructed as a result in 'm3'
    call". Mojo builds the result in b0's place, and its note says to
    introduce a temporary. This is intended: some-ref-copy is its
    `.copy()` instance. Now the value of such an assignment doesn't read
    the variable or its other names (`exclude_aliases`).

  **Found** (not filed, `mojo-bugs/unfiled/raises-conv-overload`): two
  overloads that differ in one parameter's convention (`p1: Res` and
  `var p1: Res`) are "ambiguous call" for a value argument when the
  `var` one raises and the two differ in anything else, such as
  `raises X1` with different return types, or only one raising. Without
  `raises`, or with both raising and returning the same type, the value
  picks the `var` one. This happens on 1.3.0.dev2026111905 too. The
  convention-only overloads (`conv_tie`) already raised as the original
  does; now a raising one also returns the original's type
  (DECL_FUZZ_NO_RAISES_OVERLOAD_WORKAROUND=1 lifts it).
- Round 22 (seeds 14233-14239) and the soak's near_2 found three more
  generator bugs, each one program:
  - `fresh_literals`, the workaround for #7828 (two cases of an Int
    `match` with the same literal), looked under one `as` name only.
    `case 9223372036854775807:` then `case 9223372036854775807 as b2
    as b3:` got through. With an `as` name on either case, a value that
    no case matches hits a trap: the program crashes, and at compile
    time `comptime` evaluation fails ("failed to fold operation
    hlcf.unreachable"), also on 1.3.0.dev2026111905. That is #7828's
    failure with a positive literal, which #7828 says works: the `as`
    makes the difference (not filed,
    `mojo-bugs/unfiled/dup-case-as`). `fresh_literals` now looks under
    every `as`.
  - `ref_writes` (`bN = e` at the start of a case body, through a
    `ref` name) missed the aliasing fix above: `b0 = g0(p0, pk0())`
    with `case {f4 = [ref b0, *_]}` on p0. `gen_reinit` now excludes the
    variable and its other names too.
  - A case with a constant guard (`case .None if (7 -
    4611686018427387904) < 1:`) is unguarded to Mojo, so a later
    `.None` case is dead, and its raises with it (#7812 in a handler
    only they reached). `pat_covers`'s earlier cases now include those
    with a constant guard.

**Validation.** Round 22 (seeds 14233-14239): 300 loop_move and 300
hold_set mutants, 1,200 stage 2 programs and 400 other mutants all OK;
397 of 400 near misses and 998 of 1,000 list programs OK (the three
bugs above). Round 23 (seeds 14241-14245), with those fixed: 400 near
misses, 1,000 list programs, 300 ref_payload near misses on lists, 600
stage 2 programs and 400 mutants, all OK. The soak ran 12 runs of 1,500
(stage 2, mutants and near misses, 18,000 programs, seeds from 15001)
alongside, on the builds of the day; everything it found is fixed
above, and its last three runs passed.

## List loops: `for bN in l`, `for ref`, `for var`

Probes on 1.3.0.dev2026113005 (List's iterator, `_ListIter`, holds a
pointer to l's buffer and the length at the start):
- **`for x in l:`** binds x as an immutable reference to each element
  (`x = 5`: "expression must be mutable in assignment"; `x^`:
  "expression does not designate a value with an origin"). A write
  `l[k] = e` or `l[k].f0 = e` in the body shows through x, in this
  iteration and the later ones (`for x in l: l[1] = R(7); print(x.v)`
  prints the new value on the second iteration).
- **`for ref x in l:`** is a mutable reference when l is mutable (`x +=
  1` writes the element), read-only over a read-only list ("expression
  must be mutable in assignment"). `for var x in l:` copies, only an
  ImplicitlyCopyable element ("cannot be implicitly copied" for a
  Copyable struct). Over a value (`for x in List[Res]([...]):`), the
  owning iterator gives each element: x is owned (`x^` compiles). All
  of it works at compile time too.
- **Aliasing:** `l[0] = x.copy()` in the body is "aliasing values
  passed immutably to 'self' argument and constructed as a result in
  'copy' call", for `for x` and `for ref x` alike (x may be l[0]), as
  for a `ref` name's assignment above; `l[0] = l[1].copy()`, `l[0] =
  Res(x.val)` and `l[0].val = x.val` compile.

**Found** (not filed, `mojo-bugs/unfiled/list-for-invalidation`): an
`l.append(e)` or a reassignment `l = List[Int](...)` in the body doesn't
invalidate x: its next use compiles and reads freed memory (`for x in
l: l.append(1); print(x)` prints 0, 2, 3), and so do the iterator's
remaining steps. A name a list pattern binds is "use of invalidated
interior reference" there, as expected. For a field, `for y in s.f1: s
= S(...); print(y)` is rejected, with an odd message ("field
's.f1._storage._alloc' destroyed out of the middle of a value"). Also
on 1.3.0.dev2026111905 and 1.3.0.dev2026111316. Found probing before
generating them.

In FM, a quarter of the `for` loops that aren't over an Optional (3/4
for the list kinds, which also draw more loops) are over a list
(S_FOR, target 4; `list_iterable`, unless DECL_FUZZ_NO_LIST_FOR=1):
- **The list:** half the time (two thirds for the list kinds) a list
  place (`list_places`; half of those a mutable one, if there's one),
  else a value (a temporary, a copy or a move), whose elements are
  values of their own (the name is in isa_ro: owned to Mojo, so no
  read-variable mutant takes it). For the list kinds, half the loops are over a
  new list, `var vN = List[E]([...])` just before the loop, since
  mutable list places are rare where loops are drawn.
- **In place:** `for bN` (read-only, V_READ), a third of the time `for
  ref bN` (V_MUT when the place is mutable to FM and Mojo, as a
  pattern's `ref` name, `ref_payload_ok`; else read-only, in isa_ro),
  and for an ImplicitlyCopyable element a third `for var bN` (a copy,
  V_OWNED). The name's `alias_of` is the list's variable, it's in
  `elem_names` (hold_set, see above), and in `Program.for_names`. The
  variable is frozen for the loop, so the body never appends to the
  list, reassigns it, moves it or passes it `mut` (the bug above); it
  knows the list has an element (`Ctx.lens`), and when the list was
  mutable, `l[k] = e` (S_ISET) may assign elements while the loop's
  name is in scope (`known_lens` doesn't count `for_names` as a
  pattern's snapshot names; the value of `l[k] = e` doesn't read
  them). Half the loops over a place that can be
  written begin with a write: `bN = e` through a writable `for ref`
  name (two thirds of the time, `ref_writes`), else `l[k] = e`, without
  moves (the next iteration would see them).
- **The evaluator:** a loop over a place reads the element at each
  iteration's start, the length taken at the loop's start. The loop's
  name is an alias of element i (`aliases`, so `for ref` writes go
  back into the list, as a pattern's `ref` name) and a list loop alias
  (`Program.loop_aliases`, saved across calls and cut back when the body
  raises): after every write to a variable, `write_place` refreshes the
  names from their lists, so they see `l[k] = e`. Statistics
  `list_for` (iterations over a place) and `list_for_ref` (writes
  through a `for ref` name).
- The read-variable mutants (assign_read, mut_read, move_read) may take
  a read-only loop name as they take any read local.

**Found by validation** (rounds 26 and 27, seeds 14271-14285), all
generator bugs:
- `l[0] = bN.copy()` with bN a loop name into l: the aliasing above
  (7 reports of 3 programs). `index_set_stmt`'s value no longer reads names into l.
- A loop over a value: its name is owned to Mojo, so a move_read
  mutant's `b1^` compiled (3 WRONG_LINE, one program). It's in isa_ro now. The
  Optional loops (`for bN in o:`, "More of Optional") had the same
  bug, unseen until a round of read mutants: an Optional loop's name
  is immutable but owned, over a place too (`for b in o: var x = b^`
  compiles; 7 ACCEPTED). Their names are in isa_ro too.
- Iterating a mutable list takes it `mut` (`__iter__(ref self)`), so a
  pattern's names into it are invalidated: `case [a, *_]: for x in l:
  ...; print(a)` is "use of invalidated interior reference
  'l["element"]'" (over a read-only list it compiles; nested loops over
  one list do too). Found as `for b9 in b7.f0:` over a temporary's `as`
  name, mutable to Mojo (5 near misses, 3 programs). `list_iterable` leaves out a
  list a pattern's names refer into.
- From the step before: a holder of a list place (`hold(p0.f3_ref())`)
  while a pattern's names refer into the list, in a `comptime if`. FM
  makes outside variables read-only there, so `freeze` didn't put the
  `mut` parameter p0 in isa_ro, and `list_frozen` missed it (5
  reports of 2 programs). It now also checks `Ctx.frozen`.
- A stage 2 program (1 in 600) hit #7835 through an argument:
  `g0[3, (Self if (-1 + 0) < Self.n - 1 else S1)](..., self)`, a `var`
  parameter whose type is a type parameter bound to a conditional type,
  in a method whose `where` decides it, is "cannot implicitly convert
  'V0[n]' value to 'V0[n]'"; `self.copy()` compiles. The
  `.copy()` workaround for returns (DECL_FUZZ_NO_COND_COPY_WORKAROUND)
  now covers `var` arguments of a conditional type too.

**Validation.** Smoke rounds 24 and 25 (seeds 14251-14264, 1,800
programs, all OK) showed list loops over places were rare and never
began with a write, hence the new lists before loops and the leading
writes. Rounds 26 and 27 (seeds 14271-14285) found the bugs above. Round
28 (seeds 14291-14296), with them fixed, was all OK: 1,500 programs with
list loops (DECL_FUZZ_LISTS=1; at run time 547 iterations over a list
place in 101 programs, 255 writes through a `for ref` name in 18, 454
element writes in 77), 400 read-variable mutants, 400 near misses and
400 mutants of all kinds, 600 stage 2 programs and 600 list programs.

## Element bindings: `ref rN = l[k]`

Probes on 1.3.0.dev2026113005 (`List.__getitem__` returns `ref[self]`):
- `ref r = l[0]` binds the element. Writes to the list's elements show
  through it (`l[0] = R(9, 9)`, `l[1].v = 8`), and it writes the element
  when l is mutable (`r = e`, `r.v = e`, `r += 1` for an Int).
- No aliasing error for `r = l[1].copy()`, `r = g(l[1])`, `r = g(r)`,
  `l[1] = r.copy()`, `r.v = g(l[0]).v` (unlike `l[0] = x.copy()` with x
  a loop's name, above). Two bindings of one element, `ref t = r`,
  reading `len(l)` and other elements, copying the list, and matching it
  (`match l:`, `if case [ref a, *_] = l:` writing through a) are fine.
- Like a pattern's names, it's invalidated by an append or a
  reassignment of l, and by iterating l (`for x in l:` takes l `mut`):
  its next use is "use of invalidated interior reference
  'l["element"]'". After a move of l, it's "use of uninitialized value
  'l'".

**Found** (not a fuzzer finding; not filed,
`mojo-bugs/unfiled/negative-index-crash`): a slip in the generator's own
source, `ctx.eref_names[-1]`, made `mojo build` of decl_fuzz segfault
instead of reporting the error a small program gets ("function
instantiation failed"). Not reduced.

In FM, `ref rN = l[k]` (S_EREF, an S_REF with a = 7; `eref_stmt`,
unless DECL_FUZZ_NO_ELEM_REF=1) is a choice where the context knows a
list place's length (`known_lens`, so k is in bounds; twice the weight
for the list kinds). Like the other `ref` bindings it's another
spelling of a place, here the element: `Ctx.eref_names`,
`eref_place` (q * 8 + k) and `eref_depth` hold the bindings in scope
(dropped with the others, `drop_refs`). Index reads (`index_read`) and
element writes (`index_set_stmt`) of that element are spelled `rN` (or
`rN.fN`) half the time; the expression is still an E_INDEX, so the
evaluator needs nothing new. The list is frozen while its length is
known, so nothing appends to it, reassigns it or moves it, and
`list_iterable` leaves out a list with an element binding. Since index
reads and writes are rare, half the bindings are followed by a use: a
write through it when the element can be written (`known_lens`,
write), else `var vN = rN` (`.copy()` for an element that isn't
ImplicitlyCopyable). Statistics `elem_ref` (bindings run) and
`elem_ref_use` (reads and writes through one; the evaluator tells them
by the E_INDEX's text). In 1,000 programs with DECL_FUZZ_LISTS=1 (seed
14315), 47 run a binding (139 times) and 24 read or write through one
(132 times).

| Kind | What | Mojo's error, or why it's valid |
|---|---|---|
| eref_inval | right after `ref rN = l[k]` on a list that can be written, `l.append(e)`, then `_use(rN)` (both marked) | use of invalidated interior reference 'l["element"]' |

**Validation.** Smoke rounds 29 and 30 (seeds 14302-14314, 2,400
programs, all OK; the first showed bindings were rarely used, hence the
use after half of them). Round 31 (seeds 14321-14326): 2,000 programs
with a binding (filter `build/only_eref.sh`; at run time 756 bindings
in 51 programs, 1,077 reads and writes through one in 38), 600 with list
loops, 600 stage 2 programs, 400 mutants, 400 near misses and 600 list
programs, all OK but for 5 UNBALANCED reports of 2 programs, at -O3
only, with nothing of this step.
Round 32 (seeds 14341-14343): 137 eref_inval mutants (the other drawn
programs had no chance for it and were discarded), 600 programs with a
binding and 400 mutants of all kinds, all OK.

**Found** (not filed, `mojo-bugs/unfiled/o3-union-tuple-leak`): at -O3
(and the default level), not at -O0, a `Res` is never destroyed in
`var (b0, b1) = ((U1.k1(Optional[S0](S0(7, Res(7)))) if a > 0 else
U1.k1(Optional[S0](None))), S1(S0(a, Res(1))))` in a `try`, where S1's
raising constructor makes a temporary `S0(p0.f0, Res(5))` and S1 has
two fields of a payload-less union. Each of those is needed. The
reduced program from round 31; the other one wasn't kept. No
workaround yet (2 programs in 2,000).

## Indexes that aren't literals

Probes on 1.3.0.dev2026113005: `List.__getitem__` has an overload for
an IntLiteral, which a literal index takes (with a `comptime assert`
against a negative one), one for an Int and one for `Some[Indexer]`;
every other index goes through the Int one, which checks bounds at run
time (and aborts). All of these compile and run as expected, with no
aliasing error: `l[x & 1]` and `l[len(l) - 1]` read and written,
`s.f1[s.f0 & 1] = e` (the index reads another field of the variable
written), `l[l[0] & 1] = e`, `l[r & 1] = e` and `l[r] = e` with r a
`ref` binding of an element of l, `l[b] = e` and `l[b & 1] = e` in `for
b in l:` (b a reference into l: an Int index is passed by value), and
`for i in range(len(l)): l[i] = l[i] + 1`. In `l[x & 1] = inc(x)`, the
index is evaluated before the value.

In FM, the index of an element read or written (`index_read`,
`index_set_stmt`; not of a `ref rN = l[k]` binding, which stays a
literal) is, half the time unless DECL_FUZZ_NO_INDEX_EXPR=1, an Int
expression known to be in bounds (`index_expr`), where the context knows
l has at least n elements (`known_lens`):
- `len(l) - j`, 0 < j <= n: l is frozen while its length is known.
- `p & m`, 0 <= m < n, p an Int place (a variable, a field of one, or an
  element of an Int list known to have it, `l2[k]` or `l2[k].fN`): 0 to
  m whatever p's sign (two's complement, as Mojo's `&`).
- `iN` in a `for iN in range(len(l)):` loop: a quarter of the counted
  `for` loops (half for the list kinds) are over a list place's length,
  with l frozen in the body, which knows l has an element (`Ctx.lens`,
  writable when l is) and its index variable (`Ctx.range_ix`,
  `range_place`, dropped with the loop's scope). There, an index of l is
  `iN` at least half the time (a literal a quarter).

The E_INDEX gets the expression as a second child (its `a` -1). Only
places, literals, `len`, `-` and `&`: the evaluator reads it with
`index_value` (`read_place`, so also in `write_place`, which has no
type arguments) after the value assigned, where Mojo reads it before;
so `index_set_stmt` keeps the variables it reads (and names into them,
or into what they're names into) out of the value (but not the list's
own variable, which the value can't change: it's frozen). The loop's
count is the E_LEN in the S_FOR's e (-1 for a literal count, s.a), read
at the start. Statistics `index_expr` (element reads and writes at such
an index) and `range_len` (iterations of `range(len(l))` loops); filter
`build/only_ix.sh`. In 300 programs with DECL_FUZZ_LISTS=1 (seed 14351,
generation only), 92 reads and writes at such an index in 7 programs,
54 iterations of a `range(len(l))` loop in 6.

No mutant: a negative literal index (the IntLiteral overload's `comptime
assert`) is the one compile-time error near here, and it's the trigger
of negative-index-crash.

**Validation.** Round 33 (seeds 14351-14356): 1,500 programs with
such an index or loop (filter `build/only_ix.sh`; at run time 1,020
reads and writes at such an index in 46 programs, 10 iterations of a
`range(len(l))` loop in 5), 400 programs with an element binding, 600
stage 2 programs, 400 mutants, 400 near misses and 600 list programs,
all OK but for 6 BUILD_FAIL reports of one program, of the compile-time
twin, with nothing of this step: the bug below.
Round 34 (seeds 14361-14364), with the workaround below: 1,500 programs
with such an index or loop (694 reads and writes at such an index in 43
programs, 12 loop iterations in 2), 400 stage 2 programs, 400 mutants
and 400 near misses, all OK.

**Found** (not filed, `mojo-bugs/unfiled/tuple-var-early-destroy`): a
`var` name bound out of a temporary tuple by a case pattern is destroyed
after its last direct use, before a reference into it is read: in `if
case (var b1, var b2) = (List[R]([R(a)]), 0): return b1[0].v`, the
read is of the freed buffer (0, or garbage for a `List[Int]`, at -O0 and
-O3; "accessing memory that was freed" at compile time). Accessors,
`ref` bindings, `value()` and loops do the same, but only a list's
freed heap buffer shows. Not a regression (also on 1.3.0.dev2026111316);
it looks like #7767's family (the pieces share the tuple's origin). The
workaround: `list_places` leaves out such variables (they already left
out their fields), so nothing indexes, iterates or matches them
(DECL_FUZZ_NO_TUPLE_LIST_WORKAROUND=1 lifts it).

## Lists of lists

Probes on 1.3.0.dev2026113005, `l: List[List[Int]]`:
- **What works:** `l[k][j]` read and written, `l[k].append(e)`, `len(l[k])`,
  `ref r = l[k]` and `ref r = l[k][j]`, `for ref x in l: x.append(e)`,
  `match l[k]:`, `if case [_, b] = l[k]:`, list fields of such types
  (`s.f1[0][0] = e`), and copies. `for var x in l` is "cannot be implicitly
  copied" (the element is only Copyable).
- **One origin for the elements:** Mojo gives all of l's elements one
  origin, `l["element"]`, and their elements `l["element"]["element"]`.
  `f(l[0], l[1])` with a `mut` first parameter is "aliasing values passed
  mutably ... and passed immutably". `l[0] = g(l)`, g returning a
  `List[Int]`, is "aliasing values passed immutably to 'l' argument and
  constructed as a result in 'g' call". `ls[0] = h(ls)` on a `List[S]` is
  the same error, which FM could already draw. `l[0] = l[1].copy()`,
  `l[0][0] = gi(l)` (an Int result), `l[0].append(gi(l))` and `l[0] =
  r.copy()` through `ref r = l[1]` are fine.
- **Invalidation:** `ref r = l[0][0]` is invalidated by an append to any
  element, `l[1].append(e)` too ("use of invalidated interior reference
  'l["element"]["element"]'"). `ref r = l[0]` survives `l[0].append(e)`
  and `l[1].append(e)`, and sees them. A name a list pattern binds into l
  (`case [a, *_]`) sees `l[0].append(e)`. `for b in l[0]:` with
  `l[1].append(e)` in its body compiles and runs fine. With `l[0].append(e)`
  instead, it's list-for-invalidation.
- **Int elements:** names into an Int element alias nothing: `f(a2, c)`,
  with c an Int name into a and a2 a `ref` name into l, compiles (an Int
  argument is a copy).

In FM, unless DECL_FUZZ_NO_NESTED_LISTS=1:
- **Types:** a list type may be over an earlier list type (`List[List[Int]]`,
  rarely deeper). This applies to a quarter of the top-level list types
  (half for the list kinds, which draw up to three) and to a quarter of
  the List fields' types (half). Values, copies, appends, element reads
  and writes, element bindings, loops and patterns work on them unchanged.
  The element patterns are `_` and names: a list pattern for an element is
  #7844. Names that loops and patterns bind into such a list are list
  places themselves.
- **Element places:** where the context knows list place l has more than k
  elements (`known_lens`), `l[k]` is a list place too. Its code is the
  list's plus `(k + 1) * ELEM_Q`, decoded by `qv`, `qf`, `qk` and `qbase`.
  It's spelled by `lplace_expr` and `lplace_spell` (half the time through
  a `ref rN = l[k]` binding). One level only: not an element's elements.
  Element places reach everything list places reach: `len(l[k])`, `if j <
  len(l[k]):` (and then `l[k][j]`, read, written, bound with `ref`, at
  an index that isn't a literal), `match l[k]:`, `if case`, `for bN in
  l[k]:` and `for iN in range(len(l[k])):`. l is frozen already, so
  `ref` names into `l[k]` are mutable exactly when l's elements can be
  assigned (`lplace_wr`), and the same goes for an element place's
  `Ctx.lens` entries.
- **Appends to an element:** `l[k].append(e)` (`append_stmt`,
  `elem_appends`) goes where l's elements can be assigned. Neither it nor
  `l[k] = e` goes where the context knows the length of a list inside l's
  elements (`inner_known`): `l[k] = e` may shorten it, and a loop over it
  would be left dangling. An append also needs no `ref rN = l[k2][j]`
  binding in scope (the invalidation above).
- **Names into names:** a pattern on a loop's name over a list of lists
  binds names into a name. `alias_root` and `alias_under` follow
  `Ctx.alias_of` to the end, and these all compare root variables:
  `aliased`, `alias_used`, `exclude_aliases`, `interior_hit`, the check
  that no pattern's name (an FM snapshot) sees an element write
  (`names_into`, in `known_lens`), and `list_iterable`'s check.
- **No aliasing in element assignments:** the value assigned to `l[k] = e`
  of a type that isn't ImplicitlyCopyable doesn't read l, except as
  another element's copy, `l[j].copy()`, which half of those assignments
  are.
- **Coverage:** drawn lists are short (0 to 3 elements), so `if 2 <
  len(l):` over a list of lists is rarely true at run time. A third of
  the list kinds' `if k < len(l):` statements are `nested_list_stmt`: a new
  `var vN = List[List[E]]([...])` of three elements of three, then `if k
  < len(vN):`, which begins with `if j < len(vN[k]):`. An `if k <
  len(l):` over a list of lists otherwise begins with one half the time,
  and list places are drawn to be elements, or lists of lists, half the
  time there's one (`pick_lplace`).
- **Statistics and filter:** statistics `list_list` (lists of lists
  built), `nested_index` (reads and writes of `l[k][j]`) and
  `elem_append`. Filter `build/only_nested.sh`. In 1,000 programs with
  DECL_FUZZ_LISTS=1 (seed 14374, generation only), 489 have a list of
  lists. 3,937 were built at run time (251 programs), with 939 reads and
  writes of `l[k][j]` (6 programs) and 772 appends to an element (43).
- **Mutants:** eref_inval now also binds `ref rN = l[k][j]` and appends
  to any element `l[k2]` (Mojo's one origin) before the use.

**Validation.** All rounds ran with DECL_FUZZ_LISTS=1:
- Round 35 (seed 14381): 600 programs, the oracle on those with a list of
  lists (filter `build/only_nested.sh`), all OK. At run time, though, no
  `l[k][j]` and no append to an element ran, hence `nested_list_stmt`.
- Round 36 (seeds 14391-14394): 1,000 such programs (1,309 lists of lists
  built in 199 programs, 10 reads and writes of `l[k][j]` in 2), 400
  stage 2 programs, 400 mutants and 400 near misses (126 `l[k][j]` in 7),
  all OK.
- Round 37 (seeds 14401-14403): 3,000 programs, the oracle on those with
  `l[k][j]` or `l[k].append(e)` (filter `build/only_nested2.sh`; 335 reads
  and writes of `l[k][j]` in 16 programs, 412 appends to an element in
  34), 70 eref_inval mutants, and 1,000 more programs with a list of lists,
  all OK.

No new Mojo bug.

## Span parameters

Probes on 1.3.0.dev2026113005:
- **What works:** a parameter `p: Span[E, _]` (its origin inferred)
  takes, by implicit conversion, a list (`f(l)`, `f(s.f1)`, `f(l[0])` for
  a list of lists), `Span(l)`, a temporary list (`f(List[Int]([4]))`), a
  slice `l[1:]` or `l[0:2]` (a Span of l's elements, origin
  `l["element"]`), a list pattern's `*mid` view, or another Span. In the
  body there are `len(p)`, `p[k]`, `for x in p:` and `for ref x in p:`,
  slices `p[1:]`, `match p:` with list patterns, and `ref r = p[0]`.
- **Mutable spans:** `p: Span[mut=True, E, _]` writes through, `p[0] = e`,
  and takes a mutable list (`g(l)`), a mutable Span or slice, or `*mid`
  of a mutable list. A read-only list or a temporary is "value passed to
  'p' cannot be converted from 'List[Int]' to 'Span[Int, p.origin]', it
  depends on an unresolved parameter". `q[0] = e` through a read-only
  span is "expression must be mutable in assignment".
- **Inferred mutability:** `Span[E, _]` infers `mut` from its argument as
  well as its origin. A mutable list makes it a mutable span, a mutable
  borrow: `f(l)` invalidates a list pattern's names and `ref r = l[0]`, and
  `k(l, l)` with `k(a: List[Int], p: Span[Int, _])` is an aliasing error.
  (Round 38 found one program with this: `g0(..., p1=b1, p2=b1.f2)`.)
  `ImmSpan[E, _]` is a read: none of those errors. The body of either
  can't write through it ("expression must be mutable").
- **Origins:** a mutable span of l passed beside l is "aliasing values
  passed immutably to 'a' argument and passed mutably to 's' argument ...
  memory accessed through reference embedded in value of type
  'Span[Int, origin_of(l)]'". Passing l to a mutable span invalidates the
  names a list pattern bound into l. A `var s = Span(l)` local acts like
  a holder with a mutable origin: reading it invalidates `ref r = l[0]`,
  even within one call's arguments (`print(l[1], len(s))`). Reassigning
  it to another list's span is "cannot implicitly convert". In a body,
  reading p doesn't invalidate the references taken from p.

In FM, unless DECL_FUZZ_NO_SPANS=1 (or DECL_FUZZ_NO_LISTS=1):
- **Parameters:** a quarter of the non-generic functions (half for the
  list kinds; an eighth as many generic ones) take a last parameter `pN`
  over a list type's element type E. It's `Span[mut=True, E, _]` a third of
  the time (half for the list kinds); the others are `ImmSpan[E, _]` or
  `Span[E, _]`, half each. The type is SPAN (as for `*name` views), with
  MSPAN or ISPAN added to the tid (`span_of`, `span_mut`, `span_imm`).
  Such functions get no overloads, and the parameter no default.
- **Arguments:** a read-only span's argument (`span_arg`, the only rule for
  SPAN) is one of:
  - a list place over E, by name, or `Span(l)`;
  - a span variable;
  - a slice, `x[lo:hi]` or `x[lo:]`, within a length the context knows
    (else `x[0:]` or `x[0:0]`; E_SLICE);
  - a value of a list type over E.

  For `Span[E, _]`, a place (or slice of one) is borrowed as for a `mut`
  argument (`span_borrow_ok`, `span_borrow`). Its root variable must be
  unused so far in the statement, and no pattern's name or element binding
  may refer into it; after it, the variable is excluded from the rest of
  the statement. An `ImmSpan` argument is a read.
  A mutable span's parameter is CONV_MUT to its callers only (no `mut`
  in the text). So the call goes at a statement's root, and `take_place`
  takes the argument from `span_places`: a mutable list place over E (or
  a mutable Span parameter) that no pattern's name (`names_into`) or
  element binding refers into. The evaluator copies it in and writes it
  back, as for `mut` arguments; a whole list's length is the span's.
- **Bodies:** span variables (parameters and `*name` views) are list places
  (`list_places`). They get `len`, `if k < len(p):`, `p[k]` (also at an
  index that isn't a literal), `ref rN = p[k]`, `for` loops (`for ref`
  writing through a mutable one), `for iN in range(len(p))`, `match` and
  `if case` with list patterns (`ref` names into a mutable one), slices as
  arguments, and, over lists of lists, element places `p[k]`. A mutable
  span parameter's elements can be assigned (`lplace_wr`, `span_param`;
  a view's can't). A span is never appended to.
- **Inside a span's elements:** in a `Span[mut=True, ...]` or `Span[E, _]`
  parameter p (not an `ImmSpan`), a use of p invalidates the references
  into its elements' own lists: `print(p[0][0], len(p))`, `ref r =
  p[0][0]` or `ref r = a[0]` (a a name into p) followed by `len(p)` are
  "use of invalidated interior reference 'p.origin._mlir_origin["element"]'".
  This is the holder rule one level down. A loop over `p[0]` with `len(p)`
  in its body compiles (the list-for-invalidation family). Round 39 found
  it (`_ = S0(p3[0][p3[0][0] & 0], len(p3))`). So `list_places` gives no
  places inside such a span's elements (`span_interior`): no element
  places `p[k]`, and no list or list field of a name into p.
- **Calls:** for the list kinds, call statements (`_ = gN(...)`, S_EXPR)
  also call the non-generic functions with a Span parameter (`span_calls`,
  `Program.span_call`). Half the time, and always without a place, a new
  `var vN = List[E]([e, e, e])` comes first for a mutable span. A function
  with a mutable span parameter begins half the time with `if 0 <
  len(pN):` and an element write (`iflen_statement`, write). Otherwise
  the functions with a mutable span were almost never called.
- **The checksum:** writes through a span change no length. So the
  checksum now also adds a `List[Int]` variable's sum, `_lsum(vN)` (a
  prelude function; E_LSUM). Element writes of earlier steps show there
  too.
- **Views:** `*name` views are lists to the evaluator now (tag -7), so
  indexing, loops and patterns over them work.
- **Mutants:**
  - mut_read: a read-only list for a mutable span. read_places gives
    lists over E for a mutable span type.
  - type: no list over E, which converts.
  - span_ro (new): `p[j] = e` through a read-only span parameter, at the
    start of an `if k < len(p):` branch ("expression must be mutable in
    assignment").
- **Statistics and filter:** statistics `span_arg` (arguments for a Span
  parameter), `span_write` (element writes through a span) and `slice`.
  Filter `build/only_span.sh`.

**Validation.** All rounds ran with DECL_FUZZ_LISTS=1 except the stage 2
runs:
- Round 38 (seeds 14421-14426): 1,500 programs with a Span parameter
  (filter `build/only_span.sh`), all OK but 4 BUILD_FAIL reports of one
  program: the inferred mutability above. 300 span_ro, 300 mut_read and
  type mutants, 400 stage 2 programs, 400 mutants and 400 near misses
  were all OK.
- Round 39 (seeds 14441-14446), with `ImmSpan` and the borrows: 2,000 span
  programs (837 span arguments in 124 programs, 875 writes through a span
  in 32), all OK but one program: the span interior rule above. The
  mutants, stage 2 programs and near misses were all OK.
- Round 40 (seeds 14451-14454), with `span_interior`: 2,000 span programs
  (1,012 span arguments in 113 programs, 150 writes through a span in
  13), 500 programs with a list of lists, 63 span_ro mutants and 400 near
  misses, all OK.

**Found** (not filed, `mojo-bugs/unfiled/span-append-dangling`): `var s =
Span(l)` takes l's origin, not its buffer's, so `l.append(e)` doesn't
invalidate s. Its next read is of the freed buffer: `400` for a sum of
four elements whose right total is 10. This is also on
1.3.0.dev2026111905 and 1.3.0.dev2026111316, and the stdlib's Span
constructor has a TODO about it. list-for-invalidation is its sibling.
FM binds no Span locals (`*name` views come with their list frozen).

## `for var bN` over elements that aren't ImplicitlyCopyable

Probes on 1.3.0.dev2026113005, S a struct that is only Copyable:
- **Over a place:** `for var x in l:` over a `List[S]` is "value of type
  '_ListIter[S, origin_of(l)].Element' cannot be implicitly copied, it
  does not conform to 'ImplicitlyCopyable'", at the list. A field
  (`st.f1`), a `Span(l)` (`_SpanIter`), a `List[List[Int]]` and a list of
  Res give the same error.
- **Over a value:** `for var x in List[S]([...]):` compiles. List's owning
  iterator gives each element owned. So does `for var x in l^:`.

In FM:
- **Mutant for_var:** a loop `for bN in l:` over a list place whose
  elements aren't ImplicitlyCopyable becomes `for var bN in l:`
  (`list_iterable`, the list marked). Until now `for var` went only with
  ImplicitlyCopyable elements.
- **Near miss for_var_value:** the same over a list value (a copy, a move or
  a temporary).
- **Valid programs:** a third of the other loops over a value are `for var
  bN`. Such a name is owned and mutable to FM too (not in `isa_ro`), so
  the body can assign or move it.

**Validation.** Round 41 (seeds 14461-14464, DECL_FUZZ_LISTS=1 but for
stage 2): 149 for_var mutants (the others drew no loop to mutate, and
were dropped) and 72 for_var_value near misses, 600 programs with a
loop over a list or an Optional (filter `build/only_lfor.sh`; 384
iterations of list loops in 53 programs) and 400 stage 2 programs, all
OK.

## More of spans: mutable slices, Span locals, span_inval

Probes on 1.3.0.dev2026113005 (`g(p: Span[mut=True, Int, _])`, `h(p:
Span[Int, _])`, `imm(p: ImmSpan[Int, _])`):
- **Mutable slices:** `g(l[1:])`, `g(l[0:2])`, `g(s.f1[1:])` and
  `g(Span(l))` write through to l. `k(l, l[1:])` with `k(a: List[Int],
  p: Span[mut=True, Int, _])` is an aliasing error.
- **Names into l:** with `ref r = l[0]` or a list pattern's name (also
  one bound without `ref`) live, `g(l)`, `h(l)` and `g(Span(l))` are
  "use of invalidated interior reference 'l["element"]'" at the name's
  next use. So is `imm(Span(l))`: `Span(l)` of a mutable l is a mutable
  borrow even for an `ImmSpan` (FM's `span_arg` allowed that; it doesn't
  now). A slice doesn't invalidate them: `g(l[1:])`, `h(l[1:])` and
  `g(st.f1[0:])` leave `r` valid, and it sees the write.
- **Span locals:** `var s = Span(l)` and `var s = l[1:]` are views. Writes
  through s show in l, writes to l show in s, and `var u = s` aliases
  them. A read-only l's Span is immutable ("expression must be mutable
  in assignment"). With s live, `ref r = s[0]`, then `len(s)`, then `r`
  compiles, and so do `print(l[0])`, `l[1] = 4` and `g(s)`. But `g(s)`
  invalidates a slice local `s2 = l[1:]`, and `var s = Span(l)` and then
  `len(s)` in a case whose names point into l invalidate the names.

In FM (unless DECL_FUZZ_NO_SPANS=1):
- **Mutable slices** (unless DECL_FUZZ_NO_MUT_SLICES=1): half of a
  mutable Span parameter's arguments (take_place) are a slice of the
  place, `x[lo:hi]` or `x[lo:]` within a length the context knows (else
  `x[0:]` or `x[0:0]`), and a quarter of those `Span(x)`. The evaluator
  evaluates the slice and writes its elements back into x from lo on
  (write_place of E_SLICE). Statistic `mut_slice`.
- **Span locals** (S_SPANL, span_local_stmt; unless
  DECL_FUZZ_NO_SPAN_LOCALS=1): `var vN = Span(l)` or `var vN =
  l[lo:hi]` (or a slice of a span variable) for a list place l that no
  other name or element binding points into. vN is a span variable to
  the end of its block (list_places: `len`, `l[k]`, loops, patterns,
  arguments). It's read-only to FM (in isa_ro, so that no mut_read or
  span_ro mutant takes it), and a name into l's root variable
  (Ctx.alias_of). The root is frozen while vN is in scope, and thawed
  at the end of its block (span_thaw; Ctx.sl_var), so that nothing
  appends to l (span-append-dangling) or writes it (FM's vN is a
  snapshot). While another name or element binding points into the
  root, vN isn't used (span_local_blocked). Statistic `span_local`.
- **Mutant span_inval:** after `ref rN = l[k]` on a mutable list (or at
  the start of a case whose list pattern bound names into a mutable l),
  a call passing l, or `Span(l)`, for a mutable or inferred Span
  parameter (span_force_call: Program.span_force makes take_place or
  span_arg take it), then a use of the name. Both lines are marked.
- **Near miss slice_live:** the same with a slice of l, `l[lo:hi]`,
  after `ref rN = l[k]`. It compiles and runs, and rN sees the writes.
- For both, every non-generic function gets a Span parameter, none an
  `ImmSpan`, `if k < len(l):` bodies begin with `ref rN = l[k]`, and
  every chance is taken: otherwise few programs have one.
- **Found on the way:** a `Span[E, _]` argument drawn as a value of a list
  type could be a place (`self.f2[0] < g2(..., p1=self.f2)`, an element
  reference invalidated by the borrow). It's drawn owned now (`.copy()`
  or a move).
- **Mutable slices and assignments:** no slice of a place in the root
  variable an assignment's value goes to is borrowed mutably there
  (`slice_ok`, Program.assign_root): `x = g(x[0:])` is "aliasing values
  passed mutably to 'p' argument and constructed as a result in 'g'
  call", though `x = g(x)` and `x = g(Span(x))` compile. Recorded as
  `mojo-bugs/unfiled/slice-result-alias` (on all three nightlies;
  DECL_FUZZ_NO_SLICE_ASSIGN_WORKAROUND=1 lifts the workaround).
- **The forced call's other arguments** don't use l
  (span_force_call excludes its root variable): `g2(..., p1=v4,
  p2=v4[0:])` is an aliasing error.
- **Writes to a tuple pattern's `var` names** go by name only (`spell`):
  `if case (var a, var b) = (p.copy(), p.f.copy()):` then `a.f_ref() =
  List[Int]()` is a double free (the variable is destroyed after the
  accessor call). It's in tuple-var-early-destroy's family, and recorded
  there (`write.mojo`).
- Filter `build/only_span2.sh`.

**Validation.** All with DECL_FUZZ_LISTS=1 but for stage 2. Programs with
a span_inval or slice_live are rare (about 1 in 70 drawn), so a run of
300 stops after 30 to 90 of them.
- Round 42 (seeds 14481-14486): 1,500 Span programs (filter
  `only_span2.sh`), 300 other list mutants (mut_read, span_ro, type,
  alias, eref_inval, list_inval), 400 near misses and 400 stage 2
  programs, all OK. Round 42b (14491-14503) found the slice and
  assignment rule above (3 WRONG_LINE reports of one span_inval mutant).
- Round 43 (14493, 14501-14513, 14521): 249 span_inval mutants, all
  rejected on the marked lines; 1,499 of 1,500 Span programs OK, and 6
  BUILD_FAIL reports of one slice_live near miss: the forced call and
  the tuple pattern's write above.
- Round 44 (14513-14552): 161 span_inval mutants and 244 slice_live near
  misses; 2,000 Span programs (1,023 Span locals bound in 171 programs,
  737 slices in 136, 19 mutable slices written back in 8, 844 Span
  arguments in 80); 400 mutants of every kind. All OK. Its 400 stage 2
  programs didn't run: Claude Code stopped the run when the machine ran
  low on memory (another program used 12 GB).
- Round 45 (14553-14564), after the commit: round 44's 400 stage 2
  programs, 1,500 stage 2 programs with lists, 1,000 mutants of every
  kind, 1,000 near misses of every kind and 2,000 Span programs. All OK
  but one near miss (3 BUILD_TIMEOUT reports of one ref_reinit program).
  The compiler hangs on a field written in a loop before a call that may
  raise, then written again after the loop (`for ...: s.x = 1;
  may_raise()` then `s.x = 2`). Here it was a holder's field
  (`w0.h = w0.h`) in an uncalled generic function. Recorded as
  `mojo-bugs/unfiled/loop-raise-field-hang` (on all three nightlies).

**The loop-raise-field-hang workaround.** Probes narrowed the hang: it
needs a local variable (not a `mut` parameter or `self`), a plain
assignment to the same field in the loop and after it (not an append,
element set, accessor write or `mut` argument, and not under an `if`),
and a raise that can leave the function (a `try` inside the loop, or
around the loop and the later write, prevents it). The generator keeps
a broader rule: in a function that raises, a field a loop assigns isn't
assigned again after the loop. Ctx.lf_loop records the fields assigned
in loops (`x.f = e` in try_stmt, a partial move's reassignment, a
wrapper holder's `wN.h = ...` in hset_stmt), keyed by name and field.
At a loop's end, lf_block_since moves the ones the loop assigned into
Ctx.lf_block, and lf_blocked keeps them out of those three statements'
targets. DECL_FUZZ_NO_LOOP_FIELD_WORKAROUND=1 lifts it; stat
loop_field counts the fields blocked.

- Round 46 (14563, 14571-14573): the near misses of seed 14563 again
  (1,000, all OK, no timeout), 1,500 stage 2 programs, 1,000 mutants of
  every kind and 1,500 stage 2 programs with lists. The workaround
  blocked 36 fields in 31 programs. One GEN_ERROR in stage 2 (seed
  14571): "evaluator: read of a moved variable (p1)", in a program the
  workaround doesn't change (the same with it lifted).

**An evaluator bug: a pack's method calls saw the caller's payload
names.** In that program a `match p1:` case binds `ref b1`, and its
guard calls a pack function, `pk0(S1.make1(7))`, whose body calls
`.m1()` on each argument. The evaluator keeps a pattern's `ref` names
as aliases, frame slot to place, and `call` gives every callee empty
alias tables, but pack_eval called the method itself (call_method)
with the caller's tables. In `m1`, the slot of its local `v2` was b1's
slot in the caller, so `v2.append(-1)` went to "p1's payload", read in
`m1`'s frame: slot 1 there was `m1`'s moved `v0`, hence "read of a
moved variable (p1)". Where the slot held a live value, the evaluator
would have read or written the wrong variable without an error, and
the run would have reported a wrong expected output. Now pack_eval
saves the alias tables, clears them for the method and restores them
after, as `call` does. Seed 14571 gives the same program, now OK under
the oracle. Filter `build/only_packref.sh`: programs that call a pack
function with arguments and bind a `ref` name in a pattern.

- Round 47 (14585-14586), after the fix: 30,000 programs generated and
  evaluated without the oracle (seeds 14581-14584, every kind), with no
  GEN_ERROR. Then two runs of 3,000 through `only_packref.sh`, stage 2
  and stage 2 with lists: 547 programs built and compared (317 and 230),
  all OK.

## Beyond the paths

Mojo features FM leaves out for now:
- **More ownership:** holders of places whose origin is a union, or
  reassigned in a branch to a holder of either place (`H[S,
  origin_of(x, y)]`), `Span`s; union-origin results whose place depends
  on a run-time value (FM's pick a literal), bound with `ref`, or as
  methods (`ref[self, other]`; both trip the aliasing bug above).
- **More overloading and conversions:** overloaded methods (which
  resolve like functions), generic overloads (a generic one taking a
  type exactly beats a concrete one that converts; of two exact ones, the
  concrete one), convention-only overloads of ImplicitlyCopyable
  parameters (an Int value is ambiguous, a literal and a variable
  aren't), and conversions into types with parameters.
- **More of the type system:** keyword-only and positional-only
  parameters on methods, a `where` relating k to Self.n in generic
  callers (with evidence in the canonical form), extensions of SIMD with
  bodies that use the trait's other methods, `List` and other library
  types, and Int receivers of an extension's methods in its own bodies.
- **More of `Variant`:** `isa` on fields (`s.f1.isa[A]()`), unwraps of
  variables with `ref`s to them or in loops (with a reinitialization),
  `set` and `replace` through a `mut` parameter's callers, and Equatable
  alternatives for equality.
- **More conditional types and packs:** conditions on Bool parameters
  (`p: V[1] if b else W`, refined by `comptime if b:`), fields and
  aliases of conditional types, conditional results bound to locals and
  refined (#7830 is fixed in 1.3.0.dev2026113005), `mut` packs forwarded with other
  arguments, and packs of `mut` parameters' values used through a trait.
- **More of lists:** element patterns that need the element's type
  (once #7844 is fixed), Span locals whose list changes length while
  they're in scope, or that are written through (once
  span-append-dangling is settled), list `ref` names in a `guard`
  (once guard-list-name is settled), loop bodies that append to the
  list they iterate (once list-for-invalidation is settled), and,
  for lists of lists, elements of elements as places (`l[k][j]` of a
  `List[List[List[E]]]`), `l[k]` as a `mut` argument, and a mutant passing
  two elements of one list, `f(l[0], l[1])` (one origin).
- **More patterns:** `ref` names in a
  `while case` on a variable (its body assigns the place) and nested case
  patterns on places, a place assigned while names bound into it are in
  scope (once #7840 is fixed), generic unions, `|` of cases with bindings
  (`.k1(x) | .k2(_, x)`), and clauses in `comptime if`.
- **More of Optional:** writes through `for ref` over an Optional
  (once `optional-for-ref-copy` is settled), and `ref` names in a union
  place's Optional payload (`.k1(.Some(ref bN))`, whose place FM has no
  expression for).
