# Differential testing of the Mojo front end with generated declarations,
# after "Generating Random Well-Typed Featherweight Java Programs Using
# QuickCheck" (Feitosa, Ribeiro, Du Bois; https://github.com/sfeitosa/fj-qc).
#
# Each test case draws a whole program in Featherweight Mojo (FM, see
# docs/featherweight-mojo.md): traits with refinement, required and default
# methods, static constructors and associated `comptime` constants;
# concrete and generic structs that conform to them; generic functions over
# trait bounds; and entry points `run_fN(a, b, c) -> Int`. Every
# expression is drawn for a type wanted in an environment, by reading the
# typing rules of FM backwards, so the program is well typed by
# construction: a `BUILD_FAIL` is a bug in this generator or in the
# compiler.
#
# Stage 2 adds ownership: types are `ImplicitlyCopyable`, `Copyable` (they
# need `.copy()`) or only `Movable` (they need `^`); arguments are read,
# `mut` or `var`; bodies are statements (`var`, assignment to variables
# and fields, `if`, bounded `for`) that move, copy and mutate values. The
# environment tracks which variables are live, and the exclusivity rules
# of each statement. `Res` values count their constructions, copies and
# destructions, and `main` checks that every one was destroyed (UNBALANCED
# otherwise).
#
# Stage 3 (DECL_FUZZ_MUTANTS=1) makes ill-typed mutants instead: each
# program gets exactly one error of a kind drawn first (MU_*: a wrong
# type, a use after `^`, an overlapping `mut` argument, a missing method,
# ...), made at one of the places the generator could make it, and the
# line it's on is marked `# MUTANT`. check_rejected.sh then wants the
# compiler to reject the program, with an error on a marked line, and not
# to crash. DECL_FUZZ_MUTANTS=alias,sig asks for only those kinds.
#
# Near misses (DECL_FUZZ_NEAR=1, or =kind,kind) are the converse: valid
# programs, each with one construct close to an error (NR_*: disjoint `mut`
# fields, aliased read arguments, a move then a reinitialization, `f(x^,
# x.copy())`, `_ = x^` then a use of x), marked `# NEAR`. They are checked
# like well-typed programs, so a BUILD_FAIL is a false rejection.
#
# The path kinds of both (maybe_moved and mut_uninit mutants; maybe_moved,
# reinit_paths and mut_reinit near misses) leave a variable initialized on
# some paths only after an `if`: a plan the `if` draws for it moves or
# reinitializes it in some of its branches (`draw_plan`). The deferred
# kinds (the uninit mutant, the deferred near miss) declare a variable
# without a value (`var x: T`) and assign it in some branches of an `if`,
# or in a loop's body. An `if` may end one of its branches with an early
# `return` (more often for the ret_uninit mutant and the early_return near
# miss, which a plan makes as for the path kinds). Inside a loop the exit
# can also be `break` or `continue` (the break_moved mutant and loop_exit
# near miss move a variable from outside the loop before one), and a third
# of the loops are `while` loops with a counter. The partial kinds move one
# field out of a variable (`var v = x.f^`): the near miss reassigns the
# field before x is used again, the mutant uses x first. Half
# of the `Movable` and `Copyable` structs are counted: they have their
# own `__init__`, copy constructor and `__deinit__`, which keep the same
# ledger as `Res`. Some methods take `deinit self` (called on `x^`, a
# copy or a new value); a counted struct's call `_died()` before each
# return, since `__deinit__` doesn't run. The deinit near misses move a
# field out of self, or self itself, at the end of one and leave it moved.
# Half of the fields have an accessor `def fK_ref(ref self) ->
# ref[self.fK] T`, and blocks declare `ref rN = <place>` bindings: both
# are other spellings of a place the generator tracks (`spell`), used
# only where the place itself would be, and never moved; the evaluator
# ignores the difference. The ref mutants declare an accessor with the
# wrong origin, move through a ref, or assign through a temporary's
# accessor; the ref_reinit near miss uses a binding after its origin is
# moved and reinitialized. A quarter of the other structs have a value
# parameter (`struct V[n: Int]`), used with one or two values (`V[3]`,
# each occurrence spelled as some expression equal to it, `V[(1 + 2)]`,
# which Mojo folds) and read as `V[3].n` or `Self.n`, also in constants
# (`comptime K0 = Self.n + (5)`). A third of the functions have a value
# parameter too, `def gN[n: Int](p0: V[n], ...)`, which Mojo infers from
# the first argument; their signatures and bodies, and the methods of V,
# also use `V[n + 1]` and `V[n - 1]` (spelled `1 + n`, `(n + 2) + (-1)`,
# ...), so a call `g(x)` with x: V[n - 1] in another function has
# `V[(n - 1) + 1]` for `V[n]`. The value mutant writes another value
# where one is expected (in a type, or explicitly in a call,
# `g0[4](V[3](...))`); the value_expr near miss writes Self as
# `V[Self.n + 0]`, or any `V[n]` as `V[n * 1]` or another equal
# expression.
#
# A quarter of the methods, in traits and in structs, are generic, `def
# m[U: TrN](self, p0: U, ...)`: U is inferred from the first argument,
# or written (`x.m[S1](...)`), and a struct's implementation repeats the
# bound. The bound mutant writes a U that doesn't conform; the sig mutant
# may give an implementation another bound; the rename near miss calls
# an implementation's parameter W.
#
# A third of the generic structs conform to one more trait conditionally,
# `B[T: Tr0](Tr1 where conforms_to(T, Tr2))`, and gate the methods only
# that conformance needs with the same `where conforms_to(Self.T, Tr2)`
# (half the time); a quarter of a function's type parameters need a
# `where conforms_to(T, TrN)`. `conforms` checks the condition, through
# a type parameter's bound too. The where mutant breaks a condition (a
# gated call on `B[X]`, `B[X]` for a bound only the conditional
# conformance gives, a function's `where`); where_impl gates an
# implementation by a stricter condition; the where near miss is a gated
# call whose condition holds.
#
# A third of the traits declare an associated type, `comptime E0: Tr1`,
# which their signatures use as `Self.E0`; a conforming struct binds it
# (`comptime E0 = S2`, `Self.T` or Self), and generic code uses `T.E0`,
# `Self.T.E0` (also as field types) with Tr1's methods, static methods
# and constants. A type `X.E0` is normalized to the binding as soon as X
# is a struct. The assoc mutant binds a type that doesn't conform to the
# bound (and the missing mutant may leave a binding out); the assoc near
# miss writes one struct's binding as `Self.E0` throughout its
# declarations. The bound's own associated types give `T.E0.E1` (and
# `Self.T.E0.E1`, `Self.E0.E1`), and substitution deeper ones. Methods
# can also take a value parameter, `def m[k: Int](self, p0: V[k], ...)`,
# or both, `def m[U: TrN, k: Int](self, p0: U, p1: V[k], ...)`, which
# calls write positionally, U alone, `k=` alone or both by keyword; the
# own2 mutant writes them in the wrong order, `x.m[3, S1]`, the near
# miss by keyword with k first, `x.m[k=3, U=S1]`.
#
# Half of the functions with a value parameter constrain it, `where n + 1
# > 2 and n <= 4` (with perhaps a `comptime assert n - 1 >= 0` the
# `where` implies at the start of the body). Mojo checks a call with a
# value; for a symbolic one (`V[n + 1]` in a function over n) it needs
# evidence, a known proposition equal to the one needed once both are in
# a canonical form (`1 + n > 2` is `n + 1 >= 3`, but `n >= 3` doesn't give
# `n >= 1`), which `vw_holds` models; half of the propositions are ones
# other functions need, so that such calls are possible. The vwhere
# mutant breaks one (a value that fails it, or a symbolic one without
# evidence); the near miss is a call only an assert gives evidence for.
# A quarter of the value parameters can't be inferred, `def g0[n:
# Int](p0: V[n + 1])`: calls write the value, `g0[2](V[3](...))`, and the
# infer mutant leaves it out. A sixth of the functions also take a type
# parameter no parameter mentions, `def g0[T: Tr0, W: Tr1](p0: T) -> W`
# (its values come from W's make), which calls write, all of them or
# `g0[W=S1](x)`; the infer mutant leaves it out too. The body of a
# function over n can test a proposition, `comptime if n + 1 >= 3:`
# (outer variables are read-only in its branches), which the first
# branch knows; and a quarter of a valued struct's own methods have a
# `where` on `Self.n` too, which its receivers have to meet.
#
# More constraints: a quarter of the valued structs have a `where` of their
# own, `struct V[n: Int] where n + 1 <= 3`, true of each value they're
# used with. Every `V[x]` then needs evidence for it, in signatures too, so
# a function over V[n] gets it in its `where` for each `V[n + d]` it uses
# (shifted: `n + 1 + 1 <= 3` for `V[n + 1]`), and an own method of V for
# each `V[Self.n + d]` (d != 0; V's bodies know it for Self.n); trait
# methods, which can't have a `where`, don't take a `V[k]`. A third of a
# struct's own methods with a value parameter k constrain it, `where k >=
# 2`, which calls have to meet as a function's. A quarter of the type
# parameters whose bound has associated types need a type equality,
# `where T.E0 == S2` (or `S2 == T.E0`): Mojo checks it like a proposition
# (a type argument's binding must be S2; a type parameter needs an equal
# one known), and it gives the body nothing. The swhere mutant leaves out
# a proposition a type in a signature needs; teq breaks a type equality;
# the near misses use `V[n + 1]` in a signature (swhere), or rely on a
# type equality written the other way round (teq).
#
# Extensions: half the structs declare some conformances in `__extension
# S0(Tr1):` blocks instead, which hold the implementations only those
# traits need, and a quarter put their own methods in a bare `__extension
# S0:` block. Only traits with no constants or associated types (an
# extension can't give them) qualify, and the struct implements every
# default of a trait it gets only through an extension (an extension
# doesn't inherit them, modular/modular#5607). The existing kinds cover
# them (missing, sig, cap and raise_impl report at the struct). A third
# of the programs extend SIMD, and so Int, with `__extension SIMD(TrX)`
# for a trait (and its parents) whose methods it can implement with
# fixed bodies over `Int(self[0])` and `Self(...)` (no constants or
# associated types, no generic or `deinit self` methods, results Int or
# Self): Ints then conform, as type arguments and receivers (a literal
# one written `Int(3)`), but not to `conforms_to` (#7833).
#
# Keyword and default arguments: a third of the functions give their last
# parameters (not `mut` ones, nor ones of types with parameters) defaults,
# literals or constructors of structs without counted values (Mojo
# evaluates a default once, at compile time, and materializes it at each
# call without running a constructor), a third of those after `*,`
# (keyword-only). Half the calls leave out half the defaulted parameters,
# and a quarter write the arguments after a positional prefix by keyword
# (`p2=`), half the time shuffled; the evaluator evaluates them as
# written, as Mojo does. The kwarg mutant gets them wrong (an unknown
# keyword, a duplicate, a required one left out, a positional one after a
# keyword one, a positional-only one by keyword); the near miss writes
# them out of order or skips a default. A quarter of the functions make
# their first required parameters positional-only (`/`). Methods get
# defaults too, a quarter of the trait and own ones, and each
# implementation keeps the trait's, has its own or none, or adds some: a
# call uses the defaults of the receiver's static type (the
# implementation's on a struct that has one, else the trait's), and may
# write its later arguments by keyword. A third of a valued struct's own
# methods with a value parameter k relate the two, `where k + c >=
# Self.n + d`, called only where both are values (vwhere: one that breaks
# it).
#
# Variants: half the programs declare one or two `Variant` types over two
# or three struct types (`Variant[S1, B0[S1]]`), in the pools: values are
# made with `Variant[S1, B0[S1]](e)`, tested with `if v.isa[S1]():`, whose
# body reads the payload, `v[S1]` (copied when owned), as does the `else`
# when there are two alternatives (v is read-only in both branches), and
# reset with `v.set[S1](e)`. A test's body may begin by consuming v,
# `var x = v^.unwrap[S1]()` (an owned v that may stay moved), or by
# replacing its payload, `var x = v.replace[S0, S1](e)` (a mutable v),
# after which it knows v holds an S0. Ternaries test too, `(t if
# v.isa[S1]() else e)`, and a quarter of the structs have a field of a
# Variant type over earlier structs. The variant mutant reads `v[S1]`
# where another type is expected, the unwrap mutant consumes a read-only
# parameter or leaves out the `^`, and the vreplace mutant replaces a
# read-only parameter's payload; the near misses read the other
# alternative in an `else`, or the new one after a `replace`. Variant's
# constructor is `@implicit` over any type, checked when the function is
# instantiated, so no mutant changes the type of a Variant position or of
# a payload.
#
# Conversions and overloading: in 2/3 of the programs, struct types
# without parameters get `@implicit` constructors from others, `@implicit
# def __init__(out self, p0: S1)` in S2, whose body's returns are `self =
# e` (a function of the program, ranked like one). A call's argument
# (non-generic functions and field-wise constructors, not `mut` ones) or a
# returned value of type S2 may be an S1 then, which the constructor
# reads; `S2(e)` calls it explicitly. In 2/3 of the programs a function
# without parameters of its own is overloaded, by functions of its name
# with other parameter types and no defaults. Mojo picks the candidate
# needing the fewest conversions (a Variant parameter takes any type,
# with one); of several, the one that isn't an `@implicit` constructor if
# only one isn't, else the call is ambiguous. `resolve` does the same,
# and a call whose arguments make it pick another candidate, or tie, gets
# them drawn again without conversions; no mutant changes an argument's
# type to one that converts. The conv mutant passes a type that converts
# only through another, or a converting place for a `mut` parameter; the
# ambiguous mutant makes candidates tie; the overload mutant redefines a
# function with its parameter types. The near misses pass a variable that
# isn't ImplicitlyCopyable by conversion for a `var` parameter, and make
# calls that another candidate could take too. A quarter of the
# constructors convert from Int (a literal too), a third of the others
# take their parameter `var` (a place converted is copied or moved; the
# conv mutant passes one as is), and a quarter raise (the converting
# expression raises: only where an error may go; raise_ctx: where it
# can't). Typed declarations, `var vN: S2 = e`, and assignments convert
# too. A third of the overloads have the first one's types and differ in
# one parameter's convention (not an Int's): read or `mut` against
# `var`, which a place or a value picks (`conv_tie`).
#
# Union origins and `mut self` accessors: 2/3 of the programs declare one
# or two `def uJ[T: AnyType](ref p0: T, ref p1: T, p2: Int) -> ref[p0,
# p1] T`, returning p0 if p2 < k, and a place read or passed `mut` may be
# written `uJ(x, d, c)` or `uJ(d, x, c)`: d a decoy place of the same type
# (live, not used in the statement; mutable for `mut`), c a literal
# making uJ return x, so that only the spelling changes. A third of the
# fields have `def fK_mut(mut self) -> ref[self.fK] T`, which spell uses
# on mutable variables. The ref_union mutant takes a read parameter as
# the decoy for a `mut` argument, a moved variable, or declares uJ `->
# ref[p0] T`; ref_mut calls fK_mut on a read parameter; the near miss
# passes disjoint fields of one variable, a read-only decoy for a read,
# or the place twice.
#
# Holders: 2/3 of the programs declare `struct H[mut: Bool, //, T:
# AnyType, o: Origin[mut=mut]]` with a field `var p: Pointer[Self.T,
# Self.o]`, and `at(h) -> ref[o] T`. Half of the `ref` statements are then
# `var hN = H(Pointer(to=<place>))` or a copy of a holder of the place,
# `var hN = hM`, whose `hN.p[]` and `at(hN)` are bindings like `rN`: a
# reference embedded in a value, which Mojo checks as it checks a binding.
#
# More patterns: a struct pattern on a variable may bind a field with `ref
# bK` (writable through, where a plain name is read-only); a `case` clause
# or a `match` may take a temporary Optional, `Optional[T](e)`,
# `Optional[T](None)` or a ternary of the two, with `.Some(p)` and `.None`
# cases (no `var` payload in a `match`: modular/modular#7767's form); and a
# body with a value parameter, a function's n or a struct's `Self.n`, may
# have `comptime match n + d:` with literal cases, drawn like `comptime
# if`'s branches. The pat_ro mutant writes through a read-only name
# binding, pat_enum writes `.Nope(p)` or `.Some(_)` on a struct; the
# pat_ref near miss writes through a `ref` one.
#
# Exceptions: half of the functions raise, `raises` (Error) or `raises
# Xk` (X0, X1 are counted error types with a `code`), with `if c: raise
# Xk(e)` in their bodies. A call of a raising function goes only where
# its error is caught or propagates: a `try` body, or a function raising
# Error or the same Xk. `try` statements (with `raise` in their bodies
# too) get handlers for exactly the types their bodies raise: typed
# `except Xk __as eN:` (reading `eN.code`) and perhaps a last `except:`
# for the rest (always for Error, which an error leaving a `raises`
# function becomes). Outer variables are read-only in a `try`. The
# unhandled mutant leaves a handler out; raise_ctx calls a raising
# function where nothing catches it; raise_type raises another type than
# declared; the unreachable near miss adds a handler that can't run.
# `o[]` raises `EmptyOptionalError[T]` on an empty Optional, its own type
# in a `try` (`except EmptyOptionalError[T] __as eN:`) and an Error out of
# a `raises` function.
#
# A third of the methods raise too, in traits and structs; a struct's
# implementation of a raising trait method may raise nothing instead, and
# calls on the struct then needn't handle anything (raise_impl: one
# raising what the trait doesn't allow). Half the programs have X2, an
# error carrying a struct value `val`. Half the bare handlers bind the
# error, `except eN:` (an Error), and a third of the handlers with a
# binding re-raise it, `raise eN^`. `try` statements get `else:` and
# `finally:` clauses a quarter of the time each (try_scope uses a body's
# variable in them; try_move moves an outer one in `else` and uses it in
# `finally`, and the near miss reinitializes it first).
#
# Patterns: bodies have `match` statements (on a variable, a temporary
# struct or an Int, with guards, perhaps ending with `case _:`), `if`
# statements whose semicolon-separated clauses mix comparisons and `case
# <pattern> = <subject>` (each clause seeing the bindings of those
# before it), `guard <clauses> else:` with an `else` that exits, and
# `var (bA, bB) = (e1, e2)`. A struct pattern names some of the fields
# (`S1(f0=b3, f2=(-1) | 7)`); a field's pattern is `_`, a name, `var
# name` (an ImplicitlyCopyable copy), a literal, `l1 | l2`, `== e`, or a
# struct pattern. A tuple pattern (on a tuple of temporaries) moves its
# elements into `var` names. A name in a variable subject's pattern is
# another spelling of the field's place, read-only (Mojo binds a
# reference: a later assignment to the variable shows through it), so it
# goes with the `ref` bindings (`Ctx.ref_ro`); on a temporary it's a read
# local. The pattern mutants name a field the struct doesn't have
# (pat_field), match another struct type (pat_type), use a binding out
# of its scope (pat_scope), let a `guard`'s `else` fall through
# (guard_fall), or bind a field that isn't ImplicitlyCopyable with `var`
# (pat_var).
#
# Conditional types: a third of the functions with a value parameter n
# (2/3 for the cond kinds) take a parameter of type `(V[n + d] if <prop>
# else B)`, B a concrete type. Mojo picks the arm by the proposition: for
# a value of n, at the call; in a body that knows the proposition (from
# its `where`, a `comptime assert`, a `comptime if` on it) or its negation
# (that `comptime if`'s `else`), the parameter is of that arm's type;
# elsewhere it's of the conditional type, which nothing converts to or
# from, but which has the methods of the traits both arms conform to (and
# goes for a type parameter bounded by one; no static ones, which Mojo
# can't spell on it). Half of those functions return a value of a
# conditional type: a body that doesn't decide it ends with a `comptime
# if` on its proposition returning each arm (or returns a value of that
# type); an ImplicitlyCopyable arm's value is returned with `.copy()`
# (Mojo checks the implicit copy against the whole conditional type). The
# mutants pass the other arm's type
# (cond_arm), use a value of the conditional type as an arm's (cond_use),
# return the other arm in such a `comptime if` (cond_ret), or call a
# method only one arm has (cond_meth); the near miss uses one as an arm
# under a `comptime if` written in another form (cond_refine).
#
# Variadic packs: 3/4 of the programs have one or two functions over a
# pack, `def pk0[*Ts: TrN](*args: *Ts) -> Int`, that combine an Int method
# of TrN over the elements with `comptime for` (or count them), or forward
# their pack to another, mixed with other arguments (`pk0(S1(...), *args,
# *args)`). Calls pass zero to three values of types conforming to TrN
# (pack_bound: one that doesn't). A third are `mut *args`: the method may
# be `mut self`, calls (at a statement's root) take mutable places, and a
# `mut` one forwards `*args` once to another `mut` one. The mutant passes
# an rvalue or one place twice (pack_mut; mut_read and alias reach them
# too); the near miss, two disjoint fields of one variable.
#
# Every program terminates: each method and function has a rank, and a
# body calls only methods and functions of lower rank; loops have constant
# bounds. The generator also evaluates the program itself (`Program.eval`,
# the reference semantics in the rules doc). The script then compares four
# results: -O0, -O3, `comptime` and the generator's. -O0 and -O3 agreeing
# on a wrong answer (a front-end bug in dispatch, substitution, associated
# constants or argument conventions) shows up as DIFF_EXPECTED.
#
# Build and run from the repository root:
#
#   pixi run mojo build -I . -o build/decl_fuzz \
#       examples/decl_fuzz/decl_fuzz.mojo
#   pixi run build/decl_fuzz build/decl_fuzz_work
#
# The compiler under test is $MOJO (default `mojo`); see
# build_and_compare.sh. DECL_FUZZ_NO_SHRINK=1 skips shrinking;
# DECL_FUZZ_REPRODUCE=<blob> replays a failure from the `reproduce=` blob
# it printed (with the same DECL_FUZZ_MUTANTS or DECL_FUZZ_NEAR);
# DECL_FUZZ_SIMD=1 always draws the SIMD extension when a trait
# qualifies; DECL_FUZZ_FORK=1 runs each test case in a child process, so that a crash
# of the generator itself is shrunk like a failure; DECL_FUZZ_STATS=1
# prints what evaluation reached in each program (for
# mutants, its kind, whether it got the mutation, and its chances);
# PROPTEST_SEED, PROPTEST_MAX_EXAMPLES and PROPTEST_WORKERS set the seed,
# the number of programs, and the worker processes (0: one per physical
# core). The failing program is kept as failing_program.mojo in the work
# directory. Known crashes (known_crashes.txt) give a KNOWN verdict,
# which isn't a failure, nor is SKIP (a run that couldn't set up its
# ledger, three times).
#
# A campaign (DECL_FUZZ_LOG=<file>) goes on past failures: each program's
# verdict's first line is appended to the file (GEN_ERROR for an error in
# the generator), and each case that isn't OK is kept in <file>.bad/ (or
# <file>.known/), with its verdict; campaign.sh runs rounds of them.
#
# A second argument replaces build_and_compare.sh or
# check_rejected.sh (for example with a script that just echoes OK, to
# check the generator alone).

from std.collections import Dict
from std.ffi import external_call
from std.os import getenv
from std.subprocess import run
from std.sys import argv

from proptest import *

comptime WORKERS = 0
comptime MAX_RANK = 4
"""Methods and functions have ranks 0..MAX_RANK; entry points are above."""
comptime BODY_SIZE = 4
"""The size budget of a body's result expression."""
comptime STEP_LIMIT = 20000
"""Evaluation steps per program; a program that takes more is rejected."""
comptime POOL_LIMIT = 40
"""At most this many types in a context's type pool."""
comptime MAX_DEPTH = 2
"""Blocks (`if`, `for`) nest at most this deep."""
comptime MAX_NEST = 24
"""How deep argument lists nest in an expression (deeper is STUCK)."""

# type kinds
comptime INT = 0
comptime STRUCT = 1
"""A struct; generic ones carry their type argument."""
comptime PARAM = 2
"""A type parameter of the context: `T`, `U`, `Self.T` or a trait's `Self`."""
comptime RES = 3
"""`Res`, the prelude's counted resource (Copyable, one Int field `val`)."""
comptime VAL = 4
"""A comptime Int, the argument of a struct with a value parameter
(`struct V[n: Int]`): tid is the value. Not a type of values."""
comptime OFF = 5
"""A value parameter plus a constant, `n + c` (as the argument of a
struct with a value parameter): tid is c (never 0), targ the PARAM n."""
comptime HOLE = 6
"""A generic method's own type parameter `U` not chosen yet, in its
signature instantiated for a receiver: a pattern for `match_hole`."""
comptime ERR = 8
"""An error type `X<tid>` (a counted struct with a field `code`, and X2
also `val`, of a struct type: Program.carry_ty), the type of a typed
`except Xk __as e:` handler's binding; tid -2 is Error, a bare `except
e:` handler's. Not in any pool: its values are only raised and caught."""
comptime N_ERR = 2
"""How many error types a program declares at least (X0, X1; X2 when
Program.carry_ty is set, Program.n_err)."""
comptime ASSOC = 7
"""An associated type `X.E<t>` (trait t declares `comptime E<t>: TrU`):
tid is t, targ the owner X, a type parameter or another ASSOC (with a
struct owner it's normalized to the struct's binding, `assoc`)."""
comptime COND = 9
"""A conditional type `(A if n + c >= k else B)` (or `<=`) about a value
parameter n: tid indexes Program.conds. With a value for n it's the arm
the proposition selects (`cond`); in a body that knows the proposition or
its negation, that arm (`refine`)."""
comptime VARIANT = 10
"""`Variant[A, B]` (or three alternatives), concrete struct types: tid is
VARIANT_BASE plus its index in Program.variants."""
comptime VARIANT_BASE = 1000
"""(so that code taking a VARIANT for a struct fails loudly)"""
comptime SUM = 11
"""The program's own `__union U<tid>` (cases `k<j>(A, ...)`, A Int, Res,
a concrete struct or an Optional of one) or `__enum N<tid>` (cases
`e<j>`): tid indexes Program.sums."""
comptime LIST = 12
"""`List[E]`, E Int, Res or a concrete Copyable struct: tid is LIST_BASE
plus its index in Program.lists."""
comptime LIST_BASE = 2000
comptime MSPAN = 300
"""Added to a SPAN's tid (LIST_BASE plus the list type's index) for a
mutable span, `Span[mut=True, E, _]` (a function's parameter): one into
which the function can write."""
comptime ISPAN = 600
"""Added to a SPAN's tid for an immutable one, `ImmSpan[E, _]` (a
function's parameter). Without either, `Span[E, _]`, whose mutability
is inferred from the argument: a mutable list's makes a mutable span, a
mutable borrow (span_arg)."""
comptime SPAN = 13
"""The view a list pattern's `*name` binds (of the elements between its
others), or a function's `Span[E, _]` parameter (`Span[mut=True, E, _]`
with MSPAN added to the tid): tid is the list type's. Not in any pool:
values of it are arguments (R_SPAN), and variables of it are list places
(`len`, indexing, loops, patterns)."""
comptime OPT = 14
"""`Optional[T]`, T Int, Res, a concrete struct (perhaps only Movable) or
one of the program's own unions and enums, as the type of
variables, parameters (with defaults), results and fields: tid is OPT_BASE
plus its index in Program.opts. (A temporary Optional subject's E_OPT
has the payload's type.)"""
comptime OPT_BASE = 3000

# capabilities, weakest first
comptime CAP_M = 0
comptime CAP_C = 1
comptime CAP_IC = 2
comptime CAP_NAMES: List[String] = [
    "Movable",
    "Copyable",
    "ImplicitlyCopyable",
]

# argument conventions
comptime CONV_READ = 0
comptime CONV_MUT = 1
comptime CONV_VAR = 2
comptime CONV_DEINIT = 3
"""`deinit self`: a consuming method (only for `self`)."""
comptime CONV_PREFIX: List[String] = ["", "mut ", "var ", "deinit "]

# kinds of variables in Γ
comptime V_READ = 0
"""A read argument, a read `self`, or a loop variable."""
comptime V_MUT = 1
"""A `mut` argument or `mut self`: assignable, not movable."""
comptime V_OWNED = 2
"""A local `var` or a `var` argument: assignable and movable."""

# positions an expression is drawn for
comptime P_READ = 0
"""Borrowed: a read argument, a receiver, an operand."""
comptime P_OWNED = 1
"""Consumed: a `var` argument, a field initializer, an assigned value, a
result. A place there needs `.copy()` or `^` unless implicitly copyable."""

# expression kinds
comptime E_LIT = 0
comptime E_VAR = 1
comptime E_BIN = 2
comptime E_TERN = 3
comptime E_FIELD = 4
comptime E_NEW = 5
comptime E_METHOD = 6
comptime E_STATIC = 7
comptime E_K = 8
comptime E_CALL = 9
comptime E_COPY = 10
comptime E_MOVE = 11
comptime E_FMOVE = 12
"""`x.f^`, a field moved out (kids: the place)."""
comptime E_VNEW = 15
"""`Variant[A, B](e)`: a = the alternative, kids: e."""
comptime E_VGET = 16
"""`v[A]`, where the context knows v holds an A: a = the alternative,
kids: the variable."""
comptime E_OPT = 18
"""`Optional[T](e)` (a = 1, kids: e) or `Optional[T](None)` (a = 0), T its
type (only as a pattern's subject)."""
comptime E_CONV = 17
"""An implicit conversion, `e` where a B is expected, e of a type A that
B has an `@implicit` constructor from: a = that constructor (a function,
FnDecl.conv), kids: e."""
comptime E_VALN = 13
"""`V[k].n` or `Self.n`: a value parameter (tys[0] is the struct type)."""
comptime E_PACK = 14
"""A call of the variadic pack function a (Program.packs) on kids."""
comptime E_ISA = 19
"""`v.isa[A]()`, the condition of a ternary (an E_TERN with op OP_ISA):
a = the alternative, kids: the variable."""
comptime E_VUNWRAP = 20
"""`v^.unwrap[A]()`, where the context knows v holds an A: a = the
alternative, kids: the move of v."""
comptime E_VREPL = 21
"""`v.replace[B, A](e)`, where the context knows v holds an A: a = A's
alternative * 16 + B's, kids: the variable, e."""
comptime E_SUM = 22
"""`U0.k1(e, ...)` (`U0.k0()`, an enum's `N0.e1`): a = the case, kids: the
payloads, ty the SUM type (only as a pattern's subject)."""
comptime E_LIST = 23
"""`List[E]([e, ...])` or `List[E]()`: kids the elements."""
comptime E_LEN = 24
"""`len(x)` of a list or a list pattern's `*name` (kid x)."""
comptime E_APPEND = 25
"""`x.append(e)` (kids: the place x, e), a statement's."""
comptime E_ORELSE = 26
"""`o.or_else(d)` (kids: the Optional o, owned, and d): o's payload, or
d."""
comptime E_ISSOME = 27
"""`(1 if o else 0)` (kid o; or `o is not None`, `o != None`, `None !=
o`), the checksum's for an Optional variable."""
comptime E_OGET = 28
"""`(o.value() if o else d)` (a = 0; `o.value().copy()` for a payload
that isn't ImplicitlyCopyable) or `(o.take() if o else d)` (a = 1, o a
mutable variable, left empty): kids the place o, d. Where the context
knows o holds a value (Ctx.some), `o.value()` (a = 2, kids: o),
`o.take()` (a = 3, the value of an `if o:` body's first statement), or
`o[]` (a = 4, kids: o). Elsewhere `o[]` (a = 5, kids: o; `.copy()` for
a payload that isn't ImplicitlyCopyable), which raises
`EmptyOptionalError[T]` (eoe_code) on an empty o."""
comptime E_OEQ = 29
"""`(1 if x == y else 0)` (a = 0) or `!=` (a = 1) of two Optional values
x and y (kids) of an Equatable payload (Int or an enum); a + 2 for x of any Optional type and y None (an
E_OPT: `x == None`, `None == x`, `x is None`, and the negations)."""
comptime E_INDEX = 30
"""`l[k]` (a = k, a literal; kid: the list place l), an element of a
list place the context knows has more than k elements (Ctx.lens); a place
itself (an S_ASSIGN's target, perhaps under an E_FIELD)."""
comptime E_SLICE = 31
"""`x[lo:hi]` (a = lo * 64 + hi + 1, hi -1 for `x[lo:]`; kid: a list
place or a span variable x the context knows has at least hi (lo)
elements, Ctx.lens), a Span of x's elements from lo to hi, or `Span(x)`
(a = -2): an argument for a Span parameter."""
comptime E_LSUM = 32
"""`_lsum(l)` (the prelude's), the sum of the elements of a `List[Int]`
variable (kid), in the checksum: so that writes to its elements (`l[k] =
e`, through a mutable Span) show."""
comptime OP_ISA = 99
"""An E_TERN's op for a condition `v.isa[A]()` (kids: the E_ISA twice,
then the branches)."""

# statement kinds
comptime S_VAR = 0
comptime S_ASSIGN = 1
comptime S_EXPR = 2
comptime S_IF = 3
comptime S_FOR = 4
comptime S_USE = 5
"""`_use(v)`: a read with no effect (the workaround in `gen_stmt`)."""
comptime S_RETURN = 6
"""An early `return e`, the last statement of a branch of an `if`."""
comptime S_BREAK = 7
"""`break`, the last statement of a branch of an `if` in a loop."""
comptime S_CONTINUE = 8
"""`continue`, likewise."""
comptime S_REF = 9
"""`ref rN = <place>`: a binding that is another spelling of the place
(the evaluator ignores it)."""
comptime S_RAISE = 10
"""`raise Xk(e)`: a = k (the error type), e = the code, e2 = X2's value
(else -1); or a re-raise `raise eN^` (name eN) of the handler binding in
slot target (else -1), a = its type (-2 for Error)."""
comptime S_TRY = 11
"""`try:` body, then handlers (orelse, S_HANDLER statements); a = 1 if
its line is marked (an unhandled mutant)."""
comptime S_HANDLER = 12
"""`except Xk __as eN:` (target k, name eN), `except:` (target -1), or
`except eN:` (target -1, e2 = 1: an Error binding), or `except
EmptyOptionalError[T] __as eN:` (target eoe_code(T)); a = 1 for an
unreachable handler (marked: the near miss). Also a `try`'s `else` and
`finally` clauses, last (target H_ELSE, H_FINALLY)."""
comptime H_ELSE = -3
comptime H_FINALLY = -4
comptime EOE_BASE = -10
"""Raise codes (FnDecl.raise_ty, Ctx.raised, a handler's target) at or
below EOE_BASE stand for `EmptyOptionalError[T]` (what `o[]` raises on
an empty Optional[T]): EOE_BASE - T (`eoe_code`)."""


def eoe_code(t: Int) -> Int:
    """The raise code of `EmptyOptionalError[T]` for payload type t."""
    return EOE_BASE - t


def is_eoe(r: Int) -> Bool:
    """Whether raise code r is an `EmptyOptionalError[T]`'s."""
    return r <= EOE_BASE


def eoe_payload(r: Int) -> Int:
    """The payload type T of raise code r (is_eoe)."""
    return EOE_BASE - r


comptime S_CIF = 13
"""`comptime if <prop>:` over the function's value parameter (a = its
prop_key, name = its text), with body and orelse; outer variables are
read-only in both."""
comptime S_MATCH = 14
"""`match <subject>:`, the subject a variable (target: its slot; name: its
name) or an expression (e), with its cases in body (S_CASE)."""
comptime S_CASE = 15
"""A case of a `match` (a = its clause set: the pattern, perhaps then a
guard), with its body."""
comptime S_IFC = 16
"""`if <clauses>:` with semicolon-separated clauses, Boolean ones and
`case <pattern> = <subject>` (a = the clause set), body and orelse."""
comptime S_GUARD = 17
"""`guard <clauses> else:` (a = the clause set), with orelse, which exits;
the bindings stay in scope after it."""
comptime S_DESTR = 18
"""`var (bA, bB) = (e1, e2)` (a = the clause set: a tuple of `var`
bindings)."""
comptime S_ISA = 19
"""`if v.isa[A]():` (e = the variable, a = the alternative), body and
orelse."""
comptime S_VSET = 20
"""`v.set[A](e)` (target = v's slot, e = the value, a = the alternative)."""
comptime S_CMATCH = 21
"""`comptime match n + d:` (e = n, an E_VALN; a = d, name = the subject),
its S_CMCASE cases (body)."""
comptime S_CMCASE = 22
"""`case k:`, `case k | l:` or `case _:` (a = how many literals, target and
e2 = them), body."""
comptime S_IFSOME = 24
"""`if o:` on an Optional variable (target: its slot; e: its spelling; a:
the condition's spelling, IFSOME_TEXTS), body the branch where o holds a
value, orelse the other (written first for a negated spelling, a >=
IFSOME_POS)."""
comptime IFSOME_POS = 4
comptime S_IFLEN = 25
"""Only a choice in `gen_stmt`: an S_IF, `if k < len(l):`, whose then
branch knows l has more than k elements (Ctx.lens)."""
comptime S_ISET = 26
"""Only a choice in `gen_stmt`: an S_ASSIGN to an element, or an
element's field, of a list known long enough, `l[k] = e`."""
comptime S_EREF = 27
"""Only a choice in `gen_stmt`: an S_REF (a = 7) binding an element of a
list known long enough, `ref rN = l[k]` (eref_stmt)."""
comptime S_SPANL = 28
"""Only a choice in `gen_stmt`: an S_VAR binding a Span local, `var vN =
Span(l)` or `var vN = l[a:b]` (span_local_stmt)."""
comptime IFSOME_TEXTS: List[String] = [
    "{}",
    "{} is not None",
    "{} != None",
    "None != {}",
    "not {}",
    "{} is None",
    "{} == None",
    "None == {}",
    "~{}",
]
comptime S_HSET = 23
"""A holder reassigned, `<name> = e` (a = 0: e another holder's text) or
`<name> = hold(e)` (a = 1: e a place), name `hN` or `wN.h`: the place
stays (another holder of it, or another spelling), so the evaluator does
nothing."""

# patterns (PatNode.kind)
comptime PK_WILD = 0
comptime PK_BIND = 1
"""A name: a read-only `ref` binding to a field of a variable subject
(push False), or a read local holding the value (push True)."""
comptime PK_VAR = 2
"""`var name`: an owned local (a copy, or moved out of a tuple)."""
comptime PK_LIT = 3
"""An Int literal (a: its index in LITERALS)."""
comptime PK_OR = 4
"""`l1 | l2`: literals a and b."""
comptime PK_EQ = 5
"""`== e` (a: the expression)."""
comptime PK_STRUCT = 6
"""`Head(f=p, ...)` (name: the head): fields and their patterns, kids."""
comptime PK_TUPLE = 7
"""`(p, ...)`: the elements' patterns, kids."""
comptime PK_REF = 8
"""`ref name`: a `ref` binding to a field of a variable subject, which
writes through (push False)."""
comptime PK_SOME = 9
"""`.Some(p)` (an Optional's; name = the case's name, kids: p)."""
comptime PK_NONE = 10
"""`.None`."""
comptime PK_CASE = 11
"""A case of a SUM type: `.k1(p, ...)` (kids: the payloads' patterns;
`.k0()`), an enum's `.e1`, or `.e0 | .e2` (fields: the cases, a the
first; name: the first's name). b = -7: the pat_arity mutant's extra or
missing payload."""
comptime PK_AS = 12
"""`p as name` (kids: p): on a variable subject's top level a `ref`
binding to the whole variable, which writes through when it's mutable
(push False, b = -1), else a read local holding the value (push True)."""
comptime PK_LIST = 13
"""`[p0, ..., *name, ..., pk]`: kids the element patterns, a the
position of the star (-1: none), b 1 for `*name` (the binding is
fields[0]), 0 for `*_`, -11 for a list_star mutant's second star."""

# clauses of an `if`, `guard` or `case`
comptime CL_BOOL = 0
comptime CL_CASE = 1

# what executing a statement did, for the evaluator
comptime SIG_NONE = 0
comptime SIG_RETURN = 1
comptime SIG_BREAK = 2
comptime SIG_CONTINUE = 3

# generation rules, simplest first (shrinking moves toward rule 0)
comptime R_ATOM = 0
comptime R_NEW = 1
comptime R_MAKE = 2
comptime R_BIN = 3
comptime R_TERN = 4
comptime R_FIELD = 5
comptime R_METHOD = 6
comptime R_K = 7
comptime R_CALL = 8
comptime R_VALN = 9
comptime R_PACK = 10
comptime R_VNEW = 11
comptime R_VGET = 12
comptime R_SUM = 13
comptime R_LIST = 14
comptime R_LEN = 15
comptime R_OPT = 16
comptime R_ORELSE = 17
comptime R_OGET = 18
comptime R_OEQ = 19
comptime R_INDEX = 20
comptime R_SPAN = 21

# what an `if` does to one variable, for the path-dependent mutants and
# near misses: its branches move it (it was live), or reinitialize it (it
# was moved), in the then branch, the else branch, or both
comptime PLAN_MOVE = 0
comptime PLAN_REINIT = 1
comptime BR_THEN = 0
comptime BR_ELSE = 1
comptime BR_BOTH = 2
comptime PRE_NONE = 0
comptime PRE_MOVE = 1
"""The plan's variable is moved just before the `if`."""
comptime PRE_DECL = 2
"""The plan's variable is declared without a value just before the `if`."""

# how an atom uses its variable
comptime A_PLAIN = 0
comptime A_COPY = 1
comptime A_MOVE = 2

# what evaluation reached, for tuning the generator
comptime STAT_OWN = 0
comptime STAT_REQUIRED = 1
comptime STAT_OVERRIDE = 2
comptime STAT_DEFAULT = 3
comptime STAT_STATIC = 4
comptime STAT_GENERIC = 5
comptime STAT_K = 6
comptime STAT_K_SOURCE = 7
comptime STAT_MUT_CALL = 8
comptime STAT_MOVE = 9
comptime STAT_COPY = 10
comptime STAT_ASSIGN = 11
comptime STAT_LOOP = 12
comptime STAT_RES = 13
comptime STAT_RETURN = 14
comptime STAT_BREAK = 15
"""`break` and `continue`."""
comptime STAT_DEINIT = 16
"""Calls of `deinit self` methods."""
comptime STAT_REF = 17
"""Places evaluated that are spelled through a `ref`: a binding or an
accessor."""
comptime STAT_VALUE = 18
"""Value parameters read (`Self.n`, `V[k].n`, `Self.n` in a constant)."""
comptime STAT_VALUE_CALL = 19
"""Calls of functions with a value parameter (`def gN[n: Int](p0:
V[n])`)."""
comptime STAT_GENERIC_METHOD = 20
"""Calls of generic methods (`def m[U: Tr0](self, p0: U)`)."""
comptime STAT_WHERE = 21
"""Calls of methods gated by a struct's condition, and of functions with
a `where` clause."""
comptime STAT_ASSOC = 22
"""Methods, static methods and constants used through an associated type
(`T.E0.m1()`, `Self.E0.make1(x)`, `T.E0.K1`)."""
comptime STAT_RAISE = 23
"""`raise` statements executed."""
comptime STAT_CATCH = 24
"""Handlers run."""
comptime STAT_VWHERE = 25
"""Calls of functions with a `where` on their value parameter."""
comptime STAT_NESTED = 26
"""Values of nested associated types (`T.E0.E1`) made or read."""
comptime STAT_OWN2 = 27
"""Calls of methods with two parameters of their own."""
comptime STAT_CIF = 28
"""`comptime if` statements executed."""
comptime STAT_FINALLY = 29
"""`finally` clauses run."""
comptime STAT_ELSE = 30
"""`try` statements' `else` clauses run."""
comptime STAT_RERAISE = 31
"""Errors re-raised (`raise e^`)."""
comptime STAT_RAISING_METHOD = 32
"""Errors raised out of a method."""
comptime STAT_CARRY = 33
"""X2 errors (carrying a struct) raised."""
comptime STAT_MATCH = 34
"""`match`, `if` with a `case` clause, and `guard` statements executed."""
comptime STAT_PATTERN = 35
"""Patterns that matched (a `case` run, a clause that held)."""
comptime STAT_GUARD = 36
"""`guard` statements whose `else` ran."""
comptime STAT_COND = 37
"""Calls of functions with a parameter of a conditional type."""
comptime STAT_PACK = 38
"""Calls of variadic pack functions (forwarded ones too)."""
comptime STAT_TEQ = 39
"""Calls of functions with a type equality in their `where` (`where
T.E0 == S2`)."""
comptime STAT_SWHERE = 40
"""Calls of functions over a struct with a `where` of its own (`struct
V[n: Int] where n > 0`)."""
comptime STAT_KWHERE = 41
"""Calls of methods with a `where` on their own value parameter (`def
m[k: Int](self, p0: V[k]) where k >= 2`)."""
comptime STAT_EXT = 42
"""Calls of methods implemented in an `__extension` block."""
comptime STAT_KWARG = 43
"""Calls with a keyword argument, or using a default."""
comptime STAT_VARIANT = 44
"""`isa` tests run."""
comptime STAT_CONV = 45
"""Implicit conversions run."""
comptime STAT_OVERLOAD = 46
"""Calls of an overloaded function, or of a constructor of a struct with
`@implicit` ones."""
comptime STAT_UNION = 47
"""Places read or passed through a function returning a union origin
(`u0(x, y, 1)`)."""
comptime STAT_MUT_ACC = 48
"""Places read or passed through a `mut self` accessor."""
comptime STAT_HOLDER = 49
"""Holders (`var hN = H(Pointer(to=x))`) made."""
comptime STAT_OPTIONAL = 50
"""Optional subjects matched against `.Some` or `.None`."""
comptime STAT_CMATCH = 51
"""`comptime match` statements run."""
comptime STAT_COND_RET = 52
"""Calls of a function with a conditional result type."""
comptime STAT_COND_TRAIT = 53
"""Methods called on a value of an undecided conditional type, through a
trait both arms conform to."""
comptime STAT_MUT_PACK = 54
"""Calls of a `mut` pack function."""
comptime STAT_UNWRAP = 55
"""Variants unwrapped (`v^.unwrap[A]()`)."""
comptime STAT_VREPLACE = 56
"""Variants' payloads replaced (`v.replace[B, A](e)`)."""
comptime STAT_VTERN = 57
"""Ternaries on `v.isa[A]()` evaluated."""
comptime STAT_MDEFAULT = 58
"""Method calls that leave out parameters with defaults."""
comptime STAT_SIMD = 59
"""Trait methods called on an Int (through the SIMD extension)."""
comptime STAT_HOLD_FN = 60
"""Holders made by `hold`, passed through `pass_h`, or wrapped in `HW`."""
comptime STAT_HSET = 61
"""Holders reassigned."""
comptime STAT_SUM = 62
"""Values of the program's own `__union` and `__enum` types matched."""
comptime STAT_WCASE = 63
"""Iterations of `while case` loops."""
comptime STAT_AS = 64
"""`as` bindings bound."""
comptime STAT_TMATCH = 65
"""`comptime match T:` statements (type cases) run."""
comptime STAT_SUM_PLACE = 66
"""Matches of a variable, parameter or field of the program's own
`__union` and `__enum` types."""
comptime STAT_WCASE_VAR = 67
"""Iterations of `while case` loops on a variable."""
comptime STAT_REF_PAYLOAD = 68
"""Writes through a `ref` name bound to a payload of a union place."""
comptime STAT_ENUM_EQ = 69
"""Comparisons of enum values (`==`, `!=`)."""
comptime STAT_INIT_PAT = 70
"""Values matched against initializer-list patterns (`{f0 = p, ...}`)."""
comptime STAT_LIST = 71
"""Lists matched against list patterns."""
comptime STAT_APPEND = 72
"""`append`s run."""
comptime STAT_OR_ELSE = 73
"""`or_else` calls run."""
comptime STAT_OPT_VAR = 74
"""Matches of an Optional variable or parameter (in place)."""
comptime STAT_OVALUE = 75
"""`o.value()` run (on a present value, in `(o.value() if o else d)`)."""
comptime STAT_TAKE = 76
"""`o.take()` run (on a present value, in `(o.take() if o else d)`)."""
comptime STAT_OPT_EQ = 77
"""Comparisons of Optionals (`==`, `!=`)."""
comptime STAT_IF_SOME = 78
"""`if o:` statements run on Optional variables."""
comptime STAT_OPT_KNOWN = 79
"""`o.value()` and `o.take()` run where the context knows o holds a value
(an `if o:` body, a `.Some` case)."""
comptime STAT_OPT_NONE = 80
"""Comparisons of Optionals with None (`o == None`, `o is None`, ...)."""
comptime STAT_OPT_FOR = 81
"""Iterations of `for x in o` loops over Optionals."""
comptime STAT_OPT_SUBSCRIPT = 82
"""`o[]` run (where the context knows o holds a value)."""
comptime STAT_OPT_FIELD_BIND = 83
"""Names bound to an Optional field's payload in a struct pattern on a
variable (`S(f1=.Some(bN))`, or deeper: `S(f1=.Some(T(f0=bN)))`)."""
comptime STAT_OPT_RAISE = 84
"""`o[]` of an empty Optional run (raising `EmptyOptionalError[T]`)."""
comptime STAT_OPT_CAUGHT = 85
"""`EmptyOptionalError[T]` caught by its own typed handler."""
comptime STAT_OPT_DEEP_BIND = 86
"""Names bound inside an Optional field's payload pattern
(`S(f1=.Some(T(f0=bN)))`, `.Some(.k1(ref bN))`) tried on a field
holding a value."""
comptime STAT_OPT_DEEPER = 87
"""Names bound in an Optional field of an Optional field's payload
(`S(f1=.Some(T(f0=.Some(bN))))`) tried on a field holding a value."""
comptime STAT_UNION_OPT = 88
"""Optional payloads of the program's own unions matched by a case
pattern (`.k1(.Some(bN), _)`)."""
comptime STAT_LIST_FIELD = 89
"""Lists matched against list patterns in place in a field (`match
s.f1:`, `S(f1=[...])` on a variable)."""
comptime STAT_LIST_REF = 90
"""`ref` names bound into a list place by a list pattern (`[ref bN,
*_]`)."""
comptime STAT_INDEX = 91
"""Elements of lists read by index (`l[k]`)."""
comptime STAT_INDEX_SET = 92
"""Elements of lists (or their fields) assigned by index (`l[k] = e`,
`l[k].f0 = e`)."""
comptime STAT_LIST_FOR = 93
"""Iterations of a `for bN in l:` loop over a list place (bN a reference
into it), `for ref` or not."""
comptime STAT_LIST_FOR_REF = 94
"""Writes through a `for ref bN in l:` loop's name into the list."""
comptime STAT_ELEM_REF = 95
"""`ref rN = l[k]` bindings run."""
comptime STAT_ELEM_REF_USE = 96
"""Reads and writes of a list's element through such a binding."""
comptime STAT_INDEX_EXPR = 97
"""Reads and writes of a list's element at an index that isn't a literal
(index_expr)."""
comptime STAT_RANGE_LEN = 98
"""Iterations of a `for iN in range(len(l)):` loop."""
comptime STAT_LIST_LIST = 99
"""Lists of lists built (`List[List[E]]([...])`)."""
comptime STAT_NESTED_INDEX = 100
"""Reads and writes of an element of a list's element, `l[k][j]`."""
comptime STAT_ELEM_APPEND = 101
"""Appends to a list's element, `l[k].append(e)`."""
comptime STAT_SPAN_ARG = 102
"""Arguments passed for a Span parameter."""
comptime STAT_SPAN_WRITE = 103
"""Writes of an element through a mutable Span parameter."""
comptime STAT_SLICE = 104
"""Slices taken, `x[a:b]`."""
comptime STAT_MUT_SLICE = 105
"""Slices passed for a mutable Span parameter (written back)."""
comptime STAT_SPAN_LOCAL = 106
"""Span locals bound, `var vN = Span(l)` or `var vN = l[a:b]`."""
comptime STAT_LOOP_FIELD = 107
"""Fields no longer assigned after a loop that assigned them (the
loop-raise-field-hang workaround, counted when drawn)."""
comptime N_STATS = 108
comptime STAT_NAMES: List[String] = [
    "own",
    "required",
    "override",
    "default",
    "static",
    "generic",
    "K",
    "K_source",
    "mut_call",
    "move",
    "copy",
    "assign",
    "loop",
    "res",
    "return",
    "break",
    "deinit",
    "ref",
    "value",
    "value_call",
    "generic_method",
    "where",
    "assoc",
    "raise",
    "catch",
    "vwhere",
    "nested",
    "own2",
    "cif",
    "finally",
    "else",
    "reraise",
    "raising_method",
    "carry",
    "match",
    "pattern",
    "guard_exit",
    "cond",
    "pack",
    "teq",
    "swhere",
    "kwhere",
    "ext",
    "kwarg",
    "variant",
    "conv",
    "overload",
    "union",
    "mut_accessor",
    "holder",
    "optional",
    "cmatch",
    "cond_ret",
    "cond_trait",
    "mut_pack",
    "unwrap",
    "vreplace",
    "vtern",
    "mdefault",
    "simd",
    "hold_fn",
    "hold_set",
    "sum",
    "while_case",
    "as",
    "type_match",
    "sum_place",
    "while_case_var",
    "ref_payload",
    "enum_eq",
    "init_pat",
    "list",
    "append",
    "or_else",
    "opt_var",
    "opt_value",
    "opt_take",
    "opt_eq",
    "if_some",
    "opt_known",
    "opt_none",
    "opt_for",
    "opt_subscript",
    "opt_field_bind",
    "opt_raise",
    "opt_caught",
    "opt_deep_bind",
    "opt_deeper",
    "union_opt",
    "list_field",
    "list_ref",
    "index",
    "index_set",
    "list_for",
    "list_for_ref",
    "elem_ref",
    "elem_ref_use",
    "index_expr",
    "range_len",
    "list_list",
    "nested_index",
    "elem_append",
    "span_arg",
    "span_write",
    "slice",
    "mut_slice",
    "span_local",
    "loop_field",
]

# Stage 3: ill-typed mutants (DECL_FUZZ_MUTANTS=1). Each program gets one
# error of one kind; the compiler must reject it on a line marked
# `# MUTANT`.
comptime MU_TYPE = 0
"""An expression of another type where a type is expected."""
comptime MU_USE_MOVED = 1
"""A use of a moved variable."""
comptime MU_IMPLICIT_COPY = 2
"""`.copy()` or `^` left out on a value that isn't `ImplicitlyCopyable`."""
comptime MU_ASSIGN_READ = 3
"""An assignment to a read variable or its field."""
comptime MU_MUT_READ = 4
"""A read variable passed `mut`."""
comptime MU_ALIAS = 5
"""An argument overlapping a `mut` argument of the same call."""
comptime MU_MOVE_READ = 6
"""`^` on a read variable that isn't an Int."""
comptime MU_LOOP_MOVE = 7
"""A loop that moves an outer variable without reinitializing it."""
comptime MU_NO_METHOD = 8
"""A call of a method that the receiver's type doesn't have."""
comptime MU_BOUND = 9
"""A type argument that doesn't conform to its bound."""
comptime MU_MISSING = 10
"""A struct missing a required method or associated constant."""
comptime MU_SIG = 11
"""A method whose signature differs from its trait's."""
comptime MU_CAP = 12
"""A struct declared more copyable than its fields."""
comptime MU_MAYBE_MOVED = 13
"""A use, after an `if`, of a variable moved (or reinitialized) in only
some of its branches."""
comptime MU_MUT_UNINIT = 14
"""A `mut` argument moved out and not reinitialized on some path to the
return."""
comptime MU_UNINIT = 15
"""A use of a variable declared without a value (`var x: T`) and assigned
in only some branches of an `if`, or in a loop's body."""
comptime MU_RET_UNINIT = 16
"""An early `return` with a `mut` argument moved out."""
comptime MU_BREAK_MOVED = 17
"""A variable from outside a loop moved before a `break`, then used after
the loop."""
comptime MU_PARTIAL_USE = 18
"""A field moved out (`var v = x.f^`), then a use of x or x.f before the
field is reassigned."""
comptime MU_REF_ORIGIN = 19
"""A field accessor declared with another origin (`ref[self]`, or another
field's) than the field it returns."""
comptime MU_REF_MOVE = 20
"""`^` on a place spelled through a `ref` (`rN^`, `x.f0_ref()^`)."""
comptime MU_REF_RVALUE = 21
"""An assignment through an accessor of a temporary (`T(...).f0_ref() =
e`), which is immutable."""
comptime MU_VALUE = 22
"""A value of a struct with a value parameter, with another value
(`V[4](...)` or `V[Self.n + 1](...)`), where `V[3]` or `Self` is
expected, or a call of a function with a value parameter with another
value given explicitly (`g0[4](V[3](...))`)."""
comptime MU_WHERE = 23
"""A condition that doesn't hold: a call of a gated method (`def m(self)
where conforms_to(Self.T, TrN)`) on `B[X]` with X not conforming to
TrN; `B[X]` as a type argument whose bound only its conditional
conformance would give; or a type argument that fails a function's
`where`."""
comptime MU_WHERE_IMPL = 24
"""A struct's implementation of a method its conditional conformance
needs, gated by a stricter condition than the conformance's."""
comptime MU_ASSOC = 25
"""A struct binding an associated type to a type that doesn't conform to
its bound (`comptime E0 = S2` for `comptime E0: Tr1`)."""
comptime MU_UNHANDLED = 26
"""A `try` without a handler for one of the error types its body raises
(it has typed handlers only): "unhandled error types in try body"."""
comptime MU_RAISE_CTX = 27
"""A call of a raising function where nothing catches its error (a
function that doesn't raise, or raises another typed error)."""
comptime MU_RAISE_TYPE = 28
"""In a function that `raises Xk`, `raise Xj(...)` with j != k."""
comptime MU_VWHERE = 29
"""A call of a function with a `where` on its value parameter (`where n
>= 2`) that breaks it: with a value that fails it ("violated
constraint"), or with a symbolic one (`V[n + 1]`) for which the caller
knows no equal proposition ("lacking evidence"), even one implying it
(`n >= 3` doesn't give `n >= 1`)."""
comptime MU_INFER = 30
"""A call that leaves out the value of a parameter Mojo can't infer
(`g0(x)` for `def g0[n: Int](p0: V[n + 1])`): "it depends on an
unresolved parameter"; or the type of one no parameter mentions (`def
g0[T: Tr0, W: Tr1](p0: T) -> W`): "failed to infer parameter 'W'"."""
comptime MU_OWN2 = 31
"""A call of a method with two parameters of its own, `[U: TrN, k: Int]`,
that writes them in the wrong order, `x.m[3, S1](...)`: "parameter 'U'
has 'TrN' type, but value has type 'IntLiteral[3]'"."""
comptime MU_RAISE_IMPL = 32
"""A struct's implementation of a trait method that raises other than the
trait's declaration allows (it may raise the same, or nothing): `raises
X1` for `raises X0`, `raises X0` for `raises`, or raising for a method
that doesn't: "does not implement all requirements"."""
comptime MU_TRY_SCOPE = 33
"""A use, in a `try` statement's `else` or `finally` clause, of a
variable the `try` body declared: "use of unknown declaration"."""
comptime MU_TRY_MOVE = 34
"""An outer variable moved in a `try` statement's `else` clause, then
used in its `finally`: "use of uninitialized value"."""
comptime MU_PAT_FIELD = 35
"""A struct pattern naming a field its struct doesn't have: "'z' is not a
field of 'S1'"."""
comptime MU_PAT_TYPE = 36
"""A struct pattern for another type than its subject's: "cannot match
value of type 'S1' against pattern type 'S2'"."""
comptime MU_PAT_SCOPE = 37
"""A pattern's binding used out of its scope: in the `else` of an `if`
whose clause binds it, or of a `guard`: "use of unknown declaration"."""
comptime MU_GUARD_FALL = 38
"""A `guard` whose `else` falls through: "guard 'else' block must not
fall through"."""
comptime MU_PAT_VAR = 39
"""A `var` binding of a struct's field that isn't `ImplicitlyCopyable`
(it would be a copy): "cannot be implicitly copied"."""
comptime MU_COND_ARM = 40
"""An argument of the other arm's type for a parameter of a conditional
type, where the call's value (or what the caller knows) picks one arm:
"cannot be converted from 'W' to 'V[3]'"."""
comptime MU_COND_USE = 41
"""A value of a conditional type, where nothing picks its arm, used as a
value of one arm's type: "cannot be converted from 'V[n] if (n > 2) else
W' to 'V[n]'"."""
comptime MU_PACK_BOUND = 42
"""A call of a variadic pack function with an argument whose type doesn't
conform to the pack's bound: "does not conform to trait"."""
comptime MU_SWHERE = 43
"""A type `V[x]` of a struct with a `where` of its own (`struct V[n: Int]
where n > 0`) whose x fails it: a function whose signature uses `V[n +
1]` without the `where` that gives evidence for it ("invalid bindings in
signature: lacking evidence"), or an own method of V using `V[Self.n +
1]` without one."""
comptime MU_TEQ = 44
"""A call of a function with a type equality in its `where` (`where T.E0
== S2`) that breaks it: a type argument whose binding is another type
("violated constraint"), or a type parameter without an equal known one
("lacking evidence")."""
comptime MU_KWARG = 45
"""A call that gets its arguments wrong by keyword: an unknown one
(`p7=`), one already given positionally, a required one left out, a
keyword-only one given positionally ("unexpected keyword argument",
"missing required argument"), or a positional one after a keyword one
(a syntax error)."""
comptime MU_VARIANT = 46
"""`v[A]` (in a branch that knows v holds an A) where another type than A
is expected, not a Variant: "cannot be converted". (A Variant of another
order, `Variant[B, A](a)` for a `Variant[A, B]`, isn't an error there:
Variant's constructor is `@implicit` over any type, checked only when the
function is instantiated.)"""
comptime MU_CONV = 47
"""A value of type A where a B is expected, B with an `@implicit`
constructor from a type that has one from A but none from A itself (one
conversion only: "cannot be converted from 'A' to 'B'"), or a place of a
type B converts from passed for a `mut` B ("l-value of type 'A' cannot be
converted to reference")."""
comptime MU_AMBIG = 48
"""A call of an overloaded function (or of a struct's `@implicit`
constructors) whose arguments make two candidates tie for the fewest
conversions: "ambiguous call"."""
comptime MU_OVERLOAD = 49
"""Another function with a function's name and parameter types, the same
signature or one differing only in its return type or in one parameter
read instead of `mut` (or the other way round): "redefinition of
function". (Read and `var`, or `var` and `mut`, may overload.)"""
comptime MU_REF_UNION = 50
"""Through a function returning a reference with a union origin
(`u0(x, y, 1)`, x the place and y a decoy): a read-only decoy (a read
parameter) for a `mut` argument ("must be mutable"), a moved one ("use
of uninitialized value"), or the function declared with one origin,
`-> ref[p0] T` ("cannot return reference with incompatible origin")."""
comptime MU_REF_MUT = 51
"""A `mut self` accessor (`x.f0_mut()`) on a read-only variable: "invalid
use of mutating method on rvalue"."""
comptime MU_PAT_RO = 52
"""A write (an assignment, a `mut` argument) through a pattern's name
binding of a variable's field, which is read-only: "expression must be
mutable"."""
comptime MU_PAT_ENUM = 53
"""An enum-case pattern for a case Optional doesn't have (`.Nope(p)`:
"'Nope' is not a case of 'Optional[S1]'"), or on a struct subject
(`.Some(_)`: "cannot resolve inferred member")."""
comptime MU_COND_RET = 54
"""In a function with a conditional result type, a branch of its
`comptime if` returning the other arm: "cannot implicitly convert"."""
comptime MU_COND_METH = 55
"""On a value of an undecided conditional type, a method only one arm
has (its own, or of a trait the other doesn't conform to): "value has no
attribute"."""
comptime MU_PACK_MUT = 56
"""A `mut` pack call given a value that isn't a mutable place (an
rvalue, a read-only variable: "must be mutable"), or one place twice
("aliasing values passed mutably")."""
comptime MU_UNWRAP = 57
"""`v^.unwrap[A]()` on a read-only Variant variable ("cannot transfer out
of immutable reference"), or without the `^` on one that isn't
ImplicitlyCopyable ("cannot be implicitly copied")."""
comptime MU_VREPLACE = 58
"""`v.replace[B, A](e)` on a read-only Variant variable: "invalid use of
mutating method on rvalue"."""
comptime MU_HOLD_SET = 59
"""A holder reassigned a holder of another place of the same type (`hN =
hM`, `hN = hold(y)`): "cannot implicitly convert 'H[S, origin_of(y)]'
value to 'H[S, origin_of(x)]'"."""
comptime MU_PAT_ARITY = 60
"""A case pattern of the program's own union with a payload pattern too
many or too few (`.k1()`, `.k0(_)`: "expected 1 subpattern for union case
'k1', found 0"), or an enum's case with parentheses (`.e1()`: "enum case
'e1' has no associated value")."""
comptime MU_WHILE_MOVE = 61
"""A `while case` subject that moves an outer variable (`(U0.k1(v^) if
i2 < 3 else U0.k0())`), not reinitialized in the body: "use of
uninitialized value" at the move, which the next iteration reaches."""
comptime MU_SUM_CAP = 62
"""A union declared `Copyable` (or `ImplicitlyCopyable`) with a payload
type that isn't: "case 'k1' has non-'Copyable' payload type 'S'"."""
comptime MU_ENUM_CMP = 63
"""An ordering comparison of enum values (`n < N0.e1`): "'N0' does not
implement the '__lt__' method"."""
comptime MU_INIT_PAT = 64
"""An ill-formed initializer-list pattern: positional (`{1, x}`:
"initializer-list patterns require field names"), a field twice
(`{f0 = 1, f0 = _}`: "duplicate field 'f0' in initializer-list
pattern"), or one for an Int (`{f0 = _}`: "'f0' is not a field of
'Int'")."""
comptime MU_LIST_STAR = 65
"""A list pattern with two stars (`[*_, x, *_]`): "multiple starred
expressions in list pattern"."""
comptime MU_LIST_INVAL = 66
"""In a case of a `match` on a list variable, an `append` to it, then a
use of a name the pattern bound into it: "use of invalidated interior
reference" (both lines marked)."""
comptime MU_OPT_IMPLICIT = 67
"""An argument for an `Optional[S]` parameter that is a place of S, which
isn't ImplicitlyCopyable, converted implicitly (the conversion takes an
owned value): "value of type 'S' cannot be implicitly copied"."""
comptime MU_OPT_COPY = 68
"""`(o.value() if o else d)` without `.copy()` for a payload that isn't
ImplicitlyCopyable: "value of type 'S' cannot be implicitly copied"."""
comptime MU_OPT_TAKE = 69
"""`(o.take() if o else d)` on a read parameter: "invalid use of mutating
method on rvalue of type 'Optional[S]'"."""
comptime MU_EREF_INVAL = 71
"""After `ref rN = l[k]` on a mutable list, `l.append(e)`, then a use
of rN: "use of invalidated interior reference 'l["element"]'" (both
lines marked)."""
comptime MU_OPT_EQ = 70
"""`==` or `!=` between Optionals of a struct, which isn't Equatable: "no
matching method in call to '__eq__'"."""
comptime MU_SPAN_RO = 72
"""`p[k] = e` through a read-only `Span[E, _]` parameter p: "expression
must be mutable in assignment"."""
comptime MU_FOR_VAR = 73
"""`for var bN in l:` over a list place whose elements aren't
ImplicitlyCopyable: "value of type '_ListIter[S, origin_of(l)].Element'
cannot be implicitly copied" (at the list)."""
comptime MU_SPAN_INVAL = 74
"""While a name into a mutable list l is live (`ref rN = l[k]`, or a list
pattern's name), a call passing l for a mutable or inferred Span
parameter, then a use of the name: "use of invalidated interior
reference 'l["element"]'" (both lines marked)."""
comptime N_MU = 75
comptime MU_NAMES: List[String] = [
    "type",
    "use_moved",
    "implicit_copy",
    "assign_read",
    "mut_read",
    "alias",
    "move_read",
    "loop_move",
    "no_method",
    "bound",
    "missing",
    "sig",
    "cap",
    "maybe_moved",
    "mut_uninit",
    "uninit",
    "ret_uninit",
    "break_moved",
    "partial_use",
    "ref_origin",
    "ref_move",
    "ref_rvalue",
    "value",
    "where",
    "where_impl",
    "assoc",
    "unhandled",
    "raise_ctx",
    "raise_type",
    "vwhere",
    "infer",
    "own2",
    "raise_impl",
    "try_scope",
    "try_move",
    "pat_field",
    "pat_type",
    "pat_scope",
    "guard_fall",
    "pat_var",
    "cond_arm",
    "cond_use",
    "pack_bound",
    "swhere",
    "teq",
    "kwarg",
    "variant",
    "conv",
    "ambiguous",
    "overload",
    "ref_union",
    "ref_mut",
    "pat_ro",
    "pat_enum",
    "cond_ret",
    "cond_meth",
    "pack_mut",
    "unwrap",
    "vreplace",
    "hold_set",
    "pat_arity",
    "while_move",
    "sum_cap",
    "enum_cmp",
    "init_pat",
    "list_star",
    "list_inval",
    "opt_implicit",
    "opt_copy",
    "opt_take",
    "opt_eq",
    "eref_inval",
    "span_ro",
    "for_var",
    "span_inval",
]
comptime MU_ODDS = 6
"""Each chance to apply the mutation is taken 1 time in MU_ODDS."""
comptime MARK = "@@M@@"
"""In generated text, marks the line of the mutation."""

# Near misses (DECL_FUZZ_NEAR=1): well-typed programs, each with one
# construct of a kind drawn first that is valid but close to an error; the
# compiler must accept them and agree with the evaluator. Marked `# NEAR`.
comptime NR_DISJOINT = 0
"""`mut` (or read) arguments that are disjoint fields of one variable."""
comptime NR_READ_ALIAS = 1
"""Read arguments overlapping each other, or a read receiver."""
comptime NR_REINIT = 2
"""A variable moved, then reinitialized (in a loop: in one iteration)."""
comptime NR_MOVE_COPY = 3
"""`f(x^, x.copy())`: later arguments use x, which moves at the call."""
comptime NR_DISCARD_MOVE = 4
"""`_ = x^`, which keeps x alive, then a use of x."""
comptime NR_MAYBE_MOVED = 5
"""A variable moved in some branches of an `if`, then reinitialized, or
not used again (destroyed on the other paths)."""
comptime NR_REINIT_PATHS = 6
"""A moved variable reinitialized in both branches of an `if` (or in one,
then after the `if`), then used."""
comptime NR_MUT_REINIT = 7
"""A `mut` argument moved out and reinitialized on every path to the
return."""
comptime NR_DEFERRED = 8
"""A variable declared without a value (`var x: T`), assigned in both
branches of an `if` (or in one, then after it; or in a loop's body), then
used; or assigned in one branch and not used again."""
comptime NR_EARLY_RETURN = 9
"""An `if` whose returning branch is the one that leaves a variable moved
(or unassigned), then a use of it after the `if`."""
comptime NR_LOOP_EXIT = 10
"""A variable from outside a loop moved before a `break` (then assigned
after the loop and used, or not used again), or moved and reinitialized
before a `continue`."""
comptime NR_PARTIAL_MOVE = 11
"""A field moved out (`var v = x.f^`), perhaps other statements, then the
field reassigned (perhaps in both branches of an `if`) and x used."""
comptime NR_DEINIT_DROP = 12
"""At the end of a `deinit self` method, a field moved out of self and not
reassigned (an error in any other method)."""
comptime NR_DEINIT_MOVE = 13
"""At the end of a `deinit self` method, self moved out whole (`var v =
self^`) and not reassigned (an error for a `mut` argument)."""
comptime NR_REF_REINIT = 14
"""`ref rN = x` (or a field of x), x moved and reinitialized, then a use
of rN: the binding is to the place, not to the value."""
comptime NR_VALUE_EXPR = 15
"""In a struct with a value parameter, a value of Self written with an
equal expression (`V[Self.n + 0](...)`, `V[0 + Self.n]`, ...); and
anywhere, a type with a value parameter as its argument written so
(`V[n * 1]`, in a signature too)."""
comptime NR_RENAME = 16
"""A struct's implementation of a generic trait method names its type
parameter `W` where the trait says `U`."""
comptime NR_WHERE = 17
"""A call of a gated method on `B[X]` with X conforming to the condition
(often through a refinement, or a type parameter's bound)."""
comptime NR_ASSOC = 18
"""In a struct's declarations and bodies, a type its associated type is
bound to written `Self.E<t>`."""
comptime NR_UNREACHABLE = 19
"""A handler that can't be reached (a type caught before, or not raised,
or after `except:`), which Mojo only warns about; its body doesn't use
its binding (DECL_FUZZ_NO_UNREACHABLE_WORKAROUND=1 lets it)."""
comptime NR_VWHERE = 20
"""A call whose `where` on a value parameter only a `comptime assert`
gives evidence for: the assert, at the start of the caller's body, is
implied by the caller's own `where` but isn't equal to any of it (`where
n >= 3` and `comptime assert n - 1 >= 0`)."""
comptime NR_OWN2 = 21
"""The same call with both by keyword, k first: `x.m[k=3, U=S1](...)`."""
comptime NR_TRY_MOVE = 22
"""The try_move mutant's `else` reinitializes the variable after moving
it, so that the `finally` can use it."""
comptime NR_COND = 23
"""A value of a conditional type used as its arm's, under a `comptime if`
on the proposition written in another form than the type's (`2 < n` for
`n > 2`), or in a function whose `where` (or `comptime assert`) is it."""
comptime NR_SWHERE = 24
"""A signature using `V[n + 1]` (or `V[n - 1]`, `V[k + 1]`) of a struct
with a `where` of its own, with the evidence that needs: the struct's
proposition shifted, `where n + 1 > 0` for `where n > 0` (which isn't
evidence for it)."""
comptime NR_TEQ = 25
"""A call of a function with a type equality in its `where` on a type
parameter, whose evidence is the caller's `where` written the other way
round (`S2 == T.E0` for `T.E0 == S2`)."""
comptime NR_KWARG = 26
"""A call whose keyword arguments are written in another order than the
parameters', or skip a parameter with a default (`g0(x, p3=y)`): Mojo
evaluates them as written."""
comptime NR_VARIANT = 27
"""`v[A]` in the `else` of `if v.isa[B]():`, with two alternatives (v
holds an A there)."""
comptime NR_CONV = 28
"""A variable of a type that isn't ImplicitlyCopyable passed by
conversion for an owned (`var`) parameter, without `^` or `.copy()`: the
`@implicit` constructor only reads it."""
comptime NR_OVERLOAD = 29
"""A call that another candidate (an overload, or another constructor)
could take too, with more conversions."""
comptime NR_REF_UNION = 30
"""A function returning a union origin given two disjoint fields of one
variable (`u0(x.f0, x.f1, 1)`), a read-only decoy for a read (the result
is then immutable), or the place twice (`u0(x, x, 1)`: since nightly
2026112805, two `ref` parameters may take one mutable place; 2026112705
rejected it as aliasing)."""
comptime NR_PAT_REF = 31
"""A write through a pattern's `ref` name binding (`case S1(f0=ref b3) =
v` then `b3 = e`): it writes the subject's field."""
comptime NR_PACK_MUT = 32
"""A `mut` pack call given two disjoint fields of one variable
(`pk0(v.f0, v.f1)`)."""
comptime NR_VREPLACE = 33
"""After `v.replace[B, A](e)` in the body of `if v.isa[A]():`, `v[B]`: v
holds a B there."""
comptime NR_HOLD_SET = 34
"""A holder reassigned another holder of its place, or `hold` of another
spelling of it (a binding, an accessor): the same origin."""
comptime NR_WHILE_MOVE = 35
"""A `while case` subject that moves an outer variable, which the body
reinitializes on every path back to the test (and before a `break`); after
the loop it's maybe-moved (the test's other branch doesn't move it)."""
comptime NR_REF_PAYLOAD = 36
"""A write through a `ref` name bound to a payload of a union place
(`case .k1(ref b3): b3 = e`), which changes the place."""
comptime NR_INIT_ORDER = 37
"""A struct or initializer-list pattern naming its fields out of their
declaration order (`{f1 = x, f0 = 1}`), which matches by name."""
comptime NR_LIST_COPY = 38
"""In a case of a `match` on a list variable, an `append` to a copy of
it, then a use of a name the pattern bound into it: the names still
refer to the list."""
comptime NR_OPT_IMPLICIT = 39
"""An argument for an `Optional[T]` parameter that is a T, a temporary
or a move (or any T for an ImplicitlyCopyable one), or `None`,
converted implicitly."""
comptime NR_OPT_NONE = 40
"""`o == None`, `o != None` (or `None == o`, `None != o`) of an Optional
of a struct, which isn't Equatable: `__eq__` with None needs nothing of
the payload (unlike opt_eq)."""
comptime NR_FOR_VAR = 41
"""`for var bN in v:` over a list value (a copy, a move or a temporary)
whose elements aren't ImplicitlyCopyable: List's owning iterator gives
each element owned (unlike for_var over a place)."""
comptime NR_SLICE_LIVE = 42
"""While `ref rN = l[k]` is live, a call passing a slice of l, `l[a:b]`,
for a mutable or inferred Span parameter, then a use of rN: a slice's
origin is l's elements', and borrowing them invalidates nothing (unlike
span_inval)."""
comptime N_NR = 43
comptime NR_NAMES: List[String] = [
    "disjoint",
    "read_alias",
    "reinit",
    "move_copy",
    "discard_move",
    "maybe_moved",
    "reinit_paths",
    "mut_reinit",
    "deferred",
    "early_return",
    "loop_exit",
    "partial_move",
    "deinit_drop",
    "deinit_move",
    "ref_reinit",
    "value_expr",
    "rename",
    "where",
    "assoc",
    "unreachable",
    "vwhere",
    "own2",
    "try_move",
    "cond_refine",
    "swhere",
    "teq",
    "kwarg",
    "variant",
    "conv",
    "overload",
    "ref_union",
    "pat_ref",
    "pack_mut",
    "vreplace",
    "hold_set",
    "while_move",
    "ref_payload",
    "init_order",
    "list_copy",
    "opt_implicit",
    "opt_none",
    "for_var_value",
    "slice_live",
]
comptime MARK_NEAR = "@@N@@"
"""In generated text, marks the line of the near miss."""

comptime BIN_OPS: List[String] = ["+", "-", "*", "&", "|", "^"]
comptime CMP_OPS: List[String] = ["<", "==", "!="]
comptime LITERALS: List[String] = [
    "0",
    "1",
    "2",
    "(-1)",
    "7",
    "(-3)",
    "100",
    "9223372036854775807",
    "4611686018427387904",
    "(-1000003)",
]
comptime LITERAL_VALUES: List[Int] = [
    0,
    1,
    2,
    -1,
    7,
    -3,
    100,
    9223372036854775807,
    4611686018427387904,
    -1000003,
]


def raises_text(r: Int) -> String:
    """A signature's ` raises` clause for FnDecl.raise_ty r."""
    if r == -2:
        return " raises"
    if r >= 0:
        return String(" raises X", r)
    return ""


comptime PRELUDE_HEAD = """from std.benchmark import black_box
from std.collections.optional import EmptyOptionalError
from std.utils import Variant
from std.ffi import external_call


def _use[T: AnyType](x: T):
    pass


def _lsum(l: List[Int]) -> Int:
    var t = 0
    for x in l:
        t += x
    return t


"""

comptime RUN_TIME_RES = """# (bits 42-44 of the address are 6: tcmalloc, Mojo's allocator, tags its
# regions there with 0, 3 or 4, and puts them at random addresses with
# those bits; at 0x100000000000, its NORMAL region took the page now and
# then; the kernel maps far higher)
comptime _LEDGER = 0x180000000000


def _live() -> Pointer[Int, MutUntrackedOrigin]:
    \"\"\"The number of live `Res` values, at a fixed address (no globals).\"\"\"
    return Pointer[Int, MutUntrackedOrigin](unsafe_from_address=_LEDGER)


def _ledger_init():
    # PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE
    # (an address mmap doesn't hand out: one taken would make the counts
    # land in other memory)
    # (exit status 75, EX_TEMPFAIL: the oracle runs it again, in a new
    # address space, and skips the program if that keeps failing)
    var at = external_call["mmap", Int](_LEDGER, 4096, 3, 0x100022, -1, 0)
    if at != _LEDGER:
        print("LEDGER_MAP_FAILED")
        external_call["exit", NoneType](75)


def _check(i: Int):
    if _live()[] != 0:
        print("UNBALANCED", i, _live()[])
        _live()[] = 0


struct Res(Copyable):
    var val: Int

    def __init__(out self, val: Int):
        self.val = val
        _live()[] += 1

    def __init__(out self, *, copy: Self):
        self.val = copy.val
        _live()[] += 1

    def __deinit__(deinit self):
        _live()[] -= 1


def _born():
    _live()[] += 1


def _died():
    _live()[] -= 1


"""

comptime COMPILE_TIME_RES = """def _born():
    pass


def _died():
    pass


struct Res(Copyable):
    var val: Int

    def __init__(out self, val: Int):
        self.val = val

    def __init__(out self, *, copy: Self):
        self.val = copy.val


"""


def env_int(name: String, default: Int) -> Int:
    """The integer in environment variable `name`, or `default`."""
    try:
        var v = getenv(name)
        return Int(v) if v.byte_length() > 0 else default
    except:
        return default


def has(lst: List[Int], x: Int) -> Bool:
    for y in lst:
        if y == x:
            return True
    return False


comptime ELEM_Q = 1 << 24
"""List place codes (list_places): v * 64 + f + 1 for a variable or its
field f (f = -1: the variable), plus (k + 1) * ELEM_Q for element k of
such a list of lists, `l[k]` (a place while the context knows l has more
than k elements)."""


def qv(q: Int) -> Int:
    """List place q's variable."""
    return (q % ELEM_Q) // 64


def qf(q: Int) -> Int:
    """List place q's field of its variable, or -1."""
    return (q % ELEM_Q) % 64 - 1


def qk(q: Int) -> Int:
    """List place q's element index, or -1 when it isn't an element."""
    return q // ELEM_Q - 1


def qbase(q: Int) -> Int:
    """The list a list place's element is in (q itself when it isn't
    one)."""
    return q % ELEM_Q


def has_later(order: List[Int], j: Int) -> Bool:
    """Whether order has a parameter after j."""
    for k in order:
        if k > j:
            return True
    return False


def index_of(lst: List[Int], x: Int) -> Int:
    for i in range(len(lst)):
        if lst[i] == x:
            return i
    return -1


def pick(mut data: ConjectureData, n: Int) raises -> Int:
    """An index in 0..n-1."""
    return data.draw(integers(0, n - 1))


def draw_conv(mut data: ConjectureData, mut_often: Bool = False) raises -> Int:
    """Read 1/2, `var` 1/3, `mut` 1/6 of the time.

    A call with a `mut` argument goes only at the root of a statement, so
    `mut` arguments would otherwise rule out most calls. With mut_often
    (for mutants that need `mut` arguments), read 1/3, `var` 1/6, `mut`
    1/2."""
    var c = data.draw(integers(0, 5))
    if mut_often:
        return CONV_READ if c <= 1 else (CONV_VAR if c == 2 else CONV_MUT)
    if c <= 2:
        return CONV_READ
    return CONV_VAR if c <= 4 else CONV_MUT


@fieldwise_init
struct TraitDecl(Copyable):
    var parents: List[Int]
    var methods: List[Int]
    """Methods declared in this trait (not its parents), static make too."""
    var has_k: Bool
    """Whether it declares `comptime K<t>: Int`."""
    var make: Int
    """Its `@staticmethod def make<t>(x: Int) -> Self`, or -1."""
    var cap: Int
    """CAP_C or CAP_IC: what it requires of its conforming types."""
    var strengthens: Bool
    """Whether it adds `ImplicitlyCopyable` to Copyable parents."""
    var assoc: Int
    """The bound of its associated type `comptime E<t>: TrU` (U), or -1."""


@fieldwise_init
struct Prop(Copyable):
    """A proposition about a value parameter n: `n + c >= k` (ge) or `n + c
    <= k`. Mojo compares them symbolically, as this canonical form: `n >
    k - 1` is `n >= k`, and `1 + n` is `n + 1`, but `n - 1 >= 0` isn't
    `n >= 1`."""

    var c: Int
    var ge: Bool
    var k: Int
    var form: Int
    """How it's written (prop_text)."""


@fieldwise_init
struct CondT(Copyable):
    """A conditional type's parts: `(a if x + c >= k else b)` (`<=` unless
    ge), x the PARAM of a value parameter, the proposition written in form
    (as a Prop's)."""

    var x: Int
    var c: Int
    var ge: Bool
    var k: Int
    var a: Int
    var b: Int
    var form: Int


@fieldwise_init
struct PackDecl(Copyable):
    """`def pk<j>[*Ts: Tr<bound>](*args: *Ts) -> Int`: either it combines
    `args[i].<method>(<margs>)` over the pack with `comptime for` (margs:
    expressions of concrete types, drawn with the bodies; method -1 if
    that got stuck, adding 1 per element), or it returns a call of pack
    function callee on items (`*args`, -1, or an expression of a type
    conforming to the callee's bound)."""

    var bound: Int
    var method: Int
    var margs: List[Int]
    var callee: Int
    var items: List[Int]
    var item_tys: List[Int]
    var rank: Int
    var is_mut: Bool
    """`mut *args`: its method may be `mut self`, its calls take mutable
    places (at a statement's root), and forwarding to a `mut` one it
    passes `*args` once."""


@fieldwise_init
struct MethodDecl(Copyable):
    var name: String
    var trait_id: Int
    """The declaring trait, or -1 for a struct's own method."""
    var struct_id: Int
    """The struct of an own method, or -1."""
    var is_static: Bool
    var self_conv: Int
    var params: List[Int]
    """Parameter types, without `self`. In a trait, PARAM 0 is `Self`; in a
    generic struct, the struct's `T`."""
    var convs: List[Int]
    var ret: Int
    var rank: Int
    var has_default: Bool
    var body: Int
    """Default body (trait methods) or the body (own methods), or -1."""
    var mbound: Int
    """For a generic method, the bound of its own type parameter `U`
    (PARAM 1; its first parameter has type U), else -1."""
    var mvalue: Int
    """For a method with a value parameter `k` instead (PARAM 1, `[k:
    Int]`; its first parameter has type `V[k]`), the struct V, else -1.
    With both, the method has two parameters of its own, `[U: TrN, k:
    Int]` (PARAM 1 and 2), and its first two parameters are U and
    `V[k]`."""
    var vwhere: List[Prop]
    """For an own method of a struct with a value parameter, the
    propositions about `Self.n` (PARAM 0) in its `where`."""
    var kwhere: List[Prop]
    """For an own method with a value parameter k, the propositions about
    k (PARAM k_index) in its `where`."""
    var raise_ty: Int
    """What it raises (as FnDecl.raise_ty). A struct's implementation of a
    trait's may raise nothing instead (StructDecl.impl_raises)."""


@fieldwise_init
struct StructDecl(Copyable):
    var name: String
    var generic: Bool
    var bound: Int
    """The bound of `T` (generic structs), or -1."""
    var cap: Int
    var fields: List[Int]
    """Field types; field 0 of a generic struct is `Self.T`."""
    var traits: List[Int]
    """Declared conformances."""
    var own: List[Int]
    var impl_methods: List[Int]
    """Trait methods this struct implements (required ones and overrides)."""
    var impl_bodies: List[Int]
    var k_traits: List[Int]
    """The traits whose `K<t>` this struct defines..."""
    var k_values: List[Int]
    """...as this constant..."""
    var k_sources: List[Int]
    """...plus `Self.T.K<source>` when the source isn't -1."""
    var counted: Bool
    """Whether its constructors and `__deinit__` are its own, counting
    its values in the ledger (only when `Movable` or `Copyable`)."""
    var refs: List[Bool]
    """Per field, whether it has an accessor `def fK_ref(ref self) ->
    ref[self.fK] T`."""
    var valued: Bool
    """Whether it has a value parameter, `[n: Int]` (never with `T`)..."""
    var values: List[Int]
    """...and the values it's used with outside its own bodies."""
    var cond: Int
    """A generic struct's conditional conformance, `TrX where
    conforms_to(T, TrY)`: X, or -1..."""
    var cond_req: Int
    """...Y..."""
    var cond_where: Bool
    """...and whether its implementations of the methods only X needs are
    gated by the same condition (they needn't be)."""
    var a_traits: List[Int]
    """The traits whose associated types it binds..."""
    var a_types: List[Int]
    """...to these types (in its own terms: `Self.T`, Self, ...)."""
    var impl_plan: List[Int]
    """The trait methods it will implement (drawn before the bodies, so
    that calls know what each raises)..."""
    var impl_raises: List[Int]
    """...and what each implementation raises: the trait's, or nothing."""
    var swhere: List[Prop]
    """For a valued struct, the propositions about n in its own `where`
    (`struct V[n: Int] where n > 0`): every `V[x]` needs evidence for
    them, with x for n, except in V's bodies (for `Self.n`)."""
    var ext: List[Int]
    """Declared conformances written in `__extension` blocks instead, one
    each (`__extension S0(Tr1):`), with the implementations of the
    methods only they give."""
    var own_ext: Bool
    """Whether its own methods are in a bare `__extension S0:` block."""


@fieldwise_init
struct FnDecl(Copyable):
    var name: String
    var bounds: List[Int]
    """One trait bound per type parameter (`T`, `U`)."""
    var params: List[Int]
    """Parameter types; parameter i < len(bounds) has type PARAM i."""
    var convs: List[Int]
    var ret: Int
    var rank: Int
    var body: Int
    var wheres: List[Int]
    """Per type parameter, a trait it must also conform to (`where
    conforms_to(T, TrN)`; its body doesn't use it), or -1."""
    var raise_ty: Int
    """What it raises: -1 nothing, -2 Error (`raises`), k for `raises
    Xk`."""
    var vwhere: List[Prop]
    """Propositions about its value parameter in its `where` (joined by
    `and`)..."""
    var asserts: List[Prop]
    """...and in `comptime assert`s at the start of its body (implied by
    them)."""
    var wparam: Int
    """Its type parameter that no parameter's type mentions (the last one,
    which calls write), or -1."""
    var teq_x: List[Int]
    """Per type parameter T, the trait x of a type equality in its `where`,
    `T.E<x> == A` (opaque: it gives the body nothing), or -1..."""
    var teq_a: List[Int]
    """...A, a concrete type..."""
    var teq_form: List[Int]
    """...and how it's written: 0 `T.E<x> == A`, 1 `A == T.E<x>`."""
    var defaults: List[Int]
    """Per parameter, its default value (an expression of no variables,
    default_expr), or -1; the ones with one are the last."""
    var kwonly: Int
    """The first keyword-only parameter (`*,` before it), or -1."""
    var conv: Int
    """For an `@implicit` constructor of struct conv (written in its body:
    `@implicit def __init__(out self, p0: A)`, its single parameter, the
    body's returns `self = e`), else -1. Its name is the struct's."""
    var posonly: Int
    """How many of the first parameters are positional-only (`/` after
    them): required ones, before any keyword-only one."""


@fieldwise_init
struct Body(Copyable):
    var stmts: List[Int]
    var ret: Int
    var self_print: Int
    """The type written `Self` in this body and its signature, or -1."""
    var died: Bool
    """Whether its final return calls `_died()` first (a counted struct's
    `deinit self` method, with self not moved out whole)."""
    var names: List[String]
    """The names of the parameters in scope (a generic method's `U` may be
    renamed)."""


@fieldwise_init
struct Expr(Copyable):
    var kind: Int
    var a: Int
    """Literal value, variable slot, operator, field, method or function."""
    var ty: Int
    """Its static type, in its context."""
    var kids: List[Int]
    var tys: List[Int]
    """Type arguments of E_CALL; the type of E_STATIC and E_K."""
    var text: String


@fieldwise_init
struct Stmt(Copyable):
    var kind: Int
    var target: Int
    """The place assigned (S_ASSIGN); 1 for a `while` loop, 2 for a
    `while case` loop (S_FOR; e: its clause set, orelse: its `else`), 3
    for a loop over an Optional (S_FOR; e: the Optional), 4 for a loop
    over a list (S_FOR; e: the list, e2: 1 for a place, a: 1 for `for
    ref`, 2 for `for var`), 1 for a
    `comptime match` on a type (S_CMATCH); or -1."""
    var e: Int
    """The value (S_VAR, S_ASSIGN, S_EXPR) or the left operand (S_IF); -1
    for `var x: T` (S_VAR with no value)."""
    var e2: Int
    """The right operand of the condition (S_IF), or -1."""
    var a: Int
    """The comparison (S_IF), the trip count (S_FOR), or 1 for a `return`
    that calls `_died()` first (S_RETURN)."""
    var body: List[Int]
    var orelse: List[Int]
    var name: String
    """The variable declared (S_VAR; with its type, `vN: T`, when it has no
    value) or the loop variable (S_FOR)."""


@fieldwise_init
struct PatNode(Copyable):
    """A pattern (PK_*)."""

    var kind: Int
    var ty: Int
    """The type it matches."""
    var a: Int
    var b: Int
    var push: Bool
    """Whether it adds a variable (a PK_BIND or PK_VAR)."""
    var name: String
    """A binding's name, or a struct pattern's head."""
    var fields: List[Int]
    var kids: List[Int]


@fieldwise_init
struct Clause(Copyable):
    """A clause: CL_BOOL `l op r`, or CL_CASE `case <pattern l> =
    <subject>`, the subject a variable (subj: its slot, text: its name),
    an expression or a tuple's elements (sexprs), or a `match`'s (neither)."""

    var kind: Int
    var op: Int
    var l: Int
    var r: Int
    var subj: Int
    var sexprs: List[Int]
    var text: String


@fieldwise_init
struct Ctx(Copyable):
    """Γ with each variable's kind and state, the type parameters in scope,
    the rank of the body, and the exclusivity state of the statement being
    drawn."""

    var names: List[String]
    var types: List[Int]
    var kinds: List[Int]
    var live: List[Bool]
    var move_depth: List[Int]
    """The block depth where a dead variable was moved."""
    var touched: List[Bool]
    """Used in the current statement (so no longer movable or mut-able)."""
    var excl: List[Bool]
    """Passed as `mut` in the current statement (so unusable in it)."""
    var taken: List[Int]
    """The places passed as `mut` in the current statement (v * 64 + f +
    1), for mutants that overlap them."""
    var interior: List[Int]
    """The variables a reference into an Optional payload of was read
    from in the current statement (`o.value()`, `o[]`): it lives to the
    end of the expression, and a `v.fN_mut()` or a call given a holder of
    v (with its mutable origin) would be "use of invalidated interior
    reference" (`spell` makes neither, nor a holder of a pattern's name
    into v, which has v's origin: Ctx.alias_of)."""
    var bounds: List[Int]
    var param_names: List[String]
    var rank: Int
    var self_print: Int
    var pool: List[Int]
    """The types this context draws from."""
    var depth: Int
    var loop_base: Int
    """The first variable declared in the innermost loop body (0 outside
    loops): the ones before it are used again by the next iteration."""
    var no_move: Int
    """Inside a ternary branch, where moves would be conditional."""
    var const_if: Int
    """Inside a branch of an `if` whose condition is a constant."""
    var const_tern: Int
    """Inside a branch of a ternary whose condition is a constant, which
    Mojo checks under the assumption `not True` (modular/modular#7770): it
    proves a conditional type's proposition there (`assume_dead`)."""
    var discard: Bool
    """The next expression drawn is the root of `_ = e`, which Mojo
    evaluates without copying (`_ = x.f` of a `Copyable` field is fine)."""
    var counter: Int
    """For fresh local names."""
    var ret: Int
    """The body's result type (for early returns), or -1."""
    var in_loop: Int
    """How many loops the context is in."""
    var in_finally: Int
    """How many `finally` clauses it's in."""
    var loop_live: List[Bool]
    """Which variables were live at the start of the innermost loop's body
    (`break` and `continue` reinitialize those moved since)."""
    var parent_base: Int
    """The loop_base of the loop around the innermost one (0 if none)."""
    var break_var: Int
    """A variable moved before a `break` (break_moved, loop_exit), dead
    after the loop, or -1."""
    var no_exit: Int
    """Inside statements drawn while a field is moved out (no early exit
    there: it would reassign the variable whole)."""
    var region_loops: Int
    """`in_loop` where those statements start, or -1: a loop there gets no
    loop inside it (the workaround in `partial_stmts`)."""
    var ref_names: List[String]
    """The `ref` bindings in scope: each one's name..."""
    var ref_var: List[Int]
    """...the variable it's a place in..."""
    var ref_field: List[Int]
    """...the field of it (-1 for the whole variable)..."""
    var ref_depth: List[Int]
    """...the block depth of its declaration (it goes out of scope at the
    end of that block)..."""
    var ref_ro: List[Bool]
    """...and whether it's read-only (a pattern's binding)."""
    var eref_names: List[String]
    """The `ref rN = l[k]` bindings in scope (eref_stmt): each one's
    name..."""
    var eref_place: List[Int]
    """...the element, q * 8 + k (q the list place, as in list_places)..."""
    var eref_depth: List[Int]
    """...and the block depth of its declaration."""
    var range_ix: List[Int]
    """The variables of the `for iN in range(len(l)):` loops in scope,
    indexes of l (index_expr)..."""
    var range_place: List[Int]
    """...and l's place (as in list_places)."""
    var sl_var: List[Int]
    """The Span locals in scope (span_local_stmt), `var vN = Span(l)` or
    `var vN = l[a:b]`: each one's variable..."""
    var sl_frozen: List[Int]
    """...how many entries `frozen` had before its root variable was frozen
    for it..."""
    var sl_isa: List[Int]
    """...and how many isa_ro had (span_thaw restores both at the end of
    its block)."""
    var lf_loop: List[String]
    """The fields assigned inside loops so far (`x.<f>`, or a wrapper's
    `wN.h`; names are unique in a body)..."""
    var lf_block: List[String]
    """...and those not to be assigned again: Mojo hangs on a field assigned
    in a loop before a raise that leaves the function, then again after
    the loop (mojo-bugs/unfiled/loop-raise-field-hang)."""
    var isa_ro: List[Int]
    """The variables an `isa` test makes read-only in its branches (FM's
    rule, not Mojo's: an owned one can be moved there), and those a case
    pattern binds into (see `freeze`)."""
    var alias_of: List[Int]
    """Per variable: for a name a case pattern bound into a place of a
    union (a reference to a payload; `var` names copy), the variable
    holding the place, else -1. Its names share the place's origin: one
    passed `mut` excludes the others and the variable from the
    statement (Mojo: "aliasing values passed mutably"), and none is moved
    ("expression does not designate a value with an origin")."""
    var frozen: List[Int]
    """The variables `case` clauses of the statement being drawn froze
    (v * 8 + its kind before), for the statement to thaw."""
    var wvar: Int
    """In the body of a `while case` on a variable (v), v, or -1..."""
    var wreset: Int
    """...and the value its body assigns it at its end and before each
    `continue`, `(A if iN < k else B)`."""
    var fixed: List[Bool]
    """Per variable: a read parameter (or `self`), immutable to Mojo even
    when the generator makes other variables read-only for a while (in a
    `try` or a `comptime if`)."""
    var from_tuple: List[Bool]
    """Per variable: bound out of a temporary tuple by a pattern, which no
    `ref` binds: one is checked against the tuple's last element, so a
    move of that is "use of uninitialized value '(tuple element)'" at the
    `ref`'s use (modular/modular#7767); none is passed `mut`: two of
    one tuple share its origin ("aliasing values passed mutably"); and
    none is moved: a move of one can make the others uninitialized."""
    var self_ty: Int
    """In a struct's body, its type (with `Self.T` or `Self.n`), or -1."""
    var raise_ty: Int
    """What the body's function raises (FnDecl.raise_ty), -1 if nothing."""
    var catching: Int
    """How many `try` bodies the context is in: in one, a raising call's
    error is caught (the try's handlers cover every type it raises)..."""
    var raised: List[Int]
    """...and the error types raised in the innermost one so far (-2 for
    Error)."""
    var exit_catch: Int
    """While a field is moved out (no_exit), how many `try` bodies the
    context was in where that began: a raise there is caught in time only
    by a `try` begun inside the region."""
    var fin_type: Int
    """In a `finally` clause, the one error type that may leave it (Mojo
    unifies them, else "cannot find a unified error type", or makes them
    an Error, when a handler can raise too), or -9..."""
    var fin_catch: Int
    """...and how many `try` bodies the context was in at its start."""
    var nest: Int
    """How many argument lists the expression being drawn is in."""
    var freeze_base: Int
    """In a `try` statement, the variables from outside it (before this)
    are read-only: a raise can come at any point, so a move there would
    leave them maybe moved. The mutants about read variables skip
    them."""
    var isa: List[Int]
    """What the `isa` tests the context is in say: (v * 16 + alternative)
    * 2 + 1 if it's known from the `else` of a test of the other one."""
    var was_mut: List[Bool]
    """Per variable: declared `mut` (a `mut` argument or `self`), though a
    `try` or a `comptime if` may make it read-only for a while (see
    `mut_moved`)."""
    var some: List[Int]
    """The Optional places the context knows hold a value (in an `if
    o:` body, or a `.Some` case of a `match` on o that froze it): read-only
    there, so that it stays true."""
    var lens: List[Int]
    """The list places q (v * 64 + f + 1, or an element of a list of
    lists, ELEM_Q) the context knows have at least n elements (in an `if k
    < len(l):` body, n = k + 1, or a case of a `match` on l whose pattern
    has n elements besides its star), (q * 8 + n) * 2 + w: v is frozen
    there, so that it stays true, and w is whether its elements can be
    assigned all the same (v was mutable, or for an element l's elements
    could be assigned, and no pattern's names into it, snapshots to FM, are
    in scope)."""

    def __init__(
        out self,
        var bounds: List[Int],
        var param_names: List[String],
        rank: Int,
        self_print: Int,
        var pool: List[Int],
    ):
        self.names = []
        self.types = []
        self.kinds = []
        self.live = []
        self.move_depth = []
        self.touched = []
        self.excl = []
        self.taken = []
        self.interior = []
        self.bounds = bounds^
        self.param_names = param_names^
        self.rank = rank
        self.self_print = self_print
        self.pool = pool^
        self.depth = 0
        self.loop_base = 0
        self.no_move = 0
        self.const_if = 0
        self.const_tern = 0
        self.discard = False
        self.counter = 0
        self.ret = -1
        self.in_loop = 0
        self.in_finally = 0
        self.loop_live = []
        self.parent_base = 0
        self.break_var = -1
        self.no_exit = 0
        self.region_loops = -1
        self.ref_names = []
        self.ref_var = []
        self.ref_field = []
        self.ref_depth = []
        self.ref_ro = []
        self.eref_names = []
        self.eref_place = []
        self.eref_depth = []
        self.range_ix = []
        self.range_place = []
        self.sl_var = []
        self.sl_frozen = []
        self.sl_isa = []
        self.lf_loop = []
        self.lf_block = []
        self.isa_ro = []
        self.frozen = []
        self.alias_of = []
        self.wvar = -1
        self.wreset = -1
        self.from_tuple = []
        self.fixed = []
        self.self_ty = -1
        self.raise_ty = -1
        self.catching = 0
        self.raised = []
        self.freeze_base = 0
        self.isa = []
        self.some = []
        self.lens = []
        self.was_mut = []
        self.exit_catch = 0
        self.fin_type = -9
        self.fin_catch = 0
        self.nest = 0

    def push(
        mut self, var name: String, ty: Int, kind: Int, fixed: Bool = False
    ):
        self.fixed.append(fixed)
        self.names.append(name^)
        self.types.append(ty)
        self.kinds.append(kind)
        self.live.append(True)
        self.move_depth.append(-1)
        self.touched.append(False)
        self.excl.append(False)
        self.from_tuple.append(False)
        self.alias_of.append(-1)
        self.was_mut.append(kind == V_MUT)

    def drop_refs(mut self, depth: Int, n: Int):
        """Ends the scope of the bindings declared at depth or deeper, or
        to a variable from n on."""
        var i = 0
        while i < len(self.ref_names):
            if self.ref_depth[i] >= depth or self.ref_var[i] >= n:
                _ = self.ref_names.pop(i)
                _ = self.ref_var.pop(i)
                _ = self.ref_field.pop(i)
                _ = self.ref_depth.pop(i)
                _ = self.ref_ro.pop(i)
            else:
                i += 1
        i = 0
        while i < len(self.eref_names):
            if (
                self.eref_depth[i] >= depth
                or self.eref_place[i] // 8 // 64 >= n
            ):
                _ = self.eref_names.pop(i)
                _ = self.eref_place.pop(i)
                _ = self.eref_depth.pop(i)
            else:
                i += 1
        while (
            len(self.range_ix) > 0
            and self.range_ix[len(self.range_ix) - 1] >= n
        ):
            _ = self.range_ix.pop()
            _ = self.range_place.pop()

    def truncate(mut self, n: Int):
        self.drop_refs(Int.max, n)
        while len(self.names) > n:
            _ = self.names.pop()
            _ = self.types.pop()
            _ = self.kinds.pop()
            _ = self.live.pop()
            _ = self.move_depth.pop()
            _ = self.touched.pop()
            _ = self.excl.pop()
            _ = self.from_tuple.pop()
            _ = self.fixed.pop()
            _ = self.alias_of.pop()
            _ = self.was_mut.pop()

    def new_statement(mut self):
        for i in range(len(self.names)):
            self.touched[i] = False
            self.excl[i] = False
        self.taken = []
        self.interior = []


def kind_of_conv(conv: Int) -> Int:
    # (in a `deinit self` method, self can be assigned, mut-borrowed and
    # moved, like a `mut` argument; unlike one, it needn't be live at the
    # return, but the generator keeps it live except for the deinit near
    # misses)
    if conv == CONV_MUT or conv == CONV_DEINIT:
        return V_MUT
    return V_OWNED if conv == CONV_VAR else V_READ


comptime C_FN = 0
comptime C_METHOD = 1
comptime C_CTOR = 2


@fieldwise_init
struct Callee(Copyable):
    """A function, method or constructor a near miss's call can be."""

    var kind: Int
    """C_FN, C_METHOD (argument 0 is the receiver) or C_CTOR."""
    var id: Int
    """The function, the method, or the struct type."""
    var ret: Int
    var params: List[Int]
    var convs: List[Int]
    var tys: List[Int]
    """The type arguments of a generic function (C_FN), else empty."""


@fieldwise_init
struct Cands(Copyable):
    """The candidates of each generation rule for one expression."""

    var atom_vars: List[Int]
    var atom_fields: List[Int]
    var atom_modes: List[Int]
    var makes: List[Int]
    var field_recv: List[Int]
    var field_idx: List[Int]
    var meth_recv: List[Int]
    var meth_id: List[Int]
    var k_recv: List[Int]
    var k_trait: List[Int]
    var call_fn: List[Int]
    var valn: List[Int]
    var vget: List[Int]
    """Ctx.isa entries for `v[A]` of the type wanted."""


struct Program(Movable):
    var tkind: List[Int]
    var tid: List[Int]
    var targ: List[Int]
    var traits: List[TraitDecl]
    var structs: List[StructDecl]
    var methods: List[MethodDecl]
    var fns: List[FnDecl]
    var bodies: List[Body]
    var exprs: List[Expr]
    var stmts: List[Stmt]
    var pats: List[PatNode]
    var clauses: List[Clause]
    var csets: List[List[Int]]
    """Clause sets: the clauses of an `if`, `guard` or `case`."""
    var entries: List[Int]
    """Bodies of run_f0, run_f1, ..."""
    var vtag: List[Int]
    """Values: -1 for an Int, -2 for a Res, else the struct."""
    var vint: List[Int]
    var vkids: List[List[Int]]
    var steps: Int
    var stats: List[Int]
    """Dynamic counts per STAT_* kind (DECL_FUZZ_STATS=1 prints them)."""
    var aliases: List[Int]
    """In the evaluator, the `ref` names bound to payloads of union places
    (or fields of an Optional field's payload) in the current frame, three
    entries each: the name's slot, the place's expression, and the
    payload's (field's) index. A write to the slot writes the place's
    payload too (write_place)."""
    var literals: List[String]
    var literal_values: List[Int]
    var int_ty: Int
    var res_ty: Int
    var p0_ty: Int
    var mutant: Int
    """The kind of mutation to make (MU_*), or -1 for a well-typed program."""
    var mutated: Bool
    """Whether the mutation has been made."""
    var force_opt: Int
    """For match_statement: the Optional variable to match (try_stmt
    picks one now and then), or -1."""
    var tcases: List[Int]
    """The `comptime match` cases on type parameters the statement being
    drawn is in: (parameter type * 4096 + a type) * 2 + 1 for a case `==
    type`, + 0 for a `case _` after a case of that type."""
    var chances: Int
    """How many chances to make it there were (DECL_FUZZ_STATS=1)."""
    var near: Int
    """The kind of near miss to make (NR_*), or -1."""
    var near_made: Bool
    var loop_mark: Int
    """The depth of the loop body where MU_LOOP_MOVE moved an outer
    variable, until its loop is made (and marked); else -1."""
    var marked_stmts: List[Int]
    """Statements whose every line is marked."""
    var deinit_body: Bool
    """Whether the body being generated is a `deinit self` method's (self
    is variable 0)..."""
    var died: Bool
    """...and a counted struct's: its returns call `_died()`, since the
    struct's `__deinit__` doesn't run."""
    var bad_ref: Int
    """For MU_REF_ORIGIN, the accessor with the wrong origin (struct * 64 +
    field), or -1..."""
    var bad_origin: String
    """...and the origin it's declared with."""
    var keep_dead: Int
    """The `mut` argument a mut_uninit mutant left moved (blocks don't
    reinitialize it, and the body's return is marked), or -1."""
    var ret_value: Int
    """The value of the early `return` being executed."""
    var mark_struct: Int
    """The struct whose header line is marked, or -1..."""
    var mark_fields: Bool
    """...and its field lines..."""
    var mark_impl: Int
    """...and the signature of this one of its impl_methods, or -1."""
    var alias_ty: Int
    """For NR_ASSOC, while a struct's bodies are drawn and its
    declarations printed, a type one of its associated types is bound to,
    written..."""
    var alias_text: String
    """...this way (`Self.E0`)."""
    var alias_struct: Int
    """...the struct (-1 if none), and the alias, for printing it..."""
    var alias_saved: Int
    var alias_saved_text: String
    var pend_p: List[Int]
    """Associated types in a function's result that unification left for
    later (`call_assignment`): the type parameter..."""
    var pend_t: List[Int]
    """...the associated type (in terms of it)..."""
    var pend_ty: List[Int]
    """...and the type `T.E<t>` must be."""
    var pack_root: Bool
    """Whether the expression gen is drawing is a statement's root (where
    a `mut` pack call can go), for R_PACK."""
    var err_value: Int
    """The error being raised (the evaluator's `raise` is an Error
    "RAISE")..."""
    var err_type: Int
    """...and its type (k for Xk)."""
    var exceptions: Bool
    """Whether functions may raise (not for the kinds that move `mut`
    arguments, which a raise would leave uninitialized)."""
    var facts: List[Int]
    """While a body with a `where` is drawn (a gated method's, or a
    function's), what it gives: PARAM p conforms to trait t (p * 64 +
    t)."""
    var where_hidden: Int
    """How many dead branches inside such a body are being drawn, whose
    facts `hide_facts` hid (where_workaround still holds there)."""
    var vfacts: List[Int]
    """While a function's body is drawn, the propositions about its value
    parameter it knows (prop_key): its `where`'s..."""
    var vfacts_assert: List[Int]
    """...and those only its `comptime assert`s (or the `comptime if`s it's
    in) give."""
    var tfacts: List[Int]
    """While a function's body is drawn, the type equalities it knows
    (teq_key), from its `where`."""
    var tfacts_form: List[Int]
    """...and how each is written (FnDecl.teq_form)."""
    var sw_fn: Int
    """For MU_SWHERE, the function (or own method, sw_meth) whose `where`
    leaves out proposition sw_prop, which a type in its signature
    needs..."""
    var sw_meth: Int
    var sw_prop: Int
    var sw_near_fn: Int
    """For NR_SWHERE, the function whose signature is the near miss."""
    var ext_conforms_ok: Bool
    """DECL_FUZZ_NO_EXT_CONFORMS_WORKAROUND: conforms_to sees a struct's
    extensions."""
    var variants: List[List[Int]]
    """The alternatives of each `Variant` type (VARIANT)."""
    var lists: List[Int]
    """The element type of each `List` type (LIST)."""
    var opts: List[Int]
    """The payload type of each `Optional` type (OPT)."""
    var sums: List[List[List[Int]]]
    """The cases of each of the program's own `__union` and `__enum` types
    (SUM), each a list of payload types (none for an enum's)."""
    var sum_enum: List[Bool]
    """Whether each is an `__enum`."""
    var sum_cap: List[Int]
    """Each one's capability: an enum's CAP_IC; a union's what it's
    declared (`__union U0(Copyable):`), at most its payloads' least."""
    var sum_bad: Int
    """For the sum_cap mutant, the union declared more capable than a
    payload type (its declaration says `sum_bad_cap`), or -1."""
    var sum_bad_cap: Int
    var opt_bind_subj: Int
    """While a struct pattern on a variable is drawn, the variable, whose
    Optional fields' patterns may bind names to the payload (`.Some(bN)`,
    `.Some(ref bN)`), or -1."""
    var opt_bound: Bool
    """Whether such a name was bound (the variable is then frozen while it
    is in scope)."""
    var opt_field_binds: List[Int]
    """The patterns of such names (for the statistics)."""
    var opt_deep_binds: List[Int]
    """The payload patterns binding names deeper in such a field
    (`.Some(T(f0=bN))`, for the statistics)."""
    var opt_deeper_binds: List[Int]
    """The names bound in an Optional field of such a payload
    (`.Some(T(f0=.Some(bN)))`, for the statistics)."""
    var elem_names: List[String]
    """The names list patterns bound (elements, `*bN`): two of one list
    share its origin, so a holder of one's place has the other's type and
    the hold_set mutant takes neither for the other's."""
    var for_names: List[String]
    """The names of `for bN in l:` loops over a list place: references
    into it that the evaluator keeps up to date (loop_aliases), so that
    `l[k] = e` in the body may run while they're in scope (known_lens)."""
    var loop_aliases: List[Int]
    """For the evaluator, the loop names of the `for bN in l:` loops
    running in the current frame: (slot, the list's place, the element's
    index) triples, refreshed after each write (write_place)."""
    var list_field_pats: List[Int]
    """The list patterns of a variable's List fields in its struct
    patterns (`S(f1=[bN, *_])`, for the statistics)."""
    var lists_env: Bool
    """DECL_FUZZ_LISTS=1: every program is drawn as for the list kinds
    (list_kind), so that more of their list code runs."""
    var guard_lists: Bool
    """Whether the patterns being drawn are a `guard`'s, whose list
    patterns bind no names by reference (see `list_pattern`)."""
    var clause_lens: List[Int]
    """The list lengths the `case` clauses of the `if` being drawn tell
    (as Ctx.lens), for its then branch."""
    var kw_order: Dict[Int, List[Int]]
    """For a call of a function written with keywords or leaving out
    parameters with defaults, the parameter of each argument, as written
    (the order Mojo evaluates them in)."""
    var cif_fn: Int
    """While a function with a value parameter has its body drawn, the
    function (for `comptime if`), else -1."""
    var vnot: List[Int]
    """...and the propositions it knows are false, in the `else` of a
    `comptime if` on one."""
    var cmatch_subjs: List[String]
    """The subjects (`n + 1`) of the `comptime match` statements on a
    value parameter whose cases are being drawn. In one, Mojo knows the
    subject, so in a `comptime match` on the same subject inside it, a
    case can be dead to Mojo: there `where conforms_to(T, Tr2)` doesn't
    refine T ("'Tr0' value has no attribute 'K2'", #7770 as in
    hide_facts). Such a nested match's cases hide the facts and count as
    dead elses (in_dead_else), unless
    DECL_FUZZ_NO_DEAD_WHERE_WORKAROUND=1."""
    var in_dead_else: Int
    """How many `else`s of a `comptime if` on a proposition the body
    knows (dead), or cases of a nested `comptime match` (cmatch_subjs),
    are being drawn: a `comptime match T:` on a type there is
    "'Tr0' value has no attribute '_enum_case_names'"
    (mojo-bugs/unfiled/tmatch-dead-else), so none is drawn there, unless
    DECL_FUZZ_NO_DEAD_TMATCH_WORKAROUND=1."""
    var conds: List[CondT]
    """The parts of each conditional type (COND's tid)."""
    var refined: List[Int]
    """The variables of the body being drawn whose conditional type is an
    arm's there (`refine_ctx`)."""
    var packs: List[PackDecl]
    var bad_where: Int
    """For MU_WHERE_IMPL, the implementation (struct * 64 + index) gated
    by a stricter condition, or -1..."""
    var bad_where_req: Int
    """...the trait of that condition."""
    var n_err: Int
    """How many error types the program declares (N_ERR, or 3 with X2)..."""
    var carry_ty: Int
    """...and the type of X2's field `val` (a concrete Copyable struct), or
    -1."""
    var no_conv: Int
    """While positive, arguments and returns get no implicit conversions."""
    var conv_body: Bool
    """Whether the body being drawn is an `@implicit` constructor's (whose
    result is assigned to self, never converted)."""
    var drawing_ret: Int
    """The declared result type of the body being drawn."""
    var replaced: List[Int]
    """The Ctx.isa entries that a `replace` made (for NR_VREPLACE)."""
    var mdflt: Dict[Int, List[Int]]
    """Per trait or own method with defaults: each parameter's default (an
    expression, default_expr) or -1."""
    var idflt: Dict[Int, List[Int]]
    """Per struct s's implementation of trait method m (key s * 4096 + m):
    its own defaults, which a call on a value of the struct's type uses
    (a call through the trait uses the trait's)."""
    var simd_traits: List[Int]
    """The traits `__extension SIMD(TrX)` blocks make SIMD, so Int,
    conform to (a trait that qualifies, simd_ok, and its parents)."""
    var simd_c: Dict[Int, List[Int]]
    """Per method of those traits, the constants [c, c2] of its body in
    the extension: `self = Self(Int(self[0]) + c2)` for a `mut self`
    one, then `return Int(self[0]) + c` (or `Self(...)` of that)."""
    var mrel: Dict[Int, List[Int]]
    """Per own method of a valued struct V[n] with a value parameter k
    that relates the two in its `where`, `k + c >= Self.n + d` (or `<=`):
    [c, ge, d, form]."""
    var call_dflt: Dict[Int, List[Int]]
    """Per method call leaving out parameters: the defaults it gets (by
    parameter, the receiver first), as Mojo picks them from the
    receiver's static type."""
    var init_text: Bool
    """While such a body is written: returns are `self = e`."""
    var dup_fn: Int
    """For MU_OVERLOAD, the function redefining another, or -1."""
    var muts: List[List[Bool]]
    """Per struct and field, whether it has a `mut self` accessor `def
    fK_mut(mut self) -> ref[self.fK] T`."""
    var union_k: List[Int]
    """The functions returning a union origin, `def uJ[T: AnyType](ref p0:
    T, ref p1: T, p2: Int) -> ref[p0, p1] T`, which return p0 if p2 < k
    (union_k[j]), else p1..."""
    var union_form: List[Int]
    """...with `if`/`return` (0) or a ternary (1)."""
    var bad_union: Int
    """For MU_REF_UNION, the one declared `-> ref[p0] T`, or -1."""
    var span_call: Int
    """For the next call statement (S_EXPR), the function with a Span
    parameter it calls (span_calls), or -1."""
    var span_force: Int
    """For that call, the list place (as in list_places) its Span
    parameter takes, though a name into it is live, or -1
    (span_force_call)..."""
    var span_force_slice: Bool
    """...whether as a slice..."""
    var span_force_n: Int
    """...the length the context knows it has (known_len)..."""
    var span_forced: Int
    """...and the argument made for it, or -1."""
    var assign_root: Int
    """While an assignment's value is drawn, the root variable (alias_root)
    of its target, else -1: no slice of a place in it is borrowed mutably
    there (slice_ok)."""
    var holder: Bool
    """Whether the program declares `struct H[mut: Bool, //, T: AnyType,
    o: Origin[mut=mut]]` holding `var p: Pointer[Self.T, Self.o]`, and
    `at(h) -> ref[o] T`."""

    def __init__(out self):
        self.tkind = []
        self.tid = []
        self.targ = []
        self.traits = []
        self.structs = []
        self.methods = []
        self.fns = []
        self.bodies = []
        self.exprs = []
        self.stmts = []
        self.pats = []
        self.clauses = []
        self.csets = []
        self.entries = []
        self.vtag = []
        self.vint = []
        self.vkids = []
        self.steps = 0
        self.stats = List[Int](length=N_STATS, fill=0)
        self.aliases = []
        self.literals = materialize[LITERALS]()
        self.literal_values = materialize[LITERAL_VALUES]()
        self.int_ty = 0
        self.res_ty = 0
        self.p0_ty = 0
        self.mutant = -1
        self.mutated = False
        self.tcases = []
        self.force_opt = -1
        self.chances = 0
        self.near = -1
        self.near_made = False
        self.loop_mark = -1
        self.marked_stmts = []
        self.deinit_body = False
        self.died = False
        self.keep_dead = -1
        self.bad_ref = -1
        self.bad_origin = String()
        self.ret_value = -1
        self.mark_struct = -1
        self.mark_fields = False
        self.mark_impl = -1
        self.bad_where = -1
        self.bad_where_req = -1
        self.err_value = -1
        self.err_type = -1
        self.exceptions = False
        self.n_err = N_ERR
        self.carry_ty = -1
        self.no_conv = 0
        self.conv_body = False
        self.drawing_ret = -1
        self.replaced = []
        self.mdflt = Dict[Int, List[Int]]()
        self.idflt = Dict[Int, List[Int]]()
        self.call_dflt = Dict[Int, List[Int]]()
        self.mrel = Dict[Int, List[Int]]()
        self.simd_traits = []
        self.simd_c = Dict[Int, List[Int]]()
        self.init_text = False
        self.dup_fn = -1
        self.muts = []
        self.union_k = []
        self.union_form = []
        self.bad_union = -1
        self.holder = False
        self.span_call = -1
        self.span_force = -1
        self.span_force_slice = False
        self.span_force_n = 0
        self.span_forced = -1
        self.assign_root = -1
        self.facts = []
        self.where_hidden = 0
        self.in_dead_else = 0
        self.cmatch_subjs = []
        self.vfacts = []
        self.vfacts_assert = []
        self.tfacts = []
        self.tfacts_form = []
        self.sw_fn = -1
        self.sw_meth = -1
        self.sw_prop = -1
        self.sw_near_fn = -1
        self.kw_order = Dict[Int, List[Int]]()
        self.variants = []
        self.lists = []
        self.opts = []
        self.sums = []
        self.sum_enum = []
        self.sum_cap = []
        self.sum_bad = -1
        self.sum_bad_cap = CAP_M
        self.opt_bind_subj = -1
        self.opt_bound = False
        self.opt_field_binds = []
        self.opt_deep_binds = []
        self.opt_deeper_binds = []
        self.list_field_pats = []
        self.elem_names = []
        self.for_names = []
        self.loop_aliases = []
        self.guard_lists = False
        self.lists_env = getenv("DECL_FUZZ_LISTS") != ""
        self.clause_lens = []
        self.ext_conforms_ok = (
            getenv("DECL_FUZZ_NO_EXT_CONFORMS_WORKAROUND") != ""
        )
        self.cif_fn = -1
        self.vnot = []
        self.conds = []
        self.refined = []
        self.packs = []
        self.alias_ty = -1
        self.alias_text = String()
        self.alias_struct = -1
        self.alias_saved = -1
        self.alias_saved_text = String()
        self.pend_p = []
        self.pend_t = []
        self.pend_ty = []
        self.pack_root = False
        self.int_ty = self.intern(INT, -1, -1)
        self.res_ty = self.intern(RES, -1, -1)
        self.p0_ty = self.intern(PARAM, 0, -1)

    # ---- types

    def variant_index(mut self, var alts: List[Int]) -> Int:
        """The index in variants of the `Variant` over alts (in this
        order), added if there's none: two would print alike, and Mojo
        would take them as the same type."""
        for i in range(len(self.variants)):
            if self.variants[i] == alts:
                return i
        self.variants.append(alts^)
        return len(self.variants) - 1

    def list_index(mut self, et: Int) -> Int:
        """The index in lists of `List[et]`, added if there's none."""
        for i in range(len(self.lists)):
            if self.lists[i] == et:
                return i
        self.lists.append(et)
        return len(self.lists) - 1

    def opt_index(mut self, pt: Int) -> Int:
        """The index in opts of `Optional[pt]`, added if there's none."""
        for i in range(len(self.opts)):
            if self.opts[i] == pt:
                return i
        self.opts.append(pt)
        return len(self.opts) - 1

    def movable_ok(self, t: Int) -> Bool:
        """Whether an Optional can have payload t as far as its capability
        goes: Copyable, or only Movable unless DECL_FUZZ_NO_OPT_MOVABLE=1."""
        return (
            self.cap_of(t, []) >= CAP_C
            or getenv("DECL_FUZZ_NO_OPT_MOVABLE") == ""
        )

    def union_opts_ok(self) -> Bool:
        """Whether unions can have Optional payloads: unless
        DECL_FUZZ_NO_OPTIONALS=1 or DECL_FUZZ_NO_UNION_OPTS=1."""
        return (
            getenv("DECL_FUZZ_NO_OPTIONALS") == ""
            and getenv("DECL_FUZZ_NO_UNION_OPTS") == ""
        )

    def opt_payload(self, ty: Int) -> Int:
        """An OPT's payload type."""
        return self.opts[self.tid[ty] - OPT_BASE]

    def opt_implicit(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int, size: Int
    ) raises -> Int:
        """For an argument of Optional type ty (of a call that isn't
        overloaded: a payload could pick another overload), perhaps (a
        quarter of the time, all for opt_implicit) one Mojo converts
        implicitly: an owned payload (a temporary or a move; any place of
        an ImplicitlyCopyable one), or `None`; for the opt_implicit
        mutant, a place of a payload that isn't ImplicitlyCopyable (the
        conversion takes an owned value). -1 if not."""
        var pt = self.opt_payload(ty)
        if (
            self.wants(MU_OPT_IMPLICIT)
            and not self.in_const_if(ctx)
            and self.cap_of(pt, ctx.bounds) < CAP_IC
        ):
            # (variables and their fields)
            var places = List[Int]()
            for v in range(len(ctx.names)):
                if not ctx.live[v] or ctx.excl[v]:
                    continue
                if ctx.types[v] == pt:
                    places.append(v * 64)
                var fs = self.fields_of(ctx.types[v])
                for f in range(len(fs)):
                    if fs[f] == pt:
                        places.append(v * 64 + f + 1)
            if len(places) > 0 and self.chance(data, MU_OPT_IMPLICIT):
                var q = places[pick(data, len(places))]
                var v = q // 64
                ctx.touched[v] = True
                var x = self.spell(data, ctx, v, q % 64 - 1)
                var text = self.exprs[x].text.copy()
                return self.mark(self.add(E_OPT, 1, ty, [x], [], text^))
        var near = self.wants_near(NR_OPT_IMPLICIT)
        if not near and data.draw(integers(0, 3)) > 0:
            return -1
        if near and not self.near_chance(data, NR_OPT_IMPLICIT):
            return -1
        var e: Int
        if data.draw(integers(0, 3)) == 0:
            e = self.add(E_OPT, 0, ty, [], [], String("None"))
        else:
            var x = self.gen_typed(data, ctx, pt, size, P_OWNED)
            var text = self.exprs[x].text.copy()
            e = self.add(E_OPT, 1, ty, [x], [], text^)
        return self.mark_near(e) if near else e

    def opt_kind(self) -> Bool:
        """Whether the kind drawn is about Optional variables (they get
        more)."""
        return (
            self.mutant == MU_OPT_IMPLICIT
            or self.mutant == MU_OPT_COPY
            or self.mutant == MU_OPT_TAKE
            or self.mutant == MU_OPT_EQ
            or self.near == NR_OPT_IMPLICIT
            or self.near == NR_OPT_NONE
        )

    def opt_places(mut self, ctx: Ctx, pt: Int = -1) -> List[Int]:
        """The live places of Optional types (over pt, if it's given): live
        variables, v * 64, and their fields, v * 64 + f + 1, unless
        DECL_FUZZ_NO_OPT_FIELDS=1; not a variable bound out of a temporary
        tuple's fields (see Ctx.from_tuple), nor one hidden in a dead
        branch."""
        var out = List[Int]()
        var fields = getenv("DECL_FUZZ_NO_OPT_FIELDS") == ""
        for v in range(len(ctx.names)):
            if not ctx.live[v] or ctx.excl[v] or self.dead_hidden(ctx, v):
                continue
            var t = ctx.types[v]
            if self.tkind[t] == OPT and (pt < 0 or self.opt_payload(t) == pt):
                out.append(v * 64)
            if not fields or self.tuple_bound(ctx, v):
                continue
            var fs = self.fields_of(t)
            for f in range(len(fs)):
                if self.tkind[fs[f]] == OPT and (
                    pt < 0 or self.opt_payload(fs[f]) == pt
                ):
                    out.append(v * 64 + f + 1)
        return out^

    def opt_place_ty(mut self, ctx: Ctx, q: Int) -> Int:
        """The type of Optional place q (see opt_places)."""
        var v = q // 64
        var f = q % 64 - 1
        return ctx.types[v] if f < 0 else self.fields_of(ctx.types[v])[f]

    def opt_iterable(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        mut pt: Int,
        mut var_name: Bool,
    ) raises -> Int:
        """For `for bN in o:`, the Optional o (its payload type in pt), or
        -1: half the time a place (opt_places) of a Copyable payload, else
        an owned value (a copy, a move or a temporary). Either way the
        loop iterates over a value of its own (Optional's `__iter__` copies
        a place), so the body may assign or move the place; half the time
        `for var bN` (var_name), an owned copy."""
        var places = List[Int]()
        if data.draw(booleans()):
            for q in self.opt_places(ctx):
                var t = self.opt_payload(self.opt_place_ty(ctx, q))
                if self.cap_of(t, ctx.bounds) >= CAP_C:
                    places.append(q)
        var e: Int
        if len(places) > 0:
            var q = places[pick(data, len(places))]
            var v = q // 64
            ctx.touched[v] = True
            pt = self.opt_payload(self.opt_place_ty(ctx, q))
            e = self.spell(data, ctx, v, q % 64 - 1)
        else:
            var opts = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == OPT:
                    opts.append(t)
            if len(opts) == 0:
                return -1
            var o = opts[pick(data, len(opts))]
            pt = self.opt_payload(o)
            e = self.gen_typed(data, ctx, o, BODY_SIZE - 2, P_OWNED)
        var_name = data.draw(booleans())
        return e

    def list_iterable(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        mut q: Int,
        mut et: Int,
        mut mode: Int,
        force_q: Int = -1,
    ) raises -> Int:
        """For `for bN in l:`, the list l, or -1 (force_q: that place): half the time (two thirds
        for the list kinds) a list place (list_places, q), else a value (a
        copy, a move or a temporary; q = -1). Its element type in et. In
        place, bN is a reference into l (a write `l[k] = e` in the body
        shows through it), a third of the time `for ref bN` (mode 1), and
        for an ImplicitlyCopyable element a third `for var bN` (mode 2, a
        copy); a value's elements are values of their own. Unless
        DECL_FUZZ_NO_LIST_FOR=1."""
        q = -1
        mode = 0
        if getenv("DECL_FUZZ_NO_LIST_FOR") != "":
            return -1
        # (not a list a pattern's names refer into: over a mutable list,
        # `for x in l` takes l `mut` (`__iter__(ref self)`), and their next
        # use is "use of invalidated interior reference 'l["element"]'")
        var places = List[Int]()
        for p in self.list_places(ctx):
            var w = qv(p)
            # (names into names count too, alias_root: for a list of
            # lists, the names' origin is the outer list's)
            var named = self.names_into(ctx, w)
            # (nor one an element binding refers into, `ref rN = l[k]`,
            # invalidated the same way)
            var r = self.alias_root(ctx, w)
            for b in range(len(ctx.eref_names)):
                named = (
                    named
                    or self.alias_root(ctx, qv(ctx.eref_place[b] // 8)) == r
                )
            if not named:
                places.append(p)
        if force_q >= 0:
            places = [force_q]
        var e: Int
        var in_place = data.draw(
            integers(0, 2)
        ) < 2 if self.list_kind() else data.draw(booleans())
        if len(places) > 0 and (in_place or force_q >= 0):
            q = self.pick_lplace(data, ctx, places)
            # (half the time a mutable one, if there's one: its elements
            # can be assigned in the body)
            var wps = List[Int]()
            for p in places:
                if self.lplace_wr(ctx, p):
                    wps.append(p)
            if len(wps) > 0 and data.draw(booleans()):
                q = wps[pick(data, len(wps))]
            if force_q >= 0:
                q = force_q
            var v = qv(q)
            ctx.touched[v] = True
            et = self.list_elem(self.list_place_ty(ctx, q))
            e = self.lplace_expr(ctx, q)
            var r = data.draw(integers(0, 2))
            if r == 1:
                mode = 1
            elif r == 2 and self.cap_of(et, ctx.bounds) == CAP_IC:
                mode = 2
            # (the for_var mutant: `for var bN` over elements that aren't
            # ImplicitlyCopyable, in place)
            if (
                self.cap_of(et, ctx.bounds) < CAP_IC
                and not self.in_const_if(ctx)
                and self.wants(MU_FOR_VAR)
                and self.chance(data, MU_FOR_VAR)
            ):
                self.mutated = True
                mode = 2
                e = self.mark(e)
        else:
            var lts = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == LIST:
                    lts.append(t)
            if len(lts) == 0:
                return -1
            var lt = lts[pick(data, len(lts))]
            et = self.list_elem(lt)
            e = self.gen_typed(data, ctx, lt, BODY_SIZE - 2, P_OWNED)
            # (`for var bN` over a value: each element owned, for
            # elements that aren't ImplicitlyCopyable too, which the
            # for_var_value near miss marks; a third of the time otherwise)
            if self.cap_of(et, ctx.bounds) < CAP_IC and self.near_chance(
                data, NR_FOR_VAR
            ):
                mode = 2
                e = self.mark_near(e)
            elif data.draw(integers(0, 2)) == 0:
                mode = 2
        return e

    def opt_vars(mut self, ctx: Ctx, pt: Int, take: Bool) -> List[Int]:
        """Places of an Optional type over pt (opt_places) that `(o.value()
        if o else d)` can read, or (take) that `(o.take() if o else d)` can
        empty: in a mutable variable (not frozen by a pattern, a `try` or a
        `comptime if`), untouched in this statement (take marks it
        exclusive), and not where a guard or a pattern's `==` runs, which
        run only sometimes."""
        var out = List[Int]()
        if getenv("DECL_FUZZ_NO_OPT_VALUE") != "":
            return out^
        for q in self.opt_places(ctx, pt):
            var v = q // 64
            if take and (
                ctx.kinds[v] == V_READ
                or has(ctx.isa_ro, v)
                or ctx.touched[v]
                or ctx.no_move > 0
            ):
                continue
            out.append(q)
        return out^

    def opt_int_types(self, ctx: Ctx, equatable: Bool = True) -> List[Int]:
        """The Optional types in the pool whose payload is Equatable (Int
        or an enum, for `==`), or (not equatable) the others (of structs
        and unions)."""
        var out = List[Int]()
        for t in ctx.pool:
            if (
                self.tkind[t] == OPT
                and self.equatable(self.opt_payload(t)) == equatable
            ):
                out.append(t)
        return out^

    def equatable(self, t: Int) -> Bool:
        """Whether type t is Equatable: Int, or one of the program's own
        enums."""
        return t == self.int_ty or (
            self.tkind[t] == SUM and self.sum_enum[self.tid[t]]
        )

    def opt_mutant_ok(self, ctx: Ctx) -> Bool:
        """Whether an Optional mutant can go here: not in a ternary
        branch or a constant `if`'s, which Mojo may drop unchecked."""
        return not self.in_branch(ctx) and not self.in_const_if(ctx)

    def list_elem(self, ty: Int) -> Int:
        """A LIST's (or SPAN's) element type."""
        return self.lists[self.list_tid(ty) - LIST_BASE]

    def list_tid(self, ty: Int) -> Int:
        """A LIST's or SPAN's tid without MSPAN or ISPAN: its list
        type's."""
        var t = self.tid[ty]
        while t >= LIST_BASE + MSPAN:
            t -= MSPAN
        return t

    def span_mut(self, ty: Int) -> Bool:
        """Whether ty is a mutable span type, `Span[mut=True, E, _]`."""
        if self.tkind[ty] != SPAN:
            return False
        var t = self.tid[ty] - LIST_BASE
        return t >= MSPAN and t < ISPAN

    def span_imm(self, ty: Int) -> Bool:
        """Whether ty is an immutable span type, `ImmSpan[E, _]`."""
        return self.tkind[ty] == SPAN and self.tid[ty] >= LIST_BASE + ISPAN

    def span_of(
        mut self, lt: Int, mutable: Bool, immutable: Bool = False
    ) -> Int:
        """The span type over list (or span) type lt's elements: mutable,
        `ImmSpan` (immutable), or with its mutability inferred."""
        var off = MSPAN if mutable else (ISPAN if immutable else 0)
        return self.intern(SPAN, self.list_tid(lt) + off, -1)

    def spans_ok(self) -> Bool:
        """Whether functions can take Span parameters: unless
        DECL_FUZZ_NO_SPANS=1 (or DECL_FUZZ_NO_LISTS=1)."""
        return (
            getenv("DECL_FUZZ_NO_SPANS") == ""
            and getenv("DECL_FUZZ_NO_LISTS") == ""
        )

    def span_calls(mut self, ctx: Ctx, places: Bool = True) -> List[Int]:
        """The functions with a Span parameter callable here (not generic:
        the call's result type is its): of a lower rank, raising what the
        context handles, with places for their `mut` arguments (places_for,
        span_places for a mutable span) unless not places (the caller makes
        new lists for mutable spans)."""
        var out = List[Int]()
        for f in range(len(self.fns)):
            if (
                not self.has_span(f)
                or len(self.fns[f].bounds) > 0
                or self.fns[f].conv >= 0
                or self.fns[f].rank >= ctx.rank
                or not self.raise_ok(ctx, self.fns[f].raise_ty)
            ):
                continue
            var needed = List[Int]()
            for j in range(len(self.fns[f].params)):
                if self.fns[f].convs[j] == CONV_MUT:
                    needed.append(self.fns[f].params[j])
            if len(needed) == 0 or not places or self.places_for(ctx, needed):
                out.append(f)
        return out^

    def span_interior(self, ctx: Ctx, v: Int) -> Bool:
        """Whether v is a span variable that isn't an `ImmSpan` (a mutable or
        inferred Span parameter, or a `*name` view), or a name into one
        (Ctx.alias_of, to the root). A use of such a span invalidates the
        references into its elements' own lists, `p[0][j]`, or `a[0]` for a
        name a into p ("use of invalidated interior reference
        'p.origin._mlir_origin["element"]'", as for a holder's mutable
        origin): no list places there (list_places)."""
        var r = v
        var n = 0
        while n <= len(ctx.names):
            var t = ctx.types[r]
            if self.tkind[t] == SPAN and not self.span_imm(t):
                return True
            if ctx.alias_of[r] < 0:
                return False
            r = ctx.alias_of[r]
            n += 1
        return False

    def has_span(self, f: Int) -> Bool:
        """Whether function f has a Span parameter."""
        for t in self.fns[f].params:
            if self.tkind[t] == SPAN:
                return True
        return False

    def span_param(self, ctx: Ctx, v: Int) -> Bool:
        """Whether variable v is a mutable Span parameter (not a pattern's
        `*name` view), whose elements the body can assign."""
        return self.span_mut(ctx.types[v]) and ctx.alias_of[v] < 0

    def list_fields_ok(self) -> Bool:
        """Whether structs can have `List` fields: unless
        DECL_FUZZ_NO_LIST_FIELDS=1 or DECL_FUZZ_NO_LISTS=1."""
        return (
            getenv("DECL_FUZZ_NO_LIST_FIELDS") == ""
            and getenv("DECL_FUZZ_NO_LISTS") == ""
        )

    def guard_list_workaround(self) -> Bool:
        """Whether the list patterns being drawn are a `guard`'s, which bind
        no names by reference (see `list_pattern`)."""
        return (
            self.guard_lists
            and getenv("DECL_FUZZ_NO_GUARD_LIST_WORKAROUND") == ""
        )

    def index_ok(self) -> Bool:
        """Whether the context learns lists' lengths (Ctx.lens), for `l[k]`:
        unless DECL_FUZZ_NO_INDEX=1."""
        return getenv("DECL_FUZZ_NO_INDEX") == ""

    def list_kind(self) -> Bool:
        """Whether the kind drawn is about lists (they get more), or
        DECL_FUZZ_LISTS=1 asks for more anyway."""
        return (
            self.lists_env
            or self.mutant == MU_LIST_STAR
            or self.mutant == MU_LIST_INVAL
            or self.mutant == MU_EREF_INVAL
            or self.mutant == MU_SPAN_RO
            or self.mutant == MU_FOR_VAR
            or self.mutant == MU_SPAN_INVAL
            or self.near == NR_LIST_COPY
            or self.near == NR_FOR_VAR
            or self.near == NR_SLICE_LIVE
        )

    def list_frozen(mut self, ctx: Ctx, v: Int) -> Bool:
        """Whether v is a list, or has a list field, that a pattern's names
        may refer into now (frozen, see `freeze`), or whose length the
        context knows (Ctx.lens): taking a pointer to it, or reading it
        through a holder (a mutable origin), would make their next use "use
        of invalidated interior reference"."""
        # (frozen while FM held v read-only, in a `try` or a `comptime if`,
        # v isn't in isa_ro, but may be mutable to Mojo)
        var frozen = has(ctx.isa_ro, v)
        for x in ctx.frozen:
            frozen = frozen or x // 8 == v
        if not frozen:
            return False
        var t = ctx.types[v]
        if self.tkind[t] == LIST:
            return True
        for ft in self.fields_of(t):
            if self.tkind[ft] == LIST:
                return True
        return False

    def span_locals_ok(self) -> Bool:
        """Whether bodies bind Span locals (span_local_stmt): unless
        DECL_FUZZ_NO_SPAN_LOCALS=1 (or DECL_FUZZ_NO_SPANS=1)."""
        return self.spans_ok() and getenv("DECL_FUZZ_NO_SPAN_LOCALS") == ""

    def span_local_blocked(self, ctx: Ctx, v: Int) -> Bool:
        """Whether v is a Span local (Ctx.sl_var) that can't be used now:
        another name into its root variable is live (a pattern's or a
        loop's name, another Span local), or an element binding `ref rN =
        l[k]` into it. A use of a Span of a mutable list, a mutable borrow
        of it, can invalidate them: `print(len(s))` after `var s =
        Span(l)` in a case whose names point into l is "use of invalidated
        interior reference" at the next use of a name."""
        if not has(ctx.sl_var, v):
            return False
        return self.any_name_into(ctx, v) or self.eref_into(ctx, v)

    def span_local_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`var vN = Span(l)` or `var vN = l[a:b]` (or a slice of a span
        variable), within the length the context knows; a span variable
        (list_places) to the end of the block, read-only to FM (in isa_ro:
        Mojo's is mutable when l is), a name into l's root variable
        (Ctx.alias_of). The root is frozen while vN is in scope (`freeze`,
        thawed by span_thaw): nothing appends to l (a Span of l survives
        an append and reads the freed buffer,
        mojo-bugs/unfiled/span-append-dangling) nor writes it (FM's vN is a
        snapshot). Only when no other name or element binding points into
        the root: the new Span, a mutable borrow, invalidates them; while
        one does, vN isn't used (span_local_blocked)."""
        var cands = List[Int]()
        for q in self.list_places(ctx):
            if (
                qk(q) < 0
                and not self.any_name_into(ctx, qv(q))
                and not self.eref_into(ctx, qv(q))
            ):
                cands.append(q)
        if len(cands) == 0:
            raise Error("STUCK")
        var q = cands[pick(data, len(cands))]
        var v = qv(q)
        var r = self.alias_root(ctx, v)
        ctx.new_statement()
        var n = self.known_len(ctx, q)
        ctx.touched[v] = True
        var lt = self.list_place_ty(ctx, q)
        var sty = self.span_of(lt, False)
        var le = self.lplace_expr(ctx, q)
        var e: Int
        if self.tkind[lt] == LIST and data.draw(booleans()):
            var text = String("Span(", self.exprs[le].text, ")")
            e = self.add(E_SLICE, -2, sty, [le], [], text^)
        else:
            e = self.slice_expr(data, le, sty, n)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.sl_var.append(len(ctx.names))
        ctx.sl_frozen.append(len(ctx.frozen))
        ctx.sl_isa.append(len(ctx.isa_ro))
        ctx.push(name.copy(), sty, V_READ)
        var s = len(ctx.names) - 1
        ctx.alias_of[s] = v
        ctx.isa_ro.append(s)
        self.freeze(ctx, r)
        if not has(ctx.isa_ro, r):
            ctx.isa_ro.append(r)
        return self.add_stmt(Stmt(S_VAR, -1, e, -1, 0, [], [], name^))

    def span_thaw(mut self, mut ctx: Ctx, n: Int):
        """At the end of a block whose variables from n on go out of scope,
        thaws the roots of its Span locals (span_local_stmt): their kinds
        back (`frozen`) and isa_ro back."""
        while len(ctx.sl_var) > 0 and ctx.sl_var[len(ctx.sl_var) - 1] >= n:
            _ = ctx.sl_var.pop()
            var nf = ctx.sl_frozen.pop()
            var ni = ctx.sl_isa.pop()
            while len(ctx.frozen) > nf:
                var x = ctx.frozen.pop()
                if x // 8 < len(ctx.kinds):
                    ctx.kinds[x // 8] = x % 8
            if len(ctx.isa_ro) > ni:
                ctx.isa_ro.resize(ni, 0)

    def list_vars(mut self, ctx: Ctx) -> List[Int]:
        """The places `len` can read (v * 64 + f + 1, or an element, see
        ELEM_Q): list places (list_places), and list patterns' `*name`
        views."""
        var out = self.list_places(ctx)
        for v in range(len(ctx.names)):
            if (
                self.tkind[ctx.types[v]] == SPAN
                and ctx.live[v]
                and not ctx.excl[v]
                and not self.span_local_blocked(ctx, v)
                and not has(out, v * 64)
            ):
                out.append(v * 64)
        return out^

    def list_places(mut self, ctx: Ctx, lty: Int = -1) -> List[Int]:
        """The live list places (of type lty, if it's given): variables, v
        * 64, and their fields, v * 64 + f + 1 (unless
        DECL_FUZZ_NO_LIST_FIELDS=1); not a variable bound out of a temporary
        tuple (see Ctx.from_tuple), nor its fields, nor one hidden in a dead
        branch. And elements of lists of lists known to have them, `l[k]`
        (ELEM_Q; unless DECL_FUZZ_NO_NESTED_LISTS=1), and span variables
        (`*name` views, Span parameters)."""
        var out = List[Int]()
        var fields = self.list_fields_ok()
        var tuple_lists = getenv("DECL_FUZZ_NO_TUPLE_LIST_WORKAROUND") == ""
        for v in range(len(ctx.names)):
            if not ctx.live[v] or ctx.excl[v] or self.dead_hidden(ctx, v):
                continue
            if tuple_lists and ctx.from_tuple[v]:
                # (a `var` name out of a temporary tuple is destroyed after
                # its last direct use, before a reference into it is read:
                # `l[0]` (`if 0 < len(l):`), a loop's or a list pattern's
                # names read the freed buffer,
                # mojo-bugs/unfiled/tuple-var-early-destroy; unless
                # DECL_FUZZ_NO_TUPLE_LIST_WORKAROUND=1)
                continue
            var t = ctx.types[v]
            # (span variables: `*name` views and Span parameters, over the
            # element type of lty, if it's given)
            if self.tkind[t] == SPAN:
                if self.span_local_blocked(ctx, v):
                    continue
                if lty < 0 or self.list_elem(t) == self.list_elem(lty):
                    out.append(v * 64)
                continue
            # (nor lists inside a span's elements, span_interior)
            if self.span_interior(ctx, v):
                continue
            if self.tkind[t] == LIST and (lty < 0 or t == lty):
                out.append(v * 64)
            if not fields or self.tuple_bound(ctx, v):
                continue
            var fs = self.fields_of(t)
            for f in range(len(fs)):
                if self.tkind[fs[f]] == LIST and (lty < 0 or fs[f] == lty):
                    out.append(v * 64 + f + 1)
        # (the elements of lists of lists the context knows have them,
        # `l[k]`, see ELEM_Q; one level: not an element's elements)
        if self.nested_lists_ok():
            for x in self.known_lens(ctx):
                var q = x // 8
                if qk(q) >= 0 or self.span_interior(ctx, qv(q)):
                    continue
                var et = self.list_elem(self.list_place_ty(ctx, q))
                if self.tkind[et] != LIST or (lty >= 0 and et != lty):
                    continue
                for k in range(x % 8):
                    var p = q + (k + 1) * ELEM_Q
                    if not has(out, p):
                        out.append(p)
        return out^

    def sum_name(self, i: Int) -> String:
        return String("N" if self.sum_enum[i] else "U", i)

    def case_name(self, i: Int, c: Int) -> String:
        return String("e" if self.sum_enum[i] else "k", c)

    def sum_kind(self) -> Bool:
        """Whether the kind drawn is about the program's own `__union` and
        `__enum` types (they get more)."""
        return (
            self.mutant == MU_PAT_ARITY
            or self.mutant == MU_PAT_ENUM
            or self.mutant == MU_WHILE_MOVE
            or self.mutant == MU_SUM_CAP
            or self.mutant == MU_ENUM_CMP
            or self.near == NR_WHILE_MOVE
            or self.near == NR_REF_PAYLOAD
        )

    def new_sum(
        mut self,
        mut data: ConjectureData,
        payload: List[Int],
        is_enum: Bool,
        cap: Int = CAP_M,
    ) raises -> Int:
        """Adds one of the program's own sum types: an enum (CAP_IC), or
        a union of two to four cases with zero to two payloads each (from
        payload, of at least capability cap), declared as capable as its
        payloads allow (at least cap) half the time; its index."""
        var cases = List[List[Int]]()
        var least = CAP_IC
        for _ in range(data.draw(integers(2, 4))):
            var ps = List[Int]()
            if not is_enum:
                for _ in range(data.draw(integers(0, 2))):
                    var t = payload[pick(data, len(payload))]
                    if self.cap_of(t, []) >= cap:
                        ps.append(t)
                        least = min(least, self.cap_of(t, []))
            cases.append(ps^)
        self.sums.append(cases^)
        self.sum_enum.append(is_enum)
        var c = CAP_IC
        if not is_enum:
            c = cap
            if least > cap and data.draw(booleans()):
                c = data.draw(integers(cap + 1, least))
        self.sum_cap.append(c)
        return len(self.sums) - 1

    def intern(mut self, kind: Int, id: Int, arg: Int) -> Int:
        for i in range(len(self.tkind)):
            if (
                self.tkind[i] == kind
                and self.tid[i] == id
                and self.targ[i] == arg
            ):
                return i
        self.tkind.append(kind)
        self.tid.append(id)
        self.targ.append(arg)
        return len(self.tkind) - 1

    def assoc(mut self, t: Int, owner: Int) -> Int:
        """`owner.E<t>`: a struct's binding, or an ASSOC type."""
        if self.tkind[owner] == STRUCT:
            var s = self.tid[owner]
            var i = index_of(self.structs[s].a_traits, t)
            if i >= 0:
                var b = self.structs[s].a_types[i]
                if self.structs[s].generic or self.structs[s].valued:
                    return self.subst(b, [self.targ[owner]])
                return b
        return self.intern(ASSOC, t, owner)

    def offset_ro(self, arg: Int, c: Int) -> Int:
        """Like offset, for a type already interned (-1 if it isn't)."""
        var kind = self.tkind[arg]
        if kind == OFF:
            return self.offset_ro(self.targ[arg], self.tid[arg] + c)
        if kind != VAL and c == 0:
            return arg
        var want_kind = kind
        var want_id = self.tid[arg] + c
        var want_arg = -1
        if kind != VAL:
            want_kind = OFF
            want_id = c
            want_arg = arg
        for i in range(len(self.tkind)):
            if (
                self.tkind[i] == want_kind
                and self.tid[i] == want_id
                and self.targ[i] == want_arg
            ):
                return i
        return -1

    def offset(mut self, arg: Int, c: Int) -> Int:
        """The value argument arg plus c: `k + c` folded, `n + c`."""
        var kind = self.tkind[arg]
        if kind == VAL:
            return self.intern(VAL, self.tid[arg] + c, -1)
        if kind == OFF:
            return self.offset(self.targ[arg], self.tid[arg] + c)
        if c == 0:
            return arg
        return self.intern(OFF, c, arg)

    def subst(mut self, ty: Int, args: List[Int]) -> Int:
        """Replaces PARAM i by args[i]."""
        var kind = self.tkind[ty]
        if kind == PARAM:
            return args[self.tid[ty]]
        if kind == OFF:
            var n = self.subst(self.targ[ty], args)
            return self.offset(n, self.tid[ty])
        if kind == ASSOC:
            var owner = self.subst(self.targ[ty], args)
            return self.assoc(self.tid[ty], owner)
        if kind == STRUCT and self.targ[ty] >= 0:
            var arg = self.subst(self.targ[ty], args)
            return self.intern(STRUCT, self.tid[ty], arg)
        if kind == COND:
            var d = self.conds[self.tid[ty]].copy()
            var x = self.subst(d.x, args)
            var xk = self.tkind[x]
            if xk != PARAM and xk != OFF and xk != VAL:
                return ty  # (subst_one's filler for another parameter)
            return self.cond(
                x,
                d.c,
                d.ge,
                d.k,
                self.subst(d.a, args),
                self.subst(d.b, args),
                d.form,
            )
        return ty

    def cond(
        mut self, x: Int, c: Int, ge: Bool, k: Int, a: Int, b: Int, form: Int
    ) -> Int:
        """The conditional type `(a if x + c >= k else b)` (`<=` unless
        ge), x a value argument: the arm it selects when x is a value (`m
        + d` folds d into c)."""
        var base = x
        var cc = c
        if self.tkind[base] == OFF:
            cc += self.tid[base]
            base = self.targ[base]
        if self.tkind[base] == VAL:
            var v = self.tid[base] + cc
            return a if (v >= k if ge else v <= k) else b
        for i in range(len(self.conds)):
            ref d = self.conds[i]
            if (
                d.x == base
                and d.c == cc
                and d.ge == ge
                and d.k == k
                and d.a == a
                and d.b == b
            ):
                return self.intern(COND, i, -1)
        self.conds.append(CondT(base, cc, ge, k, a, b, form))
        return self.intern(COND, len(self.conds) - 1, -1)

    def cond_key(self, ty: Int) -> Int:
        """Conditional type ty's proposition (prop_key)."""
        ref d = self.conds[self.tid[ty]]
        return Self.prop_key(self.tid[d.x], d.c, d.ge, d.k)

    def refine(self, ty: Int) -> Int:
        """ty, or for a conditional type, the arm what the body knows
        selects: a where it knows the proposition (`where`, `comptime
        assert`, `comptime if`), b where it knows its negation (that
        `comptime if`'s `else`)."""
        if self.tkind[ty] != COND:
            return ty
        var key = self.cond_key(ty)
        if has(self.vfacts, key) or has(self.vfacts_assert, key):
            return self.conds[self.tid[ty]].a
        if has(self.vnot, key):
            return self.conds[self.tid[ty]].b
        return ty

    def hide_facts(mut self, dead: Bool) -> List[Int]:
        """For a branch Mojo knows is dead (a constant ternary's, the
        `else` of a `comptime if` on a proposition the body knows): the
        facts its `where` gives, to put back after, which are hidden
        there. Mojo checks such a branch assuming `not True`, and there a
        `where conforms_to(U, Tr0)` doesn't refine U (`U.K0` is "'Tr1'
        value has no attribute 'K0'"; commented on modular/modular#7770). Unless
        DECL_FUZZ_NO_DEAD_WHERE_WORKAROUND=1."""
        var saved = self.facts.copy()
        if dead and getenv("DECL_FUZZ_NO_DEAD_WHERE_WORKAROUND") == "":
            self.facts = []
            if len(saved) > 0:
                self.where_hidden += 1
        return saved^

    def restore_facts(mut self, var facts: List[Int]):
        """Puts back the facts hide_facts returned."""
        if len(self.facts) == 0 and len(facts) > 0:
            self.where_hidden -= 1
        self.facts = facts^

    def refine_ctx(mut self, mut ctx: Ctx) -> List[Int]:
        """Gives the variables of a conditional type that the body now
        knows the arm of that arm's type (into refined); returns what to
        undo, (slot, type) pairs."""
        var saved = List[Int]()
        for v in range(len(ctx.types)):
            var t = self.refine(ctx.types[v])
            if t != ctx.types[v]:
                saved.append(v)
                saved.append(ctx.types[v])
                ctx.types[v] = t
                self.refined.append(v)
        return saved^

    def unrefine_ctx(mut self, mut ctx: Ctx, saved: List[Int]):
        var i = 0
        while i < len(saved):
            if saved[i] < len(ctx.types):
                ctx.types[saved[i]] = saved[i + 1]
            _ = self.refined.pop()
            i += 2

    def cond_use_var(
        mut self, mut data: ConjectureData, ctx: Ctx, ty: Int, conv: Int
    ) raises -> Int:
        """For MU_COND_USE, perhaps a variable of a conditional type whose
        arm nothing picks, with ty as an arm, for a position of type ty
        passed as conv; else -1."""
        if not self.wants(MU_COND_USE) or self.assume_dead(ctx):
            return -1
        var vs = List[Int]()
        for v in range(len(ctx.types)):
            var vt = ctx.types[v]
            if (
                not ctx.live[v]
                or ctx.excl[v]
                or self.tkind[vt] != COND
                or (conv == CONV_VAR and self.cap_of(vt, ctx.bounds) < CAP_C)
            ):
                continue
            ref d = self.conds[self.tid[vt]]
            if d.a != d.b and (d.a == ty or d.b == ty):
                vs.append(v)
        if len(vs) > 0 and self.chance(data, MU_COND_USE):
            return vs[pick(data, len(vs))]
        return -1

    def cond_meth_arm(self, r: Int, m: Int, ctx: Ctx) -> Int:
        """The arm of conditional type r that has method m, or -1."""
        var a = self.conds[self.tid[r]].a
        var b = self.conds[self.tid[r]].b
        if has(self.methods_on(a, ctx.bounds), m):
            return a
        if has(self.methods_on(b, ctx.bounds), m):
            return b
        return -1

    def cond_meth_cands(mut self, r: Int, ty: Int, ctx: Ctx) -> List[Int]:
        """For MU_COND_METH, methods of one arm of conditional type r only
        (its own, or of a trait the other arm doesn't conform to) that
        return ty: plain ones, on a read receiver, raising nothing, with
        no `mut` parameters."""
        var both = self.methods_on(r, ctx.bounds)
        var out = List[Int]()
        var arms: List[Int] = [
            self.conds[self.tid[r]].a,
            self.conds[self.tid[r]].b,
        ]
        if arms[0] == arms[1]:
            return out^
        for arm in arms:
            for m in self.methods_on(arm, ctx.bounds):
                if (
                    has(both, m)
                    or has(out, m)
                    or self.methods[m].rank >= ctx.rank
                    or self.methods[m].self_conv != CONV_READ
                    or self.method_raise(m, arm) != -1
                    or self.is_generic_method(m)
                    or has(self.methods[m].convs, CONV_MUT)
                    or not self.mw_holds(m, arm)
                    or self.method_ret(m, arm) != ty
                ):
                    continue
                # (not one the other arm has under the same name)
                var other = arms[1] if arm == arms[0] else arms[0]
                var clash = False
                for m2 in self.methods_on(other, ctx.bounds):
                    if self.methods[m2].name == self.methods[m].name:
                        clash = True
                if not clash:
                    out.append(m)
        return out^

    def assume_dead(self, ctx: Ctx) -> Bool:
        """Whether ctx is in a branch of a ternary with a constant
        condition, which Mojo checks assuming `not True`: that proves a
        conditional type's proposition, so its values there are the first
        arm's, though not in the other branch (`p if 3 > 2 else p` is
        "not compatible", modular/modular#7770). So there are none there,
        unless DECL_FUZZ_NO_COND_DEAD_WORKAROUND=1."""
        return (
            ctx.const_tern > 0
            and getenv("DECL_FUZZ_NO_COND_DEAD_WORKAROUND") == ""
        )

    def dead_hidden(self, ctx: Ctx, v: Int) -> Bool:
        """Whether variable v can't be used here: ctx is in a branch Mojo
        checks assuming `not True` (assume_dead), and v has a conditional
        type, perhaps refined to an arm, which Mojo there takes for the
        first arm (`p.isa[S]()` on a `p: V[n + 1] if n < 1 else
        Variant[...]` refined to the Variant is "no attribute 'isa'" in
        `(5 if (V[n - 1].n - (n + 1)) != 0 else (1 if p.isa[S]() else
        2))`, modular/modular#7770)."""
        return self.assume_dead(ctx) and (
            self.tkind[ctx.types[v]] == COND or has(self.refined, v)
        )

    def subst_one(mut self, ty: Int, p: Int, arg: Int) -> Int:
        """Replaces PARAM p (the only one in ty) by arg."""
        var args = List[Int]()
        for _ in range(p):
            args.append(self.int_ty)
        args.append(arg)
        return self.subst(ty, args)

    def subst_all(mut self, tys: List[Int], args: List[Int]) -> List[Int]:
        var out = List[Int]()
        for t in tys:
            out.append(self.subst(t, args))
        return out^

    def ty_str(self, ty: Int, names: List[String], self_print: Int) -> String:
        if ty == self.alias_ty:  # (the assoc near miss)
            return String(MARK_NEAR, self.alias_text)
        if ty == self_print:
            return "Self"
        var kind = self.tkind[ty]
        if kind == VAL or kind == OFF:
            return self.val_str(ty, names)
        if kind == INT:
            return "Int"
        if kind == RES:
            return "Res"
        if kind == PARAM:
            return names[self.tid[ty]]
        if kind == ERR:
            if is_eoe(self.tid[ty]):
                return String(
                    "EmptyOptionalError[",
                    self.ty_str(eoe_payload(self.tid[ty]), names, self_print),
                    "]",
                )
            if self.tid[ty] < 0:
                return "Error"
            return String("X", self.tid[ty])
        if kind == ASSOC:
            return String(
                self.ty_str(self.targ[ty], names, self_print),
                ".E",
                self.tid[ty],
            )
        if kind == VARIANT:
            var alts = List[String]()
            for a in self.variants[self.tid[ty] - VARIANT_BASE]:
                alts.append(self.ty_str(a, names, self_print))
            return String("Variant[", ", ".join(alts), "]")
        if kind == LIST:
            var et = self.lists[self.tid[ty] - LIST_BASE]
            return String("List[", self.ty_str(et, names, self_print), "]")
        if kind == SPAN:
            # (a parameter's: its origin inferred; a view's is never
            # written)
            var et = self.list_elem(ty)
            return String(
                "ImmSpan[" if self.span_imm(ty) else "Span[",
                "mut=True, " if self.span_mut(ty) else "",
                self.ty_str(et, names, self_print),
                ", _]",
            )
        if kind == OPT:
            var pt = self.opts[self.tid[ty] - OPT_BASE]
            return String("Optional[", self.ty_str(pt, names, self_print), "]")
        if kind == SUM:
            return self.sum_name(self.tid[ty])
        if kind == COND:
            ref d = self.conds[self.tid[ty]]
            var lhs = names[self.tid[d.x]]
            if d.c != 0 or self.near == NR_VALUE_EXPR:
                lhs = String("@@=", lhs, ";", d.c, "@@")
            return String(
                "(",
                self.ty_str(d.a, names, self_print),
                " if ",
                Self.prop_str(lhs, d.ge, d.k, d.form),
                " else ",
                self.ty_str(d.b, names, self_print),
                ")",
            )
        var s = self.structs[self.tid[ty]].name
        if self.targ[ty] >= 0 and self.structs[self.tid[ty]].valued:
            return String(s, "[", self.val_str(self.targ[ty], names), "]")
        if self.targ[ty] >= 0:
            return String(
                s, "[", self.ty_str(self.targ[ty], names, self_print), "]"
            )
        return s

    def val_str(self, arg: Int, names: List[String]) -> String:
        """A value argument, spelled by resolve_values: `@@=k@@` for k,
        `@@=n;c@@` for `n + c`. A bare n is spelled `n`, except for the
        value_expr near miss (`@@=n;0@@`)."""
        var kind = self.tkind[arg]
        if kind == VAL:
            return String("@@=", self.tid[arg], "@@")
        if kind == OFF:
            return String(
                "@@=", names[self.tid[self.targ[arg]]], ";", self.tid[arg], "@@"
            )
        if self.near == NR_VALUE_EXPR:
            return String("@@=", names[self.tid[arg]], ";0@@")
        return names[self.tid[arg]]

    def cty(self, ty: Int, ctx: Ctx) -> String:
        return self.ty_str(ty, ctx.param_names, ctx.self_print)

    def refines(self, a: Int, b: Int) -> Bool:
        """Whether trait a is b or refines it (a <= b)."""
        if a == b:
            return True
        for p in self.traits[a].parents:
            if self.refines(p, b):
                return True
        return False

    def conforms(self, ty: Int, t: Int, bounds: List[Int]) -> Bool:
        var kind = self.tkind[ty]
        if kind == COND:
            # (undecided, it has what both arms have, but not through an
            # extension: Mojo ignores those for a conditional type, "value
            # has no attribute", as in modular/modular#7833, unless
            # DECL_FUZZ_NO_EXT_CONFORMS_WORKAROUND=1)
            ref d = self.conds[self.tid[ty]]
            return self.cond_conforms(d.a, t, bounds) and self.cond_conforms(
                d.b, t, bounds
            )
        if kind == INT:
            for x in self.simd_traits:
                if self.refines(x, t):
                    return True
            return False
        if (
            kind == RES
            or kind == ERR
            or kind == VARIANT
            or kind == SUM
            or kind == LIST
            or kind == SPAN
            or kind == OPT
        ):
            return False
        if kind == ASSOC:
            return self.refines(self.traits[self.tid[ty]].assoc, t)
        if kind == PARAM:
            var p = self.tid[ty]
            for x in self.facts:
                if x // 64 == p and self.refines(x % 64, t):
                    return True
            return self.refines(bounds[p], t)
        ref sd = self.structs[self.tid[ty]]
        for x in sd.traits:
            if self.refines(x, t):
                return True
        # B[X] with `TrC where conforms_to(T, TrR)`, when X conforms to TrR
        # (Mojo proves it from a type parameter's bound too)
        return (
            sd.cond >= 0
            and self.refines(sd.cond, t)
            and self.cond_holds(self.tid[ty], self.targ[ty], bounds)
        )

    def cond_holds(self, st: Int, arg: Int, bounds: List[Int]) -> Bool:
        """Whether generic struct st's condition, `where conforms_to(T,
        TrR)`, holds for type argument arg: always when its bound on T
        implies TrR (Mojo proves it from the bound, even for an arg that
        conforms only through an extension), else as cond_conforms."""
        ref sd = self.structs[st]
        if sd.bound >= 0 and self.refines(sd.bound, sd.cond_req):
            return True
        return self.cond_conforms(arg, sd.cond_req, bounds)

    def cond_conforms(self, ty: Int, t: Int, bounds: List[Int]) -> Bool:
        """Whether `conforms_to(ty, t)` holds, in a `where` or a conditional
        conformance: as conforms, but for a struct not through its
        extensions (Mojo ignores those there, while a bound `T: Tr1`
        accepts them, modular/modular#7833), unless
        DECL_FUZZ_NO_EXT_CONFORMS_WORKAROUND=1."""
        if self.tkind[ty] == COND:
            return False  # (not as a type argument with a `where`)
        if self.tkind[ty] == INT and not self.ext_conforms_ok:
            return False  # (the SIMD extension's: #7833 too)
        if self.tkind[ty] != STRUCT or not self.conforms(ty, t, bounds):
            return self.conforms(ty, t, bounds)
        ref sd = self.structs[self.tid[ty]]
        if len(sd.ext) == 0 or self.ext_conforms_ok:
            return True
        for x in sd.traits:
            if not has(sd.ext, x) and self.refines(x, t):
                return True
        return (
            sd.cond >= 0
            and self.refines(sd.cond, t)
            and self.cond_holds(self.tid[ty], self.targ[ty], bounds)
        )

    def sig_needs_where(mut self, s: Int, m: Int) -> Bool:
        """Whether struct s's implementation of trait method m has Self as
        a type argument in its signature."""
        var args = self.impl_args(s, m)
        var self_ty = args[0]
        var tys = self.subst_all(self.methods[m].params.copy(), args)
        tys.append(self.subst(self.methods[m].ret, args))
        for t in tys:
            if self.has_arg(t, self_ty):
                return True
        return False

    def mentions_param(self, ty: Int) -> Bool:
        var kind = self.tkind[ty]
        if kind == PARAM or kind == COND:
            return True
        if (kind == STRUCT or kind == ASSOC) and self.targ[ty] >= 0:
            return self.mentions_param(self.targ[ty])
        return False

    def symbolic(self, ty: Int) -> Bool:
        """Whether ty mentions a parameter (`V[n + 1]` too)."""
        var kind = self.tkind[ty]
        if kind == PARAM or kind == COND or kind == OFF or kind == HOLE:
            return True
        if (kind == STRUCT or kind == ASSOC) and self.targ[ty] >= 0:
            return self.symbolic(self.targ[ty])
        return False

    def cap_of_any(self, ty: Int) -> Int:
        """A type's capability where the bounds aren't at hand: a type
        parameter's (its argument here) counts as Copyable."""
        var kind = self.tkind[ty]
        if kind == PARAM or kind == ASSOC:
            return CAP_C
        if kind == COND:
            ref d = self.conds[self.tid[ty]]
            return min(self.cap_of_any(d.a), self.cap_of_any(d.b))
        if kind == VARIANT:
            var cap = CAP_IC
            for a in self.variants[self.tid[ty] - VARIANT_BASE]:
                cap = min(cap, self.cap_of_any(a))
            return cap
        if kind == STRUCT:
            return self.structs[self.tid[ty]].cap
        if kind == SUM:
            return self.sum_cap[self.tid[ty]]
        if kind == SPAN:
            return CAP_M
        if kind == OPT:
            return self.cap_of_any(self.opts[self.tid[ty] - OPT_BASE])
        return CAP_IC if kind == INT else CAP_C

    def has_arg(self, ty: Int, arg: Int) -> Bool:
        """Whether arg is a type argument somewhere in ty."""
        if self.tkind[ty] != STRUCT or self.targ[ty] < 0:
            return False
        return self.targ[ty] == arg or self.has_arg(self.targ[ty], arg)

    def cond_only(self, ty: Int, t: Int, bounds: List[Int]) -> Bool:
        """Whether ty (some `B[X]`) would conform to t through its
        conditional conformance, but X fails the condition."""
        if self.tkind[ty] != STRUCT:
            return False
        ref sd = self.structs[self.tid[ty]]
        return (
            sd.cond >= 0
            and self.refines(sd.cond, t)
            and not self.conforms(ty, t, bounds)
        )

    def is_gated(self, s: Int, m: Int) -> Bool:
        """Whether struct s's implementation of trait method m is only
        needed by its conditional conformance (and so may be gated)."""
        ref sd = self.structs[s]
        if sd.cond < 0 or self.methods[m].trait_id < 0:
            return False
        var t = self.methods[m].trait_id
        for x in sd.traits:
            if self.refines(x, t):
                return False
        return self.refines(sd.cond, t)

    def where_text(mut self, s: Int, m: Int) -> String:
        """The `where` clause of struct s's implementation of m, if any:
        drawn so, or needed by its signature (which has Self as a type
        argument, `B2[Self]`, valid only when Self conforms to B2's bound,
        which may be the conditional trait)."""
        if not self.is_gated(s, m):
            return ""
        if not self.structs[s].cond_where and not self.sig_needs_where(s, m):
            return ""
        return String(
            " where conforms_to(Self.T, Tr", self.structs[s].cond_req, ")"
        )

    def cap_of(self, ty: Int, bounds: List[Int]) -> Int:
        var kind = self.tkind[ty]
        if kind == INT:
            return CAP_IC
        if kind == RES or kind == ERR:
            return CAP_C
        if kind == SUM:
            return self.sum_cap[self.tid[ty]]
        if kind == ASSOC:
            return self.traits[self.traits[self.tid[ty]].assoc].cap
        if kind == COND:
            ref d = self.conds[self.tid[ty]]
            return min(self.cap_of(d.a, bounds), self.cap_of(d.b, bounds))
        if kind == VARIANT:
            var cap = CAP_IC
            for a in self.variants[self.tid[ty] - VARIANT_BASE]:
                cap = min(cap, self.cap_of(a, bounds))
            return cap
        if kind == LIST:
            return CAP_C
        if kind == SPAN:
            return CAP_M
        if kind == OPT:
            return self.cap_of(self.opts[self.tid[ty] - OPT_BASE], bounds)
        if kind == PARAM:
            # (a `where` may give more: `ImplicitlyCopyable` for a
            # `Copyable` bound)
            var p = self.tid[ty]
            var cap = self.traits[bounds[p]].cap
            for x in self.facts:
                if x // 64 == p:
                    cap = max(cap, self.traits[x % 64].cap)
            return cap
        return self.structs[self.tid[ty]].cap

    def fields_of(mut self, ty: Int) -> List[Int]:
        if self.tkind[ty] == ERR:
            # (an Error binding has none; X2 carries `val`)
            if self.tid[ty] < 0:
                return []
            if self.tid[ty] == N_ERR:
                return [self.int_ty, self.carry_ty]
            return [self.int_ty]
        if self.tkind[ty] == RES:
            return [self.int_ty]
        if self.tkind[ty] != STRUCT:
            return []
        var s = self.tid[ty]
        var fields = self.structs[s].fields.copy()
        if self.structs[s].generic:
            return self.subst_all(fields, [self.targ[ty]])
        return fields^

    def field_name(self, ty: Int, f: Int) -> String:
        if self.tkind[ty] == RES:
            return "val"
        if self.tkind[ty] == ERR:
            return "code" if f == 0 else "val"
        return String("f", f)

    def type_pool(mut self, bounds: List[Int], n_structs: Int) -> List[Int]:
        """Int, Res, the concrete structs, the parameters in scope, and
        generic structs over them (two levels deep)."""
        var pool: List[Int] = [self.int_ty, self.res_ty]
        for s in range(n_structs):
            pool += self.concrete_types(s)
        for i in range(len(self.variants)):
            pool.append(self.intern(VARIANT, VARIANT_BASE + i, -1))
        for i in range(len(self.lists)):
            pool.append(self.intern(LIST, LIST_BASE + i, -1))
        for i in range(len(self.opts)):
            pool.append(self.intern(OPT, OPT_BASE + i, -1))
        # (the program's own unions and enums, unless
        # DECL_FUZZ_NO_SUM_PLACES=1 keeps them to temporaries)
        if getenv("DECL_FUZZ_NO_SUM_PLACES") == "":
            for i in range(len(self.sums)):
                pool.append(self.intern(SUM, i, -1))
        for p in range(len(bounds)):
            if bounds[p] >= 0:  # (-1: a value parameter)
                pool.append(self.intern(PARAM, p, -1))
        # their associated types, `T.E0` (`Self.E0` in a trait), and
        # theirs, `T.E0.E1`
        for p in range(len(bounds)):
            if bounds[p] >= 0:
                var n = self.intern(PARAM, p, -1)
                for x in self.closure([bounds[p]]):
                    var u = self.traits[x].assoc
                    if u < 0:
                        continue
                    var a = self.intern(ASSOC, x, n)
                    pool.append(a)
                    for y in self.closure([u]):
                        if self.traits[y].assoc >= 0:
                            pool.append(self.intern(ASSOC, y, a))
        var start = 0
        for _ in range(2):
            var end = len(pool)
            for s in range(n_structs):
                if not self.structs[s].generic:
                    continue
                var b = self.structs[s].bound
                for i in range(start, end):
                    if len(pool) >= POOL_LIMIT:
                        break
                    if self.conforms(pool[i], b, bounds):
                        var t = self.intern(STRUCT, s, pool[i])
                        if not has(pool, t):
                            pool.append(t)
            start = end
        return pool^

    def concrete_types(mut self, s: Int) -> List[Int]:
        """Struct s's types outside its bodies, unless it's generic: S, or
        V[k] for each of its values."""
        if self.structs[s].generic:
            return []
        if not self.structs[s].valued:
            return [self.intern(STRUCT, s, -1)]
        var out = List[Int]()
        for k in self.structs[s].values.copy():
            out.append(self.intern(STRUCT, s, self.intern(VAL, k, -1)))
        return out^

    def is_valued(self, ty: Int) -> Bool:
        return self.tkind[ty] == STRUCT and self.structs[self.tid[ty]].valued

    def value_family(mut self, s: Int, p: Int) -> List[Int]:
        """V[n], V[n + 1] and V[n - 1], for struct s (V) with the value
        parameter n (PARAM p) in scope."""
        var n = self.intern(PARAM, p, -1)
        var out = List[Int]()
        for c in [0, 1, -1]:
            out.append(self.intern(STRUCT, s, self.offset(n, c)))
        return out^

    def fn_pool(mut self, f: Int) -> List[Int]:
        """The types function f's signature and body draw from."""
        var bounds = self.fns[f].bounds.copy()
        var pool = self.type_pool(bounds, len(self.structs))
        for i in range(len(bounds)):
            if bounds[i] < 0:
                # (the parameter is V[n + c]: its struct is V)
                pool += self.types_ok(
                    self.value_family(self.tid[self.fns[f].params[i]], i),
                    Self.keys_of(self.fns[f].vwhere, i),
                )
        return pool^

    def fn_names(self, f: Int) -> List[String]:
        """The names of function f's parameters: `T` and `U` for types, `n`
        for a value."""
        var out = List[String]()
        var bounds = self.fns[f].bounds.copy()
        var types = 0
        for i in range(len(bounds)):
            if bounds[i] < 0:
                out.append("n")
            else:
                var tnames: List[String] = ["T", "U", "W"]
                out.append(tnames[types])
                types += 1
        return out^

    def value_args(self, ctx: Ctx, s: Int) -> List[Int]:
        """The arguments of struct s (with a value parameter) in the pool:
        a free value parameter of a call is drawn from them."""
        var out = List[Int]()
        for t in ctx.pool:
            if self.tkind[t] == STRUCT and self.tid[t] == s:
                if not has(out, self.targ[t]):
                    out.append(self.targ[t])
        return out^

    def targ_choices(mut self, ctx: Ctx, f: Int, i: Int) -> List[Int]:
        """What parameter i of function f can be, where nothing fixes it."""
        var b = self.fns[f].bounds[i]
        if b < 0:
            # (for `V[n + c]`, n = the argument - c)
            var p = self.fns[f].params[i]
            var c = 0
            if self.tkind[self.targ[p]] == OFF:
                c = self.tid[self.targ[p]]
            var out = List[Int]()
            for a in self.value_args(ctx, self.tid[p]):
                var v = self.offset_ro(a, -c)
                if v >= 0 and self.vw_holds(f, v) and not has(out, v):
                    out.append(v)
            return out^
        var w = self.fns[f].wheres[i]
        var out = List[Int]()
        for t in self.conforming(ctx, b):
            if (
                w < 0 or self.cond_conforms(t, w, ctx.bounds)
            ) and self.teq_holds(f, i, t):
                out.append(t)
        return out^

    # ---- `where` on value parameters

    @staticmethod
    def prop_key(p: Int, c: Int, ge: Bool, k: Int) -> Int:
        """A proposition `n + c >= k` (or `<=`) about PARAM p, as an Int."""
        return ((p * 2 + Int(ge)) * 4096 + c + 2048) * 4096 + k + 2048

    @staticmethod
    def prop_holds(v: Int, pr: Prop) -> Bool:
        return v + pr.c >= pr.k if pr.ge else v + pr.c <= pr.k

    @staticmethod
    def implies(a: Prop, b: Prop) -> Bool:
        """Whether a implies b arithmetically (which Mojo doesn't see)."""
        if a.ge != b.ge:
            return False
        if a.ge:
            return b.k - b.c <= a.k - a.c
        return b.k - b.c >= a.k - a.c

    def noninfer(self, f: Int) -> Bool:
        """Whether function f's value parameter n can't be inferred: its
        parameter is `V[n + c]`."""
        var vi = self.vw_fn_index(f)
        return vi >= 0 and self.tkind[self.targ[self.fns[f].params[vi]]] == OFF

    def vw_fn_index(self, f: Int) -> Int:
        """Function f's value parameter, or -1."""
        return index_of(self.fns[f].bounds, -1)

    def vw_holds(self, f: Int, arg: Int) -> Bool:
        """Whether a call of function f with arg for its value parameter
        meets its `where`: a value must make it true; `n + d` (n a value
        parameter in scope) needs each proposition, with n + d for n, among
        the known ones (vfacts), as Mojo needs evidence for it."""
        return self.props_hold(self.fns[f].vwhere, arg)

    def props_hold(self, props: List[Prop], arg: Int) -> Bool:
        """Like vw_holds, for these propositions."""
        if len(props) == 0:
            return True
        var kind = self.tkind[arg]
        if kind == VAL:
            for pr in props:
                if not Self.prop_holds(self.tid[arg], pr):
                    return False
            return True
        var base = arg
        var d = 0
        if kind == OFF:
            base = self.targ[arg]
            d = self.tid[arg]
        if self.tkind[base] != PARAM:
            return False
        for pr in props:
            var key = Self.prop_key(self.tid[base], d + pr.c, pr.ge, pr.k)
            if not has(self.vfacts, key) and not has(self.vfacts_assert, key):
                return False
        return True

    def vw_by_assert(self, f: Int, arg: Int) -> Bool:
        """Whether a call meeting f's `where` (vw_holds) with a symbolic
        arg needs evidence only a `comptime assert` gives."""
        return self.props_by_assert(self.fns[f].vwhere, arg)

    def props_by_assert(self, props: List[Prop], arg: Int) -> Bool:
        if len(props) == 0 or arg < 0:
            return False
        var kind = self.tkind[arg]
        if kind != PARAM and kind != OFF:
            return False
        var base = arg if kind == PARAM else self.targ[arg]
        var d = 0 if kind == PARAM else self.tid[arg]
        if self.tkind[base] != PARAM:
            return False
        for pr in props:
            var key = Self.prop_key(self.tid[base], d + pr.c, pr.ge, pr.k)
            if not has(self.vfacts, key) and has(self.vfacts_assert, key):
                return True
        return False

    def rel_holds(self, m: Int, recv: Int, k: Int) -> Bool:
        """Whether own method m's `where` relating its k to Self.n holds
        for a receiver of type recv and k (both values; false for a
        symbolic one, which Mojo would need evidence for)."""
        if m not in self.mrel:
            return True
        if recv < 0 or self.tkind[recv] != STRUCT or self.targ[recv] < 0:
            return False
        var n = self.targ[recv]
        if self.tkind[n] != VAL or k < 0 or self.tkind[k] != VAL:
            return False
        try:
            ref r = self.mrel[m]
            var lhs = self.tid[k] + r[0]
            var rhs = self.tid[n] + r[2]
            return lhs >= rhs if r[1] == 1 else lhs <= rhs
        except:
            return False

    def rel_text(self, m: Int, names: List[String]) -> String:
        """Own method m's `where` relating k to Self.n, as written."""
        try:
            ref r = self.mrel[m]
            var kn = names[self.k_index(m)]
            var left = String(kn, " + (", r[0], ")")
            var right = String("Self.n + (", r[2], ")")
            if r[3] == 0:
                return String(left, " >= " if r[1] == 1 else " <= ", right)
            return String(right, " <= " if r[1] == 1 else " >= ", left)
        except:
            return String()

    def mw_holds(self, m: Int, recv: Int) -> Bool:
        """Whether own method m's `where` holds for a receiver of type recv
        (V[x]: for x); with a `where` relating k to Self.n, x must be a
        value."""
        if m in self.mrel:
            var n = self.targ[recv] if recv >= 0 else -1
            if n < 0 or self.tkind[n] != VAL:
                return False
        if len(self.methods[m].vwhere) == 0:
            return True
        return self.props_hold(self.methods[m].vwhere, self.targ[recv])

    def kw_holds(self, m: Int, k: Int) -> Bool:
        """Whether own method m's `where` on its value parameter holds for
        k (as props_hold)."""
        return self.props_hold(self.methods[m].kwhere, k)

    @staticmethod
    def shifted(props: List[Prop], d: Int) -> List[Prop]:
        """These propositions with n + d for n."""
        var out = List[Prop]()
        for pr in props:
            out.append(Prop(pr.c + d, pr.ge, pr.k, pr.form))
        return out^

    @staticmethod
    def keys_of(props: List[Prop], p: Int) -> List[Int]:
        """The keys of these propositions about PARAM p."""
        var out = List[Int]()
        for pr in props:
            out.append(Self.prop_key(p, pr.c, pr.ge, pr.k))
        return out^

    def props_known(self, props: List[Prop], arg: Int, keys: List[Int]) -> Bool:
        """Like props_hold, with these keys known (in a signature, only its
        `where`)."""
        var kind = self.tkind[arg]
        if kind == VAL:
            for pr in props:
                if not Self.prop_holds(self.tid[arg], pr):
                    return False
            return True
        var base = arg
        var d = 0
        if kind == OFF:
            base = self.targ[arg]
            d = self.tid[arg]
        if self.tkind[base] != PARAM:
            return False
        for pr in props:
            if not has(
                keys, Self.prop_key(self.tid[base], d + pr.c, pr.ge, pr.k)
            ):
                return False
        return True

    def type_ok(self, ty: Int, keys: List[Int]) -> Bool:
        """Whether every `V[x]` in ty meets V's own `where`, with these keys
        known (a conditional type's proposition is known in its first
        arm)."""
        var kind = self.tkind[ty]
        if kind == STRUCT and self.targ[ty] >= 0:
            var st = self.tid[ty]
            if self.structs[st].valued:
                return self.props_known(
                    self.structs[st].swhere, self.targ[ty], keys
                )
            return self.type_ok(self.targ[ty], keys)
        if kind == ASSOC:
            return self.type_ok(self.targ[ty], keys)
        if kind == COND:
            ref d = self.conds[self.tid[ty]]
            var known = keys.copy()
            if self.tkind[d.x] == PARAM:
                known.append(Self.prop_key(self.tid[d.x], d.c, d.ge, d.k))
            return self.type_ok(d.a, known) and self.type_ok(d.b, keys)
        return True

    def types_ok(self, tys: List[Int], keys: List[Int]) -> List[Int]:
        """The types in tys that type_ok accepts."""
        var out = List[Int]()
        for t in tys:
            if self.type_ok(t, keys):
                out.append(t)
        return out^

    def ext_ok(self, t: Int) -> Bool:
        """Whether a struct can conform to trait t in an `__extension`: no
        trait t implies declares a constant or an associated type."""
        for x in self.closure([t]):
            if self.traits[x].has_k or self.traits[x].assoc >= 0:
                return False
        return True

    def ext_only(self, s: Int) -> List[Int]:
        """The traits struct s conforms to only through its extensions."""
        var kept = List[Int]()
        for t in self.structs[s].traits:
            if not has(self.structs[s].ext, t):
                kept.append(t)
        if self.structs[s].cond >= 0:
            kept.append(self.structs[s].cond)
        var given = self.closure(kept)
        var out = List[Int]()
        for t in self.closure(self.structs[s].ext):
            if not has(given, t):
                out.append(t)
        return out^

    def ext_block(self, s: Int, m: Int) -> Int:
        """The extension block of struct s holding its implementation of
        trait method m (an index in ext), or -1 for the struct's body."""
        var t = self.methods[m].trait_id
        if t < 0 or not has(self.ext_only(s), t):
            return -1
        for i in range(len(self.structs[s].ext)):
            if has(self.closure([self.structs[s].ext[i]]), t):
                return i
        return -1

    def method_call_text(
        mut self,
        mut data: ConjectureData,
        ctx: Ctx,
        n: Int,
        dflt: List[Int],
        mut gs: List[Int],
        mut gkids: List[Int],
        n_own: Int,
        wrong: Bool,
        mut bad: Bool,
        mut near: Bool,
    ) raises -> List[Int]:
        """The order a method call writes its given parameters gs in (their
        arguments gkids): positionally up to the first left out, the others
        by keyword (j + 1024 marks one written by keyword), half the time
        shuffled; in a quarter of the calls (half for the kwarg kinds) by
        keyword from an earlier one, never the first n_own (U, V[k]).
        MU_KWARG: an unknown keyword (-1), or a required one left out;
        NR_KWARG: keywords out of the parameters' order."""
        var kw = self.mutant == MU_KWARG or self.near == NR_KWARG
        var q = 0
        while q < len(gs) and gs[q] == q:
            q += 1
        if q > n_own and data.draw(integers(0, 3)) < (2 if kw else 1):
            q = data.draw(integers(n_own, q))
        var order = List[Int]()
        for i in range(q):
            order.append(gs[i])
        var rest = List[Int]()
        for i in range(q, len(gs)):
            rest.append(gs[i] + 1024)
        var shuffled = False
        if len(rest) > 1 and data.draw(booleans()):
            for i in range(len(rest) - 1, 0, -1):
                var k = data.draw(integers(0, i))
                var t = rest[i]
                rest[i] = rest[k]
                rest[k] = t
            for i in range(1, len(rest)):
                if rest[i] < rest[i - 1]:
                    shuffled = True
        order += rest^
        if self.wants(MU_KWARG) and not wrong and not self.in_branch(ctx):
            # (a required one written by keyword, or the last positional
            # one: an earlier positional one left out would shift the
            # next one's argument into its place, which may be valid)
            var req = List[Int]()
            for i in range(len(order)):
                var j = order[i] % 1024
                var shifts = i + 1 < len(order) and order[i + 1] < 1024
                if (
                    j >= n_own
                    and (len(dflt) == 0 or dflt[j] < 0)
                    and not shifts
                ):
                    req.append(i)
            if self.chance(data, MU_KWARG):
                bad = True
                self.mutated = True
                if len(req) > 0 and data.draw(booleans()):
                    # (a required one left out: "missing required argument",
                    # or another one's argument in its place)
                    var i = req[pick(data, len(req))]
                    var j = order[i] % 1024
                    _ = order.pop(i)
                    var gi = index_of(gs, j)
                    _ = gs.pop(gi)
                    _ = gkids.pop(gi)
                else:
                    order.append(-1)  # (`p<n>=1`)
                    gs.append(-1)
                    gkids.append(self.add(E_LIT, 1, self.int_ty, [], [], "1"))
        if shuffled and not bad and self.near_chance(data, NR_KWARG):
            near = True
        return order^

    def method_arg_text(
        self, o: Int, gs: List[Int], gkids: List[Int]
    ) -> String:
        """An argument of a method call as written (method_call_text's
        order entry o)."""
        if o == -1:
            return String("p", 99, "=1")
        var j = o % 1024
        var t = self.exprs[gkids[index_of(gs, j)]].text
        if o >= 1024:
            return String("p", j, "=", t)
        return t

    def dflt_suffix(
        mut self,
        mut data: ConjectureData,
        params: List[Int],
        convs: List[Int],
        want: Int,
    ) raises -> List[Int]:
        """Defaults for at most the last `want` parameters, from the end,
        stopping at a `mut` one, one whose type mentions a parameter, or
        one of a type default_expr can't make; -1 for the others."""
        var out = List[Int](length=len(params), fill=-1)
        var j = len(params) - 1
        var w = want
        while j >= 0 and w > 0:
            if convs[j] == CONV_MUT or self.symbolic(params[j]):
                break
            var e = self.default_expr(data, params[j], 0)
            if e < 0:
                break
            out[j] = e
            w -= 1
            j -= 1
        return out^

    def draw_method_defaults(mut self, mut data: ConjectureData) raises:
        """Defaults for a quarter of the trait and own methods (half for
        the kwarg kinds), on their last parameters; each implementation of
        a trait method then keeps the trait's half the time, draws its own
        for the same parameters a quarter, or has none, and one of a
        method without them adds some a quarter of the time (its
        parameters' types are concrete where the trait's say `Self`)."""
        var kw = self.mutant == MU_KWARG or self.near == NR_KWARG
        for m in range(len(self.methods)):
            if self.methods[m].is_static or (
                self.methods[m].trait_id < 0 and self.methods[m].struct_id < 0
            ):
                continue
            if data.draw(integers(0, 3)) >= (2 if kw else 1):
                continue
            var params = self.methods[m].params.copy()
            var convs = self.methods[m].convs.copy()
            var d = self.dflt_suffix(
                data, params, convs, data.draw(integers(1, 2))
            )
            var any = False
            for x in d:
                if x >= 0:
                    any = True
            if any:
                self.mdflt[m] = d^
        for st in range(len(self.structs)):
            for m in self.structs[st].impl_plan.copy():
                var args = self.impl_args(st, m)
                var params = self.subst_all(self.methods[m].params.copy(), args)
                var convs = self.methods[m].convs.copy()
                var n_trait = 0
                if m in self.mdflt:
                    for x in self.mdflt[m]:
                        if x >= 0:
                            n_trait += 1
                var choice = data.draw(integers(0, 3))
                var d: List[Int]
                if n_trait > 0:
                    if choice <= 1:
                        d = self.mdflt[m].copy()
                    elif choice == 2:
                        d = self.dflt_suffix(data, params, convs, n_trait)
                    else:
                        d = List[Int](length=len(params), fill=-1)
                elif choice == 0:
                    d = self.dflt_suffix(
                        data, params, convs, data.draw(integers(1, 2))
                    )
                else:
                    continue
                self.idflt[st * 4096 + m] = d^

    def call_dflts(self, m: Int, r: Int) -> List[Int]:
        """The defaults a call of method m on a receiver of static type r
        gets, by parameter (empty for none): an own method's; for a trait
        method, on a struct that implements it, the implementation's, else
        (an inherited default, or through a type parameter, an associated
        type or a conditional type) the trait's."""
        if self.methods[m].trait_id >= 0 and self.tkind[r] == STRUCT:
            var st = self.tid[r]
            if has(self.structs[st].impl_plan, m):
                var key = st * 4096 + m
                if key in self.idflt:
                    try:
                        return self.idflt[key].copy()
                    except:
                        pass
                return []
        if m in self.mdflt:
            try:
                return self.mdflt[m].copy()
            except:
                pass
        return []

    def sig_dflts(self, m: Int, st: Int) -> List[Int]:
        """The defaults method m's signature shows: struct st's
        implementation's (st >= 0), or the trait's or own method's."""
        var key = st * 4096 + m if st >= 0 else -1
        try:
            if st >= 0:
                if key in self.idflt:
                    return self.idflt[key].copy()
                return []
            if m in self.mdflt:
                return self.mdflt[m].copy()
        except:
            pass
        return []

    def default_expr(
        mut self, mut data: ConjectureData, t: Int, depth: Int
    ) raises -> Int:
        """A default value of type t, or -1: a literal, or a struct's
        constructor over default values, of a struct that isn't counted
        and holds no Res (Mojo evaluates a default at compile time and
        materializes it at each call, without its constructor: a counted
        value would be destroyed more often than made); for an Optional,
        `None` or such a value converted."""
        var kind = self.tkind[t]
        if kind == INT:
            var i = pick(data, len(self.literals))
            return self.add(
                E_LIT, self.literal_values[i], t, [], [], self.literals[i]
            )
        if kind == OPT and getenv("DECL_FUZZ_NO_OPT_DEFAULTS") == "":
            # `None` half the time, else the payload's default converted
            # (`Optional[T](d)`, or d converted implicitly)
            var d = -1
            if data.draw(booleans()):
                d = self.default_expr(data, self.opt_payload(t), depth + 1)
            if d < 0:
                return self.add(E_OPT, 0, t, [], [], String("None"))
            var text = self.exprs[d].text.copy()
            if data.draw(booleans()):
                text = String(self.ty_str(t, [], -1), "(", text, ")")
            return self.add(E_OPT, 1, t, [d], [], text^)
        if kind != STRUCT or depth > 2:
            return -1
        var st = self.tid[t]
        if self.structs[st].counted:
            return -1
        var kids = List[Int]()
        for ft in self.fields_of(t):
            var k = self.default_expr(data, ft, depth + 1)
            if k < 0:
                return -1
            kids.append(k)
        var text = String(
            self.ty_str(t, [], -1), "(", self.args_text(kids, 0), ")"
        )
        return self.add(E_NEW, 0, t, kids^, [], text^)

    def constrained(self, s: Int) -> Bool:
        """Whether struct s has a `where` of its own."""
        return len(self.structs[s].swhere) > 0

    def draw_dset(
        mut self, mut data: ConjectureData, s: Int, force: Int
    ) raises -> List[Int]:
        """The offsets d for which a signature over struct s's value
        parameter n can use `V[n + d]`: 0, force (unless 0) and each of 1
        and -1 half the time (both for the swhere kinds)."""
        var out: List[Int] = [0]
        var swhere_kind = self.mutant == MU_SWHERE or self.near == NR_SWHERE
        for d in [1, -1]:
            if d == force or swhere_kind or data.draw(booleans()):
                out.append(d)
        return out^

    def dset_props(self, s: Int, dset: List[Int]) -> List[Prop]:
        """Struct s's own `where`, shifted by each offset in dset."""
        var out = List[Prop]()
        for d in dset:
            out += Self.shifted(self.structs[s].swhere, d)
        return out^

    # ---- type equalities in `where` (`T.E0 == S2`)

    @staticmethod
    def teq_key(lhs: Int, a: Int) -> Int:
        return lhs * 1048576 + a

    def teq_holds(mut self, f: Int, i: Int, t: Int) -> Bool:
        """Whether t for function f's type parameter i meets its type
        equality: a binding equal to A, or a symbolic one (`U.E0`) whose
        equality is known (tfacts)."""
        var x = self.fns[f].teq_x[i]
        if x < 0:
            return True
        var lhs = self.assoc(x, t)
        var a = self.fns[f].teq_a[i]
        if not self.symbolic(lhs):
            return lhs == a
        return has(self.tfacts, Self.teq_key(lhs, a))

    def teq_reversed(mut self, f: Int, i: Int, t: Int) -> Bool:
        """Whether t meets function f's type equality only by one the
        caller knows written the other way round (`S2 == U.E0`)."""
        var x = self.fns[f].teq_x[i]
        if x < 0 or t < 0:
            return False
        var lhs = self.assoc(x, t)
        if not self.symbolic(lhs):
            return False
        var key = Self.teq_key(lhs, self.fns[f].teq_a[i])
        for j in range(len(self.tfacts)):
            if (
                self.tfacts[j] == key
                and self.tfacts_form[j] != self.fns[f].teq_form[i]
            ):
                return True
        return False

    def reqs_on(self, s: Int, skip: Int) -> List[Prop]:
        """What a function with a value parameter of struct s (V[n]) would
        need to know to call the other functions on V with V[n + d] (d in
        0, 1, -1): each of their propositions, with n + d for n."""
        var out = List[Prop]()
        for g in range(len(self.fns)):
            var vi = self.vw_fn_index(g)
            if g == skip or vi < 0:
                continue
            if self.tid[self.fns[g].params[vi]] != s:
                continue
            for pr in self.fns[g].vwhere:
                for d in [0, 1, -1]:
                    out.append(Prop(d + pr.c, pr.ge, pr.k, 0))
        return out^

    def draw_prop(
        mut self, mut data: ConjectureData, s: Int, f: Int
    ) raises -> Prop:
        """A proposition for function f's `where` about its V[n] (struct s):
        half the time one another function on V needs (so that f can call
        it with `V[n + d]`), else one true of some value V is used with."""
        var reqs = self.reqs_on(s, f)
        var form = data.draw(integers(0, 3))
        if len(reqs) > 0 and data.draw(booleans()):
            var r = reqs[pick(data, len(reqs))].copy()
            r.form = form
            # for the vwhere kinds, half the time a stronger one, which
            # implies it but isn't evidence for it (an assert can be)
            if (
                self.mutant == MU_VWHERE or self.near == NR_VWHERE
            ) and data.draw(booleans()):
                var bound = r.k - r.c
                bound += data.draw(integers(1, 2)) * (1 if r.ge else -1)
                r.c = data.draw(integers(-1, 1))
                r.k = bound + r.c
            return r^
        var values = self.structs[s].values.copy()
        var v = values[pick(data, len(values))]
        var c = data.draw(integers(-1, 1))
        var ge = data.draw(booleans())
        var j = data.draw(integers(0, 2))
        return Prop(c, ge, v + c - j if ge else v + c + j, form)

    def draw_assert(
        mut self, mut data: ConjectureData, vwhere: List[Prop], s: Int, f: Int
    ) raises -> Prop:
        """A `comptime assert` implied by the `where` propositions but not
        equal to any (it never fails, since every call meets the `where`):
        one another function on V needs, if one is implied, else a weaker
        form of a `where` proposition (`n >= 3` gives `n - 1 >= 1`)."""
        var cands = List[Prop]()
        for r in self.reqs_on(s, f):
            var equal = False
            var implied = False
            for a in vwhere:
                if a.ge == r.ge and a.c == r.c and a.k == r.k:
                    equal = True
                if Self.implies(a, r):
                    implied = True
            if implied and not equal:
                cands.append(r.copy())
        var form = data.draw(integers(0, 3))
        if len(cands) > 0 and data.draw(integers(0, 3)) > 0:
            var r = cands[pick(data, len(cands))].copy()
            r.form = form
            return r^
        ref a = vwhere[pick(data, len(vwhere))]
        var c = data.draw(integers(-1, 1))
        while c == a.c:
            c = data.draw(integers(-1, 1))
        var j = data.draw(integers(0, 2))
        var bound = a.k - a.c
        return Prop(c, a.ge, bound + c - j if a.ge else bound + c + j, form)

    def prop_text(mut self, pr: Prop, vi: Int, names: List[String]) -> String:
        """`n + c >= k` in one of four forms, `n + c > k - 1`, `k <= n +
        c`, ..., each side spelled as resolve_values draws."""
        var lhs = self.val_str(
            self.offset(self.intern(PARAM, vi, -1), pr.c), names
        )
        return Self.prop_str(lhs, pr.ge, pr.k, pr.form)

    @staticmethod
    def prop_str(lhs: String, ge: Bool, k0: Int, form: Int) -> String:
        """`lhs >= k` (or `<=`) in one of four forms (prop_text)."""
        var k = k0
        if form == 1 or form == 3:
            k += -1 if ge else 1
        var rhs = String("@@=", k, "@@")
        var op: String
        if form < 2:
            if ge:
                op = " >= " if form == 0 else " > "
            else:
                op = " <= " if form == 0 else " < "
            return String(lhs, op, rhs)
        if ge:
            op = " <= " if form == 2 else " < "
        else:
            op = " >= " if form == 2 else " > "
        return String(rhs, op, lhs)

    def methods_on(self, ty: Int, bounds: List[Int]) -> List[Int]:
        """Non-static methods callable on a value of type ty."""
        var out = List[Int]()
        if self.tkind[ty] == STRUCT:
            for m in self.structs[self.tid[ty]].own:
                if self.mw_holds(m, ty):
                    out.append(m)
        var cond = self.tkind[ty] == COND
        for t in range(len(self.traits)):
            if self.conforms(ty, t, bounds):
                for m in self.traits[t].methods:
                    # (on a conditional type, none whose signature has an
                    # associated type, whose binding the arms decide)
                    if not self.methods[m].is_static and not (
                        cond and self.sig_any_assoc(m)
                    ):
                        out.append(m)
        return out^

    def sig_any_assoc(self, m: Int) -> Bool:
        if self.has_any_assoc(self.methods[m].ret):
            return True
        for p in self.methods[m].params:
            if self.has_any_assoc(p):
                return True
        return False

    def cond_types(mut self, ctx: Ctx) -> List[Int]:
        """Conditional types to use undecided, as receivers and type
        arguments, through traits both arms conform to: those of ctx's
        usable variables, and the results of calls of functions with a
        conditional result type on the value arguments here; none in a
        constant ternary's branch (assume_dead)."""
        var out = List[Int]()
        if self.assume_dead(ctx):
            return out^
        for v in range(len(ctx.types)):
            var t = ctx.types[v]
            if (
                ctx.live[v]
                and not ctx.excl[v]
                and self.tkind[t] == COND
                and not has(out, t)
            ):
                out.append(t)
        for f in range(len(self.fns)):
            var ret = self.fns[f].ret
            if (
                self.tkind[ret] != COND
                or self.fns[f].rank >= ctx.rank
                or not self.raise_ok(ctx, self.fns[f].raise_ty)
            ):
                continue
            var vi = self.vw_fn_index(f)
            for c in self.targ_choices(ctx, f, vi):
                var t = self.subst_one(ret, vi, c)
                if self.tkind[t] == COND and not has(out, t):
                    out.append(t)
        return out^

    def method_args(
        mut self, m: Int, recv: Int, us: List[Int] = []
    ) -> List[Int]:
        """What to substitute into m's signature for receiver type recv;
        for a generic method, with us for its own parameters (HOLE i for
        each one missing)."""
        var out = List[Int]()
        if self.methods[m].trait_id >= 0:
            out.append(recv)
        else:
            ref sd = self.structs[self.methods[m].struct_id]
            if sd.generic or sd.valued:
                out.append(self.targ[recv])
        if self.is_generic_method(m):
            if len(out) == 0:
                out.append(self.int_ty)  # (PARAM 0 isn't used)
            for i in range(self.n_own(m)):
                out.append(
                    us[i] if i < len(us)
                    and us[i] >= 0 else self.intern(HOLE, i, -1)
                )
        return out^

    def method_ret(mut self, m: Int, recv: Int, us: List[Int] = []) -> Int:
        var args = self.method_args(m, recv, us)
        if len(args) == 0:
            return self.methods[m].ret
        return self.subst(self.methods[m].ret, args)

    def is_generic_method(self, m: Int) -> Bool:
        """Whether m has a parameter of its own: a type or a value."""
        return self.methods[m].mbound >= 0 or self.methods[m].mvalue >= 0

    def is_both(self, m: Int) -> Bool:
        """Whether m has two parameters of its own, `[U: TrN, k: Int]`."""
        return self.methods[m].mbound >= 0 and self.methods[m].mvalue >= 0

    def n_own(self, m: Int) -> Int:
        if self.is_both(m):
            return 2
        return 1 if self.is_generic_method(m) else 0

    def own_bounds(self, m: Int) -> List[Int]:
        """The bounds of m's own parameters (-1 for a value)."""
        if self.is_both(m):
            return [self.methods[m].mbound, -1]
        if self.methods[m].mbound >= 0:
            return [self.methods[m].mbound]
        return [-1] if self.methods[m].mvalue >= 0 else List[Int]()

    def own_names(self, m: Int, u: String = "U") -> List[String]:
        """The names of m's own parameters: U (or u) for a type, k for a
        value."""
        if self.is_both(m):
            return [u, "k"]
        if self.methods[m].mbound >= 0:
            return [u]
        return ["k"] if self.methods[m].mvalue >= 0 else List[String]()

    def trait_names(self, m: Int) -> List[String]:
        """The names in trait method m's signature: Self, then its own."""
        var out: List[String] = ["Self"]
        out += self.own_names(m)
        return out^

    def k_index(self, m: Int) -> Int:
        """The PARAM index of m's own value parameter k, or -1."""
        if self.methods[m].mvalue < 0:
            return -1
        return 2 if self.is_both(m) else 1

    def match_hole(mut self, pat: Int, ty: Int, mut assign: List[Int]) -> Bool:
        """Whether pat, with HOLE i for a generic method's own parameter i
        (`U` or `k`), is ty for some assignment (assign[i]); everything else
        in pat is fixed."""
        if self.tkind[pat] == HOLE:
            var i = self.tid[pat]
            if assign[i] < 0:
                assign[i] = ty
                return True
            return assign[i] == ty
        if self.tkind[pat] == OFF and self.tkind[self.targ[pat]] == HOLE:
            # k + c = ty: k = ty - c
            var tk = self.tkind[ty]
            if tk != VAL and tk != PARAM and tk != OFF:
                return False
            var solved = self.offset(ty, -self.tid[pat])
            return self.match_hole(self.targ[pat], solved, assign)
        if pat == ty:
            return True
        if (
            self.tkind[pat] == STRUCT
            and self.tkind[ty] == STRUCT
            and self.tid[pat] == self.tid[ty]
            and self.targ[pat] >= 0
            and self.targ[ty] >= 0
        ):
            return self.match_hole(self.targ[pat], self.targ[ty], assign)
        return False

    def method_fit(mut self, m: Int, r: Int, ty: Int, ctx: Ctx) -> Int:
        """Whether m on a receiver of type r can return ty: -2 if not."""
        if len(self.method_assign(m, r, ty, ctx)) == 0:
            return -2
        return 0

    def method_assign(mut self, m: Int, r: Int, ty: Int, ctx: Ctx) -> List[Int]:
        """What m's own parameters must be for m on a receiver of type r
        to return ty (-1 where any allowed one does; [-1] if m isn't
        generic), or [] if nothing makes it."""
        var ret = self.method_ret(m, r)
        if not self.is_generic_method(m):
            return [-1] if ret == ty else List[Int]()
        var bounds = self.own_bounds(m)
        var assign = List[Int](length=len(bounds), fill=-1)
        if not self.match_hole(ret, ty, assign):
            return []
        for i in range(len(bounds)):
            if assign[i] >= 0:
                if bounds[i] >= 0 and not self.conforms(
                    assign[i], bounds[i], ctx.bounds
                ):
                    return []
                if bounds[i] < 0 and not (
                    self.kw_holds(m, assign[i])
                    and self.rel_holds(m, r, assign[i])
                ):
                    return []
            elif len(self.own_choices(m, i, ctx, r)) == 0:
                return []
        return assign^

    def own_choices(
        mut self, m: Int, i: Int, ctx: Ctx, recv: Int = -1
    ) -> List[Int]:
        """What generic method m's own parameter i can be where nothing
        fixes it: a conforming type, or V's arguments in the pool that meet
        its `where` on k (and the one relating k to the receiver's n, of
        type recv)."""
        if self.own_bounds(m)[i] < 0:
            var out = List[Int]()
            for v in self.value_args(ctx, self.methods[m].mvalue):
                if self.kw_holds(m, v) and self.rel_holds(m, recv, v):
                    out.append(v)
            return out^
        return self.conforming(ctx, self.methods[m].mbound)

    def method_params(
        mut self, m: Int, recv: Int, us: List[Int] = []
    ) -> List[Int]:
        var args = self.method_args(m, recv, us)
        var params = self.methods[m].params.copy()
        if len(args) == 0:
            return params^
        return self.subst_all(params, args)

    def has_mut(self, m: Int) -> Bool:
        """Whether m takes `mut self` or a `mut` argument; such calls go
        only at the root of a statement."""
        if self.methods[m].self_conv == CONV_MUT:
            return True
        return has(self.methods[m].convs, CONV_MUT)

    def unify(mut self, pat: Int, ty: Int, mut assign: List[Int]) -> Bool:
        var kind = self.tkind[pat]
        if kind == VAL:
            return ty == pat
        if kind == ASSOC:
            # T.E<t> = ty (or T.E<u>.E<t>): checked once T is known
            # (call_assignment)
            var o = self.targ[pat]
            while self.tkind[o] == ASSOC:
                o = self.targ[o]
            if self.tkind[o] != PARAM:
                return pat == ty
            self.pend_p.append(self.tid[o])
            self.pend_t.append(pat)
            self.pend_ty.append(ty)
            return True
        if kind == COND:
            # (a conditional result type: the value parameter that
            # selects ty, checked once one is drawn, call_assignment)
            var x = self.conds[self.tid[pat]].x
            if self.tkind[x] != PARAM:
                return pat == ty
            self.pend_p.append(self.tid[x])
            self.pend_t.append(pat)
            self.pend_ty.append(ty)
            return True
        if kind == OFF:
            # n + c = ty, so n = ty - c (Mojo doesn't infer through the
            # arithmetic, but the generator solves for the arguments it
            # picks, and a value parameter's first argument is V[n])
            var tk = self.tkind[ty]
            if tk != VAL and tk != PARAM and tk != OFF:
                return False
            var n = self.targ[pat]
            var solved = self.offset(ty, -self.tid[pat])
            return self.unify(n, solved, assign)
        if kind == PARAM:
            var i = self.tid[pat]
            if assign[i] < 0:
                assign[i] = ty
                return True
            return assign[i] == ty
        if kind == INT or kind == RES:
            return self.tkind[ty] == kind
        if (
            kind == SUM
            or kind == VARIANT
            or kind == LIST
            or kind == SPAN
            or kind == OPT
        ):
            return ty == pat  # (a sum's tid isn't a struct's)
        if self.tkind[ty] != STRUCT or self.tid[ty] != self.tid[pat]:
            return False
        if self.targ[pat] < 0:
            return True
        return self.unify(self.targ[pat], self.targ[ty], assign)

    def closure(self, declared: List[Int]) -> List[Int]:
        """Every trait some trait in `declared` refines."""
        var out = List[Int]()
        for u in range(len(self.traits)):
            for x in declared:
                if self.refines(x, u):
                    out.append(u)
                    break
        return out^

    def simd_ok(self, t: Int) -> Bool:
        """Whether an extension of SIMD can conform to t (and its parents)
        with FM's fixed bodies: no associated constant or type (an
        extension can't define them), no generic or `deinit self` method,
        each one returning Int or Self."""
        for x in self.closure([t]):
            if self.traits[x].has_k or self.traits[x].assoc >= 0:
                return False
            for m in self.traits[x].methods:
                ref md = self.methods[m]
                if md.is_static:
                    continue
                if md.mbound >= 0 or md.mvalue >= 0:
                    return False
                if md.self_conv == CONV_DEINIT:
                    return False
                if md.ret != self.int_ty and md.ret != self.p0_ty:
                    return False
        return True

    def simd_text(self) -> String:
        """The `__extension SIMD(TrX)` blocks, one per trait: each method
        with the trait's signature (its `raises` and defaults too) and a
        fixed body over `Int(self[0])` and `Self(...)`, which work for
        every SIMD type."""
        var out = String()
        for x in self.simd_traits:
            out += String("__extension SIMD(Tr", x, "):\n")
            var first = True
            for m in self.traits[x].methods:
                if not first:
                    out += "\n"
                first = False
                var cs = List[Int]()
                try:
                    cs = self.simd_c[m].copy()
                except:
                    cs = [0, 0]
                out += self.sig_text(
                    m,
                    self.methods[m].params,
                    self.methods[m].ret,
                    self.trait_names(m),
                    -1,
                    defaults=self.sig_dflts(m, -1),
                )
                if self.methods[m].is_static:
                    out += String("        return Self(x + (", cs[0], "))\n")
                    continue
                if self.methods[m].self_conv == CONV_MUT:
                    out += String(
                        "        self = Self(Int(self[0]) + (", cs[1], "))\n"
                    )
                if self.methods[m].ret == self.int_ty:
                    out += String(
                        "        return Int(self[0]) + (", cs[0], ")\n"
                    )
                else:
                    out += String(
                        "        return Self(Int(self[0]) + (", cs[0], "))\n"
                    )
            if first:
                out += "    pass\n"
            out += "\n\n"
        return out^

    def make_ok(self, t: Int, bound: Int) -> Bool:
        """Whether a generic struct with bound `bound` can conform to `t`:
        each static make it must write needs a make of `T` of lower rank,
        to build its `Self.T` field."""
        for x in self.closure([t]):
            var mx = self.traits[x].make
            if mx < 0:
                continue
            var found = False
            for y in self.closure([bound]):
                var my = self.traits[y].make
                if my >= 0 and self.methods[my].rank < self.methods[mx].rank:
                    found = True
            if not found:
                return False
        return True

    # ---- declarations

    def draw_type(
        mut self, mut data: ConjectureData, pool: List[Int]
    ) raises -> Int:
        return pool[pick(data, len(pool))]

    def draw_sig_type(
        mut self, mut data: ConjectureData, pool: List[Int], own: Int
    ) raises -> Int:
        """A parameter or result type: Int, the declaration's own type
        (`Self`, the struct, `T`), or any type in the pool, a third each,
        so that calls returning the type wanted are common (for the
        Optional kinds, half of the last third an Optional type)."""
        var choice = data.draw(integers(0, 2))
        if choice == 0:
            return self.int_ty
        if choice == 1 and own >= 0:
            return own
        if self.opt_kind() and data.draw(booleans()):
            var ots = List[Int]()
            for t in pool:
                if self.tkind[t] == OPT:
                    ots.append(t)
            if len(ots) > 0:
                return ots[pick(data, len(ots))]
        return self.draw_type(data, pool)

    def binding_cands(mut self, s: Int, u: Int) -> List[Int]:
        """What struct s can bind an associated type with bound u to: types
        of its pool conforming to u (in its own terms), Self too."""
        ref sd = self.structs[s]
        var bounds = [sd.bound] if sd.generic else List[Int]()
        var pool = self.type_pool(bounds, len(self.structs))
        pool.append(self.self_type(s))
        var out = List[Int]()
        for t in pool:
            if not self.conforms(t, u, bounds) or has(out, t):
                continue
            # (not `B[Self.T.E0.E0]`: with S binding E0 to `B[S]`, B[S].E0
            # would be B[B[S].E0], an infinite type; one level, `B[Self.T.E0]`,
            # recurses on a smaller argument)
            if self.has_nested(t):
                continue
            # (not a type with a struct holding s by value, when a field
            # of s has type `Self.T.E<u>`: with `B1.f1: Self.T.E0`,
            # `B1.E0 = B2[...]` and a field `B1[B1[Self.T.E0]]` in B2, B2
            # holds a B2[...]: an infinite type, "attempt to resolve a
            # recursive reference to declaration")
            if self.assoc_field(s, u) and self.holds_in(t, s):
                continue
            # Mojo overflows its stack on `comptime E0 = B1[B1[Self.T.E0]]`
            # in a B1 with a field of type `Self.T.E0`, and on
            # `comptime E0 = B1[Self]` in one with a field of type
            # `Self.T.E0.E0` (modular/modular#7814): not the struct
            # twice around an associated type, nor twice at all if a
            # field has a nested associated type; nor another struct
            # twice when it has such a field (`B0.E0 = B1[B1[Self.T]]`,
            # with `B1.f1: B0[Self.T.E0.E0]` and `B1.E0 = B0[B0[Self.T]]`)
            if getenv("DECL_FUZZ_NO_ASSOC_NEST_WORKAROUND") == "":
                var twice = False
                var nested_field = self.has_nested_field(s)
                for x in range(len(self.structs)):
                    if self.nest_count(t, x) > 0 and self.has_nested_field(x):
                        nested_field = True
                    if self.nest_count(t, x) < 2:
                        continue
                    if x == s and self.has_any_assoc(t):
                        twice = True
                    if self.has_nested_field(x) or self.has_nested_field(s):
                        twice = True
                if twice:
                    continue
                # (nor, then, two structs around an associated type: with
                # `B1.f1: Self.T.E0.E0` and `B1.E0 = B1[B3[Self.T.E0]]`
                # (B3 binding E0 the same way), B1[B1[X]] has a field of a
                # type that grows at each expansion)
                if nested_field and self.assoc_depth(t) >= 2:
                    continue
            out.append(t)
        return out^

    def nest_count(self, ty: Int, s: Int) -> Int:
        """How many times struct s is in ty's chain of type arguments."""
        var n = 0
        var t = ty
        while t >= 0:
            if self.tkind[t] == STRUCT and self.tid[t] == s:
                n += 1
            if self.tkind[t] != STRUCT and self.tkind[t] != ASSOC:
                break
            t = self.targ[t]
        return n

    def assoc_field(self, s: Int, u: Int) -> Bool:
        """Whether a field of struct s has `X.E<u>` in it."""
        for f in self.structs[s].fields:
            if self.has_assoc(f, u):
                return True
        return False

    def holds_in(self, ty: Int, s: Int) -> Bool:
        """Whether a struct other than s in ty holds struct s by value: in
        its fields (their type arguments and `Variant` alternatives too),
        or theirs, transitively."""
        var seen = List[Int]()
        var todo = List[Int]()
        for x in self.structs_in(ty):
            if x != s:
                todo.append(x)
        while len(todo) > 0:
            var x = todo.pop()
            if has(seen, x):
                continue
            seen.append(x)
            for f in self.structs[x].fields:
                for y in self.structs_in(f):
                    if y == s:
                        return True
                    todo.append(y)
        return False

    def structs_in(self, ty: Int) -> List[Int]:
        """The structs in ty's chain of type arguments and in its `Variant`
        alternatives."""
        var out = List[Int]()
        var todo: List[Int] = [ty]
        while len(todo) > 0:
            var t = todo.pop()
            while t >= 0:
                var kind = self.tkind[t]
                if kind == STRUCT:
                    if not has(out, self.tid[t]):
                        out.append(self.tid[t])
                elif kind == VARIANT:
                    for a in self.variants[self.tid[t] - VARIANT_BASE]:
                        todo.append(a)
                    break
                elif kind == LIST:
                    todo.append(self.lists[self.tid[t] - LIST_BASE])
                    break
                elif kind == OPT:
                    todo.append(self.opts[self.tid[t] - OPT_BASE])
                    break
                elif kind != ASSOC:
                    break
                t = self.targ[t]
        return out^

    def is_nested(self, ty: Int) -> Bool:
        """Whether ty is an associated type of one, `T.E0.E1`."""
        return self.tkind[ty] == ASSOC and self.tkind[self.targ[ty]] == ASSOC

    def has_nested_field(self, s: Int) -> Bool:
        """Whether a field of struct s has a nested associated type."""
        for f in self.structs[s].fields:
            if self.has_nested(f):
                return True
        return False

    def has_nested(self, ty: Int) -> Bool:
        """Whether ty has a nested associated type (`X.E0.E1`) in it."""
        var t = ty
        while t >= 0:
            if self.is_nested(t):
                return True
            if self.tkind[t] != STRUCT and self.tkind[t] != ASSOC:
                return False
            t = self.targ[t]
        return False

    def assoc_depth(self, ty: Int) -> Int:
        """How many structs wrap the associated type in ty's chain of type
        arguments (`B1[B3[T.E0]]`: 2), or 0 if there's none."""
        var n = 0
        var t = ty
        while t >= 0:
            if self.tkind[t] == ASSOC:
                return n
            if self.tkind[t] != STRUCT:
                return 0
            n += 1
            t = self.targ[t]
        return 0

    def has_any_assoc(self, ty: Int) -> Bool:
        var t = ty
        while t >= 0:
            if self.tkind[t] == ASSOC:
                return True
            if self.tkind[t] != STRUCT:
                return False
            t = self.targ[t]
        return False

    def has_assoc(self, ty: Int, t: Int) -> Bool:
        """Whether ty has an associated type `X.E<t>` in it."""
        var kind = self.tkind[ty]
        if kind == ASSOC and self.tid[ty] == t:
            return True
        if (kind == STRUCT or kind == ASSOC) and self.targ[ty] >= 0:
            return self.has_assoc(self.targ[ty], t)
        return False

    def sig_has_assoc(self, m: Int, t: Int) -> Bool:
        """Whether method m's signature (in its trait's terms) has
        `X.E<t>` in it."""
        if self.has_assoc(self.methods[m].ret, t):
            return True
        for p in self.methods[m].params:
            if self.has_assoc(p, t):
                return True
        return False

    def well_formed(self, ty: Int, bounds: List[Int]) -> Bool:
        """Whether each generic struct in ty has an argument conforming to
        its bound (and each associated type's owner conforms to its
        trait)."""
        var kind = self.tkind[ty]
        if kind == ASSOC:
            return self.conforms(
                self.targ[ty], self.tid[ty], bounds
            ) and self.well_formed(self.targ[ty], bounds)
        if kind == VARIANT:
            # (a field's Variant type over `B0[S1]`, drawn before S1 gave up
            # a conformance in draw_bindings)
            for a in self.variants[self.tid[ty] - VARIANT_BASE]:
                if not self.well_formed(a, bounds):
                    return False
            return True
        if kind == LIST:
            return self.well_formed(
                self.lists[self.tid[ty] - LIST_BASE], bounds
            )
        if kind == OPT:
            return self.well_formed(self.opts[self.tid[ty] - OPT_BASE], bounds)
        if kind == SUM:
            # (a union's payload `B0[S1]`, drawn before S1 gave up a
            # conformance in draw_bindings)
            for c in self.sums[self.tid[ty]]:
                for t in c:
                    if not self.well_formed(t, bounds):
                        return False
            return True
        if kind != STRUCT or self.targ[ty] < 0:
            return True
        ref sd = self.structs[self.tid[ty]]
        if sd.generic and not self.conforms(self.targ[ty], sd.bound, bounds):
            return False
        return self.well_formed(self.targ[ty], bounds)

    def all_traits(self, s: Int) -> List[Int]:
        """Struct s's declared conformances, the conditional one too."""
        var out = self.structs[s].traits.copy()
        if self.structs[s].cond >= 0:
            out.append(self.structs[s].cond)
        return out^

    def draw_bindings(mut self, mut data: ConjectureData) raises:
        """Each struct binds the associated types of the traits it conforms
        to. First, until nothing changes, a struct gives up conformances
        whose associated type nothing it can name conforms to the bound
        of (giving one up can leave another struct without candidates)."""
        var changed = True
        var dropped = False
        while changed:
            changed = False
            for s in range(len(self.structs)):
                for x in self.closure(self.all_traits(s)):
                    var u = self.traits[x].assoc
                    if u < 0 or len(self.binding_cands(s, u)) > 0:
                        continue
                    var kept = List[Int]()
                    for t in self.structs[s].traits:
                        if not self.refines(t, x):
                            kept.append(t)
                    self.structs[s].traits = kept^
                    var c = self.structs[s].cond
                    if c >= 0 and self.refines(c, x):
                        self.structs[s].cond = -1
                    changed = True
                    dropped = True
                    break
        # (fields were drawn before: `B0[S2]` may be wrong now)
        if dropped:
            for s in range(len(self.structs)):
                var bounds = [self.structs[s].bound] if self.structs[
                    s
                ].generic else List[Int]()
                for t in self.structs[s].fields.copy():
                    if not self.well_formed(t, bounds):
                        raise Error("STUCK")
            for i in range(len(self.sums)):
                if not self.well_formed(self.intern(SUM, i, -1), []):
                    raise Error("STUCK")
        for s in range(len(self.structs)):
            var need = self.closure(self.all_traits(s))
            # (constants only the traits given up needed would be extra,
            # and a missing mutant could remove one)
            ref sd = self.structs[s]
            var kt = List[Int]()
            var kv = List[Int]()
            var ks = List[Int]()
            for i in range(len(sd.k_traits)):
                if has(need, sd.k_traits[i]):
                    kt.append(sd.k_traits[i])
                    kv.append(sd.k_values[i])
                    ks.append(sd.k_sources[i])
            self.structs[s].k_traits = kt^
            self.structs[s].k_values = kv^
            self.structs[s].k_sources = ks^
            for x in need:
                var u = self.traits[x].assoc
                if u < 0:
                    continue
                var cands = self.binding_cands(s, u)
                self.structs[s].a_traits.append(x)
                self.structs[s].a_types.append(cands[pick(data, len(cands))])

    def mentions(self, ty: Int, p: Int) -> Bool:
        """Whether type ty mentions PARAM p."""
        var kind = self.tkind[ty]
        if kind == PARAM:
            return self.tid[ty] == p
        if kind == COND:
            ref d = self.conds[self.tid[ty]]
            return (
                self.tid[d.x] == p
                or self.mentions(d.a, p)
                or self.mentions(d.b, p)
            )
        if (kind == STRUCT or kind == ASSOC or kind == OFF) and self.targ[
            ty
        ] >= 0:
            return self.mentions(self.targ[ty], p)
        return False

    def draw_signature(
        mut self,
        mut data: ConjectureData,
        bounds: List[Int],
        extra: List[Int],
        own: Int,
        mut_often: Bool,
        mut params: List[Int],
        mut convs: List[Int],
        mut mbound: Int,
        mut mvalue: Int,
        mut kwhere: List[Prop],
        own_struct: Int = -1,
    ) raises -> Int:
        """A method's parameters (into params and convs) and result type,
        in a context with these bounds and extra types. A quarter of them
        (half for the rename near miss) are generic, `[U: TrN]` (into
        mbound): U is PARAM 1, the type of the first parameter (which Mojo
        infers it from), and often of others and the result. Parameters
        whose types mention U aren't `mut`, which calls would need places
        of each U for. Another eighth (more for the value kinds) have a
        value parameter `[k: Int]` instead (into mvalue, the struct V of
        their first parameter, `V[k]`), when some struct has one. A third
        of the generic ones (2/3 for the own2 kinds) have both, `[U: TrN,
        k: Int]` (PARAM 1 and 2; their first parameters are U and
        `V[k]`). A struct's own method (of own_struct) with one has a
        `where` on k a third of the time (2/3 for the vwhere kinds), into
        kwhere, and, for a V with a `where` of its own, that one for each
        `V[k + d]` it uses; a trait's can't (Mojo doesn't allow `where` on
        trait methods), so its V has none."""
        var valued = List[Int]()
        for st in range(len(self.structs)):
            if self.structs[st].valued and (
                own_struct >= 0 or not self.constrained(st)
            ):
                valued.append(st)
        var own2_kind = self.mutant == MU_OWN2 or self.near == NR_OWN2
        var choice = data.draw(integers(0, 7))
        if choice < (4 if self.near == NR_RENAME or own2_kind else 2):
            mbound = pick(data, len(self.traits))
            if len(valued) > 0 and data.draw(integers(0, 2)) < (
                2 if own2_kind else 1
            ):
                mvalue = valued[pick(data, len(valued))]
        elif len(valued) > 0 and choice < (
            6 if self.mutant == MU_VALUE or self.near == NR_VALUE_EXPR else 3
        ):
            mvalue = valued[pick(data, len(valued))]
        var generic = mbound >= 0 or mvalue >= 0
        var both = mbound >= 0 and mvalue >= 0
        var kp = 2 if both else 1
        var bs = bounds.copy()
        var sig_own = own
        if generic:
            if len(bs) == 0:
                bs.append(-1)  # (PARAM 0 is a value or unused)
            bs.append(mbound)  # (-1 for a value parameter)
            if both:
                bs.append(-1)
        var pool = self.type_pool(bs, len(self.structs))
        pool += extra.copy()
        if mvalue >= 0:
            if own_struct >= 0:
                var vwhere_kind = (
                    self.mutant == MU_VWHERE or self.near == NR_VWHERE
                )
                if data.draw(integers(0, 2)) < (2 if vwhere_kind else 1):
                    kwhere.append(self.draw_prop(data, mvalue, -1))
                if self.constrained(mvalue):
                    kwhere += self.dset_props(
                        mvalue, self.draw_dset(data, mvalue, 0)
                    )
            pool += self.types_ok(
                self.value_family(mvalue, kp), Self.keys_of(kwhere, kp)
            )
        if generic:
            var firsts = List[Int]()
            if mbound >= 0:
                firsts.append(self.intern(PARAM, 1, -1))
            if mvalue >= 0:
                firsts.append(
                    self.intern(STRUCT, mvalue, self.intern(PARAM, kp, -1))
                )
            for u in firsts:
                params.append(u)
                convs.append(CONV_VAR if data.draw(booleans()) else CONV_READ)
            if data.draw(booleans()):
                sig_own = firsts[pick(data, len(firsts))]
        for _ in range(data.draw(integers(0, 1 if generic else 2))):
            var t = self.draw_sig_type(data, pool, sig_own)
            var c = draw_conv(data, mut_often)
            if (
                generic
                and c == CONV_MUT
                and (self.mentions(t, 1) or self.mentions(t, 2))
            ):
                c = CONV_READ
            params.append(t)
            convs.append(c)
        return self.draw_sig_type(data, pool, sig_own)

    def variant_kind(self) -> Bool:
        """Whether the kind drawn is about Variants (they get more)."""
        return (
            self.mutant == MU_VARIANT
            or self.mutant == MU_UNWRAP
            or self.mutant == MU_VREPLACE
            or self.near == NR_VARIANT
            or self.near == NR_VREPLACE
        )

    def cond_kind(self) -> Bool:
        return (
            self.mutant == MU_COND_ARM
            or self.mutant == MU_COND_USE
            or self.mutant == MU_COND_METH
            or self.near == NR_COND
        )

    def draw_cond(
        mut self,
        mut data: ConjectureData,
        s: Int,
        vi: Int,
        f: Int,
        vwhere: List[Prop],
        asserts: List[Prop],
        n_structs: Int,
    ) raises -> Int:
        """A conditional type for function f's parameter, over its value
        parameter n (PARAM vi) of struct s: `(V[n + d] if <prop> else B)`,
        prop drawn as for a `where` (draw_prop), or half the time for the
        cond_refine near miss one its `where` or assert gives (in another
        form), and B a concrete type."""
        var pr = self.draw_prop(data, s, f)
        if self.near == NR_COND and data.draw(booleans()):
            var known = vwhere.copy()
            known += asserts.copy()
            if len(known) > 0:
                pr = known[pick(data, len(known))].copy()
                pr.form = (pr.form + data.draw(integers(1, 3))) % 4
        var ds: List[Int] = [0, 0, 1, -1]
        var a = self.intern(
            STRUCT,
            s,
            self.offset(self.intern(PARAM, vi, -1), ds[pick(data, len(ds))]),
        )
        # (for a V with a `where` of its own, an offset f's `where` gives
        # evidence for)
        if not self.type_ok(a, Self.keys_of(vwhere, vi)):
            a = self.intern(STRUCT, s, self.intern(PARAM, vi, -1))
        var pool = self.type_pool([], n_structs)
        # (3/4 of the time one sharing a trait with V, so that a value of
        # the type is usable through it undecided)
        # (mostly one with a non-generic method returning Int, which
        # most positions can use)
        var sharing = List[Int]()
        var sharing_int = List[Int]()
        for t in pool:
            var shares = False
            var with_int = False
            for x in range(len(self.traits)):
                if self.conforms(t, x, []) and self.conforms(a, x, []):
                    shares = True
                    for m in self.traits[x].methods:
                        if (
                            not self.methods[m].is_static
                            and self.methods[m].ret == self.int_ty
                            and not self.is_generic_method(m)
                        ):
                            with_int = True
            if shares:
                sharing.append(t)
            if with_int:
                sharing_int.append(t)
        # (not a sum type: its values are only matched)
        var arms = List[Int]()
        for t in pool:
            if self.tkind[t] != SUM:
                arms.append(t)
        var b = arms[pick(data, len(arms))]
        if len(sharing) > 0 and data.draw(integers(0, 3)) > 0:
            b = sharing[pick(data, len(sharing))]
            if len(sharing_int) > 0 and data.draw(integers(0, 3)) > 0:
                b = sharing_int[pick(data, len(sharing_int))]
        return self.cond(
            self.intern(PARAM, vi, -1), pr.c, pr.ge, pr.k, a, b, pr.form
        )

    def exc_kind(self) -> Bool:
        """Whether the kind drawn is about exceptions (they raise more)."""
        return (
            self.mutant == MU_UNHANDLED
            or self.mutant == MU_RAISE_CTX
            or self.mutant == MU_RAISE_TYPE
            or self.mutant == MU_RAISE_IMPL
            or self.mutant == MU_TRY_SCOPE
            or self.mutant == MU_TRY_MOVE
            or self.near == NR_UNREACHABLE
            or self.near == NR_TRY_MOVE
        )

    def draw_method_raise(
        mut self, mut data: ConjectureData, self_conv: Int, exc_kind: Bool
    ) raises -> Int:
        """What a method raises: nothing, Error or Xk, for a third of them
        (1/2 for the exception kinds), never with `deinit self` (a counted
        struct's has to call `_died()`)."""
        if not self.exceptions or self_conv == CONV_DEINIT:
            return -1
        if data.draw(integers(0, 5)) >= (3 if exc_kind else 2):
            return -1
        if data.draw(integers(0, 2)) == 0:
            return -2
        return pick(data, self.n_err)

    def draw_declarations(mut self, mut data: ConjectureData) raises:
        # mut_read and alias mutants, and disjoint near misses, need calls
        # with `mut` arguments; mut_uninit and mut_reinit, bodies with them
        var mut_often = (
            self.mutant == MU_MUT_READ
            or self.mutant == MU_ALIAS
            or self.mutant == MU_MUT_UNINIT
            or self.mutant == MU_RET_UNINIT
            or self.near == NR_DISJOINT
            or self.near == NR_MUT_REINIT
            or self.near == NR_EARLY_RETURN
        )
        var mut_self_from = 2 if mut_often else 3  # `mut self` 1/2 or 1/4
        # `deinit self` for 1/6 of the other methods (1/2 for the deinit
        # near misses)
        var deinit_odds = 3 if (
            self.near == NR_DEINIT_DROP or self.near == NR_DEINIT_MOVE
        ) else 1
        var teq_kind = self.mutant == MU_TEQ or self.near == NR_TEQ
        var assoc_kind = (
            self.mutant == MU_ASSOC or self.near == NR_ASSOC or teq_kind
        )
        var exc_kind = self.exc_kind()
        self.exceptions = not (
            self.mutant == MU_MUT_UNINIT
            or self.mutant == MU_RET_UNINIT
            or self.near == NR_MUT_REINIT
            or self.near == NR_EARLY_RETURN
        )
        # trait headers: parents, capability, K, make (FJ: classes in
        # order, so the refinement relation is acyclic)
        var n_traits = data.draw(integers(1, 4))
        for t in range(n_traits):
            var parents = List[Int]()
            if t > 0:
                for _ in range(data.draw(integers(0, 2))):
                    var p = pick(data, t)
                    if not has(parents, p):
                        parents.append(p)
            var cap = CAP_IC - data.draw(integers(0, 1))
            var strengthens = False
            if len(parents) > 0:
                var inherited = CAP_C
                for p in parents:
                    inherited = max(inherited, self.traits[p].cap)
                strengthens = cap > inherited
                cap = max(cap, inherited)
            var has_k = data.draw(booleans())
            # an associated type `comptime E<t>: TrU` for a third (2/3 for
            # the assoc kinds), with any trait as its bound
            var assoc = -1
            if data.draw(integers(0, 2)) < (2 if assoc_kind else 1):
                assoc = pick(data, n_traits)
            var make = -1
            if data.draw(booleans()):
                make = len(self.methods)
                self.methods.append(
                    MethodDecl(
                        String("make", t),
                        t,
                        -1,
                        True,
                        CONV_READ,
                        [self.int_ty],
                        [CONV_READ],
                        self.p0_ty,
                        data.draw(integers(0, MAX_RANK)),
                        False,
                        -1,
                        -1,
                        -1,
                        [],
                        [],
                        -1,
                    )
                )
            var methods = List[Int]()
            if make >= 0:
                methods.append(make)
            self.traits.append(
                TraitDecl(
                    parents^, methods^, has_k, make, cap, strengthens, assoc
                )
            )

        # struct headers: capability, fields over earlier structs only
        # (acyclic, like FJ's fields) that are at least as capable,
        # conformances, associated constants
        # (at least three, mostly without parameters, for the conversion
        # kinds: conversions are between those)
        var conv_kind = self.conv_kind()
        var n_structs = data.draw(integers(3 if conv_kind else 1, 5))
        var vwhere_kind = self.mutant == MU_VWHERE or self.near == NR_VWHERE
        var cond_kind = self.cond_kind()
        var swhere_kind = self.mutant == MU_SWHERE or self.near == NR_SWHERE
        var value_kind = (
            self.mutant == MU_VALUE
            or self.near == NR_VALUE_EXPR
            or vwhere_kind
            or cond_kind
            or swhere_kind
        )
        var where_kind = (
            self.mutant == MU_WHERE
            or self.mutant == MU_WHERE_IMPL
            or self.near == NR_WHERE
        )
        for s in range(n_structs):
            # (2/3 for the where kinds, which need conditional conformances)
            var generic = data.draw(integers(0, 2)) < (
                2 if where_kind else (0 if conv_kind else 1)
            )
            # a value parameter for 1/4 of the others (3/4 for the value
            # kinds, none for the conversion kinds), with one or two values
            var valued = (
                not generic
                and not conv_kind
                and data.draw(integers(0, 3)) < (3 if value_kind else 1)
            )
            var values = List[Int]()
            if valued:
                for i in range(data.draw(integers(1, 3))):
                    var k = data.draw(integers(-2, 5))
                    if i > 0 and data.draw(booleans()):
                        # a neighbor, so that `V[n + 1]` results are wanted
                        k = values[len(values) - 1] + (
                            1 if data.draw(booleans()) else -1
                        )
                    if not has(values, k):
                        values.append(k)
            # a `where` of its own for a quarter of them (3/4 for the
            # swhere kinds), true of every value it's used with
            var swhere = List[Prop]()
            if valued and data.draw(integers(0, 3)) < (3 if swhere_kind else 1):
                var lo = values[0]
                var hi = values[0]
                for v in values:
                    lo = min(lo, v)
                    hi = max(hi, v)
                var c = data.draw(integers(-1, 1))
                var ge = data.draw(booleans())
                var j = data.draw(integers(0, 1))
                swhere.append(
                    Prop(
                        c,
                        ge,
                        lo + c - j if ge else hi + c + j,
                        data.draw(integers(0, 3)),
                    )
                )
            var bound = pick(data, n_traits) if generic else -1
            var bounds = [bound] if generic else List[Int]()
            var cap_max = self.traits[bound].cap if generic else CAP_IC
            var cap = cap_max - data.draw(integers(0, cap_max))
            var pool = self.type_pool(bounds, s)
            var fit = List[Int]()
            for t in pool:
                if self.cap_of(t, bounds) >= cap:
                    fit.append(t)
            var fields = List[Int]()
            if generic:
                fields.append(self.p0_ty)
            for _ in range(data.draw(integers(0 if generic else 1, 3))):
                fields.append(self.draw_type(data, fit))
            # a field of a new `Variant` type over two earlier structs, for
            # a quarter of the structs (half for the variant kinds), when
            # it's as capable as the struct
            if data.draw(integers(0, 3)) < (2 if self.variant_kind() else 1):
                var concrete = List[Int]()
                for t in self.type_pool([], s):
                    if self.tkind[t] == STRUCT:
                        concrete.append(t)
                if len(concrete) >= 2:
                    var alts = List[Int]()
                    for _ in range(2):
                        alts.append(concrete.pop(pick(data, len(concrete))))
                    var cap_v = min(
                        self.cap_of(alts[0], []), self.cap_of(alts[1], [])
                    )
                    if cap_v >= cap:
                        var vi = self.variant_index(alts^)
                        fields.append(
                            self.intern(VARIANT, VARIANT_BASE + vi, -1)
                        )
            # a field of a new union or enum type over earlier types (an
            # earlier struct's Optional field types too, unless
            # DECL_FUZZ_NO_UNION_OPTS=1), for a quarter of the structs
            # (half for the sum kinds), as capable as the struct
            if getenv("DECL_FUZZ_NO_SUM_PLACES") == "" and data.draw(
                integers(0, 3)
            ) < (2 if self.sum_kind() else 1):
                var payload = List[Int]()
                for t in self.type_pool([], s):
                    var k = self.tkind[t]
                    if (
                        k == INT
                        or k == RES
                        or k == STRUCT
                        or (k == OPT and self.union_opts_ok())
                    ):
                        payload.append(t)
                var si = self.new_sum(
                    data, payload, data.draw(integers(0, 2)) == 0, cap
                )
                fields.append(self.intern(SUM, si, -1))
            # a field of a new `Optional` type over an earlier type (Int,
            # Res, a concrete struct, or a union or enum: unless
            # DECL_FUZZ_NO_OPT_SUMS=1) at least as capable as the struct,
            # for a quarter of the structs (half for the Optional kinds),
            # unless DECL_FUZZ_NO_OPT_FIELDS=1; for the Optional kinds,
            # always when there's an earlier struct with an Optional field,
            # its payload then half the time (names bind deeper in it)
            if (
                getenv("DECL_FUZZ_NO_OPT_FIELDS") == ""
                and getenv("DECL_FUZZ_NO_OPTIONALS") == ""
            ):
                var pts = List[Int]()
                var nested_opts = List[Int]()
                var sums_ok = getenv("DECL_FUZZ_NO_OPT_SUMS") == ""
                for t in self.type_pool([], s):
                    var k = self.tkind[t]
                    if (
                        (
                            k == INT
                            or k == RES
                            or k == STRUCT
                            or (k == SUM and sums_ok)
                        )
                        and not self.symbolic(t)
                        and self.cap_of(t, []) >= cap
                        and self.movable_ok(t)
                    ):
                        pts.append(t)
                        if k == STRUCT and self.opt_kind():
                            for ft in self.fields_of(t):
                                if self.tkind[ft] == OPT:
                                    nested_opts.append(t)
                                    break
                if len(pts) > 0 and (
                    len(nested_opts) > 0
                    or data.draw(integers(0, 3)) < (2 if self.opt_kind() else 1)
                ):
                    var pt = pts[pick(data, len(pts))]
                    if len(nested_opts) > 0 and data.draw(booleans()):
                        pt = nested_opts[pick(data, len(nested_opts))]
                    var oi = self.opt_index(pt)
                    fields.append(self.intern(OPT, OPT_BASE + oi, -1))
            # a field of a new `List` type over an earlier type (Int, Res or
            # a concrete Copyable struct), for a quarter of the structs that
            # aren't ImplicitlyCopyable (half for the list kinds), unless
            # DECL_FUZZ_NO_LIST_FIELDS=1 (or DECL_FUZZ_NO_LISTS=1); later
            # structs can draw it as any other field type
            if (
                cap <= CAP_C
                and self.list_fields_ok()
                and data.draw(integers(0, 3)) < (2 if self.list_kind() else 1)
            ):
                var elems = List[Int]()
                var nested = List[Int]()
                for t in self.type_pool([], s):
                    var k = self.tkind[t]
                    if (
                        (k == INT or k == RES or k == STRUCT)
                        and self.cap_of(t, []) >= CAP_C
                        and not self.symbolic(t)
                    ):
                        elems.append(t)
                    if k == LIST and self.nested_lists_ok():
                        nested.append(t)
                var et = self.int_ty if data.draw(booleans()) else elems[
                    pick(data, len(elems))
                ]
                # (a list of lists, over an earlier list type, a quarter of
                # the time (half for the list kinds) there's one)
                if len(nested) > 0 and data.draw(integers(0, 3)) < (
                    2 if self.list_kind() else 1
                ):
                    et = nested[pick(data, len(nested))]
                var li = self.list_index(et)
                fields.append(self.intern(LIST, LIST_BASE + li, -1))
            var traits = List[Int]()
            for t in range(n_traits):
                # (1/4 for the where kinds, leaving traits for a
                # conditional conformance)
                if (
                    data.draw(integers(0, 3)) < (1 if where_kind else 2)
                    and self.traits[t].cap <= cap
                    and (not generic or self.make_ok(t, bound))
                ):
                    traits.append(t)
            # (valued ones with none get one, so that values of
            # conditional types over them have something to be used
            # through)
            if valued and len(traits) == 0:
                var fit_traits = List[Int]()
                for t in range(n_traits):
                    if self.traits[t].cap <= cap:
                        fit_traits.append(t)
                if len(fit_traits) > 0:
                    traits.append(fit_traits[pick(data, len(fit_traits))])
            # a conditional conformance for a third of the generic structs
            # (2/3 for the where kinds), to a trait not implied otherwise
            var cond = -1
            var cond_req = -1
            if generic and data.draw(integers(0, 2)) < (3 if where_kind else 1):
                var given = self.closure(traits)
                var cands = List[Int]()
                for t in range(n_traits):
                    if (
                        not has(given, t)
                        and self.traits[t].cap <= cap
                        and self.make_ok(t, bound)
                    ):
                        cands.append(t)
                if len(cands) > 0:
                    cond = cands[pick(data, len(cands))]
                    # usually a condition the bound doesn't imply
                    var reqs = List[Int]()
                    for u in range(n_traits):
                        if not self.refines(bound, u):
                            reqs.append(u)
                    # (for the where near miss, half the time one it does,
                    # so that it holds for every type argument)
                    var odds = 2 if self.near == NR_WHERE else 3
                    if len(reqs) > 0 and data.draw(integers(0, 3)) < odds:
                        cond_req = reqs[pick(data, len(reqs))]
                    else:
                        cond_req = pick(data, n_traits)
            var cond_where = where_kind or data.draw(booleans())
            # half the structs declare some conformances in `__extension`
            # blocks (3/4 of the traits that can be: an extension can't
            # bind an associated type or a constant, nor give a trait's
            # default implementations, modular/modular#5607)
            var ext = List[Int]()
            # (not for a struct with a `where` of its own: an extension's
            # bodies and signatures don't know it, "lacking evidence" for
            # `Self(...)`, V's methods, `V[Self.n]`, modular/modular#7832,
            # unless DECL_FUZZ_NO_EXT_WHERE_WORKAROUND=1)
            var ext_where_ok = (
                len(swhere) == 0
                or getenv("DECL_FUZZ_NO_EXT_WHERE_WORKAROUND") != ""
            )
            if data.draw(booleans()) and ext_where_ok:
                for t in traits:
                    # (not one the conditional conformance's trait refines:
                    # its default methods are then "lacking evidence" where
                    # the condition isn't known, as if the extension
                    # weren't there; see mojo-bugs/unfiled/ext-refined-cond,
                    # unless DECL_FUZZ_NO_EXT_COND_WORKAROUND=1)
                    if (
                        cond >= 0
                        and self.refines(cond, t)
                        and getenv("DECL_FUZZ_NO_EXT_COND_WORKAROUND") == ""
                    ):
                        continue
                    if self.ext_ok(t) and data.draw(integers(0, 3)) > 0:
                        ext.append(t)
            var all_traits = traits.copy()
            if cond >= 0:
                all_traits.append(cond)
            var k_traits = List[Int]()
            var k_values = List[Int]()
            var k_sources = List[Int]()
            for u in self.closure(all_traits):
                if not self.traits[u].has_k:
                    continue
                k_traits.append(u)
                k_values.append(data.draw(integers(-5, 20)))
                var source = -1
                if valued and data.draw(booleans()):
                    source = -2  # (`Self.n + v`)
                if generic and data.draw(integers(0, 3)) > 0:
                    var sources = List[Int]()
                    for v in self.closure([bound]):
                        if self.traits[v].has_k:
                            sources.append(v)
                    if len(sources) > 0:
                        source = sources[pick(data, len(sources))]
                k_sources.append(source)
            var counted = data.draw(booleans())
            var refs = List[Bool]()
            for _ in range(len(fields)):
                refs.append(data.draw(booleans()))
            # a third of the fields (2/3 for the ref_mut kind) have a `mut
            # self` accessor
            var muts = List[Bool]()
            for _ in range(len(fields)):
                muts.append(
                    data.draw(integers(0, 2))
                    < (2 if self.mutant == MU_REF_MUT else 1)
                )
            self.muts.append(muts^)
            self.structs.append(
                StructDecl(
                    String("B" if generic else ("V" if valued else "S"), s),
                    generic,
                    bound,
                    cap,
                    fields^,
                    traits^,
                    [],
                    [],
                    [],
                    k_traits^,
                    k_values^,
                    k_sources^,
                    counted,
                    refs^,
                    valued,
                    values^,
                    cond,
                    cond_req,
                    cond_where,
                    [],
                    [],
                    [],
                    [],
                    swhere^,
                    ext^,
                    data.draw(integers(0, 3)) == 0 and ext_where_ok,
                )
            )

        self.draw_bindings(data)

        # `Variant` types over two or three distinct struct types, in half
        # the programs (all of them for the variant kinds)
        var variant_kind = self.variant_kind()
        if variant_kind or data.draw(booleans()):
            var concrete = List[Int]()
            for t in self.type_pool([], n_structs):
                if self.tkind[t] == STRUCT:
                    concrete.append(t)
            if len(concrete) >= 2:
                for _ in range(data.draw(integers(1, 2))):
                    var n = 3 if (
                        len(concrete) >= 3 and data.draw(integers(0, 2)) == 0
                    ) else 2
                    var alts = List[Int]()
                    var rest = concrete.copy()
                    for _ in range(n):
                        alts.append(rest.pop(pick(data, len(rest))))
                    _ = self.variant_index(alts^)

        # the program's own `__union` (2/3) or `__enum` types, one or two,
        # in half the programs (all of them for the sum kinds): two to four
        # cases, a union's with zero to two payloads of concrete types or
        # Optionals of them (the struct fields' Optional types, and half
        # the time, all for the Optional kinds, a new one over Int, Res or
        # a concrete struct; unless DECL_FUZZ_NO_UNION_OPTS=1)
        if self.sum_kind() or data.draw(booleans()):
            var payload = List[Int]()
            var opt_pts = List[Int]()
            for t in self.type_pool([], n_structs):
                var k = self.tkind[t]
                if k == INT or k == RES or k == STRUCT:
                    payload.append(t)
                    if not self.symbolic(t) and self.movable_ok(t):
                        opt_pts.append(t)
            if (
                self.union_opts_ok()
                and len(opt_pts) > 0
                and (self.opt_kind() or data.draw(booleans()))
            ):
                _ = self.opt_index(opt_pts[pick(data, len(opt_pts))])
            if self.union_opts_ok():
                for i in range(len(self.opts)):
                    payload.append(self.intern(OPT, OPT_BASE + i, -1))
            for k in range(data.draw(integers(1, 2))):
                # (the first an enum for enum_cmp)
                var is_enum = (
                    k == 0 and self.mutant == MU_ENUM_CMP
                ) or data.draw(integers(0, 2)) == 0
                _ = self.new_sum(data, payload, is_enum)

        # half the time (3/4 for the exception kinds), X2 carries a value
        # of a concrete Copyable struct, `val`
        if self.exceptions and data.draw(integers(0, 3)) < (
            3 if exc_kind else 2
        ):
            var carry = List[Int]()
            for st in range(n_structs):
                if (
                    not self.structs[st].generic
                    and not self.structs[st].valued
                    and self.structs[st].cap >= CAP_C
                ):
                    carry.append(self.intern(STRUCT, st, -1))
            if len(carry) > 0:
                self.carry_ty = carry[pick(data, len(carry))]
                self.n_err = N_ERR + 1

        # trait method signatures (they may mention any struct)
        for t in range(n_traits):
            var lo = 0 if (
                self.traits[t].has_k or self.traits[t].make >= 0
            ) else 1
            for _ in range(data.draw(integers(lo, 2))):
                var m = len(self.methods)
                var self_conv = (
                    CONV_MUT if data.draw(integers(0, 3))
                    >= mut_self_from else CONV_READ
                )
                if (
                    self_conv == CONV_READ
                    and data.draw(integers(0, 5)) < deinit_odds
                ):
                    self_conv = CONV_DEINIT
                var params = List[Int]()
                var convs = List[Int]()
                var mbound = -1
                var mvalue = -1
                var kwhere = List[Prop]()
                var ret = self.draw_signature(
                    data,
                    [t],
                    [],
                    self.p0_ty,
                    mut_often,
                    params,
                    convs,
                    mbound,
                    mvalue,
                    kwhere,
                )
                self.methods.append(
                    MethodDecl(
                        String("m", m),
                        t,
                        -1,
                        False,
                        self_conv,
                        params^,
                        convs^,
                        ret,
                        data.draw(integers(0, MAX_RANK)),
                        # (no default body for a `deinit self` method: a
                        # counted struct's has to call `_died()`)
                        data.draw(booleans()) and self_conv != CONV_DEINIT,
                        -1,
                        mbound,
                        mvalue,
                        [],
                        [],
                        self.draw_method_raise(data, self_conv, exc_kind),
                    )
                )
                self.traits[t].methods.append(m)

        # in a third of the programs (all with DECL_FUZZ_SIMD=1), an
        # extension of SIMD (so of Int) conforming to a trait that
        # qualifies, and its parents
        if data.draw(integers(0, 2)) == 0 or getenv("DECL_FUZZ_SIMD") != "":
            var cands = List[Int]()
            for t in range(len(self.traits)):
                if self.simd_ok(t):
                    cands.append(t)
            if len(cands) > 0:
                self.simd_traits = self.closure([cands[pick(data, len(cands))]])
                for x in self.simd_traits.copy():
                    for m in self.traits[x].methods.copy():
                        self.simd_c[m] = [
                            data.draw(integers(-3, 3)),
                            data.draw(integers(-3, 3)),
                        ]

        # struct own methods
        for s in range(n_structs):
            var bounds = [self.structs[s].bound] if self.structs[
                s
            ].generic else List[Int]()
            var own_ty = self.self_type(s)
            for _ in range(data.draw(integers(0, 2))):
                var m = len(self.methods)
                var self_conv = (
                    CONV_MUT if data.draw(integers(0, 3))
                    >= mut_self_from else CONV_READ
                )
                if (
                    self_conv == CONV_READ
                    and data.draw(integers(0, 5)) < deinit_odds
                ):
                    self_conv = CONV_DEINIT
                var params = List[Int]()
                var convs = List[Int]()
                var mbound = -1
                var mvalue = -1
                # a quarter of a valued struct's own methods (half for the
                # vwhere kinds) need `where Self.n + c >= k` (or `<=`); for
                # a V with a `where` of its own, the ones using `V[Self.n
                # + d]` (d != 0) need it for Self.n + d (V's bodies know it
                # for Self.n)
                var mwhere = List[Prop]()
                var extra = List[Int]()
                if self.structs[s].valued:
                    if data.draw(integers(0, 3)) < (2 if vwhere_kind else 1):
                        mwhere.append(self.draw_prop(data, s, -1))
                    if self.constrained(s):
                        for d in self.draw_dset(data, s, 0):
                            if d != 0:
                                mwhere += Self.shifted(
                                    self.structs[s].swhere, d
                                )
                    var keys = Self.keys_of(self.structs[s].swhere, 0)
                    keys += Self.keys_of(mwhere, 0)
                    extra = self.types_ok(self.value_family(s, 0), keys)
                var kwhere = List[Prop]()
                var ret = self.draw_signature(
                    data,
                    bounds,
                    extra,
                    own_ty,
                    mut_often,
                    params,
                    convs,
                    mbound,
                    mvalue,
                    kwhere,
                    s,
                )
                self.methods.append(
                    MethodDecl(
                        String("m", m),
                        -1,
                        s,
                        False,
                        self_conv,
                        params^,
                        convs^,
                        ret,
                        data.draw(integers(0, MAX_RANK)),
                        False,
                        -1,
                        mbound,
                        mvalue,
                        mwhere^,
                        kwhere^,
                        self.draw_method_raise(data, self_conv, exc_kind),
                    )
                )
                self.structs[s].own.append(m)
                # a third of a valued struct's own methods with a value
                # parameter k (2/3 for the vwhere kinds) relate it to
                # Self.n: `where k + c >= Self.n + d` (or `<=`), checked
                # where both are values
                if (
                    self.structs[s].valued
                    and mvalue >= 0
                    and data.draw(integers(0, 2)) < (2 if vwhere_kind else 1)
                ):
                    self.mrel[m] = [
                        data.draw(integers(-1, 1)),
                        Int(data.draw(booleans())),
                        data.draw(integers(-1, 1)),
                        data.draw(integers(0, 1)),
                    ]

        # `List` types over Int, Res or a concrete Copyable struct, one or
        # two, in half the programs (all for the list kinds), unless
        # DECL_FUZZ_NO_LISTS=1: the types of functions' parameters and
        # results and of locals, not of fields
        if getenv("DECL_FUZZ_NO_LISTS") == "" and (
            self.list_kind() or data.draw(booleans())
        ):
            var elems = List[Int]()
            for t in self.type_pool([], n_structs):
                var k = self.tkind[t]
                if (
                    (k == INT or k == RES or k == STRUCT)
                    and self.cap_of(t, []) >= CAP_C
                    and not self.symbolic(t)
                ):
                    elems.append(t)
            # (lists of lists too, unless DECL_FUZZ_NO_NESTED_LISTS=1: over
            # an earlier list type (a field's, or one drawn here), a quarter
            # of the time (half for the list kinds, which draw up to three)
            # there's one)
            var n_lists = data.draw(integers(1, 3 if self.list_kind() else 2))
            for _ in range(n_lists):
                if len(elems) > 0:
                    # (Int half the time: literals, `|` and `== e` then)
                    var et = self.int_ty if data.draw(booleans()) else elems[
                        pick(data, len(elems))
                    ]
                    if (
                        self.nested_lists_ok()
                        and len(self.lists) > 0
                        and data.draw(integers(0, 3))
                        < (2 if self.list_kind() else 1)
                    ):
                        var li = pick(data, len(self.lists))
                        et = self.intern(LIST, LIST_BASE + li, -1)
                    _ = self.list_index(et)
        # `Optional` types the same way, unless DECL_FUZZ_NO_OPTIONALS=1
        if getenv("DECL_FUZZ_NO_OPTIONALS") == "" and (
            self.opt_kind() or data.draw(booleans())
        ):
            # (payloads only Movable too, unless DECL_FUZZ_NO_OPT_MOVABLE=1;
            # the program's own unions and enums, unless
            # DECL_FUZZ_NO_OPT_SUMS=1)
            var pts = List[Int]()
            var enums = List[Int]()
            for t in self.type_pool([], n_structs):
                var k = self.tkind[t]
                if k == SUM and getenv("DECL_FUZZ_NO_OPT_SUMS") != "":
                    continue
                if (
                    (k == INT or k == RES or k == STRUCT or k == SUM)
                    and not self.symbolic(t)
                    and self.movable_ok(t)
                ):
                    pts.append(t)
                    if k == SUM and self.sum_enum[self.tid[t]]:
                        enums.append(t)
            # (for the Optional kinds, payloads that aren't
            # ImplicitlyCopyable: an implicit conversion needs an owned one)
            if self.opt_kind():
                var nic = List[Int]()
                for t in pts:
                    if self.cap_of(t, []) < CAP_IC:
                        nic.append(t)
                pts = nic^
            for _ in range(data.draw(integers(1, 2))):
                if len(pts) > 0:
                    var pt = pts[pick(data, len(pts))]
                    if not self.opt_kind():
                        # (Int a third of the time, an enum a sixth: the
                        # Equatable payloads, for `==`)
                        var r = data.draw(integers(0, 5))
                        if r < 2:
                            pt = self.int_ty
                        elif r == 2 and len(enums) > 0:
                            pt = enums[pick(data, len(enums))]
                    _ = self.opt_index(pt)
        # free and generic functions; parameter i < #bounds has type PARAM
        # i, or V[PARAM i] for a value parameter (bound -1), so that Mojo
        # infers each one from the arguments
        var valued_structs = List[Int]()
        for s in range(n_structs):
            if self.structs[s].valued:
                valued_structs.append(s)
        # (for the overload kinds, the first one has no parameters of its
        # own, to be overloaded)
        var ovl_kind = self.mutant == MU_AMBIG or self.near == NR_OVERLOAD
        for f in range(
            data.draw(
                integers(
                    2 if vwhere_kind or teq_kind else (1 if ovl_kind else 0),
                    3,
                )
            )
        ):
            var plain_fn = ovl_kind and f == 0 and not teq_kind
            var bounds = List[Int]()
            for _ in range(
                data.draw(integers(1 if teq_kind else 0, 0 if plain_fn else 2))
            ):
                bounds.append(pick(data, n_traits))
            # a value parameter for half of them (3/4 for the value kinds)
            var vi = -1
            var vs = -1
            if (
                len(valued_structs) > 0
                and not plain_fn
                and data.draw(integers(0, 3)) < (3 if value_kind else 2)
            ):
                vs = valued_structs[pick(data, len(valued_structs))]
                if len(bounds) == 2:
                    vi = pick(data, 2)
                    bounds[vi] = -1
                else:
                    vi = pick(data, len(bounds) + 1)
                    bounds.insert(vi, -1)
            var pool = self.type_pool(bounds, n_structs)
            var own_ty = -1
            # (over a V with a `where` of its own, `V[n + d]` for the
            # offsets in dset, whose `where` it gets, shifted)
            var dset: List[Int] = [0, 1, -1]
            var fam = List[Int]()
            if vi >= 0:
                if self.constrained(vs):
                    dset = self.draw_dset(data, vs, 0)
                fam = self.types_ok(
                    self.value_family(vs, vi),
                    Self.keys_of(self.dset_props(vs, dset), vi),
                )
                pool += fam.copy()
                own_ty = self.intern(STRUCT, vs, self.intern(PARAM, vi, -1))
            elif len(bounds) > 0:
                own_ty = self.p0_ty
            var params = List[Int]()
            var convs = List[Int]()
            for i in range(len(bounds)):
                if i == vi:
                    params.append(own_ty)
                else:
                    params.append(self.intern(PARAM, i, -1))
                convs.append(draw_conv(data, mut_often))
            # a quarter of the value parameters (half for the infer mutant)
            # can't be inferred: their parameter is `V[n + 1]` or `V[n -
            # 1]`, and calls write the value
            if vi >= 0 and data.draw(integers(0, 3)) < (
                2 if self.mutant == MU_INFER else 1
            ):
                var d = 1 if data.draw(booleans()) else -1
                params[vi] = self.intern(
                    STRUCT, vs, self.offset(self.intern(PARAM, vi, -1), d)
                )
                if not has(dset, d):
                    dset.append(d)
                    fam.append(params[vi])
                    pool.append(params[vi])
            # NR_SWHERE: a parameter `V[n + d]` (d != 0), V with a `where`
            # of its own
            if vi >= 0 and self.constrained(vs) and self.wants_near(NR_SWHERE):
                var ds = List[Int]()
                for d in dset:
                    if d != 0:
                        ds.append(d)
                if len(ds) > 0:
                    var d = ds[pick(data, len(ds))]
                    params.append(
                        self.intern(
                            STRUCT,
                            vs,
                            self.offset(self.intern(PARAM, vi, -1), d),
                        )
                    )
                    convs.append(CONV_READ)
                    self.sw_near_fn = f
                    self.near_made = True
            for _ in range(data.draw(integers(0, 2))):
                params.append(self.draw_sig_type(data, pool, own_ty))
                convs.append(draw_conv(data, mut_often))
            # a quarter of the non-generic functions (half for the list
            # kinds) take a Span over a list type's elements, `p: Span[E,
            # _]`, a third of them mutable (half for the list kinds),
            # `Span[mut=True, E, _]` (unless
            # DECL_FUZZ_NO_SPANS=1): written without a convention, a read
            # parameter in the body (span_param), but CONV_MUT for its
            # callers (a mutable list place, taken as for a `mut` argument,
            # take_place, and written back after the call)
            # (a generic function an eighth as often: a call statement can
            # pick a non-generic one, span_calls, whose result type is
            # known)
            # (for span_inval and slice_live, every non-generic one, not
            # an `ImmSpan`: their calls need one over a given list's
            # elements)
            var force = self.wants(MU_SPAN_INVAL) or self.wants_near(
                NR_SLICE_LIVE
            )
            if (
                self.spans_ok()
                and len(self.lists) > 0
                and data.draw(integers(0, 7))
                < (
                    8 if force else (2 if self.list_kind() else 1)
                    * (1 if len(bounds) > 0 else 2)
                )
            ):
                var lt = self.intern(
                    LIST, LIST_BASE + pick(data, len(self.lists)), -1
                )
                # (half of them for the list kinds; the others `ImmSpan[E,
                # _]` or `Span[E, _]`, half each)
                var mutable = data.draw(integers(0, 5)) < (
                    3 if self.list_kind() else 2
                )
                params.append(
                    self.span_of(
                        lt,
                        mutable,
                        not mutable and not force and data.draw(booleans()),
                    )
                )
                convs.append(CONV_MUT if mutable else CONV_READ)
            # (rising for the vwhere kinds: a function's `where` is drawn for
            # calling the earlier ones)
            var rank = min(f + 1, MAX_RANK) if (
                vwhere_kind or teq_kind
            ) else data.draw(integers(0, MAX_RANK))
            # a sixth (half for the infer mutant) take one more type
            # parameter, W, that no parameter mentions, so calls write it:
            # its bound has a make the body can build W values with
            var wparam = -1
            if (
                len(bounds) < 3
                and not plain_fn
                and data.draw(integers(0, 5))
                < (3 if self.mutant == MU_INFER else 1)
            ):
                var ws = List[Int]()
                for u in range(n_traits):
                    for x in self.closure([u]):
                        var mk = self.traits[x].make
                        if mk >= 0 and self.methods[mk].rank < rank:
                            ws.append(u)
                            break
                if len(ws) > 0:
                    wparam = len(bounds)
                    bounds.append(ws[pick(data, len(ws))])
                    pool = self.type_pool(bounds, n_structs)
                    pool += fam.copy()
            # half raise (3/4 for the exception kinds): `raises` (Error) or
            # `raises Xk`
            var raise_ty = -1
            if self.exceptions and data.draw(integers(0, 3)) < (
                3 if exc_kind else 2
            ):
                raise_ty = -2 if data.draw(integers(0, 2)) == 0 else pick(
                    data, self.n_err
                )
            # a quarter of the type parameters also need `where
            # conforms_to(T, TrN)` (half for the where kinds)
            var wheres = List[Int]()
            for i in range(len(bounds)):
                var w = -1
                if bounds[i] >= 0 and data.draw(integers(0, 3)) < (
                    2 if where_kind else 1
                ):
                    # (a trait the bound doesn't imply)
                    var ws = List[Int]()
                    for u in range(n_traits):
                        if not self.refines(bounds[i], u):
                            ws.append(u)
                    if len(ws) > 0:
                        w = ws[pick(data, len(ws))]
                wheres.append(w)
            # a quarter of the type parameters whose bound has associated
            # types (half for the teq kinds) also need `where T.E<x> == A`:
            # A the binding of a concrete type that conforms, or half the
            # time one another function needs (so that it can call that
            # one with T)
            var teq_x = List[Int]()
            var teq_a = List[Int]()
            var teq_form = List[Int]()
            for i in range(len(bounds)):
                var x = -1
                var a = -1
                var form = pick(data, 2)
                if bounds[i] >= 0 and data.draw(integers(0, 3)) < (
                    4 if teq_kind else 1
                ):
                    var cx = List[Int]()
                    var ca = List[Int]()
                    var closure = self.closure([bounds[i]])
                    var cf = List[Int]()
                    for g in range(len(self.fns)):
                        for j in range(len(self.fns[g].teq_x)):
                            var gx = self.fns[g].teq_x[j]
                            if gx >= 0 and has(closure, gx):
                                cx.append(gx)
                                ca.append(self.fns[g].teq_a[j])
                                cf.append(self.fns[g].teq_form[j])
                    # (the teq near miss: copied, written the other way
                    # round)
                    var near = self.near == NR_TEQ and len(cx) > 0
                    if near:
                        var c = pick(data, len(cx))
                        x = cx[c]
                        a = ca[c]
                        form = 1 - cf[c]
                        cx = []
                    elif len(cx) == 0 or data.draw(booleans()):
                        cx = []
                        ca = []
                        for t in self.type_pool([], n_structs):
                            if not self.conforms(t, bounds[i], []) or (
                                wheres[i] >= 0
                                and not self.conforms(t, wheres[i], [])
                            ):
                                continue
                            for y in closure:
                                if self.traits[y].assoc < 0:
                                    continue
                                var b = self.assoc(y, t)
                                if self.tkind[b] != ASSOC and not self.symbolic(
                                    b
                                ):
                                    cx.append(y)
                                    ca.append(b)
                    if len(cx) > 0:
                        var c = pick(data, len(cx))
                        x = cx[c]
                        a = ca[c]
                teq_x.append(x)
                teq_a.append(a)
                teq_form.append(form)
            # half of the value parameters need `where n + c >= k` (or
            # `<=`; 3/4 for the vwhere kinds), with perhaps a `comptime
            # assert` it implies in the body
            var vwhere = List[Prop]()
            var asserts = List[Prop]()
            if vi >= 0 and data.draw(integers(0, 3)) < (
                3 if vwhere_kind else 2
            ):
                for _ in range(data.draw(integers(1, 2))):
                    vwhere.append(self.draw_prop(data, vs, f))
                var reqs = self.reqs_on(vs, f)
                if self.near == NR_VWHERE and len(reqs) > 0:
                    # (the near miss: a `where` stronger than what
                    # another function needs, and an assert of that)
                    var r = reqs[pick(data, len(reqs))].copy()
                    r.form = data.draw(integers(0, 3))
                    var w = r.copy()
                    var bound = r.k - r.c
                    bound += data.draw(integers(1, 2)) * (1 if r.ge else -1)
                    w.c = data.draw(integers(-1, 1))
                    w.k = bound + w.c
                    w.form = data.draw(integers(0, 3))
                    vwhere[0] = w^
                    asserts.append(r^)
                elif data.draw(integers(0, 2)) < (2 if vwhere_kind else 1):
                    asserts.append(self.draw_assert(data, vwhere, vs, f))
            if vi >= 0 and self.constrained(vs):
                vwhere += self.dset_props(vs, dset)
            # a third of them (2/3 for the cond kinds) take a value of a
            # conditional type
            if vi >= 0 and data.draw(integers(0, 2)) < (2 if cond_kind else 1):
                params.append(
                    self.draw_cond(data, vs, vi, f, vwhere, asserts, n_structs)
                )
                convs.append(draw_conv(data, mut_often))
            # a third of the functions (2/3 for the kwarg kinds) give the
            # last of their other parameters defaults (not `mut` ones, nor
            # ones of types with parameters), a third of those keyword-only
            var defaults = List[Int](length=len(params), fill=-1)
            var kwonly = -1
            var kwarg_kind = self.mutant == MU_KWARG or self.near == NR_KWARG
            if data.draw(integers(0, 2)) < (2 if kwarg_kind else 1):
                var j = len(params) - 1
                var want = data.draw(integers(1, 3))
                while j >= len(bounds) and want > 0:
                    if (
                        convs[j] == CONV_MUT
                        or self.symbolic(params[j])
                        or self.tkind[params[j]] == SPAN
                    ):
                        break
                    var e = self.default_expr(data, params[j], 0)
                    if e < 0:
                        break
                    defaults[j] = e
                    want -= 1
                    j -= 1
                if j < len(params) - 1 and data.draw(integers(0, 2)) == 0:
                    kwonly = j + 1
            # a quarter of them (half for the kwarg kinds) make their
            # first required parameters positional-only (before any
            # keyword-only one)
            var posonly = 0
            var first_dflt = len(params)
            for j in range(len(params)):
                if defaults[j] >= 0:
                    first_dflt = j
                    break
            var po_max = first_dflt if kwonly < 0 else min(
                first_dflt, kwonly - 1
            )
            if po_max >= 1 and data.draw(integers(0, 3)) < (
                2 if kwarg_kind else 1
            ):
                posonly = data.draw(integers(1, po_max))
            var ret = self.draw_sig_type(data, pool, own_ty)
            # half of them (3/4 for cond_ret) return a value of a
            # conditional type
            if vi >= 0 and data.draw(integers(0, 3)) < (
                3 if self.mutant == MU_COND_RET else 2
            ):
                ret = self.draw_cond(
                    data, vs, vi, f, vwhere, asserts, n_structs
                )
            self.fns.append(
                FnDecl(
                    String("g", f),
                    bounds^,
                    params^,
                    convs^,
                    ret,
                    rank,
                    -1,
                    wheres^,
                    raise_ty,
                    vwhere^,
                    asserts^,
                    wparam,
                    teq_x^,
                    teq_a^,
                    teq_form^,
                    defaults^,
                    kwonly,
                    -1,
                    posonly,
                )
            )
        self.draw_conversions(data, n_structs)
        self.draw_overloads(data, n_structs, mut_often)
        # the holder, in 2/3 of the programs
        self.holder = (
            data.draw(integers(0, 2)) > 0
            or self.mutant == MU_HOLD_SET
            or self.near == NR_HOLD_SET
        )
        # functions returning a union origin, in 2/3 of the programs (all
        # for the ref_union kinds)
        if (
            self.mutant == MU_REF_UNION
            or self.near == NR_REF_UNION
            or data.draw(integers(0, 2)) > 0
        ):
            for _ in range(data.draw(integers(1, 2))):
                self.union_k.append(data.draw(integers(-2, 5)))
                self.union_form.append(pick(data, 2))
        # variadic pack functions, in 3/4 of the programs (all for
        # pack_bound)
        if self.mutant == MU_PACK_BOUND or data.draw(integers(0, 3)) > 0:
            for _ in range(data.draw(integers(1, 2))):
                self.draw_pack(data)

    def conv_kind(self) -> Bool:
        """Whether the mutant or near miss is about conversions."""
        return (
            self.mutant == MU_CONV
            or self.mutant == MU_AMBIG
            or self.near == NR_CONV
            or self.near == NR_OVERLOAD
        )

    def draw_conversions(
        mut self, mut data: ConjectureData, n_structs: Int
    ) raises:
        """`@implicit` constructors between struct types without
        parameters, B from A, in 2/3 of the programs (all for the
        conversion kinds): one to four, half of them from a type that already
        converts to another (so that candidates can tie) or from one that
        another converts to (chains). Not when B's only field is an A (the
        field-wise constructor would have the same signature)."""
        var kind = self.conv_kind()
        if not kind and data.draw(integers(0, 2)) == 0:
            return
        var plain = List[Int]()
        for t in self.type_pool([], n_structs):
            if self.plain_struct(t):
                plain.append(t)
        if len(plain) < 2:
            return
        for _ in range(data.draw(integers(2 if kind else 1, 4))):
            var a = plain[pick(data, len(plain))]
            var b = plain[pick(data, len(plain))]
            # (a quarter of them from Int)
            if data.draw(integers(0, 3)) == 0:
                a = self.int_ty
            var edges = List[Int]()
            for g in range(len(self.fns)):
                if self.fns[g].conv >= 0:
                    edges.append(g)
            if len(edges) > 0 and data.draw(booleans()):
                var g = edges[pick(data, len(edges))]
                if data.draw(booleans()):
                    a = self.fns[g].params[0]
                else:
                    a = self.fns[g].ret
            ref fields = self.structs[self.tid[b]].fields
            if (
                a == b
                or self.conv_fn(a, b) >= 0
                or (len(fields) == 1 and fields[0] == a)
            ):
                continue
            # a third of those from a struct take it `var` (a place
            # converted then needs `.copy()` or `^`), and a quarter raise
            # (the converting call raises)
            var cv = CONV_READ
            if a != self.int_ty and data.draw(integers(0, 2)) == 0:
                cv = CONV_VAR
            var raise_ty = -1
            if self.exceptions and data.draw(integers(0, 3)) == 0:
                raise_ty = -2 if data.draw(booleans()) else pick(
                    data, self.n_err
                )
            self.fns.append(
                FnDecl(
                    self.structs[self.tid[b]].name,
                    [],
                    [a],
                    [cv],
                    b,
                    data.draw(integers(0, MAX_RANK - 1)),
                    -1,
                    [],
                    raise_ty,
                    [],
                    [],
                    -1,
                    [],
                    [],
                    [],
                    [-1],
                    -1,
                    self.tid[b],
                    0,
                )
            )

    def related(self, p: Int, pool: List[Int]) -> List[Int]:
        """Types in pool that an overload's parameter could have instead of
        p for calls to tie, or to have another viable candidate: one that
        p converts to or from, one that a type converts to as well as to
        p, or a Variant (which anything converts to)."""
        var out = List[Int]()
        for t in pool:
            if t == p:
                continue
            var rel = (
                self.conv_fn(t, p) >= 0
                or self.conv_fn(p, t) >= 0
                or self.tkind[t] == VARIANT
            )
            for f in range(len(self.fns)):
                if (
                    self.fns[f].conv >= 0
                    and self.fns[f].ret == p
                    and self.conv_fn(self.fns[f].params[0], t) >= 0
                ):
                    rel = True
            if rel:
                out.append(t)
        return out^

    def draw_overloads(
        mut self, mut data: ConjectureData, n_structs: Int, mut_often: Bool
    ) raises:
        """In 2/3 of the programs (all for the ambiguous kind and the
        overload near miss), one or two functions with the name of one
        without parameters of its own (`def g0(p0: S1) -> Int` and `def
        g0(p0: S2, p1: Int) -> S1`), with other parameter types; none of
        them has defaults (the first one's are dropped). For those kinds,
        mostly the first one's types with one related (`related`)."""
        var kind = self.mutant == MU_AMBIG or self.near == NR_OVERLOAD
        if not kind and data.draw(integers(0, 2)) == 0:
            return
        var bases = List[Int]()
        for f in range(len(self.fns)):
            # (not one with a Span parameter: a list converts to it, and
            # resolution among overloads would have to know)
            if (
                len(self.fns[f].bounds) == 0
                and self.fns[f].conv < 0
                and not self.has_span(f)
            ):
                bases.append(f)
        if len(bases) == 0:
            return
        var f = bases[pick(data, len(bases))]
        var n = len(self.fns[f].params)
        self.fns[f].defaults = List[Int](length=n, fill=-1)
        self.fns[f].kwonly = -1
        var pool = self.type_pool([], n_structs)
        for _ in range(data.draw(integers(1, 2))):
            var params = List[Int]()
            var convs = List[Int]()
            if kind and n > 0 and data.draw(integers(0, 3)) > 0:
                params = self.fns[f].params.copy()
                var j = pick(data, n)
                var rel = self.related(params[j], pool)
                if len(rel) > 0:
                    params[j] = rel[pick(data, len(rel))]
                for _ in range(n):
                    convs.append(draw_conv(data, mut_often))
            else:
                for _ in range(data.draw(integers(0, 3))):
                    params.append(self.draw_sig_type(data, pool, -1))
                    convs.append(draw_conv(data, mut_often))
            # a third of the time, an overload with f's types that differs
            # in one parameter's convention (not an ImplicitlyCopyable or
            # Variant one's): read <-> `var`
            # or `var` <-> `mut` (a place picks read or `mut`, a value
            # `var`), raising as f does (where no other one has f's types)
            var conv_only = False
            if n > 0 and data.draw(integers(0, 2)) == 0:
                var same = False
                for g in self.overloads(f):
                    if g != f and self.fns[g].params == self.fns[f].params:
                        same = True
                var js = List[Int]()
                for j in range(n):
                    var t = self.fns[f].params[j]
                    # (not an Int or another ImplicitlyCopyable type, nor
                    # a Variant: Mojo finds a value of one ambiguous)
                    if (
                        not self.symbolic(t)
                        and self.tkind[t] != VARIANT
                        and self.cap_of_any(t) < CAP_IC
                    ):
                        js.append(j)
                if not same and len(js) > 0:
                    params = self.fns[f].params.copy()
                    convs = self.fns[f].convs.copy()
                    var j = js[pick(data, len(js))]
                    if convs[j] == CONV_READ or convs[j] == CONV_MUT:
                        convs[j] = CONV_VAR
                    else:
                        convs[j] = CONV_READ if data.draw(
                            booleans()
                        ) else CONV_MUT
                    conv_only = True
            var dup = False
            for g in self.overloads(f):
                if self.fns[g].params == params and not conv_only:
                    dup = True
            if dup:
                continue
            var raise_ty = self.fns[f].raise_ty if data.draw(booleans()) else -1
            if conv_only:
                raise_ty = self.fns[f].raise_ty
            var m = len(params)
            var name = self.fns[f].name
            var ret = self.draw_sig_type(data, pool, -1)
            # (a raising one with f's types and another return type makes
            # a value's call ambiguous, mojo-bugs/unfiled/raises-conv-overload:
            # f's, unless DECL_FUZZ_NO_RAISES_OVERLOAD_WORKAROUND=1)
            if (
                conv_only
                and raise_ty != -1
                and getenv("DECL_FUZZ_NO_RAISES_OVERLOAD_WORKAROUND") == ""
            ):
                ret = self.fns[f].ret
            self.fns.append(
                FnDecl(
                    name^,
                    [],
                    params^,
                    convs^,
                    ret,
                    data.draw(integers(0, MAX_RANK)),
                    -1,
                    [],
                    raise_ty,
                    [],
                    [],
                    -1,
                    [],
                    [],
                    [],
                    List[Int](length=m, fill=-1),
                    -1,
                    -1,
                    0,
                )
            )

    def int_method(self, m: Int, is_mut: Bool = False) -> Bool:
        """Whether trait method m can combine a pack's elements: called on
        a read receiver (or a `mut` one, for a `mut` pack), with parameters
        of concrete types (not `mut`), returning Int, raising nothing."""
        ref md = self.methods[m]
        if (
            md.trait_id < 0
            or md.is_static
            or not (
                md.self_conv == CONV_READ
                or (is_mut and md.self_conv == CONV_MUT)
            )
            or md.ret != self.int_ty
            or md.raise_ty != -1
            or self.is_generic_method(m)
        ):
            return False
        for i in range(len(md.params)):
            if self.mentions_param(md.params[i]) or md.convs[i] == CONV_MUT:
                return False
        return True

    def draw_pack(mut self, mut data: ConjectureData) raises:
        """A variadic pack function (PackDecl): half the time, when there's
        one to call, one forwarding its pack to it, with a bound refining
        that one's; else one combining an Int method of its bound."""
        var n_traits = len(self.traits)
        # (a third of them `mut`, 3/4 for the pack_mut kinds)
        var mut_kind = self.mutant == MU_PACK_MUT or self.near == NR_PACK_MUT
        var is_mut = data.draw(integers(0, 3)) < (3 if mut_kind else 1)
        # (a read one can't forward to a `mut` one)
        var callees = List[Int]()
        for j in range(len(self.packs)):
            if is_mut or not self.packs[j].is_mut:
                callees.append(j)
        if len(callees) > 0 and data.draw(booleans()):
            var callee = callees[pick(data, len(callees))]
            var cb = self.packs[callee].bound
            var rank = self.packs[callee].rank + 1
            if rank > MAX_RANK:
                return
            var us = List[Int]()
            for u in range(n_traits):
                if self.refines(u, cb):
                    us.append(u)
            var bound = us[pick(data, len(us))]
            var fit = List[Int]()
            for t in self.type_pool([], len(self.structs)):
                if self.conforms(t, cb, []):
                    fit.append(t)
            var items = List[Int]()
            var item_tys = List[Int]()
            var n = data.draw(integers(1, 3))
            if self.packs[callee].is_mut:
                n = 1  # (`*args` once, below)
            var forwards = False
            for i in range(n):
                if (
                    len(fit) == 0
                    or (i == n - 1 and not forwards)
                    or data.draw(booleans())
                ):
                    items.append(-1)
                    item_tys.append(-1)
                    forwards = True
                else:
                    items.append(-2)  # (drawn with the bodies)
                    item_tys.append(fit[pick(data, len(fit))])
            self.packs.append(
                PackDecl(bound, -1, [], callee, items^, item_tys^, rank, is_mut)
            )
            return
        var cands = List[Int]()
        for t in range(n_traits):
            for x in self.closure([t]):
                for m in self.traits[x].methods:
                    if (
                        self.int_method(m, is_mut)
                        and self.methods[m].rank < MAX_RANK
                    ):
                        cands.append(t * 1024 + m)
        if len(cands) == 0:
            # (counting the elements, `t * 7 + 1` each)
            var bound = pick(data, n_traits)
            var rank = data.draw(integers(1, MAX_RANK))
            self.packs.append(PackDecl(bound, -1, [], -1, [], [], rank, is_mut))
            return
        var c = cands[pick(data, len(cands))]
        var m = c % 1024
        var rank = data.draw(integers(self.methods[m].rank + 1, MAX_RANK))
        self.packs.append(PackDecl(c // 1024, m, [], -1, [], [], rank, is_mut))

    def pack_eval(
        mut self, j: Int, mut vals: List[Int], tys: List[Int]
    ) raises -> Int:
        """The result of pack function j on these values (of these types,
        resolved); for a `mut` pack, vals become what it left in them."""
        self.stats[STAT_PACK] += 1
        var pd = self.packs[j].copy()
        if pd.is_mut:
            self.stats[STAT_MUT_PACK] += 1
        if pd.callee < 0:
            var t = 0
            for i in range(len(vals)):
                if pd.method < 0:
                    t = t * 7 + 1
                    continue
                var frame: List[Int] = [vals[i]]
                for x in pd.margs:
                    var empty = List[Int]()
                    frame.append(self.eval(x, empty, []))
                # (the method's frame has its own payload names, as in
                # `call`: the caller's would turn the method's slots into
                # places of the caller's variables, such as a `match`'s
                # `ref` name when a guard calls the pack)
                var outer_aliases = self.aliases.copy()
                var outer_loop_aliases = self.loop_aliases.copy()
                self.aliases = []
                self.loop_aliases = []
                var r: Int
                try:
                    r = self.call_method(pd.method, tys[i], frame)
                except err:
                    self.aliases = outer_aliases.copy()
                    self.loop_aliases = outer_loop_aliases.copy()
                    raise err^
                self.aliases = outer_aliases^
                self.loop_aliases = outer_loop_aliases^
                vals[i] = frame[0]  # (a `mut self` method's receiver)
                t = t * 7 + self.vint[r]
            return self.new_int(t)
        if self.packs[pd.callee].is_mut:
            # (`*args` alone)
            return self.pack_eval(pd.callee, vals, tys)
        var vs = List[Int]()
        var ts = List[Int]()
        for i in range(len(pd.items)):
            if pd.items[i] == -1:
                vs += vals.copy()
                ts += tys.copy()
            else:
                var empty = List[Int]()
                vs.append(self.eval(pd.items[i], empty, []))
                ts.append(self.exprs[pd.items[i]].ty)
        return self.pack_eval(pd.callee, vs, ts)

    # ---- mutants (stage 3)

    def wants(self, kind: Int) -> Bool:
        """Whether a mutation of this kind is still to be made."""
        return self.mutant == kind and not self.mutated

    def chance(mut self, mut data: ConjectureData, kind: Int) raises -> Bool:
        """Whether to make the mutation here. Call it only where the
        mutation is possible, so that every chance is a real one; the
        shrinker moves the mutation to the first chance."""
        if not self.wants(kind):
            return False
        self.chances += 1
        return data.draw(integers(0, MU_ODDS - 1)) == 0

    def in_branch(self, ctx: Ctx) -> Bool:
        """Whether ctx is inside a ternary branch, where use_moved and
        implicit_copy mutants aren't made: Mojo drops the dead branch of
        a ternary with a constant condition before it checks uses of moved
        values (and implicit copies of a type parameter's values,
        modular/modular#7770), so the mutant could be accepted.
        DECL_FUZZ_NO_DEAD_BRANCH_WORKAROUND=1
        makes them there too."""
        return (
            ctx.no_move > 0
            and getenv("DECL_FUZZ_NO_DEAD_BRANCH_WORKAROUND") == ""
        )

    def in_const_if(self, ctx: Ctx) -> Bool:
        """Whether ctx is inside a branch of an `if` whose condition is a
        constant (literals and associated constants), where use_moved and
        loop_move mutants aren't made: Mojo drops the dead branch before
        it checks uses of moved values, as for a ternary."""
        return ctx.const_if > 0

    def is_const(self, e: Int) -> Bool:
        """Whether e is built from literals and associated constants only
        (Mojo folds it), conservatively."""
        var k = self.exprs[e].kind
        if k == E_LIT or k == E_K or k == E_VALN:
            return True
        if k != E_BIN and k != E_TERN and k != E_OPT and k != E_SUM:
            return False
        for kid in self.exprs[e].kids:
            if not self.is_const(kid):
                return False
        return True

    def const_cmp(self, x: Int, y: Int) -> Bool:
        """Whether Mojo folds the comparison `x op y`: of constant Ints,
        not of enum values (`N0.e1 == N0.e0` isn't folded: a move in its
        `if`'s branch counts)."""
        return (
            self.is_const(x)
            and self.is_const(y)
            and self.tkind[self.exprs[x].ty] != SUM
        )

    def copy_self_branches(mut self, e: Int, v: Int) -> Int:
        """The ternary e (perhaps nested) with each branch that is the
        variable v itself copied; e itself if there is none."""
        if self.exprs[e].kind != E_TERN:
            return e
        var kids = self.exprs[e].kids.copy()
        var changed = False
        for b in range(2, 4):
            var k = kids[b]
            var nk: Int
            if (
                self.exprs[k].kind == E_VAR
                and self.exprs[k].a == v
                and MARK not in self.exprs[k].text
            ):
                var ty = self.exprs[k].ty
                var text = String(self.exprs[k].text, ".copy()")
                nk = self.add(E_COPY, 0, ty, [k], [], text^)
            else:
                nk = self.copy_self_branches(k, v)
            if nk != k:
                kids[b] = nk
                changed = True
        if not changed:
            return e
        var ops = materialize[CMP_OPS]()
        var cond: String
        if self.exprs[e].a == OP_ISA:
            cond = self.exprs[kids[0]].text
        else:
            cond = String(
                self.exprs[kids[0]].text,
                " ",
                ops[self.exprs[e].a],
                " ",
                self.exprs[kids[1]].text,
            )
        var text = String(
            "(",
            self.exprs[kids[2]].text,
            " if ",
            cond,
            " else ",
            self.exprs[kids[3]].text,
            ")",
        )
        return self.add(
            E_TERN, self.exprs[e].a, self.exprs[e].ty, kids^, [], text^
        )

    def where_workaround(self) -> Bool:
        """In a body with a `where`, Mojo gives T a refined type `T(TrN)`
        that it doesn't always identify with T (modular/modular#7811): an
        implicit copy of a T place into a struct's constructor, or a T
        place passed to a call with explicit type arguments, is
        rejected ("cannot implicitly convert 'T(Tr1)' value to
        'T(Tr1)'"), and since nightly 2026112505 so are ternaries whose
        branches involve T ("ambiguous merge", or "'Tr0' value has no
        attribute 'make1'" for a static method of the condition's trait,
        even in an Int ternary). The workaround copies such places with
        `.copy()` and draws no ternaries there, also in a dead branch
        whose facts are hidden (where_hidden): the places still have the
        refined type there."""
        return (len(self.facts) > 0 or self.where_hidden > 0) and getenv(
            "DECL_FUZZ_NO_WHERE_WORKAROUND"
        ) == ""

    def where_copies(mut self, kids: List[Int]) -> List[Int]:
        """A constructor's arguments, with `.copy()` on variables and
        fields (of temporaries too) whose types mention a type parameter
        (where_workaround)."""
        if not self.where_workaround():
            return kids.copy()
        var out = List[Int]()
        for k in kids:
            var ty = self.exprs[k].ty
            var ek = self.exprs[k].kind
            if (
                (ek == E_VAR or ek == E_FIELD)
                and self.mentions_param(ty)
                and self.cap_of_any(ty) >= CAP_C
                and MARK not in self.exprs[k].text  # (a mutant's)
            ):
                var text = String(self.exprs[k].text, ".copy()")
                out.append(self.add(E_COPY, 0, ty, [k], [], text^))
            else:
                out.append(k)
        return out^

    def temp_field(self, e: Int) -> Bool:
        """Whether e is a field of a temporary (`Q(...).y`, `(a if c else
        b).f1_ref()`), or a ternary with one."""
        ref x = self.exprs[e]
        if x.kind == E_FIELD:
            return not self.is_place(x.kids[0])
        if x.kind == E_TERN:
            return self.temp_field(x.kids[2]) or self.temp_field(x.kids[3])
        return False

    def temp_accessor(self, e: Int) -> Bool:
        """Whether e is a reference into a temporary through an accessor
        (`Q(...).f1_ref()`, perhaps followed by fields)."""
        ref x = self.exprs[e]
        if x.kind != E_FIELD:
            return False
        if len(x.tys) > 0 and not self.is_place(x.kids[0]):
            return True
        return self.temp_accessor(x.kids[0])

    def is_place(self, e: Int) -> Bool:
        """Whether e is a place: a variable, a field of a place, or a
        ternary of places."""
        ref x = self.exprs[e]
        if x.kind == E_VAR:
            return True
        if x.kind == E_FIELD or x.kind == E_INDEX:
            return self.is_place(x.kids[0])
        if x.kind == E_TERN:
            return self.is_place(x.kids[2]) and self.is_place(x.kids[3])
        return False

    def mark(mut self, e: Int) -> Int:
        """Marks e as the mutation: the line holding it gets `# MUTANT`."""
        self.exprs[e].text = String(MARK, self.exprs[e].text)
        self.mutated = True
        return e

    def mutation_state(self) -> Int:
        """For backtracking: a mutation (or near miss) in a discarded
        attempt is undone."""
        return (
            Int(self.mutated)
            + 2 * Int(self.near_made)
            + 4 * (self.loop_mark + 1)
            + 64 * (self.keep_dead + 1)
        )

    def restore_mutation(mut self, state: Int):
        self.mutated = state % 2 == 1
        self.near_made = (state // 2) % 2 == 1
        self.loop_mark = (state // 4) % 16 - 1
        self.keep_dead = state // 64 - 1

    def wants_near(self, kind: Int) -> Bool:
        """Whether a near miss of this kind is still to be made."""
        return self.near == kind and not self.near_made

    def near_chance(
        mut self, mut data: ConjectureData, kind: Int
    ) raises -> Bool:
        """Whether to make the near miss here (as `chance`)."""
        if not self.wants_near(kind):
            return False
        self.chances += 1
        return data.draw(integers(0, MU_ODDS - 1)) == 0

    def mark_near(mut self, e: Int) -> Int:
        """Marks e as the near miss: its line gets `# NEAR`."""
        self.exprs[e].text = String(MARK_NEAR, self.exprs[e].text)
        self.near_made = True
        return e

    def uses_var(self, e: Int, v: Int) -> Bool:
        """Whether e mentions variable v."""
        ref x = self.exprs[e]
        if (x.kind == E_VAR or x.kind == E_MOVE) and x.a == v:
            return True
        for t in x.tys:
            if t == -(1000 + v):  # (a union_wrap decoy)
                return True
        for k in x.kids:
            if self.uses_var(k, v):
                return True
        return False

    def borrows_var(self, e: Int, v: Int) -> Bool:
        """Whether e is a place rooted at v (passed read, it would borrow
        v rather than be a value)."""
        ref x = self.exprs[e]
        if x.kind == E_VAR:
            return x.a == v
        if x.kind == E_FIELD or x.kind == E_INDEX:
            return self.borrows_var(x.kids[0], v)
        if x.kind == E_TERN:
            return self.borrows_var(x.kids[2], v) or self.borrows_var(
                x.kids[3], v
            )
        return False

    def disjoint_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """For NR_DISJOINT: fields of type ty of a variable one of whose
        fields was passed `mut` in this statement, other than those."""
        var out = List[Int]()
        for q in ctx.taken:
            if q % 64 == 0:
                continue
            var v = q // 64
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                var p = v * 64 + f + 1
                if fs[f] == ty and not has(ctx.taken, p) and not has(out, p):
                    out.append(p)
        return out^

    def read_alias_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """For NR_READ_ALIAS: places of type ty (not Int: Ints are passed
        by value) overlapping a variable already read in this statement."""
        var out = List[Int]()
        if ty == self.int_ty:
            return out^
        for v in range(len(ctx.names)):
            if not ctx.touched[v] or not ctx.live[v] or ctx.excl[v]:
                continue
            if ctx.types[v] == ty:
                out.append(v * 64)
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                if fs[f] == ty:
                    out.append(v * 64 + f + 1)
        return out^

    def moved_vars(self, ctx: Ctx) -> List[Int]:
        """The dead variables, except Ints and those moved in the current
        statement. `^` on an Int (a trivial register type) has no effect
        in Mojo, and an argument `x^` is moved at the call, after the
        other arguments are evaluated: `f(x^, x.copy())` is fine."""
        var out = List[Int]()
        for v in range(len(ctx.names)):
            if (
                not ctx.live[v]
                and not ctx.touched[v]
                and not self.trivial(ctx.types[v])
            ):
                out.append(v)
        return out^

    def read_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """Places of type ty in live read variables (MU_MUT_READ; not ones
        frozen in a `try`, nor a handler's binding, which a typed handler
        owns). For a mutable Span type, the lists over its element type
        among them (Mojo can't convert one: "cannot be converted from
        'List[Int]' to 'Span[Int, p.origin]'")."""
        var out = List[Int]()
        var span = self.tkind[ty] == SPAN
        for v in range(ctx.freeze_base, len(ctx.names)):
            if (
                ctx.kinds[v] != V_READ
                or not ctx.live[v]
                or ctx.excl[v]
                or self.tkind[ctx.types[v]] == ERR
                or has(ctx.isa_ro, v)  # (read-only to FM only)
            ):
                continue
            if span:
                var t = ctx.types[v]
                if self.tkind[t] == LIST and self.list_elem(
                    t
                ) == self.list_elem(ty):
                    out.append(v * 64)
                continue
            if ctx.types[v] == ty:
                out.append(v * 64)
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                if fs[f] == ty:
                    out.append(v * 64 + f + 1)
        return out^

    def alias_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """Places of type ty overlapping a place passed `mut` in this
        statement (MU_ALIAS). Disjoint fields of one variable don't."""
        var out = List[Int]()
        for q in ctx.taken:
            var v = q // 64
            if ctx.types[v] == ty and not has(out, v * 64):
                out.append(v * 64)
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                var p = v * 64 + f + 1
                if fs[f] == ty and (q % 64 == 0 or q == p) and not has(out, p):
                    out.append(p)
        return out^

    def gen_typed(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        var ty: Int,
        size: Int,
        pos: Int,
        stmt_root: Bool = False,
    ) raises -> Int:
        """An expression for a position that expects type ty: for
        MU_TYPE, perhaps one of another type (no two types in the pool
        convert to each other). A conditional type is its arm where the
        body knows which."""
        if self.tkind[ty] == COND and self.assume_dead(ctx):
            raise Error("STUCK")
        ty = self.refine(ty)
        if (
            self.is_valued(ty)
            and self.wants(MU_VALUE)
            and self.chance(data, MU_VALUE)
        ):
            # `V[k + d](...)`, `V[Self.n + d](...)` or `V[n + d](...)`
            var d = data.draw(integers(1, 3))
            var vtext = self.val_str(
                self.offset(self.targ[ty], d), ctx.param_names
            )
            var fts = self.fields_of(ty)
            var vars = List[Int](length=len(fts), fill=CONV_VAR)
            var kids = self.gen_args(data, ctx, fts, vars, size - 1, False)
            var text = String(
                self.structs[self.tid[ty]].name,
                "[",
                vtext,
                "](",
                self.args_text(kids, 0),
                ")",
            )
            return self.mark(self.add(E_NEW, 0, ty, kids^, [], text^))
        if self.wants(MU_VARIANT) and self.tkind[ty] != COND:
            var e = self.variant_mutant(data, ctx, ty, size, pos)
            if e >= 0:
                return e
        if (
            self.wants(MU_TYPE)
            and self.tkind[ty] != VARIANT
            and self.chance(data, MU_TYPE)
        ):
            # (not one that converts to ty)
            # (nor, for an Optional, its payload, or an Optional of ty: Mojo
            # converts a payload implicitly, in arguments, and in a
            # ternary or comparison it converts the other operand, so
            # `100 == (Optional[Int](p0) if c else p0)` compiles; nor a
            # Variant, whose `@implicit` constructor takes any type, so
            # that a ternary `(Variant[S1, S0](...) if c else U0.k3(...))`
            # converts its other branch)
            var others = List[Int]()
            for t in ctx.pool:
                if (
                    t != ty
                    and self.tkind[t] != VARIANT
                    and self.conv_fn(t, ty) < 0
                    and not (
                        self.tkind[ty] == OPT and self.opt_payload(ty) == t
                    )
                    and not (self.tkind[t] == OPT and self.opt_payload(t) == ty)
                    # (nor, for a Span, a list of its elements)
                    and not (
                        self.tkind[ty] == SPAN
                        and self.tkind[t] == LIST
                        and self.list_elem(t) == self.list_elem(ty)
                    )
                ):
                    others.append(t)
            if len(others) == 0:
                return self.gen(data, ctx, ty, size, pos, False, stmt_root)
            var saved = ctx.copy()
            self.mutated = True
            try:
                var t = others[pick(data, len(others))]
                return self.mark(
                    self.gen(data, ctx, t, size, pos, False, stmt_root)
                )
            except e:
                if String(e) != "STUCK":
                    raise e^
                ctx = saved^
                self.mutated = False
        return self.gen(data, ctx, ty, size, pos, False, stmt_root)

    def alts_of(self, ty: Int) -> List[Int]:
        """A Variant type's alternatives."""
        return self.variants[self.tid[ty] - VARIANT_BASE].copy()

    def alt_type(self, ty: Int, alt: Int) -> Int:
        """Alternative alt of ty if it's a Variant type, else -1."""
        if self.tkind[ty] != VARIANT:
            return -1
        ref alts = self.variants[self.tid[ty] - VARIANT_BASE]
        return alts[alt] if alt < len(alts) else -1

    def vget_expr(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        x: Int,
        ty: Int,
        pos: Int,
    ) raises -> Int:
        """`v[A]` for Ctx.isa entry x, as type ty (copied when owned and
        not ImplicitlyCopyable)."""
        var v = x // 32
        var alt = (x // 2) % 16
        var at = self.alt_type(ctx.types[v], alt)
        ctx.touched[v] = True
        var ve = self.spell(data, ctx, v, -1)
        var text = String(self.exprs[ve].text, "[", self.cty(at, ctx), "]")
        var e = self.add(E_VGET, alt, ty, [ve], [], text^)
        if pos == P_OWNED and self.cap_of(at, ctx.bounds) == CAP_C:
            var ct = String(self.exprs[e].text, ".copy()")
            e = self.add(E_COPY, 0, ty, [e], [], ct^)
        return e

    def variant_mutant(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        size: Int,
        pos: Int,
    ) raises -> Int:
        """For MU_VARIANT, in a position expecting ty: `v[A]` (v known to
        hold an A) for a ty that isn't A, nor a Variant (Variant's
        `@implicit` constructor takes any type, checked only when the
        function is instantiated); else -1."""
        if self.tkind[ty] == VARIANT:
            return -1
        var cands = List[Int]()
        for x in ctx.isa:
            var v = x // 32
            if v >= len(ctx.types) or not ctx.live[v] or ctx.excl[v]:
                continue
            var at = self.alt_type(ctx.types[v], (x // 2) % 16)
            if (
                at != ty
                and self.conv_fn(at, ty) < 0
                and (pos == P_READ or self.cap_of(at, ctx.bounds) >= CAP_C)
            ):
                cands.append(x)
        if len(cands) == 0 or not self.chance(data, MU_VARIANT):
            return -1
        var x = cands[pick(data, len(cands))]
        var v = x // 32
        var at = self.alt_type(ctx.types[v], (x // 2) % 16)
        return self.mark(self.vget_expr(data, ctx, x, at, pos))

    # ---- implicit conversions and overloading

    def conv_fn(self, a: Int, b: Int) -> Int:
        """B's `@implicit` constructor from A (types a, b), or -1."""
        for f in range(len(self.fns)):
            if (
                self.fns[f].conv >= 0
                and self.fns[f].params[0] == a
                and self.fns[f].ret == b
            ):
                return f
        return -1

    def convs_into(self, b: Int, rank: Int) -> List[Int]:
        """Type b's `@implicit` constructors below rank."""
        var out = List[Int]()
        for f in range(len(self.fns)):
            if (
                self.fns[f].conv >= 0
                and self.fns[f].ret == b
                and self.fns[f].rank < rank
            ):
                out.append(f)
        return out^

    def plain_struct(self, ty: Int) -> Bool:
        """Whether ty is a struct type without parameters: implicit
        conversions are only between those."""
        if self.tkind[ty] != STRUCT:
            return False
        ref sd = self.structs[self.tid[ty]]
        return not sd.generic and not sd.valued

    def ctors(self, s: Int) -> List[Int]:
        """Struct s's constructors, as candidates: its field-wise one,
        -(s + 100) (apart from resolve's -1 and -2), and its `@implicit`
        ones."""
        var out: List[Int] = [-(s + 100)]
        for g in range(len(self.fns)):
            if self.fns[g].conv == s:
                out.append(g)
        return out^

    def overloads(self, f: Int) -> List[Int]:
        """The candidates a call of function f is resolved among: the
        functions of its name, or for an `@implicit` constructor, its
        struct's constructors."""
        if self.fns[f].conv >= 0:
            return self.ctors(self.fns[f].conv)
        var out = List[Int]()
        for g in range(len(self.fns)):
            if self.fns[g].conv < 0 and self.fns[g].name == self.fns[f].name:
                out.append(g)
        return out^

    def cand_params(self, c: Int) -> List[Int]:
        if c >= 0:
            return self.fns[c].params.copy()
        return self.structs[-c - 100].fields.copy()

    def cand_convs(self, c: Int) -> List[Int]:
        if c >= 0:
            return self.fns[c].convs.copy()
        return List[Int](
            length=len(self.structs[-c - 100].fields), fill=CONV_VAR
        )

    def conv_cost(self, at: Int, pt: Int, conv: Int) -> Int:
        """The conversions an argument of type at needs for a parameter of
        type pt passed conv, or -1 if it can't be: an `@implicit`
        constructor's, or Variant's (over any type: whether it's an
        alternative is checked when the function is instantiated)."""
        if at == pt:
            return 0
        if conv == CONV_MUT:
            return -1
        if self.tkind[pt] == VARIANT or self.conv_fn(at, pt) >= 0:
            return 1
        return -1

    def resolve(self, cands: List[Int], tys: List[Int], mut tied: Bool) -> Int:
        """The candidate a call with arguments of types tys (positional)
        picks: the one needing the fewest conversions; of several (tied
        is then True), the one that isn't an `@implicit` constructor if
        only one isn't, or the one that doesn't raise if only one
        doesn't; an argument that isn't converted prefers a `var`
        parameter if it's a value, a read one if it's a place. -1 if none
        can take them, -2 if it's ambiguous: the tied ones are alike
        (when they aren't, but no tie break above decides, Mojo may still
        break the tie, so the first is returned)."""
        tied = False
        var best = -1
        var winners = List[Int]()
        for c in cands:
            var ps = self.cand_params(c)
            if len(ps) != len(tys):
                continue
            var cs = self.cand_convs(c)
            var total = 0
            for j in range(len(ps)):
                var k = self.conv_cost(tys[j], ps[j], cs[j])
                if k < 0:
                    total = -1
                    break
                total += k
            if total < 0:
                continue
            if best < 0 or total < best:
                best = total
                winners = [c]
            elif total == best:
                winners.append(c)
        if len(winners) == 0:
            return -1
        if len(winners) == 1:
            return winners[0]
        tied = True
        var plain = List[Int]()
        var safe = List[Int]()
        for c in winners:
            if c < 0 or self.fns[c].conv < 0:
                plain.append(c)
            if c < 0 or self.fns[c].raise_ty == -1:
                safe.append(c)
        if len(plain) == 1:
            return plain[0]
        if len(safe) == 1:
            return safe[0]
        if (len(plain) > 0 and len(plain) < len(winners)) or (
            len(safe) > 0 and len(safe) < len(winners)
        ):
            return winners[0]
        # (overloads with the same types, differing in conventions: Mojo
        # picks one even for a converted argument, so not ambiguous)
        var same = True
        for c in winners:
            if self.cand_params(c) != self.cand_params(winners[0]):
                same = False
        if same:
            return winners[0]
        for j in range(len(tys)):
            var seen = -1
            for c in winners:
                var ps = self.cand_params(c)
                if ps[j] != tys[j]:
                    continue
                var cv = self.cand_convs(c)[j]
                if seen >= 0 and cv != seen:
                    return winners[0]
                seen = cv
        return -2

    def viable_others(self, cands: List[Int], c: Int, tys: List[Int]) -> Bool:
        """Whether a candidate other than c could take arguments of types
        tys too (with more conversions)."""
        for d in cands:
            if d == c:
                continue
            var ps = self.cand_params(d)
            if len(ps) != len(tys):
                continue
            var cs = self.cand_convs(d)
            var ok = True
            for j in range(len(ps)):
                if self.conv_cost(tys[j], ps[j], cs[j]) < 0:
                    ok = False
            if ok:
                return True
        return False

    def arg_ty(self, k: Int) -> Int:
        """The type of argument k as written (before a conversion)."""
        if self.exprs[k].kind == E_CONV:
            return self.exprs[self.exprs[k].kids[0]].ty
        return self.exprs[k].ty

    def resolution(
        self, cands: List[Int], target: Int, params: List[Int], kids: List[Int]
    ) -> Int:
        """Whether a call of target with arguments kids (by parameter, all
        given) for its parameters params is resolved as intended: 0 if
        it picks target without a tie, 1 if not; for a mutant (an
        argument of another type than its parameter's, not converted), 0
        if no candidate takes it (or it's ambiguous), 1 if one does."""
        var tys = List[Int]()
        var off = False
        for j in range(len(kids)):
            tys.append(self.arg_ty(kids[j]))
            if self.exprs[kids[j]].ty != params[j]:
                off = True
        var tied = False
        var r = self.resolve(cands, tys, tied)
        if off:
            # (a field-wise constructor is a candidate too: -(s + 100))
            return 1 if (r >= 0 or r <= -100) else 0
        if tied and r != -1:
            var w = self.conv_tie(cands, tys, kids)
            if w != -9:
                return 0 if w == target else 1
        return 0 if r == target and not tied else 1

    def conv_tie(
        self, cands: List[Int], tys: List[Int], kids: List[Int]
    ) -> Int:
        """Of the candidates taking arguments of exactly these types, which
        differ only in conventions, the one Mojo picks: where read and
        `var` differ, read for a place and `var` for a value; where `var`
        and `mut` do, `mut` for a place and `var` for a value. -9 when that
        doesn't decide (an Int, or a ternary, differs: Mojo finds an Int
        value ambiguous)."""
        var ws = List[Int]()
        for c in cands:
            if self.cand_params(c) == tys:
                ws.append(c)
        if len(ws) < 2:
            return -9
        for j in range(len(tys)):
            var has_read = False
            var has_var = False
            var has_mut = False
            for c in ws:
                var cv = self.cand_convs(c)[j]
                if cv == CONV_READ:
                    has_read = True
                elif cv == CONV_VAR:
                    has_var = True
                elif cv == CONV_MUT:
                    has_mut = True
            if Int(has_read) + Int(has_var) + Int(has_mut) < 2:
                continue
            if tys[j] == self.int_ty or self.exprs[kids[j]].kind == E_TERN:
                return -9
            var place = self.is_place(kids[j])
            var pref: Int
            if has_read and has_var and not has_mut:
                pref = CONV_READ if place else CONV_VAR
                if not place and self.raising_int_tie(ws, j):
                    return -9
            elif has_var and has_mut and not has_read:
                pref = CONV_MUT if place else CONV_VAR
            else:
                return -9
            var kept = List[Int]()
            for c in ws:
                if self.cand_convs(c)[j] == pref:
                    kept.append(c)
            ws = kept^
        return ws[0] if len(ws) == 1 else -9

    def raising_int_tie(self, ws: List[Int], j: Int) -> Bool:
        """Whether Mojo finds a value for parameter j ambiguous between
        the read and `var` candidates in ws, though `var` should win: the
        `var` one raises and returns Int (or an enum: register-passable
        results), and the read one doesn't raise or returns a struct
        (`f(p0: A) raises -> B` with `f(var p0: A) raises -> Int`:
        `f(A(1))` is "ambiguous call"; returning B and Int the other way
        round, it isn't: modular/modular#7836). Off with
        DECL_FUZZ_NO_RAISING_TIE_WORKAROUND."""
        if getenv("DECL_FUZZ_NO_RAISING_TIE_WORKAROUND") != "":
            return False
        for v in ws:
            if v < 0 or self.fns[v].convs[j] != CONV_VAR:
                continue
            var rt = self.fns[v].ret
            var rp = rt == self.int_ty or (
                rt >= 0
                and self.tkind[rt] == SUM
                and self.sum_enum[self.tid[rt]]
            )
            if self.fns[v].raise_ty == -1 or not rp:
                continue
            for r in ws:
                if r < 0 or self.fns[r].convs[j] != CONV_READ:
                    continue
                if self.fns[r].raise_ty == -1 or self.fns[r].ret != self.int_ty:
                    return True
        return False

    def gen_conv(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        conv: Int,
        size: Int,
    ) raises -> Int:
        """For a position that converts (a call's argument passed conv, or
        a return), expecting ty: perhaps `e` of a type A that ty has an
        `@implicit` constructor from (read: the constructor's parameter
        is), else -1. The conv mutant: an A that converts only through
        another type. The conv near miss: a variable that isn't
        ImplicitlyCopyable, for an owned parameter."""
        if self.no_conv > 0 or not self.plain_struct(ty):
            return -1
        if self.wants(MU_CONV) and not self.in_branch(ctx):
            # (A -> B -> ty, no A -> ty)
            var cands = List[Int]()
            for f in self.convs_into(ty, MAX_RANK + 2):
                var b = self.fns[f].params[0]
                for g in range(len(self.fns)):
                    if self.fns[g].conv < 0 or self.fns[g].ret != b:
                        continue
                    var a = self.fns[g].params[0]
                    if (
                        a != ty
                        and self.conv_fn(a, ty) < 0
                        and has(ctx.pool, a)
                        and not has(cands, a)
                    ):
                        cands.append(a)
            if len(cands) > 0 and self.chance(data, MU_CONV):
                var a = cands[pick(data, len(cands))]
                var e = self.conv_payload(data, ctx, a, size)
                return self.mark(e)
        if self.wants(MU_CONV) and not self.in_branch(ctx):
            # (a place of a type that isn't ImplicitlyCopyable, for a
            # constructor taking it `var`: "cannot be implicitly copied")
            var vcands = List[Int]()
            for f in self.convs_into(ty, ctx.rank):
                if self.fns[f].convs[0] != CONV_VAR or not self.raise_ok(
                    ctx, self.fns[f].raise_ty
                ):
                    continue
                var a = self.fns[f].params[0]
                if self.cap_of(a, ctx.bounds) == CAP_IC:
                    continue
                for v in range(len(ctx.types)):
                    if ctx.live[v] and not ctx.excl[v] and ctx.types[v] == a:
                        vcands.append(f * 4096 + v)
            if len(vcands) > 0 and self.chance(data, MU_CONV):
                var c = vcands[pick(data, len(vcands))]
                var v = c % 4096
                ctx.touched[v] = True
                var inner = self.spell(data, ctx, v, -1)
                var text = self.exprs[inner].text
                return self.mark(
                    self.add(E_CONV, c // 4096, ty, [inner], [], text^)
                )
        if self.wants(MU_RAISE_CTX) and self.raise_ctx_here(ctx):
            # (a raising conversion where nothing catches it)
            var rcands = List[Int]()
            for f in self.convs_into(ty, ctx.rank):
                if self.fns[f].raise_ty != -1 and not self.raise_ok(
                    ctx, self.fns[f].raise_ty
                ):
                    rcands.append(f)
            if len(rcands) > 0 and self.chance(data, MU_RAISE_CTX):
                var f = rcands[pick(data, len(rcands))]
                var inner = self.conv_arg(data, ctx, f, size)
                var text = self.exprs[inner].text
                return self.mark(self.add(E_CONV, f, ty, [inner], [], text^))
        var fs = List[Int]()
        for f in self.convs_into(ty, ctx.rank):
            if self.raise_ok(ctx, self.fns[f].raise_ty):
                fs.append(f)
        var conv_kind = (
            self.mutant == MU_CONV
            or self.mutant == MU_AMBIG
            or self.near == NR_CONV
            or self.near == NR_OVERLOAD
        )
        if len(fs) == 0 or data.draw(integers(0, 2)) < (1 if conv_kind else 2):
            return -1
        var f = fs[pick(data, len(fs))]
        var a = self.fns[f].params[0]
        var r = self.fns[f].raise_ty
        if r != -1 and ctx.catching > 0 and not has(ctx.raised, r):
            ctx.raised.append(r)
        var inner = -1
        if (
            conv == CONV_VAR
            and self.fns[f].convs[0] == CONV_READ
            and self.wants_near(NR_CONV)
        ):
            var vs = List[Int]()
            for v in range(len(ctx.types)):
                if (
                    ctx.live[v]
                    and not ctx.excl[v]
                    and ctx.types[v] == a
                    and self.cap_of(a, ctx.bounds) < CAP_IC
                ):
                    vs.append(v)
            if len(vs) > 0 and self.near_chance(data, NR_CONV):
                var v = vs[pick(data, len(vs))]
                ctx.touched[v] = True
                inner = self.mark_near(self.spell(data, ctx, v, -1))
        if inner < 0:
            inner = self.conv_arg(data, ctx, f, size)
        var text = self.exprs[inner].text
        return self.add(E_CONV, f, ty, [inner], [], text^)

    def conv_arg(
        mut self, mut data: ConjectureData, mut ctx: Ctx, f: Int, size: Int
    ) raises -> Int:
        """The value conversion f converts: read, or owned (a place copied
        or moved) for a constructor taking it `var`."""
        var a = self.fns[f].params[0]
        if self.fns[f].convs[0] != CONV_VAR:
            return self.conv_payload(data, ctx, a, size)
        var mutant = self.mutant
        if mutant == MU_TYPE or mutant == MU_VALUE or mutant == MU_VARIANT:
            self.mutant = -1
        var e: Int
        try:
            e = self.gen_typed(data, ctx, a, size, P_OWNED)
        except err:
            self.mutant = mutant
            raise err^
        self.mutant = mutant
        return e

    def checked_args(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        cands: List[Int],
        target: Int,
        params: List[Int],
        convs: List[Int],
        size: Int,
        mut_call: Bool,
        convert: Bool,
    ) raises -> List[Int]:
        """gen_args, for a call resolved among cands as target (all its
        arguments given): if they make it pick another (or tie), they're
        drawn again without conversions; STUCK if a mutant's argument is
        still taken by a candidate."""
        if len(cands) < 2:
            # (not overloaded: an Optional argument may be converted)
            return self.gen_args(
                data, ctx, params, convs, size, mut_call, convert, True
            )
        var saved = ctx.copy()
        var state = self.mutation_state()
        # (three tries: a convention-only overload needs a place, or a
        # value, where it differs)
        for _ in range(3):
            var kids = self.gen_args(
                data, ctx, params, convs, size, mut_call, convert
            )
            if self.resolution(cands, target, params, kids) == 0:
                return kids^
            ctx = saved.copy()
            self.restore_mutation(state)
        self.no_conv += 1
        var kids: List[Int]
        try:
            kids = self.gen_args(
                data, ctx, params, convs, size, mut_call, False
            )
        except err:
            self.no_conv -= 1
            raise err^
        self.no_conv -= 1
        if self.resolution(cands, target, params, kids) != 0:
            raise Error("STUCK")
        return kids^

    def overload_near(
        mut self,
        mut data: ConjectureData,
        cands: List[Int],
        target: Int,
        kids: List[Int],
    ) raises -> Bool:
        """Whether to make the overload near miss with this call: another
        candidate could take its arguments too."""
        if not self.wants_near(NR_OVERLOAD) or len(cands) < 2:
            return False
        var tys = List[Int]()
        for k in kids:
            tys.append(self.arg_ty(k))
        return self.viable_others(cands, target, tys) and self.near_chance(
            data, NR_OVERLOAD
        )

    def ambig_call(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        f: Int,
        ty: Int,
        size: Int,
    ) raises -> Int:
        """MU_AMBIG: a call of f (non-generic, no `mut` parameters) whose
        arguments' types make candidates tie for the fewest conversions
        (none of them, or several, the field-wise constructor), or -1."""
        var cands = self.overloads(f)
        var params = self.fns[f].params.copy()
        var convs = self.fns[f].convs.copy()
        if len(cands) < 2 or has(convs, CONV_MUT):
            return -1
        var n = len(params)
        var opts = List[List[Int]]()
        for j in range(n):
            var o = List[Int]()
            for t in ctx.pool:
                if self.conv_cost(t, params[j], convs[j]) >= 0:
                    o.append(t)
            opts.append(o^)
        var found = List[Int]()
        for _ in range(8):
            var tys = List[Int]()
            for j in range(n):
                tys.append(opts[j][pick(data, len(opts[j]))])
            # (a `mut` parameter takes only a place: not counted)
            var with_mut = False
            for c in cands:
                if c < 0 or not has(self.fns[c].convs, CONV_MUT):
                    continue
                var ps = self.cand_params(c)
                if len(ps) != n:
                    continue
                var ok = True
                for j in range(n):
                    if (
                        ps[j] != tys[j]
                        and self.conv_cost(tys[j], ps[j], CONV_READ) < 0
                    ):
                        ok = False
                if ok:
                    with_mut = True
            var tied = False
            if not with_mut and self.resolve(cands, tys, tied) == -2:
                found = tys^
                break
        if len(found) == 0 or not self.chance(data, MU_AMBIG):
            return -1
        var kids = List[Int]()
        for j in range(n):
            if found[j] == params[j]:
                kids.append(self.gen_arg(data, ctx, found[j], convs[j], size))
            else:
                kids.append(self.gen_typed(data, ctx, found[j], size, P_READ))
        var text = String(self.fns[f].name, "(", self.args_text(kids, 0), ")")
        return self.mark(self.add(E_CALL, f, ty, kids^, [], text^))

    def conv_payload(
        mut self, mut data: ConjectureData, mut ctx: Ctx, a: Int, size: Int
    ) raises -> Int:
        """An expression of type a, read, to be converted: no mutant
        changes its type (another type might convert too)."""
        var mutant = self.mutant
        if mutant == MU_TYPE or mutant == MU_VALUE or mutant == MU_VARIANT:
            self.mutant = -1
        var e: Int
        try:
            e = self.gen_typed(data, ctx, a, size, P_READ)
        except err:
            self.mutant = mutant
            raise err^
        self.mutant = mutant
        return e

    def sw_needed(
        self, tys: List[Int], keys: List[Int], j: Int, base: List[Int]
    ) -> Bool:
        """Whether proposition j of a `where` (keys) is the only evidence a
        type in tys (not a conditional type) has, with base known too."""
        var rest = base.copy()
        for i in range(len(keys)):
            if i != j:
                rest.append(keys[i])
        if has(rest, keys[j]):
            return False
        for t in tys:
            if self.tkind[t] != COND and not self.type_ok(t, rest):
                return True
        return False

    def mutate_declarations(mut self, mut data: ConjectureData) raises:
        """The mutations of declarations, made after the bodies are drawn:
        MU_REF_ORIGIN, MU_MISSING, MU_SIG, MU_CAP and MU_SWHERE."""
        var kind = self.mutant
        if kind == MU_SWHERE:
            # a proposition of a `where` (a function's, or an own
            # method's on Self.n or k) that a type written in the signature
            # (`V[n + 1]`, not in a conditional type) needs and nothing
            # else known gives: f * 64 + j, or -(m * 64 + j) - 1 for a
            # method
            var cands = List[Int]()
            for f in range(len(self.fns)):
                var vi = self.vw_fn_index(f)
                if vi < 0:
                    continue
                var tys = self.fns[f].params.copy()
                tys.append(self.fns[f].ret)
                var keys = Self.keys_of(self.fns[f].vwhere, vi)
                for j in range(len(keys)):
                    if self.sw_needed(tys, keys, j, []):
                        cands.append(f * 64 + j)
            for m in range(len(self.methods)):
                var st = self.methods[m].struct_id
                if st < 0:
                    continue
                var tys = self.methods[m].params.copy()
                tys.append(self.methods[m].ret)
                var keys = Self.keys_of(self.methods[m].vwhere, 0)
                keys += Self.keys_of(self.methods[m].kwhere, self.k_index(m))
                var base = List[Int]()
                if self.structs[st].valued:
                    base = Self.keys_of(self.structs[st].swhere, 0)
                for j in range(len(keys)):
                    if self.sw_needed(tys, keys, j, base):
                        cands.append(-(m * 64 + j) - 1)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            if c >= 0:
                self.sw_fn = c // 64
                self.sw_prop = c % 64
            else:
                self.sw_meth = (-c - 1) // 64
                self.sw_prop = (-c - 1) % 64
            self.mutated = True
            return
        if kind == MU_REF_ORIGIN:
            # (struct * 64 + field) of an accessor; its origin becomes
            # `self` or another field
            var cands = List[Int]()
            for st in range(len(self.structs)):
                for f in range(len(self.structs[st].refs)):
                    if self.structs[st].refs[f]:
                        cands.append(st * 64 + f)
            if len(cands) == 0:
                return
            self.bad_ref = cands[pick(data, len(cands))]
            var f = self.bad_ref % 64
            var n = len(self.structs[self.bad_ref // 64].fields)
            var origins: List[String] = ["self"]
            for g in range(n):
                if g != f:
                    origins.append(String("self.f", g))
            self.bad_origin = origins[pick(data, len(origins))]
            self.mutated = True
            return
        if kind == MU_ASSOC:
            # (struct * 64 + binding, type): a concrete type that doesn't
            # conform to the bound
            var concrete: List[Int] = [self.int_ty, self.res_ty]
            for x in range(len(self.structs)):
                concrete += self.concrete_types(x)
            var cands = List[Int]()
            for st in range(len(self.structs)):
                for i in range(len(self.structs[st].a_traits)):
                    var at = self.structs[st].a_traits[i]
                    var u = self.traits[at].assoc
                    # (not one the bodies may use the bound's own
                    # associated type through, `Self.E0.E1`, nor one a
                    # signature mentions, `B2[Self.E0]` in the struct's
                    # implementation is written with the binding: a type
                    # that doesn't conform is an error at that use first)
                    var used = self.traits[u].assoc >= 0
                    for m in range(len(self.methods)):
                        used = used or self.sig_has_assoc(m, at)
                    if used:
                        continue
                    for t in concrete:
                        if not self.conforms(t, u, []):
                            cands.append((st * 64 + i) * 1024 + t)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            var st = c // (64 * 1024)
            self.structs[st].a_types[(c // 1024) % 64] = c % 1024
            self.mark_struct = st
            self.mutated = True
            return
        if kind == MU_WHERE_IMPL:
            # (struct * 64 + index, trait): a required method's gated
            # implementation, and a trait refining the condition's, not
            # implied by the struct's bound (else it would hold anyway)
            var cands = List[Int]()
            for st in range(len(self.structs)):
                ref sd = self.structs[st]
                if sd.cond < 0 or not sd.cond_where:
                    continue
                for i in range(len(sd.impl_methods)):
                    var m = sd.impl_methods[i]
                    if self.methods[m].has_default or not self.is_gated(st, m):
                        continue
                    for u in range(len(self.traits)):
                        if (
                            u != sd.cond_req
                            and self.refines(u, sd.cond_req)
                            and not self.refines(sd.bound, u)
                        ):
                            cands.append((st * 64 + i) * 64 + u)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            self.bad_where = c // 64
            self.bad_where_req = c % 64
            self.mark_struct = self.bad_where // 64
            self.mark_impl = self.bad_where % 64
            self.mutated = True
            return
        if kind == MU_MISSING:
            # (struct, index, 0 for a method, 1 for a constant or 2 for an
            # associated type)
            var cands = List[Int]()
            for s in range(len(self.structs)):
                ref sd = self.structs[s]
                for i in range(len(sd.impl_methods)):
                    if not self.methods[sd.impl_methods[i]].has_default:
                        cands.append((s * 64 + i) * 3)
                for i in range(len(sd.k_traits)):
                    cands.append((s * 64 + i) * 3 + 1)
                for i in range(len(sd.a_traits)):
                    # (not one an implementation's signature names: Mojo
                    # would stop at `-> Self.E0` there, "no attribute")
                    var named = False
                    for m in sd.impl_methods:
                        if self.sig_has_assoc(m, sd.a_traits[i]):
                            named = True
                    if not named:
                        cands.append((s * 64 + i) * 3 + 2)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            var s = c // 192
            var i = (c // 3) % 64
            if c % 3 == 0:
                _ = self.structs[s].impl_methods.pop(i)
                _ = self.structs[s].impl_bodies.pop(i)
            elif c % 3 == 1:
                _ = self.structs[s].k_traits.pop(i)
                _ = self.structs[s].k_values.pop(i)
                _ = self.structs[s].k_sources.pop(i)
            else:
                _ = self.structs[s].a_traits.pop(i)
                _ = self.structs[s].a_types.pop(i)
            self.mark_struct = s
            self.mutated = True
            return
        if kind == MU_SIG:
            # (not an override: with a default, a method of another
            # signature is just an overload)
            var cands = List[Int]()
            for s in range(len(self.structs)):
                ref sd = self.structs[s]
                for i in range(len(sd.impl_methods)):
                    if not self.methods[sd.impl_methods[i]].has_default:
                        cands.append(s * 64 + i)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            var s = c // 64
            var i = c % 64
            var md = self.methods[self.structs[s].impl_methods[i]].copy()
            var args = self.impl_args(s, self.structs[s].impl_methods[i])
            # concrete types, which substitution leaves alone
            var concrete: List[Int] = [self.int_ty, self.res_ty]
            for x in range(len(self.structs)):
                concrete += self.concrete_types(x)
            # what to change: the result type, the convention of `self`,
            # a parameter's type or convention, or a generic method's bound
            # (another trait, stricter or not, is an error)
            var changes: List[Int] = [0]
            if not md.is_static:
                if md.self_conv == CONV_READ:
                    changes.append(1)
                if len(md.params) > 0:
                    changes += [2, 3]
            if md.mbound >= 0 and len(self.traits) > 1:
                changes += [4, 4]
            var change = changes[pick(data, len(changes))]
            if change == 4:
                var others = List[Int]()
                for t in range(len(self.traits)):
                    if t != md.mbound:
                        others.append(t)
                md.mbound = others[pick(data, len(others))]
            elif change == 0:
                # (not one with an `@implicit` conversion to the old type:
                # Mojo takes `-> A` for `-> Self` when Self converts from
                # A, and then reports only the body's return; with a
                # raising constructor it crashes, modular/modular#7843)
                # (nor, for a `Variant` result, any type, which its
                # `@implicit` constructor takes; for an `Optional[S]`, S)
                var old = self.subst(md.ret, args)
                if self.tkind[old] == VARIANT:
                    return
                var others = List[Int]()
                for t in concrete:
                    if (
                        t != old
                        and self.conv_fn(t, old) < 0
                        and not (
                            self.tkind[old] == OPT
                            and self.opt_payload(old) == t
                        )
                    ):
                        others.append(t)
                if len(others) == 0:
                    return
                md.ret = others[pick(data, len(others))]
            elif change == 1:
                md.self_conv = CONV_MUT
            else:
                var j = pick(data, len(md.params))
                if change == 2:
                    # (nor, for a parameter, one the old type converts to)
                    var old = self.subst(md.params[j], args)
                    var others = List[Int]()
                    for t in concrete:
                        if t != old and self.conv_fn(old, t) < 0:
                            others.append(t)
                    if len(others) == 0:
                        return
                    md.params[j] = others[pick(data, len(others))]
                else:
                    # an implementation may take read where its trait
                    # says `mut` or `var`, so the change is never to read
                    var old = md.convs[j]
                    if old == CONV_READ:
                        md.convs[j] = CONV_MUT if data.draw(
                            booleans()
                        ) else CONV_VAR
                    else:
                        md.convs[j] = CONV_VAR if old == CONV_MUT else CONV_MUT
            self.methods.append(md^)
            self.structs[s].impl_methods[i] = len(self.methods) - 1
            self.mark_struct = s
            self.mark_impl = i
            self.mutated = True
            return
        if kind == MU_REF_UNION:
            # (unless an expression form was made)
            if not self.mutated and len(self.union_k) > 0:
                self.bad_union = pick(data, len(self.union_k))
                self.mutated = True
            return
        if kind == MU_OVERLOAD:
            # a function's copy, perhaps with another return type or one
            # parameter read instead of `mut` or the other way round
            # (read and `var`, or `var` and `mut`, may overload: a place
            # picks read or `mut`, a value `var`), written after it
            var cands = List[Int]()
            for f in range(len(self.fns)):
                if self.fns[f].conv < 0:
                    cands.append(f)
            if len(cands) == 0:
                return
            var f = cands[pick(data, len(cands))]
            var d = self.fns[f].copy()
            var form = pick(data, 3)
            if form == 1:
                var others = List[Int]()
                for t in self.fn_pool(f):
                    if t != d.ret:
                        others.append(t)
                if len(others) > 0:
                    d.ret = others[pick(data, len(others))]
            elif form == 2:
                var js = List[Int]()
                for j in range(len(d.params)):
                    if (
                        d.convs[j] == CONV_READ or d.convs[j] == CONV_MUT
                    ) and self.tkind[d.params[j]] != SPAN:
                        js.append(j)
                if len(js) > 0:
                    var j = js[pick(data, len(js))]
                    d.convs[j] = (
                        CONV_MUT if d.convs[j] == CONV_READ else CONV_READ
                    )
            self.fns.append(d^)
            self.dup_fn = len(self.fns) - 1
            self.mutated = True
            return
        if kind == MU_SUM_CAP:
            # a union declared more capable than one of its payloads
            var cands = List[Int]()
            for i in range(len(self.sums)):
                if self.sum_enum[i]:
                    continue
                var least = CAP_IC
                for ps in self.sums[i]:
                    for t in ps:
                        least = min(least, self.cap_of(t, []))
                if least < CAP_IC:
                    cands.append(i * 4 + least)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            self.sum_bad = c // 4
            self.sum_bad_cap = data.draw(
                integers(max(c % 4 + 1, CAP_C), CAP_IC)
            )
            self.mutated = True
            return
        if kind == MU_CAP:
            # (struct, the least capability of its fields)
            var cands = List[Int]()
            for s in range(len(self.structs)):
                ref sd = self.structs[s]
                var bounds = [sd.bound] if sd.generic else List[Int]()
                var least = CAP_IC
                for t in sd.fields:
                    least = min(least, self.cap_of(t, bounds))
                if least < CAP_IC:
                    cands.append(s * 4 + least)
            if len(cands) == 0:
                return
            var c = cands[pick(data, len(cands))]
            var s = c // 4
            var least = c % 4
            # more than the least field allows: a copy (or implicit copy)
            # constructor can't be synthesized
            self.structs[s].cap = least + 1 + pick(data, CAP_IC - least)
            self.mark_struct = s
            self.mark_fields = True
            self.mutated = True

    # ---- bodies

    def push_params(
        self, mut ctx: Ctx, params: List[Int], convs: List[Int], prefix: String
    ):
        for i in range(len(params)):
            # (a Span parameter is read-only: a mutable one's elements can
            # be assigned, span_param)
            var span = self.tkind[params[i]] == SPAN
            ctx.push(
                String(prefix, i),
                params[i],
                V_READ if span else kind_of_conv(convs[i]),
                convs[i] == CONV_READ or span,
            )

    def trait_ctx(mut self, m: Int) -> Ctx:
        var t = self.methods[m].trait_id
        var rank = self.methods[m].rank
        var bounds: List[Int] = [t]
        var names: List[String] = ["Self"]
        bounds += self.own_bounds(m)
        names += self.own_names(m)
        var pool = self.type_pool(bounds, len(self.structs))
        if self.methods[m].mvalue >= 0:
            pool += self.value_family(self.methods[m].mvalue, self.k_index(m))
        var ctx = Ctx(bounds^, names^, rank, -1, pool^)
        ctx.raise_ty = self.methods[m].raise_ty
        ctx.push(
            "self",
            self.p0_ty,
            kind_of_conv(self.methods[m].self_conv),
            self.methods[m].self_conv == CONV_READ,
        )
        self.push_params(
            ctx, self.methods[m].params, self.methods[m].convs, "p"
        )
        return ctx^

    def body_keys(self, s: Int, m: Int) -> List[Int]:
        """What struct s's body of method m knows about the value
        parameters: s's own `where` (Self.n, PARAM 0), and an own method's
        `where` on Self.n and k."""
        var keys = List[Int]()
        if self.structs[s].valued:
            keys = Self.keys_of(self.structs[s].swhere, 0)
        if self.methods[m].struct_id == s:
            keys += Self.keys_of(self.methods[m].vwhere, 0)
            keys += Self.keys_of(self.methods[m].kwhere, self.k_index(m))
        return keys^

    def self_type(mut self, s: Int) -> Int:
        if self.structs[s].generic or self.structs[s].valued:
            return self.intern(STRUCT, s, self.p0_ty)
        return self.intern(STRUCT, s, -1)

    def struct_ctx(
        mut self, mut data: ConjectureData, s: Int, m: Int
    ) raises -> Ctx:
        """The context of struct s's body of method m (own or trait)."""
        var self_ty = self.self_type(s)
        var generic = self.structs[s].generic
        var bounds = [self.structs[s].bound] if generic else List[Int]()
        var rank = self.methods[m].rank
        var valued = self.structs[s].valued
        var names = ["Self.T"] if generic else (
            ["Self.n"] if valued else List[String]()
        )
        if self.is_generic_method(m):
            # U is PARAM 1 (-1: PARAM 0 is a value or unused); an
            # implementation of a trait's may call it W (a rename near
            # miss)
            if len(bounds) == 0:
                bounds.append(-1)
                if not valued:
                    names.append("_")
            bounds += self.own_bounds(m)
            var rename = (
                self.methods[m].mbound >= 0
                and self.methods[m].trait_id >= 0
                and self.near_chance(data, NR_RENAME)
            )
            names += self.own_names(m, "W" if rename else "U")
            if rename:
                self.near_made = True
        var pool = self.type_pool(bounds, len(self.structs))
        var keys = self.body_keys(s, m)
        if valued:
            pool += self.types_ok(self.value_family(s, 0), keys)
        if self.methods[m].mvalue >= 0:
            pool += self.types_ok(
                self.value_family(self.methods[m].mvalue, self.k_index(m)),
                keys,
            )
        var ctx = Ctx(
            bounds^,
            names^,
            rank,
            self_ty if data.draw(booleans()) else -1,
            pool^,
        )
        ctx.self_ty = self_ty
        ctx.raise_ty = self.impl_raise(s, m)
        if not self.methods[m].is_static:
            ctx.push(
                "self",
                self_ty,
                kind_of_conv(self.methods[m].self_conv),
                self.methods[m].self_conv == CONV_READ,
            )
        var params = self.methods[m].params.copy()
        if self.methods[m].trait_id >= 0:
            params = self.subst_all(params, self.impl_args(s, m))
        self.push_params(
            ctx,
            params,
            self.methods[m].convs,
            "x" if self.methods[m].is_static else "p",
        )
        if self.methods[m].is_static:
            ctx.names[len(ctx.names) - 1] = "x"
        return ctx^

    def body_ret(mut self, s: Int, m: Int) -> Int:
        """Method m's result type in struct s."""
        if self.methods[m].trait_id < 0:
            return self.methods[m].ret
        var args = self.impl_args(s, m)
        return self.subst(self.methods[m].ret, args)

    def impl_args(mut self, s: Int, m: Int) -> List[Int]:
        """What to substitute into trait method m's signature in struct s's
        implementation: Self, and U (PARAM 1) for itself."""
        var out: List[Int] = [self.self_type(s)]
        for i in range(self.n_own(m)):
            out.append(self.intern(PARAM, i + 1, -1))
        return out^

    def gen_body(
        mut self,
        mut data: ConjectureData,
        var ctx: Ctx,
        ret: Int,
        size: Int = BODY_SIZE,
        root: Bool = False,
    ) raises -> Int:
        # entry points (root) drive everything: give them more statements
        ctx.ret = ret
        self.drawing_ret = ret
        var stmts = List[Int]()
        # (a function with a mutable Span parameter begins half the time
        # with `if 0 < len(pN):` and a write through it: few writes reach
        # run time otherwise)
        if not root:
            for v in range(len(ctx.names)):
                if (
                    self.tkind[ctx.types[v]] == SPAN
                    and self.span_param(ctx, v)
                    and data.draw(booleans())
                ):
                    stmts.append(
                        self.iflen_statement(data, ctx, [v * 64], write=True)
                    )
                    break
        stmts += self.gen_block(data, ctx, 5 if root else 3)
        stmts += self.mut_reinits(data, ctx)
        if self.deinit_body and ctx.live[0]:
            stmts += self.deinit_end(data, ctx)
        ctx.new_statement()
        var r: Int
        var use = self.cond_use_var(data, ctx, ret, CONV_VAR)
        var undecided = not root and self.tkind[self.refine(ret)] == COND
        if (
            use < 0
            and undecided
            and self.keep_dead < 0
            and (self.wants(MU_COND_RET) or data.draw(integers(0, 3)) > 0)
        ):
            # (a conditional result type the body doesn't decide: mostly
            # a `comptime if` returning each arm, else perhaps a value of
            # that type)
            stmts.append(self.cond_ret_end(data, ctx, self.refine(ret)))
            r = -1
        elif use >= 0:
            # (MU_COND_USE: returned as the result's type, an arm's)
            r = self.spell(data, ctx, use, -1)
            if self.cap_of(ctx.types[use], ctx.bounds) == CAP_C:
                var text = String(self.exprs[r].text, ".copy()")
                r = self.add(E_COPY, 0, ctx.types[use], [r], [], text^)
            r = self.mark(r)
        elif root:
            r = self.gen(data, ctx, ret, size, P_OWNED, True, True)
        elif undecided and self.keep_dead < 0:
            # (a value of the conditional type: a variable of it, or a
            # call; else the `comptime if`)
            var saved = ctx.copy()
            var state = self.mutation_state()
            try:
                r = self.gen_ret(data, ctx, ret, size)
            except err:
                if String(err) != "STUCK":
                    raise err^
                ctx = saved^
                self.restore_mutation(state)
                stmts.append(self.cond_ret_end(data, ctx, self.refine(ret)))
                r = -1
        else:
            r = self.gen_ret(data, ctx, ret, size)
        if self.keep_dead >= 0 and r >= 0:
            # a mut_uninit mutant: Mojo reports the `mut` argument left
            # uninitialized at the return
            self.exprs[r].text = String(MARK, self.exprs[r].text)
            self.keep_dead = -1
        if root:
            # A checksum, as in Csmith: the entry point keeps its result in
            # a variable, then returns it plus every Int reachable from its
            # live locals, so that what mutations did to them is printed.
            var name = String("v", ctx.counter)
            ctx.counter += 1
            stmts.append(
                self.add_stmt(Stmt(S_VAR, -1, r, -1, 0, [], [], name.copy()))
            )
            ctx.push(name^, self.int_ty, V_OWNED)
            r = self.checksum(ctx)
        self.bodies.append(
            Body(stmts^, r, ctx.self_print, self.died, ctx.param_names.copy())
        )
        return len(self.bodies) - 1

    def cond_ret_end(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int
    ) raises -> Int:
        """The end of a body whose result type ty is a conditional type it
        doesn't decide: `comptime if <prop>:` (in any form) with each
        branch returning its arm (cond_ret: one returning the other arm's,
        marked), drawn as cif_statement's branches."""
        var d = self.conds[self.tid[ty]].copy()
        var vi = self.tid[d.x]
        var key = Self.prop_key(vi, d.c, d.ge, d.k)
        var pr = Prop(d.c, d.ge, d.k, data.draw(integers(0, 3)))
        var bad = -1
        # (not with a Variant arm: Variant converts any type implicitly,
        # checked only when instantiated)
        if (
            self.wants(MU_COND_RET)
            and d.a != d.b
            and self.tkind[d.a] != VARIANT
            and self.tkind[d.b] != VARIANT
            and self.conv_fn(d.b, d.a) < 0
            and self.conv_fn(d.a, d.b) < 0
            and self.chance(data, MU_COND_RET)
        ):
            bad = pick(data, 2)
        var n = len(ctx.names)
        var kinds = ctx.kinds.copy()
        var freeze = ctx.freeze_base
        for v in range(n):
            ctx.kinds[v] = V_READ
        ctx.freeze_base = n
        ctx.const_if += 1
        ctx.depth += 1
        var saved_ret = ctx.ret
        var branches = List[List[Int]]()
        for i in range(2):
            if i == 0:
                self.vfacts_assert.append(key)
            else:
                self.vnot.append(key)
            var undo = self.refine_ctx(ctx)
            var arm = d.a if i == 0 else d.b
            if i == bad:
                arm = d.b if i == 0 else d.a
            ctx.ret = arm
            var block = self.gen_block(data, ctx, 2, False)
            block += self.returning_end(data, ctx)
            if i == bad:
                var last = block[len(block) - 1]
                self.stmts[last].e = self.mark(self.stmts[last].e)
            branches.append(block^)
            self.unrefine_ctx(ctx, undo)
            if i == 0:
                _ = self.vfacts_assert.pop()
            else:
                _ = self.vnot.pop()
            ctx.truncate(n)
        ctx.ret = saved_ret
        ctx.depth -= 1
        ctx.const_if -= 1
        for v in range(n):
            ctx.kinds[v] = kinds[v]
        ctx.freeze_base = freeze
        var text = self.prop_text(pr, vi, ctx.param_names)
        return self.add_stmt(
            Stmt(
                S_CIF,
                -1,
                -1,
                -1,
                key,
                branches[0].copy(),
                branches[1].copy(),
                text,
            )
        )

    def gen_ret(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int, size: Int
    ) raises -> Int:
        """A returned value, perhaps converted (not in an `@implicit`
        constructor, whose result is assigned to self; `return s` or
        `return None` for an Optional result)."""
        if not self.conv_body:
            var e = self.gen_conv(data, ctx, ty, CONV_VAR, size)
            if e >= 0:
                return e
        if self.tkind[ty] == OPT:
            var e = self.opt_implicit(data, ctx, ty, size)
            if e >= 0:
                return e
        var e = self.gen_typed(data, ctx, ty, size, P_OWNED, True)
        var br = self.drawing_ret
        var arm = self.refine(ty)
        if (
            br >= 0
            and self.tkind[br] == COND
            and self.tkind[arm] != COND
            and self.cap_of(arm, ctx.bounds) == CAP_IC
            and self.cap_of_any(br) < CAP_IC
            and self.exprs[e].kind != E_COPY
            and getenv("DECL_FUZZ_NO_COND_COPY_WORKAROUND") == ""
        ):
            # (Mojo checks an implicit copy into a conditional result type
            # refined to an ImplicitlyCopyable arm against the whole
            # conditional type: copy explicitly)
            var text = String("(", self.exprs[e].text, ").copy()")
            e = self.add(E_COPY, 0, arm, [e], [], text^)
        return e

    def is_deinit_self(self, v: Int) -> Bool:
        """Whether v is self in a `deinit self` method's body: left moved,
        it isn't an error (no mut_uninit, ret_uninit mutants)."""
        return self.deinit_body and v == 0

    def mut_reinits(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """At the end of a body, `p = e` for each `mut` argument moved out
        (by the path kinds). A mut_uninit mutant may leave one moved
        instead, and a mut_reinit near miss may be this
        reinitialization."""
        var out = List[Int]()
        for v in range(len(ctx.names)):
            if ctx.kinds[v] != V_MUT or ctx.live[v] or v == self.keep_dead:
                continue
            if not self.is_deinit_self(v) and self.chance(data, MU_MUT_UNINIT):
                self.mutated = True
                self.keep_dead = v
                continue
            var st = self.gen_reinit(data, ctx, v)
            if self.near_chance(data, NR_MUT_REINIT):
                _ = self.mark_near(self.stmts[st].target)
            out.append(st)
        return out^

    def int_paths(mut self, ty: Int, depth: Int) -> List[List[Int]]:
        """Field paths from a value of type ty to its Ints, and its Optional
        fields (whose presence the checksum counts) and List fields (whose
        lengths it adds)."""
        var kind = self.tkind[ty]
        if kind == INT or kind == OPT or kind == LIST:
            return [List[Int]()]
        var out = List[List[Int]]()
        if depth == 0 or (kind != STRUCT and kind != RES):
            return out^
        var fs = self.fields_of(ty)
        for f in range(len(fs)):
            for p in self.int_paths(fs[f], depth - 1):
                var path: List[Int] = [f]
                path += p.copy()
                out.append(path^)
        return out^

    def checksum(mut self, ctx: Ctx) -> Int:
        """The sum of the Ints reachable from the live owned variables (the
        last one is the result), at most 8 per variable."""
        var sum = -1
        for v in range(len(ctx.names)):
            if ctx.kinds[v] != V_OWNED or not ctx.live[v]:
                continue
            var ty = ctx.types[v]
            if self.tkind[ty] == OPT:
                var x = self.add(E_VAR, v, ty, [], [], ctx.names[v])
                var e = self.add(
                    E_ISSOME,
                    0,
                    self.int_ty,
                    [x],
                    [],
                    # (spelled four ways, by the slot)
                    String(
                        "(1 if ",
                        materialize[IFSOME_TEXTS]()[v % IFSOME_POS].replace(
                            "{}", ctx.names[v]
                        ),
                        " else 0)",
                    ),
                )
                if sum < 0:
                    sum = e
                else:
                    var text = String(
                        "(",
                        self.exprs[sum].text,
                        " + ",
                        self.exprs[e].text,
                        ")",
                    )
                    sum = self.add(E_BIN, 0, self.int_ty, [sum, e], [], text^)
                continue
            if self.tkind[ty] == LIST:
                var x = self.add(E_VAR, v, ty, [], [], ctx.names[v])
                var e = self.add(
                    E_LEN,
                    0,
                    self.int_ty,
                    [x],
                    [],
                    String("len(", ctx.names[v], ")"),
                )
                # (and a List[Int]'s elements' sum, `_lsum(vN)`)
                if self.list_elem(ty) == self.int_ty:
                    var y = self.add(E_VAR, v, ty, [], [], ctx.names[v])
                    var ls = self.add(
                        E_LSUM,
                        0,
                        self.int_ty,
                        [y],
                        [],
                        String("_lsum(", ctx.names[v], ")"),
                    )
                    var text = String(
                        "(", self.exprs[e].text, " + ", self.exprs[ls].text, ")"
                    )
                    e = self.add(E_BIN, 0, self.int_ty, [e, ls], [], text^)
                if sum < 0:
                    sum = e
                else:
                    var text = String(
                        "(",
                        self.exprs[sum].text,
                        " + ",
                        self.exprs[e].text,
                        ")",
                    )
                    sum = self.add(E_BIN, 0, self.int_ty, [sum, e], [], text^)
                continue
            var paths = self.int_paths(ty, 3)
            for i in range(min(len(paths), 8)):
                var e = self.add(E_VAR, v, ty, [], [], ctx.names[v])
                var cur = ty
                for f in paths[i]:
                    var fty = self.fields_of(cur)[f]
                    var text = String(
                        self.exprs[e].text, ".", self.field_name(cur, f)
                    )
                    e = self.add(E_FIELD, f, fty, [e], [], text^)
                    cur = fty
                if self.tkind[cur] == OPT:
                    var text = String("(1 if ", self.exprs[e].text, " else 0)")
                    e = self.add(E_ISSOME, 0, self.int_ty, [e], [], text^)
                elif self.tkind[cur] == LIST:
                    var text = String("len(", self.exprs[e].text, ")")
                    e = self.add(E_LEN, 0, self.int_ty, [e], [], text^)
                if sum < 0:
                    sum = e
                else:
                    var text = String(
                        "(",
                        self.exprs[sum].text,
                        " + ",
                        self.exprs[e].text,
                        ")",
                    )
                    sum = self.add(E_BIN, 0, self.int_ty, [sum, e], [], text^)
        return sum

    def start_body(mut self, s: Int, m: Int):
        """Before generating struct s's body of method m: whether it's a
        `deinit self` method's, and whether its returns call `_died()`."""
        self.deinit_body = self.methods[m].self_conv == CONV_DEINIT
        self.died = self.deinit_body and self.is_counted(s)

    def is_counted(self, st: Int) -> Bool:
        """Whether struct st is printed counted: drawn so, `Movable` or
        `Copyable`, and not a struct a mutant marks (its own copy
        constructor would fail on an unmarked line)."""
        return (
            self.structs[st].counted
            and self.structs[st].cap <= CAP_C
            and st != self.mark_struct
        )

    def deinit_end(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """At the end of a `deinit self` method's body (self live), perhaps
        a near miss: deinit_drop moves a field out of self (`var v =
        self.f^`, the rest of self is destroyed), deinit_move self itself
        (`var v = self^`; v is destroyed with the struct's `__deinit__`, so
        the return doesn't call `_died()`). self isn't used again."""
        var out = List[Int]()
        if self.wants_near(NR_DEINIT_DROP):
            var fields = self.fields_of(ctx.types[0])
            var cands = List[Int]()
            for f in range(len(fields)):
                if not self.trivial(fields[f]):  # (`^` on an Int copies it)
                    cands.append(f)
            if len(cands) > 0 and self.near_chance(data, NR_DEINIT_DROP):
                var f = cands[pick(data, len(cands))]
                ctx.new_statement()
                var place = self.place_expr(ctx, 0, f)
                var text = String(self.exprs[place].text, "^")
                var mv = self.mark_near(
                    self.add(E_FMOVE, 0, fields[f], [place], [], text^)
                )
                var name = String("v", ctx.counter)
                ctx.counter += 1
                ctx.push(name.copy(), fields[f], V_OWNED)
                out.append(
                    self.add_stmt(Stmt(S_VAR, -1, mv, -1, 0, [], [], name^))
                )
                ctx.live[0] = False
                ctx.move_depth[0] = -2
        elif self.near_chance(data, NR_DEINIT_MOVE):
            var st = self.move_stmt(ctx, 0)
            _ = self.mark_near(self.stmts[st].e)
            out.append(st)
            self.died = False
        return out^

    def start_alias(mut self, mut data: ConjectureData, s: Int) raises:
        """For NR_ASSOC, perhaps make struct s the one whose declarations
        and bodies write one of its bindings as `Self.E<t>`."""
        if len(self.structs[s].a_traits) == 0 or not self.near_chance(
            data, NR_ASSOC
        ):
            return
        var i = pick(data, len(self.structs[s].a_traits))
        self.alias_struct = s
        self.alias_saved = self.structs[s].a_types[i]
        self.alias_saved_text = String("Self.E", self.structs[s].a_traits[i])
        self.alias_ty = self.alias_saved
        self.alias_text = self.alias_saved_text
        self.near_made = True

    def plan_impls(mut self, mut data: ConjectureData) raises:
        """Which trait methods each struct implements (the required ones,
        and half the defaults, which it overrides), and what each
        implementation raises: a quarter of those of raising methods raise
        nothing. A raise_impl mutant's (of a method without a default)
        raises what the trait's doesn't allow."""
        var cands = List[Int]()  # (struct * 64 + index)
        for s in range(len(self.structs)):
            var all_traits = self.structs[s].traits.copy()
            if self.structs[s].cond >= 0:
                all_traits.append(self.structs[s].cond)
            # (an extension doesn't get a trait's defaults, #5607: its
            # struct implements them all)
            var ext_only = self.ext_only(s)
            for t in self.closure(all_traits):
                for m in self.traits[t].methods.copy():
                    if (
                        self.methods[m].has_default
                        and not has(ext_only, t)
                        and not data.draw(booleans())
                    ):
                        continue
                    var r = self.methods[m].raise_ty
                    if r != -1 and data.draw(integers(0, 3)) == 0:
                        r = -1
                    # (not overrides of defaults: Mojo ignores one that
                    # raises more, and every call runs the default)
                    if (
                        not self.methods[m].is_static
                        and not self.methods[m].has_default
                        and self.methods[m].self_conv != CONV_DEINIT
                    ):
                        cands.append(s * 64 + len(self.structs[s].impl_plan))
                    self.structs[s].impl_plan.append(m)
                    self.structs[s].impl_raises.append(r)
        if not self.wants(MU_RAISE_IMPL) or len(cands) == 0:
            return
        var c = cands[pick(data, len(cands))]
        var s = c // 64
        var i = c % 64
        var r = self.methods[self.structs[s].impl_plan[i]].raise_ty
        var bad = List[Int]()
        if r != -2:
            bad.append(-2)
        for k in range(self.n_err):
            if k != r:
                bad.append(k)
        self.structs[s].impl_raises[i] = bad[pick(data, len(bad))]
        self.mark_struct = s
        self.mark_impl = i
        self.mutated = True

    def impl_raise(self, s: Int, m: Int) -> Int:
        """What struct s's body of method m raises: an own method's, or its
        implementation's of a trait's."""
        var i = index_of(self.structs[s].impl_plan, m)
        if i >= 0:
            return self.structs[s].impl_raises[i]
        return self.methods[m].raise_ty

    def method_raise(self, m: Int, recv: Int) -> Int:
        """What calling method m on a receiver of type recv raises, to
        Mojo: a struct's implementation's (which may raise nothing), else
        the trait's declaration."""
        if self.methods[m].trait_id < 0 or self.tkind[recv] != STRUCT:
            return self.methods[m].raise_ty
        return self.impl_raise(self.tid[recv], m)

    def draw_bodies(mut self, mut data: ConjectureData) raises:
        self.plan_impls(data)
        self.draw_method_defaults(data)
        # trait defaults
        for m in range(len(self.methods)):
            if self.methods[m].has_default:
                var ctx = self.trait_ctx(m)
                var ret = self.methods[m].ret
                self.methods[m].body = self.gen_body(data, ctx^, ret)
        # trait methods each struct implements: the required ones, and
        # defaults it overrides (impl_plan)
        for s in range(len(self.structs)):
            self.start_alias(data, s)
            for m in self.structs[s].impl_plan.copy():
                # (a gated implementation knows its condition)
                if self.where_text(s, m) != "":
                    self.facts = [self.structs[s].cond_req]
                var ctx = self.struct_ctx(data, s, m)
                var ret = self.body_ret(s, m)
                self.start_body(s, m)
                # (V's `where` is known in its bodies)
                self.vfacts = self.body_keys(s, m)
                var b = self.gen_body(data, ctx^, ret)
                self.vfacts = []
                self.facts = []
                self.structs[s].impl_methods.append(m)
                self.structs[s].impl_bodies.append(b)
            self.alias_ty = -1
        # own methods
        for s in range(len(self.structs)):
            if s == self.alias_struct:
                self.alias_ty = self.alias_saved
            for m in self.structs[s].own.copy():
                var ctx = self.struct_ctx(data, s, m)
                var ret = self.methods[m].ret
                self.start_body(s, m)
                # (its `where` is known in its body, and V's)
                self.vfacts = self.body_keys(s, m)
                self.methods[m].body = self.gen_body(data, ctx^, ret)
                self.vfacts = []
            self.alias_ty = -1
        self.deinit_body = False
        self.died = False
        # the values forwarding pack functions pass, and the arguments of
        # the others' method (declarations: no mutations there)
        for j in range(len(self.packs)):
            var m = self.packs[j].method
            if self.packs[j].callee >= 0 or m < 0:
                continue
            var mutant = self.mutant
            var near = self.near
            self.mutant = -1
            self.near = -1
            var pool = self.type_pool([], len(self.structs))
            var ctx = Ctx([], [], self.packs[j].rank, -1, pool^)
            var margs = List[Int]()
            try:
                var mparams = self.methods[m].params.copy()
                for t in mparams:
                    margs.append(self.gen(data, ctx, t, 3, P_OWNED))
            except err:
                if String(err) != "STUCK":
                    raise err^
                self.packs[j].method = -1
            self.mutant = mutant
            self.near = near
            self.packs[j].margs = margs^
        for j in range(len(self.packs)):
            for i in range(len(self.packs[j].items)):
                if self.packs[j].items[i] != -2:
                    continue
                var mutant = self.mutant
                var near = self.near
                self.mutant = -1
                self.near = -1
                var pool = self.type_pool([], len(self.structs))
                var ctx = Ctx([], [], self.packs[j].rank, -1, pool^)
                var e = -1
                try:
                    e = self.gen(
                        data, ctx, self.packs[j].item_tys[i], 3, P_READ
                    )
                except err:
                    if String(err) != "STUCK":
                        raise err^
                self.mutant = mutant
                self.near = near
                self.packs[j].items[i] = e  # (-1, `*args`, if stuck)
        # functions
        for f in range(len(self.fns)):
            var bounds = self.fns[f].bounds.copy()
            var rank = self.fns[f].rank
            for i in range(len(self.fns[f].wheres)):
                if self.fns[f].wheres[i] >= 0:
                    self.facts.append(i * 64 + self.fns[f].wheres[i])
            var vi = self.vw_fn_index(f)
            for pr in self.fns[f].vwhere:
                self.vfacts.append(Self.prop_key(vi, pr.c, pr.ge, pr.k))
            self.tfacts = []
            self.tfacts_form = []
            for i in range(len(self.fns[f].teq_x)):
                var x = self.fns[f].teq_x[i]
                if x >= 0:
                    var lhs = self.assoc(x, self.intern(PARAM, i, -1))
                    self.tfacts.append(Self.teq_key(lhs, self.fns[f].teq_a[i]))
                    self.tfacts_form.append(self.fns[f].teq_form[i])
            for pr in self.fns[f].asserts:
                var key = Self.prop_key(vi, pr.c, pr.ge, pr.k)
                if not has(self.vfacts, key):
                    self.vfacts_assert.append(key)
            if vi >= 0:
                self.cif_fn = f
            var pool = self.fn_pool(f)
            var ctx = Ctx(bounds^, self.fn_names(f), rank, -1, pool^)
            ctx.raise_ty = self.fns[f].raise_ty
            self.push_params(ctx, self.fns[f].params, self.fns[f].convs, "p")
            # (a parameter of a conditional type its `where` or asserts
            # decide is of that arm's type in the whole body)
            _ = self.refine_ctx(ctx)
            var ret = self.fns[f].ret
            self.conv_body = self.fns[f].conv >= 0
            self.fns[f].body = self.gen_body(data, ctx^, ret)
            self.conv_body = False
            self.facts = []
            self.vfacts = []
            self.vfacts_assert = []
            self.tfacts = []
            self.tfacts_form = []
            self.vnot = []
            self.refined = []
            self.cif_fn = -1
        # entry points
        for _ in range(data.draw(integers(1, 4))):
            var pool = self.type_pool([], len(self.structs))
            var ctx = Ctx([], [], MAX_RANK + 1, -1, pool^)
            for name in ["a", "b", "c"]:
                ctx.push(name, self.int_ty, V_READ)
            self.entries.append(
                self.gen_body(data, ctx^, self.int_ty, BODY_SIZE + 2, True)
            )

    # ---- statements

    def add_stmt(mut self, var s: Stmt) -> Int:
        self.stmts.append(s^)
        return len(self.stmts) - 1

    def gen_block(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        n_max: Int,
        loop: Bool = False,
        keep_moved: Int = -1,
        reinit_in: Int = -1,
        exit: Int = -1,
        pre_moved: Int = -1,
        pre_keep: Bool = False,
    ) raises -> List[Int]:
        """Statements; in a nested block, variables live at its start are
        live at its end (moved ones are reinitialized), and its locals go
        out of scope. For a branch of an `if` with a plan, keep_moved is a
        variable the block moves (unless a statement does) and leaves
        moved, and reinit_in one moved before it that it reinitializes
        (unless a statement does). With exit (S_RETURN, S_BREAK or
        S_CONTINUE), the block ends with that statement (`returning_end`,
        `loop_exit_end`). With pre_moved, a variable live at the start that
        is moved there (by a `while case` test), which the block
        reinitializes like the others, but with pre_keep leaves moved (and
        never assignable)."""
        var n_outer = len(ctx.names)
        var live_at_start = ctx.live.copy()
        var depth_at_start = ctx.move_depth.copy()
        var out = List[Int]()
        var moved = -1
        if pre_moved >= 0:
            ctx.live[pre_moved] = False
            ctx.move_depth[pre_moved] = -2 if pre_keep else ctx.depth
            if pre_keep:
                moved = pre_moved
        var to_use = -1  # a variable moved for a use_moved mutant
        var to_reinit = -1  # a variable moved for a reinit near miss
        var near_ref = -1  # (for ref_reinit, the binding to use after it)
        var n = data.draw(integers(0, n_max))
        var plan_at = -1  # (before which statement the plan acts)
        if keep_moved >= 0 or reinit_in >= 0:
            plan_at = data.draw(integers(0, n))
        for i in range(n):
            if i == plan_at:
                out += self.plan_step(data, ctx, keep_moved, reinit_in)
            var setup = self.setup_movable(ctx)
            if len(setup) > 0 and data.draw(integers(0, MU_ODDS - 1)) == 0:
                # a move for a later `if` (or the body's end) to
                # reinitialize, assignable in this block
                var v = setup[pick(data, len(setup))]
                out.append(self.move_stmt(ctx, v))
                ctx.move_depth[v] = ctx.depth
            # (more often for the hold_set kinds)
            var hodds = MU_ODDS
            if self.wants(MU_HOLD_SET) or self.wants_near(NR_HOLD_SET):
                hodds = 2
            if data.draw(integers(0, hodds - 1)) == 0:
                var places = self.ref_places(ctx)
                if len(places) > 0:
                    var p = places[pick(data, len(places))]
                    out.append(self.ref_stmt(data, ctx, p // 64, p % 64 - 1))
            if self.holder and data.draw(integers(0, hodds - 1)) == 0:
                var hs = self.hset_stmt(data, ctx)
                if hs >= 0:
                    out.append(hs)
            if to_reinit >= 0 and data.draw(booleans()):
                out += self.reinit_stmts(data, ctx, to_reinit, near_ref)
                to_reinit = -1
                near_ref = -1
            if to_reinit < 0 and self.wants_near(NR_REF_REINIT):
                # `ref rN = x` (or x.fK), x moved, reinitialized later in
                # the block, then rN used
                var owned = List[Int]()
                for v in self.owned_vars(ctx, len(ctx.names)):
                    if not ctx.from_tuple[v]:  # (see Ctx.from_tuple)
                        owned.append(v)
                if len(owned) > 0 and self.near_chance(data, NR_REF_REINIT):
                    to_reinit = owned[pick(data, len(owned))]
                    var nf = len(self.fields_of(ctx.types[to_reinit]))
                    var f = data.draw(integers(-1, nf - 1))
                    var rs = self.ref_stmt(data, ctx, to_reinit, f)
                    _ = self.mark_near(self.stmts[rs].e)
                    near_ref = len(ctx.ref_names) - 1
                    out.append(rs)
                    out.append(self.move_stmt(ctx, to_reinit))
            if to_reinit < 0 and self.wants_near(NR_REINIT):
                # move a variable (in a loop, perhaps an outer one), and
                # reinitialize it later in the block
                var owned = self.owned_vars(ctx, len(ctx.names))
                if len(owned) > 0 and self.near_chance(data, NR_REINIT):
                    to_reinit = owned[pick(data, len(owned))]
                    var st = self.move_stmt(ctx, to_reinit)
                    var e = self.stmts[st].e
                    self.exprs[e].text = String(MARK_NEAR, self.exprs[e].text)
                    out.append(st)
            if (
                self.wants_near(NR_DISJOINT)
                or self.wants_near(NR_READ_ALIAS)
                or self.wants_near(NR_MOVE_COPY)
            ):
                out += self.near_call_stmts(data, ctx)
            if self.wants_near(NR_DISCARD_MOVE):
                # `_ = x^`, which leaves x alive, then a use of x
                var owned = self.owned_vars(ctx, len(ctx.names))
                if len(owned) > 0 and self.near_chance(data, NR_DISCARD_MOVE):
                    var v = owned[pick(data, len(owned))]
                    ctx.new_statement()
                    var text = String(ctx.names[v], "^")
                    var e = self.add(E_MOVE, v, ctx.types[v], [], [], text^)
                    out.append(
                        self.add_stmt(
                            Stmt(
                                S_EXPR, -1, self.mark_near(e), -1, 0, [], [], ""
                            )
                        )
                    )
                    var use = self.place_expr(ctx, v, -1)
                    out.append(
                        self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                    )
            if (
                to_use < 0
                and self.wants(MU_USE_MOVED)
                and not self.in_const_if(ctx)
                and data.draw(integers(0, MU_ODDS - 1)) == 0
            ):
                # few variables are moved, so move one (it isn't
                # reinitialized before the block's end); in a loop, a local
                # one (an outer one would make a loop_move mutant too)
                var owned = List[Int]()
                for v in self.owned_vars(ctx, len(ctx.names)):
                    if not loop or v >= n_outer:
                        owned.append(v)
                if len(owned) > 0:
                    to_use = owned[pick(data, len(owned))]
                    out.append(self.move_stmt(ctx, to_use))
            if loop and self.wants(MU_LOOP_MOVE) and not self.in_const_if(ctx):
                # move an outer variable, and don't reinitialize it: the
                # next iteration uses it (the whole loop is marked)
                var outer = self.loop_movable(ctx, n_outer, out)
                if len(outer) > 0 and self.chance(data, MU_LOOP_MOVE):
                    moved = outer[pick(data, len(outer))]
                    out.append(self.loop_move_stmt(data, ctx, moved))
                    self.mutated = True
                    self.loop_mark = ctx.depth
            if loop and self.wants_loop_exit(ctx) and ctx.no_exit == 0:
                out += self.exit_if(data, ctx, -1)
            if (
                self.wants(MU_RET_UNINIT)
                and not self.in_const_if(ctx)
                and ctx.no_exit == 0
            ):
                out += self.exit_if(data, ctx, S_RETURN)
            if self.wants_partial(ctx):
                out += self.partial_stmts(data, ctx)
            out += self.raise_if(data, ctx)
            if self.wants(MU_USE_MOVED) and not self.in_const_if(ctx):
                var dead = self.moved_vars(ctx)
                if len(dead) > 0 and self.chance(data, MU_USE_MOVED):
                    var v = dead[pick(data, len(dead))]
                    var e = self.mark(self.spell(data, ctx, v, -1))
                    out.append(
                        self.add_stmt(Stmt(S_USE, -1, e, -1, 0, [], [], ""))
                    )
            out.append(self.gen_stmt(data, ctx))
        out += self.plan_step(data, ctx, keep_moved, reinit_in)
        if loop and self.wants(MU_LOOP_MOVE) and not self.in_const_if(ctx):
            # no chance was taken: move one last
            var outer = self.loop_movable(ctx, n_outer, out)
            if len(outer) > 0:
                self.chances += 1
                moved = outer[pick(data, len(outer))]
                out.append(self.loop_move_stmt(data, ctx, moved))
                self.mutated = True
                self.loop_mark = ctx.depth
        if to_reinit >= 0:
            out += self.reinit_stmts(data, ctx, to_reinit, near_ref)
        if to_use >= 0 and self.wants(MU_USE_MOVED):
            # no chance was taken after the move
            self.chances += 1
            var e = self.mark(self.spell(data, ctx, to_use, -1))
            out.append(self.add_stmt(Stmt(S_USE, -1, e, -1, 0, [], [], "")))
        if exit >= 0:
            if exit == S_RETURN:
                out += self.returning_end(data, ctx)
            else:
                out += self.loop_exit_end(data, ctx, exit)
            # (the block doesn't fall through: the code after it sees the
            # variables as they were at its start)
            for v in range(n_outer):
                ctx.live[v] = live_at_start[v]
                ctx.move_depth[v] = depth_at_start[v]
            self.span_thaw(ctx, n_outer)
            if ctx.depth > 0:
                ctx.drop_refs(ctx.depth, n_outer)
            ctx.truncate(n_outer)
            return out^
        if ctx.depth > 0:
            # (no moves in the reinitializations: one could move a
            # variable already passed over, which the next iteration uses
            # in a loop's body, and which the next case of a `match`, or an
            # `if`'s other branch, could reinitialize, so that it looks
            # live after the statement)
            ctx.no_move += 1
            for v in range(n_outer):
                if (
                    live_at_start[v]
                    and not ctx.live[v]
                    and v != moved
                    and v != keep_moved
                    and v != self.keep_dead
                ):
                    out.append(self.gen_reinit(data, ctx, v))
            ctx.no_move -= 1
            # (a `while case` body on a variable ends assigning it)
            if loop and ctx.wvar >= 0:
                out.append(self.wreset_stmt(ctx))
        # (a function's body too: its result and the checksum read the
        # Span locals' roots)
        self.span_thaw(ctx, n_outer)
        if ctx.depth > 0:
            ctx.drop_refs(ctx.depth, n_outer)
            ctx.truncate(n_outer)
        return out^

    def near_callees(
        mut self, ctx: Ctx, ctors: Bool, disjoint: Bool = False
    ) -> List[Callee]:
        """What a near miss's call can be: functions that aren't generic,
        methods with a read receiver (argument 0), and with ctors, struct
        constructors. With disjoint, also generic functions (instantiated
        with each choice of conforming types from the pool, up to 64) and
        methods with a `mut self` receiver."""
        var out = List[Callee]()
        for f in range(len(self.fns)):
            # (not raising ones: a near miss's call isn't in a `try`)
            if self.fns[f].rank >= ctx.rank or self.fns[f].raise_ty != -1:
                continue
            var bounds = self.fns[f].bounds.copy()
            if len(bounds) == 0:
                out.append(
                    Callee(
                        C_FN,
                        f,
                        self.fns[f].ret,
                        self.fns[f].params.copy(),
                        self.fns[f].convs.copy(),
                        [],
                    )
                )
                continue
            if not disjoint:
                continue
            var choices = List[List[Int]]()
            var total = 1
            for i in range(len(bounds)):
                choices.append(self.targ_choices(ctx, f, i))
                total *= len(choices[i])
            for c in range(min(total, 64)):
                var targs = List[Int]()
                var r = c
                for i in range(len(bounds)):
                    targs.append(choices[i][r % len(choices[i])])
                    r //= len(choices[i])
                var params = self.subst_all(self.fns[f].params.copy(), targs)
                var ret = self.subst(self.fns[f].ret, targs)
                out.append(
                    Callee(
                        C_FN,
                        f,
                        ret,
                        params^,
                        self.fns[f].convs.copy(),
                        targs^,
                    )
                )
        for r in ctx.pool.copy():
            if self.tkind[r] != STRUCT:
                continue
            for m in self.methods_on(r, ctx.bounds):
                var conv = self.methods[m].self_conv
                if (
                    self.methods[m].is_static
                    or self.is_generic_method(m)
                    or not (
                        conv == CONV_READ or (disjoint and conv == CONV_MUT)
                    )
                    or self.methods[m].rank >= ctx.rank
                    or self.method_raise(m, r) != -1
                ):
                    continue
                var params: List[Int] = [r]
                params += self.method_params(m, r)
                var convs: List[Int] = [conv]
                convs += self.methods[m].convs.copy()
                out.append(
                    Callee(
                        C_METHOD, m, self.method_ret(m, r), params^, convs^, []
                    )
                )
            if ctors:
                var fs = self.fields_of(r)
                out.append(
                    Callee(
                        C_CTOR,
                        r,
                        r,
                        fs.copy(),
                        List[Int](length=len(fs), fill=CONV_VAR),
                        [],
                    )
                )
        return out^

    def call_with(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        c: Callee,
        pos: List[Int],
        fixed: List[Int],
    ) raises -> Int:
        """A call of c whose arguments at pos are fixed (the rest drawn;
        the caller keeps them off the fixed arguments' variables)."""
        var kids = List[Int]()
        var mut_call = has(c.convs, CONV_MUT)
        for n in range(len(c.params)):
            var at = -1
            for q in range(len(pos)):
                if pos[q] == n:
                    at = q
            if at >= 0:
                kids.append(fixed[at])
            elif c.kind == C_METHOD and n == 0:
                kids.append(self.gen(data, ctx, c.params[0], 1, P_READ))
            else:
                kids.append(
                    self.gen_arg(
                        data, ctx, c.params[n], c.convs[n], 1, mut_call
                    )
                )
        if c.kind == C_FN:
            var text = self.fns[c.id].name
            if len(c.tys) > 0:
                text += "["
                for i in range(len(c.tys)):
                    if i > 0:
                        text += ", "
                    text += self.cty(c.tys[i], ctx)
                text += "]"
            text += String("(", self.args_text(kids, 0), ")")
            return self.add(E_CALL, c.id, c.ret, kids^, c.tys.copy(), text^)
        if c.kind == C_CTOR:
            kids = self.where_copies(kids)
            var text = String(
                self.cty(c.id, ctx), "(", self.args_text(kids, 0), ")"
            )
            return self.add(E_NEW, 0, c.id, kids^, [], text^)
        var text = String(
            self.exprs[kids[0]].text,
            ".",
            self.methods[c.id].name,
            "(",
            self.args_text(kids, 1),
            ")",
        )
        return self.add(E_METHOD, c.id, c.ret, kids^, [], text^)

    def near_var(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        kinds: List[Int],
        mut out: List[Int],
    ) raises -> Int:
        """A live variable of type ty and one of these kinds, half the time
        one already there, else a new local (`var vN = e`, added to out)."""
        var vs = List[Int]()
        for v in range(len(ctx.names)):
            if ctx.live[v] and ctx.types[v] == ty and has(kinds, ctx.kinds[v]):
                vs.append(v)
        if len(vs) > 0 and data.draw(booleans()):
            return vs[pick(data, len(vs))]
        ctx.new_statement()
        var init = self.gen(data, ctx, ty, BODY_SIZE - 1, P_OWNED, False, True)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        var v = len(ctx.names)
        ctx.push(name.copy(), ty, V_OWNED)
        out.append(self.add_stmt(Stmt(S_VAR, -1, init, -1, 0, [], [], name^)))
        return v

    def near_call_stmts(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """For a disjoint, read_alias or move_copy near miss, perhaps a
        statement `_ = call` built for it, after `var v = ...` if no
        variable fits. The calls, variables and types such a near miss
        needs meet too seldom to wait for them:
        - disjoint: `g(..., v.f, ..., v.g, ...)`, with a `mut` parameter
          and another one, `mut` or read, given two fields of v (g may
          be generic, or a method with `v.f` its `mut self` receiver);
        - read_alias: `g(..., x, ..., x or x.f, ...)` for two read
          parameters, neither an Int (an Int is passed by value);
        - move_copy: `g(..., x^, ..., e, ...)` with e a value made from x
          (`x.copy()`, `x.f.copy()`, or an Int field `x.f`) for a later
          parameter that isn't `mut`.
        The other arguments don't use v (or x). None if there is no such
        call or the chance isn't taken."""
        var out = List[Int]()
        var cs = self.near_callees(
            ctx, self.near == NR_MOVE_COPY, self.near == NR_DISJOINT
        )
        # candidates: callee, i, j, and (type, field a, field b) packed
        var c_k = List[Int]()
        var c_ij = List[Int]()
        var c_t = List[Int]()
        for k in range(len(cs)):
            ref ps = cs[k].params
            ref cv = cs[k].convs
            for i in range(len(ps)):
                for j in range(len(ps)):
                    if i == j:
                        continue
                    if self.near == NR_DISJOINT:
                        if cv[i] != CONV_MUT or cv[j] == CONV_VAR:
                            continue
                        if (
                            cs[k].kind == C_METHOD
                            and cv[0] == CONV_MUT
                            and i != 0
                            and j != 0
                        ):
                            continue  # (a `mut self` receiver is one of them)
                        for t in ctx.pool.copy():
                            if self.tkind[t] != STRUCT:
                                continue
                            var fs = self.fields_of(t)
                            for a in range(len(fs)):
                                for b in range(len(fs)):
                                    if (
                                        a != b
                                        and fs[a] == ps[i]
                                        and fs[b] == ps[j]
                                    ):
                                        c_k.append(k)
                                        c_ij.append(i * 64 + j)
                                        c_t.append(t * 4096 + a * 64 + b)
                    elif self.near == NR_READ_ALIAS:
                        if (
                            cv[i] != CONV_READ
                            or cv[j] != CONV_READ
                            or ps[i] == self.int_ty
                            or ps[j] == self.int_ty
                            or not has(ctx.pool, ps[i])
                        ):
                            continue
                        if ps[j] == ps[i]:
                            c_k.append(k)
                            c_ij.append(i * 64 + j)
                            c_t.append(ps[i] * 4096 + 63)
                        var fs = self.fields_of(ps[i])
                        for f in range(len(fs)):
                            if fs[f] == ps[j]:
                                c_k.append(k)
                                c_ij.append(i * 64 + j)
                                c_t.append(ps[i] * 4096 + f)
                    else:  # NR_MOVE_COPY
                        if (
                            j < i
                            or cv[i] != CONV_VAR
                            or cv[j] == CONV_MUT
                            or ps[i] == self.int_ty
                            or not has(ctx.pool, ps[i])
                        ):
                            continue
                        var copyable = (
                            ps[j] == self.int_ty
                            or self.cap_of(ps[j], ctx.bounds) >= CAP_C
                        )
                        if not copyable:
                            continue
                        if ps[j] == ps[i]:
                            c_k.append(k)
                            c_ij.append(i * 64 + j)
                            c_t.append(ps[i] * 4096 + 63)
                        var fs = self.fields_of(ps[i])
                        for f in range(len(fs)):
                            if fs[f] == ps[j]:
                                c_k.append(k)
                                c_ij.append(i * 64 + j)
                                c_t.append(ps[i] * 4096 + f)
        if len(c_k) == 0 or not self.near_chance(data, self.near):
            return out^
        var n = pick(data, len(c_k))
        ref c = cs[c_k[n]]
        var i = c_ij[n] // 64
        var j = c_ij[n] % 64
        var t = c_t[n] // 4096
        var fa = (c_t[n] // 64) % 64
        var fb = c_t[n] % 64
        var saved = ctx.copy()
        var state = self.mutation_state()
        var n_out = 0
        try:
            var fixed = List[Int]()
            var v: Int
            if self.near == NR_DISJOINT:
                v = self.near_var(data, ctx, t, [V_OWNED, V_MUT], out)
                n_out = len(out)
                saved = ctx.copy()  # (the new local stays if the call is stuck)
                state = self.mutation_state()
                ctx.new_statement()
                ctx.taken = [v * 64 + fa + 1, v * 64 + fb + 1]
                fixed.append(self.place_expr(ctx, v, fa))
                fixed.append(self.mark_near(self.place_expr(ctx, v, fb)))
            elif self.near == NR_READ_ALIAS:
                v = self.near_var(data, ctx, t, [V_OWNED, V_MUT, V_READ], out)
                n_out = len(out)
                saved = ctx.copy()  # (the new local stays if the call is stuck)
                state = self.mutation_state()
                ctx.new_statement()
                fixed.append(self.place_expr(ctx, v, -1))
                var f = -1 if fb == 63 else fb
                fixed.append(self.mark_near(self.place_expr(ctx, v, f)))
            else:
                v = self.near_var(data, ctx, t, [V_OWNED], out)
                n_out = len(out)
                saved = ctx.copy()  # (the new local stays if the call is stuck)
                state = self.mutation_state()
                ctx.new_statement()
                var text = String(ctx.names[v], "^")
                fixed.append(self.add(E_MOVE, v, t, [], [], text^))
                var f = -1 if fb == 63 else fb
                var e = self.place_expr(ctx, v, f)
                if c.params[j] != self.int_ty:
                    var ctext = String(self.exprs[e].text, ".copy()")
                    e = self.add(E_COPY, 0, c.params[j], [e], [], ctext^)
                fixed.append(self.mark_near(e))
            # nothing else in the call may use v
            ctx.excl[v] = True
            self.exclude_aliases(ctx, v)
            ctx.touched[v] = True
            var call = self.call_with(data, ctx, c, [i, j], fixed)
            if self.near == NR_MOVE_COPY:
                ctx.live[v] = False
                ctx.move_depth[v] = ctx.depth
            out.append(
                self.add_stmt(Stmt(S_EXPR, -1, call, -1, 0, [], [], String()))
            )
            return out^
        except err:
            if String(err) != "STUCK":
                raise err^
            # drop the call (a new local stays)
            ctx = saved^
            self.restore_mutation(state)
            while len(out) > n_out:
                _ = out.pop()
            return out^

    def reinit_stmts(
        mut self, mut data: ConjectureData, mut ctx: Ctx, v: Int, b: Int
    ) raises -> List[Int]:
        """For a reinit near miss: `v = e` for the moved variable v, then a
        use of it, or (ref_reinit) of binding b to it."""
        ctx.new_statement()
        var st = self.gen_reinit(data, ctx, v)
        _ = self.mark_near(self.stmts[st].target)
        var use: Int
        if b >= 0:
            use = self.place_expr(ctx, v, ctx.ref_field[b])
            self.exprs[use].text = String(MARK_NEAR, ctx.ref_names[b])
            self.exprs[use].tys = [1]
        else:
            use = self.place_expr(ctx, v, -1)
        return [st, self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))]

    def returning_end(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """The end of a block with an early return: `p = e` for each `mut`
        argument still moved (a ret_uninit mutant leaves one moved, moving
        it here if it's live, and marks the `return`), then `return e`.
        A mut_uninit mutant's argument, if it's still moved here, stays
        moved and the `return` is marked: Mojo reports it there (and a
        block that returns leaves it as it was before the block, perhaps
        live, so the body's marked return can be valid)."""
        var out = List[Int]()
        var left = -1
        if self.keep_dead >= 0 and not ctx.live[self.keep_dead]:
            left = self.keep_dead
        elif self.wants(MU_RET_UNINIT) and not self.in_const_if(ctx):
            var cands = List[Int]()
            for v in range(len(ctx.names)):
                if (
                    ctx.kinds[v] == V_MUT
                    and ctx.alias_of[v] < 0
                    and not self.trivial(ctx.types[v])
                    and not self.is_deinit_self(v)
                ):
                    cands.append(v)
            if len(cands) > 0 and self.chance(data, MU_RET_UNINIT):
                self.mutated = True
                left = cands[pick(data, len(cands))]
                if ctx.live[left]:
                    out.append(self.move_stmt(ctx, left))
        # (also one a `try` or `comptime if` made read-only for a while)
        for v in range(len(ctx.names)):
            if (
                (ctx.kinds[v] == V_MUT or ctx.was_mut[v])
                and not ctx.live[v]
                and v != left
            ):
                out.append(self.gen_reinit(data, ctx, v))
        ctx.new_statement()
        var e = self.gen_ret(data, ctx, ctx.ret, BODY_SIZE - 1)
        if left >= 0:
            e = self.mark(e)
        # (op 1: `_died()` first)
        out.append(
            self.add_stmt(Stmt(S_RETURN, -1, e, -1, Int(self.died), [], [], ""))
        )
        return out^

    def loop_exit_end(
        mut self, mut data: ConjectureData, mut ctx: Ctx, exit: Int
    ) raises -> List[Int]:
        """The end of a block in a loop that ends with `break` or
        `continue`: `v = e` for each variable from outside the loop live at
        the start of its body and moved since, then the statement. Before a
        `break`, a break_moved mutant or loop_exit near miss moves one
        (`ctx.break_var`), left moved; before a `continue`, a loop_exit near
        miss moves one, reinitialized with the others."""
        var out = List[Int]()
        var bv = -1
        var mutant = (
            exit == S_BREAK
            and self.wants(MU_BREAK_MOVED)
            and not self.in_const_if(ctx)
        )
        if mutant or self.wants_near(NR_LOOP_EXIT):
            # (a mutant's variable isn't used again by an enclosing loop:
            # its next iteration's error could come first)
            var lo = ctx.parent_base if mutant else 0
            var cands = List[Int]()
            for v in self.owned_vars(ctx, ctx.loop_base):
                if v >= lo and ctx.loop_live[v]:
                    cands.append(v)
            var take = len(cands) > 0 and (
                self.chance(
                    data, MU_BREAK_MOVED
                ) if mutant else self.near_chance(data, NR_LOOP_EXIT)
            )
            if take:
                var v = cands[pick(data, len(cands))]
                var st = self.move_stmt(ctx, v)
                if mutant:
                    self.mutated = True
                else:
                    _ = self.mark_near(self.stmts[st].e)
                out.append(st)
                if exit == S_BREAK:
                    bv = v
                    ctx.break_var = v
        # (no moves in the reinitializations: one could move a variable
        # already passed over, which the loop or the code after it uses)
        ctx.no_move += 1
        for v in range(ctx.loop_base):
            if ctx.loop_live[v] and not ctx.live[v] and v != bv:
                out.append(self.gen_reinit(data, ctx, v))
        ctx.no_move -= 1
        # (not before a `break`: the loop ends anyway, and a variable
        # moved for break_moved or loop_exit stays moved)
        if ctx.wvar >= 0 and exit == S_CONTINUE:
            out.append(self.wreset_stmt(ctx))
        out.append(self.add_stmt(Stmt(exit, -1, -1, -1, 0, [], [], "")))
        return out^

    def wreset_stmt(mut self, mut ctx: Ctx) -> Int:
        """`v = (A if iN < k else B)` for the variable of the `while case`
        whose body this is (see wcase_clause)."""
        ctx.new_statement()
        var target = self.place_expr(ctx, ctx.wvar, -1)
        return self.add_stmt(
            Stmt(S_ASSIGN, target, ctx.wreset, -1, 0, [], [], String())
        )

    def wants_loop_exit(self, ctx: Ctx) -> Bool:
        """Whether a break_moved mutant or loop_exit near miss can still be
        made here."""
        return (
            self.wants(MU_BREAK_MOVED) and not self.in_const_if(ctx)
        ) or self.wants_near(NR_LOOP_EXIT)

    def exit_if(
        mut self, mut data: ConjectureData, mut ctx: Ctx, kind: Int
    ) raises -> List[Int]:
        """A chance for break_moved and loop_exit (kind -1: in a loop's
        body, `if i == k:` on the loop variable i, ending with `break` or
        `continue` after a move, `loop_exit_end`), or for ret_uninit (kind
        S_RETURN: an `if` on a condition that isn't constant, ending with
        an early return, `returning_end`). Nothing if the chance isn't
        taken."""
        var state = self.mutation_state()
        ctx.new_statement()
        var exit = kind
        var x: Int
        var y: Int
        if exit < 0:
            exit = S_BREAK
            if not self.wants(MU_BREAK_MOVED) and data.draw(booleans()):
                exit = S_CONTINUE
            var lv = ctx.loop_base  # (the loop variable)
            var k = data.draw(integers(0, 2))
            y = self.add(E_LIT, k, self.int_ty, [], [], String(k))
            if ctx.types[lv] == self.int_ty:
                x = self.add(E_VAR, lv, self.int_ty, [], [], ctx.names[lv])
            else:
                # (an Optional's payload: an Int of the body)
                x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
                if self.is_const(x):
                    self.restore_mutation(state)
                    return []
        else:
            x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            y = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            if self.is_const(x) and self.is_const(y):
                # (a type mutant in x or y, dropped with them, is undone)
                self.restore_mutation(state)
                return []
        var op = pick(data, comptime (len(CMP_OPS)))
        var n = len(ctx.names)
        var live = ctx.live.copy()
        var depths = ctx.move_depth.copy()
        ctx.depth += 1
        var then: List[Int]
        if exit == S_RETURN:
            then = self.returning_end(data, ctx)
        else:
            then = self.loop_exit_end(data, ctx, exit)
        ctx.depth -= 1
        ctx.truncate(n)
        ctx.live = live^
        ctx.move_depth = depths^
        if self.mutation_state() == state:
            return []
        return [self.add_stmt(Stmt(S_IF, -1, x, y, op, then^, [], String()))]

    def wants_partial(self, ctx: Ctx) -> Bool:
        """Whether a partial kind can still be made here (a mutant not in
        a constant `if`)."""
        return (
            self.wants(MU_PARTIAL_USE) and not self.in_const_if(ctx)
        ) or self.wants_near(NR_PARTIAL_MOVE)

    def partial_stmts(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """A chance for the partial kinds: `var vN = x.f^` for a live owned
        or `mut` x and a field f that isn't an Int (a mutant's x is
        declared in the innermost loop body, if any), then:
        - partial_use: `_use(x)` or `_use(x.f)`, both lines marked;
        - partial_move: up to two statements that don't use x (and don't
          exit), `x.f = e` (or an `if` that does it in both branches),
          and a use of x."""
        var mutant = self.mutant == MU_PARTIAL_USE
        var cands = List[Int]()  # v * 64 + f
        for v in range(len(ctx.names)):
            var k = ctx.kinds[v]
            if (
                not ctx.live[v]
                or (k != V_OWNED and k != V_MUT)
                or ctx.alias_of[v] >= 0
            ):
                continue
            if mutant and v < ctx.loop_base:
                continue
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                # (its reassignment is a field's: see lf_blocked)
                if not self.trivial(fs[f]) and not self.lf_blocked(
                    ctx, self.lf_key(ctx, v, f)
                ):
                    cands.append(v * 64 + f)
        if len(cands) == 0:
            return []
        if mutant:
            if not self.chance(data, self.mutant):
                return []
            self.mutated = True
        elif not self.near_chance(data, NR_PARTIAL_MOVE):
            return []
        var c = cands[pick(data, len(cands))]
        var v = c // 64
        var f = c % 64
        var fty = self.fields_of(ctx.types[v])[f]
        ctx.new_statement()
        var place = self.place_expr(ctx, v, f)
        var text = String(self.exprs[place].text, "^")
        var mv = self.add(E_FMOVE, 0, fty, [place], [], text^)
        if mutant:
            mv = self.mark(mv)
        else:
            mv = self.mark_near(mv)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(name.copy(), fty, V_OWNED)
        var out: List[Int] = [
            self.add_stmt(Stmt(S_VAR, -1, mv, -1, 0, [], [], name^))
        ]
        ctx.live[v] = False  # (nothing uses or assigns x meanwhile)
        ctx.move_depth[v] = -2
        if self.mutant == MU_PARTIAL_USE:
            ctx.new_statement()
            var use = self.mark(
                self.place_expr(ctx, v, f if data.draw(booleans()) else -1)
            )
            out.append(self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], "")))
            return out^
        ctx.no_exit += 1
        var exit_catch = ctx.exit_catch
        ctx.exit_catch = ctx.catching
        var region_loops = ctx.region_loops
        if getenv("DECL_FUZZ_NO_PARTIAL_LOOP_WORKAROUND") == "":
            # Mojo rejects the move ("cannot be consumed, because 'x' is
            # used later") when a loop nested in another loop comes before
            # the reassignment (modular/modular#7787): no nested loops here
            ctx.region_loops = ctx.in_loop
        for _ in range(data.draw(integers(0, 2))):
            out.append(self.gen_stmt(data, ctx))
        ctx.region_loops = region_loops
        ctx.new_statement()
        # (the reassignment's value is still in the region: a raise there
        # would leave the variable partly moved)
        if data.draw(integers(0, 2)) == 0:
            var op = pick(data, comptime (len(CMP_OPS)))
            var x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            var y = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            var branches = List[Int]()
            for _ in range(2):
                ctx.new_statement()
                var e = self.gen_typed(data, ctx, fty, BODY_SIZE - 2, P_OWNED)
                var target = self.place_expr(ctx, v, f)
                branches.append(
                    self.add_stmt(Stmt(S_ASSIGN, target, e, -1, 0, [], [], ""))
                )
            out.append(
                self.add_stmt(
                    Stmt(S_IF, -1, x, y, op, [branches[0]], [branches[1]], "")
                )
            )
        else:
            var e = self.gen_typed(data, ctx, fty, BODY_SIZE - 2, P_OWNED)
            var target = self.place_expr(ctx, v, f)
            out.append(
                self.add_stmt(Stmt(S_ASSIGN, target, e, -1, 0, [], [], ""))
            )
        self.lf_note(ctx, self.lf_key(ctx, v, f))
        ctx.no_exit -= 1
        ctx.exit_catch = exit_catch
        ctx.live[v] = True
        ctx.move_depth[v] = -1
        ctx.new_statement()
        var use = self.place_expr(ctx, v, -1)
        out.append(self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], "")))
        return out^

    def loop_move_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx, v: Int
    ) raises -> Int:
        """For a loop_move mutant in a loop's body: `var vN = v^`, or
        `if i == k: var vN = v^` (perhaps then `continue`) on the loop
        variable i. Either way, v stays moved."""
        var lv = ctx.loop_base  # (the loop variable)
        if data.draw(booleans()) or ctx.types[lv] != self.int_ty:
            return self.move_stmt(ctx, v)
        ctx.new_statement()
        var x = self.add(E_VAR, lv, self.int_ty, [], [], ctx.names[lv])
        var k = data.draw(integers(0, 2))
        var y = self.add(E_LIT, k, self.int_ty, [], [], String(k))
        var op = pick(data, comptime (len(CMP_OPS)))
        var n = len(ctx.names)
        ctx.depth += 1
        var then: List[Int] = [self.move_stmt(ctx, v)]
        if data.draw(booleans()):
            then.append(
                self.add_stmt(Stmt(S_CONTINUE, -1, -1, -1, 0, [], [], ""))
            )
        ctx.depth -= 1
        ctx.truncate(n)
        return self.add_stmt(Stmt(S_IF, -1, x, y, op, then^, [], String()))

    def draw_exit(
        mut self,
        mut data: ConjectureData,
        ctx: Ctx,
        const_cond: Bool,
        mode: Int,
        br: Int,
    ) raises -> List[Int]:
        """Which branch of the `if` being drawn (BR_THEN or BR_ELSE) ends
        with an exit, and which (S_RETURN, or in a loop S_BREAK or
        S_CONTINUE); empty for none. Not in an `if` with a constant
        condition (Mojo would drop the code after it, and so its errors).
        With a plan (mode, br), a mutant's continuing branch is one that
        leaves the variable moved; an early_return near miss's returning
        branch is."""
        if ctx.ret < 0 or const_cond or ctx.no_exit > 0:
            return []
        var mutant_plan = mode >= 0 and (
            self.mutant == MU_MAYBE_MOVED
            or self.mutant == MU_MUT_UNINIT
            or self.mutant == MU_UNINIT
        )
        if mode >= 0 and self.near == NR_EARLY_RETURN:
            return [br if mode == PLAN_MOVE else 1 - br, S_RETURN]
        var loop_kind = ctx.in_loop > 0 and (
            self.wants(MU_BREAK_MOVED) or self.wants_near(NR_LOOP_EXIT)
        )
        var often = (
            self.wants(MU_RET_UNINIT)
            or self.wants_near(NR_EARLY_RETURN)
            or loop_kind
        )
        if data.draw(integers(0, 1 if often else 5)) != 0:
            return []
        var r = pick(data, 2)
        if mutant_plan and br != BR_BOTH:
            r = 1 - br if mode == PLAN_MOVE else br
        var exit = S_RETURN
        if ctx.in_loop > 0:
            if self.wants(MU_BREAK_MOVED):
                exit = S_BREAK
            elif self.wants_near(NR_LOOP_EXIT):
                exit = S_BREAK if data.draw(booleans()) else S_CONTINUE
            elif not self.wants(MU_RET_UNINIT):
                exit = [S_RETURN, S_BREAK, S_CONTINUE][pick(data, 3)]
        return [r, exit]

    def plan_step(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        keep_moved: Int,
        reinit_in: Int,
    ) raises -> List[Int]:
        """In a branch with a plan: moves keep_moved if it's live (leaving
        it unassignable in the block), or reinitializes reinit_in if it's
        moved."""
        var out = List[Int]()
        if keep_moved >= 0 and ctx.live[keep_moved]:
            out.append(self.move_stmt(ctx, keep_moved))
        if reinit_in >= 0 and not ctx.live[reinit_in]:
            if (
                self.mutant == MU_UNINIT or self.near == NR_DEFERRED
            ) and data.draw(integers(0, 2)) == 0:
                out.append(self.nested_reinit(data, ctx, reinit_in))
            else:
                out.append(self.gen_reinit(data, ctx, reinit_in))
        return out^

    def wants_path(self) -> Bool:
        """Whether a path kind (a mutant or near miss made by an `if`'s
        plan) is still to be made."""
        return (
            self.wants(MU_MAYBE_MOVED)
            or self.wants(MU_MUT_UNINIT)
            or self.wants_near(NR_MAYBE_MOVED)
            or self.wants_near(NR_REINIT_PATHS)
            or self.wants_near(NR_MUT_REINIT)
            or self.wants_deferred()
            or self.wants_near(NR_EARLY_RETURN)
        )

    def wants_deferred(self) -> Bool:
        """Whether a deferred kind (uninit, deferred) is still to be
        made."""
        return self.wants(MU_UNINIT) or self.wants_near(NR_DEFERRED)

    def deferred_chance(
        mut self, mut data: ConjectureData, ctx: Ctx
    ) raises -> Bool:
        """Whether to make the deferred kind here (an uninit mutant is
        made, and so counts as made, only outside constant `if`s)."""
        if self.wants(MU_UNINIT):
            if self.in_const_if(ctx) or not self.chance(data, MU_UNINIT):
                return False
            self.mutated = True
            return True
        return self.near_chance(data, NR_DEFERRED)

    def decl_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx, near: Bool
    ) raises -> Int:
        """`var vN: T`, a variable declared without a value: moved, and
        assignable in this block. With near, marked as the near miss."""
        var ty = self.draw_type(data, ctx.pool)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        var text = String(
            MARK_NEAR if near else "", name, ": ", self.cty(ty, ctx)
        )
        if near:
            self.near_made = True
        ctx.push(name^, ty, V_OWNED)
        var v = len(ctx.names) - 1
        ctx.live[v] = False
        ctx.move_depth[v] = ctx.depth
        return self.add_stmt(Stmt(S_VAR, -1, -1, -1, 0, [], [], text^))

    def nested_reinit(
        mut self, mut data: ConjectureData, mut ctx: Ctx, v: Int
    ) raises -> Int:
        """`if c: v = e1 else: v = e2`, for the moved variable v."""
        ctx.new_statement()
        var op = pick(data, comptime (len(CMP_OPS)))
        var x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        var y = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        ctx.depth += 1
        var a = self.gen_reinit(data, ctx, v)
        ctx.live[v] = False
        var b = self.gen_reinit(data, ctx, v)
        ctx.depth -= 1
        return self.add_stmt(Stmt(S_IF, -1, x, y, op, [a], [b], String()))

    def setup_movable(self, ctx: Ctx) -> List[Int]:
        """The variables the path kinds may move ahead of an `if` that
        reinitializes them (or of the body's end): live owned ones for
        maybe_moved and reinit_paths, live `mut` ones for mut_uninit and
        mut_reinit, none for other kinds. Not Ints (`^` on an Int has no
        effect)."""
        var owned = (
            self.wants(MU_MAYBE_MOVED)
            or self.wants_near(NR_REINIT_PATHS)
            or self.wants_near(NR_EARLY_RETURN)
        )
        var muts = (
            self.wants(MU_MUT_UNINIT)
            or self.wants_near(NR_MUT_REINIT)
            or self.wants(MU_RET_UNINIT)
            or self.wants_near(NR_EARLY_RETURN)
        )
        var out = List[Int]()
        if not owned and not muts:
            return out^
        for v in range(len(ctx.names)):
            if (
                not ctx.live[v]
                or self.trivial(ctx.types[v])
                or self.tuple_bound(ctx, v)
            ):
                continue
            var k = ctx.kinds[v]
            if (
                (owned and k == V_OWNED) or (muts and k == V_MUT)
            ) and ctx.alias_of[v] < 0:
                out.append(v)
        return out^

    def draw_plan(
        mut self, mut data: ConjectureData, ctx: Ctx, x: Int, y: Int
    ) raises -> List[Int]:
        """For a path kind, perhaps a plan for the `if` being drawn, with
        condition operands x and y: [variable, PLAN_*, BR_*, PRE_*], and
        the mutant or near miss counts as made; empty if there is none or
        the chance isn't taken. With PRE_MOVE, a live variable that the
        condition doesn't use is moved just before the `if`, for its
        branches to reinitialize; with PRE_DECL (the deferred kinds), the
        variable (-1 here) is a new one declared without a value. A
        mutant's `if` isn't in a loop that uses the variable again (the
        next iteration's error could come first), and neither it nor an
        `if` around it has a constant condition (Mojo drops the dead
        branch first)."""
        var mutant = (
            self.wants(MU_MAYBE_MOVED)
            or self.wants(MU_MUT_UNINIT)
            or self.wants(MU_UNINIT)
        )
        if not mutant and not self.wants_path():
            return []
        var const_cond = self.const_cmp(x, y)
        if mutant and (const_cond or self.in_const_if(ctx)):
            return []
        if self.wants_near(NR_EARLY_RETURN) and (ctx.ret < 0 or const_cond):
            return []
        if self.wants_deferred():
            if not self.deferred_chance(data, ctx):
                return []
            # (a mutant assigns in one branch: both would be valid)
            return [-1, PLAN_REINIT, pick(data, 2 if mutant else 3), PRE_DECL]
        var cands = List[Int]()  # v * 4 + PLAN_* + 2 * premove
        for v in range(len(ctx.names)):
            if (
                self.trivial(ctx.types[v])
                or v == self.keep_dead
                or self.tuple_bound(ctx, v)
            ):
                continue
            if mutant and (v < ctx.loop_base or self.is_deinit_self(v)):
                continue
            var k = ctx.kinds[v]
            var kind_ok: Bool
            if self.mutant == MU_MAYBE_MOVED or self.near == NR_REINIT_PATHS:
                kind_ok = k == V_OWNED
            elif self.near == NR_MAYBE_MOVED or self.near == NR_EARLY_RETURN:
                kind_ok = k == V_OWNED or k == V_MUT
            else:  # mut_uninit, mut_reinit
                kind_ok = k == V_MUT
            if not kind_ok or ctx.alias_of[v] >= 0:
                continue
            if ctx.live[v]:
                if self.near != NR_REINIT_PATHS:
                    cands.append(v * 4 + PLAN_MOVE)
                if (
                    self.near != NR_MAYBE_MOVED
                    and not self.uses_var(x, v)
                    and not self.uses_var(y, v)
                ):
                    cands.append(v * 4 + PLAN_REINIT + 2)
            elif ctx.move_depth[v] == ctx.depth:  # (moved in this block)
                if self.near != NR_MAYBE_MOVED:
                    cands.append(v * 4 + PLAN_REINIT)
        if len(cands) == 0:
            return []
        if mutant:
            if not self.chance(data, self.mutant):
                return []
            self.mutated = True
        elif not self.near_chance(data, self.near):
            return []
        var c = cands[pick(data, len(cands))]
        var mode = c % 2
        # (a mutant reinitializes in one branch: both would be valid; an
        # early_return near miss acts in the branch that returns, or in
        # the other)
        var one = (mode == PLAN_REINIT and mutant) or (
            self.near == NR_EARLY_RETURN
        )
        var br = pick(data, 2 if one else 3)
        return [c // 4, mode, br, (c // 2) % 2]

    def finish_plan(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        pre: Int,
        st: Int,
        v: Int,
        mode: Int,
        all_init: Bool,
    ) raises -> Int:
        """After the `if` st with a plan for v (and the move pre before it,
        or -1), where all_init says whether both branches left v live (a
        plan to reinitialize may be undone: a block's last statements,
        reinitializing others, can move v again): v's state, and what
        follows the `if` (in an S_USE group with them):
        - maybe_moved, uninit mutants: a use of v (marked);
        - mut_uninit mutant: nothing, and v stays moved to the return;
        - maybe_moved near miss: perhaps `v = e` and a use;
        - deferred near miss: as reinit_paths, but perhaps neither when
          a branch left v unassigned;
        - reinit_paths, mut_reinit: `v = e` unless both branches
          reinitialized v, then a use."""
        ctx.live[v] = all_init
        ctx.move_depth[v] = -1 if all_init else ctx.depth
        var group = List[Int]()
        if pre >= 0:
            group.append(pre)
        group.append(st)
        if self.mutant == MU_MUT_UNINIT:
            ctx.move_depth[v] = -2
            self.keep_dead = v
            if pre < 0:
                return st
            return self.add_stmt(
                Stmt(S_USE, -1, -1, -1, 0, group^, [], String())
            )
        if self.mutant == MU_MAYBE_MOVED or self.mutant == MU_UNINIT:
            ctx.move_depth[v] = -2
            ctx.new_statement()
            var use = self.mark(self.place_expr(ctx, v, -1))
            group.append(self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], "")))
        else:
            var reinit = not all_init
            if self.near == NR_MAYBE_MOVED:
                reinit = data.draw(booleans())
            elif self.near == NR_MUT_REINIT and mode == PLAN_MOVE:
                reinit = False  # (later, or at the body's end)
            elif self.near == NR_DEFERRED and reinit:
                reinit = data.draw(booleans())
            if reinit:
                group.append(self.gen_reinit(data, ctx, v))
            if ctx.live[v]:
                var use = self.place_expr(ctx, v, -1)
                group.append(
                    self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                )
        if len(group) == 1:
            return st
        return self.add_stmt(Stmt(S_USE, -1, -1, -1, 0, group^, [], String()))

    def owned_vars(self, ctx: Ctx, n: Int) -> List[Int]:
        """The live owned variables among the first n, except Ints (`^` on
        an Int has no effect)."""
        var out = List[Int]()
        for v in range(n):
            if (
                ctx.kinds[v] == V_OWNED
                and ctx.live[v]
                and not self.trivial(ctx.types[v])
                and not self.tuple_bound(ctx, v)
            ):
                out.append(v)
        return out^

    def trivial(self, t: Int) -> Bool:
        """Whether t is a trivial register type, which `^` copies (Mojo:
        "transfer from a value of trivial register type ... has no
        effect"): Int, and the program's own enums (not a union, even an
        ImplicitlyCopyable one of Ints)."""
        return t == self.int_ty or (
            self.tkind[t] == SUM and self.sum_enum[self.tid[t]]
        )

    def tuple_bound(self, ctx: Ctx, v: Int) -> Bool:
        """Whether v was bound out of a temporary tuple by a pattern (and
        the workaround applies): see Ctx.from_tuple."""
        return (
            ctx.from_tuple[v]
            and getenv("DECL_FUZZ_NO_TUPLE_VAR_WORKAROUND") == ""
        )

    def loop_movable(
        self, ctx: Ctx, n_outer: Int, body: List[Int]
    ) -> List[Int]:
        """The outer variables a loop_move mutant can move after the
        statements `body` of a loop body: not ones these assign (that
        would reinitialize them on every iteration), nor the loop's own
        variable (a `for var bN in o:` name is new on every iteration),
        nor a `while case` loop's subject, which its body assigns at its
        end (Ctx.wvar)."""
        var out = List[Int]()
        for v in self.owned_vars(ctx, n_outer):
            if (
                v < ctx.loop_base
                and v != ctx.wvar
                and not self.assigns(body, v)
            ):
                out.append(v)
        return out^

    def assigns(self, stmts: List[Int], v: Int) -> Bool:
        """Whether some statement in stmts, or nested in one, assigns the
        whole variable v."""
        for i in stmts:
            ref st = self.stmts[i]
            if st.kind == S_ASSIGN:
                ref t = self.exprs[st.target]
                if t.kind == E_VAR and t.a == v:
                    return True
            if self.assigns(st.body, v) or self.assigns(st.orelse, v):
                return True
        return False

    def move_stmt(mut self, mut ctx: Ctx, v: Int) -> Int:
        """`var vN = v^`, leaving v moved and not assignable, so that it
        stays moved until the end of the block."""
        ctx.new_statement()
        var ty = ctx.types[v]
        var e = self.add(E_MOVE, v, ty, [], [], String(ctx.names[v], "^"))
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(name.copy(), ty, V_OWNED)
        ctx.live[v] = False
        ctx.move_depth[v] = -2
        return self.add_stmt(Stmt(S_VAR, -1, e, -1, 0, [], [], name^))

    def place_expr(mut self, ctx: Ctx, v: Int, f: Int) -> Int:
        """The place `v` or `v.f<f>`."""
        var var_e = self.add(E_VAR, v, ctx.types[v], [], [], ctx.names[v])
        if f < 0:
            return var_e
        var fty = self.fields_of(ctx.types[v])[f]
        var text = String(ctx.names[v], ".", self.field_name(ctx.types[v], f))
        return self.add(E_FIELD, f, fty, [var_e], [], text^)

    def ref_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx, v: Int, f: Int
    ) raises -> Int:
        """`ref rN = <the place v or v.f<f>>`, in scope until the end of the
        block. With a holder (half the time): `var hN = H(Pointer(to=<the
        place>))`, or a copy of a holder of it in scope, `var hN = hM`,
        whose `hN.p[]` and `at(hN)` are bindings to the place: a reference
        embedded in a value, which Mojo checks like one bound."""
        ctx.new_statement()
        var mode = 0
        if self.holder and data.draw(booleans()):
            mode = 1
            # (a quarter of them wrapped, `var wN = HW(...)`)
            var wrap = data.draw(integers(0, 3)) == 0
            var srcs = self.holders_of(ctx, v, f)
            if len(srcs) > 0 and data.draw(booleans()):
                # a copy of a holder of it, perhaps through pass_h (a use
                # of the place, as a call)
                var src = srcs[pick(data, len(srcs))].copy()
                var e = self.add(E_LIT, 0, self.int_ty, [], [], src^)
                if wrap:
                    return self.holder_stmt(ctx, v, f, e, 5)
                return self.holder_stmt(
                    ctx, v, f, e, 4 if data.draw(booleans()) else 2
                )
            var e = self.spell(data, ctx, v, f, True, True)
            if wrap:
                return self.holder_stmt(ctx, v, f, e, 6)
            return self.holder_stmt(
                ctx, v, f, e, 3 if data.draw(booleans()) else 1
            )
        var e = self.spell(data, ctx, v, f, True, True)
        var name = String("r", ctx.counter)
        ctx.counter += 1
        ctx.ref_names.append(name.copy())
        ctx.ref_var.append(v)
        ctx.ref_field.append(f)
        ctx.ref_depth.append(ctx.depth)
        ctx.ref_ro.append(False)
        return self.add_stmt(Stmt(S_REF, -1, e, -1, 0, [], [], name^))

    def holder_stmt(
        mut self, mut ctx: Ctx, v: Int, f: Int, e: Int, mode: Int
    ) -> Int:
        """A holder of the place, with its bindings: `var hN =
        H(Pointer(to=e))` (mode 1), `var hN = e` (2, e a holder's text),
        `var hN = hold(e)` (3), `var hN = pass_h(e)` (4, e a holder's
        text), or wrapped, `var wN = HW(e)` (5, e a holder's text) or `var
        wN = HW(hold(e))` (6). The holder is `hN` or `wN.h`; its bindings
        `<holder>.p[]`, `at(<holder>)` and `at(pass_h(<holder>))`."""
        var wrap = mode >= 5
        var name = String("w" if wrap else "h", ctx.counter)
        ctx.counter += 1
        var base = String(name, ".h") if wrap else name.copy()
        for text in [
            String(base, ".p[]"),
            String("at(", base, ")"),
            String("at(pass_h(", base, "))"),
        ]:
            ctx.ref_names.append(text)
            ctx.ref_var.append(v)
            ctx.ref_field.append(f)
            ctx.ref_depth.append(ctx.depth)
            ctx.ref_ro.append(False)
        return self.add_stmt(Stmt(S_REF, -1, e, -1, mode, [], [], name^))

    def holders_of(self, ctx: Ctx, v: Int, f: Int) -> List[String]:
        """The holders in scope of the place v or v.f<f> (`hN`, `wN.h`)."""
        var out = List[String]()
        for b in range(len(ctx.ref_names)):
            if ctx.ref_var[b] != v or ctx.ref_field[b] != f:
                continue
            var t = ctx.ref_names[b]
            if not t.endswith(".p[]"):
                continue
            if t.startswith("h"):
                out.append(String(t.split(".")[0]))
            elif t.startswith("w"):
                out.append(String(t.split(".")[0], ".h"))
        return out^

    def hset_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """A holder of a live variable's place reassigned (S_HSET): another
        holder of the place, or `hold` of it (spelled as `spell` binds it:
        through a binding or an accessor, the same origin), or -1 if no
        holder is in scope. The hold_set mutant gives it a holder of
        another place of the same type, or `hold` of one; the near miss
        is the statement, marked. Not of a place of a conditional type: in
        a branch that decides it, `hold(p)` is an `H[<the arm>, o]`, which
        Mojo doesn't take for the `H[<the conditional type>, o]` of a
        holder made outside ("cannot implicitly convert"), unless
        DECL_FUZZ_NO_COND_HOLD_WORKAROUND=1."""
        var cond_ok = getenv("DECL_FUZZ_NO_COND_HOLD_WORKAROUND") != ""
        var hs = List[String]()
        var hp = List[Int]()
        for b in range(len(ctx.ref_names)):
            var t = ctx.ref_names[b]
            var v = ctx.ref_var[b]
            if not t.endswith(".p[]") or not ctx.live[v]:
                continue
            if self.list_frozen(ctx, v):
                continue
            # (nor of one in a variable a branch refined: its holder,
            # made outside, still has the conditional type)
            if not cond_ok and (
                self.tkind[self.place_ty(ctx, v, ctx.ref_field[b])] == COND
                or has(self.refined, v)
            ):
                continue
            var h: String
            if t.startswith("h"):
                h = String(t.split(".")[0])
            elif t.startswith("w"):
                h = String(t.split(".")[0], ".h")
                # (a wrapper's field: see lf_blocked)
                if self.lf_blocked(ctx, h):
                    continue
            else:
                continue
            hs.append(h^)
            hp.append(v * 64 + ctx.ref_field[b] + 1)
        if len(hs) == 0:
            return -1
        var i = pick(data, len(hs))
        var v = hp[i] // 64
        var f = hp[i] % 64 - 1
        var target = hs[i].copy()
        if target.endswith(".h"):
            self.lf_note(ctx, target.copy())
        ctx.new_statement()
        if self.wants(MU_HOLD_SET) and not self.in_const_if(ctx):
            var ty = self.place_ty(ctx, v, f)
            # (not between two names list patterns bound: see elem_names)
            var elem = ctx.names[v] in self.elem_names
            var other_h = List[String]()
            for j in range(len(hs)):
                if (
                    hp[j] != hp[i]
                    and self.place_ty(ctx, hp[j] // 64, hp[j] % 64 - 1) == ty
                    and not (elem and ctx.names[hp[j] // 64] in self.elem_names)
                ):
                    other_h.append(hs[j].copy())
            var other_p = List[Int]()
            for q in self.ref_places(ctx):
                if (
                    q != hp[i]
                    and self.place_ty(ctx, q // 64, q % 64 - 1) == ty
                    and not (elem and ctx.names[q // 64] in self.elem_names)
                ):
                    other_p.append(q)
            if (len(other_h) > 0 or len(other_p) > 0) and self.chance(
                data, MU_HOLD_SET
            ):
                var e: Int
                var a: Int
                if len(other_h) > 0 and (
                    len(other_p) == 0 or data.draw(booleans())
                ):
                    var src = other_h[pick(data, len(other_h))].copy()
                    e = self.add(E_LIT, 0, self.int_ty, [], [], src^)
                    a = 0
                else:
                    var q = other_p[pick(data, len(other_p))]
                    e = self.spell(data, ctx, q // 64, q % 64 - 1, True, True)
                    a = 1
                return self.add_stmt(
                    Stmt(S_HSET, -1, self.mark(e), -1, a, [], [], target^)
                )
        var srcs = List[String]()
        for h in self.holders_of(ctx, v, f):
            # (not `hN = hN`: a struct local assigned to itself is garbage
            # at -O1 and above, modular/modular#7760)
            if (
                h != target
                or getenv("DECL_FUZZ_NO_SELF_ASSIGN_WORKAROUND") != ""
                or h.endswith(".h")
            ):
                srcs.append(h.copy())
        var e: Int
        var a: Int
        if len(srcs) > 0 and data.draw(booleans()):
            var src = srcs[pick(data, len(srcs))].copy()
            e = self.add(E_LIT, 0, self.int_ty, [], [], src^)
            a = 0
        else:
            e = self.spell(data, ctx, v, f, True, True)
            a = 1
        if self.wants_near(NR_HOLD_SET) and self.near_chance(data, NR_HOLD_SET):
            e = self.mark_near(e)
        return self.add_stmt(Stmt(S_HSET, -1, e, -1, a, [], [], target^))

    def ref_places(mut self, ctx: Ctx) -> List[Int]:
        """The places of live variables (v * 64 + f + 1) that can be bound:
        not a read Int or enum (an argument or loop variable), which is
        passed by value and has no memory origin."""
        var out = List[Int]()
        for v in range(len(ctx.names)):
            var vk = self.tkind[ctx.types[v]]
            if not ctx.live[v] or vk == ERR or vk == SPAN:
                continue
            if self.list_frozen(ctx, v):
                continue
            if (
                ctx.from_tuple[v]
                and getenv("DECL_FUZZ_NO_TUPLE_VAR_WORKAROUND") == ""
            ):
                continue
            if ctx.kinds[v] != V_READ or not self.trivial(ctx.types[v]):
                out.append(v * 64)
            for f in range(len(self.fields_of(ctx.types[v]))):
                out.append(v * 64 + f + 1)
        return out^

    def has_accessor(self, ty: Int, f: Int) -> Bool:
        return (
            f >= 0
            and self.tkind[ty] == STRUCT
            and self.structs[self.tid[ty]].refs[f]
        )

    def spell(
        mut self,
        mut data: ConjectureData,
        ctx: Ctx,
        v: Int,
        f: Int,
        write: Bool = False,
        bind: Bool = False,
    ) raises -> Int:
        """The place `v` or `v.f<f>` (as place_expr), perhaps spelled
        through a `ref`: an accessor `v.f<f>_ref()`, a binding to the place,
        or a binding to v then `.f<f>` (or the accessor). Only for a live v
        (but for a use_moved mutant), and not for a move: a `ref` names
        the place, which Mojo checks like the variable itself. To write
        to the place (or bind it), not through a pattern's binding, which
        is read-only."""
        var e = self.place_expr(ctx, v, f)
        # (a write to a variable bound out of a temporary tuple, by name
        # only: through an accessor, `b8.f2_ref() = List[Int]()`, the
        # variable is destroyed after its last direct use, the accessor
        # call, and the assignment frees the old list again
        # (mojo-bugs/unfiled/tuple-var-early-destroy; unless
        # DECL_FUZZ_NO_TUPLE_LIST_WORKAROUND=1)
        if (
            write
            and ctx.from_tuple[v]
            and getenv("DECL_FUZZ_NO_TUPLE_LIST_WORKAROUND") == ""
        ):
            return e
        # a write (not a binding) through a pattern's name binding of the
        # place: a read-only one for pat_ro, a `ref` one for the near miss
        if write and not bind:
            var ro = List[Int]()
            var rw = List[Int]()
            for b in range(len(ctx.ref_names)):
                if (
                    ctx.ref_var[b] == v
                    and ctx.ref_field[b] == f
                    and ctx.ref_names[b].startswith("b")
                ):
                    # (not one FM made read-only, see `freeze`)
                    if ctx.ref_ro[b] and not has(ctx.isa_ro, v):
                        ro.append(b)
                    elif not ctx.ref_ro[b]:
                        rw.append(b)
            if (
                len(ro) > 0
                and self.wants(MU_PAT_RO)
                and not self.in_branch(ctx)
                and not self.in_const_if(ctx)
                and self.chance(data, MU_PAT_RO)
            ):
                self.exprs[e].text = ctx.ref_names[ro[pick(data, len(ro))]]
                return self.mark(e)
            if len(rw) > 0 and self.near_chance(data, NR_PAT_REF):
                self.exprs[e].text = ctx.ref_names[rw[pick(data, len(rw))]]
                self.exprs[e].tys = [1]
                return self.mark_near(e)
        var texts: List[String] = [self.exprs[e].text]
        var vty = ctx.types[v]
        var acc = self.has_accessor(vty, f)
        if acc:
            texts.append(String(ctx.names[v], ".f", f, "_ref()"))
        # `v.f<f>_mut()`, v mutable (ref_mut: read-only); not while a
        # reference into an Optional payload of v, or of the variable v is
        # a pattern's name into (Ctx.alias_of: a holder of v has its
        # origin), is live (Ctx.interior)
        var interior = self.interior_hit(ctx, v)
        if self.has_mut_acc(vty, f) and not ctx.from_tuple[v] and not interior:
            var mut_text = String(ctx.names[v], ".f", f, "_mut()")
            if ctx.kinds[v] != V_READ:
                texts.append(mut_text^)
            elif (
                ctx.fixed[v]
                and self.wants(MU_REF_MUT)
                and not self.in_branch(ctx)
                and not self.in_const_if(ctx)
                and self.chance(data, MU_REF_MUT)
            ):
                self.exprs[e].text = mut_text^
                return self.mark(e)
        # (nor an Optional or Variant place through a holder: two reads of
        # its payload through one in a call's arguments are "use of
        # invalidated interior reference" since 1.3.0.dev2026113005,
        # mojo-bugs/unfiled/holder-interior-twice, unless
        # DECL_FUZZ_NO_HOLDER_INTERIOR_WORKAROUND=1)
        var pk = self.tkind[self.place_ty(ctx, v, f)]
        var no_holder = (
            self.list_frozen(ctx, v)
            or interior
            or (
                (pk == OPT or pk == VARIANT)
                and getenv("DECL_FUZZ_NO_HOLDER_INTERIOR_WORKAROUND") == ""
            )
        )
        for b in range(len(ctx.ref_names)):
            if ctx.ref_var[b] != v or (write and ctx.ref_ro[b]):
                continue
            # (a frozen list only through a `ref` binding: see list_frozen)
            if no_holder and not ctx.ref_names[b].startswith("r"):
                continue
            if ctx.ref_field[b] == f:
                texts.append(ctx.ref_names[b])
            elif ctx.ref_field[b] < 0:
                texts.append(
                    String(ctx.ref_names[b], ".", self.field_name(vty, f))
                )
                if acc:
                    texts.append(String(ctx.ref_names[b], ".f", f, "_ref()"))
        if len(texts) == 1:
            return e
        var i = pick(data, len(texts))
        if i > 0:
            self.exprs[e].text = texts[i]
            # (for STAT_REF, STAT_MUT_ACC)
            self.exprs[e].tys = [-8] if texts[i].endswith("_mut()") else [1]
        return e

    def has_mut_acc(self, ty: Int, f: Int) -> Bool:
        return (
            f >= 0 and self.tkind[ty] == STRUCT and self.muts[self.tid[ty]][f]
        )

    def place_ty(mut self, ctx: Ctx, v: Int, f: Int) -> Int:
        if f < 0:
            return ctx.types[v]
        return self.fields_of(ctx.types[v])[f]

    def is_mutable(self, ctx: Ctx, v: Int) -> Bool:
        return ctx.kinds[v] != V_READ and not ctx.from_tuple[v]

    def union_wrap(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        e: Int,
        v: Int,
        f: Int,
        write: Bool,
    ) raises -> Int:
        """The place e (v or v.f<f>), perhaps written `uJ(e, d, c)` or
        `uJ(d, e, c)`: d a decoy place of the same type, c a literal that
        makes uJ return e, so that the generator and the evaluator still
        see e while Mojo sees a reference to e or d. For write (a `mut`
        argument) d is mutable too. d is then touched, and for write
        excluded from the rest of the statement, with v. The ref_union
        mutants: a
        read-only d for write, or a moved d. The near miss: d another
        field of v, read-only for a read, or e itself."""
        if (
            len(self.union_k) == 0
            or self.where_workaround()
            or self.tkind[self.exprs[e].ty] == COND
            or MARK in self.exprs[e].text
        ):
            return e
        var ty = self.place_ty(ctx, v, f)
        if self.tkind[ty] == COND or self.tkind[ty] == ERR:
            return e
        var vmut = self.is_mutable(ctx, v)
        if write and not vmut:
            return e
        var good = List[Int]()
        var ro = List[Int]()
        var same = List[Int]()
        for p in self.ref_places(ctx):
            var w = p // 64
            var g = p % 64 - 1
            if self.place_ty(ctx, w, g) != ty:
                continue
            if w == v:
                if f >= 0 and g >= 0 and g != f:
                    same.append(p)
                continue
            if ctx.touched[w] or ctx.excl[w]:
                continue
            if self.aliased(ctx, v, w):
                continue  # (see Ctx.alias_of)
            if self.is_mutable(ctx, w):
                good.append(p)
            elif ctx.fixed[w]:
                ro.append(p)
        var j = pick(data, len(self.union_k))
        var first = data.draw(booleans())
        var bad = -2  # (a mutant's decoy: w * 64 + g + 1)
        var dtext = String()
        var mutant = (
            self.wants(MU_REF_UNION)
            and not self.in_branch(ctx)
            and not self.in_const_if(ctx)
        )
        if mutant:
            var forms = List[Int]()
            if write and len(ro) > 0:
                forms.append(0)
            var dead = List[Int]()
            if not write:
                for w in self.moved_vars(ctx):
                    if w != v and ctx.types[w] == ty:
                        dead.append(w)
                if len(dead) > 0:
                    forms.append(1)
            if len(forms) > 0 and self.chance(data, MU_REF_UNION):
                var form = forms[pick(data, len(forms))]
                if form == 0:
                    bad = ro[pick(data, len(ro))]
                else:
                    bad = dead[pick(data, len(dead))] * 64
        var near = False
        var d = -1
        if bad >= 0:
            pass
        elif self.wants_near(NR_REF_UNION):
            # (or the place twice, -1: two `ref` parameters may take one
            # mutable place since nightly 2026112805)
            var cands = same.copy()
            if not write:
                cands += ro.copy()
            cands.append(-1)
            if not self.near_chance(data, NR_REF_UNION):
                return e
            d = cands[pick(data, len(cands))]
            near = True
            if d < 0:
                dtext = self.exprs[e].text
        else:
            var cands = same.copy()
            cands += good.copy()
            if not write:
                cands += ro.copy()
            if len(cands) == 0 or data.draw(integers(0, 3)) > 0:
                return e
            d = cands[pick(data, len(cands))]
        if bad >= 0:
            d = bad
        if d >= 0:
            var w = d // 64
            var g = d % 64 - 1
            dtext = self.exprs[self.place_expr(ctx, w, g)].text
            if bad < 0:
                ctx.touched[w] = True
                if write:
                    ctx.excl[w] = True
                    self.exclude_aliases(ctx, w)
                    ctx.excl[v] = True
                    self.exclude_aliases(ctx, v)
                if write:
                    ctx.taken.append(d)
        var k = self.union_k[j]
        var c = (k - 1 - pick(data, 3)) if first else (k + pick(data, 3))
        var a = self.exprs[e].text if first else dtext
        var b = dtext if first else self.exprs[e].text
        self.exprs[e].text = String("u", j, "(", a, ", ", b, ", ", lit(c), ")")
        self.exprs[e].tys.append(-7)  # (for STAT_UNION)
        if d >= 0:
            # (the decoy's variable, for uses_var: an `if`'s plan must not
            # move it before the condition)
            self.exprs[e].tys.append(-(1000 + d // 64))
        if bad >= 0:
            return self.mark(e)
        if near:
            return self.mark_near(e)
        return e

    def gen_reinit(
        mut self, mut data: ConjectureData, mut ctx: Ctx, v: Int
    ) raises -> Int:
        ctx.new_statement()
        # (a `ref` name into a payload or element of a variable w, as in
        # ref_writes: the value doesn't read w or its other names, see
        # S_ASSIGN in try_stmt)
        if ctx.alias_of[v] >= 0 and ctx.kinds[v] == V_MUT:
            var keep = ctx.excl[v]
            self.exclude_aliases(ctx, v)
            ctx.excl[v] = keep
        var e = self.gen_typed(data, ctx, ctx.types[v], BODY_SIZE - 2, P_OWNED)
        var target = self.place_expr(ctx, v, -1)
        ctx.live[v] = True
        ctx.move_depth[v] = -1
        return self.add_stmt(Stmt(S_ASSIGN, target, e, -1, 0, [], [], String()))

    def gen_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """A statement; if it gets stuck, `var vN = <an Int>` instead."""
        var saved = ctx.copy()
        var state = self.mutation_state()
        try:
            return self.try_stmt(data, ctx)
        except e:
            if String(e) != "STUCK":
                raise e^
        ctx = saved^
        self.restore_mutation(state)
        ctx.new_statement()
        var x = self.gen(data, ctx, self.int_ty, 1, P_OWNED)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(name, self.int_ty, V_OWNED)
        return self.add_stmt(Stmt(S_VAR, -1, x, -1, 0, [], [], name^))

    def try_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        ctx.new_statement()
        # now and then (more for the Optional kinds) a `match` on a live
        # Optional variable: they're rarely subjects otherwise (moved by
        # `or_else`, say)
        if (
            ctx.depth < MAX_DEPTH
            and ctx.no_exit == 0
            and getenv("DECL_FUZZ_NO_PATTERNS") == ""
            and data.draw(integers(0, 7)) < (3 if self.opt_kind() else 1)
        ):
            var ovs = self.opt_places(ctx)
            if len(ovs) > 0:
                self.force_opt = ovs[pick(data, len(ovs))]
                return self.match_statement(data, ctx)
        # now and then (more for the list kinds) an `append`
        if len(self.lists) > 0 and data.draw(integers(0, 7)) < (
            3 if self.list_kind() else 1
        ):
            var st = self.append_stmt(data, ctx)
            if st >= 0:
                return st
            ctx.new_statement()
        # assignment targets: whole variables that are assignable (and
        # live, or moved in this block), and fields of live mutable ones
        var t_var = List[Int]()
        var t_field = List[Int]()
        for v in range(len(ctx.names)):
            var k = ctx.kinds[v]
            if k == V_READ:
                continue
            if ctx.live[v] or (k == V_OWNED and ctx.move_depth[v] == ctx.depth):
                t_var.append(v)
                t_field.append(-1)
            if ctx.live[v]:
                var fs = self.fields_of(ctx.types[v])
                for f in range(len(fs)):
                    if self.lf_blocked(ctx, self.lf_key(ctx, v, f)):
                        continue
                    t_var.append(v)
                    t_field.append(f)
        # (pat_ro and pat_ref: assignments to places a pattern's name
        # binds, often)
        var bound_writes = False
        if self.wants(MU_PAT_RO) or self.wants_near(NR_PAT_REF):
            var bv = List[Int]()
            var bf = List[Int]()
            for i in range(len(t_var)):
                for b in range(len(ctx.ref_names)):
                    if (
                        ctx.ref_var[b] == t_var[i]
                        and ctx.ref_field[b] == t_field[i]
                        and t_field[i] >= 0
                        and ctx.live[t_var[i]]
                        and ctx.ref_names[b].startswith("b")
                    ):
                        bv.append(t_var[i])
                        bf.append(t_field[i])
                        break
            if len(bv) > 0:
                t_var = bv^
                t_field = bf^
                bound_writes = True
        if self.wants(MU_ASSIGN_READ):
            var places = List[Int]()
            for v in range(ctx.freeze_base, len(ctx.names)):
                # (not a handler's binding, which a typed handler owns)
                if (
                    ctx.kinds[v] == V_READ
                    and ctx.live[v]
                    and self.tkind[ctx.types[v]] != ERR
                    and not has(ctx.isa_ro, v)  # (read-only to FM only)
                ):
                    places.append(v * 64)
                    for f in range(len(self.fields_of(ctx.types[v]))):
                        places.append(v * 64 + f + 1)
            if len(places) > 0 and self.chance(data, MU_ASSIGN_READ):
                self.mutated = True
                var p = places[pick(data, len(places))]
                var v = p // 64
                var f = p % 64 - 1
                var ty = (
                    ctx.types[v] if f < 0 else self.fields_of(ctx.types[v])[f]
                )
                ctx.touched[v] = True
                var e = self.gen(
                    data, ctx, ty, BODY_SIZE - 1, P_OWNED, False, True
                )
                var target = self.mark(self.spell(data, ctx, v, f))
                return self.add_stmt(
                    Stmt(S_ASSIGN, target, e, -1, 0, [], [], String())
                )
        if self.wants(MU_REF_RVALUE):
            # (type * 64 + field) with an accessor
            var cands = List[Int]()
            for t in ctx.pool:
                var fs = self.fields_of(t)
                for f in range(len(fs)):
                    if self.has_accessor(t, f):
                        cands.append(t * 64 + f)
            if len(cands) > 0 and self.chance(data, MU_REF_RVALUE):
                var c = cands[pick(data, len(cands))]
                var t = c // 64
                var f = c % 64
                var recv = self.gen(data, ctx, t, BODY_SIZE - 2, P_OWNED)
                if self.is_place(recv):  # (an ImplicitlyCopyable value)
                    var text = String(self.exprs[recv].text, ".copy()")
                    recv = self.add(E_COPY, 0, t, [recv], [], text^)
                var fty = self.fields_of(t)[f]
                var text = String(self.exprs[recv].text, ".f", f, "_ref()")
                var target = self.mark(
                    self.add(E_FIELD, f, fty, [recv], [], text^)
                )
                var e = self.gen_typed(data, ctx, fty, BODY_SIZE - 2, P_OWNED)
                return self.add_stmt(
                    Stmt(S_ASSIGN, target, e, -1, 0, [], [], String())
                )
        var mut_types = self.mut_call_types(ctx)
        var kinds: List[Int] = [S_VAR, S_EXPR]
        if self.can_try(ctx):
            kinds += [S_TRY, S_TRY]
            if self.try_kind():
                kinds += [S_TRY, S_TRY, S_TRY, S_TRY]
        if (
            ctx.depth < MAX_DEPTH
            and ctx.no_exit == 0
            and getenv("DECL_FUZZ_NO_PATTERNS") == ""
        ):
            kinds += [S_MATCH, S_MATCH]
            if (
                (self.mutant >= MU_PAT_FIELD and self.mutant <= MU_PAT_VAR)
                or self.mutant == MU_PAT_ARITY
                or self.mutant == MU_INIT_PAT
                or self.near == NR_INIT_ORDER
                or self.list_kind()
                or self.opt_kind()
            ):
                kinds += [S_MATCH, S_MATCH, S_MATCH, S_MATCH]
        if (
            self.cif_fn >= 0
            and ctx.depth < MAX_DEPTH
            and not (
                # (a reference in its branches is "use of uninitialized
                # value", modular/modular#7818)
                ctx.in_finally > 0
                and getenv("DECL_FUZZ_NO_NESTED_FINALLY_WORKAROUND") == ""
            )
        ):
            kinds.append(S_CIF)
            if self.mutant == MU_VWHERE or self.near == NR_VWHERE:
                kinds += [S_CIF, S_CIF]
            # (`comptime match` on n: not where conditional types are,
            # which a case might decide)
            if self.cmatch_ok(ctx):
                kinds += [S_CMATCH, S_CMATCH]
        if (
            self.cif_fn < 0
            and ctx.depth < MAX_DEPTH
            and ctx.in_finally == 0
            and self.valued_self(ctx) >= 0
            and self.cmatch_ok(ctx)
        ):
            kinds += [S_CMATCH, S_CMATCH]
        # `comptime match T:` with type cases
        var tsubjects = self.type_subjects(ctx)
        if (
            len(tsubjects) > 0
            and ctx.depth < MAX_DEPTH
            and ctx.in_finally == 0
            and self.cmatch_ok(ctx)
            and getenv("DECL_FUZZ_NO_PATTERNS") == ""
        ):
            kinds.append(S_CMATCH)
        if len(mut_types) > 0:
            kinds += [S_EXPR, S_EXPR]
        # (for the list kinds, calls of the functions with a Span
        # parameter: few calls of them are drawn otherwise, of the ones with
        # a mutable one almost none)
        var scalls = List[Int]()
        if self.list_kind():
            scalls = self.span_calls(ctx, False)
        if len(scalls) > 0:
            kinds += [S_EXPR, S_EXPR, S_EXPR, S_EXPR]
        if len(t_var) > 0:
            kinds += [S_ASSIGN, S_ASSIGN]
            if bound_writes:
                kinds += [S_ASSIGN, S_ASSIGN, S_ASSIGN, S_ASSIGN]
        # `if v.isa[A]():` and `v.set[A](e)` on Variant variables
        var isa_vars = List[Int]()
        var set_vars = List[Int]()
        for v in range(len(ctx.types)):
            if (
                ctx.live[v]
                and not ctx.excl[v]
                and self.tkind[ctx.types[v]] == VARIANT
            ):
                isa_vars.append(v)
                if ctx.kinds[v] != V_READ:
                    set_vars.append(v)
        var variant_kind = self.variant_kind()
        if len(isa_vars) > 0 and ctx.depth < MAX_DEPTH and ctx.no_exit == 0:
            kinds += [S_ISA, S_ISA]
            if variant_kind:
                kinds += [S_ISA, S_ISA, S_ISA]
        # `if o:` on Optional places
        var some_vars = self.opt_places(ctx)
        if (
            len(some_vars) > 0
            and ctx.depth < MAX_DEPTH
            and ctx.no_exit == 0
            and getenv("DECL_FUZZ_NO_OPT_VALUE") == ""
        ):
            kinds += [S_IFSOME, S_IFSOME]
            if self.opt_kind():
                kinds += [S_IFSOME, S_IFSOME]
        if len(set_vars) > 0:
            kinds.append(S_VSET)
        # `if k < len(l):` on list places, and element writes where the
        # context knows a length (unless DECL_FUZZ_NO_INDEX=1)
        var len_places = List[Int]()
        if self.index_ok():
            len_places = self.list_places(ctx)
        if len(len_places) > 0 and ctx.depth < MAX_DEPTH and ctx.no_exit == 0:
            kinds.append(S_IFLEN)
            if self.list_kind():
                # (and loops, which may be over them)
                kinds += [S_IFLEN, S_IFLEN, S_FOR, S_FOR]
        if len(self.known_lens(ctx, True)) > 0:
            kinds += [S_ISET, S_ISET]
        if (
            len(self.known_lens(ctx)) > 0
            and getenv("DECL_FUZZ_NO_ELEM_REF") == ""
        ):
            kinds.append(S_EREF)
            if self.list_kind():
                kinds.append(S_EREF)
            # (span_inval and slice_live start from one)
            if self.wants(MU_SPAN_INVAL) or self.wants_near(NR_SLICE_LIVE):
                kinds += [S_EREF, S_EREF, S_EREF, S_EREF, S_EREF, S_EREF]
        if (
            self.span_locals_ok()
            and len(len_places) > 0
            and not self.in_const_if(ctx)
        ):
            kinds.append(S_SPANL)
            if self.list_kind():
                kinds.append(S_SPANL)
        if ctx.depth < MAX_DEPTH:
            kinds += [S_IF, S_FOR]
            if self.wants_path():
                kinds += [S_IF, S_IF, S_IF]  # an `if` that can get a plan
            if (
                self.wants(MU_LOOP_MOVE)
                and not self.in_const_if(ctx)
                and len(self.owned_vars(ctx, len(ctx.names))) > 0
            ):
                kinds += [S_FOR, S_FOR, S_FOR]  # a loop that can move one
            if self.wants_deferred():
                kinds += [S_FOR]  # a loop that can assign a new variable
            if (
                self.wants(MU_WHILE_MOVE) or self.wants_near(NR_WHILE_MOVE)
            ) and len(self.owned_vars(ctx, len(ctx.names))) > 0:
                kinds += [S_FOR, S_FOR, S_FOR]  # a `while case` moving one
            if self.wants(MU_RET_UNINIT):
                kinds += [S_IF, S_IF, S_IF]  # an `if` that can return
            if self.wants(MU_BREAK_MOVED) or self.wants_near(NR_LOOP_EXIT):
                # loops, and in them `if`s that can break
                if ctx.in_loop > 0:
                    kinds += [S_IF, S_IF, S_IF]
                else:
                    kinds += [S_FOR, S_FOR]
        if ctx.region_loops >= 0 and ctx.in_loop > ctx.region_loops:
            # (no loop in a loop where a field is moved out: see
            # `partial_stmts`)
            var others = List[Int]()
            for k in kinds:
                if k != S_FOR:
                    others.append(k)
            kinds = others^
        var kind = kinds[pick(data, len(kinds))]

        if kind == S_TRY:
            return self.try_statement(data, ctx)
        if kind == S_IFLEN:
            # (for the list kinds, a third of the time over a new list of
            # lists, nested_list_stmt)
            if (
                self.list_kind()
                and self.nested_lists_ok()
                and data.draw(integers(0, 2)) == 0
            ):
                var st = self.nested_list_stmt(data, ctx)
                if st >= 0:
                    return st
            return self.iflen_statement(data, ctx, len_places)
        if kind == S_ISET:
            return self.index_set_stmt(data, ctx)
        if kind == S_EREF:
            return self.eref_stmt(data, ctx)
        if kind == S_SPANL:
            return self.span_local_stmt(data, ctx)
        if kind == S_CIF:
            return self.cif_statement(data, ctx)
        if kind == S_CMATCH:
            var valued = self.cif_fn >= 0 or self.valued_self(ctx) >= 0
            if (
                len(tsubjects) > 0
                and (
                    self.in_dead_else == 0
                    or getenv("DECL_FUZZ_NO_DEAD_TMATCH_WORKAROUND") != ""
                )
                and (not valued or data.draw(booleans()))
            ):
                return self.tmatch_statement(data, ctx, tsubjects)
            if not valued:  # (a dead `else`'s, where no type match goes)
                raise Error("STUCK")
            return self.cmatch_statement(data, ctx)
        if kind == S_ISA:
            return self.isa_statement(data, ctx, isa_vars)
        if kind == S_IFSOME:
            return self.ifsome_statement(data, ctx, some_vars)
        if kind == S_VSET:
            var v = set_vars[pick(data, len(set_vars))]
            var alts = self.alts_of(ctx.types[v])
            var alt = pick(data, len(alts))
            # (v can't be used in the value: `set` takes it `mut`)
            ctx.excl[v] = True
            var x = self.gen_typed(data, ctx, alts[alt], 2, P_OWNED)
            var name = String(
                ctx.names[v], ".set[", self.cty(alts[alt], ctx), "]"
            )
            return self.add_stmt(Stmt(S_VSET, v, x, -1, alt, [], [], name^))
        if kind == S_MATCH:
            return self.pattern_statement(data, ctx)

        if kind == S_VAR:
            # half the time a type with `mut` methods, to call them on
            var receivers = self.mut_receivers(ctx)
            var ty: Int
            # (a quarter of the time a Variant, half for the variant kinds,
            # to test and set)
            # (as often one of the program's own sum types, to match in
            # place and loop on)
            var vts = List[Int]()
            var sts = List[Int]()
            var lts = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == VARIANT:
                    vts.append(t)
                elif self.tkind[t] == SUM:
                    sts.append(t)
                elif self.tkind[t] == LIST:
                    lts.append(t)
            # (a list a quarter of the time, half for the list kinds, to
            # match, append to, and take the length of)
            var want_list = len(lts) > 0 and data.draw(integers(0, 3)) < (
                2 if self.list_kind() else 1
            )
            # (an Optional as often, to match and take `or_else` of)
            var ots = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == OPT:
                    ots.append(t)
            var want_opt = (
                not want_list
                and len(ots) > 0
                and data.draw(integers(0, 3)) < (2 if self.opt_kind() else 1)
            )
            if want_list:
                ty = lts[pick(data, len(lts))]
            elif want_opt:
                ty = ots[pick(data, len(ots))]
            elif len(receivers) > 0 and data.draw(booleans()):
                ty = receivers[pick(data, len(receivers))]
            elif len(vts) > 0 and data.draw(integers(0, 3)) < (
                2 if self.variant_kind() else 1
            ):
                ty = vts[pick(data, len(vts))]
            elif len(sts) > 0 and data.draw(integers(0, 3)) < (
                2 if self.sum_kind() else 1
            ):
                ty = sts[pick(data, len(sts))]
            else:
                ty = self.draw_type(data, ctx.pool)
            if self.trivial(ty) and (
                self.wants(MU_LOOP_MOVE)
                or self.wants(MU_USE_MOVED)
                or self.wants_near(NR_REINIT)
                or self.wants_near(NR_MOVE_COPY)
                or self.wants_near(NR_DISCARD_MOVE)
                or self.wants(MU_MAYBE_MOVED)
                or self.wants_near(NR_MAYBE_MOVED)
                or self.wants_near(NR_REINIT_PATHS)
                or self.wants(MU_BREAK_MOVED)
                or self.wants_near(NR_LOOP_EXIT)
            ):
                # (these mutants and near misses move a variable, and not
                # an Int)
                ty = self.draw_type(data, ctx.pool)
            # (a third of the time, of a type with `@implicit`
            # constructors, `var vN: B = a`, converted)
            var e = -1
            if self.plain_struct(ty) and data.draw(integers(0, 2)) == 0:
                e = self.gen_conv(data, ctx, ty, CONV_VAR, BODY_SIZE - 1)
            # (`var vN: Optional[S] = s`, `= None`)
            if e < 0 and self.tkind[ty] == OPT:
                e = self.opt_implicit(data, ctx, ty, BODY_SIZE - 1)
            var typed = e >= 0
            if e < 0:
                e = self.gen(data, ctx, ty, BODY_SIZE - 1, P_OWNED, False, True)
            var name = String("v", ctx.counter)
            ctx.counter += 1
            ctx.push(name, ty, V_OWNED)
            # (e2: the type written, ty, which a conv mutant's value
            # isn't of)
            return self.add_stmt(
                Stmt(
                    S_VAR, -1, e, ty if typed else -1, Int(typed), [], [], name^
                )
            )

        if kind == S_EXPR:
            # the result type of a call with `mut` arguments possible here,
            # if there is one (a random type would rarely match one)
            var ty = mut_types[pick(data, len(mut_types))] if len(
                mut_types
            ) > 0 else self.draw_type(data, ctx.pool)
            # (or, half the time, a call of a function with a Span
            # parameter, span_call)
            var pre = List[Int]()
            if len(scalls) > 0 and (
                len(mut_types) == 0 or data.draw(booleans())
            ):
                var sf = scalls[pick(data, len(scalls))]
                # (a new list for a mutable Span parameter without a place,
                # or half the time: `var vN = List[E]([e, e, e])`, so that
                # the writes through it run)
                for j in range(len(self.fns[sf].params)):
                    var pt = self.fns[sf].params[j]
                    if self.fns[sf].convs[j] != CONV_MUT:
                        continue
                    if self.tkind[pt] == SPAN and (
                        len(self.span_places(ctx, pt)) == 0
                        or data.draw(booleans())
                    ):
                        var li = index_of(self.lists, self.list_elem(pt))
                        if li < 0:
                            continue
                        ctx.new_statement()
                        var lt = self.intern(LIST, LIST_BASE + li, -1)
                        var init = self.full_list(data, ctx, lt)
                        var vname = String("v", ctx.counter)
                        ctx.counter += 1
                        ctx.push(vname.copy(), lt, V_OWNED)
                        pre.append(
                            self.add_stmt(
                                Stmt(S_VAR, -1, init, -1, 0, [], [], vname^)
                            )
                        )
                var needed = List[Int]()
                for j in range(len(self.fns[sf].params)):
                    if self.fns[sf].convs[j] == CONV_MUT:
                        needed.append(self.fns[sf].params[j])
                if len(needed) == 0 or self.places_for(ctx, needed):
                    self.span_call = sf
                    ty = self.fns[sf].ret
                ctx.new_statement()
            ctx.discard = True
            var e: Int
            try:
                e = self.gen(
                    data, ctx, ty, BODY_SIZE - 1, P_OWNED, True, True, True
                )
            finally:
                self.span_call = -1
            var st = self.add_stmt(Stmt(S_EXPR, -1, e, -1, 0, [], [], String()))
            if len(pre) > 0:
                pre.append(st)
                return self.add_stmt(
                    Stmt(S_USE, -1, -1, -1, 0, pre^, [], String())
                )
            return st

        if kind == S_ASSIGN:
            var i = pick(data, len(t_var))
            var v = t_var[i]
            var f = t_field[i]
            var ty = ctx.types[v] if f < 0 else self.fields_of(ctx.types[v])[f]
            if f >= 0:
                # the value may read `v` but not move or mut-borrow it
                ctx.touched[v] = True
                self.lf_note(ctx, self.lf_key(ctx, v, f))
            # (a whole `ref` name into a payload of a variable w: the value
            # doesn't read w or its other names, or a call's result built
            # in the name's place while an argument reads it is "aliasing
            # values passed immutably to 'p0' argument and constructed as a
            # result"; mojo-bugs/unfiled/some-ref-copy is its `.copy()`)
            if f < 0 and ctx.alias_of[v] >= 0 and ctx.kinds[v] == V_MUT:
                var keep = ctx.excl[v]
                self.exclude_aliases(ctx, v)
                ctx.excl[v] = keep
            # (a third of the time, for a type with `@implicit`
            # constructors, a value converted)
            var e = -1
            if self.plain_struct(ty) and data.draw(integers(0, 2)) == 0:
                e = self.gen_conv(data, ctx, ty, CONV_VAR, BODY_SIZE - 1)
            # (`o = s`, `o = None`)
            if e < 0 and self.tkind[ty] == OPT:
                e = self.opt_implicit(data, ctx, ty, BODY_SIZE - 1)
            if e < 0:
                self.assign_root = self.alias_root(ctx, v)
                try:
                    e = self.gen_typed(
                        data, ctx, ty, BODY_SIZE - 1, P_OWNED, True
                    )
                finally:
                    self.assign_root = -1
            # (a moved v, perhaps by e, is assigned by name: through a
            # `ref`, it would be a use of v)
            var target = self.spell(data, ctx, v, f, True) if ctx.live[
                v
            ] else self.place_expr(ctx, v, f)
            if f < 0:
                ctx.live[v] = True
                ctx.move_depth[v] = -1
                if (
                    ty != self.int_ty
                    and getenv("DECL_FUZZ_NO_SELF_ASSIGN_WORKAROUND") == ""
                ):
                    # `v = (v if c else w)` gives garbage, or w's value,
                    # when it picks v, at -O1+ (as `v = v`,
                    # modular/modular#7760): `v.copy()` in that branch
                    e = self.copy_self_branches(e, v)
            if (
                f < 0
                and self.exprs[e].kind == E_VAR
                and self.exprs[e].a == v
                and MARK not in self.exprs[e].text  # (an implicit_copy)
                and getenv("DECL_FUZZ_NO_SELF_ASSIGN_WORKAROUND") == ""
            ):
                # `v = v` on an ImplicitlyCopyable struct gives garbage at
                # -O1+ (modular/modular#7760): a no-op read instead
                return self.add_stmt(
                    Stmt(S_USE, -1, target, -1, 0, [], [], String())
                )
            return self.add_stmt(
                Stmt(S_ASSIGN, target, e, -1, 0, [], [], String())
            )

        if kind == S_IF:
            var op = pick(data, comptime (len(CMP_OPS)))
            var x = -1
            var y = -1
            if not self.enum_cmp(data, ctx, op, x, y):
                x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
                y = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            var const_cond = self.const_cmp(x, y)
            # a plan for one variable (pv), for the path kinds
            var plan = self.draw_plan(data, ctx, x, y)
            var pv = -1
            var mode = -1
            var br = -1
            var pre = -1
            var start_live = False
            var start_depth = -1
            if len(plan) > 0:
                pv = plan[0]
                mode = plan[1]
                br = plan[2]
                if plan[3] == PRE_MOVE:
                    pre = self.move_stmt(ctx, pv)
                    ctx.move_depth[pv] = ctx.depth
                elif plan[3] == PRE_DECL:
                    pre = self.decl_stmt(data, ctx, self.near >= 0)
                    pv = len(ctx.names) - 1
                start_live = ctx.live[pv]
                start_depth = ctx.move_depth[pv]
                if self.near >= 0 and plan[3] != PRE_DECL:
                    x = self.mark_near(x)
            var in_then = pv >= 0 and br != BR_ELSE
            var in_else = pv >= 0 and br != BR_THEN
            var exit = self.draw_exit(data, ctx, const_cond, mode, br)
            var ret_br = exit[0] if len(exit) > 0 else -1
            var exit_kind = exit[1] if len(exit) > 0 else -1
            ctx.depth += 1
            ctx.const_if += Int(const_cond)
            var then = self.gen_block(
                data,
                ctx,
                2,
                False,
                pv if in_then and mode == PLAN_MOVE else -1,
                pv if in_then and mode == PLAN_REINIT else -1,
                exit_kind if ret_br == BR_THEN else -1,
            )
            var then_live = False
            if pv >= 0:  # (as it was before the then branch)
                then_live = ctx.live[pv]
                ctx.live[pv] = start_live
                ctx.move_depth[pv] = start_depth
            var orelse = self.gen_block(
                data,
                ctx,
                2,
                False,
                pv if in_else and mode == PLAN_MOVE else -1,
                pv if in_else and mode == PLAN_REINIT else -1,
                exit_kind if ret_br == BR_ELSE else -1,
            )
            ctx.const_if -= Int(const_cond)
            ctx.depth -= 1
            var st = self.add_stmt(
                Stmt(S_IF, -1, x, y, op, then^, orelse^, String())
            )
            if pv < 0:
                return st
            # (the state the branches that don't return left)
            var all_init = (then_live or ret_br == BR_THEN) and (
                ctx.live[pv] or ret_br == BR_ELSE
            )
            return self.finish_plan(data, ctx, pre, st, pv, mode, all_init)

        # S_FOR; for a deferred kind, perhaps `var dv: T` before it, which
        # the body assigns (and the near miss uses there)
        var pre = -1
        var dv = -1
        if self.wants_deferred() and self.deferred_chance(data, ctx):
            pre = self.decl_stmt(data, ctx, self.near >= 0)
            dv = len(ctx.names) - 1
        if self.wants_loop_exit(ctx):
            # break_moved and loop_exit need a variable from outside the
            # loop to move (for a mutant, not one an enclosing loop uses)
            var lo = ctx.loop_base if self.mutant == MU_BREAK_MOVED else 0
            var have = False
            for v in self.owned_vars(ctx, len(ctx.names)):
                have = have or v >= lo
            var ty = self.draw_type(data, ctx.pool)
            if not have and not self.trivial(ty):
                ctx.new_statement()
                var init = self.gen(
                    data, ctx, ty, BODY_SIZE - 1, P_OWNED, False, True
                )
                var vname = String("v", ctx.counter)
                ctx.counter += 1
                ctx.push(vname.copy(), ty, V_OWNED)
                var st = self.add_stmt(
                    Stmt(S_VAR, -1, init, -1, 0, [], [], vname^)
                )
                if pre >= 0:  # (with dv's declaration: one group)
                    pre = self.add_stmt(
                        Stmt(S_USE, -1, -1, -1, 0, [pre, st], [], String())
                    )
                else:
                    pre = st
        var count = data.draw(integers(0, 3))
        # a third of the loops are `while` loops on a counter, a `var`
        # (but not for the mutants that assign or mut-borrow a read
        # variable, which the counter would look like)
        var wmove = self.wants(MU_WHILE_MOVE) or self.wants_near(NR_WHILE_MOVE)
        # (and 3/4 of the others when a sum-typed variable can be
        # tested: `while case p = v:`)
        var wvar = len(self.wcase_vars(ctx, len(ctx.names))) > 0 and (
            data.draw(integers(0, 3)) > 0
        )
        var is_while = (
            data.draw(integers(0, 2)) == 0 or wmove or wvar
        ) and not (self.mutant == MU_ASSIGN_READ or self.mutant == MU_MUT_READ)
        # half of those (all for the while_move kinds) `while case` loops
        var wcase = (
            is_while
            and getenv("DECL_FUZZ_NO_PATTERNS") == ""
            and (data.draw(booleans()) or wmove or wvar)
        )
        # a quarter of the `for` loops (half for the Optional kinds) are
        # over an Optional, `for bN in o:` (zero or one iterations; o drawn
        # before the loop), unless DECL_FUZZ_NO_OPT_FOR=1
        var ofor = -1
        var opt_pt = -1
        var opt_var = False
        var opt_ref = False
        if (
            not is_while
            and getenv("DECL_FUZZ_NO_OPT_FOR") == ""
            and data.draw(integers(0, 3)) < (2 if self.opt_kind() else 1)
        ):
            ctx.new_statement()
            ofor = self.opt_iterable(data, ctx, opt_pt, opt_var)
            # (a third of the others `for ref bN`, unless
            # DECL_FUZZ_NO_OPT_FOR_REF=1: a reference to the copy, which
            # FM only reads, since writes are lost,
            # mojo-bugs/unfiled/optional-for-ref-copy)
            opt_ref = (
                ofor >= 0
                and not opt_var
                and self.cap_of(opt_pt, ctx.bounds) >= CAP_C
                and getenv("DECL_FUZZ_NO_OPT_FOR_REF") == ""
                and data.draw(integers(0, 2)) == 0
            )
        # a quarter of the other `for` loops (3/4 for the list kinds) are
        # over a list, `for bN in l:` (list_iterable)
        var lfor = -1
        var lq = -1  # (its place, or -1 for a value)
        var lpt = -1  # (its element type)
        var lmode = 0  # (1 `for ref bN`, 2 `for var bN`)
        if (
            not is_while
            and ofor < 0
            and data.draw(integers(0, 3)) < (3 if self.list_kind() else 1)
        ):
            # (for the list kinds, half the time over a new list, `var vN =
            # List[E]([...])` before the loop: mutable list places are rare
            # where loops are drawn)
            var fq = -1
            var lts = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == LIST:
                    lts.append(t)
            if self.list_kind() and len(lts) > 0 and data.draw(booleans()):
                ctx.new_statement()
                var lt = lts[pick(data, len(lts))]
                var init = self.gen(
                    data, ctx, lt, BODY_SIZE - 1, P_OWNED, False, True
                )
                var vname = String("v", ctx.counter)
                ctx.counter += 1
                ctx.push(vname.copy(), lt, V_OWNED)
                fq = (len(ctx.names) - 1) * 64
                var st = self.add_stmt(
                    Stmt(S_VAR, -1, init, -1, 0, [], [], vname^)
                )
                if pre >= 0:  # (one group)
                    pre = self.add_stmt(
                        Stmt(S_USE, -1, -1, -1, 0, [pre, st], [], String())
                    )
                else:
                    pre = st
            ctx.new_statement()
            lfor = self.list_iterable(data, ctx, lq, lpt, lmode, fq)
        # a quarter of the others (half for the list kinds) `for iN in
        # range(len(l)):`, l a list place, frozen in the body (which knows
        # it has an element, Ctx.lens), where iN indexes l (index_expr);
        # unless DECL_FUZZ_NO_INDEX_EXPR=1
        var rq = -1
        var rlen = -1
        if (
            not is_while
            and ofor < 0
            and lfor < 0
            and self.index_ok()
            and getenv("DECL_FUZZ_NO_INDEX_EXPR") == ""
            and data.draw(integers(0, 3)) < (2 if self.list_kind() else 1)
        ):
            var rps = self.list_places(ctx)
            if len(rps) > 0:
                ctx.new_statement()
                rq = self.pick_lplace(data, ctx, rps)
                ctx.touched[qv(rq)] = True
                var le = self.lplace_expr(ctx, rq)
                rlen = self.add(
                    E_LEN,
                    0,
                    self.int_ty,
                    [le],
                    [],
                    String("len(", self.exprs[le].text, ")"),
                )
        # (a `for ref` name writes through when the place is mutable to
        # both FM and Mojo, as a pattern's `ref` name, ref_payload_ok)
        # (over an element `l[k]`, l is frozen already: when l's elements
        # can be assigned, lplace_wr)
        var lv = qv(lq) if lq >= 0 else -1
        var lwr = False
        if lv >= 0 and lmode == 1:
            if qk(lq) >= 0 or self.tkind[ctx.types[lv]] == SPAN:
                lwr = self.lplace_wr(ctx, lq)
            else:
                lwr = (
                    ctx.kinds[lv] != V_READ
                    and not ctx.from_tuple[lv]
                    and self.ref_payload_ok(ctx, lv)
                )
        # (whether the elements can be assigned in the body, before the
        # freeze)
        var lq_wr = self.lplace_wr(ctx, lq) if lq >= 0 else False
        var rq_wr = self.lplace_wr(ctx, rq) if rq >= 0 else False
        var name = String("b" if ofor >= 0 or lfor >= 0 else "i", ctx.counter)
        ctx.counter += 1
        var n = len(ctx.names)
        if ofor >= 0:
            ctx.push(name.copy(), opt_pt, V_OWNED if opt_var else V_READ)
        elif lfor >= 0:
            ctx.push(
                name.copy(),
                lpt,
                V_OWNED if lmode == 2 else (V_MUT if lwr else V_READ),
            )
            if lv >= 0 and lmode != 2:
                # (a reference into the list: shares its origin)
                ctx.alias_of[n] = lv
                self.for_names.append(name.copy())
                self.elem_names.append(name.copy())
        else:
            ctx.push(name.copy(), self.int_ty, V_READ)
        ctx.depth += 1
        var cs = -1
        var mv = -1  # (moved by the `while case` subject)
        var wv = -1  # (the `while case` subject, a variable)
        var wr = -1  # (its value at the body's end)
        var wpre = -1  # (`v = A` before the loop)
        var n_frozen = len(ctx.frozen)
        var n_isa = len(ctx.isa_ro)
        var ro = ctx.ref_ro.copy()
        if ofor >= 0 and not opt_var:
            # (mutable to Mojo with `for ref`, read-only to FM: no mut_read
            # mutant takes it; with `for bN`, immutable but owned, `bN^`
            # compiles: no move_read mutant takes it)
            ctx.isa_ro.append(n)
        var lens_wr = False
        if lfor >= 0 and lv < 0 and lmode != 2:
            # (over a value, List's owning iterator gives each element:
            # owned to Mojo, `b1^` compiles; read-only to FM, no mutant
            # takes it for a read variable; `for var bN` is owned to both)
            ctx.isa_ro.append(n)
        if lv >= 0:
            if lmode == 1 and not lwr:
                ctx.isa_ro.append(n)  # (perhaps mutable to Mojo)
            # (l frozen while the loop runs: the body doesn't append to it,
            # reassign it, move it or pass it `mut`, which Mojo allows,
            # with bN and the loop's iterator left dangling,
            # mojo-bugs/unfiled/list-for-invalidation; it knows l has an
            # element, and may assign elements when l was mutable, as in
            # iflen_statement)
            lens_wr = lq_wr
            self.freeze(ctx, lv)
            if self.index_ok():
                ctx.lens.append((lq * 8 + 1) * 2 + Int(lens_wr))
        if rq >= 0:
            var rv = qv(rq)
            lens_wr = rq_wr
            self.freeze(ctx, rv)
            ctx.lens.append((rq * 8 + 1) * 2 + Int(lens_wr))
            ctx.range_ix.append(n)
            ctx.range_place.append(rq)
        if wcase:
            cs = self.wcase_clause(data, ctx, n, count, mv, wv, wr, wpre)
        if wpre >= 0:
            if pre >= 0:
                pre = self.add_stmt(
                    Stmt(S_USE, -1, -1, -1, 0, [pre, wpre], [], String())
                )
            else:
                pre = wpre
        var keep = mv >= 0 and self.mutant == MU_WHILE_MOVE
        var loop_base = ctx.loop_base
        var parent_base = ctx.parent_base
        var loop_live = ctx.loop_live.copy()
        ctx.parent_base = loop_base
        ctx.loop_base = n
        ctx.loop_live = ctx.live.copy()
        if keep:
            # (the mutant: not reinitialized before a `continue`)
            ctx.loop_live[mv] = False
        var lf_mark = len(ctx.lf_loop)
        ctx.in_loop += 1
        # (a `break` of an enclosing loop's body, drawn before this loop,
        # belongs to that loop)
        var outer_bv = ctx.break_var
        ctx.break_var = -1
        var outer_wvar = ctx.wvar
        var outer_wreset = ctx.wreset
        ctx.wvar = wv
        ctx.wreset = wr
        # (half the loops over a list place that can be written begin with
        # a write: `bN = e` through a `for ref` name, or `l[k] = e`, which
        # shows through bN)
        var lpre = List[Int]()
        if (lwr or lens_wr) and data.draw(booleans()):
            if lwr and data.draw(integers(0, 2)) > 0:
                lpre = self.ref_writes(data, ctx, n)
            else:
                # (no move: the next iteration would see it)
                ctx.no_move += 1
                var st = self.index_set_stmt(data, ctx)
                ctx.no_move -= 1
                if st >= 0:
                    lpre.append(st)
        var body = self.gen_block(
            data, ctx, 2, True, -1, dv, pre_moved=mv, pre_keep=keep
        )
        if len(lpre) > 0:
            lpre += body^
            body = lpre^
        if (lv >= 0 and self.index_ok()) or rq >= 0:
            _ = ctx.lens.pop()
        ctx.wvar = outer_wvar
        ctx.wreset = outer_wreset
        ctx.in_loop -= 1
        self.lf_block_since(ctx, lf_mark)
        ctx.loop_live = loop_live^
        ctx.parent_base = parent_base
        if dv >= 0 and self.near >= 0 and ctx.live[dv]:
            ctx.new_statement()
            var use = self.place_expr(ctx, dv, -1)
            body.append(self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], "")))
        ctx.loop_base = loop_base
        ctx.depth -= 1
        ctx.truncate(n)
        self.thaw(ctx, n_frozen, n_isa, ro)
        var bv = ctx.break_var  # (moved before a `break` of this loop)
        ctx.break_var = outer_bv
        var orelse = List[Int]()
        if wcase:
            # after the test fails: mv maybe-moved (the test's other branch
            # doesn't move it), dv maybe-uninitialized; perhaps an `else`
            if mv >= 0:
                ctx.live[mv] = False
                ctx.move_depth[mv] = ctx.depth
            if dv >= 0:
                ctx.live[dv] = False
                ctx.move_depth[dv] = ctx.depth
            if data.draw(booleans()):
                ctx.new_statement()
                ctx.depth += 1
                orelse = self.gen_block(data, ctx, 1)
                ctx.depth -= 1
        var target = 2 if wcase else (1 if is_while else -1)
        var e2 = -1
        if ofor >= 0:
            target = 3
            cs = ofor
            if opt_var:
                name = String("var ", name)
            elif opt_ref:
                name = String("ref ", name)
        elif rq >= 0:
            cs = rlen
        elif lfor >= 0:
            target = 4
            cs = lfor
            e2 = Int(lq >= 0)
            count = lmode
            if lmode == 1:
                name = String("ref ", name)
            elif lmode == 2:
                name = String("var ", name)
        var loop = self.add_stmt(
            Stmt(S_FOR, target, cs, e2, count, body^, orelse^, name^)
        )
        if bv >= 0:
            ctx.live[bv] = False
            ctx.move_depth[bv] = ctx.depth
        if dv >= 0 or bv >= 0 or pre >= 0:
            var group = List[Int]()
            if pre >= 0:
                group.append(pre)
            if dv >= 0:
                # the loop may run no times: dv is maybe-uninitialized
                ctx.live[dv] = False
                ctx.move_depth[dv] = ctx.depth
            group.append(self.loop_uses(loop, ctx, n))
            ctx.new_statement()
            if bv >= 0 and self.mutant == MU_BREAK_MOVED:
                ctx.move_depth[bv] = -2
                var use = self.mark(self.place_expr(ctx, bv, -1))
                group.append(
                    self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                )
            elif bv >= 0 and data.draw(booleans()):
                group.append(self.gen_reinit(data, ctx, bv))
                var use = self.place_expr(ctx, bv, -1)
                group.append(
                    self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                )
            if dv < 0:
                pass
            elif self.mutant == MU_UNINIT:
                ctx.move_depth[dv] = -2
                var use = self.mark(self.place_expr(ctx, dv, -1))
                group.append(
                    self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                )
            elif data.draw(booleans()):
                group.append(self.gen_reinit(data, ctx, dv))
                var use = self.place_expr(ctx, dv, -1)
                group.append(
                    self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                )
            return self.add_stmt(
                Stmt(S_USE, -1, -1, -1, 0, group^, [], String())
            )
        return self.loop_uses(loop, ctx, n)

    def wcase_clause(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        lv: Int,
        count: Int,
        mut mv: Int,
        mut wv: Int,
        mut wr: Int,
        mut wpre: Int,
    ) raises -> Int:
        """The clause set of `while case p = (A if iN < count else B)`, iN
        the loop's counter (slot lv): A a value p matches (`Optional[T](e)`,
        or a case of one of the program's own sum types), B one it never
        does (`Optional[T](None)`, another case), so that the loop stops;
        p's bindings are in scope in the body (at ctx.depth). The values
        are drawn without moves (the test runs on every iteration), but for
        the while_move kinds, a payload may be the move `v^` of an outer
        variable (mv), which the body then reinitializes (the near miss)
        or doesn't (the mutant). Else, half the time, `while case p = v:`
        on an outer assignable variable v of one of the program's own sum
        types (wv), which the body assigns wr, `(A if iN < count else
        B)`, at its end and before each `continue` (after the
        last use of p's names, which refer into v: FM freezes v in the
        body, see `freeze`); 3/4 of the time wpre, `v = A` before the
        loop, so that it runs."""
        ctx.new_statement()
        if self.wants(MU_WHILE_MOVE) or self.wants_near(NR_WHILE_MOVE):
            var vs = List[Int]()
            for v in self.owned_vars(ctx, lv):
                if self.opt_ok(ctx.types[v]):
                    vs.append(v)
            if (
                len(vs) > 0
                and not self.in_const_if(ctx)
                and (
                    self.chance(data, MU_WHILE_MOVE)
                    or self.near_chance(data, NR_WHILE_MOVE)
                )
            ):
                mv = vs[pick(data, len(vs))]
        var wvs = self.wcase_vars(ctx, lv) if mv < 0 else List[Int]()
        if len(wvs) > 0 and data.draw(integers(0, 3)) > 0:
            var v = wvs[pick(data, len(wvs))]
            var i = self.tid[ctx.types[v]]
            var vty = ctx.types[v]
            var c = pick(data, len(self.sums[i]))
            var d = pick(data, len(self.sums[i]) - 1)
            if d >= c:
                d += 1
            var vbinds = List[Int]()
            ctx.no_move += 1
            # (the values don't read v: it may be moved where it's reset)
            ctx.live[v] = False
            var a = self.sum_value(data, ctx, i, c)
            var b = self.sum_value(data, ctx, i, d)
            ctx.live[v] = True
            var vp = self.sum_pattern(data, ctx, i, [c], vbinds, place=True)
            ctx.no_move -= 1
            var l = self.add(E_VAR, lv, self.int_ty, [], [], ctx.names[lv])
            var r = self.add(E_LIT, count, self.int_ty, [], [], String(count))
            var text = String(
                "(",
                self.exprs[a].text,
                " if ",
                ctx.names[lv],
                " < ",
                count,
                " else ",
                self.exprs[b].text,
                ")",
            )
            wr = self.add(E_TERN, 0, vty, [l, r, a, b], [], text^)
            wv = v
            if data.draw(integers(0, 3)) > 0:
                # (a value of its own: the counter isn't declared yet)
                ctx.no_move += 1
                ctx.live[lv] = False
                ctx.live[v] = False
                var a0 = self.sum_value(data, ctx, i, c)
                ctx.live[v] = True
                ctx.live[lv] = True
                ctx.no_move -= 1
                var target = self.place_expr(ctx, v, -1)
                wpre = self.add_stmt(
                    Stmt(S_ASSIGN, target, a0, -1, 0, [], [], String())
                )
            self.clauses.append(
                Clause(CL_CASE, 0, vp, -1, v, [], ctx.names[v].copy())
            )
            self.csets.append([len(self.clauses) - 1])
            if len(vbinds) > 0:
                self.freeze(ctx, v)
            self.push_binds(ctx, vbinds, -1, ctx.depth, alias=v)
            return len(self.csets) - 1
        # a sum type (and its case) with a payload of mv's type, or any
        var sums = List[Int]()
        for i in range(len(self.sums)):
            if len(self.sums[i]) < 2:
                continue
            if mv < 0:
                sums.append(i)
                continue
            for ps in self.sums[i]:
                if has(ps, ctx.types[mv]):
                    sums.append(i)
                    break
        var oty = ctx.types[mv] if mv >= 0 else self.opt_type(data, ctx)
        var use_sum = len(sums) > 0 and (oty < 0 or data.draw(booleans()))
        if not use_sum and oty < 0:
            raise Error("STUCK")
        var binds = List[Int]()
        var some: Int
        var none: Int
        var p: Int
        var ty: Int
        ctx.no_move += 1
        if use_sum:
            var i = sums[pick(data, len(sums))]
            ty = self.intern(SUM, i, -1)
            var cs = List[Int]()
            for c in range(len(self.sums[i])):
                if mv < 0 or has(self.sums[i][c], ctx.types[mv]):
                    cs.append(c)
            var c = cs[pick(data, len(cs))]
            var at = -1
            if mv >= 0:
                for j in range(len(self.sums[i][c])):
                    if self.sums[i][c][j] == ctx.types[mv]:
                        at = j
            var d = pick(data, len(self.sums[i]) - 1)
            if d >= c:
                d += 1
            some = self.sum_value(data, ctx, i, c, mv, at)
            none = self.sum_value(data, ctx, i, d)
            # (the pattern is tested after the move: mv is dead in it)
            if mv >= 0:
                ctx.live[mv] = False
            p = self.sum_pattern(data, ctx, i, [c], binds)
        else:
            ty = oty
            var t = self.cty(oty, ctx)
            var x: Int
            if mv >= 0:
                x = self.move_mark(
                    self.add(
                        E_MOVE, mv, oty, [], [], String(ctx.names[mv], "^")
                    )
                )
            else:
                x = self.gen_typed(data, ctx, oty, BODY_SIZE - 2, P_OWNED)
            some = self.add(
                E_OPT,
                1,
                oty,
                [x],
                [],
                String("Optional[", t, "](", self.exprs[x].text, ")"),
            )
            none = self.add(
                E_OPT, 0, oty, [], [], String("Optional[", t, "](None)")
            )
            if mv >= 0:
                ctx.live[mv] = False
            p = self.opt_pattern(data, ctx, oty, binds, False)
        ctx.no_move -= 1
        if mv >= 0:
            ctx.live[mv] = True  # (the body's block moves it: see gen_block)
        var l = self.add(E_VAR, lv, self.int_ty, [], [], ctx.names[lv])
        var r = self.add(E_LIT, count, self.int_ty, [], [], String(count))
        var text = String(
            "(",
            self.exprs[some].text,
            " if ",
            ctx.names[lv],
            " < ",
            count,
            " else ",
            self.exprs[none].text,
            ")",
        )
        var e = self.add(E_TERN, 0, ty, [l, r, some, none], [], text^)
        self.clauses.append(Clause(CL_CASE, 0, p, -1, -1, [e], ""))
        self.csets.append([len(self.clauses) - 1])
        self.push_binds(ctx, binds, -1, ctx.depth)
        return len(self.csets) - 1

    def wcase_vars(self, ctx: Ctx, n: Int) -> List[Int]:
        """Variables among the first n that a `while case` can test and
        its body assign: live owned or `mut` ones of the program's own sum
        types (of two cases or more), not frozen nor bound out of a
        temporary tuple."""
        var out = List[Int]()
        if getenv("DECL_FUZZ_NO_SUM_PLACES") != "":
            return out^
        for v in range(n):
            var t = ctx.types[v]
            if (
                self.tkind[t] == SUM
                and len(self.sums[self.tid[t]]) >= 2
                and ctx.live[v]
                and not ctx.excl[v]
                and (ctx.kinds[v] == V_OWNED or ctx.kinds[v] == V_MUT)
                and not has(ctx.isa_ro, v)
                and not self.tuple_bound(ctx, v)
            ):
                out.append(v)
        return out^

    def move_mark(mut self, e: Int) -> Int:
        """The move of a `while case` subject marked: the while_move
        mutant's, or its near miss's."""
        if self.mutant == MU_WHILE_MOVE:
            return self.mark(e)
        return self.mark_near(e)

    def opt_ok(self, t: Int) -> Bool:
        """Whether t can be an Optional's payload (see opt_type)."""
        var k = self.tkind[t]
        if self.where_workaround() and self.mentions_param(t):
            return False
        return k != ERR and k != COND and k != ASSOC

    def loop_uses(mut self, loop: Int, ctx: Ctx, n: Int) -> Int:
        """The loop statement, perhaps in an S_USE group with reads after
        it (the workaround below); n variables are in scope."""
        if (
            self.loop_mark == ctx.depth + 1
        ):  # this loop's body, not a nested one
            self.marked_stmts.append(loop)
            self.loop_mark = -1
        if getenv("DECL_FUZZ_NO_LOOP_STORE_WORKAROUND") != "":
            return loop
        # A variable whose last use is a field assignment in a loop is
        # destroyed on every iteration (modular/modular#7759; also when it
        # is assigned whole after the loop, and for a `mut` argument or
        # `mut self`), so the loop is followed by a read of each live owned
        # or `mut` variable. The loop and the reads form one S_USE group.
        var uses: List[Int] = [loop]
        for v in range(n):
            if ctx.kinds[v] != V_READ and ctx.live[v]:
                var place = self.place_expr(ctx, v, -1)
                uses.append(
                    self.add_stmt(
                        Stmt(S_USE, -1, place, -1, 0, [], [], String())
                    )
                )
        if len(uses) == 1:
            return loop
        return self.add_stmt(Stmt(S_USE, -1, -1, -1, 0, uses^, [], String()))

    # ---- expressions: the typing rules read backwards

    def add(
        mut self,
        kind: Int,
        a: Int,
        ty: Int,
        var kids: List[Int],
        var tys: List[Int],
        var text: String,
    ) -> Int:
        self.exprs.append(Expr(kind, a, ty, kids^, tys^, text^))
        return len(self.exprs) - 1

    def args_text(self, kids: List[Int], start: Int) -> String:
        var s = String()
        for i in range(start, len(kids)):
            if i > start:
                s += ", "
            s += self.exprs[kids[i]].text
        return s^

    def make_candidates(self, ctx: Ctx, ty: Int) -> List[Int]:
        var out = List[Int]()
        var kind = self.tkind[ty]
        # (not on a conditional type: `(A if c else B).make0(x)` is a
        # run-time ternary of types)
        if kind == INT or kind == RES or kind == COND:
            return out^
        for t in range(len(self.traits)):
            var mk = self.traits[t].make
            if (
                mk >= 0
                and self.methods[mk].rank < ctx.rank
                and self.conforms(ty, t, ctx.bounds)
            ):
                out.append(mk)
        return out^

    def mut_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """Places of type ty that can be passed as `mut` now: live mutable
        variables not used yet in this statement, or their fields. Encoded
        as v * 64 + f + 1 (f = -1 for the whole variable). For a mutable
        Span type, span_places."""
        if self.tkind[ty] == SPAN:
            return self.span_places(ctx, ty)
        var out = List[Int]()
        for v in range(len(ctx.names)):
            if (
                ctx.kinds[v] == V_READ
                or not ctx.live[v]
                or ctx.touched[v]
                or ctx.excl[v]
            ):
                continue
            if (
                ctx.from_tuple[v]
                and getenv("DECL_FUZZ_NO_TUPLE_VAR_WORKAROUND") == ""
            ):
                continue  # (see Ctx.from_tuple)
            if ctx.alias_of[v] >= 0 and self.alias_used(ctx, v):
                continue  # (see Ctx.alias_of)
            if ctx.types[v] == ty:
                out.append(v * 64)
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                if fs[f] == ty:
                    out.append(v * 64 + f + 1)
        return out^

    def span_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """The places a mutable Span parameter of type ty can take (as a
        `mut` argument, mut_places): mutable list places over its element
        type, variables and fields (v * 64 + f + 1), and mutable Span
        parameters (span_param), not used yet in this statement. Not one a
        pattern's name refers into (names_into: Mojo invalidates it, and
        FM's would be a stale snapshot), nor one an element binding `ref rN
        = l[k]` refers into (invalidated)."""
        var out = List[Int]()
        var et = self.list_elem(ty)
        if self.span_force >= 0:
            # (span_force_call's place, whatever is live into it)
            if self.list_elem(self.list_place_ty(ctx, self.span_force)) == et:
                out.append(self.span_force)
                return out^
        for q in self.list_places(ctx):
            if qk(q) >= 0:
                continue
            var v = qv(q)
            var t = self.list_place_ty(ctx, q)
            if ctx.touched[v] or ctx.excl[v] or self.list_elem(t) != et:
                continue
            if self.tkind[t] == SPAN:
                if not self.span_param(ctx, v) or v < ctx.freeze_base:
                    continue
            elif ctx.kinds[v] == V_READ or (
                ctx.alias_of[v] >= 0 and self.alias_used(ctx, v)
            ):
                continue
            if self.names_into(ctx, v):
                continue
            var r = self.alias_root(ctx, v)
            var bound = False
            for b in range(len(ctx.eref_names)):
                bound = (
                    bound
                    or self.alias_root(ctx, qv(ctx.eref_place[b] // 8)) == r
                )
            if not bound:
                out.append(q)
        return out^

    def span_borrow_ok(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a place in v can be an argument for a `Span[E, _]`
        parameter, which borrows it mutably when it's mutable to Mojo: v's
        root variable (alias_root) and the names into it unused yet in this
        statement (and not excluded), no pattern's name into it in scope
        (names_into: invalidated), and no element binding into it."""
        var r = self.alias_root(ctx, v)
        if ctx.touched[r] or ctx.excl[r] or self.names_into(ctx, v):
            return False
        if ctx.alias_of[v] >= 0 and self.alias_used(ctx, v):
            return False
        for b in range(len(ctx.eref_names)):
            if self.alias_root(ctx, qv(ctx.eref_place[b] // 8)) == r:
                return False
        return True

    def any_name_into(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a live name other than v shares v's root variable
        (alias_root): a pattern's name, a list loop's (unlike names_into),
        or a Span local."""
        var r = self.alias_root(ctx, v)
        for u in range(len(ctx.names)):
            if (
                u != v
                and ctx.live[u]
                and ctx.alias_of[u] >= 0
                and self.alias_root(ctx, u) == r
            ):
                return True
        return False

    def eref_into(self, ctx: Ctx, v: Int) -> Bool:
        """Whether an element binding `ref rN = l[k]` points into v's root
        variable (alias_root)."""
        var r = self.alias_root(ctx, v)
        for b in range(len(ctx.eref_names)):
            if self.alias_root(ctx, qv(ctx.eref_place[b] // 8)) == r:
                return True
        return False

    def span_borrow(self, mut ctx: Ctx, v: Int):
        """After a place in v is passed for a `Span[E, _]` parameter: v, its
        root variable and the names into it are unusable in the rest of
        the statement (as take_place does for a `mut` argument)."""
        ctx.excl[v] = True
        ctx.touched[v] = True
        self.exclude_aliases(ctx, v)
        var r = self.alias_root(ctx, v)
        ctx.excl[r] = True
        ctx.touched[r] = True

    def span_arg(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int
    ) raises -> Int:
        """An argument for a read-only Span parameter of type ty: a list
        place over its element type (by name, converted; or `Span(l)`), a
        span variable (a `*name` view or a Span parameter), a slice
        `x[lo:hi]` or `x[lo:]` of one the context knows the length of
        (known_lens; else lo and hi 0), or a temporary list (a value of a list type over the
        element type)."""
        var et = self.list_elem(ty)
        # (span_force_call's place, for the span_inval mutant: borrowed
        # mutably by a `Span[E, _]`)
        if (
            self.span_force >= 0
            and not self.span_imm(ty)
            and self.list_elem(self.list_place_ty(ctx, self.span_force)) == et
        ):
            return self.forced_span_arg(data, ctx, ty)
        # (for `Span[E, _]`, a place is borrowed as mutably as it is to
        # Mojo: as for a `mut` argument, its root variable isn't used yet
        # in the statement, and no pattern's name or element binding
        # refers into it, span_borrow_ok)
        var borrow = not self.span_imm(ty)
        var places = List[Int]()
        for q in self.list_places(ctx):
            if (
                not ctx.excl[qv(q)]
                and self.list_elem(self.list_place_ty(ctx, q)) == et
                and (not borrow or self.span_borrow_ok(ctx, qv(q)))
            ):
                places.append(q)
        var slices = List[Int]()
        for x in self.known_lens(ctx):
            var q = x // 8
            if (
                not ctx.excl[qv(q)]
                and self.list_elem(self.list_place_ty(ctx, q)) == et
                and (not borrow or self.span_borrow_ok(ctx, qv(q)))
                and (not borrow or self.slice_ok(ctx, qv(q)))
            ):
                slices.append(x)
        # (`x[0:]` and `x[0:0]` of any of them: in bounds whatever its
        # length)
        for q in places:
            if not has(slices, q * 8) and (
                not borrow or self.slice_ok(ctx, qv(q))
            ):
                slices.append(q * 8)
        var lts = List[Int]()
        for i in range(len(self.lists)):
            if self.lists[i] == et:
                lts.append(self.intern(LIST, LIST_BASE + i, -1))
        var forms = List[
            Int
        ]()  # (0 a place, 1 `Span(l)`, 2 a slice, 3 a value)
        if len(places) > 0:
            forms += [0, 0, 0, 1]
        if len(slices) > 0:
            forms += [2, 2, 2]
        if len(lts) > 0:
            forms.append(3)
        if len(forms) == 0:
            raise Error("STUCK")
        var form = forms[pick(data, len(forms))]
        if form == 3:
            # (owned for a `Span[E, _]`: a read could spell a place, which
            # it would borrow mutably, `l[0] < g(l)` invalidating the
            # element's reference)
            return self.gen_typed(
                data,
                ctx,
                lts[pick(data, len(lts))],
                1,
                P_OWNED if borrow else P_READ,
            )
        if form == 2:
            var x = slices[pick(data, len(slices))]
            var q = x // 8
            var n = x % 8
            var v = qv(q)
            ctx.touched[v] = True
            if not has(ctx.interior, v):
                ctx.interior.append(v)
            var le = self.lplace_spell(data, ctx, q)
            if borrow:
                self.span_borrow(ctx, v)
            return self.slice_expr(data, le, ty, n)
        var q = places[pick(data, len(places))]
        var v = qv(q)
        ctx.touched[v] = True
        var le = self.lplace_spell(data, ctx, q)
        if borrow:
            self.span_borrow(ctx, v)
        # (`Span(l)` borrows l mutably when it's mutable to Mojo, even for
        # an `ImmSpan`: not while a name or an element binding points into
        # it, which it invalidates, as span_borrow_ok)
        if (
            form == 1
            and self.tkind[self.list_place_ty(ctx, q)] == LIST
            and not self.any_name_into(ctx, v)
            and not self.eref_into(ctx, v)
        ):
            var text = String("Span(", self.exprs[le].text, ")")
            return self.add(E_SLICE, -2, ty, [le], [], text^)
        return le

    def forced_span_arg(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int
    ) raises -> Int:
        """The argument span_force_call asked for, for a Span parameter of
        type ty: its list place l by name, or `Span(l)`, marked (the
        span_inval mutant); or, with span_force_slice, a slice of it within
        the length the context knows, marked as a near miss
        (slice_live). l is unusable in the rest of the statement."""
        var q = self.span_force
        self.span_force = -1
        var v = qv(q)
        var n = self.span_force_n
        if not has(ctx.interior, v):
            ctx.interior.append(v)
        ctx.excl[v] = True
        ctx.touched[v] = True
        self.exclude_aliases(ctx, v)
        var le = self.lplace_expr(ctx, q)
        var e: Int
        if self.span_force_slice:
            e = self.mark_near(self.slice_expr(data, le, ty, n))
        elif data.draw(integers(0, 3)) == 0:
            var text = String("Span(", self.exprs[le].text, ")")
            e = self.mark(self.add(E_SLICE, -2, ty, [le], [], text^))
        else:
            e = self.mark(le)
        self.span_forced = e
        return e

    def span_force_call(
        mut self, mut data: ConjectureData, mut ctx: Ctx, q: Int, slice: Bool
    ) raises -> Int:
        """A call statement, `_ = gN(...)`, of a function with a Span
        parameter over list place q's element type that takes q though
        names into it are live (span_force, forced_span_arg): a mutable or
        inferred one, by name (the span_inval mutant) or with slice a slice
        (the slice_live near miss). -1 if no function
        fits; self.span_forced is -1 if the call took another argument (it's
        valid then)."""
        var cands = self.span_force_fns(ctx, q)
        self.span_forced = -1
        if len(cands) == 0:
            return -1
        var sf = cands[pick(data, len(cands))]
        ctx.new_statement()
        self.span_force_n = self.known_len(ctx, q)
        # (the call's other arguments don't use l's root variable: `g(p1=l,
        # p2=l[0:])` is an aliasing error; forced_span_arg takes l anyway)
        var v = qv(q)
        ctx.excl[v] = True
        self.exclude_aliases(ctx, v)
        var r = self.alias_root(ctx, v)
        ctx.excl[r] = True
        self.span_call = sf
        self.span_force = q
        self.span_force_slice = slice
        ctx.discard = True
        var e: Int
        try:
            e = self.gen(
                data,
                ctx,
                self.fns[sf].ret,
                BODY_SIZE - 1,
                P_OWNED,
                True,
                True,
                True,
            )
        finally:
            self.span_call = -1
            self.span_force = -1
            self.span_force_slice = False
        return self.add_stmt(Stmt(S_EXPR, -1, e, -1, 0, [], [], String()))

    def span_force_fns(mut self, ctx: Ctx, q: Int) -> List[Int]:
        """The functions span_force_call can call for list place q (see
        there): callable here (span_calls), with a Span parameter over q's
        element type, mutable or with its mutability inferred (not an
        `ImmSpan`), and places for their other `mut` arguments."""
        var et = self.list_elem(self.list_place_ty(ctx, q))
        var cands = List[Int]()
        for f in self.span_calls(ctx, False):
            var needed = List[Int]()
            var found = False
            for j in range(len(self.fns[f].params)):
                var pt = self.fns[f].params[j]
                var fits = (
                    not found
                    and self.tkind[pt] == SPAN
                    and self.list_elem(pt) == et
                    and not self.span_imm(pt)
                )
                if fits:
                    found = True
                elif self.fns[f].convs[j] == CONV_MUT:
                    needed.append(pt)
            if found and (len(needed) == 0 or self.places_for(ctx, needed)):
                cands.append(f)
        return cands^

    def slice_expr(
        mut self, mut data: ConjectureData, le: Int, ty: Int, n: Int
    ) raises -> Int:
        """A slice of list place le (spelled), of span type ty: `x[lo:hi]`
        or `x[lo:]`, 0 <= lo <= hi <= n, n a length x is known to have at
        least (E_SLICE, a = lo * 64 + hi + 1, hi = -1 for none)."""
        var lo = pick(data, n + 1)
        var hi = -1
        if data.draw(booleans()):
            hi = lo + pick(data, n - lo + 1)
        var text = String(self.exprs[le].text, "[", lo, ":")
        if hi >= 0:
            text += String(hi)
        text += "]"
        return self.add(E_SLICE, lo * 64 + hi + 1, ty, [le], [], text^)

    def known_len(mut self, ctx: Ctx, q: Int) -> Int:
        """The most elements the context knows list place q has (known_lens),
        else 0."""
        var n = 0
        for x in self.known_lens(ctx):
            if x // 8 == q:
                n = max(n, x % 8)
        return n

    def slice_ok(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a slice of a place in v can be borrowed mutably here: not
        in the value of an assignment to v's root variable (assign_root).
        `x = g(x[0:])` is "aliasing values passed mutably to 'p' argument
        and constructed as a result", though `x = g(x)` and `x =
        g(Span(x))` compile (mojo-bugs/unfiled/slice-result-alias; unless
        DECL_FUZZ_NO_SLICE_ASSIGN_WORKAROUND=1)."""
        return (
            self.assign_root < 0
            or self.alias_root(ctx, v) != self.assign_root
            or getenv("DECL_FUZZ_NO_SLICE_ASSIGN_WORKAROUND") != ""
        )

    def mut_slices_ok(self) -> Bool:
        """Whether a mutable Span parameter's argument can be a slice,
        `g(l[1:])`, or `Span(l)`: unless DECL_FUZZ_NO_MUT_SLICES=1."""
        return getenv("DECL_FUZZ_NO_MUT_SLICES") == ""

    def alias_used(self, ctx: Ctx, v: Int) -> Bool:
        """Whether the variable a name v refers into, or another name
        into it, is used in the statement already (names into names too,
        alias_root)."""
        var a = self.alias_root(ctx, v)
        if ctx.touched[a] or ctx.excl[a]:
            return True
        for w in range(len(ctx.names)):
            if (
                w != v
                and ctx.alias_of[w] >= 0
                and self.alias_root(ctx, w) == a
                and (ctx.touched[w] or ctx.excl[w])
            ):
                return True
        return False

    def aliased(self, ctx: Ctx, v: Int, w: Int) -> Bool:
        """Whether v and w share a union place's origin: one is a name
        into the other's place, or both are names into one place (names
        into names too, alias_root)."""
        if ctx.alias_of[v] < 0 and ctx.alias_of[w] < 0:
            return False
        return self.alias_root(ctx, v) == self.alias_root(ctx, w)

    def exclude_aliases(self, mut ctx: Ctx, v: Int):
        """For a name v into a union place passed `mut`: the variable and
        its other names are unusable in the statement (names into names
        too, alias_root)."""
        if ctx.alias_of[v] < 0:
            return
        var a = self.alias_root(ctx, v)
        ctx.excl[a] = True
        for w in range(len(ctx.names)):
            if ctx.alias_of[w] >= 0 and self.alias_root(ctx, w) == a:
                ctx.excl[w] = True

    def take_place(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        recv: Bool = False,
    ) raises -> Int:
        if self.span_force >= 0 and self.tkind[ty] == SPAN:
            var places = self.span_places(ctx, ty)
            if len(places) > 0:
                return self.forced_span_arg(data, ctx, ty)
        # mutants: a read place, one overlapping an earlier `mut` argument,
        # or one of another type (not for a receiver: another type may
        # have the same method)
        var bad = List[Int]()
        if self.wants(MU_MUT_READ):
            bad = self.read_places(ctx, ty)
        elif self.wants(MU_ALIAS):
            bad = self.alias_places(ctx, ty)
        elif self.wants(MU_TYPE) and not recv:
            for t in ctx.pool.copy():
                # (for a mutable Span, not a list of its elements, which
                # converts)
                if t != ty and not (
                    self.tkind[ty] == SPAN
                    and self.tkind[t] == LIST
                    and self.list_elem(t) == self.list_elem(ty)
                ):
                    bad += self.mut_places(ctx, t)
        var places = self.mut_places(ctx, ty)
        if self.wants_near(NR_DISJOINT):
            # another field of a variable a field of which is taken
            var good = self.disjoint_places(ctx, ty)
            if len(good) > 0 and (
                len(places) == 0 or self.near_chance(data, NR_DISJOINT)
            ):
                self.chances += Int(len(places) == 0)
                var p = good[pick(data, len(good))]
                ctx.touched[p // 64] = True
                ctx.taken.append(p)
                return self.mark_near(
                    self.spell(data, ctx, p // 64, p % 64 - 1, True)
                )
        if len(bad) > 0 and (
            # (places_for let the call go ahead for the mutant)
            len(places) == 0
            or self.chance(data, self.mutant)
        ):
            self.chances += Int(len(places) == 0)
            var p = bad[pick(data, len(bad))]
            ctx.touched[p // 64] = True
            return self.mark(self.spell(data, ctx, p // 64, p % 64 - 1))
        if len(places) == 0:
            raise Error("STUCK")
        var p = places[pick(data, len(places))]
        var v = p // 64
        # (for a mutable Span parameter, half the time a slice of the
        # place, or `Span(l)`, written back: within the length the context
        # knows, taken before v is excluded)
        var slice = -1
        if (
            self.tkind[ty] == SPAN
            and self.mut_slices_ok()
            and self.slice_ok(ctx, v)
            and data.draw(booleans())
        ):
            slice = self.known_len(ctx, p)
            if not has(ctx.interior, v):
                ctx.interior.append(v)
        ctx.excl[v] = True
        ctx.touched[v] = True
        self.exclude_aliases(ctx, v)
        ctx.taken.append(p)
        var e = self.spell(data, ctx, v, p % 64 - 1, True)
        if not recv and self.tkind[ty] != SPAN:
            e = self.union_wrap(data, ctx, e, v, p % 64 - 1, True)
        if slice >= 0:
            if (
                data.draw(integers(0, 3)) == 0
                and self.tkind[self.list_place_ty(ctx, p)] == LIST
            ):
                var text = String("Span(", self.exprs[e].text, ")")
                return self.add(E_SLICE, -2, ty, [e], [], text^)
            return self.slice_expr(data, e, ty, slice)
        return e

    def callable_here(
        mut self, ctx: Ctx, m: Int, recv: Int, stmt_root: Bool
    ) -> Bool:
        """Whether the `mut` arguments m needs have places now."""
        if not self.has_mut(m):
            return True
        if not stmt_root:
            return False
        var needed = List[Int]()
        if self.methods[m].self_conv == CONV_MUT:
            needed.append(recv)
        var params = self.method_params(m, recv)
        for j in range(len(params)):
            if self.methods[m].convs[j] == CONV_MUT:
                needed.append(params[j])
        return self.places_for(ctx, needed)

    def places_for(mut self, ctx: Ctx, needed: List[Int]) -> Bool:
        """Whether each type in `needed` has a `mut` place, all with
        different root variables (greedily). For a mut_read or alias
        mutant, one of them may have only a read place, or one sharing a
        root variable: take_place makes the mutant there. So may one for
        a disjoint near miss (another field of a root variable used)."""
        var used = List[Int]()
        var spare = (
            self.wants(MU_MUT_READ)
            or self.wants(MU_ALIAS)
            or self.wants_near(NR_DISJOINT)
        )
        for ty in needed:
            var found = False
            var places = self.mut_places(ctx, ty)
            for p in places:
                if not has(used, p // 64):
                    used.append(p // 64)
                    found = True
                    break
            if found:
                continue
            if spare and (
                len(places)
                > 0 if not self.wants(MU_MUT_READ) else len(
                    self.read_places(ctx, ty)
                )
                > 0
            ):
                spare = False
                continue
            return False
        return True

    def mut_receivers(self, ctx: Ctx) -> List[Int]:
        """Types in the pool with a `mut self` method callable here."""
        var out = List[Int]()
        for r in ctx.pool:
            var rk = self.tkind[r]
            if rk == INT or rk == RES:
                continue
            for m in self.methods_on(r, ctx.bounds):
                if (
                    self.methods[m].self_conv == CONV_MUT
                    and self.methods[m].rank < ctx.rank
                ):
                    out.append(r)
                    break
        return out^

    def mut_call_types(mut self, ctx: Ctx) -> List[Int]:
        """Result types of the methods and non-generic functions with `mut`
        arguments that can be called now."""
        var out = List[Int]()
        for r in ctx.pool.copy():
            var rk = self.tkind[r]
            if rk == INT or rk == RES:
                continue
            for m in self.methods_on(r, ctx.bounds):
                if (
                    self.has_mut(m)
                    and not self.is_generic_method(m)
                    and self.methods[m].rank < ctx.rank
                    and self.raise_ok(ctx, self.method_raise(m, r))
                    and self.callable_here(ctx, m, r, True)
                ):
                    var ret = self.method_ret(m, r)
                    if not has(out, ret):
                        out.append(ret)
        for f in range(len(self.fns)):
            if (
                len(self.fns[f].bounds) > 0
                or self.fns[f].rank >= ctx.rank
                or not has(self.fns[f].convs, CONV_MUT)
                or not self.raise_ok(ctx, self.fns[f].raise_ty)
            ):
                continue
            var needed = List[Int]()
            for j in range(len(self.fns[f].params)):
                if self.fns[f].convs[j] == CONV_MUT:
                    needed.append(self.fns[f].params[j])
            if self.places_for(ctx, needed) and not has(out, self.fns[f].ret):
                out.append(self.fns[f].ret)
        return out^

    def gen_args(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        params: List[Int],
        convs: List[Int],
        size: Int,
        mut_call: Bool,
        convert: Bool = False,
        opt_ok: Bool = False,
    ) raises -> List[Int]:
        """A call's arguments, in order (perhaps implicitly converted, with
        convert; an Optional one, with opt_ok or without convert). For a move_copy near miss, after
        an argument `x^` (not an Int), the later ones may use x: Mojo moves
        it at the call, after evaluating them. Not as a place passed read,
        which would borrow it (an aliasing error): such an argument gets
        `.copy()`, or is drawn again without x if its type isn't
        Copyable."""
        # (a struct can contain itself through associated types: B's field
        # `Self.T.E0.E0` in B[S], with S.E0 = C and C.E0 = B[S]; values of
        # it can't be made)
        if ctx.nest > MAX_NEST:
            raise Error("STUCK")
        ctx.nest += 1
        var kids = List[Int]()
        var moved = -1
        var moved_kind = 0
        for j in range(len(params)):
            var later = j < len(params) - 1
            if moved < 0 or not self.wants_near(NR_MOVE_COPY):
                var k = self.gen_arg(
                    data,
                    ctx,
                    params[j],
                    convs[j],
                    size,
                    mut_call,
                    later,
                    convert,
                    opt_ok,
                )
                kids.append(k)
                if (
                    moved < 0
                    and self.wants_near(NR_MOVE_COPY)
                    and self.exprs[k].kind == E_MOVE
                    and self.exprs[k].ty != self.int_ty
                ):
                    moved = self.exprs[k].a
                    moved_kind = ctx.kinds[moved]
                continue
            # x usable, as a read variable (so neither moved nor `mut`)
            ctx.live[moved] = True
            ctx.kinds[moved] = V_READ
            var saved = ctx.copy()
            var state = self.mutation_state()
            var k = self.gen_arg(
                data,
                ctx,
                params[j],
                convs[j],
                size,
                mut_call,
                later,
                convert,
                opt_ok,
            )
            ctx.live[moved] = False
            ctx.kinds[moved] = moved_kind
            if (
                convs[j] == CONV_READ
                and params[j] != self.int_ty
                and self.borrows_var(k, moved)
            ):
                if self.cap_of(params[j], ctx.bounds) >= CAP_C:
                    var text = String(self.exprs[k].text, ".copy()")
                    k = self.add(E_COPY, 0, params[j], [k], [], text^)
                else:
                    ctx = saved^
                    self.restore_mutation(state)
                    ctx.live[moved] = False
                    ctx.kinds[moved] = moved_kind
                    k = self.gen_arg(
                        data,
                        ctx,
                        params[j],
                        convs[j],
                        size,
                        mut_call,
                        later,
                        convert,
                        opt_ok,
                    )
            if self.uses_var(k, moved):
                k = self.mark_near(k)
            kids.append(k)
        # (where_workaround: a T place passed for a T parameter is
        # rejected too, `g1[Self.T](self.f0)`)
        for j in range(len(kids)):
            if convs[j] != CONV_MUT:
                kids[j] = self.where_copies([kids[j]])[0]
        ctx.nest -= 1
        return kids^

    def gen_arg(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        conv: Int,
        size: Int,
        mut_call: Bool = False,
        later: Bool = False,
        convert: Bool = False,
        opt_ok: Bool = False,
    ) raises -> Int:
        """An argument; mut_call says the call has `mut` arguments, later
        that more arguments follow this one, convert that it may be
        implicitly converted, and opt_ok that an Optional one may be (the
        callee isn't overloaded)."""
        if (
            conv != CONV_MUT
            and self.tkind[ty] == OPT
            and (opt_ok or not convert)
        ):
            var e = self.opt_implicit(data, ctx, ty, size)
            if e >= 0:
                return e
        if conv == CONV_MUT:
            # MU_CONV: a place of a type that converts to ty (a reference
            # can't be converted)
            if convert and self.wants(MU_CONV) and not self.in_branch(ctx):
                var froms = List[Int]()
                for f in self.convs_into(ty, MAX_RANK + 2):
                    var a = self.fns[f].params[0]
                    if len(self.mut_places(ctx, a)) > 0:
                        froms.append(a)
                if len(froms) > 0 and self.chance(data, MU_CONV):
                    var a = froms[pick(data, len(froms))]
                    return self.mark(self.take_place(data, ctx, a))
            return self.take_place(data, ctx, ty)
        if conv == CONV_READ and ty != self.int_ty:
            # near misses: a read argument that is a field disjoint from a
            # `mut` one, or that overlaps a value read already
            var good = List[Int]()
            if mut_call and self.wants_near(NR_DISJOINT):
                good = self.disjoint_places(ctx, ty)
            elif self.wants_near(NR_READ_ALIAS):
                good = self.read_alias_places(ctx, ty)
            if len(good) > 0 and self.near_chance(data, self.near):
                var p = good[pick(data, len(good))]
                ctx.touched[p // 64] = True
                return self.mark_near(
                    self.spell(data, ctx, p // 64, p % 64 - 1)
                )
        if (
            conv == CONV_VAR
            and later
            and ty != self.int_ty
            and ctx.no_move == 0
            and self.wants_near(NR_MOVE_COPY)
        ):
            # `x^`, so that the later arguments may use x (gen_args)
            var owned = List[Int]()
            for v in self.owned_vars(ctx, len(ctx.names)):
                if (
                    ctx.types[v] == ty
                    and not ctx.touched[v]
                    and not ctx.excl[v]
                ):
                    owned.append(v)
            if len(owned) > 0 and self.near_chance(data, NR_MOVE_COPY):
                var v = owned[pick(data, len(owned))]
                ctx.live[v] = False
                ctx.move_depth[v] = ctx.depth
                ctx.touched[v] = True
                return self.add(
                    E_MOVE, v, ty, [], [], String(ctx.names[v], "^")
                )
        if (
            conv == CONV_READ
            and mut_call
            and ty != self.int_ty
            and self.wants(MU_ALIAS)
        ):
            # a read argument overlapping a `mut` one (an Int is passed by
            # value, so it may)
            var bad = self.alias_places(ctx, ty)
            if len(bad) > 0 and self.chance(data, MU_ALIAS):
                var p = bad[pick(data, len(bad))]
                return self.mark(self.spell(data, ctx, p // 64, p % 64 - 1))
        if convert:
            var e = self.gen_conv(data, ctx, ty, conv, size)
            if e >= 0:
                return e
        var e = self.gen_typed(
            data, ctx, ty, size, P_OWNED if conv == CONV_VAR else P_READ
        )
        var arm = self.refine(ty)
        if (
            conv == CONV_VAR
            and self.tkind[ty] == COND
            and self.tkind[arm] != COND
            and self.cap_of(arm, ctx.bounds) == CAP_IC
            and self.cap_of_any(ty) < CAP_IC
            and self.exprs[e].kind != E_COPY
            and getenv("DECL_FUZZ_NO_COND_COPY_WORKAROUND") == ""
        ):
            # (as in gen_ret, #7835: an ImplicitlyCopyable place passed to
            # a `var` parameter of a conditional type, here a type
            # parameter bound to one, `g0[3, (Self if c else S1)](..., self)`
            # where a `where` decides c, is "cannot implicitly convert
            # 'V0[n]' value to 'V0[n]'": copy explicitly)
            var text = String("(", self.exprs[e].text, ").copy()")
            e = self.add(E_COPY, 0, arm, [e], [], text^)
        return e

    def gen(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        var ty: Int,
        size: Int,
        pos: Int,
        root: Bool = False,
        stmt_root: Bool = False,
        prefer_mut: Bool = False,
    ) raises -> Int:
        """An expression of type ty in ctx (Γ ⊢ ? : ty), for position pos.
        At the root of an entry point, only calls and associated constants,
        if there are any. Calls with `mut` arguments only at the root of a
        statement; with prefer_mut, only those if there are any."""
        if self.tkind[ty] == COND and self.assume_dead(ctx):
            raise Error("STUCK")
        ty = self.refine(ty)
        var kind = self.tkind[ty]
        var cap = self.cap_of(ty, ctx.bounds)
        var discard = ctx.discard
        ctx.discard = False
        if kind == SPAN:  # (a read-only Span parameter's argument)
            return self.span_arg(data, ctx, ty)

        # a value of a conditional type whose arm a `comptime if` (in
        # another form), a `where` or an assert picks, used as the arm's
        # (cond_refine)
        if self.wants_near(NR_COND) and not self.assume_dead(ctx):
            var cands = List[Int]()
            for v in self.refined:
                if (
                    v < len(ctx.types)
                    and ctx.live[v]
                    and not ctx.excl[v]
                    and ctx.types[v] == ty
                    and (pos == P_READ or cap >= CAP_C)
                ):
                    cands.append(v)
            if len(cands) > 0 and self.near_chance(data, NR_COND):
                var v = cands[pick(data, len(cands))]
                var e = self.spell(data, ctx, v, -1)
                if pos == P_OWNED and cap == CAP_C:
                    var text = String(self.exprs[e].text, ".copy()")
                    e = self.add(E_COPY, 0, ty, [e], [], text^)
                return self.mark_near(e)

        if self.wants(MU_USE_MOVED):
            var dead = List[Int]()
            for v in self.moved_vars(ctx):
                if ctx.types[v] == ty:
                    dead.append(v)
            if (
                len(dead) > 0
                and not self.in_branch(ctx)
                and not self.in_const_if(ctx)
                and self.chance(data, MU_USE_MOVED)
            ):
                var v = dead[pick(data, len(dead))]
                # (through a binding: a `ref` outliving its origin)
                var e = self.spell(data, ctx, v, -1)
                if pos == P_OWNED and cap == CAP_C:
                    var text = String(self.exprs[e].text, ".copy()")
                    e = self.add(E_COPY, 0, ty, [e], [], text^)
                elif pos == P_OWNED and cap == CAP_M:
                    var text = String(ctx.names[v], "^")
                    e = self.add(E_MOVE, v, ty, [], [], text^)
                return self.mark(e)
        if self.wants(MU_MOVE_READ) and pos == P_OWNED and not self.trivial(ty):
            # (a read Int is passed by value, so it may be moved)
            var reads = List[Int]()
            for v in range(ctx.freeze_base, len(ctx.names)):
                if (
                    ctx.kinds[v] == V_READ
                    and ctx.live[v]
                    and not ctx.excl[v]
                    and ctx.types[v] == ty
                    and not has(ctx.isa_ro, v)
                ):
                    reads.append(v)
            if len(reads) > 0 and self.chance(data, MU_MOVE_READ):
                var v = reads[pick(data, len(reads))]
                ctx.touched[v] = True
                var text = String(ctx.names[v], "^")
                return self.mark(self.add(E_MOVE, v, ty, [], [], text^))

        if self.wants(MU_REF_MOVE) and pos == P_OWNED and not self.trivial(ty):
            # `^` on a place spelled through a `ref`
            var texts = List[String]()
            for v in range(len(ctx.names)):
                if not ctx.live[v] or ctx.excl[v]:
                    continue
                var vty = ctx.types[v]
                var fs = self.fields_of(vty)
                for f in range(len(fs)):
                    if fs[f] == ty and self.has_accessor(vty, f):
                        texts.append(String(ctx.names[v], ".f", f, "_ref()"))
                for b in range(len(ctx.ref_names)):
                    if ctx.ref_var[b] != v:
                        continue
                    var f = ctx.ref_field[b]
                    if (vty if f < 0 else fs[f]) == ty:
                        texts.append(ctx.ref_names[b])
                    elif f < 0:
                        for g in range(len(fs)):
                            if fs[g] == ty:
                                texts.append(
                                    String(
                                        ctx.ref_names[b],
                                        ".",
                                        self.field_name(vty, g),
                                    )
                                )
            if len(texts) > 0 and self.chance(data, MU_REF_MOVE):
                var text = String(texts[pick(data, len(texts))], "^")
                return self.mark(self.add(E_LIT, 0, ty, [], [], text^))

        if size > 0 and self.wants(MU_RAISE_CTX):
            var rc = self.raise_ctx_call(data, ctx, ty, size)
            if rc >= 0:
                return rc
        if size > 0 and (self.wants(MU_WHERE) or self.wants_near(NR_WHERE)):
            var g = self.gated_call(data, ctx, ty, size, pos)
            if g >= 0:
                return g

        # T-Var, and fields of variables (so that `self.f0` is a ground
        # term for `Self.T`), each used as the position allows
        var atom_vars = List[Int]()
        var atom_fields = List[Int]()
        var atom_modes = List[Int]()
        for v in range(len(ctx.types)):
            if not ctx.live[v] or ctx.excl[v]:
                continue
            if self.assume_dead(ctx) and (
                self.tkind[ctx.types[v]] == COND or has(self.refined, v)
            ):
                continue
            if ctx.types[v] == ty:
                if pos == P_READ or cap == CAP_IC:
                    atom_vars.append(v)
                    atom_fields.append(-1)
                    atom_modes.append(A_PLAIN)
                if pos == P_OWNED and cap == CAP_C:
                    atom_vars.append(v)
                    atom_fields.append(-1)
                    atom_modes.append(A_COPY)
                # `_ = x^` doesn't move x in Mojo (it keeps x alive, like
                # `_ = x`), so mutants have no moves there; stage 2 keeps
                # them, as treating x as moved is only stricter
                if (
                    pos == P_OWNED
                    and ctx.kinds[v] == V_OWNED
                    and not ctx.touched[v]
                    and ctx.no_move == 0
                    and not (discard and self.mutant >= 0)
                    and not self.tuple_bound(ctx, v)
                ):
                    atom_vars.append(v)
                    atom_fields.append(-1)
                    atom_modes.append(A_MOVE)
            var fs = self.fields_of(ctx.types[v])
            for f in range(len(fs)):
                if fs[f] != ty:
                    continue
                if pos == P_READ or cap == CAP_IC:
                    atom_vars.append(v)
                    atom_fields.append(f)
                    atom_modes.append(A_PLAIN)
                elif cap == CAP_C:
                    atom_vars.append(v)
                    atom_fields.append(f)
                    atom_modes.append(A_COPY)
        var makes = self.make_candidates(ctx, ty)
        # `v[A]`, for a variable an `isa` test says holds an A
        var vget = List[Int]()
        for x in ctx.isa:
            var v = x // 32
            if (
                v < len(ctx.types)
                and ctx.live[v]
                and not ctx.excl[v]
                and self.alt_type(ctx.types[v], (x // 2) % 16) == ty
                and (pos == P_READ or cap >= CAP_C)
            ):
                vget.append(x)
        # `V[k].n` and `Self.n`
        var valn = List[Int]()
        if kind == INT:
            for t in ctx.pool:
                if self.is_valued(t):
                    valn.append(t)

        # candidates for each rule; FJ: one rule among the possible ones
        var field_recv = List[Int]()
        var field_idx = List[Int]()
        var meth_recv = List[Int]()
        var meth_id = List[Int]()
        var k_recv = List[Int]()
        var k_trait = List[Int]()
        var call_fn = List[Int]()
        if size > 0:
            var recvs = ctx.pool.copy()
            recvs += self.cond_types(ctx)
            for i in range(len(recvs)):
                var r = recvs[i]
                var rk = self.tkind[r]
                if rk == INT and len(self.simd_traits) == 0:
                    continue
                if rk == COND:
                    # (through traits both arms conform to; cond_meth: a
                    # method only one arm has)
                    for m in self.methods_on(r, ctx.bounds):
                        if (
                            self.methods[m].rank < ctx.rank
                            and self.raise_ok(ctx, self.method_raise(m, r))
                            and self.method_fit(m, r, ty, ctx) > -2
                            and self.callable_here(ctx, m, r, stmt_root)
                        ):
                            meth_recv.append(r)
                            meth_id.append(m)
                    if self.wants(MU_COND_METH) and not self.in_branch(ctx):
                        for m in self.cond_meth_cands(r, ty, ctx):
                            meth_recv.append(r)
                            meth_id.append(m)
                    continue
                if pos == P_READ or cap >= CAP_C:
                    var fs = self.fields_of(r)
                    for f in range(len(fs)):
                        if fs[f] == ty:
                            field_recv.append(r)
                            field_idx.append(f)
                if rk == RES:
                    continue
                var ms = self.methods_on(r, ctx.bounds)
                if (
                    self.wants(MU_VWHERE)
                    and rk == STRUCT
                    and not self.in_branch(ctx)
                ):
                    # (gated methods whose `where` fails for r: choosing
                    # one is the vwhere mutant's chance)
                    for m in self.structs[self.tid[r]].own:
                        if not self.mw_holds(m, r):
                            ms.append(m)
                # (raising ones only where the error goes; one that nothing
                # catches is the raise_ctx mutant's chance)
                var ctx_bad = self.wants(MU_RAISE_CTX) and self.raise_ctx_here(
                    ctx
                )
                for m in ms:
                    if (
                        self.methods[m].rank < ctx.rank
                        and (
                            ctx_bad
                            or self.raise_ok(ctx, self.method_raise(m, r))
                        )
                        and self.method_fit(m, r, ty, ctx) > -2
                        and self.callable_here(ctx, m, r, stmt_root)
                    ):
                        meth_recv.append(r)
                        meth_id.append(m)
                if kind == INT:
                    for t in range(len(self.traits)):
                        if self.traits[t].has_k and self.conforms(
                            r, t, ctx.bounds
                        ):
                            k_recv.append(r)
                            k_trait.append(t)
            for f in range(len(self.fns)):
                if self.fns[f].rank >= ctx.rank or not self.raise_ok(
                    ctx, self.fns[f].raise_ty
                ):
                    continue
                if has(self.fns[f].convs, CONV_MUT):
                    if not stmt_root:
                        continue
                    if len(self.fns[f].bounds) == 0:
                        var needed = List[Int]()
                        for j in range(len(self.fns[f].params)):
                            if self.fns[f].convs[j] == CONV_MUT:
                                needed.append(self.fns[f].params[j])
                        if not self.places_for(ctx, needed):
                            continue
                if len(self.call_assignment(f, ty, ctx)) > 0 or (
                    len(self.fns[f].bounds) == 0 and self.fns[f].ret == ty
                ):
                    call_fn.append(f)

        # Unlike fj-qc, the rules aren't equally likely: a rule appears
        # in the list as many times as its weight, so that dispatch, calls
        # and associated constants are reached often. The simplest rules
        # still come first, where shrinking leads.
        var rules = List[Int]()
        if kind == INT or len(atom_vars) > 0:
            rules.append(R_ATOM)
        if len(valn) > 0:
            rules.append(R_VALN)
        if kind == INT and size > 0:
            for pd in self.packs:
                if pd.rank < ctx.rank:
                    rules += [R_PACK, R_PACK]
                    # (more of them at a statement's root, for the
                    # pack_mut kinds: where `mut` ones go)
                    if stmt_root and (
                        self.mutant == MU_PACK_MUT or self.near == NR_PACK_MUT
                    ):
                        rules += [R_PACK, R_PACK, R_PACK, R_PACK]
                    break
        if kind == STRUCT or kind == RES:
            rules.append(R_NEW)
        if kind == VARIANT:
            rules += [R_VNEW, R_VNEW]
        if kind == SUM:
            rules += [R_SUM, R_SUM]
        if kind == LIST:
            rules += [R_LIST, R_LIST]
        if kind == OPT:
            rules += [R_OPT, R_OPT]
        var known = self.has_known(ctx, ty)
        if known:
            rules += [R_OGET, R_OGET]
        if len(self.index_reads(ctx, ty)) > 0:
            rules += [R_INDEX, R_INDEX]
        if size > 0:
            for o in ctx.pool:
                if self.tkind[o] == OPT and self.opt_payload(o) == ty:
                    rules.append(R_ORELSE)
                    break
            # (a payload that is only Movable can't be copied out: only
            # taken, or left uncopied by an opt_copy mutant)
            var ovs = self.opt_vars(ctx, ty, False)
            if len(ovs) > 0 and (
                cap >= CAP_C
                or len(self.opt_vars(ctx, ty, True)) > 0
                or self.wants(MU_OPT_COPY)
            ):
                rules.append(R_OGET)
                if self.opt_kind():
                    rules.append(R_OGET)
                if self.wants(MU_OPT_TAKE):
                    # (often, where a read parameter could be taken)
                    for q in ovs:
                        var u = q // 64
                        if ctx.kinds[u] == V_READ and ctx.fixed[u]:
                            rules += [R_OGET, R_OGET, R_OGET, R_OGET]
                            break
            if kind == INT and (
                len(self.opt_int_types(ctx)) > 0
                or len(self.opt_int_types(ctx, False)) > 0
            ):
                rules.append(R_OEQ)
                if self.wants_near(NR_OPT_NONE):
                    rules += [R_OEQ, R_OEQ]
        if kind == INT and size > 0 and len(self.list_vars(ctx)) > 0:
            rules += [R_LEN, R_LEN]
        if len(vget) > 0:
            rules += [R_VGET, R_VGET]
        if len(makes) > 0:
            rules += [R_MAKE, R_MAKE]
        if size > 0:
            if kind == INT:
                rules.append(R_BIN)
            if not self.where_workaround():
                rules.append(R_TERN)
            if len(field_recv) > 0:
                rules.append(R_FIELD)
            if len(meth_recv) > 0:
                rules += [R_METHOD, R_METHOD, R_METHOD, R_METHOD]
                # (a receiver of a conditional type is rarer: when one
                # fits, mostly it)
                var cr = List[Int]()
                var cm = List[Int]()
                for i in range(len(meth_recv)):
                    if self.tkind[meth_recv[i]] == COND:
                        cr.append(meth_recv[i])
                        cm.append(meth_id[i])
                if len(cr) > 0 and data.draw(integers(0, 3)) > 0:
                    rules += [R_METHOD, R_METHOD, R_METHOD, R_METHOD]
                    meth_recv = cr^
                    meth_id = cm^
            if len(k_recv) > 0:
                rules += [R_K, R_K]
            if len(call_fn) > 0:
                rules += [R_CALL, R_CALL, R_CALL]
                # (functions with a conditional result type fit few
                # positions: when one does, it's mostly the one called)
                var cr = List[Int]()
                for f in call_fn:
                    if self.tkind[self.fns[f].ret] == COND:
                        cr.append(f)
                if len(cr) > 0 and data.draw(integers(0, 3)) > 0:
                    rules += [R_CALL, R_CALL, R_CALL, R_CALL, R_CALL, R_CALL]
                    call_fn = cr^
                # (in a `try` body, raising calls are the point)
                if ctx.catching > 0:
                    var raising = List[Int]()
                    for f in call_fn:
                        if self.fns[f].raise_ty != -1:
                            raising.append(f)
                    if len(raising) > 0:
                        rules += [R_CALL, R_CALL, R_CALL]
                        if data.draw(booleans()):
                            call_fn = raising^
        var force_call = False
        # (a call statement for a function with a Span parameter: only it)
        if stmt_root and self.span_call >= 0:
            var sf = self.span_call
            self.span_call = -1
            if has(call_fn, sf):
                call_fn = [sf]
                meth_recv = List[Int]()
                meth_id = List[Int]()
                force_call = True
        if prefer_mut and not force_call:
            var mr = List[Int]()
            var mm = List[Int]()
            for i in range(len(meth_id)):
                if self.has_mut(meth_id[i]):
                    mr.append(meth_recv[i])
                    mm.append(meth_id[i])
            var mf = List[Int]()
            for f in call_fn:
                if has(self.fns[f].convs, CONV_MUT):
                    mf.append(f)
            if len(mm) > 0 or len(mf) > 0:
                meth_recv = mr^
                meth_id = mm^
                call_fn = mf^
                rules = List[Int]()
                if len(meth_id) > 0:
                    rules.append(R_METHOD)
                if len(call_fn) > 0:
                    rules.append(R_CALL)
        if force_call:
            rules = [R_CALL]
        if root:
            var calls = List[Int]()
            for r in rules:
                if r == R_METHOD or r == R_CALL or r == R_K or r == R_PACK:
                    calls.append(r)
            if len(calls) > 0:
                rules = calls^
        if len(rules) == 0:
            raise Error("STUCK")
        # Try a rule; if it gets stuck (a `mut` place or the only variable
        # of a type parameter's type was taken earlier in the statement),
        # restore Γ and try another: bounded backtracking, which fj-qc
        # avoids and Pałka et al. use.
        var c = Cands(
            atom_vars^,
            atom_fields^,
            atom_modes^,
            makes^,
            field_recv^,
            field_idx^,
            meth_recv^,
            meth_id^,
            k_recv^,
            k_trait^,
            call_fn^,
            valn^,
            vget^,
        )
        while len(rules) > 0:
            var rule = rules[pick(data, len(rules))]
            var saved = ctx.copy()
            var state = self.mutation_state()
            try:
                self.pack_root = stmt_root
                return self.apply_rule(
                    data, ctx, rule, ty, size, pos, c, discard
                )
            except e:
                if String(e) != "STUCK":
                    raise e^
                ctx = saved^
                self.restore_mutation(state)
                var rest = List[Int]()
                for r in rules:
                    if r != rule:
                        rest.append(r)
                rules = rest^
        raise Error("STUCK")

    def mut_moved(self, ctx: Ctx) -> Bool:
        """Whether a `mut` argument (not a `deinit self`) is moved now: an
        error leaving the function then is "use of uninitialized value"
        at the raise point, as a `return` would be. (Declared `mut`: a
        `try` makes it read-only while its handlers are drawn, where a
        raising call's error leaves the function.)"""
        for v in range(len(ctx.names)):
            if (
                (ctx.kinds[v] == V_MUT or ctx.was_mut[v])
                and not ctx.live[v]
                and not self.is_deinit_self(v)
            ):
                return True
        return False

    def raise_ok(self, ctx: Ctx, r: Int) -> Bool:
        """Whether a call raising r (FnDecl.raise_ty) can go here: in a `try`
        body (its handlers will cover r), or where the error propagates
        (`raises`, or `raises Xr`), but not where a field is moved out
        (ctx.no_exit: an exit would leave the variable partly moved)."""
        if r == -1:
            return True
        if ctx.no_exit > 0 and ctx.catching <= ctx.exit_catch:
            return False
        if ctx.catching == 0 and self.mut_moved(ctx):
            return False
        if ctx.fin_type != -9 and ctx.catching == ctx.fin_catch:
            if r != ctx.fin_type:
                return False
        if ctx.catching > 0:
            # Mojo crashes on a `try` whose raising call is in a dead
            # branch (`if False:`) and is followed by another statement
            # (modular/modular#7813): none in a
            # constant `if`, or a ternary's branch, there
            if (ctx.const_if > 0 or ctx.no_move > 0) and getenv(
                "DECL_FUZZ_NO_DEAD_RAISE_WORKAROUND"
            ) == "":
                return False
            return True
        return ctx.raise_ty == -2 or (r >= 0 and ctx.raise_ty == r)

    def lf_key(self, ctx: Ctx, v: Int, f: Int) -> String:
        """The key of field f of variable v in Ctx.lf_loop and lf_block."""
        return String(ctx.names[v], ".", f)

    def lf_blocked(self, ctx: Ctx, key: String) -> Bool:
        """Whether the field `key` (lf_key, or a wrapper's `wN.h`) is not to
        be assigned here: an earlier loop of a raising function assigned
        it. Mojo hangs on `for ...: x.f = e; may_raise()` followed by
        `x.f = e2` (mojo-bugs/unfiled/loop-raise-field-hang), unless
        DECL_FUZZ_NO_LOOP_FIELD_WORKAROUND=1."""
        if getenv("DECL_FUZZ_NO_LOOP_FIELD_WORKAROUND") != "":
            return False
        return key in ctx.lf_block

    def lf_note(self, mut ctx: Ctx, var key: String):
        """Records an assignment of the field `key`, if it's in a loop."""
        if ctx.in_loop > 0:
            ctx.lf_loop.append(key^)

    def lf_block_since(mut self, mut ctx: Ctx, mark: Int):
        """At the end of a loop that began when lf_loop had mark entries: in
        a function that raises (where a raise in the loop may leave it;
        Mojo doesn't hang when a `try` catches it), the fields the loop
        assigned are not assigned again (lf_blocked)."""
        if ctx.raise_ty == -1:
            return
        for i in range(mark, len(ctx.lf_loop)):
            if not ctx.lf_loop[i] in ctx.lf_block:
                ctx.lf_block.append(ctx.lf_loop[i].copy())
                self.stats[STAT_LOOP_FIELD] += 1

    def raise_ctx_here(self, ctx: Ctx) -> Bool:
        """Whether a raise_ctx mutant's call can go here: not in a dead
        branch (Mojo drops it before checking), nor where a field is moved
        out (Mojo reports the move instead), nor in a `finally` (whose
        error types are restricted, fin_type)."""
        return not (
            self.in_branch(ctx)
            or self.in_const_if(ctx)
            or ctx.no_exit > 0
            or ctx.in_finally > 0
        )

    def raise_ctx_call(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        size: Int,
    ) raises -> Int:
        """For MU_RAISE_CTX, a call of a raising function (not generic,
        without `mut` arguments) whose error nothing here catches, or
        -1."""
        if not self.raise_ctx_here(ctx):
            return -1
        var cands = List[Int]()
        for f in range(len(self.fns)):
            ref fd = self.fns[f]
            if (
                fd.raise_ty != -1
                and not self.raise_ok(ctx, fd.raise_ty)
                and len(fd.bounds) == 0
                and fd.rank < ctx.rank
                and fd.ret == ty
                and not has(fd.convs, CONV_MUT)
            ):
                cands.append(f)
        if len(cands) == 0 or not self.chance(data, MU_RAISE_CTX):
            return -1
        self.mutated = True
        var f = cands[pick(data, len(cands))]
        var params = self.fns[f].params.copy()
        var convs = self.fns[f].convs.copy()
        var kids = self.gen_args(data, ctx, params, convs, size // 2, False)
        var text = String(self.fns[f].name, "(", self.args_text(kids, 0), ")")
        return self.mark(self.add(E_CALL, f, ty, kids^, [], text^))

    def raise_if(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """Now and then `if c: raise Xk(e)`: in a `try` body (any k, which
        its handlers will catch), or in a raising function's body where a
        field isn't moved out (k is the declared type, any for `raises`;
        another for MU_RAISE_TYPE)."""
        if ctx.no_exit > 0 and ctx.catching <= ctx.exit_catch:
            return []
        var caught = ctx.catching > 0
        if not caught and self.mut_moved(ctx):
            return []
        if (
            caught
            and (ctx.const_if > 0 or ctx.no_move > 0)
            and getenv("DECL_FUZZ_NO_DEAD_RAISE_WORKAROUND") == ""
        ):
            return []  # (the dead-branch crash, as in `raise_ok`)
        if not caught and ctx.raise_ty == -1:
            return []
        var in_fin = ctx.fin_type != -9 and ctx.catching == ctx.fin_catch
        if in_fin and ctx.fin_type < 0:
            return []  # (a `finally` raises one type, Ctx.fin_type)
        var odds = 2
        if data.draw(integers(0, odds - 1)) != 0:
            return []
        ctx.new_statement()
        var state = self.mutation_state()
        var x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        var y = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        if self.is_const(x) and self.is_const(y):
            # (a type mutant in x or y, an enum value or a union's case
            # without payloads, is undone with them)
            self.restore_mutation(state)
            return []
        var op = pick(data, comptime (len(CMP_OPS)))
        ctx.depth += 1
        var k = ctx.raise_ty if (ctx.raise_ty >= 0 and not caught) else pick(
            data, self.n_err
        )
        if in_fin:
            k = ctx.fin_type
        var e = self.gen_typed(data, ctx, self.int_ty, 2, P_OWNED)
        if caught and not has(ctx.raised, k):
            ctx.raised.append(k)
        if (
            not caught
            and ctx.raise_ty >= 0
            and self.wants(MU_RAISE_TYPE)
            and not self.in_const_if(ctx)
            and ctx.in_finally == 0
            and self.chance(data, MU_RAISE_TYPE)
        ):
            k = (ctx.raise_ty + 1) % self.n_err
            e = self.mark(e)
            self.mutated = True
        # (X2 also carries a value)
        var val = -1
        if k == N_ERR:
            val = self.gen_typed(data, ctx, self.carry_ty, 2, P_OWNED)
        ctx.depth -= 1
        var r = self.add_stmt(Stmt(S_RAISE, -1, e, val, k, [], [], ""))
        return [self.add_stmt(Stmt(S_IF, -1, x, y, op, [r], [], String()))]

    def cif_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`comptime if <prop>:` about the function's value parameter n,
        with an `else` half the time: the body knows prop (Mojo's evidence
        for a `where`), so it's mostly one another function on V needs with
        n + d for n and isn't known yet; else one true of a value of V's.
        Outer variables are read-only in both branches (Mojo checks moves
        per instantiation, after dropping a branch), which are drawn as a
        constant `if`'s."""
        var f = self.cif_fn
        var vi = self.vw_fn_index(f)
        var vs = self.tid[self.fns[f].params[vi]]
        var cands = List[Prop]()
        for r in self.reqs_on(vs, f):
            var key = Self.prop_key(vi, r.c, r.ge, r.k)
            if not has(self.vfacts, key) and not has(self.vfacts_assert, key):
                cands.append(r.copy())
        # (and the propositions of the conditional types it can decide,
        # in another form for the cond_refine near miss)
        var conds = List[Int]()
        for v in range(len(ctx.types)):
            var t = ctx.types[v]
            if self.tkind[t] == COND and not has(conds, t):
                conds.append(t)
        var pr: Prop
        if len(conds) > 0 and (
            self.near == NR_COND or data.draw(integers(0, 2)) > 0
        ):
            ref d = self.conds[self.tid[conds[pick(data, len(conds))]]]
            pr = Prop(d.c, d.ge, d.k, (d.form + data.draw(integers(0, 3))) % 4)
            if self.near == NR_COND and pr.form == d.form:
                pr.form = (pr.form + 1) % 4
        elif len(cands) > 0 and data.draw(integers(0, 3)) > 0:
            pr = cands[pick(data, len(cands))].copy()
            pr.form = data.draw(integers(0, 3))
        else:
            pr = self.draw_prop(data, vs, f)
        var key = Self.prop_key(vi, pr.c, pr.ge, pr.k)
        var added = not has(self.vfacts, key) and not has(
            self.vfacts_assert, key
        )
        if has(self.vnot, key):
            # (in the `else` of a `comptime if` on it: the branch is dead,
            # checked assuming both, which decides conditional types
            # either way)
            raise Error("STUCK")
        var n = len(ctx.names)
        var kinds = ctx.kinds.copy()
        var freeze = ctx.freeze_base
        for v in range(n):
            ctx.kinds[v] = V_READ
        ctx.freeze_base = n
        ctx.const_if += 1
        ctx.depth += 1
        if added:
            self.vfacts_assert.append(key)
        var undo = self.refine_ctx(ctx)
        var body = self.gen_block(data, ctx, 3, False)
        self.unrefine_ctx(ctx, undo)
        if added:
            _ = self.vfacts_assert.pop()
        ctx.truncate(n)
        var orelse = List[Int]()
        # (no `else` on a known proposition, where conditional types are:
        # it's dead, checked assuming the negation too)
        if data.draw(booleans()) and (
            added or (len(conds) == 0 and len(self.refined) == 0)
        ):
            self.vnot.append(key)
            undo = self.refine_ctx(ctx)
            # (on a known proposition, the `else` is dead)
            var facts = self.hide_facts(not added)
            self.in_dead_else += Int(not added)
            try:
                orelse = self.gen_block(data, ctx, 3, False)
            except err:
                self.restore_facts(facts^)
                self.in_dead_else -= Int(not added)
                raise err^
            self.restore_facts(facts^)
            self.in_dead_else -= Int(not added)
            self.unrefine_ctx(ctx, undo)
            _ = self.vnot.pop()
            ctx.truncate(n)
        ctx.depth -= 1
        ctx.const_if -= 1
        for v in range(n):
            ctx.kinds[v] = kinds[v]
        ctx.freeze_base = freeze
        var text = self.prop_text(pr, vi, ctx.param_names)
        return self.add_stmt(Stmt(S_CIF, -1, -1, -1, key, body^, orelse^, text))

    def cmatch_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`comptime match n + d:` (d in -1..1) on the function's value
        parameter (`Self.n` in a struct's body), with one to three cases of distinct literals (`case k:`,
        `case k | l:`), mostly ones the values n is used with give, and
        perhaps a last `case _:`. As in a `comptime if`, outer variables
        are read-only in the cases, which are drawn like a constant
        `if`'s branches; the cases know nothing more about n."""
        var vs: Int
        var vty: Int
        var vname: String
        if self.cif_fn >= 0:
            var f = self.cif_fn
            var vi = self.vw_fn_index(f)
            vs = self.tid[self.fns[f].params[vi]]
            vty = self.intern(STRUCT, vs, self.intern(PARAM, vi, -1))
            vname = ctx.param_names[vi].copy()
        else:
            vs = self.valued_self(ctx)
            vty = ctx.self_ty
            vname = "Self.n"
        var subject = self.add(E_VALN, 0, self.int_ty, [], [vty], vname.copy())
        var d = data.draw(integers(-1, 1))
        var name = vname^
        if d != 0:
            name += String(" + ", d) if d > 0 else String(" - ", -d)
        # (nested in a case of one on the same subject, a case may be dead
        # to Mojo: see cmatch_subjs)
        var nested = (
            name in self.cmatch_subjs
            and getenv("DECL_FUZZ_NO_DEAD_WHERE_WORKAROUND") == ""
        )
        var near = List[Int]()
        for x in self.structs[vs].values.copy():
            for y in [x + d - 1, x + d, x + d + 1]:
                if not has(near, y):
                    near.append(y)
        var n = len(ctx.names)
        var kinds = ctx.kinds.copy()
        var freeze = ctx.freeze_base
        for v in range(n):
            ctx.kinds[v] = V_READ
        ctx.freeze_base = n
        ctx.const_if += 1
        ctx.depth += 1
        var used = List[Int]()
        var cases = List[Int]()
        var n_cases = data.draw(integers(1, 3))
        for i in range(n_cases + 1):
            var last = i == n_cases
            if last and data.draw(booleans()):
                break
            var lits = List[Int]()
            if not last:
                for _ in range(data.draw(integers(1, 2))):
                    var k = near[pick(data, len(near))] if data.draw(
                        integers(0, 3)
                    ) > 0 else data.draw(integers(-3, 7))
                    if not has(used, k):
                        used.append(k)
                        lits.append(k)
                if len(lits) == 0:
                    continue
            ctx.new_statement()
            var facts = self.hide_facts(nested)
            self.in_dead_else += Int(nested)
            self.cmatch_subjs.append(name.copy())
            var body: List[Int]
            try:
                body = self.gen_block(data, ctx, 2, False)
            except err:
                _ = self.cmatch_subjs.pop()
                self.in_dead_else -= Int(nested)
                self.restore_facts(facts^)
                raise err^
            _ = self.cmatch_subjs.pop()
            self.in_dead_else -= Int(nested)
            self.restore_facts(facts^)
            ctx.truncate(n)
            var l1 = lits[0] if len(lits) > 0 else 0
            var l2 = lits[1] if len(lits) > 1 else 0
            cases.append(
                self.add_stmt(
                    Stmt(S_CMCASE, l1, -1, l2, len(lits), body^, [], "")
                )
            )
        ctx.depth -= 1
        ctx.const_if -= 1
        for v in range(n):
            ctx.kinds[v] = kinds[v]
        ctx.freeze_base = freeze
        if len(cases) == 0:
            raise Error("STUCK")
        return self.add_stmt(
            Stmt(S_CMATCH, -1, subject, -1, d, cases^, [], name^)
        )

    def type_subjects(mut self, ctx: Ctx) -> List[Int]:
        """The type parameters in scope (`T`, `Self.T`; not a trait's
        `Self`), as PARAM types, for `comptime match T:`."""
        var out = List[Int]()
        for p in range(len(ctx.bounds)):
            if ctx.bounds[p] >= 0 and ctx.param_names[p] != "Self":
                out.append(self.intern(PARAM, p, -1))
        return out^

    def tmatch_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx, subjects: List[Int]
    ) raises -> Int:
        """`comptime match T:` on a type parameter, with one to three cases
        `case == A:` of distinct concrete types (any: the bound needn't
        hold), and perhaps a last `case _:`. As for `comptime match n:`,
        outer variables are read-only in the cases, which are drawn like a
        constant `if`'s branches (Mojo checks them all); a case knows
        nothing more about T. No case contradicts an enclosing one on T
        (inside `case == A`, only `case == A`; inside a `case _` after
        `case == B`, no `case == B`): in one that does, T loses what a
        `where conforms_to(T, Tr)` says ("'Tr1' value has no attribute
        'K0'", modular/modular#7842), unless
        DECL_FUZZ_NO_NESTED_TMATCH_WORKAROUND=1."""
        var pty = subjects[pick(data, len(subjects))]
        var tys = List[Int]()
        for t in ctx.pool:
            var k = self.tkind[t]
            if (
                k == INT or k == RES or k == STRUCT or k == VARIANT
            ) and not self.symbolic(t):
                tys.append(t)
        var only = False  # (inside a `case == A` on pty: no `case _`)
        if getenv("DECL_FUZZ_NO_NESTED_TMATCH_WORKAROUND") == "":
            for x in self.tcases:
                if (x // 2) // 4096 != pty:
                    continue
                var a = (x // 2) % 4096
                if x % 2 == 1:
                    tys = [a]
                    only = True
                elif has(tys, a):
                    var rest = List[Int]()
                    for t in tys:
                        if t != a:
                            rest.append(t)
                    tys = rest^
        if len(tys) == 0:
            raise Error("STUCK")
        var n = len(ctx.names)
        var kinds = ctx.kinds.copy()
        var freeze = ctx.freeze_base
        for v in range(n):
            ctx.kinds[v] = V_READ
        ctx.freeze_base = n
        ctx.const_if += 1
        ctx.depth += 1
        var used = List[Int]()
        var cases = List[Int]()
        var n_cases = data.draw(integers(1, 3))
        for i in range(n_cases + 1):
            var last = i == n_cases
            if last and (only or data.draw(booleans())):
                break
            var t = -1
            if not last:
                t = tys[pick(data, len(tys))]
                if has(used, t):
                    continue
                used.append(t)
            ctx.new_statement()
            var n_tc = len(self.tcases)
            if t >= 0:
                self.tcases.append((pty * 4096 + t) * 2 + 1)
            else:
                for u in used:
                    self.tcases.append((pty * 4096 + u) * 2)
            var body: List[Int]
            try:
                body = self.gen_block(data, ctx, 2, False)
            except err:
                self.tcases.resize(n_tc, 0)
                raise err^
            self.tcases.resize(n_tc, 0)
            ctx.truncate(n)
            var text = String("_")
            if t >= 0:
                text = String("== ", self.cty(t, ctx))
            cases.append(
                self.add_stmt(
                    Stmt(S_CMCASE, -1, -1, t, Int(t >= 0), body^, [], text^)
                )
            )
        ctx.depth -= 1
        ctx.const_if -= 1
        for v in range(n):
            ctx.kinds[v] = kinds[v]
        ctx.freeze_base = freeze
        if len(cases) == 0:
            raise Error("STUCK")
        return self.add_stmt(
            Stmt(S_CMATCH, 1, -1, pty, 0, cases^, [], self.cty(pty, ctx))
        )

    def cmatch_ok(self, ctx: Ctx) -> Bool:
        """Whether a `comptime match` can go here: not where conditional
        types are, which a case might decide."""
        for t in ctx.types:
            if self.tkind[t] == COND:
                return False
        return len(self.refined) == 0

    def valued_self(self, ctx: Ctx) -> Int:
        """In a body of a struct with a value parameter, the struct; else
        -1."""
        var t = ctx.self_ty
        if t < 0 or self.tkind[t] != STRUCT:
            return -1
        var st = self.tid[t]
        return st if self.structs[st].valued else -1

    def isa_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx, vars: List[Int]
    ) raises -> Int:
        """`if v.isa[A]():`, whose body knows v holds an A (`v[A]`), and
        whose `else`, with two alternatives, the other one. v is read-only
        in both branches (so that what they know stays true), and so are
        the `ref`s to it. A third of the time (half for the variant kinds)
        the body begins by consuming v, `var x = v^.unwrap[A]()` (and the
        `else`, with two alternatives, the other one: v is then moved
        after the statement, or perhaps moved), where v may be moved for
        good (`consumable`), or by replacing its payload, `var x =
        v.replace[B, A](e)`, after which it knows v holds a B, where v is
        mutable. The unwrap mutant consumes a read-only parameter or
        leaves out the `^`; the vreplace mutant replaces a read-only
        parameter's payload."""
        # (the mode first, then a variable it fits)
        var cons = List[Int]()
        var muts = List[Int]()
        for v in vars:
            if self.consumable(ctx, v):
                cons.append(v)
            if ctx.kinds[v] != V_READ and not ctx.fixed[v]:
                muts.append(v)
        var odds = 3 if self.variant_kind() else 2
        var want = data.draw(integers(0, 5))
        var v: Int
        var from_list = 0
        if want < odds and len(cons) > 0 and data.draw(booleans()):
            v = cons[pick(data, len(cons))]
            from_list = 1
        elif want < odds and len(muts) > 0:
            v = muts[pick(data, len(muts))]
            from_list = 2
        else:
            v = vars[pick(data, len(vars))]
        var alts = self.alts_of(ctx.types[v])
        var alt = pick(data, len(alts))
        var kind = ctx.kinds[v]
        var mode = 0  # (1: unwrap, 2: replace)
        var bad = False
        var surely_ro = ctx.fixed[v] and kind == V_READ
        var mutant_ok = not self.in_const_if(ctx) and not self.in_branch(ctx)
        if (
            self.wants(MU_UNWRAP)
            and mutant_ok
            and (
                surely_ro
                or (
                    self.consumable(ctx, v)
                    and self.cap_of(ctx.types[v], ctx.bounds) < CAP_IC
                )
            )
            and self.chance(data, MU_UNWRAP)
        ):
            mode = 1
            bad = True
        elif (
            self.wants(MU_VREPLACE)
            and mutant_ok
            and surely_ro
            and self.chance(data, MU_VREPLACE)
        ):
            mode = 2
            bad = True
        elif from_list == 1:
            mode = 1
        elif (from_list == 2 or self.wants_near(NR_VREPLACE)) and has(muts, v):
            mode = 2
        ctx.new_statement()
        ctx.touched[v] = True
        var ve = self.spell(data, ctx, v, -1)
        ctx.kinds[v] = V_READ
        var n_isa_ro = len(ctx.isa_ro)
        if kind != V_READ:
            ctx.isa_ro.append(v)
        var ro = ctx.ref_ro.copy()
        for b in range(len(ctx.ref_var)):
            if ctx.ref_var[b] == v:
                ctx.ref_ro[b] = True
        ctx.depth += 1
        var other = len(alts) == 2
        var then = List[Int]()
        var orelse = List[Int]()
        var mark = len(ctx.names)
        if mode == 1:
            then.append(self.unwrap_stmt(ctx, v, alt, bad))
            var then_body = self.gen_block(data, ctx, 2, False)
            then += then_body^
            ctx.truncate(mark)
            ctx.live[v] = True
            if other:
                orelse.append(self.unwrap_stmt(ctx, v, 1 - alt, False))
                var else_body = self.gen_block(data, ctx, 2, False)
                orelse += else_body^
                ctx.truncate(mark)
            else:
                orelse = self.gen_block(data, ctx, 2, False)
            if bad and surely_ro:
                ctx.live[v] = True  # (Mojo can't move it at all)
            else:
                ctx.live[v] = False
                ctx.move_depth[v] = -2
        else:
            ctx.isa.append((v * 16 + alt) * 2)
            if mode == 2:
                var new_alt = pick(data, len(alts))
                then.append(self.replace_stmt(data, ctx, v, alt, new_alt, bad))
                _ = ctx.isa.pop()
                var entry = (v * 16 + new_alt) * 2
                ctx.isa.append(entry)
                self.replaced.append(entry)
                var then_body = self.gen_block(data, ctx, 2, False)
                then += then_body^
                _ = self.replaced.pop()
                ctx.truncate(mark)
            else:
                then = self.gen_block(data, ctx, 2, False)
            _ = ctx.isa.pop()
            if other:
                ctx.isa.append((v * 16 + (1 - alt)) * 2 + 1)
            orelse = self.gen_block(data, ctx, 2, False)
            if other:
                _ = ctx.isa.pop()
        ctx.depth -= 1
        ctx.kinds[v] = kind
        ctx.isa_ro.resize(n_isa_ro, 0)
        for b in range(min(len(ro), len(ctx.ref_ro))):
            ctx.ref_ro[b] = ro[b]
        var name = self.cty(alts[alt], ctx)
        return self.add_stmt(Stmt(S_ISA, v, ve, -1, alt, then^, orelse^, name^))

    def ifsome_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx, places: List[Int]
    ) raises -> Int:
        """`if o:` (or `if o is not None:`, `if not o:`, `if o == None:`,
        ... with the branches the other way round) on an Optional place
        (opt_places: a variable or a field of one), whose branch where o
        holds a value knows it (Ctx.some: `o.value()`, `value_known`). As
        in `isa_statement`, o's variable is read-only in both branches, and
        so are the `ref`s to it. A third of the time (half for the Optional
        kinds) that branch begins by taking the value out, `var xN =
        o.take()`, where the variable is mutable; it then knows nothing.
        The opt_take mutant takes it out of a read parameter."""
        var muts = List[Int]()
        for q in places:
            var v = q // 64
            if (
                ctx.kinds[v] != V_READ
                and not ctx.fixed[v]
                and not has(ctx.isa_ro, v)
                and ctx.no_move == 0
            ):
                muts.append(q)
        var odds = 3 if self.opt_kind() else 2
        var take = False
        var q: Int
        if data.draw(integers(0, 5)) < odds and len(muts) > 0:
            q = muts[pick(data, len(muts))]
            take = True
        else:
            q = places[pick(data, len(places))]
        var bad = False
        if self.wants(MU_OPT_TAKE) and self.opt_mutant_ok(ctx):
            var ro = List[Int]()
            for u in places:
                var uv = u // 64
                if (
                    ctx.kinds[uv] == V_READ
                    and ctx.fixed[uv]
                    and not has(ctx.isa_ro, uv)
                ):
                    ro.append(u)
            if len(ro) > 0 and self.chance(data, MU_OPT_TAKE):
                q = ro[pick(data, len(ro))]
                take = True
                bad = True
        var v = q // 64
        var f = q % 64 - 1
        var kind = ctx.kinds[v]
        var spelling = pick(data, len(materialize[IFSOME_TEXTS]()))
        ctx.new_statement()
        ctx.touched[v] = True
        var ve = self.spell(data, ctx, v, f)
        # (take writes: by name, not through a read-only binding)
        var place = self.place_expr(ctx, v, f) if take else -1
        var ot = self.opt_place_ty(ctx, q)
        ctx.kinds[v] = V_READ
        var n_isa_ro = len(ctx.isa_ro)
        if kind != V_READ:
            ctx.isa_ro.append(v)
        var ro = ctx.ref_ro.copy()
        for b in range(len(ctx.ref_var)):
            if ctx.ref_var[b] == v:
                ctx.ref_ro[b] = True
        ctx.depth += 1
        var mark = len(ctx.names)
        var then = List[Int]()
        if take:
            ctx.new_statement()
            var pt = self.opt_payload(ot)
            var text = String(self.exprs[place].text, ".take()")
            var e = self.add(E_OGET, 3, pt, [place], [], text^)
            if bad:
                e = self.mark(e)
                self.mutated = True
            var name = String("v", ctx.counter)
            ctx.counter += 1
            ctx.push(name.copy(), pt, V_OWNED)
            then.append(self.add_stmt(Stmt(S_VAR, -1, e, -1, 0, [], [], name^)))
            then += self.gen_block(data, ctx, 2, False)
        else:
            ctx.some.append(q)
            then = self.gen_block(data, ctx, 2, False)
            _ = ctx.some.pop()
        ctx.truncate(mark)
        var orelse = self.gen_block(data, ctx, 2, False)
        ctx.depth -= 1
        ctx.kinds[v] = kind
        ctx.isa_ro.resize(n_isa_ro, 0)
        for b in range(min(len(ro), len(ctx.ref_ro))):
            ctx.ref_ro[b] = ro[b]
        return self.add_stmt(
            Stmt(S_IFSOME, q, ve, -1, spelling, then^, orelse^, String())
        )

    def iflen_statement(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        places: List[Int],
        nest: Bool = False,
        write: Bool = False,
    ) raises -> Int:
        """`if k < len(l):` (k 0 to 2) on a list place (list_places: a
        variable, a field of one, or an element of a list of lists, `l[j]`),
        whose then branch knows l has more than k elements (Ctx.lens: `l[k]`,
        R_INDEX and S_ISET). l's variable is frozen there, as in
        `ifsome_statement`, so that it stays true, but its elements can be
        assigned when it was mutable (lplace_wr); half the time the branch
        begins with such an assignment (a third of those, for a list of
        lists, an append to an element, `l[k].append(e)`), and, for a list
        of lists, half the time with a test of an element's length, `if j <
        len(l[k]):` (always with nest). With write, k is 0 and the branch
        begins with an assignment (or append) when it can."""
        var q = self.pick_lplace(data, ctx, places)
        var v = qv(q)
        var k = 0 if write else data.draw(integers(0, 2))
        ctx.new_statement()
        ctx.touched[v] = True
        var wr = self.lplace_wr(ctx, q)
        var le = self.lplace_spell(data, ctx, q)
        var x = self.add(E_LIT, k, self.int_ty, [], [], String(k))
        var y = self.add(
            E_LEN,
            0,
            self.int_ty,
            [le],
            [],
            String("len(", self.exprs[le].text, ")"),
        )
        ctx.depth += 1
        var mark = len(ctx.names)
        var n_frozen = len(ctx.frozen)
        var n_isa = len(ctx.isa_ro)
        var ro = ctx.ref_ro.copy()
        self.freeze(ctx, v)
        ctx.lens.append((q * 8 + k + 1) * 2 + Int(wr))
        var then = List[Int]()
        if wr and (write or data.draw(booleans())):
            var st: Int
            # (for a list of lists, a third of the time an append to an
            # element, `l[k].append(e)`)
            if (
                len(self.elem_appends(ctx)) > 0
                and data.draw(integers(0, 2)) == 0
            ):
                ctx.new_statement()
                st = self.append_stmt(data, ctx, True)
            else:
                st = self.index_set_stmt(data, ctx)
            if st >= 0:
                then.append(st)
        # (the span_ro mutant: an element of a read-only Span parameter
        # assigned, `p[j] = e`)
        if (
            qk(q) < 0
            and self.tkind[ctx.types[v]] == SPAN
            and not self.span_mut(ctx.types[v])
            and ctx.alias_of[v] < 0
            and not self.in_const_if(ctx)
            and self.wants(MU_SPAN_RO)
            and self.chance(data, MU_SPAN_RO)
        ):
            self.mutated = True
            ctx.new_statement()
            var et = self.list_elem(ctx.types[v])
            var pe = self.lplace_expr(ctx, q)
            var j = pick(data, k + 1)
            var target = self.mark(
                self.add(
                    E_INDEX,
                    j,
                    et,
                    [pe],
                    [],
                    String(self.exprs[pe].text, "[", j, "]"),
                )
            )
            var x = self.gen_typed(data, ctx, et, 1, P_OWNED)
            then.append(
                self.add_stmt(Stmt(S_ASSIGN, target, x, -1, 0, [], [], ""))
            )
        # (for a list of lists, half the time a test of an element's length
        # next, `if j < len(l[k]):`, whose branch can index it, `l[k][j]`)
        if qk(q) < 0 and ctx.depth < MAX_DEPTH and ctx.no_exit == 0:
            var eps = List[Int]()
            for p in self.list_places(ctx):
                if qk(p) >= 0 and qbase(p) == q:
                    eps.append(p)
            if len(eps) > 0 and (nest or data.draw(booleans())):
                then.append(self.iflen_statement(data, ctx, eps))
        # (span_inval and slice_live start from `ref rN = l[k]`, eref_stmt)
        if (
            wr
            and (self.wants(MU_SPAN_INVAL) or self.wants_near(NR_SLICE_LIVE))
            and getenv("DECL_FUZZ_NO_ELEM_REF") == ""
        ):
            then.append(self.eref_stmt(data, ctx))
        then += self.gen_block(data, ctx, 2, False)
        _ = ctx.lens.pop()
        ctx.drop_refs(ctx.depth, mark)
        ctx.truncate(mark)
        self.thaw(ctx, n_frozen, n_isa, ro)
        var orelse = self.gen_block(data, ctx, 2, False)
        ctx.depth -= 1
        return self.add_stmt(Stmt(S_IF, -1, x, y, 0, then^, orelse^, String()))

    def full_list(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int
    ) raises -> Int:
        """`List[E]([e, e, e])`: three elements, each such a list itself
        when E is a list type."""
        var et = self.list_elem(ty)
        var kids = List[Int]()
        var parts = List[String]()
        for _ in range(3):
            var x: Int
            if self.tkind[et] == LIST:
                x = self.full_list(data, ctx, et)
            else:
                x = self.gen_typed(data, ctx, et, 1, P_OWNED)
            kids.append(x)
            parts.append(self.exprs[x].text)
        var text = String(self.cty(ty, ctx), "([", ", ".join(parts), "])")
        return self.add(E_LIST, 0, ty, kids^, [], text^)

    def nested_list_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`var vN = List[List[E]]([...])`, three elements of three (full_list),
        then `if k < len(vN):` (iflen_statement, which begins with `if j <
        len(vN[k]):`): lists drawn otherwise are short, and
        their elements' elements rarely reached at run time. -1 if there's
        no list of lists."""
        var lts = List[Int]()
        for t in ctx.pool:
            if self.tkind[t] == LIST and self.tkind[self.list_elem(t)] == LIST:
                lts.append(t)
        if len(lts) == 0:
            return -1
        ctx.new_statement()
        var lt = lts[pick(data, len(lts))]
        var init = self.full_list(data, ctx, lt)
        var vname = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(vname.copy(), lt, V_OWNED)
        var v = len(ctx.names) - 1
        var st = self.add_stmt(Stmt(S_VAR, -1, init, -1, 0, [], [], vname^))
        var ifs = self.iflen_statement(data, ctx, [v * 64], True)
        return self.add_stmt(
            Stmt(S_USE, -1, -1, -1, 0, [st, ifs], [], String())
        )

    def list_place_ty(mut self, ctx: Ctx, q: Int) -> Int:
        """The type of list place q (see list_places)."""
        var t = self.place_ty(ctx, qv(q), qf(q))
        if qk(q) >= 0:
            return self.list_elem(t)
        return t

    def lplace_expr(mut self, mut ctx: Ctx, q: Int) -> Int:
        """List place q's expression, as place_expr: `v`, `v.fN`, or an
        element `l[k]` (whose reference lives to the end of the statement,
        Ctx.interior)."""
        var v = qv(q)
        var e = self.place_expr(ctx, v, qf(q))
        if qk(q) < 0:
            return e
        return self.elem_of(ctx, q, e, False)

    def lplace_spell(
        mut self, mut data: ConjectureData, mut ctx: Ctx, q: Int
    ) raises -> Int:
        """List place q's expression, as spell (its list's, then `[k]`, or
        half the time a `ref rN = l[k]` binding of the element)."""
        var v = qv(q)
        var e = self.spell(data, ctx, v, qf(q))
        if qk(q) < 0:
            return e
        return self.elem_of(ctx, q, e, data.draw(booleans()))

    def elem_of(mut self, mut ctx: Ctx, q: Int, le: Int, by_ref: Bool) -> Int:
        """`<le>[k]` for element place q (le its list's expression), or its
        `ref rN = l[k]` binding's name when by_ref and there's one."""
        var v = qv(q)
        var k = qk(q)
        if not has(ctx.interior, v):
            ctx.interior.append(v)
        var text = String(self.exprs[le].text, "[", k, "]")
        var b = self.eref_for(ctx, qbase(q), k)
        if b >= 0 and by_ref:
            text = ctx.eref_names[b].copy()
        return self.add(E_INDEX, k, self.list_place_ty(ctx, q), [le], [], text^)

    def pick_lplace(
        mut self, mut data: ConjectureData, ctx: Ctx, places: List[Int]
    ) raises -> Int:
        """One of list places places: an element `l[k]` half the time
        there's one (they're rarer, only where l's length is known), else
        a list of lists half the time there's one (whose elements become
        places)."""
        var elems = List[Int]()
        var lls = List[Int]()
        for q in places:
            if qk(q) >= 0:
                elems.append(q)
            elif self.tkind[self.list_elem(self.list_place_ty(ctx, q))] == LIST:
                lls.append(q)
        if len(elems) > 0 and data.draw(booleans()):
            return elems[pick(data, len(elems))]
        if len(lls) > 0 and data.draw(booleans()):
            return lls[pick(data, len(lls))]
        return places[pick(data, len(places))]

    def lplace_wr(mut self, ctx: Ctx, q: Int) -> Bool:
        """Whether list place q's elements can be assigned, judged before
        a freeze: its variable mutable (not from a temporary tuple nor
        read-only in a `try` or `comptime if`); for an element `l[k]`, l's
        elements can be assigned (known_lens, write)."""
        if qk(q) < 0:
            var v = qv(q)
            if self.tkind[ctx.types[v]] == SPAN:
                # (a mutable Span parameter's elements, span_param; not
                # from inside a `try`, as for the others)
                return (
                    self.span_param(ctx, v)
                    and v >= ctx.freeze_base
                    and not has(ctx.isa_ro, v)
                )
            return (
                ctx.kinds[v] != V_READ
                and not ctx.from_tuple[v]
                and not has(ctx.isa_ro, v)
            )
        for x in self.known_lens(ctx, True):
            if x // 8 == qbase(q) and x % 8 > qk(q):
                return True
        return False

    def nested_lists_ok(self) -> Bool:
        """Whether list types can have list elements, and a list's
        elements be list places (`l[k]`): unless
        DECL_FUZZ_NO_NESTED_LISTS=1."""
        return getenv("DECL_FUZZ_NO_NESTED_LISTS") == ""

    def alias_root(self, ctx: Ctx, v: Int) -> Int:
        """The variable v is a name into (Ctx.alias_of), following names
        into names (a pattern on a loop's name over a list of lists); v
        itself when it isn't one."""
        var r = v
        var n = 0
        while ctx.alias_of[r] >= 0 and n < len(ctx.names):
            r = ctx.alias_of[r]
            n += 1
        return r

    def alias_under(self, ctx: Ctx, u: Int, v: Int) -> Bool:
        """Whether u is a name into v, or into a name into v, and so on
        (Ctx.alias_of)."""
        var r = u
        var n = 0
        while ctx.alias_of[r] >= 0 and n < len(ctx.names):
            r = ctx.alias_of[r]
            if r == v:
                return True
            n += 1
        return False

    def inner_known(self, ctx: Ctx, q: Int) -> Bool:
        """Whether the context knows the length of a list inside list place
        q's elements (Ctx.lens): an element `l[k]` of q, or a list place
        of a name into q's variable (alias_under: a loop's name over a list
        of lists). Assigning q's elements may shorten it, and leave a loop
        over it (`for x in l[k]`) dangling; appending to them would too."""
        var v = qv(q)
        for y in ctx.lens:
            var p = y // 2 // 8
            if p == q:
                continue
            if qk(q) < 0 and qk(p) >= 0 and qbase(p) == q:
                return True
            if qv(p) != v and self.alias_under(ctx, qv(p), v):
                return True
        return False

    def names_into(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a live name other than a list loop's (which the
        evaluator refreshes, see for_names) shares v's root variable
        (alias_root): a pattern's name, a snapshot to FM, that Mojo's
        would see a write into v's elements through."""
        var r = self.alias_root(ctx, v)
        for u in range(len(ctx.names)):
            if (
                u != v
                and ctx.alias_of[u] >= 0
                and ctx.live[u]
                and self.alias_root(ctx, u) == r
                and not ctx.names[u] in self.for_names
            ):
                return True
        return False

    def known_lens(mut self, ctx: Ctx, write: Bool = False) -> List[Int]:
        """The list places the context knows the length of (Ctx.lens), q * 8
        + n (at least n elements), usable here: the variable live, not
        excluded in this statement nor hidden in a dead branch. With write,
        only those whose elements can be assigned: its flag, the variable
        from inside the innermost `try` or `comptime if` (which make the
        others read-only), and no pattern's name into it in scope (FM takes
        names for snapshots: Mojo's would see the write)."""
        var out = List[Int]()
        for x in ctx.lens:
            var q = x // 2
            var v = qv(q // 8)
            if (
                v >= len(ctx.names)
                or not ctx.live[v]
                or ctx.excl[v]
                or self.dead_hidden(ctx, v)
            ):
                continue
            if write:
                if x % 2 == 0 or v < ctx.freeze_base:
                    continue
                # (a list loop's name sees the write: the evaluator
                # refreshes it, see for_names; names into names count,
                # alias_root)
                if self.names_into(ctx, v):
                    continue
                # (nor, for a list of lists, while the context knows an
                # element's length, inner_known)
                if self.inner_known(ctx, q // 8):
                    continue
            if not has(out, q):
                out.append(q)
        return out^

    def index_reads(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """The reads of type ty `index_read` can make, (q * 8 + n) * 64 + g:
        an element of a list place q known to have n elements (g = 0), or
        its field g - 1, of an ImplicitlyCopyable type."""
        var out = List[Int]()
        for x in self.known_lens(ctx):
            var et = self.list_elem(self.list_place_ty(ctx, x // 8))
            if et == ty:
                out.append(x * 64)
            elif self.cap_of(ty, ctx.bounds) == CAP_IC:
                var fs = self.fields_of(et)
                for g in range(len(fs)):
                    if fs[g] == ty:
                        out.append(x * 64 + g + 1)
        return out^

    def index_expr(
        mut self, mut data: ConjectureData, mut ctx: Ctx, q: Int, n: Int
    ) raises -> Int:
        """For an index of list place q, known to have at least n elements
        (known_lens): -1 for a literal (the caller draws one), or, half the
        time unless DECL_FUZZ_NO_INDEX_EXPR=1, an Int expression known to be
        in bounds:
        - `iN`, the variable of a `for iN in range(len(l)):` loop over l
          (Ctx.range_ix);
        - `len(l) - j`, 0 < j <= n (l is frozen while its length is known);
        - `p & m`, 0 <= m < n, p an Int place: a variable, a field of one, or
          an element of an Int list known to have it (`l2[k]`, its field);
          it's 0 to m whatever p's sign.
        Mojo takes it through List's `__getitem__` for an Int, a literal
        through the one for an IntLiteral. Only places, no calls: the
        evaluator reads it (index_of) after the value assigned, and
        index_set_stmt keeps its variables out of that value (index_vars)."""
        if getenv("DECL_FUZZ_NO_INDEX_EXPR") != "":
            return -1
        var forms = List[Int]()  # (0 iN, 1 len, 2 p & m)
        var ivs = List[Int]()
        for i in range(len(ctx.range_ix)):
            var u = ctx.range_ix[i]
            if (
                ctx.range_place[i] == q
                and ctx.live[u]
                and not ctx.excl[u]
                and not self.dead_hidden(ctx, u)
            ):
                ivs.append(u)
        # (in a `range(len(l))` loop over l, mostly `l[iN]`)
        if data.draw(integers(0, 3)) < (1 if len(ivs) > 0 else 2):
            return -1
        if len(ivs) > 0:
            forms += [0, 0, 0, 0, 0, 0]
        forms.append(1)
        # (the Int places, w * 64 + g + 1 as in list_places, and Int list
        # elements, as in index_reads, -(r + 1))
        var ps = List[Int]()
        for w in range(len(ctx.names)):
            if (
                not ctx.live[w]
                or ctx.excl[w]
                or self.dead_hidden(ctx, w)
                or self.tkind[ctx.types[w]] == ERR
            ):
                continue
            if ctx.types[w] == self.int_ty:
                ps.append(w * 64)
            if self.tuple_bound(ctx, w):
                continue
            var fs = self.fields_of(ctx.types[w])
            for g in range(len(fs)):
                if fs[g] == self.int_ty:
                    ps.append(w * 64 + g + 1)
        for r in self.index_reads(ctx, self.int_ty):
            ps.append(-(r + 1))
        if len(ps) > 0:
            forms += [2, 2]
        var form = forms[pick(data, len(forms))]
        if form == 0:
            var u = ivs[pick(data, len(ivs))]
            ctx.touched[u] = True
            return self.add(E_VAR, u, self.int_ty, [], [], ctx.names[u])
        if form == 1:
            var le = self.lplace_expr(ctx, q)
            var x = self.add(
                E_LEN,
                0,
                self.int_ty,
                [le],
                [],
                String("len(", self.exprs[le].text, ")"),
            )
            var j = 1 + pick(data, n)
            var y = self.add(E_LIT, j, self.int_ty, [], [], String(j))
            return self.add(
                E_BIN,
                1,
                self.int_ty,
                [x, y],
                [],
                String(self.exprs[x].text, " - ", j),
            )
        var pl = ps[pick(data, len(ps))]
        var p: Int
        if pl >= 0:
            ctx.touched[pl // 64] = True
            p = self.place_expr(ctx, pl // 64, pl % 64 - 1)
        else:
            var r = -pl - 1
            var x = r // 64
            var g = r % 64 - 1
            var q2 = x // 8
            var v2 = qv(q2)
            var et = self.list_elem(self.list_place_ty(ctx, q2))
            var k2 = pick(data, x % 8)
            ctx.touched[v2] = True
            if not has(ctx.interior, v2):
                ctx.interior.append(v2)
            var le = self.lplace_expr(ctx, q2)
            p = self.add(
                E_INDEX,
                k2,
                et,
                [le],
                [],
                String(self.exprs[le].text, "[", k2, "]"),
            )
            if g >= 0:
                p = self.add(
                    E_FIELD,
                    g,
                    self.int_ty,
                    [p],
                    [],
                    String(self.exprs[p].text, ".", self.field_name(et, g)),
                )
        var m = pick(data, n)
        var y = self.add(E_LIT, m, self.int_ty, [], [], String(m))
        return self.add(
            E_BIN,
            3,
            self.int_ty,
            [p, y],
            [],
            String(self.exprs[p].text, " & ", m),
        )

    def index_vars(self, e: Int, mut out: List[Int]):
        """The variables index expression e reads (index_expr)."""
        ref x = self.exprs[e]
        if x.kind == E_VAR:
            if not has(out, x.a):
                out.append(x.a)
        for k in x.kids:
            self.index_vars(k, out)

    def index_read(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int, pos: Int
    ) raises -> Int:
        """`l[k]` or `l[k].fN` of type ty (`l[k].copy()` when owned and
        only Copyable), l a list place known to have more than k elements
        (index_reads). The reference lives to the end of the statement
        (Ctx.interior)."""
        var rs = self.index_reads(ctx, ty)
        var r = rs[pick(data, len(rs))]
        var x = r // 64
        var g = r % 64 - 1
        var q = x // 8
        var v = qv(q)
        var et = self.list_elem(self.list_place_ty(ctx, q))
        var k = pick(data, x % 8)
        ctx.touched[v] = True
        var le = self.lplace_spell(data, ctx, q)
        if not has(ctx.interior, v):
            ctx.interior.append(v)
        var ix = self.index_expr(data, ctx, q, x % 8)
        var e: Int
        if ix >= 0:
            e = self.add(
                E_INDEX,
                -1,
                et,
                [le, ix],
                [],
                String(self.exprs[le].text, "[", self.exprs[ix].text, "]"),
            )
        else:
            var text = String(self.exprs[le].text, "[", k, "]")
            var b = self.eref_for(ctx, q, k)
            if b >= 0 and data.draw(booleans()):
                text = ctx.eref_names[b].copy()
            e = self.add(E_INDEX, k, et, [le], [], text^)
        if g >= 0:
            return self.add(
                E_FIELD,
                g,
                ty,
                [e],
                [],
                String(self.exprs[e].text, ".", self.field_name(et, g)),
            )
        if pos == P_OWNED and self.cap_of(ty, ctx.bounds) < CAP_IC:
            return self.add(
                E_COPY, 0, ty, [e], [], String(self.exprs[e].text, ".copy()")
            )
        return e

    def eref_for(self, ctx: Ctx, q: Int, k: Int) -> Int:
        """The latest `ref rN = l[k]` binding in scope (Ctx.eref_names) of
        element k of list place q, or -1."""
        var b = len(ctx.eref_names) - 1
        while b >= 0:
            if ctx.eref_place[b] == q * 8 + k:
                return b
            b -= 1
        return -1

    def eref_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`ref rN = l[k]`, l a list place known to have more than k
        elements (known_lens), to the end of the block: another spelling of
        the element, which index_read and index_set_stmt use half the
        time. Writes to l's elements show through it, and it writes the
        element when l is mutable (index_set_stmt, as known_lens allows).
        Mojo invalidates it when l is appended to, reassigned, moved or
        passed `mut` (l is frozen while its length is known) or iterated,
        `for x in l` (list_iterable leaves l out); unless
        DECL_FUZZ_NO_ELEM_REF=1."""
        var xs = self.known_lens(ctx)
        if len(xs) == 0 or getenv("DECL_FUZZ_NO_ELEM_REF") != "":
            raise Error("STUCK")
        var x = xs[pick(data, len(xs))]
        var q = x // 8
        var v = qv(q)
        var k = pick(data, x % 8)
        ctx.new_statement()
        ctx.touched[v] = True
        var et = self.list_elem(self.list_place_ty(ctx, q))
        var le = self.lplace_expr(ctx, q)
        var e = self.add(
            E_INDEX, k, et, [le], [], String(self.exprs[le].text, "[", k, "]")
        )
        var name = String("r", ctx.counter)
        ctx.counter += 1
        ctx.eref_names.append(name.copy())
        ctx.eref_place.append(q * 8 + k)
        ctx.eref_depth.append(ctx.depth)
        var st = self.add_stmt(Stmt(S_REF, -1, e, -1, 7, [], [], name^))
        var writable = False
        for y in self.known_lens(ctx, True):
            writable = writable or (y // 8 == q and y % 8 > k)
        if (
            writable
            and not self.in_const_if(ctx)
            and self.wants(MU_EREF_INVAL)
            and self.tkind[self.list_place_ty(ctx, qbase(q))] == LIST
            and self.chance(data, MU_EREF_INVAL)
        ):
            # (the mutant: an append, then a use of the binding; to an
            # element of a list of lists, any element `l[k2]`: Mojo gives
            # them one origin, `l["element"]["element"]`)
            self.mutated = True
            ctx.new_statement()
            var tq = q
            if qk(q) >= 0:
                var n_out = 0
                for y in self.known_lens(ctx):
                    if y // 8 == qbase(q):
                        n_out = max(n_out, y % 8)
                tq = qbase(q) + (pick(data, n_out) + 1) * ELEM_Q
            ctx.excl[v] = True
            var x = self.gen_typed(data, ctx, et, 1, P_OWNED)
            var target = self.lplace_expr(ctx, tq)
            var text = String(
                self.exprs[target].text, ".append(", self.exprs[x].text, ")"
            )
            var ap = self.mark(
                self.add(E_APPEND, 0, self.int_ty, [target, x], [], text^)
            )
            var ast = self.add_stmt(Stmt(S_EXPR, -1, ap, -1, 1, [], [], ""))
            ctx.new_statement()
            var r = self.mark(
                self.add(
                    E_INDEX,
                    k,
                    et,
                    [le],
                    [],
                    ctx.eref_names[len(ctx.eref_names) - 1],
                )
            )
            var ust = self.add_stmt(Stmt(S_USE, -1, r, -1, 0, [], [], ""))
            return self.add_stmt(
                Stmt(S_USE, -1, -1, -1, 0, [st, ast, ust], [], String())
            )
        # (the span_inval mutant: l passed for a mutable or inferred Span
        # parameter, then a use of rN; the slice_live near miss: a slice of
        # l for a mutable one, then the use, both run)
        if (
            writable
            and qk(q) < 0
            and not self.in_const_if(ctx)
            and self.tkind[self.list_place_ty(ctx, q)] == LIST
            and (self.wants(MU_SPAN_INVAL) or self.wants_near(NR_SLICE_LIVE))
            and len(self.span_force_fns(ctx, q)) > 0
        ):
            # (every chance taken: they're rare)
            var mutant = self.wants(MU_SPAN_INVAL)
            if mutant or self.wants_near(NR_SLICE_LIVE):
                self.chances += 1
                var cs = self.span_force_call(data, ctx, q, not mutant)
                if cs >= 0:
                    ctx.new_statement()
                    var r = self.add(
                        E_INDEX,
                        k,
                        et,
                        [le],
                        [],
                        ctx.eref_names[len(ctx.eref_names) - 1],
                    )
                    if mutant and self.span_forced >= 0:
                        self.mutated = True
                        r = self.mark(r)
                    var ust = self.add_stmt(
                        Stmt(S_USE, -1, r, -1, 0, [], [], "")
                    )
                    return self.add_stmt(
                        Stmt(S_USE, -1, -1, -1, 0, [st, cs, ust], [], String())
                    )
        if data.draw(booleans()):
            return st
        # (half the time a use next: other uses are rare, as index reads
        # and writes are. A write through it when the element can be
        # written (known_lens, write), else `var vN = rN` (or `.copy()`))
        var use: Int
        if writable:
            use = self.index_set_stmt(data, ctx, q * 8 + k)
        else:
            ctx.new_statement()
            var r = self.add(
                E_INDEX,
                k,
                et,
                [le],
                [],
                ctx.eref_names[len(ctx.eref_names) - 1],
            )
            if self.cap_of(et, ctx.bounds) < CAP_IC:
                r = self.add(
                    E_COPY,
                    0,
                    et,
                    [r],
                    [],
                    String(self.exprs[r].text, ".copy()"),
                )
            var vname = String("v", ctx.counter)
            ctx.counter += 1
            ctx.push(vname.copy(), et, V_OWNED)
            use = self.add_stmt(Stmt(S_VAR, -1, r, -1, 0, [], [], vname^))
        return self.add_stmt(
            Stmt(S_USE, -1, -1, -1, 0, [st, use], [], String())
        )

    def index_set_stmt(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        force: Int = -1,
    ) raises -> Int:
        """`l[k] = e` or `l[k].fN = e`, l a list place known to have more
        than k elements whose elements can be assigned (known_lens, write),
        written by name; -1 if there's none. With force (q * 8 + k), that
        element, through its `ref rN = l[k]` binding."""
        var xs = self.known_lens(ctx, True)
        if len(xs) == 0:
            return -1
        var x = xs[pick(data, len(xs))]
        var q = x // 8
        var k = pick(data, x % 8)
        if force >= 0:
            q = force // 8
            k = force % 8
        var v = qv(q)
        ctx.new_statement()
        ctx.touched[v] = True
        var et = self.list_elem(self.list_place_ty(ctx, q))
        var le = self.lplace_expr(ctx, q)
        var ix = -1 if force >= 0 else self.index_expr(data, ctx, q, x % 8)
        var target: Int
        if ix >= 0:
            target = self.add(
                E_INDEX,
                -1,
                et,
                [le, ix],
                [],
                String(self.exprs[le].text, "[", self.exprs[ix].text, "]"),
            )
            # (the value doesn't change what the index reads: FM evaluates
            # it after the value, Mojo before)
            # (nor through a name into it or what it's a name into)
            var ws = List[Int]()
            self.index_vars(ix, ws)
            var rv = self.alias_root(ctx, v)
            for w in ws:
                if w != v:
                    ctx.excl[w] = True
                var a = self.alias_root(ctx, w)
                for u in range(len(ctx.names)):
                    if u == v:
                        continue
                    var ru = self.alias_root(ctx, u)
                    if (ru == w and u != w) or (a != w and a != rv and ru == a):
                        ctx.excl[u] = True
        else:
            var text = String(self.exprs[le].text, "[", k, "]")
            var b = self.eref_for(ctx, q, k)
            if b >= 0 and (force >= 0 or data.draw(booleans())):
                text = ctx.eref_names[b].copy()  # (`rN = e`, `rN.f0 = e`)
            target = self.add(E_INDEX, k, et, [le], [], text^)
        var ty = et
        var fs = self.fields_of(et)
        if len(fs) > 0 and data.draw(booleans()):
            var g = pick(data, len(fs))
            ty = fs[g]
            target = self.add(
                E_FIELD,
                g,
                ty,
                [target],
                [],
                String(self.exprs[target].text, ".", self.field_name(et, g)),
            )
        # (the value doesn't read a list loop's name into l: `l[0] =
        # bN.copy()` is "aliasing values passed immutably to 'self' argument
        # and constructed as a result in 'copy' call", as for a `ref` name's
        # assignment, see S_ASSIGN in try_stmt; `l[0] = l[1].copy()` is
        # fine)
        var rv = self.alias_root(ctx, v)
        for u in range(len(ctx.names)):
            if (
                u != v
                and ctx.alias_of[u] >= 0
                and self.alias_root(ctx, u) == rv
            ):
                ctx.excl[u] = True
        # (nor, for a value that isn't ImplicitlyCopyable, the list itself:
        # `l[0] = g(l)` is "aliasing values passed immutably to 'l' argument
        # and constructed as a result in 'g' call", for a List[S] too; half
        # the time it's another element's copy, `l[1].copy()`, which is
        # fine)
        if self.cap_of(ty, ctx.bounds) < CAP_IC:
            if (
                ix < 0
                and data.draw(booleans())
                and len(self.index_reads(ctx, ty)) > 0
            ):
                var c = self.index_read(data, ctx, ty, P_OWNED)
                return self.add_stmt(
                    Stmt(S_ASSIGN, target, c, -1, 0, [], [], String())
                )
            ctx.excl[v] = True
            ctx.excl[rv] = True
        var e = self.gen_typed(data, ctx, ty, BODY_SIZE - 1, P_OWNED, True)
        return self.add_stmt(Stmt(S_ASSIGN, target, e, -1, 0, [], [], String()))

    def has_ref_name(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a live `ref` name a case pattern bound into v's place
        (a `.Some(ref bN)`, writable) is in scope."""
        for u in range(len(ctx.names)):
            if ctx.alias_of[u] == v and ctx.kinds[u] == V_MUT and ctx.live[u]:
                return True
        return False

    def known_places(mut self, ctx: Ctx, ty: Int) -> List[Int]:
        """The Optional places over ty (v * 64 + f + 1) the context knows
        hold a value (Ctx.some), live and usable here."""
        var out = List[Int]()
        for q in ctx.some:
            var v = q // 64
            if (
                v < len(ctx.types)
                and ctx.live[v]
                and not ctx.excl[v]
                and self.opt_payload(self.opt_place_ty(ctx, q)) == ty
            ):
                out.append(q)
        return out^

    def has_known(mut self, ctx: Ctx, ty: Int) -> Bool:
        """Whether the context knows an Optional place over ty holds a
        value (`value_known` can read it)."""
        return len(self.known_places(ctx, ty)) > 0

    def value_known(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        pos: Int,
        discard: Bool = False,
    ) raises -> Int:
        """`o.value()` or `o[]` (`.copy()` when owned and not
        ImplicitlyCopyable, but for the opt_copy mutant) of a place the
        context knows holds a
        value of type ty (Ctx.some), or -1 (owned, for a payload that is
        only Movable, but for the mutant). No mutant at the root of `_ =
        e` (discard), which Mojo evaluates without a copy.

        Not `o.value().copy()` while a `.Some(ref bN)` name into o is in
        scope: `bN = o.value().copy()` is "aliasing values passed immutably
        to 'self' argument and constructed as a result in 'copy' call"
        since 1.3.0.dev2026111316 (mojo-bugs/unfiled/some-ref-copy),
        unless DECL_FUZZ_NO_SOME_REF_COPY_WORKAROUND=1."""
        var cap = self.cap_of(ty, ctx.bounds)
        var copies = pos == P_OWNED and cap == CAP_C
        var workaround = (
            copies and getenv("DECL_FUZZ_NO_SOME_REF_COPY_WORKAROUND") == ""
        )
        var qs = List[Int]()
        for q in self.known_places(ctx, ty):
            if not (workaround and self.has_ref_name(ctx, q // 64)):
                qs.append(q)
        if len(qs) == 0:
            return -1
        var bad = False
        if pos == P_OWNED and cap < CAP_C:
            if (
                not discard
                and self.wants(MU_OPT_COPY)
                and self.opt_mutant_ok(ctx)
                and self.chance(data, MU_OPT_COPY)
            ):
                bad = True  # (an opt_copy mutant: a Movable payload's)
                self.mutated = True
            else:
                return -1
        var q = qs[pick(data, len(qs))]
        var v = q // 64
        ctx.touched[v] = True
        var oe = self.spell(data, ctx, v, q % 64 - 1)
        if not has(ctx.interior, v):
            ctx.interior.append(v)
        # half the time (always for the Optional kinds) `o[]` where its
        # EmptyOptionalError can go (it raises one on an empty Optional:
        # never here), unless DECL_FUZZ_NO_OPT_SUBSCRIPT=1; for a raise_ctx
        # mutant, where none can
        var sub = False
        var code = eoe_code(ty)
        if getenv("DECL_FUZZ_NO_OPT_SUBSCRIPT") == "":
            if self.raise_ok(ctx, code) and (
                self.opt_kind() or data.draw(booleans())
            ):
                sub = True
                if ctx.catching > 0 and not has(ctx.raised, code):
                    ctx.raised.append(code)
            elif (
                not bad
                and self.wants(MU_RAISE_CTX)
                and self.raise_ctx_here(ctx)
                and not self.raise_ok(ctx, code)
                and self.chance(data, MU_RAISE_CTX)
            ):
                sub = True
                bad = True
                self.mutated = True
        var text = String(self.exprs[oe].text, "[]" if sub else ".value()")
        if copies:
            if (
                not discard
                and self.wants(MU_OPT_COPY)
                and self.opt_mutant_ok(ctx)
                and self.chance(data, MU_OPT_COPY)
            ):
                bad = True  # (an opt_copy mutant: no `.copy()`)
                self.mutated = True
            else:
                text += ".copy()"
        var e = self.add(E_OGET, 4 if sub else 2, ty, [oe], [], text^)
        return self.mark(e) if bad else e

    def isa_tern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        size: Int,
        vars: List[Int],
    ) raises -> Int:
        """`(t if v.isa[A]() else e)`: t knows v holds an A, and e, with
        two alternatives, the other one; v and the `ref`s to it are
        read-only in both (as in `isa_statement`)."""
        var v = vars[pick(data, len(vars))]
        var alts = self.alts_of(ctx.types[v])
        var alt = pick(data, len(alts))
        ctx.touched[v] = True
        var ve = self.spell(data, ctx, v, -1)
        var ctext = String(
            self.exprs[ve].text, ".isa[", self.cty(alts[alt], ctx), "]()"
        )
        var c = self.add(E_ISA, alt, self.int_ty, [ve], [], ctext^)
        var kind = ctx.kinds[v]
        ctx.kinds[v] = V_READ
        var n_isa_ro = len(ctx.isa_ro)
        if kind != V_READ:
            ctx.isa_ro.append(v)
        var ro = ctx.ref_ro.copy()
        for b in range(len(ctx.ref_var)):
            if ctx.ref_var[b] == v:
                ctx.ref_ro[b] = True
        ctx.no_move += 1
        ctx.isa.append((v * 16 + alt) * 2)
        var t = self.gen_typed(data, ctx, ty, size, P_OWNED)
        _ = ctx.isa.pop()
        var other = len(alts) == 2
        if other:
            ctx.isa.append((v * 16 + (1 - alt)) * 2 + 1)
        var e = self.gen_typed(data, ctx, ty, size, P_OWNED)
        if other:
            _ = ctx.isa.pop()
        ctx.no_move -= 1
        ctx.kinds[v] = kind
        ctx.isa_ro.resize(n_isa_ro, 0)
        for b in range(min(len(ro), len(ctx.ref_ro))):
            ctx.ref_ro[b] = ro[b]
        var text = String(
            "(",
            self.exprs[t].text,
            " if ",
            self.exprs[c].text,
            " else ",
            self.exprs[e].text,
            ")",
        )
        return self.add(E_TERN, OP_ISA, ty, [c, c, t, e], [], text^)

    def consumable(self, ctx: Ctx, v: Int) -> Bool:
        """Whether `v^` may consume v here, leaving it moved for the rest of
        the body: a live owned variable (not a `deinit self`), not from
        outside the innermost loop (the next iteration would use it) or the
        `try` being drawn, not bound out of a tuple, with no `ref` binding
        to it or a field in scope."""
        if ctx.kinds[v] != V_OWNED or not ctx.live[v] or ctx.excl[v]:
            return False
        if v < ctx.loop_base or v < ctx.freeze_base or v == self.keep_dead:
            return False
        if self.is_deinit_self(v) or self.tuple_bound(ctx, v):
            return False
        for b in range(len(ctx.ref_var)):
            if ctx.ref_var[b] == v:
                return False
        return True

    def unwrap_stmt(mut self, mut ctx: Ctx, v: Int, alt: Int, bad: Bool) -> Int:
        """`var xN = v^.unwrap[A]()` (A alternative alt, which v holds),
        leaving v moved; for the unwrap mutant (bad), on a read-only
        parameter or without the `^`, marked."""
        ctx.new_statement()
        var ty = self.alts_of(ctx.types[v])[alt]
        var caret = String("^")
        if bad and not (ctx.fixed[v] and ctx.kinds[v] == V_READ):
            caret = String()
        var mv = self.add(
            E_MOVE, v, ctx.types[v], [], [], String(ctx.names[v], caret)
        )
        var text = String(
            self.exprs[mv].text, ".unwrap[", self.cty(ty, ctx), "]()"
        )
        var e = self.add(E_VUNWRAP, alt, ty, [mv], [], text^)
        if bad:
            e = self.mark(e)
        ctx.live[v] = False
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(name.copy(), ty, V_OWNED)
        return self.add_stmt(Stmt(S_VAR, -1, e, -1, 0, [], [], name^))

    def replace_stmt(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        v: Int,
        old_alt: Int,
        new_alt: Int,
        bad: Bool,
    ) raises -> Int:
        """`var xN = v.replace[B, A](e)`, v holding an A (alternative old_alt),
        given a B (new_alt): v isn't used in e (`replace` takes it `mut`). For
        the vreplace mutant (bad), on a read-only parameter, marked."""
        ctx.new_statement()
        var alts = self.alts_of(ctx.types[v])
        var excl = ctx.excl[v]
        ctx.excl[v] = True
        var x = self.gen_typed(data, ctx, alts[new_alt], 2, P_OWNED)
        ctx.excl[v] = excl
        var place = self.spell(data, ctx, v, -1, True)
        var text = String(
            self.exprs[place].text,
            ".replace[",
            self.cty(alts[new_alt], ctx),
            ", ",
            self.cty(alts[old_alt], ctx),
            "](",
            self.exprs[x].text,
            ")",
        )
        var e = self.add(
            E_VREPL,
            old_alt * 16 + new_alt,
            alts[old_alt],
            [place, x],
            [],
            text^,
        )
        if bad:
            e = self.mark(e)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(name.copy(), alts[old_alt], V_OWNED)
        return self.add_stmt(Stmt(S_VAR, -1, e, -1, 0, [], [], name^))

    # ---- patterns: `match`, `if` with `case` clauses, `guard`, `var (..)`

    def pattern_ok(mut self, ty: Int) -> Bool:
        """Whether a struct pattern can match ty: a struct (or Res) with
        fields. In a body with a `where`, not one that mentions a type
        parameter: Mojo gives the subject the refined type, which doesn't
        match the pattern's (modular/modular#7811: "cannot match value of
        type 'B0[T(Tr1)]' against pattern type 'B0[T]'"), unless
        DECL_FUZZ_NO_WHERE_WORKAROUND=1."""
        var k = self.tkind[ty]
        if self.where_workaround() and self.mentions_param(ty):
            return False
        return (k == STRUCT or k == RES) and len(self.fields_of(ty)) > 0

    def add_pat(mut self, var p: PatNode) -> Int:
        self.pats.append(p^)
        return len(self.pats) - 1

    def as_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        p: Int,
        ty: Int,
        subj: Int,
        mut binds: List[Int],
    ) raises -> Int:
        """`p as bN`: on a variable subject (subj, p its top-level pattern)
        a `ref` binding to the variable, else a local naming the temporary
        (mutable to Mojo, read-only to FM: see `push_binds`). A name or
        `var` name as p becomes `_`, and `l1 | l2` or `==
        e` a literal (`1 | 2 as b` would be ambiguous)."""
        # (a mutation or near miss dropped with what p loses is undone: a
        # pat_var mutant's name, a type mutant in `== e`)
        var pk = self.pats[p].kind
        var dropped = String()
        if pk == PK_BIND or pk == PK_VAR:
            dropped = self.pats[p].name.copy()
        elif pk == PK_EQ:
            dropped = self.exprs[self.pats[p].a].text.copy()
        if MARK in dropped:
            self.mutated = False
        if MARK_NEAR in dropped:
            self.near_made = False
        ref node = self.pats[p]
        if node.kind == PK_BIND or node.kind == PK_VAR:
            if len(binds) > 0 and binds[len(binds) - 1] == p:
                _ = binds.pop()
            node.kind = PK_WILD
        elif node.kind == PK_OR or node.kind == PK_EQ:
            node.kind = PK_LIT
            node.a = pick(data, len(self.literals))
        elif node.kind == PK_CASE and len(node.fields) > 1:
            node.fields = [node.fields[0]]
        var name = String("b", ctx.counter)
        ctx.counter += 1
        var q = self.add_pat(
            PatNode(PK_AS, ty, -1, -1, subj < 0, name^, [], [p])
        )
        binds.append(q)
        return q

    def maybe_as(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        p: Int,
        ty: Int,
        subj: Int,
        mut binds: List[Int],
    ) raises -> Int:
        """A case's top-level pattern p, a quarter of the time `p as bN`
        (on a struct or an Int: a tuple's or an Optional's value has no
        type in the program; not beside a `var` binding of a temporary,
        which may move out of it)."""
        var k = self.tkind[ty]
        if k != INT and k != STRUCT and k != RES:
            return p
        if subj < 0:
            for b in binds:
                if self.pats[b].kind == PK_VAR:
                    return p
        if data.draw(integers(0, 3)) > 0:
            return p
        return self.as_pattern(data, ctx, p, ty, subj, binds)

    def sum_value(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        i: Int,
        c: Int,
        mv: Int = -1,
        mv_at: Int = -1,
        size: Int = BODY_SIZE - 2,
    ) raises -> Int:
        """`U0.k1(e, ...)` (`U0.k0()`), or an enum's `N0.e1`: case c of sum
        type i (payloads of at most size); with mv, payload mv_at is the
        move `v^` of variable mv."""
        var ty = self.intern(SUM, i, -1)
        var head = String(self.sum_name(i), ".", self.case_name(i, c))
        if self.sum_enum[i]:
            return self.add(E_SUM, c, ty, [], [], head^)
        var kids = List[Int]()
        var parts = List[String]()
        var ps = self.sums[i][c].copy()
        for j in range(len(ps)):
            var x: Int
            if j == mv_at:
                x = self.move_mark(
                    self.add(
                        E_MOVE, mv, ps[j], [], [], String(ctx.names[mv], "^")
                    )
                )
            else:
                x = self.gen_typed(data, ctx, ps[j], size, P_OWNED)
            kids.append(x)
            parts.append(self.exprs[x].text)
        var text = String(head, "(", ", ".join(parts), ")")
        return self.add(E_SUM, c, ty, kids^, [], text^)

    def sum_subject(
        mut self, mut data: ConjectureData, mut ctx: Ctx, i: Int
    ) raises -> Int:
        """A temporary of sum type i: a case's value, or (half the time,
        3/4 for an enum, whose values are constants) a ternary of two
        cases' values (drawn without moves: one doesn't run)."""
        var n = len(self.sums[i])
        var tern = data.draw(integers(0, 3)) < (3 if self.sum_enum[i] else 2)
        if not tern:
            return self.sum_value(data, ctx, i, pick(data, n))
        # (the condition first: with a constant one, the branches are
        # drawn as a constant ternary's, see `hide_facts`)
        ctx.no_move += 1
        var l = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        var r = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        var const_c = Int(self.is_const(l) and self.is_const(r))
        ctx.const_tern += const_c
        var facts = self.hide_facts(const_c == 1)
        var a: Int
        var b: Int
        try:
            a = self.sum_value(data, ctx, i, pick(data, n))
            b = self.sum_value(data, ctx, i, pick(data, n))
        except err:
            self.restore_facts(facts^)
            raise err^
        self.restore_facts(facts^)
        ctx.const_tern -= const_c
        ctx.no_move -= 1
        var op = pick(data, comptime (len(CMP_OPS)))
        var ops = materialize[CMP_OPS]()
        var text = String(
            "(",
            self.exprs[a].text,
            " if ",
            self.exprs[l].text,
            " ",
            ops[op],
            " ",
            self.exprs[r].text,
            " else ",
            self.exprs[b].text,
            ")",
        )
        return self.add(
            E_TERN, op, self.intern(SUM, i, -1), [l, r, a, b], [], text^
        )

    def sum_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        i: Int,
        cands: List[Int],
        mut binds: List[Int],
        allow_var: Bool = True,
        place: Bool = False,
        place_e: Int = -1,
        place_mut: Bool = False,
    ) raises -> Int:
        """A pattern for sum type i, of a case among cands: `.k1(p, ...)`
        (p for the payload's type), an enum's `.e1`, or a third of the time
        `.e0 | .e2` (`.k0() | .k2()`) of cases without payloads, but not
        all of the type's (no case after it would be reachable). For the
        pat_enum mutant, a case the type doesn't have; for pat_arity, a
        payload pattern too many or too few. On a place (a variable or a
        field, which FM freezes while the names are in scope), the names
        bind read-only references to the payloads, which FM takes for
        read-only locals; a pat_var mutant there is `var bN` for a payload
        that isn't ImplicitlyCopyable ("cannot be implicitly copied").
        With place_e (the place's expression: not for a `while case`,
        whose body assigns the place), half of the payloads are `ref bN`, which writes through
        when the place is mutable (place_mut; else a write is "expression
        must be mutable in assignment")."""
        var ty = self.intern(SUM, i, -1)
        var c = cands[pick(data, len(cands))]
        var fields: List[Int] = [c]
        var kids = List[Int]()
        if len(self.sums[i][c]) == 0 and data.draw(integers(0, 2)) == 0:
            var d = cands[pick(data, len(cands))]
            if d != c and len(self.sums[i][d]) == 0 and len(self.sums[i]) > 2:
                fields.append(d)
        for t in self.sums[i][c].copy():
            if (
                place
                and self.cap_of(t, ctx.bounds) < CAP_IC
                and not self.in_const_if(ctx)
                and self.chance(data, MU_PAT_VAR)
            ):
                var bname = String(MARK, "b", ctx.counter)
                ctx.counter += 1
                var k = self.add_pat(
                    PatNode(PK_VAR, t, -1, -1, True, bname^, [], [])
                )
                binds.append(k)
                kids.append(k)
                self.mutated = True
                continue
            var rodds = 1 if self.wants_near(NR_REF_PAYLOAD) else 2
            if (
                place_e >= 0
                and getenv("DECL_FUZZ_NO_REF_PAYLOAD") == ""
                and data.draw(integers(0, rodds - 1)) == 0
            ):
                var rname = String("b", ctx.counter)
                ctx.counter += 1
                var k = self.add_pat(
                    PatNode(
                        PK_REF, t, place_e, Int(place_mut), True, rname^, [], []
                    )
                )
                binds.append(k)
                kids.append(k)
                continue
            kids.append(
                self.sub_pattern(
                    data, ctx, t, -1, False, 0, True, binds, allow_var
                )
            )
        var name = self.case_name(i, c)
        var bad = -1
        if (
            self.wants(MU_PAT_ENUM)
            and not self.in_const_if(ctx)
            and self.chance(data, MU_PAT_ENUM)
        ):
            var names: List[String] = [
                "nope",
                "e9",
                "k0",
                "None",
            ] if self.sum_enum[i] else [
                "nope",
                "k9",
                "e0",
                "Some",
            ]
            name = String(MARK, names[pick(data, len(names))])
            self.mutated = True
        elif (
            self.wants(MU_PAT_ARITY)
            and not self.in_const_if(ctx)
            and self.chance(data, MU_PAT_ARITY)
        ):
            # (-7: the last payload's pattern left out; -8: `_` added, or
            # an enum's `()`)
            bad = -7 if len(kids) > 0 and data.draw(booleans()) else -8
            name = String(MARK, name)
            self.mutated = True
        return self.add_pat(
            PatNode(PK_CASE, ty, c, bad, False, name^, fields^, kids^)
        )

    def draw_sum(mut self, mut data: ConjectureData) raises -> Int:
        """For a pattern's subject, perhaps (a third of the time, half for
        the sum kinds) one of the program's own sum types; else -1."""
        if len(self.sums) == 0:
            return -1
        var odds = 2 if self.sum_kind() else 3
        if data.draw(integers(0, odds - 1)) > 0:
            return -1
        return pick(data, len(self.sums))

    def covers(self, p: Int) -> List[Int]:
        """The cases of a sum type that pattern p (a PK_CASE) matches
        every value of."""
        ref node = self.pats[p]
        for k in node.kids:
            if not self.irrefutable(k):
                return []
        return node.fields.copy()

    def tuple_var_workaround(self) -> Bool:
        """A `var` binding from a temporary tuple is "use of uninitialized
        value '(tuple element)'" beside an element pattern that can fail
        (`case (var z, 3) = (e1, e2)`), and in `if` and `match` when it's
        bound by a `ref` and another element isn't a `var` (`case (var
        z, w) = (e1, e2)` then `ref r = z`): a tuple with a `var` element
        has only `var` elements (DECL_FUZZ_NO_TUPLE_VAR_WORKAROUND=1 lifts
        it). In a `guard`, one after the first clause copies its elements
        ("cannot be implicitly copied"): no `var` elements there
        (DECL_FUZZ_NO_GUARD_VAR_WORKAROUND=1 allows them)."""
        return getenv("DECL_FUZZ_NO_TUPLE_VAR_WORKAROUND") == ""

    def sub_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        field: Int,
        place: Bool,
        nested: Int,
        refutable: Bool,
        mut binds: List[Int],
        allow_var: Bool = True,
        as_ok: Bool = True,
    ) raises -> Int:
        """The pattern for one field (field >= 0) or tuple element (or
        payload) of type ty. In a variable subject (place), a name binds the
        field read-only, and nested patterns bind nothing (their places
        would be deeper); without refutable, only `_`, names and `var`
        names. An element or payload of a temporary may be `p as bN`
        (not a field: "expected ')'")."""
        var kinds: List[Int] = [PK_WILD, PK_BIND, PK_BIND]
        if as_ok and field < 0 and not place:
            kinds.append(PK_AS)
        if place and field < 0:
            kinds = [PK_WILD]
        if place and field >= 0:
            # (`ref name`, writing through: twice for the pat_ref kinds)
            kinds.append(PK_REF)
            if self.mutant == MU_PAT_RO or self.near == NR_PAT_REF:
                kinds += [PK_BIND, PK_REF]
        if allow_var and self.cap_of(ty, ctx.bounds) == CAP_IC:
            kinds.append(PK_VAR)
        if refutable and ty == self.int_ty:
            kinds += [PK_LIT, PK_LIT, PK_OR, PK_EQ]
        if refutable and nested < 1 and self.pattern_ok(ty):
            kinds.append(PK_STRUCT)
        # (a case pattern for a field or element of a sum type, not in a
        # place, whose nested patterns bind nothing)
        if (
            refutable
            and nested < 1
            and not place
            and self.tkind[ty] == SUM
            and getenv("DECL_FUZZ_NO_NESTED_CASE") == ""
        ):
            kinds += [PK_CASE, PK_CASE]
        # (`.Some(p)` or `.None` for an Optional field or element; in a
        # place, binding nothing)
        if (
            refutable
            and nested < 1
            and self.tkind[ty] == OPT
            and getenv("DECL_FUZZ_NO_OPT_FIELDS") == ""
        ):
            kinds += [PK_SOME, PK_SOME]
            if self.opt_kind():
                kinds += [PK_SOME, PK_SOME, PK_SOME, PK_SOME]
        # (a list pattern for a List field: of a temporary, or of the
        # variable opt_bind_subj, which its names freeze, see list_field_pattern)
        if (
            refutable
            and nested < 1
            and self.tkind[ty] == LIST
            and self.list_fields_ok()
            and (not place or (field >= 0 and self.opt_bind_subj >= 0))
        ):
            kinds += [PK_LIST, PK_LIST]
            if self.list_kind():
                kinds += [PK_LIST, PK_LIST]
        if (
            ty == self.int_ty
            and refutable
            and not self.in_const_if(ctx)
            and self.chance(data, MU_INIT_PAT)
        ):
            # an init_pat mutant: an initializer-list pattern for an Int
            self.mutated = True
            return self.add_pat(
                PatNode(
                    PK_WILD, ty, -1, -9, False, String(MARK, "{f0 = _}"), [], []
                )
            )
        var k = kinds[pick(data, len(kinds))]
        if (
            place
            and field >= 0
            and self.opt_bind_subj >= 0
            and PK_SOME in kinds
            and data.draw(integers(0, 3)) > 0
        ):
            k = PK_SOME  # (3/4 of a variable's Optional fields, to bind)
        if k == PK_SOME:
            return self.opt_sub_pattern(data, ctx, ty, place, binds, field)
        if k == PK_LIST:
            return self.list_field_pattern(
                data, ctx, ty, place, binds, field, allow_var
            )
        if k == PK_CASE:
            var si = self.tid[ty]
            var all = List[Int]()
            for c in range(len(self.sums[si])):
                all.append(c)
            return self.sum_pattern(data, ctx, si, all, binds, allow_var)
        if k == PK_AS:
            var inner = self.sub_pattern(
                data,
                ctx,
                ty,
                field,
                place,
                nested,
                refutable,
                binds,
                False,
                False,
            )
            return self.as_pattern(data, ctx, inner, ty, -1, binds)
        var bad_var = False
        if (
            field >= 0
            and place  # (out of a temporary, it may become a move: #7659)
            and self.cap_of(ty, ctx.bounds) < CAP_IC
            and not self.in_const_if(ctx)
            and self.chance(data, MU_PAT_VAR)
        ):
            # (a copy of a field: Mojo moves only out of a tuple)
            k = PK_VAR
            bad_var = True
            self.mutated = True
        if k == PK_STRUCT:
            return self.struct_pattern(
                data, ctx, ty, place, nested + 1, binds, allow_var
            )
        if k == PK_LIT:
            var l = pick(data, len(self.literals))
            return self.add_pat(PatNode(k, ty, l, -1, False, "", [], []))
        if k == PK_OR:
            var l1 = pick(data, len(self.literals))
            var l2 = pick(data, len(self.literals))
            return self.add_pat(PatNode(k, ty, l1, l2, False, "", [], []))
        if k == PK_EQ:
            # (it runs only if the fields before it matched: no moves)
            ctx.no_move += 1
            var e = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            ctx.no_move -= 1
            return self.add_pat(PatNode(k, ty, e, -1, False, "", [], []))
        if k == PK_WILD:
            return self.add_pat(PatNode(k, ty, -1, -1, False, "", [], []))
        var name = String(MARK if bad_var else "", "b", ctx.counter)
        ctx.counter += 1
        # (a name in a variable subject's top level: a read-only `ref`
        # binding to the field, else a local)
        var push = k == PK_VAR or not place
        var p = self.add_pat(PatNode(k, ty, -1, field, push, name^, [], []))
        binds.append(p)
        return p

    def list_field_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        place: Bool,
        mut binds: List[Int],
        field: Int,
        allow_var: Bool = True,
    ) raises -> Int:
        """A list pattern for a List field (`S(f1=[bN, *_])`). On a
        temporary, its names refer into it, read-only, and its elements
        get `var` names only with allow_var (in a temporary tuple, a
        `var` name in a list pattern is #7767's "use of uninitialized
        value '(tuple element)'": tuple_var_workaround). In place, field
        `field` of the variable opt_bind_subj: its names are snapshots to
        FM, the variable frozen while they're in scope (opt_bound), and its
        `ref bN` names (`v.f1` their place) write through when the variable
        is mutable."""
        if not place:
            return self.list_pattern(data, ctx, ty, binds, allow_var=allow_var)
        var sv = self.opt_bind_subj
        var n = len(binds)
        var pe = -1
        if self.ref_payload_ok(ctx, sv):
            pe = self.place_expr(ctx, sv, field)
        var p = self.list_pattern(
            data, ctx, ty, binds, pe, ctx.kinds[sv] != V_READ
        )
        self.list_field_pats.append(p)
        if len(binds) > n:
            self.opt_bound = True
        return p

    def opt_sub_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        place: Bool,
        mut binds: List[Int],
        field: Int = -1,
        opt_e: Int = -1,
    ) raises -> Int:
        """`.Some(p)` or (a third of the time) `.None` for a field or
        element of Optional type ty. In a place, p binds nothing (`_`, or
        an Int's literal) but, half the time, in a field of the variable
        opt_bind_subj (unless DECL_FUZZ_NO_OPT_FIELD_BINDS=1): a name, a
        read-only reference to the payload that FM takes for a snapshot
        (the variable is frozen while it's in scope, #7840), or `ref bN`,
        which writes through when the variable is mutable; or, half the
        time for a payload of a struct or sum type (unless
        DECL_FUZZ_NO_OPT_DEEP_BINDS=1), a struct or case pattern on the
        payload whose names bind deeper (`.Some(T(f0=bN, f1=ref bM))`,
        `.Some(.k1(ref bN))`), with the payload's place, `v.f1.value()`
        (an E_FIELD 0 of the field), for its `ref` names. In such a
        struct pattern, an Optional field of the payload (opt_e its place,
        `v.f1.value().f0`) binds the same way, deeper
        (`.Some(T(f0=.Some(ref bN)))`). Elsewhere p is any refutable
        pattern but a `var` name (#7767's form, as for an Optional
        subject)."""
        var pt = self.opt_payload(ty)
        var none = data.draw(integers(0, 2)) == 0
        if not place:
            return self.opt_pattern(
                data,
                ctx,
                pt,
                binds,
                none,
                getenv("DECL_FUZZ_NO_ENUM_VAR_WORKAROUND") != "",
            )
        if none:
            return self.add_pat(
                PatNode(PK_NONE, pt, -1, -1, False, "None", [], [])
            )
        var kid: Int
        var sv = self.opt_bind_subj
        if (
            sv >= 0
            and (field >= 0 or opt_e >= 0)
            and getenv("DECL_FUZZ_NO_OPT_FIELD_BINDS") == ""
            and (opt_e >= 0 or data.draw(booleans()))
        ):
            var pk = self.tkind[pt]
            # (always, for the Optional kinds, on a payload with an
            # Optional field: names bind deeper in it)
            var nested_opt = False
            if pk == STRUCT and self.opt_kind():
                for ft in self.fields_of(pt):
                    nested_opt = nested_opt or self.tkind[ft] == OPT
            if (
                getenv("DECL_FUZZ_NO_OPT_DEEP_BINDS") == ""
                and (pk == SUM or self.pattern_ok(pt))
                and (nested_opt or data.draw(booleans()))
            ):
                var pe = opt_e if opt_e >= 0 else self.place_expr(
                    ctx, sv, field
                )
                var payload_e = self.add(
                    E_FIELD,
                    0,
                    pt,
                    [pe],
                    [],
                    String(self.exprs[pe].text, ".value()"),
                )
                var ppe = payload_e
                if not self.ref_payload_ok(ctx, sv):
                    ppe = -1
                var pm = ctx.kinds[sv] != V_READ
                if pk == SUM:
                    var all = List[Int]()
                    for c in range(len(self.sums[self.tid[pt]])):
                        all.append(c)
                    kid = self.sum_pattern(
                        data, ctx, self.tid[pt], all, binds, True, True, ppe, pm
                    )
                else:
                    kid = self.struct_pattern(
                        data,
                        ctx,
                        pt,
                        False,
                        1,
                        binds,
                        True,
                        True,
                        ppe,
                        pm,
                        payload_e,
                    )
                self.opt_bound = True
                self.opt_deep_binds.append(kid)
                return self.add_pat(
                    PatNode(PK_SOME, pt, -1, -1, False, "Some", [], [kid])
                )
            var name = String("b", ctx.counter)
            ctx.counter += 1
            if self.ref_payload_ok(ctx, sv) and data.draw(booleans()):
                var pe = opt_e if opt_e >= 0 else self.place_expr(
                    ctx, sv, field
                )
                var pm = Int(ctx.kinds[sv] != V_READ)
                kid = self.add_pat(
                    PatNode(PK_REF, pt, pe, pm, True, name^, [], [])
                )
            else:
                kid = self.add_pat(
                    PatNode(PK_BIND, pt, -1, -1, True, name^, [], [])
                )
            binds.append(kid)
            self.opt_bound = True
            self.opt_field_binds.append(kid)
            if opt_e >= 0:
                self.opt_deeper_binds.append(kid)
        elif pt == self.int_ty and data.draw(booleans()):
            var l = pick(data, len(self.literals))
            kid = self.add_pat(PatNode(PK_LIT, pt, l, -1, False, "", [], []))
        else:
            kid = self.add_pat(PatNode(PK_WILD, pt, -1, -1, False, "", [], []))
        return self.add_pat(
            PatNode(PK_SOME, pt, -1, -1, False, "Some", [], [kid])
        )

    def struct_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        place: Bool,
        nested: Int,
        mut binds: List[Int],
        allow_var: Bool = True,
        brace_ok: Bool = True,
        place_e: Int = -1,
        place_mut: Bool = False,
        deep_e: Int = -1,
    ) raises -> Int:
        """`Head(f0=p0, ...)` for some of ty's fields (at least one), or
        (a third of the time, all for the init kinds, with brace_ok) the
        initializer-list pattern `{f0 = p0, ...}` (PatNode.a = 1), whose
        type is the subject's. For init_order, the fields out of their
        order; for init_pat, positional (b = -9) or one twice (b = -10).
        With place_e (the expression of the place matched, an Optional
        field's payload), a third of the fields' patterns are `ref bN`,
        which writes through when the place is mutable (place_mut). With
        deep_e (that payload's place, whether or not `ref` names are
        allowed), every Optional field is in the pattern, and two thirds
        of those not `ref` names get an opt_sub_pattern that binds their
        payloads too (unless DECL_FUZZ_NO_OPT_DEEPER=1)."""
        var fs = self.fields_of(ty)
        var fields = List[Int]()
        # (on a variable whose Optional fields' payloads it may bind, or
        # such a payload: every Optional field, and a third of the others,
        # which make the pattern refutable)
        var opt_binding = (
            place and nested == 0 and self.opt_bind_subj >= 0
        ) or deep_e >= 0
        for f in range(len(fs)):
            var r = data.draw(integers(0, 2))
            if opt_binding:
                if self.tkind[fs[f]] == OPT or r == 0:
                    fields.append(f)
            elif r > 0:
                fields.append(f)
        if len(fields) == 0:
            fields.append(pick(data, len(fs)))
        var kids = List[Int]()
        for f in fields:
            if (
                place_e >= 0
                and getenv("DECL_FUZZ_NO_REF_PAYLOAD") == ""
                and data.draw(integers(0, 2)) == 0
            ):
                var rname = String("b", ctx.counter)
                ctx.counter += 1
                var k = self.add_pat(
                    PatNode(
                        PK_REF,
                        fs[f],
                        place_e,
                        Int(place_mut),
                        True,
                        rname^,
                        [],
                        [],
                    )
                )
                binds.append(k)
                kids.append(k)
                continue
            if (
                deep_e >= 0
                and self.tkind[fs[f]] == OPT
                and getenv("DECL_FUZZ_NO_OPT_DEEPER") == ""
                and data.draw(integers(0, 2)) > 0
            ):
                var oe = self.add(
                    E_FIELD,
                    f,
                    fs[f],
                    [deep_e],
                    [],
                    String(
                        self.exprs[deep_e].text, ".", self.field_name(ty, f)
                    ),
                )
                kids.append(
                    self.opt_sub_pattern(data, ctx, fs[f], True, binds, -1, oe)
                )
                continue
            kids.append(
                self.sub_pattern(
                    data,
                    ctx,
                    fs[f],
                    f if nested == 0 else -1,
                    place,
                    nested,
                    True,
                    binds,
                    allow_var,
                    False,  # (no `as` in a field)
                )
            )
        var head = self.cty(ty, ctx)
        var init_kind = self.wants(MU_INIT_PAT) or self.wants_near(
            NR_INIT_ORDER
        )
        var brace = (
            brace_ok
            and (init_kind or data.draw(integers(0, 2)) == 0)
            and getenv("DECL_FUZZ_NO_INIT_PAT") == ""
        )
        var bad = -1
        if (
            nested == 0
            and not self.in_const_if(ctx)
            and self.chance(data, MU_PAT_FIELD)
        ):
            # (its first field is written `z`)
            bad = -7
            head = String(MARK, head)
            self.mutated = True
        elif (
            brace
            and not self.in_const_if(ctx)
            and self.chance(data, MU_INIT_PAT)
        ):
            bad = -9 if data.draw(booleans()) else -10
            head = String(MARK, head)
            self.mutated = True
        elif (
            len(fields) >= 2
            and not self.in_const_if(ctx)
            and self.near_chance(data, NR_INIT_ORDER)
        ):
            # (the kids with them: a rotation, so the order changes)
            var r = 1 + pick(data, len(fields) - 1)
            var nf = List[Int]()
            var nk = List[Int]()
            for i in range(len(fields)):
                nf.append(fields[(i + r) % len(fields)])
                nk.append(kids[(i + r) % len(kids)])
            fields = nf^
            kids = nk^
            head = String(MARK_NEAR, head)
            self.near_made = True
        return self.add_pat(
            PatNode(
                PK_STRUCT, ty, Int(brace), bad, False, head^, fields^, kids^
            )
        )

    def pattern_var(
        mut self, mut data: ConjectureData, ctx: Ctx, vars: List[Int]
    ) raises -> Int:
        """A variable subject for a struct pattern: for the Optional kinds
        (half the time for the others), one with an Optional field
        if there's one, whose payload the pattern may bind."""
        var ov = List[Int]()
        if getenv("DECL_FUZZ_NO_OPT_FIELD_BINDS") == "":
            for v in vars:
                for t in self.fields_of(ctx.types[v]):
                    if self.tkind[t] == OPT:
                        ov.append(v)
                        break
        if len(ov) > 0 and (self.opt_kind() or data.draw(booleans())):
            return ov[pick(data, len(ov))]
        return vars[pick(data, len(vars))]

    def subject_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        place: Bool,
        mut binds: List[Int],
    ) raises -> Int:
        """A struct pattern for a subject of type ty; for a pat_type mutant,
        perhaps for another type (its names then bind locals)."""
        if self.wants(MU_PAT_TYPE) and not self.in_const_if(ctx):
            var others = List[Int]()
            for t in ctx.pool:
                if t != ty and self.pattern_ok(t):
                    others.append(t)
            if len(others) > 0 and self.chance(data, MU_PAT_TYPE):
                var t = others[pick(data, len(others))]
                # (with its head: an initializer-list pattern's type is
                # the subject's)
                var p = self.struct_pattern(
                    data, ctx, t, False, 0, binds, True, False
                )
                self.pats[p].name = String(MARK, self.pats[p].name)
                self.mutated = True
                return p
        return self.struct_pattern(data, ctx, ty, place, 0, binds)

    def pat_covers(self, a: Int, b: Int) -> Bool:
        """Whether pattern a matches every value pattern b matches (False
        when unsure: `== e`, list patterns)."""
        if self.irrefutable(a):
            return True
        ref x = self.pats[a]
        ref y = self.pats[b]
        if y.kind == PK_AS:
            return self.pat_covers(a, y.kids[0])
        if x.kind == PK_AS:
            return self.pat_covers(x.kids[0], b)
        if x.kind == PK_LIT:
            return y.kind == PK_LIT and y.a == x.a
        if x.kind == PK_OR:
            if y.kind == PK_LIT:
                return y.a == x.a or y.a == x.b
            if y.kind == PK_OR:
                return (y.a == x.a or y.a == x.b) and (y.b == x.a or y.b == x.b)
            return False
        if x.kind == PK_NONE:
            return y.kind == PK_NONE
        if x.kind == PK_SOME:
            return y.kind == PK_SOME and self.pat_covers(x.kids[0], y.kids[0])
        if x.kind == PK_STRUCT and y.kind == PK_STRUCT:
            for i in range(len(x.fields)):
                if self.irrefutable(x.kids[i]):
                    continue
                var found = False
                for j in range(len(y.fields)):
                    if y.fields[j] == x.fields[i]:
                        if not self.pat_covers(x.kids[i], y.kids[j]):
                            return False
                        found = True
                if not found:
                    return False
            return True
        if x.kind == PK_TUPLE and y.kind == PK_TUPLE:
            if len(x.kids) != len(y.kids):
                return False
            for i in range(len(x.kids)):
                if not self.pat_covers(x.kids[i], y.kids[i]):
                    return False
            return True
        if x.kind == PK_CASE and y.kind == PK_CASE:
            var xs = x.fields.copy() if len(x.fields) > 0 else [x.a]
            var ys = y.fields.copy() if len(y.fields) > 0 else [y.a]
            for c in ys:
                if not has(xs, c):
                    return False
            var all = True
            for k in x.kids:
                if not self.irrefutable(k):
                    all = False
            if all:
                return True
            if len(ys) != 1 or len(x.kids) != len(y.kids):
                return False
            for i in range(len(x.kids)):
                if not self.pat_covers(x.kids[i], y.kids[i]):
                    return False
            return True
        return False

    def irrefutable(self, p: Int) -> Bool:
        """Whether pattern p matches every value."""
        ref node = self.pats[p]
        if (
            node.kind == PK_WILD
            or node.kind == PK_BIND
            or node.kind == PK_VAR
            or node.kind == PK_REF
        ):
            return True
        if node.kind == PK_AS:
            return self.irrefutable(node.kids[0])
        # (a list pattern is refutable to Mojo even when it isn't, `[*x]`)
        if node.kind != PK_STRUCT and node.kind != PK_TUPLE:
            return False
        for k in node.kids:
            if not self.irrefutable(k):
                return False
        return True

    def const_clauses(self, cs: Int) -> Bool:
        """Whether a `case` clause of set cs has a constant subject (`match
        100:`, `= (1, 2)`), which Mojo folds: its branches are drawn like a
        constant `if`'s, without raise points or mutants (a dead one isn't
        checked)."""
        for c in self.csets[cs]:
            ref cl = self.clauses[c]
            if cl.kind == CL_BOOL and self.const_cmp(cl.l, cl.r):
                return True  # (a constant comparison: folded too)
            if cl.kind != CL_CASE or len(cl.sexprs) == 0:
                continue
            var all_const = True
            for e in cl.sexprs:
                all_const = all_const and self.is_const(e)
            if all_const:
                return True
        return False

    def dead_else(self, cs: Int) -> Bool:
        """Whether Mojo takes the `else` of an `if` or `guard` with clause
        set cs for dead code: when every clause is an irrefutable pattern
        ("unreachable code after match that always completes"). Such an
        `else` is drawn like a constant `if`'s dead branch, without
        raising calls (modular/modular#7813) or mutants."""
        if self.const_clauses(cs):
            return True
        for c in self.csets[cs]:
            ref cl = self.clauses[c]
            if cl.kind == CL_BOOL or not self.irrefutable(cl.l):
                return False
        return True

    def push_binds(
        mut self,
        mut ctx: Ctx,
        binds: List[Int],
        subj: Int,
        depth: Int,
        from_tuple: Bool = False,
        alias: Int = -1,
    ):
        """Brings a pattern's bindings into scope: a local for each one
        that adds a variable, a read-only `ref` binding to the subject's
        field for the others. With alias, the variable holding the union
        place the names refer into (Ctx.alias_of; not a `var` name's);
        a `ref` one into a mutable place is `mut`. An `as` name of a
        temporary is a mutable reference to it to Mojo (the pattern's
        other names see writes through it), read-only to FM: in isa_ro, so
        that no mut_read mutant takes it; the pattern's other names
        (not `var` ones) are names into it (Ctx.alias_of), unless they
        have alias."""
        var first = len(ctx.names)
        var as_var = -1
        for p in binds:
            ref node = self.pats[p]
            if node.push:
                var kind = V_OWNED if node.kind == PK_VAR else V_READ
                if node.kind == PK_REF and node.b == 1:
                    kind = V_MUT
                ctx.push(node.name.copy(), node.ty, kind)
                ctx.from_tuple[len(ctx.names) - 1] = from_tuple
                if node.kind != PK_VAR:
                    ctx.alias_of[len(ctx.names) - 1] = alias
                if node.kind == PK_AS:
                    ctx.isa_ro.append(len(ctx.names) - 1)
                    as_var = len(ctx.names) - 1
            else:
                ctx.ref_names.append(node.name.copy())
                ctx.ref_var.append(subj)
                ctx.ref_field.append(node.b)
                ctx.ref_depth.append(depth)
                # (an `as` binding of a variable writes through)
                ctx.ref_ro.append(node.kind != PK_REF and node.kind != PK_AS)
        if as_var >= 0 and alias < 0:
            var i = first
            for p in binds:
                ref node = self.pats[p]
                if not node.push:
                    continue
                if node.kind != PK_VAR and i != as_var:
                    ctx.alias_of[i] = as_var
                i += 1

    def interior_hit(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a reference into an Optional payload of v, or of a
        variable sharing v's origin, is live (Ctx.interior): v itself, the
        variable v is a pattern's name into, a name into v, or another
        name into the same variable (Ctx.alias_of; names into names too,
        alias_root)."""
        var r = self.alias_root(ctx, v)
        for u in ctx.interior:
            if u == v:
                return True
            if u < len(ctx.alias_of) and self.alias_root(ctx, u) == r:
                return True
        return False

    def sum_places(mut self, ctx: Ctx) -> List[Int]:
        """Places of the program's own sum types that a case pattern can
        match in place: live variables (parameters too) and fields of live
        variables, v * 64 + f + 1 (f = -1 for the variable); not one bound
        out of a temporary tuple (see Ctx.from_tuple)."""
        var out = List[Int]()
        if getenv("DECL_FUZZ_NO_SUM_PLACES") != "":
            return out^
        for v in range(len(ctx.names)):
            if not ctx.live[v] or ctx.excl[v] or self.tuple_bound(ctx, v):
                continue
            var t = ctx.types[v]
            if self.tkind[t] == SUM:
                out.append(v * 64)
            var fs = self.fields_of(t)
            for f in range(len(fs)):
                if self.tkind[fs[f]] == SUM:
                    out.append(v * 64 + f + 1)
        return out^

    def draw_sum_place(
        mut self, mut data: ConjectureData, ctx: Ctx
    ) raises -> Int:
        """For a pattern's subject, perhaps (a third of the time, half for
        the sum kinds) a place of one of the program's own sum types (see
        sum_places); else -1."""
        var places = self.sum_places(ctx)
        if len(places) == 0:
            return -1
        var odds = 2 if self.sum_kind() else 3
        if self.wants_near(NR_REF_PAYLOAD):
            odds = 1
        if data.draw(integers(0, odds - 1)) > 0:
            return -1
        return places[pick(data, len(places))]

    def sum_place_ty(mut self, ctx: Ctx, sp: Int) -> Int:
        var v = sp // 64
        var f = sp % 64 - 1
        return ctx.types[v] if f < 0 else self.fields_of(ctx.types[v])[f]

    def ref_writes(
        mut self, mut data: ConjectureData, mut ctx: Ctx, n: Int
    ) raises -> List[Int]:
        """`bN = e` for a `mut` name into a union place among the
        variables from n, if there is one (to begin the block in their
        scope: writes through them are otherwise rare)."""
        var out = List[Int]()
        var vs = List[Int]()
        for v in range(n, len(ctx.names)):
            if ctx.alias_of[v] >= 0 and ctx.kinds[v] == V_MUT:
                vs.append(v)
        if len(vs) > 0:
            ctx.no_move += 1
            var st = self.gen_reinit(data, ctx, vs[pick(data, len(vs))])
            ctx.no_move -= 1
            if self.near_chance(data, NR_REF_PAYLOAD):
                _ = self.mark_near(self.stmts[st].e)
            out.append(st)
        return out^

    def ref_payload_ok(self, ctx: Ctx, v: Int) -> Bool:
        """Whether a case pattern on a place in v can bind `ref` names:
        not when v is frozen already (an outer pattern's names, which FM
        takes for snapshots, would see the writes), and only when FM and
        Mojo agree on v's mutability (FM makes other variables read-only
        for a while, in a `try` or a `comptime if`, which Mojo can write
        through such a name)."""
        return not has(ctx.isa_ro, v) and (
            ctx.kinds[v] != V_READ or ctx.fixed[v]
        )

    def freeze(mut self, mut ctx: Ctx, v: Int):
        """Makes v read-only to FM while a case pattern's bindings into it
        are in scope (its kind V_READ, in isa_ro so that no mutant takes it
        for a read variable, and its `ref` bindings and holders read-only):
        Mojo doesn't invalidate the bindings when v is assigned, and they
        then read the new value as the old case's payload
        (modular/modular#7840).
        Recorded in ctx.frozen for `thaw`."""
        ctx.frozen.append(v * 8 + ctx.kinds[v])
        if ctx.kinds[v] != V_READ:
            ctx.isa_ro.append(v)
        ctx.kinds[v] = V_READ
        for b in range(len(ctx.ref_var)):
            if ctx.ref_var[b] == v:
                ctx.ref_ro[b] = True

    def thaw(mut self, mut ctx: Ctx, n_frozen: Int, n_isa: Int, ro: List[Bool]):
        """Undoes the freezes from n_frozen on: ctx.isa_ro back to n_isa
        entries, and the `ref` bindings' read-only flags to ro's. (A
        variable a clause bound, which a later clause froze, is out of
        scope by then.)"""
        while len(ctx.frozen) > n_frozen:
            var x = ctx.frozen.pop()
            if x // 8 < len(ctx.kinds):
                ctx.kinds[x // 8] = x % 8
        ctx.isa_ro.resize(n_isa, 0)
        for b in range(min(len(ro), len(ctx.ref_ro))):
            ctx.ref_ro[b] = ro[b]

    def subject_vars(mut self, ctx: Ctx) -> List[Int]:
        """Live variables a struct pattern can match (in place)."""
        var out = List[Int]()
        for v in range(len(ctx.names)):
            if (
                ctx.live[v]
                and not ctx.excl[v]
                and self.pattern_ok(ctx.types[v])
            ):
                out.append(v)
        return out^

    def rvalue_subject(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int
    ) raises -> Int:
        """A temporary of type ty (a place is copied: `v.copy()`, or an
        Int `Int(v)`)."""
        var state = self.mutation_state()
        var e = self.gen_typed(data, ctx, ty, BODY_SIZE - 2, P_OWNED)
        if self.mutation_state() != state and (
            self.is_place(e)
            or self.mutant == MU_IMPLICIT_COPY
            or self.mutant == MU_TYPE
        ):
            # (an implicit_copy mutant's place: a valid subject, and with
            # `.copy()` a valid value; a type mutant in the subject, whose
            # type Mojo infers, is reported at a case; gen_stmt undoes it)
            raise Error("STUCK")
        if self.is_place(e):
            var text = String(self.exprs[e].text, ".copy()")
            if ty == self.int_ty:
                text = String("Int(", self.exprs[e].text, ")")
            e = self.add(E_COPY, 0, ty, [e], [], text^)
        return e

    def opt_subject(
        mut self, mut data: ConjectureData, mut ctx: Ctx, ty: Int
    ) raises -> Int:
        """A temporary Optional of payload type ty: `Optional[T](e)`,
        `Optional[T](None)` (a quarter of the time), or (a quarter) a
        ternary of the two."""
        var t = self.cty(ty, ctx)
        var form = data.draw(integers(0, 3))
        var none = self.add(
            E_OPT, 0, ty, [], [], String("Optional[", t, "](None)")
        )
        if form == 0:
            return none
        # (for a ternary, the condition first: with a constant one, the
        # branches are drawn as a constant ternary's, see `hide_facts`;
        # the branches are owned values, with no moves there)
        var l = -1
        var r = -1
        var const_c = 0
        if form == 1:
            ctx.no_move += 1
            l = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            r = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            const_c = Int(self.is_const(l) and self.is_const(r))
            ctx.const_tern += const_c
        var facts = self.hide_facts(const_c == 1)
        var x: Int
        try:
            x = self.gen_typed(data, ctx, ty, BODY_SIZE - 2, P_OWNED)
        except err:
            self.restore_facts(facts^)
            raise err^
        self.restore_facts(facts^)
        if form == 1:
            ctx.const_tern -= const_c
            ctx.no_move -= 1
        var some = self.add(
            E_OPT,
            1,
            ty,
            [x],
            [],
            String("Optional[", t, "](", self.exprs[x].text, ")"),
        )
        if form == 1:
            var op = pick(data, comptime (len(CMP_OPS)))
            var ops = materialize[CMP_OPS]()
            var a = some if data.draw(booleans()) else none
            var b = none if a == some else some
            var text = String(
                "(",
                self.exprs[a].text,
                " if ",
                self.exprs[l].text,
                " ",
                ops[op],
                " ",
                self.exprs[r].text,
                " else ",
                self.exprs[b].text,
                ")",
            )
            return self.add(E_TERN, op, ty, [l, r, a, b], [], text^)
        return some

    def opt_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        mut binds: List[Int],
        none: Bool,
        allow_var: Bool = True,
        place_e: Int = -1,
        place_mut: Bool = False,
    ) raises -> Int:
        """`.Some(p)` (p for ty, refutable) or (with none) `.None`; for
        the pat_enum mutant, a case Optional doesn't have. With place_e
        (an Optional variable's expression), half the time `.Some(ref
        bN)`, which writes through when the variable is mutable
        (place_mut; else a write is "expression must be mutable in
        assignment")."""
        var name = String("None" if none else "Some")
        if (
            self.wants(MU_PAT_ENUM)
            and not self.in_const_if(ctx)
            and self.chance(data, MU_PAT_ENUM)
        ):
            var names: List[String] = ["Nope", "Value", "none", "some"]
            name = String(MARK, names[pick(data, len(names))])
            self.mutated = True
        if none:
            return self.add_pat(
                PatNode(PK_NONE, ty, -1, -1, False, name^, [], [])
            )
        var rodds = 1 if self.wants_near(NR_REF_PAYLOAD) else 2
        var k: Int
        if (
            place_e >= 0
            and getenv("DECL_FUZZ_NO_REF_PAYLOAD") == ""
            and data.draw(integers(0, rodds - 1)) == 0
        ):
            var rname = String("b", ctx.counter)
            ctx.counter += 1
            k = self.add_pat(
                PatNode(
                    PK_REF, ty, place_e, Int(place_mut), True, rname^, [], []
                )
            )
            binds.append(k)
        else:
            k = self.sub_pattern(
                data, ctx, ty, -1, False, 0, True, binds, allow_var
            )
        return self.add_pat(PatNode(PK_SOME, ty, -1, -1, False, name^, [], [k]))

    def opt_type(mut self, mut data: ConjectureData, ctx: Ctx) raises -> Int:
        """A payload type for an Optional subject (not an error's, nor a
        conditional type), or -1. In a body with a `where`, not one that
        mentions a type parameter: Mojo gives the payload the refined type
        (modular/modular#7811), and a `guard` binding it crashes the
        compiler (modular/modular#7609), unless
        DECL_FUZZ_NO_WHERE_WORKAROUND=1."""
        var tys = List[Int]()
        for t in ctx.pool:
            var k = self.tkind[t]
            if self.where_workaround() and self.mentions_param(t):
                continue
            if k != ERR and k != COND and k != ASSOC:
                tys.append(t)
        if len(tys) == 0:
            return -1
        return tys[pick(data, len(tys))]

    def case_clause(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        depth: Int,
        first: Bool,
        in_guard: Bool = False,
    ) raises -> Int:
        """`case <pattern> = <subject>`, its bindings in scope after it (at
        depth): the subject a variable, a temporary struct, or a tuple of
        temporaries; moves only in the first clause (the others may not
        run)."""
        self.guard_lists = in_guard
        try:
            var c = self.case_clause_in(data, ctx, depth, first, in_guard)
            self.guard_lists = False
            return c
        except err:
            self.guard_lists = False
            raise err^

    def case_clause_in(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        depth: Int,
        first: Bool,
        in_guard: Bool,
    ) raises -> Int:
        """`case_clause`'s body. A quarter of the clauses (half for the list
        kinds) are on a list: a list place (not in a `guard`, whose
        bindings stay in scope after it, while the place would have to
        stay frozen), frozen when the pattern binds names or tells the
        list's length (Program.clause_lens, for an `if`'s then branch), or
        a temporary."""
        var tuple_var = not (
            in_guard
            and not first
            and getenv("DECL_FUZZ_NO_GUARD_VAR_WORKAROUND") == ""
        )
        ctx.no_move += Int(not first)
        var vars = self.subject_vars(ctx)
        var structs = List[Int]()
        for t in ctx.pool:
            if self.pattern_ok(t):
                structs.append(t)
        var form = data.draw(integers(0, 3))
        if form == 0 and len(vars) == 0:
            form = 1
        if form == 1 and len(structs) == 0:
            form = 2
        var oty = self.opt_type(data, ctx) if form == 3 else -1
        if form == 3 and oty < 0:
            form = 2
        var si = self.draw_sum(data)
        # (not in a `guard`, whose bindings stay in scope after it, while
        # the place would have to stay frozen)
        var sp = -1 if in_guard else self.draw_sum_place(data, ctx)
        if sp >= 0:
            si = self.tid[self.sum_place_ty(ctx, sp)]
        if si >= 0:
            form = 4
        var lty = -1
        if si < 0:
            var lts = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == LIST:
                    lts.append(t)
            if len(lts) > 0 and data.draw(integers(0, 3)) < (
                2 if self.list_kind() else 1
            ):
                lty = lts[pick(data, len(lts))]
                form = 5
        var binds = List[Int]()
        var cl: Clause
        var subj = -1
        var alias = -1  # (the variable of a union place matched)
        var opt_freeze = False  # (names into subj's Optional fields)
        if form == 4 and sp >= 0:
            # a case of a variable or field of one of the program's own
            # sum types, which the clause's bindings refer into: frozen
            # until the statement thaws it
            var v = sp // 64
            var f = sp % 64 - 1
            ctx.touched[v] = True
            var all = List[Int]()
            for c in range(len(self.sums[si])):
                all.append(c)
            var pe = self.place_expr(ctx, v, f)
            var p = self.sum_pattern(
                data,
                ctx,
                si,
                all,
                binds,
                place=True,
                # (no `ref` names into a place frozen already: an outer
                # pattern's names, FM's snapshots, would see the writes)
                place_e=pe if self.ref_payload_ok(ctx, v) else -1,
                place_mut=ctx.kinds[v] != V_READ,
            )
            if f < 0:
                cl = Clause(CL_CASE, 0, p, -1, v, [], ctx.names[v].copy())
            else:
                cl = Clause(CL_CASE, 0, p, -1, -1, [pe], "")
            if len(binds) > 0:
                self.freeze(ctx, v)
            alias = v
        elif form == 5:
            var lps = List[Int]()
            if not in_guard:
                lps = self.list_places(ctx, lty)
            if len(lps) > 0 and data.draw(integers(0, 2)) > 0:
                var q = self.pick_lplace(data, ctx, lps)
                var v = qv(q)
                var f = qf(q)
                ctx.touched[v] = True
                var wr = self.lplace_wr(ctx, q)
                var pe = self.lplace_expr(ctx, q)
                # (into an element `l[k]`, `ref` names when l's elements
                # can be assigned: l is frozen already; into a span variable,
                # when it's a mutable Span parameter)
                var elem = qk(q) >= 0 or self.tkind[ctx.types[v]] == SPAN
                var p = self.list_pattern(
                    data,
                    ctx,
                    lty,
                    binds,
                    pe if (wr if elem else self.ref_payload_ok(ctx, v)) else -1,
                    wr if elem else ctx.kinds[v] != V_READ,
                )
                if f < 0 and not elem:
                    cl = Clause(CL_CASE, 0, p, -1, v, [], ctx.names[v].copy())
                else:
                    cl = Clause(CL_CASE, 0, p, -1, -1, [pe], "")
                var nfix = len(self.pats[p].kids)
                if len(binds) > 0 or nfix > 0:
                    self.freeze(ctx, v)
                    if nfix > 0 and self.index_ok():
                        self.clause_lens.append(
                            (q * 8 + nfix) * 2 + Int(wr and len(binds) == 0)
                        )
                alias = v
            else:
                var e = self.rvalue_subject(data, ctx, lty)
                if (
                    in_guard
                    and (
                        (not first and self.temp_field(e))
                        or self.temp_accessor(e)
                    )
                    and getenv("DECL_FUZZ_NO_GUARD_FIELD_WORKAROUND") == ""
                ):
                    var text = String(self.exprs[e].text, ".copy()")
                    e = self.add(E_COPY, 0, lty, [e], [], text^)
                var p = self.list_pattern(data, ctx, lty, binds)
                cl = Clause(CL_CASE, 0, p, -1, -1, [e], "")
        elif form == 4:
            # a case of the program's own `__union` or `__enum` type
            var e = self.sum_subject(data, ctx, si)
            var all = List[Int]()
            for c in range(len(self.sums[si])):
                all.append(c)
            var p = self.sum_pattern(data, ctx, si, all, binds)
            cl = Clause(CL_CASE, 0, p, -1, -1, [e], "")
        elif form == 3:
            # `.Some(p)` or `.None` on a temporary Optional
            var e = self.opt_subject(data, ctx, oty)
            var p = self.opt_pattern(
                data, ctx, oty, binds, data.draw(integers(0, 3)) == 0
            )
            cl = Clause(CL_CASE, 0, p, -1, -1, [e], "")
        elif form == 0:
            subj = self.pattern_var(data, ctx, vars)
            ctx.touched[subj] = True
            # (names into its Optional fields' payloads, not in a `guard`,
            # whose bindings stay in scope after it, while the variable
            # would have to stay frozen)
            self.opt_bind_subj = -1 if in_guard else subj
            self.opt_bound = False
            var p = self.subject_pattern(
                data, ctx, ctx.types[subj], True, binds
            )
            self.opt_bind_subj = -1
            if self.opt_bound:
                opt_freeze = True
                alias = subj
            p = self.maybe_as(data, ctx, p, ctx.types[subj], subj, binds)
            cl = Clause(CL_CASE, 0, p, -1, subj, [], ctx.names[subj].copy())
        elif form == 1:
            var ty = structs[pick(data, len(structs))]
            var e = self.rvalue_subject(data, ctx, ty)
            # (a guard's later clause on a field of a temporary, binding by
            # reference, fails to build at -O0, "operand #0 does not
            # dominate this use", modular/modular#7690, and so does any
            # clause on a reference into one through an accessor,
            # mojo-bugs/unfiled/guard-temp-accessor: there it's copied,
            # unless DECL_FUZZ_NO_GUARD_FIELD_WORKAROUND=1)
            if (
                in_guard
                and (
                    (not first and self.temp_field(e)) or self.temp_accessor(e)
                )
                and getenv("DECL_FUZZ_NO_GUARD_FIELD_WORKAROUND") == ""
            ):
                if self.cap_of(ty, ctx.bounds) < CAP_C:
                    raise Error("STUCK")
                var text = String(self.exprs[e].text, ".copy()")
                e = self.add(E_COPY, 0, ty, [e], [], text^)
            var p: Int
            if (
                self.wants(MU_PAT_ENUM)
                and not self.in_const_if(ctx)
                and self.chance(data, MU_PAT_ENUM)
            ):
                # (an enum case on a struct)
                var w = self.add_pat(
                    PatNode(PK_WILD, ty, -1, -1, False, "", [], [])
                )
                p = self.add_pat(
                    PatNode(
                        PK_SOME,
                        ty,
                        -1,
                        -1,
                        False,
                        String(MARK, "Some"),
                        [],
                        [w],
                    )
                )
                self.mutated = True
            else:
                p = self.subject_pattern(data, ctx, ty, False, binds)
                p = self.maybe_as(data, ctx, p, ty, -1, binds)
            cl = Clause(CL_CASE, 0, p, -1, -1, [e], "")
        else:
            # a tuple of two or three temporaries, perhaps moved in
            var n = data.draw(integers(2, 3))
            var tys = List[Int]()
            var es = List[Int]()
            for _ in range(n):
                var ty = self.draw_type(data, ctx.pool)
                tys.append(ty)
                es.append(self.gen(data, ctx, ty, BODY_SIZE - 2, P_OWNED))
            var kids = List[Int]()
            # (with the workaround, all `var` names or none)
            var all_var = (
                tuple_var
                and self.tuple_var_workaround()
                and data.draw(booleans())
            )
            for i in range(n):
                if all_var:
                    var name = String("b", ctx.counter)
                    ctx.counter += 1
                    var k = self.add_pat(
                        PatNode(PK_VAR, tys[i], -1, -1, True, name^, [], [])
                    )
                    binds.append(k)
                    kids.append(k)
                    continue
                kids.append(
                    self.sub_pattern(
                        data,
                        ctx,
                        tys[i],
                        -1,
                        False,
                        0,
                        True,
                        binds,
                        tuple_var and not self.tuple_var_workaround(),
                    )
                )
            var p = self.add_pat(
                PatNode(PK_TUPLE, -1, -1, -1, False, "", [], kids^)
            )
            cl = Clause(CL_CASE, 0, p, -1, -1, es^, "")
        ctx.no_move -= Int(not first)
        self.push_binds(ctx, binds, subj, depth, form == 2, alias)
        if opt_freeze:
            self.freeze(ctx, subj)
        self.clauses.append(cl^)
        return len(self.clauses) - 1

    def enum_cmp(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        mut op: Int,
        mut x: Int,
        mut y: Int,
    ) raises -> Bool:
        """For a comparison, a quarter of the time (half for the sum kinds)
        when the pool has one of the program's own enums: `l == r` or `l
        != r` on two values of it (op, x, y); the enum_cmp mutant makes it
        `<` ("'N0' does not implement the '__lt__' method"). False if
        not."""
        var ets = List[Int]()
        for t in ctx.pool:
            if self.tkind[t] == SUM and self.sum_enum[self.tid[t]]:
                ets.append(t)
        if len(ets) == 0 or data.draw(integers(0, 3)) >= (
            2 if self.sum_kind() else 1
        ):
            return False
        var t = ets[pick(data, len(ets))]
        x = self.gen_typed(data, ctx, t, 1, P_READ)
        y = self.gen_typed(data, ctx, t, 1, P_READ)
        op = 1 + pick(data, 2)
        if not self.in_const_if(ctx) and self.chance(data, MU_ENUM_CMP):
            op = 0
            x = self.mark(x)
            self.mutated = True
        return True

    def bool_clause(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`l op r` on Ints or enums (a guard, or a clause of an `if` or
        `guard`)."""
        var op = pick(data, comptime (len(CMP_OPS)))
        var x = -1
        var y = -1
        if not self.enum_cmp(data, ctx, op, x, y):
            x = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
            y = self.gen_typed(data, ctx, self.int_ty, 1, P_READ)
        self.clauses.append(Clause(CL_BOOL, op, x, y, -1, [], ""))
        return len(self.clauses) - 1

    def clause_set(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        depth: Int,
        in_guard: Bool = False,
    ) raises -> Int:
        """One to three clauses, at least one a `case`, each seeing the
        bindings of those before it; Boolean ones after the first may
        not run, so they don't move anything either."""
        var n = data.draw(integers(1, 3))
        var at = pick(data, n)  # (a `case` there at least)
        var set = List[Int]()
        for i in range(n):
            if i == at or data.draw(booleans()):
                set.append(self.case_clause(data, ctx, depth, i == 0, in_guard))
            else:
                ctx.no_move += Int(i > 0)
                set.append(self.bool_clause(data, ctx))
                ctx.no_move -= Int(i > 0)
        self.csets.append(set^)
        return len(self.csets) - 1

    def can_guard(self, ctx: Ctx) -> Bool:
        """Whether a `guard` can exit here (its `else` returns, or in a
        loop breaks or continues)."""
        return (
            ctx.ret >= 0
            and ctx.no_exit == 0
            and ctx.in_finally == 0
            and not self.in_const_if(ctx)
        )

    def pattern_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """A `match`, an `if` with `case` clauses, a `guard`, or `var (bA,
        bB) = (e1, e2)`."""
        var forms: List[Int] = [S_MATCH, S_IFC, S_DESTR]
        if self.can_guard(ctx):
            forms += [S_GUARD, S_GUARD]
        if self.wants(MU_GUARD_FALL) and self.can_guard(ctx):
            forms = [S_GUARD]
        elif self.wants(MU_PAT_SCOPE):
            forms = [S_IFC, S_GUARD] if self.can_guard(ctx) else [S_IFC]
        var form = forms[pick(data, len(forms))]
        ctx.new_statement()
        if form == S_DESTR:
            var n = data.draw(integers(2, 3))
            var es = List[Int]()
            var kids = List[Int]()
            var binds = List[Int]()
            for _ in range(n):
                var ty = self.draw_type(data, ctx.pool)
                es.append(self.gen(data, ctx, ty, BODY_SIZE - 2, P_OWNED))
                var name = String("b", ctx.counter)
                ctx.counter += 1
                var p = self.add_pat(
                    PatNode(PK_VAR, ty, -1, -1, True, name^, [], [])
                )
                kids.append(p)
                binds.append(p)
            var p = self.add_pat(
                PatNode(PK_TUPLE, -1, -1, -1, False, "", [], kids^)
            )
            self.clauses.append(Clause(CL_CASE, 0, p, -1, -1, es^, ""))
            self.csets.append([len(self.clauses) - 1])
            self.push_binds(ctx, binds, -1, ctx.depth, True)
            return self.add_stmt(
                Stmt(S_DESTR, -1, -1, -1, len(self.csets) - 1, [], [], "")
            )
        if form == S_MATCH:
            return self.match_statement(data, ctx)
        var n = len(ctx.names)
        if form == S_GUARD:
            var nref = len(ctx.ref_names)
            var set = self.clause_set(data, ctx, ctx.depth, True)
            if self.const_clauses(set):
                # (Mojo folds it: a false one would make the rest of the
                # block dead, and unchecked)
                raise Error("STUCK")
            # the `else` doesn't see the bindings: out of scope for it
            var saved = ctx.copy()
            ctx.truncate(n)
            while len(ctx.ref_names) > nref:
                _ = ctx.ref_names.pop()
                _ = ctx.ref_var.pop()
                _ = ctx.ref_field.pop()
                _ = ctx.ref_depth.pop()
                _ = ctx.ref_ro.pop()
            var exit = S_RETURN
            if ctx.in_loop > 0 and data.draw(booleans()):
                exit = S_BREAK if data.draw(booleans()) else S_CONTINUE
            var dead = Int(self.dead_else(set))
            # (Mojo doesn't check a dead `else`: not there)
            var fall = (
                dead == 0
                and not self.in_const_if(ctx)
                and self.chance(data, MU_GUARD_FALL)
            )
            ctx.depth += 1
            ctx.const_if += dead
            var orelse = self.gen_block(
                data, ctx, 1, False, -1, -1, -1 if fall else exit
            )
            ctx.const_if -= dead
            ctx.depth -= 1
            var scope = self.scope_use(data, ctx, saved, n, nref)
            if scope >= 0:
                orelse.insert(0, scope)
            # back in scope after it (the `else` doesn't fall through)
            for v in range(n, len(saved.names)):
                ctx.push(saved.names[v].copy(), saved.types[v], saved.kinds[v])
                ctx.from_tuple[v] = saved.from_tuple[v]
                ctx.alias_of[v] = saved.alias_of[v]
            for b in range(nref, len(saved.ref_names)):
                ctx.ref_names.append(saved.ref_names[b].copy())
                ctx.ref_var.append(saved.ref_var[b])
                ctx.ref_field.append(saved.ref_field[b])
                ctx.ref_depth.append(saved.ref_depth[b])
                ctx.ref_ro.append(saved.ref_ro[b])
            var st = self.add_stmt(
                Stmt(S_GUARD, -1, -1, -1, set, [], orelse^, "")
            )
            if fall:
                self.mutated = True
                self.marked_stmts.append(st)
            return st
        # S_IFC (the clauses run before either branch: drawn at this depth,
        # their bindings in scope in the first)
        var nref = len(ctx.ref_names)
        var n_frozen = len(ctx.frozen)
        var n_isa = len(ctx.isa_ro)
        var ro = ctx.ref_ro.copy()
        self.clause_lens = []
        var set = self.clause_set(data, ctx, ctx.depth + 1)
        ctx.depth += 1
        var bound = ctx.copy()
        var folded = Int(self.const_clauses(set))
        ctx.const_if += folded
        var n_lens = len(ctx.lens)
        ctx.lens += self.clause_lens.copy()
        self.clause_lens = []
        var then = self.ref_writes(data, ctx, n)
        then += self.gen_block(data, ctx, 2)
        ctx.lens.resize(n_lens, 0)
        ctx.const_if -= folded
        ctx.drop_refs(ctx.depth, n)
        ctx.truncate(n)
        self.thaw(ctx, n_frozen, n_isa, ro)
        var orelse = List[Int]()
        if data.draw(booleans()):
            var dead = Int(self.dead_else(set))
            ctx.const_if += dead
            orelse = self.gen_block(data, ctx, 2)
            ctx.const_if -= dead
        var scope = self.scope_use(data, ctx, bound, n, nref)
        if scope >= 0:
            orelse.insert(0, scope)
        ctx.depth -= 1
        return self.add_stmt(Stmt(S_IFC, -1, -1, -1, set, then^, orelse^, ""))

    def fresh_literals(
        mut self, mut data: ConjectureData, var p: Int, mut used: List[Int]
    ) raises:
        """An Int `match` with a negative literal in two cases (`case -1:`
        twice) is taken for exhaustive: the code after it is compiled as
        unreachable (a trap), and so are later cases (modular/modular#7828).
        So the literals of case p are ones no earlier case has (used),
        unless DECL_FUZZ_NO_DUP_CASE_WORKAROUND=1."""
        if getenv("DECL_FUZZ_NO_DUP_CASE_WORKAROUND") != "":
            return
        # (under any number of `as` names: `case 7 as b2 as b3:`)
        while self.pats[p].kind == PK_AS:
            p = self.pats[p].kids[0]
        var kind = self.pats[p].kind
        if kind != PK_LIT and kind != PK_OR:
            return
        var fresh = List[Int]()
        for l in range(len(self.literals)):
            if not has(used, self.literal_values[l]):
                fresh.append(l)
        if len(fresh) < 2:  # (then a wildcard)
            self.pats[p].kind = PK_WILD
            return
        if has(used, self.literal_values[self.pats[p].a]):
            self.pats[p].a = fresh[pick(data, len(fresh))]
        used.append(self.literal_values[self.pats[p].a])
        if kind == PK_OR:
            if has(used, self.literal_values[self.pats[p].b]):
                var rest = List[Int]()
                for l in fresh:
                    if not has(used, self.literal_values[l]):
                        rest.append(l)
                self.pats[p].b = (
                    rest[pick(data, len(rest))] if len(rest)
                    > 0 else self.pats[p].a
                )
            used.append(self.literal_values[self.pats[p].b])

    def scope_use(
        mut self,
        mut data: ConjectureData,
        ctx: Ctx,
        bound: Ctx,
        n: Int,
        nref: Int,
    ) raises -> Int:
        """For a pat_scope mutant, perhaps `_use(bN)` of a name that bound
        (in context bound: its variables from n, its `ref` bindings from
        nref) but is out of scope in ctx; else -1."""
        if not self.wants(MU_PAT_SCOPE) or self.in_const_if(ctx):
            return -1
        var names = List[String]()
        for v in range(n, len(bound.names)):
            names.append(bound.names[v])
        for b in range(nref, len(bound.ref_names)):
            names.append(bound.ref_names[b])
        if len(names) == 0 or not self.chance(data, MU_PAT_SCOPE):
            return -1
        var text = String(MARK, names[pick(data, len(names))])
        var e = self.add(E_LIT, 0, self.int_ty, [], [], text^)
        self.mutated = True
        return self.add_stmt(Stmt(S_USE, -1, e, -1, 0, [], [], ""))

    def list_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        lty: Int,
        mut binds: List[Int],
        place_e: Int = -1,
        place_mut: Bool = False,
        allow_var: Bool = True,
    ) raises -> Int:
        """`[p0, ..., pk]` with zero to three element patterns and, two
        thirds of the time, a star somewhere: `*_` or `*bN` (a SPAN, the
        elements between the others). The elements' patterns are
        flat (`_`, names, `var` names, `ref` names on a list place,
        place_e, writing through when it's mutable, place_mut, literals,
        `|`, `== e`; in a `guard`, `_`, literals, `|`, `== e` and `var`
        names, and only `*_`: names bound by reference are "use of
        invalidated interior reference" there, and `*bN` crashes the
        compiler, mojo-bugs/unfiled/guard-list-name and guard-list-star-crash,
        unless DECL_FUZZ_NO_GUARD_LIST_WORKAROUND=1): in a list
        pattern, one that needs the element type (a struct, initializer
        list, enum case or list pattern) doesn't get it ("cannot match
        value of type <<NULL TYPE>>", a crash for an initializer list,
        modular/modular#7844), unless DECL_FUZZ_NO_LIST_ELEM_WORKAROUND=1. No
        `var` names without allow_var. list_star: another `*_`."""
        var et = self.list_elem(lty)
        var n_binds = len(binds)
        var n = data.draw(integers(0, 3))
        var star = -1
        var sb = 0
        # (for list_inval and list_copy, always `*bN`: a name into the
        # list; for list_star, always `*_`)
        var named = self.mutant == MU_LIST_INVAL or self.near == NR_LIST_COPY
        if self.list_kind() or data.draw(integers(0, 2)) > 0:
            star = data.draw(integers(0, n))
            sb = Int(
                named or (self.mutant != MU_LIST_STAR and data.draw(booleans()))
            )
            if self.guard_list_workaround():
                sb = 0
        # (no init_pat mutant in an element: its type is lost there)
        var mutant = self.mutant
        if mutant == MU_INIT_PAT:
            self.mutant = -1
        var kids = List[Int]()
        var rest = -1
        try:
            for i in range(n + 1):
                if i == star and sb == 1:
                    var name = String("b", ctx.counter)
                    ctx.counter += 1
                    rest = self.add_pat(
                        PatNode(
                            PK_BIND,
                            self.span_of(lty, False),
                            -1,
                            -1,
                            True,
                            name^,
                            [],
                            [],
                        )
                    )
                    binds.append(rest)
                if i < n:
                    kids.append(
                        self.list_elem_pattern(
                            data, ctx, et, binds, place_e, place_mut, allow_var
                        )
                    )
        except err:
            self.mutant = mutant
            raise err^
        self.mutant = mutant
        var b = sb
        if (
            star >= 0
            and sb == 0
            and not self.in_const_if(ctx)
            and self.chance(data, MU_LIST_STAR)
        ):
            b = -11
            self.mutated = True
        var fields = List[Int]()
        if rest >= 0:
            fields.append(rest)
        for i in range(n_binds, len(binds)):
            self.elem_names.append(self.pats[binds[i]].name.copy())
        return self.add_pat(
            PatNode(PK_LIST, lty, star, b, False, "", fields^, kids^)
        )

    def list_elem_pattern(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        et: Int,
        mut binds: List[Int],
        place_e: Int = -1,
        place_mut: Bool = False,
        allow_var: Bool = True,
    ) raises -> Int:
        """An element's pattern in a list pattern (see list_pattern): on a
        list place (place_e), a third of the time (half for the list
        kinds) `ref bN`, unless DECL_FUZZ_NO_LIST_REF=1; `var` names only
        with allow_var."""
        var ic = allow_var and self.cap_of(et, ctx.bounds) == CAP_IC
        if self.guard_list_workaround():
            var r = data.draw(integers(0, 2))
            if et == self.int_ty and r == 0:
                var lit = self.sub_pattern(
                    data, ctx, et, -1, False, 1, True, binds, False, False
                )
                if len(binds) == 0 or binds[len(binds) - 1] != lit:
                    return lit
                _ = binds.pop()  # (a name: not here)
            if ic and r == 1:
                var name = String("b", ctx.counter)
                ctx.counter += 1
                var k = self.add_pat(
                    PatNode(PK_VAR, et, -1, -1, True, name^, [], [])
                )
                binds.append(k)
                return k
            return self.add_pat(PatNode(PK_WILD, et, -1, -1, False, "", [], []))
        if (
            place_e >= 0
            and getenv("DECL_FUZZ_NO_LIST_REF") == ""
            and data.draw(integers(0, 5)) < (3 if self.list_kind() else 2)
        ):
            var rname = String("b", ctx.counter)
            ctx.counter += 1
            var k = self.add_pat(
                PatNode(
                    PK_REF, et, place_e, Int(place_mut), True, rname^, [], []
                )
            )
            binds.append(k)
            return k
        if (
            getenv("DECL_FUZZ_NO_LIST_ELEM_WORKAROUND") != ""
            and self.pattern_ok(et)
            and data.draw(booleans())
        ):
            return self.struct_pattern(data, ctx, et, False, 1, binds)
        return self.sub_pattern(
            data,
            ctx,
            et,
            -1,
            False,
            1,
            True,
            binds,
            ic,
            False,
        )

    def elem_appends(mut self, ctx: Ctx) -> List[Int]:
        """The elements `l[k]` of lists of lists (list places, ELEM_Q) that
        `l[k].append(e)` can append to: l's elements can be assigned
        (known_lens, write: the context knows no inner list's length, and
        no pattern's name into l is in scope), and no `ref rN = l[k2][j]`
        binding into an element (or into a name into l) is in scope: Mojo
        gives the elements one origin, `l["element"]["element"]`, and
        invalidates it. (`ref rN = l[k]` is fine: it sees the append.)"""
        var out = List[Int]()
        if not self.nested_lists_ok():
            return out^
        for x in self.known_lens(ctx, True):
            var q = x // 8
            if qk(q) >= 0:
                continue
            var et = self.list_elem(self.list_place_ty(ctx, q))
            if self.tkind[et] != LIST:
                continue
            var v = qv(q)
            var bound = False
            for b in range(len(ctx.eref_place)):
                var p = ctx.eref_place[b] // 8
                bound = bound or (qk(p) >= 0 and qbase(p) == q)
                bound = bound or self.alias_under(ctx, qv(p), v)
            if bound:
                continue
            for k in range(x % 8):
                var p = q + (k + 1) * ELEM_Q
                if not has(out, p):
                    out.append(p)
        return out^

    def append_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx, elem: Bool = False
    ) raises -> Int:
        """`x.append(e)` on a mutable list place (take_place: mut_read and
        alias reach it), e not reading x; -1 if there's none. Or, half the
        time there's one (always with elem), on an element of a list of
        lists, `l[k].append(e)` (elem_appends; e may read l, but not through
        a name into it)."""
        var eqs = self.elem_appends(ctx)
        if len(eqs) > 0 and (elem or data.draw(booleans())):
            var q = eqs[pick(data, len(eqs))]
            var v = qv(q)
            ctx.touched[v] = True
            var rv = self.alias_root(ctx, v)
            for u in range(len(ctx.names)):
                if (
                    u != v
                    and ctx.alias_of[u] >= 0
                    and self.alias_root(ctx, u) == rv
                ):
                    ctx.excl[u] = True
            var target = self.lplace_spell(data, ctx, q)
            var et = self.list_place_ty(ctx, q)
            var x = self.gen_typed(data, ctx, self.list_elem(et), 2, P_OWNED)
            var text = String(
                self.exprs[target].text, ".append(", self.exprs[x].text, ")"
            )
            var ap = self.add(E_APPEND, 0, self.int_ty, [target, x], [], text^)
            return self.add_stmt(Stmt(S_EXPR, -1, ap, -1, 1, [], [], ""))
        var lts = List[Int]()
        for t in ctx.pool:
            if self.tkind[t] == LIST and len(self.mut_places(ctx, t)) > 0:
                lts.append(t)
        if len(lts) == 0:
            return -1
        var t = lts[pick(data, len(lts))]
        var x = self.take_place(data, ctx, t, True)
        var e = self.gen_typed(data, ctx, self.list_elem(t), 2, P_OWNED)
        var text = String(
            self.exprs[x].text, ".append(", self.exprs[e].text, ")"
        )
        var ap = self.add(E_APPEND, 0, self.int_ty, [x, e], [], text^)
        return self.add_stmt(Stmt(S_EXPR, -1, ap, -1, 1, [], [], ""))

    def list_case_extra(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        subj: Int,
        subj_mut: Bool,
        n: Int,
        binds: List[Int],
    ) raises -> List[Int]:
        """At the start of a case of a `match` on list variable subj, whose
        pattern bound binds (locals n on), perhaps: list_inval, `subj.
        append(e)` then a use of a name bound into it (both marked;
        subj_mut: it was mutable before the pattern froze it); list_copy,
        `var vN = subj.copy()`, `vN.append(e)`, then the use."""
        var refs = List[Int]()
        for i in range(len(binds)):
            var bk = self.pats[binds[i]].kind
            if bk == PK_BIND or bk == PK_REF:
                refs.append(n + i)
        var out = List[Int]()
        if len(refs) == 0 or self.in_const_if(ctx):
            return out^
        # (span_inval: subj passed for a mutable or inferred Span
        # parameter, then the use)
        if (
            subj_mut
            and self.tkind[ctx.types[subj]] == LIST
            and self.wants(MU_SPAN_INVAL)
            and len(self.span_force_fns(ctx, subj * 64)) > 0
            and self.chance(data, MU_SPAN_INVAL)
        ):
            var cs = self.span_force_call(data, ctx, subj * 64, False)
            if cs >= 0:
                out.append(cs)
                if self.span_forced >= 0:
                    self.mutated = True
                    ctx.new_statement()
                    var w = refs[pick(data, len(refs))]
                    var use = self.mark(self.place_expr(ctx, w, -1))
                    out.append(
                        self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                    )
                return out^
        var mutant = (
            subj_mut
            and self.wants(MU_LIST_INVAL)
            and self.chance(data, MU_LIST_INVAL)
        )
        var near = not mutant and self.near_chance(data, NR_LIST_COPY)
        if not mutant and not near:
            return out^
        if mutant:
            self.mutated = True
        ctx.new_statement()
        var lty = ctx.types[subj]
        var target = self.place_expr(ctx, subj, -1)
        if near:
            var name = String("v", ctx.counter)
            ctx.counter += 1
            var src = self.place_expr(ctx, subj, -1)
            var ctext = String(self.exprs[src].text, ".copy()")
            var c = self.add(E_COPY, 0, lty, [src], [], ctext^)
            out.append(
                self.add_stmt(Stmt(S_VAR, -1, c, -1, 0, [], [], name.copy()))
            )
            ctx.push(name, lty, V_OWNED)
            target = self.place_expr(ctx, len(ctx.names) - 1, -1)
            ctx.new_statement()
        ctx.excl[subj] = True
        var x = self.gen_typed(data, ctx, self.list_elem(lty), 1, P_OWNED)
        var text = String(
            self.exprs[target].text, ".append(", self.exprs[x].text, ")"
        )
        var ap = self.add(E_APPEND, 0, self.int_ty, [target, x], [], text^)
        if near:
            ap = self.mark_near(ap)
        var st = self.add_stmt(Stmt(S_EXPR, -1, ap, -1, 1, [], [], ""))
        out.append(st)
        ctx.new_statement()
        var w = refs[pick(data, len(refs))]
        var use = self.place_expr(ctx, w, -1)
        var ust = self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
        out.append(ust)
        if mutant:
            self.marked_stmts += [st, ust]
        return out^

    def match_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`match <subject>:` with one to three cases, perhaps guarded, and
        perhaps a last `case _:`. The subject is a variable, a temporary
        struct, or an Int (whose cases are literals, `l1 | l2`, `== e`, or
        a name with a guard)."""
        var vars = self.subject_vars(ctx)
        var structs = List[Int]()
        for t in ctx.pool:
            if self.pattern_ok(t):
                structs.append(t)
        var form = data.draw(integers(0, 3))
        if form == 0 and len(vars) == 0:
            form = 1
        if form == 1 and len(structs) == 0:
            form = 2
        # (a live Optional place, a variable or a field of one, is the
        # subject a quarter of the time, half for the Optional kinds)
        var live_opts = self.opt_places(ctx)
        var opt_var = -1
        if self.force_opt >= 0:
            opt_var = self.force_opt
            self.force_opt = -1
            form = 3
        elif len(live_opts) > 0 and data.draw(integers(0, 3)) < (
            2 if self.opt_kind() else 1
        ):
            opt_var = live_opts[pick(data, len(live_opts))]
            form = 3
        var oty = self.opt_type(data, ctx) if form == 3 else -1
        if opt_var >= 0:
            oty = self.opt_payload(self.opt_place_ty(ctx, opt_var))
        elif form == 3:
            # (half the time, all for the Optional kinds, the payload of
            # one of the program's Optional types)
            var pts = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == OPT:
                    pts.append(self.opt_payload(t))
            if len(pts) > 0 and (self.opt_kind() or data.draw(booleans())):
                oty = pts[pick(data, len(pts))]
        if form == 3 and oty < 0:
            form = 2
        # (a temporary of the program's own `__union` or `__enum` types,
        # or a place of one)
        var si = self.draw_sum(data)
        var sp = self.draw_sum_place(data, ctx)
        if opt_var >= 0:
            si = -1
            sp = -1
        if sp >= 0:
            si = self.tid[self.sum_place_ty(ctx, sp)]
        if si >= 0:
            form = 4
        # (a list, a variable or a temporary, a quarter of the time, half
        # for the list kinds)
        var lty = -1
        var lts = List[Int]()
        for t in ctx.pool:
            if self.tkind[t] == LIST:
                lts.append(t)
        if (
            form != 4
            and opt_var < 0
            and len(lts) > 0
            and data.draw(integers(0, 3)) < (2 if self.list_kind() else 1)
        ):
            form = 5
            lty = lts[pick(data, len(lts))]
        var subj_mut = False
        var cands = List[Int]()  # (its cases no case has covered yet)
        if si >= 0:
            for c in range(len(self.sums[si])):
                cands.append(c)
        var subj = -1
        var e = -1
        var ty = self.int_ty
        var name = String()
        var pe = -1  # (a union place's expression, for `ref` names)
        var alias = -1
        # (a list place, its variable, and its expression for `ref` names)
        var lq = -1
        var lv = -1
        var lpe = -1
        # (an Optional's: whether `.Some(<irrefutable>)` and `.None` were
        # cases)
        var some_all = False
        var none_seen = False
        # (an Optional place's variable and field, or -1)
        var opv = -1
        var opf = -1
        if form == 3:
            ty = oty
            # (half the time, all for the Optional kinds, if there's one: a
            # variable of an Optional type over oty, frozen while the
            # pattern's names are in scope (modular/modular#7840), or
            # another Optional value of that type, a call's say)
            var otys = List[Int]()
            for t in ctx.pool:
                if self.tkind[t] == OPT and self.opt_payload(t) == oty:
                    otys.append(t)
            var ovs = self.opt_places(ctx, oty)
            if opt_var < 0 and (
                len(otys) > 0 and (self.opt_kind() or data.draw(booleans()))
            ):
                if len(ovs) > 0 and data.draw(integers(0, 2)) > 0:
                    opt_var = ovs[pick(data, len(ovs))]
                else:
                    e = self.rvalue_subject(
                        data, ctx, otys[pick(data, len(otys))]
                    )
            elif opt_var < 0:
                e = self.opt_subject(data, ctx, oty)
            if opt_var >= 0:
                # (a place: a variable is the subject itself, a field its
                # expression)
                opv = opt_var // 64
                opf = opt_var % 64 - 1
                ctx.touched[opv] = True
                alias = opv
                if opf < 0:
                    subj = opv
                    name = ctx.names[subj].copy()
                else:
                    e = self.place_expr(ctx, opv, opf)
        elif form == 0:
            subj = self.pattern_var(data, ctx, vars)
            ctx.touched[subj] = True
            ty = ctx.types[subj]
            name = ctx.names[subj].copy()
        elif form == 1:
            ty = structs[pick(data, len(structs))]
            e = self.rvalue_subject(data, ctx, ty)
        elif form == 5:
            # (a list place, a variable or a field of one: frozen while
            # the pattern's names are in scope, or while its case knows the
            # list's length, Ctx.lens; its `ref` names write through, see
            # ref_payload_ok)
            ty = lty
            var lps = self.list_places(ctx, lty)
            if len(lps) > 0 and (
                self.list_kind() or data.draw(integers(0, 2)) > 0
            ):
                lq = lps[pick(data, len(lps))]
                # (a field or an element, half the time there's one)
                var fqs = List[Int]()
                for q in lps:
                    if qf(q) >= 0 or qk(q) >= 0:
                        fqs.append(q)
                if len(fqs) > 0 and data.draw(booleans()):
                    lq = fqs[pick(data, len(fqs))]
                lv = qv(lq)
                var lf = qf(lq)
                var elem = qk(lq) >= 0
                var span = self.tkind[ctx.types[lv]] == SPAN
                ctx.touched[lv] = True
                alias = lv
                # (into an element `l[k]`, `ref` names when l's elements
                # can be assigned: l is frozen already)
                if elem or span:
                    subj_mut = self.lplace_wr(ctx, lq)
                    if subj_mut:
                        lpe = self.lplace_expr(ctx, lq)
                else:
                    subj_mut = ctx.kinds[lv] != V_READ and not has(
                        ctx.isa_ro, lv
                    )
                    if self.ref_payload_ok(ctx, lv):
                        lpe = self.place_expr(ctx, lv, lf)
                if lf < 0 and not elem:
                    subj = lv
                    name = ctx.names[subj].copy()
                else:
                    e = self.lplace_expr(ctx, lq)
            else:
                e = self.rvalue_subject(data, ctx, lty)
        elif form == 4:
            ty = self.intern(SUM, si, -1)
            if sp >= 0:
                var v = sp // 64
                var f = sp % 64 - 1
                ctx.touched[v] = True
                pe = self.place_expr(ctx, v, f)
                alias = v
                if f < 0:
                    subj = v
                    name = ctx.names[v].copy()
                else:
                    e = pe
            else:
                e = self.sum_subject(data, ctx, si)
        else:
            e = self.rvalue_subject(data, ctx, self.int_ty)
        # (a constant subject: Mojo folds the match, see const_clauses)
        var folded = Int(e >= 0 and self.is_const(e))
        ctx.const_if += folded
        var cases = List[Int]()
        var n = len(ctx.names)
        var n_cases = data.draw(integers(1, 3))
        var covered = False  # (no unreachable cases: see dead_else)
        var prior = List[Int]()  # (the unguarded cases' patterns so far)
        var used = List[Int]()  # (the literals of an Int's cases)
        for i in range(n_cases + 1):
            var last = i == n_cases
            # (a `match` on a list always ends with `case _`: Mojo never
            # takes its cases for exhaustive)
            if covered or (last and form != 5 and data.draw(booleans())):
                break
            ctx.new_statement()
            ctx.depth += 1
            var binds = List[Int]()
            var n_frozen = len(ctx.frozen)
            var n_isa = len(ctx.isa_ro)
            var ro = ctx.ref_ro.copy()
            var p: Int
            var some_known = False
            var lens_known = -1
            if last:
                p = self.add_pat(
                    PatNode(PK_WILD, ty, -1, -1, False, "", [], [])
                )
            elif form == 2:
                p = self.sub_pattern(data, ctx, ty, -1, False, 0, True, binds)
                p = self.maybe_as(data, ctx, p, ty, -1, binds)
                var core = p
                if self.pats[p].kind == PK_AS:
                    core = self.pats[p].kids[0]
                self.fresh_literals(data, core, used)
            elif form == 4:
                p = self.sum_pattern(
                    data,
                    ctx,
                    si,
                    cands,
                    binds,
                    place=sp >= 0,
                    place_e=pe if sp >= 0
                    and self.ref_payload_ok(ctx, sp // 64) else -1,
                    place_mut=sp >= 0 and ctx.kinds[sp // 64] != V_READ,
                )
                for k in self.pats[p].kids.copy():
                    self.fresh_literals(data, k, used)
                if sp >= 0 and len(binds) > 0:
                    self.freeze(ctx, sp // 64)
            elif form == 5:
                p = self.list_pattern(
                    data,
                    ctx,
                    lty,
                    binds,
                    lpe,
                    lpe >= 0 and subj_mut,
                )
                var nfix = len(self.pats[p].kids)
                if lv >= 0 and (len(binds) > 0 or nfix > 0):
                    self.freeze(ctx, lv)
                    if nfix > 0 and self.index_ok():
                        lens_known = (lq * 8 + nfix) * 2 + Int(
                            subj_mut and len(binds) == 0
                        )
            elif form == 3:
                # (`.None` once, and only it after `.Some(<irrefutable>)`:
                # no unreachable cases; nor a literal twice, #7828)
                var none = not none_seen and (
                    some_all or data.draw(integers(0, 2)) == 0
                )
                # (a `var` payload in a case of a `match` on a temporary
                # makes an earlier case's test "use of uninitialized value
                # '(pattern child)'", as for tuples in modular/modular#7767:
                # none, unless DECL_FUZZ_NO_ENUM_VAR_WORKAROUND=1)
                p = self.opt_pattern(
                    data,
                    ctx,
                    ty,
                    binds,
                    none,
                    getenv("DECL_FUZZ_NO_ENUM_VAR_WORKAROUND") != "",
                    place_e=self.place_expr(ctx, opv, opf) if opv >= 0
                    and self.ref_payload_ok(ctx, opv) else -1,
                    place_mut=opv >= 0 and ctx.kinds[opv] != V_READ,
                )
                if self.pats[p].kind == PK_SOME:
                    self.fresh_literals(data, self.pats[p].kids[0], used)
                if opv >= 0 and len(binds) > 0:
                    self.freeze(ctx, opv)
                    # (frozen, a `.Some` case's subject holds a value
                    # throughout its body)
                    some_known = self.pats[p].kind == PK_SOME
            else:
                self.opt_bind_subj = subj if form == 0 else -1
                self.opt_bound = False
                p = self.subject_pattern(data, ctx, ty, form == 0, binds)
                self.opt_bind_subj = -1
                p = self.maybe_as(data, ctx, p, ty, subj, binds)
            # (names into subj's Optional fields: subj frozen meanwhile)
            var opt_freeze = form == 0 and self.opt_bound
            self.opt_bound = False
            self.clauses.append(Clause(CL_CASE, 0, p, -1, -1, [], ""))
            var set: List[Int] = [len(self.clauses) - 1]
            self.push_binds(
                ctx, binds, subj, ctx.depth, alias=subj if opt_freeze else alias
            )
            if opt_freeze:
                self.freeze(ctx, subj)
            if not last and data.draw(integers(0, 2)) == 0:
                ctx.no_move += 1  # (a guard runs only if the pattern matched)
                set.append(self.bool_clause(data, ctx))
                ctx.no_move -= 1
            covered = len(set) == 1 and self.irrefutable(p)
            if form == 3 and len(set) == 1 and not last:
                ref node = self.pats[p]
                if node.kind == PK_NONE:
                    none_seen = True
                elif self.irrefutable(node.kids[0]):
                    some_all = True
                covered = covered or (some_all and none_seen)
            if form == 4 and len(set) == 1 and not last:
                for c in self.covers(p):
                    for j in range(len(cands)):
                        if cands[j] == c:
                            _ = cands.pop(j)
                            break
                covered = covered or len(cands) == 0
            # (a case an earlier unguarded one covers is dead to Mojo,
            # "unreachable code after match case that always completes":
            # its body is drawn like a constant `if`'s dead branch, without
            # raise points, or a handler only they reach would be
            # unreachable, #7812; unless DECL_FUZZ_NO_COVERED_CASE_WORKAROUND=1)
            var dead = False
            if getenv("DECL_FUZZ_NO_COVERED_CASE_WORKAROUND") == "":
                for q in prior:
                    if self.pat_covers(q, p):
                        dead = True
            var unguarded = len(set) == 1
            self.csets.append(set^)
            var cs = len(self.csets) - 1
            # (a constant guard counts as none: Mojo folds `if (7 - 9) < 1`;
            # a constant false one makes the later cases dead needlessly)
            if unguarded or self.const_clauses(cs):
                prior.append(p)
            # (a constant guard, or covered)
            var cfold = Int(self.const_clauses(cs) or dead)
            ctx.const_if += cfold
            var body = self.ref_writes(data, ctx, n)
            if (
                form == 5
                and subj >= 0
                and not last
                and self.tkind[ctx.types[subj]] == LIST
            ):
                body += self.list_case_extra(
                    data, ctx, subj, subj_mut, n, binds
                )
            if some_known:
                ctx.some.append(opt_var)
            if lens_known >= 0:
                ctx.lens.append(lens_known)
            body += self.gen_block(data, ctx, 2)
            if lens_known >= 0:
                _ = ctx.lens.pop()
            if some_known:
                _ = ctx.some.pop()
            ctx.const_if -= cfold
            ctx.drop_refs(ctx.depth, n)
            ctx.truncate(n)
            self.thaw(ctx, n_frozen, n_isa, ro)
            ctx.depth -= 1
            cases.append(
                self.add_stmt(Stmt(S_CASE, -1, -1, -1, cs, body^, [], ""))
            )
        ctx.const_if -= folded
        return self.add_stmt(Stmt(S_MATCH, subj, e, -1, 0, cases^, [], name^))

    def can_try(self, ctx: Ctx) -> Bool:
        """Whether a `try` here could call a raising function."""
        if ctx.depth >= MAX_DEPTH:
            return False
        for f in range(len(self.fns)):
            if self.fns[f].raise_ty != -1 and self.fns[f].rank < ctx.rank:
                return True
        for m in range(len(self.methods)):
            if (
                self.methods[m].raise_ty != -1
                and self.methods[m].rank < ctx.rank
            ):
                return True
        return False

    def try_statement(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> Int:
        """`try:` with handlers for the error types its body raises: typed
        ones (`except Xk __as eN:`, whose bodies can read `eN.code`, or
        `except EmptyOptionalError[T] __as eN:` for an `o[]`) in a
        random order, then perhaps `except:` for the rest (always for
        Error). Variables from outside are read-only in the body and the
        handlers (`freeze_base`). An unhandled mutant leaves out a typed
        handler; an unreachable near miss adds one that can't run."""
        var n = len(ctx.names)
        var kinds = ctx.kinds.copy()
        var freeze = ctx.freeze_base
        for v in range(n):
            ctx.kinds[v] = V_READ
        ctx.freeze_base = n
        var outer_raised = ctx.raised.copy()
        ctx.raised = []
        ctx.catching += 1
        ctx.depth += 1
        var body = self.opt_raise_stmt(data, ctx)
        body += self.gen_block(data, ctx, 3, False)
        ctx.depth -= 1
        ctx.catching -= 1
        var raised = ctx.raised.copy()
        ctx.raised = outer_raised^
        ctx.truncate(n)
        if len(raised) == 0:
            # (nothing to catch: every handler would be unreachable, and
            # one can't use variables, modular/modular#7812) the statements
            # as a group
            for v in range(n):
                ctx.kinds[v] = kinds[v]
            ctx.freeze_base = freeze
            # (target 1: its locals go out of scope after it)
            return self.add_stmt(Stmt(S_USE, 1, -1, -1, 0, body^, [], ""))
        # which handlers, in which order
        var typed = List[Int]()
        var has_error = False
        for r in raised:
            if r == -2:
                has_error = True
            else:
                typed.insert(pick(data, len(typed) + 1), r)
        var bare = has_error or data.draw(integers(0, 2)) == 0
        if bare and not has_error:
            # (the bare handler catches the ones left out: at least one, or
            # it would be unreachable)
            typed.resize(pick(data, len(typed)), 0)
        var mark = 0
        if (
            not bare
            and len(typed) >= 2
            and self.wants(MU_UNHANDLED)
            and not self.in_const_if(ctx)
            and self.chance(data, MU_UNHANDLED)
        ):
            _ = typed.pop(pick(data, len(typed)))
            mark = 1
            self.mutated = True
        var hts = typed.copy()
        if bare:
            hts.append(-1)
        var unreachable = -1  # (its index in hts)
        if self.wants_near(NR_UNREACHABLE) and self.near_chance(
            data, NR_UNREACHABLE
        ):
            # a type caught before, one not raised, or anything after
            # `except:`
            var t = pick(data, self.n_err)
            if bare:
                hts.append(t)
            elif len(typed) > 0 and data.draw(booleans()):
                hts.append(typed[pick(data, len(typed))])
            else:
                var unraised = List[Int]()
                for k in range(self.n_err):
                    if not has(raised, k):
                        unraised.append(k)
                if len(unraised) == 0:
                    unraised = typed.copy()
                hts.append(unraised[pick(data, len(unraised))])
            unreachable = len(hts) - 1
            self.near_made = True
        var handlers = List[Int]()
        for i in range(len(hts)):
            var t = hts[i]
            var name = String("e", ctx.counter)
            ctx.counter += 1
            ctx.depth += 1
            # (an unreachable handler that uses its binding, or a local
            # variable, is rejected with "use of uninitialized value",
            # modular/modular#7812: its body is `pass`)
            var dead = (
                i == unreachable
                and getenv("DECL_FUZZ_NO_UNREACHABLE_WORKAROUND") == ""
            )
            # (half the bare ones bind the error, `except eN:`: as the
            # type left, if only one is, else as an Error)
            # (t == -1: an EmptyOptionalError's eoe_code is negative too)
            var bound = t == -1 and not dead and data.draw(booleans())
            var bt = t
            if bound:
                var left = List[Int]()
                for r in raised:
                    var caught = False
                    for j in range(i):
                        caught = caught or hts[j] == r
                    if not caught:
                        left.append(r)
                bt = left[0] if len(left) == 1 else -2
            if (t != -1 and not dead) or bound:
                ctx.push(name.copy(), self.intern(ERR, bt, -1), V_READ)
            var hb = List[Int]()
            if not dead:
                hb = self.gen_block(data, ctx, 2, False)
                if t != -1 or bound:
                    hb += self.reraise(data, ctx, n, bt, name, hb)
            ctx.depth -= 1
            ctx.truncate(n)
            handlers.append(
                self.add_stmt(
                    Stmt(
                        S_HANDLER,
                        t,
                        -1,
                        Int(bound),
                        Int(i == unreachable),
                        hb^,
                        [],
                        name^,
                    )
                )
            )
        # (with an unreachable handler, the `finally` can't use variables
        # either, modular/modular#7812: none)
        var no_finally = (
            unreachable >= 0
            and getenv("DECL_FUZZ_NO_UNREACHABLE_WORKAROUND") == ""
        )
        handlers += self.try_clauses(data, ctx, n, kinds, body, no_finally)
        for v in range(n):
            ctx.kinds[v] = kinds[v]
        ctx.freeze_base = freeze
        return self.add_stmt(
            Stmt(S_TRY, -1, -1, -1, mark, body^, handlers^, String())
        )

    def opt_raise_stmt(
        mut self, mut data: ConjectureData, mut ctx: Ctx
    ) raises -> List[Int]:
        """At the start of a `try` body, half the time (always for the
        Optional kinds) `var vN = o[]` of an Optional place of a Copyable
        payload (`.copy()` unless it's ImplicitlyCopyable), which raises
        `EmptyOptionalError[T]` when o is empty (unless
        DECL_FUZZ_NO_OPT_RAISE=1), or nothing. (`o[]` elsewhere, as an
        expression, is mostly in code that doesn't run.)"""
        if (
            getenv("DECL_FUZZ_NO_OPT_RAISE") != ""
            or getenv("DECL_FUZZ_NO_OPT_SUBSCRIPT") != ""
        ):
            return []
        if not (self.opt_kind() or data.draw(booleans())):
            return []
        var qs = List[Int]()
        for q in self.opt_places(ctx):
            var t = self.opt_payload(self.opt_place_ty(ctx, q))
            if self.cap_of(t, ctx.bounds) >= CAP_C and self.raise_ok(
                ctx, eoe_code(t)
            ):
                qs.append(q)
        if len(qs) == 0:
            return []
        ctx.new_statement()
        var q = qs[pick(data, len(qs))]
        var v = q // 64
        ctx.touched[v] = True
        var pt = self.opt_payload(self.opt_place_ty(ctx, q))
        var oe = self.spell(data, ctx, v, q % 64 - 1)
        var text = String(self.exprs[oe].text, "[]")
        if self.cap_of(pt, ctx.bounds) == CAP_C:
            text += ".copy()"
        var e = self.add(E_OGET, 5, pt, [oe], [], text^)
        var code = eoe_code(pt)
        if not has(ctx.raised, code):
            ctx.raised.append(code)
        var name = String("v", ctx.counter)
        ctx.counter += 1
        ctx.push(name.copy(), pt, V_OWNED)
        return [self.add_stmt(Stmt(S_VAR, -1, e, -1, 0, [], [], name^))]

    def reraise(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        slot: Int,
        t: Int,
        name: String,
        hb: List[Int],
    ) raises -> List[Int]:
        """For a third of the handlers binding the error (in slot; of type
        Xt, Error for t = -2, or an EmptyOptionalError's for an eoe_code),
        `raise eN^` at the end, where the error goes; for MU_RAISE_TYPE, in
        a function raising another type. Not after an exit."""
        if len(hb) > 0:
            var last = self.stmts[hb[len(hb) - 1]].kind
            if last == S_RETURN or last == S_BREAK or last == S_CONTINUE:
                return []
        var r = t
        var bad = False
        if not self.raise_ok(ctx, r):
            if not (
                ctx.catching == 0
                and ctx.raise_ty >= 0
                and self.wants(MU_RAISE_TYPE)
                and self.raise_ctx_here(ctx)
                and ctx.in_finally == 0
                and self.chance(data, MU_RAISE_TYPE)
            ):
                return []
            bad = True
            self.mutated = True
        elif data.draw(integers(0, 2)) != 0:
            return []
        elif ctx.catching > 0 and not has(ctx.raised, r):
            ctx.raised.append(r)
        return [
            self.add_stmt(
                Stmt(S_RAISE, slot, -1, Int(bad), r, [], [], name.copy())
            )
        ]

    def try_kind(self) -> Bool:
        """Whether the kind drawn needs `else` and `finally` clauses."""
        return (
            self.mutant == MU_TRY_SCOPE
            or self.mutant == MU_TRY_MOVE
            or self.near == NR_TRY_MOVE
        )

    def try_clauses(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        n: Int,
        kinds: List[Int],
        body: List[Int],
        no_finally: Bool,
    ) raises -> List[Int]:
        """A `try`'s `else` and `finally` clauses, each for a quarter (half
        for the try kinds; no `finally` with no_finally), with the outer
        variables read-only (`kinds` holds what they were). A try_move mutant's `else` moves an owned
        one, which its `finally` uses (a near miss's reinitializes it
        first); a try_scope mutant's `finally` uses a variable the body
        declared."""
        var odds = 1 if self.try_kind() else 3
        var out = List[Int]()
        # (a reference to a value in a `finally` nested in another's is
        # "use of uninitialized value", when both bodies can raise: no
        # `finally` there)
        var nested = (
            ctx.in_finally > 0
            and getenv("DECL_FUZZ_NO_NESTED_FINALLY_WORKAROUND") == ""
        )
        # (in a `deinit self` method, a `return` in the body leaves self
        # uninitialized in the `finally`: none there)
        var deinit = (
            self.deinit_body
            and getenv("DECL_FUZZ_NO_DEINIT_FINALLY_WORKAROUND") == ""
        )
        var can_finally = not nested and not no_finally and not deinit
        var moved = -1
        var moving = (
            (self.wants(MU_TRY_MOVE) or self.wants_near(NR_TRY_MOVE))
            and self.raise_ctx_here(ctx)
            and can_finally
        )
        if data.draw(integers(0, odds)) == 0 or moving:
            var eb = List[Int]()
            if moving:
                var cands = List[Int]()
                for v in range(n):
                    if (
                        kinds[v] == V_OWNED
                        and ctx.live[v]
                        and not self.trivial(ctx.types[v])
                        and not self.is_deinit_self(v)
                        and not self.tuple_bound(ctx, v)
                    ):
                        cands.append(v)
                var mutant = self.mutant == MU_TRY_MOVE
                if len(cands) > 0 and (
                    self.chance(data, MU_TRY_MOVE) if mutant else (
                        self.near_chance(data, NR_TRY_MOVE)
                    )
                ):
                    moved = cands[pick(data, len(cands))]
                    eb.append(self.move_stmt(ctx, moved))
                    if mutant:
                        self.mutated = True
                    else:
                        # (with a value that can't raise: an error between
                        # the move and the assignment would reach the
                        # `finally` with the variable moved)
                        var exit_catch = ctx.exit_catch
                        ctx.exit_catch = ctx.catching
                        ctx.no_exit += 1
                        eb.append(self.gen_reinit(data, ctx, moved))
                        ctx.no_exit -= 1
                        ctx.exit_catch = exit_catch
                        self.near_made = True
            ctx.depth += 1
            eb += self.gen_block(data, ctx, 2, False)
            ctx.depth -= 1
            ctx.truncate(n)
            out.append(
                self.add_stmt(Stmt(S_HANDLER, H_ELSE, -1, -1, 0, eb^, [], ""))
            )
        var scoped = List[String]()  # (the body's own variables)
        if (
            self.wants(MU_TRY_SCOPE)
            and self.raise_ctx_here(ctx)
            and can_finally
        ):
            for st in body:
                if self.stmts[st].kind == S_VAR:
                    scoped.append(String(self.stmts[st].name.split(":")[0]))
        if can_finally and (
            data.draw(integers(0, odds)) == 0 or moved >= 0 or len(scoped) > 0
        ):
            var fb = List[Int]()
            var use = -1
            if moved >= 0:
                use = self.add(
                    E_VAR, moved, ctx.types[moved], [], [], ctx.names[moved]
                )
                use = self.mark(use) if self.mutant == MU_TRY_MOVE else (
                    self.mark_near(use)
                )
            elif len(scoped) > 0 and self.chance(data, MU_TRY_SCOPE):
                var name = scoped[pick(data, len(scoped))]
                use = self.mark(self.add(E_VAR, -1, self.int_ty, [], [], name))
                self.mutated = True
            if use >= 0:
                fb.append(
                    self.add_stmt(Stmt(S_USE, -1, use, -1, 0, [], [], ""))
                )
            ctx.depth += 1
            ctx.in_finally += 1
            # (one error type may leave it, one its context lets out: with
            # a raising handler, Mojo unifies the types leaving a `try`
            # with a `finally`, and two make an Error)
            var fin_type = ctx.fin_type
            var fin_catch = ctx.fin_catch
            if getenv("DECL_FUZZ_NO_FINALLY_UNIFY_WORKAROUND") == "":
                var ok = List[Int]()
                for r in range(-2, self.n_err):
                    if r != -1 and self.raise_ok(ctx, r):
                        ok.append(r)
                ctx.fin_type = ok[pick(data, len(ok))] if len(ok) > 0 else -1
                ctx.fin_catch = ctx.catching
            fb += self.gen_block(data, ctx, 2, False)
            ctx.fin_type = fin_type
            ctx.fin_catch = fin_catch
            ctx.in_finally -= 1
            ctx.depth -= 1
            ctx.truncate(n)
            out.append(
                self.add_stmt(
                    Stmt(S_HANDLER, H_FINALLY, -1, -1, 0, fb^, [], "")
                )
            )
        return out^

    def gated_call(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        ty: Int,
        size: Int,
        pos: Int,
    ) raises -> Int:
        """For MU_WHERE, a call of a gated method on a receiver whose
        condition fails; for NR_WHERE, on one whose condition holds; or -1.
        Of implementations drawn so far, without `mut` arguments."""
        # (not in a dead branch, which Mojo drops before checking
        # constraints, as for moved values)
        var bad = self.wants(MU_WHERE)
        if bad and (self.in_branch(ctx) or self.in_const_if(ctx)):
            return -1
        var recv = List[Int]()
        var ids = List[Int]()
        for r in ctx.pool:
            if self.tkind[r] != STRUCT:
                continue
            var st = self.tid[r]
            if self.structs[st].cond < 0 or not self.structs[st].cond_where:
                continue
            var holds = self.cond_holds(st, self.targ[r], ctx.bounds)
            if holds == bad:
                continue
            for m in self.structs[st].impl_methods.copy():
                if (
                    self.is_gated(st, m)
                    and not self.methods[m].is_static
                    and not self.has_mut(m)
                    and self.methods[m].rank < ctx.rank
                    and self.raise_ok(ctx, self.method_raise(m, r))
                    and self.method_fit(m, r, ty, ctx) > -2
                ):
                    recv.append(r)
                    ids.append(m)
        if len(recv) == 0:
            return -1
        if bad:
            if not self.chance(data, MU_WHERE):
                return -1
            self.mutated = True
        elif not self.near_chance(data, NR_WHERE):
            return -1
        var i = pick(data, len(recv))
        var c = Cands(
            [], [], [], [], [], [], [recv[i]], [ids[i]], [], [], [], [], []
        )
        var e = self.apply_rule(data, ctx, R_METHOD, ty, size, pos, c)
        return self.mark(e) if bad else self.mark_near(e)

    def apply_rule(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        rule: Int,
        ty: Int,
        size: Int,
        pos: Int,
        c: Cands,
        discard: Bool = False,
    ) raises -> Int:
        var kind = self.tkind[ty]
        var cap = self.cap_of(ty, ctx.bounds)
        var sub = size - 1 if size > 0 else 0
        var half = size // 2

        if rule == R_ATOM:
            var n = len(c.atom_vars)
            var i = pick(data, n + 1 if kind == INT else n)
            if kind == INT and i == n:
                var l = data.draw(integers(0, len(self.literals) - 1))
                return self.add(
                    E_LIT,
                    self.literal_values[l],
                    ty,
                    [],
                    [],
                    self.literals[l],
                )
            var v = c.atom_vars[i]
            var mode = c.atom_modes[i]
            if (
                not discard
                and not self.in_branch(ctx)
                and (mode == A_COPY or (mode == A_MOVE and cap < CAP_IC))
                and self.chance(data, MU_IMPLICIT_COPY)
            ):
                ctx.touched[v] = True
                return self.mark(self.spell(data, ctx, v, c.atom_fields[i]))
            if mode == A_MOVE:
                ctx.live[v] = False
                ctx.move_depth[v] = ctx.depth
                ctx.touched[v] = True
                return self.add(
                    E_MOVE, v, ty, [], [], String(ctx.names[v], "^")
                )
            ctx.touched[v] = True
            var place = self.spell(data, ctx, v, c.atom_fields[i])
            place = self.union_wrap(
                data, ctx, place, v, c.atom_fields[i], False
            )
            if mode == A_COPY:
                var text = String(self.exprs[place].text, ".copy()")
                return self.add(E_COPY, 0, ty, [place], [], text^)
            return place

        if rule == R_LIST:  # `List[E]([e, ...])`, `List[E]()`
            var et = self.list_elem(ty)
            var kids = List[Int]()
            var parts = List[String]()
            for _ in range(data.draw(integers(0, 3))):
                var x = self.gen_typed(data, ctx, et, max(size - 1, 0), P_OWNED)
                kids.append(x)
                parts.append(self.exprs[x].text)
            var text = String(self.cty(ty, ctx), "()")
            if len(kids) > 0:
                text = String(self.cty(ty, ctx), "([", ", ".join(parts), "])")
            return self.add(E_LIST, 0, ty, kids^, [], text^)

        if rule == R_OPT:  # `Optional[T](e)`, `Optional[T](None)`
            var pt = self.opt_payload(ty)
            var t = self.cty(pt, ctx)
            if data.draw(integers(0, 3)) == 0:
                return self.add(
                    E_OPT, 0, ty, [], [], String("Optional[", t, "](None)")
                )
            var x = self.gen_typed(data, ctx, pt, max(size - 1, 0), P_OWNED)
            var text = String("Optional[", t, "](", self.exprs[x].text, ")")
            return self.add(E_OPT, 1, ty, [x], [], text^)

        if rule == R_ORELSE:  # `o.or_else(d)`, o consumed
            var os = List[Int]()
            for o in ctx.pool:
                if self.tkind[o] == OPT and self.opt_payload(o) == ty:
                    os.append(o)
            var o = os[pick(data, len(os))]
            var half = max(size // 2, 0)
            var r = self.gen_typed(data, ctx, o, half, P_OWNED)
            var d = self.gen_typed(data, ctx, ty, half, P_OWNED)
            var text = String(
                self.exprs[r].text, ".or_else(", self.exprs[d].text, ")"
            )
            return self.add(E_ORELSE, 0, ty, [r, d], [], text^)

        if rule == R_OGET:  # `(o.value() if o else d)`, `o.take()`
            # (`o.value()` where o is known to hold a value)
            if self.has_known(ctx, ty) and (size == 0 or data.draw(booleans())):
                var k = self.value_known(data, ctx, ty, pos, discard)
                if k >= 0:
                    return k
            var ts = self.opt_vars(ctx, ty, True)
            var movable = cap < CAP_C
            var take = len(ts) > 0 and (movable or data.draw(booleans()))
            var vs = ts^ if take else self.opt_vars(ctx, ty, False)
            if len(vs) == 0:
                raise Error("STUCK")
            var q = vs[pick(data, len(vs))]
            var bad = False
            # (an opt_take mutant: a read parameter's)
            if self.wants(MU_OPT_TAKE) and self.opt_mutant_ok(ctx):
                var ro = List[Int]()
                for u in self.opt_vars(ctx, ty, False):
                    var uv = u // 64
                    if (
                        ctx.kinds[uv] == V_READ
                        and ctx.fixed[uv]
                        and not has(ctx.isa_ro, uv)
                    ):
                        ro.append(u)
                if len(ro) > 0 and self.chance(data, MU_OPT_TAKE):
                    q = ro[pick(data, len(ro))]
                    take = True
                    bad = True
                    self.mutated = True
            var v = q // 64
            var f = q % 64 - 1
            ctx.touched[v] = True
            # (take writes: by name, not through a read-only binding)
            var oe = self.place_expr(ctx, v, f) if take else self.spell(
                data, ctx, v, f
            )
            if take:
                ctx.excl[v] = True
            # a third of the reads (two thirds for the Optional kinds) of
            # a Copyable payload are `o[]` where its EmptyOptionalError can
            # go, raising on an empty Optional (E_OGET a = 5), unless
            # DECL_FUZZ_NO_OPT_RAISE=1; for a raise_ctx mutant, where it
            # can't. (Not `o[].copy()` while a `.Some(ref bN)` name into o
            # is in scope: some-ref-copy, as in `value_known`.)
            if (
                not take
                and not bad
                and not movable
                and not (
                    cap == CAP_C
                    and self.has_ref_name(ctx, v)
                    and getenv("DECL_FUZZ_NO_SOME_REF_COPY_WORKAROUND") == ""
                )
                and getenv("DECL_FUZZ_NO_OPT_RAISE") == ""
                and getenv("DECL_FUZZ_NO_OPT_SUBSCRIPT") == ""
            ):
                var code = eoe_code(ty)
                var sub = False
                if self.raise_ok(ctx, code) and data.draw(integers(0, 2)) < (
                    2 if self.opt_kind() else 1
                ):
                    sub = True
                    if ctx.catching > 0 and not has(ctx.raised, code):
                        ctx.raised.append(code)
                elif (
                    self.wants(MU_RAISE_CTX)
                    and self.raise_ctx_here(ctx)
                    and not self.raise_ok(ctx, code)
                    and self.chance(data, MU_RAISE_CTX)
                ):
                    sub = True
                    bad = True
                    self.mutated = True
                if sub:
                    # (the reference into the payload lives to the end of
                    # the expression, and a later `v.fN_mut()` would be
                    # "use of invalidated interior reference": v is
                    # exclusive for the rest of the statement, as for a
                    # `take()`; within an `if o:` v is read-only instead;
                    # nor through a holder of a name into it, Ctx.interior)
                    ctx.excl[v] = True
                    if not has(ctx.interior, v):
                        ctx.interior.append(v)
                    var stext = String(self.exprs[oe].text, "[]")
                    if cap == CAP_C:
                        stext += ".copy()"
                    var e = self.add(E_OGET, 5, ty, [oe], [], stext^)
                    return self.mark(e) if bad else e
            var get = String(".take()") if take else String(".value()")
            if not take and movable:
                # (no copy of a payload that is only Movable: an opt_copy
                # mutant, or nothing)
                if (
                    self.wants(MU_OPT_COPY)
                    and self.opt_mutant_ok(ctx)
                    and self.chance(data, MU_OPT_COPY)
                ):
                    bad = True
                    self.mutated = True
                else:
                    raise Error("STUCK")
            elif not take and cap == CAP_C:
                if (
                    self.wants(MU_OPT_COPY)
                    and self.opt_mutant_ok(ctx)
                    and self.chance(data, MU_OPT_COPY)
                ):
                    bad = True  # (an opt_copy mutant: no `.copy()`)
                    self.mutated = True
                else:
                    get += ".copy()"
            # (d runs only when o is empty: nothing moved in it)
            ctx.no_move += 1
            var d = self.gen_typed(data, ctx, ty, max(size - 1, 0), P_OWNED)
            ctx.no_move -= 1
            var text = String(
                "(",
                self.exprs[oe].text,
                get,
                " if ",
                self.exprs[oe].text,
                " else ",
                self.exprs[d].text,
                ")",
            )
            var e = self.add(E_OGET, Int(take), ty, [oe, d], [], text^)
            return self.mark(e) if bad else e

        if rule == R_OEQ:  # `(1 if x == y else 0)`, `(1 if x is None else 0)`
            # (x, y `Optional[Int]`s; or x of any Optional type and None,
            # half the time)
            var ots = self.opt_int_types(ctx)
            var others = self.opt_int_types(ctx, False)
            var bad = False
            var near = False
            var none = False
            if (
                len(others) > 0
                and self.wants(MU_OPT_EQ)
                and self.opt_mutant_ok(ctx)
                and self.chance(data, MU_OPT_EQ)
            ):
                ots = others^  # (an opt_eq mutant: of structs)
                bad = True
                self.mutated = True
            elif (
                len(others) > 0
                and self.wants_near(NR_OPT_NONE)
                and self.near_chance(data, NR_OPT_NONE)
            ):
                ots = others^  # (the near miss: of structs, with None)
                near = True
                none = True
            elif len(ots) == 0 or data.draw(booleans()):
                ots += others^
                none = True
            if len(ots) == 0:
                raise Error("STUCK")
            var ot = ots[pick(data, len(ots))]
            if none:
                var x = self.gen_typed(data, ctx, ot, max(size - 1, 0), P_READ)
                var y = self.add(E_OPT, 0, ot, [], [], String("None"))
                # (`is` only with None on the right; the near miss is about
                # `__eq__` and `__ne__`)
                var form = data.draw(integers(0, 3 if near else 5))
                var ne = form % 2 == 1
                var cmp: String
                var xt = self.exprs[x].text.copy()
                if form < 2:
                    cmp = String(xt, " != None" if ne else " == None")
                elif form < 4:
                    cmp = String("None != " if ne else "None == ", xt)
                else:
                    cmp = String(xt, " is not None" if ne else " is None")
                var text = String("(1 if ", cmp, " else 0)")
                var e = self.add(E_OEQ, 2 + Int(ne), ty, [x, y], [], text^)
                return self.mark_near(e) if near else e
            var half = max(size // 2, 0)
            var x = self.gen_typed(data, ctx, ot, half, P_READ)
            var y = self.gen_typed(data, ctx, ot, half, P_READ)
            var ne = data.draw(booleans())
            var text = String(
                "(1 if ",
                self.exprs[x].text,
                " != " if ne else " == ",
                self.exprs[y].text,
                " else 0)",
            )
            var e = self.add(E_OEQ, Int(ne), ty, [x, y], [], text^)
            return self.mark(e) if bad else e

        if rule == R_INDEX:  # `l[k]`, `l[k].fN`, l known long enough
            return self.index_read(data, ctx, ty, pos)

        if rule == R_LEN:  # `len(x)`, x a list place or a `*name` view
            var qs = self.list_vars(ctx)
            var q = qs[pick(data, len(qs))]
            ctx.touched[qv(q)] = True
            var x = self.lplace_spell(data, ctx, q)
            var text = String("len(", self.exprs[x].text, ")")
            return self.add(E_LEN, 0, self.int_ty, [x], [], text^)

        if rule == R_SUM:  # `U0.k1(e, ...)`, `N0.e1`: a case's value
            var i = self.tid[ty]
            return self.sum_value(
                data,
                ctx,
                i,
                pick(data, len(self.sums[i])),
                size=max(size - 1, 0),
            )

        if rule == R_VNEW:  # `Variant[A, B](e)`, e of one alternative
            var alts = self.alts_of(ty)
            var alt = pick(data, len(alts))
            # (no mutant changing the payload's type: another alternative
            # is valid)
            var mutant = self.mutant
            if mutant == MU_VARIANT or mutant == MU_TYPE or mutant == MU_VALUE:
                self.mutant = -1
            var x: Int
            try:
                x = self.gen_typed(
                    data, ctx, alts[alt], max(size - 1, 0), P_OWNED
                )
            except err:
                self.mutant = mutant
                raise err^
            self.mutant = mutant
            var text = String(self.cty(ty, ctx), "(", self.exprs[x].text, ")")
            return self.add(E_VNEW, alt, ty, [x], [], text^)

        if rule == R_VGET:  # `v[A]` where v holds an A
            var x = c.vget[pick(data, len(c.vget))]
            var e = self.vget_expr(data, ctx, x, ty, pos)
            if x % 2 == 1 and self.near_chance(data, NR_VARIANT):
                return self.mark_near(e)
            if has(self.replaced, x) and self.near_chance(data, NR_VREPLACE):
                return self.mark_near(e)
            return e

        if rule == R_NEW:  # T-New: the fields are consumed
            var bad = self.bad_type_text(data, ctx, ty)
            var near = False
            if (
                ty == ctx.self_ty
                and self.is_valued(ty)
                and self.near_chance(data, NR_VALUE_EXPR)
            ):
                var exprs: List[String] = [
                    "Self.n + 0",
                    "0 + Self.n",
                    "Self.n * 1",
                    "1 * Self.n",
                    "Self.n - 0",
                    "(Self.n + 2) - 2",
                    "2 + Self.n - 2",
                ]
                bad = String(
                    self.structs[self.tid[ty]].name,
                    "[",
                    exprs[pick(data, len(exprs))],
                    "]",
                )
                near = True
            var fts = self.fields_of(ty)
            var vars = List[Int](length=len(fts), fill=CONV_VAR)
            # (a struct without parameters: its fields may be converted,
            # and it may have `@implicit` constructors too)
            var plain = self.plain_struct(ty)
            var cands = self.ctors(self.tid[ty]) if plain else List[Int]()
            var target = -(self.tid[ty] + 100)
            var kids = self.checked_args(
                data, ctx, cands, target, fts, vars, sub, False, plain
            )
            if self.overload_near(data, cands, target, kids):
                near = True
            kids = self.where_copies(kids)
            var text = String(
                self.cty(ty, ctx) if bad == "" else bad,
                "(",
                self.args_text(kids, 0),
                ")",
            )
            var e = self.add(E_NEW, 0, ty, kids^, [], text^)
            if near:
                return self.mark_near(e)
            return self.mark(e) if bad != "" else e

        if rule == R_MAKE:  # static call: τ.make<t>(e)
            var m = c.makes[pick(data, len(c.makes))]
            var bad = self.bad_type_text(data, ctx, ty)
            var arg = self.gen_typed(data, ctx, self.int_ty, sub, P_READ)
            var text = String(
                self.cty(ty, ctx) if bad == "" else bad,
                ".",
                self.methods[m].name,
                "(",
                self.exprs[arg].text,
                ")",
            )
            var e = self.add(E_STATIC, m, ty, [arg], [ty], text^)
            return self.mark(e) if bad != "" else e

        if rule == R_BIN:
            var op = pick(data, comptime (len(BIN_OPS)))
            var l = self.gen_typed(data, ctx, ty, half, P_READ)
            var r = self.gen_typed(data, ctx, ty, half, P_READ)
            var ops = materialize[BIN_OPS]()
            var text = String(
                "(",
                self.exprs[l].text,
                " ",
                ops[op],
                " ",
                self.exprs[r].text,
                ")",
            )
            return self.add(E_BIN, op, ty, [l, r], [], text^)

        if rule == R_TERN:  # the branches are owned values, never moves
            # (a quarter of the time, half for the variant kinds, on
            # `v.isa[A]()` where a Variant variable can be read)
            var isa_vars = List[Int]()
            for v in range(len(ctx.types)):
                if (
                    ctx.live[v]
                    and not ctx.excl[v]
                    and self.tkind[ctx.types[v]] == VARIANT
                    and not self.dead_hidden(ctx, v)
                ):
                    isa_vars.append(v)
            if len(isa_vars) > 0 and data.draw(integers(0, 3)) < (
                2 if self.variant_kind() else 1
            ):
                return self.isa_tern(data, ctx, ty, half, isa_vars)
            var op = pick(data, comptime (len(CMP_OPS)))
            var state = self.mutation_state()
            var x = self.gen_typed(data, ctx, self.int_ty, half, P_READ)
            var y = self.gen_typed(data, ctx, self.int_ty, half, P_READ)
            if (
                ctx.in_finally > 0
                and self.is_const(x)
                and self.is_const(y)
                and getenv("DECL_FUZZ_NO_NESTED_FINALLY_WORKAROUND") == ""
            ):
                # (in a `finally` whose `try` can raise, a reference in the
                # live branch of a constant ternary is "use of uninitialized
                # value": one value instead)
                self.restore_mutation(state)
                return self.gen_typed(data, ctx, ty, half, P_OWNED)
            var const_c = Int(self.is_const(x) and self.is_const(y))
            ctx.no_move += 1
            ctx.const_tern += const_c
            var facts = self.hide_facts(const_c == 1)
            var t: Int
            var e: Int
            try:
                t = self.gen_typed(data, ctx, ty, half, P_OWNED)
                e = self.gen_typed(data, ctx, ty, half, P_OWNED)
            except err:
                self.restore_facts(facts^)
                raise err^
            self.restore_facts(facts^)
            ctx.const_tern -= const_c
            ctx.no_move -= 1
            var ops = materialize[CMP_OPS]()
            var text = String(
                "(",
                self.exprs[t].text,
                " if ",
                self.exprs[x].text,
                " ",
                ops[op],
                " ",
                self.exprs[y].text,
                " else ",
                self.exprs[e].text,
                ")",
            )
            return self.add(E_TERN, op, ty, [x, y, t, e], [], text^)

        if rule == R_FIELD:  # T-Field, copied when consumed
            var i = pick(data, len(c.field_recv))
            var recv = self.gen(data, ctx, c.field_recv[i], sub, P_READ)
            var text = String(
                self.exprs[recv].text,
                ".",
                self.field_name(c.field_recv[i], c.field_idx[i]),
            )
            var fe = self.add(E_FIELD, c.field_idx[i], ty, [recv], [], text^)
            if self.has_accessor(c.field_recv[i], c.field_idx[i]) and data.draw(
                booleans()
            ):
                self.exprs[fe].text = String(
                    self.exprs[recv].text, ".f", c.field_idx[i], "_ref()"
                )
                self.exprs[fe].tys = [1]
            if (
                pos == P_OWNED
                and cap == CAP_C
                and not discard
                and not self.in_branch(ctx)
                and self.chance(data, MU_IMPLICIT_COPY)
            ):
                return self.mark(fe)
            if pos == P_OWNED and cap == CAP_C:
                var ctext = String(self.exprs[fe].text, ".copy()")
                return self.add(E_COPY, 0, ty, [fe], [], ctext^)
            return fe

        if rule == R_METHOD:  # T-Invk
            var i = pick(data, len(c.meth_recv))
            var r = c.meth_recv[i]
            var m = c.meth_id[i]
            if self.tkind[r] == COND and not has(
                self.methods_on(r, ctx.bounds), m
            ):
                # MU_COND_METH: a method of one arm only
                if not self.chance(data, MU_COND_METH):
                    raise Error("STUCK")
                var arm = self.cond_meth_arm(r, m, ctx)
                var kids: List[Int] = [self.gen(data, ctx, r, sub, P_READ)]
                kids += self.gen_args(
                    data,
                    ctx,
                    self.method_params(m, arm),
                    self.methods[m].convs.copy(),
                    half,
                    False,
                )
                var text = String(
                    self.exprs[kids[0]].text,
                    ".",
                    self.methods[m].name,
                    "(",
                    self.args_text(kids, 1),
                    ")",
                )
                return self.mark(self.add(E_METHOD, m, ty, kids^, [], text^))
            var name = self.methods[m].name
            var wrong = False
            var mr = self.method_raise(m, r)
            if not self.raise_ok(ctx, mr):
                # (the raise_ctx mutant's candidate)
                if not self.chance(data, MU_RAISE_CTX):
                    raise Error("STUCK")
                self.mutated = True
                wrong = True
            elif mr != -1 and ctx.catching > 0 and not has(ctx.raised, mr):
                ctx.raised.append(mr)
            if not self.mw_holds(m, r):
                # (the vwhere mutant's candidate: a gated method whose
                # `where` fails for r)
                if not self.chance(data, MU_VWHERE):
                    raise Error("STUCK")
                self.mutated = True
                wrong = True
            elif self.props_by_assert(
                self.methods[m].vwhere, self.targ[r]
            ) and self.near_chance(data, NR_VWHERE):
                name = String(MARK_NEAR, name)
                self.near_made = True
            if self.wants(MU_NO_METHOD):
                # the name of a method r doesn't have
                var avail = self.methods_on(r, ctx.bounds)
                var others = List[Int]()
                for m2 in range(len(self.methods)):
                    if not self.methods[m2].is_static and not has(avail, m2):
                        others.append(m2)
                if len(others) > 0 and self.chance(data, MU_NO_METHOD):
                    name = self.methods[others[pick(data, len(others))]].name
                    self.mutated = True
                    wrong = True
            # a generic method's own parameters (`U`, `k`): what the result
            # type fixes, or any allowed one; MU_BOUND: a U that doesn't
            # conform (bad_us holds what's written, if it isn't us)
            var us = List[Int]()
            var bad_us = List[Int]()
            var b = self.methods[m].mbound
            var gm = self.is_generic_method(m)
            var ki = self.k_index(m) - 1  # (k's index in us)
            if gm:
                us = self.method_assign(m, r, ty, ctx)
                for i in range(len(us)):
                    if us[i] < 0:
                        var ok = self.own_choices(m, i, ctx, r)
                        us[i] = ok[pick(data, len(ok))]
            # MU_VWHERE: a k that breaks an own method's `where` on it (not
            # when the result's type would change); NR_VWHERE: one only a
            # `comptime assert` gives evidence for
            if ki >= 0 and (len(self.methods[m].kwhere) > 0 or m in self.mrel):
                if (
                    self.wants(MU_VWHERE)
                    and not self.in_branch(ctx)
                    and not self.mentions(self.methods[m].ret, ki + 1)
                ):
                    var cands = List[Int]()
                    for v in self.value_args(ctx, self.methods[m].mvalue):
                        if not self.kw_holds(m, v) or not self.rel_holds(
                            m, r, v
                        ):
                            cands.append(v)
                    if len(cands) > 0 and self.chance(data, MU_VWHERE):
                        us[ki] = cands[pick(data, len(cands))]
                        self.mutated = True
                        wrong = True
                elif self.props_by_assert(
                    self.methods[m].kwhere, us[ki]
                ) and self.near_chance(data, NR_VWHERE):
                    name = String(MARK_NEAR, name)
                    self.near_made = True
            if ki >= 0 and self.wants(MU_VALUE):
                # another value explicitly: `x.m[k + d](...)`
                if self.chance(data, MU_VALUE):
                    bad_us = us.copy()
                    bad_us[ki] = self.offset(us[ki], data.draw(integers(1, 3)))
                    self.mutated = True
                    wrong = True
            if b >= 0:
                if self.wants(MU_BOUND) or (
                    self.wants(MU_WHERE)
                    and not self.in_branch(ctx)
                    and not self.in_const_if(ctx)
                ):
                    var bad = List[Int]()
                    for t in ctx.pool:
                        if (
                            self.wants(MU_BOUND)
                            and not self.conforms(t, b, ctx.bounds)
                        ) or self.cond_only(t, b, ctx.bounds):
                            bad.append(t)
                    if len(bad) > 0 and self.chance(data, self.mutant):
                        bad_us = us.copy()
                        bad_us[0] = bad[pick(data, len(bad))]
                        self.mutated = True
                        wrong = True
            var mutated_before = self.mutated
            var kids = List[Int]()
            if self.methods[m].self_conv == CONV_MUT:
                kids.append(self.take_place(data, ctx, r, True))
            elif self.methods[m].self_conv == CONV_DEINIT:
                # an owned receiver: `x^`, a copy, or a new value
                kids.append(self.gen(data, ctx, r, sub, P_OWNED))
            else:
                kids.append(self.gen(data, ctx, r, sub, P_READ))
            if self.tkind[r] == INT and not self.is_place(kids[0]):
                # (a literal's type is IntLiteral, which the SIMD extension
                # doesn't cover: `(3).m0()` has no attribute)
                self.exprs[kids[0]].text = String(
                    "Int(", self.exprs[kids[0]].text, ")"
                )
            var params = self.method_params(m, r, us)
            var convs = self.methods[m].convs.copy()
            var mut_call = self.has_mut(m)
            # half the calls leave out half the parameters with defaults
            # (the receiver's static type picks whose: call_dflts)
            var dflt = self.call_dflts(m, r)
            var given = List[Bool](length=len(params), fill=True)
            if len(dflt) > 0 and data.draw(booleans()):
                for j in range(len(params)):
                    if dflt[j] >= 0 and data.draw(booleans()):
                        given[j] = False
            var gparams = List[Int]()
            var gconvs = List[Int]()
            var gs = List[Int]()
            for j in range(len(params)):
                if given[j]:
                    gparams.append(params[j])
                    gconvs.append(convs[j])
                    gs.append(j)
            var gkids = self.gen_args(
                data, ctx, gparams, gconvs, half, mut_call
            )
            var text = String(self.exprs[kids[0]].text, ".", name)
            if gm:
                # explicit half the time, and always when an argument of
                # another type might change what U is inferred to be; for
                # two, perhaps only U (k is inferred), or k by keyword
                var forced = len(bad_us) > 0 or (
                    self.mutated and not mutated_before
                )
                # MU_OWN2: both, positionally, in the wrong order;
                # NR_OWN2: both by keyword, k first
                var swapped = (
                    len(us) == 2 and not forced and self.chance(data, MU_OWN2)
                )
                var reversed = (
                    len(us) == 2
                    and not forced
                    and not swapped
                    and self.near_chance(data, NR_OWN2)
                )
                if swapped:
                    self.mutated = True
                    wrong = True
                if forced or swapped or reversed or data.draw(booleans()):
                    var xs = bad_us.copy() if len(bad_us) > 0 else us.copy()
                    var written = List[String]()
                    for i in range(len(xs)):
                        if i == ki:
                            written.append(self.val_str(xs[i], ctx.param_names))
                        else:
                            written.append(self.cty(xs[i], ctx))
                    # (with two: both, U alone (k is inferred), `k=` alone,
                    # or both by keyword)
                    var form = 0
                    if len(xs) == 2 and not forced:
                        form = data.draw(integers(0, 3))
                        # (on a struct whose implementation renamed U, a
                        # call names its parameter: no `U=` with the
                        # rename near miss)
                        if form == 3 and self.near == NR_RENAME:
                            form = 0
                    if swapped:
                        text += String("[", written[1], ", ", written[0], "]")
                    elif reversed:
                        text += String(
                            MARK_NEAR,
                            "[k=",
                            written[1],
                            ", U=",
                            written[0],
                            "]",
                        )
                        self.near_made = True
                    elif form == 1:
                        text += String("[", written[0], "]")
                    elif form == 2:
                        text += String("[k=", written[1], "]")
                    elif form == 3:
                        text += String(
                            "[U=", written[0], ", k=", written[1], "]"
                        )
                    else:
                        text += String("[", ", ".join(written), "]")
            var kw_bad = False
            var knear = False
            var order = self.method_call_text(
                data,
                ctx,
                len(params),
                dflt,
                gs,
                gkids,
                len(us),
                wrong,
                kw_bad,
                knear,
            )
            var written = List[String]()
            for i in range(len(order)):
                written.append(self.method_arg_text(order[i], gs, gkids))
            text += String("(", ", ".join(written), ")")
            for i in range(len(order)):
                if order[i] >= 0:  # (not an unknown keyword)
                    kids.append(gkids[index_of(gs, order[i] % 1024)])
            var e = self.add(E_METHOD, m, ty, kids^, us^, text^)
            var identity = len(order) == len(params)
            for i in range(len(order)):
                if order[i] != i:
                    identity = False
            if not identity:
                var pidx: List[Int] = [0]
                for o in order:
                    if o >= 0:
                        pidx.append(1 + o % 1024)
                self.kw_order[e] = pidx^
            if len(gs) < len(params) and len(dflt) > 0:
                var d: List[Int] = [-1]
                d += dflt.copy()
                self.call_dflt[e] = d^
            if knear:
                return self.mark_near(e)
            return self.mark(e) if (wrong or kw_bad) else e

        if rule == R_VALN:  # a value parameter
            var t = c.valn[pick(data, len(c.valn))]
            var text = String(self.cty(t, ctx), ".n")
            var ak = self.tkind[self.targ[t]]
            if (ak == PARAM or ak == OFF) and data.draw(booleans()):
                # `Self.n`, `n`, `(n + 1)`
                text = String(
                    "(", self.val_str(self.targ[t], ctx.param_names), ")"
                )
            return self.add(E_VALN, 0, ty, [], [t], text^)

        if rule == R_K:  # an associated constant: τ.K<t>
            var i = pick(data, len(c.k_recv))
            var text = String(self.cty(c.k_recv[i], ctx), ".K", c.k_trait[i])
            return self.add(E_K, c.k_trait[i], ty, [], [c.k_recv[i]], text^)

        if rule == R_PACK:
            # a pack function on zero to three values conforming to its
            # bound (pack_bound: one that doesn't)
            var root = self.pack_root
            var js = List[Int]()
            for j in range(len(self.packs)):
                if self.packs[j].rank < ctx.rank and (
                    root or not self.packs[j].is_mut
                ):
                    js.append(j)
            if len(js) == 0:
                raise Error("STUCK")
            var j = js[pick(data, len(js))]
            if self.packs[j].is_mut:
                return self.mut_pack_call(data, ctx, j, ty, half)
            var bound = self.packs[j].bound
            var fit = List[Int]()
            var unfit = List[Int]()
            for t in ctx.pool:
                if self.conforms(t, bound, ctx.bounds):
                    fit.append(t)
                else:
                    unfit.append(t)
            var tys = List[Int]()
            if len(fit) > 0:
                for _ in range(data.draw(integers(0, 3))):
                    tys.append(fit[pick(data, len(fit))])
            var bad = False
            if (
                len(unfit) > 0
                and self.wants(MU_PACK_BOUND)
                and not self.in_branch(ctx)
                and self.chance(data, MU_PACK_BOUND)
            ):
                tys.insert(
                    pick(data, len(tys) + 1), unfit[pick(data, len(unfit))]
                )
                bad = True
            # (no mutant that changes an argument's type: a pack takes
            # any type conforming to its bound, so `V0[6](...)` for a
            # `V0[4]` would be accepted)
            var mutant = self.mutant
            if mutant == MU_VALUE or mutant == MU_TYPE:
                self.mutant = -1
            var kids = List[Int]()
            try:
                for t in tys:
                    kids.append(self.gen_typed(data, ctx, t, half, P_READ))
            except err:
                self.mutant = mutant
                raise err^
            self.mutant = mutant
            var text = String("pk", j, "(", self.args_text(kids, 0), ")")
            var e = self.add(E_PACK, j, ty, kids^, [], text^)
            return self.mark(e) if bad else e

        # R_CALL: a free or generic function; T-UCast's counterpart is
        # passing a conforming type for a bounded parameter
        var f = c.call_fn[pick(data, len(c.call_fn))]
        var r = self.fns[f].raise_ty
        if r != -1 and ctx.catching > 0 and not has(ctx.raised, r):
            ctx.raised.append(r)
        var targs = List[Int]()
        var n_tp = len(self.fns[f].bounds)
        if (
            n_tp == 0
            and self.wants(MU_AMBIG)
            and not self.in_branch(ctx)
            and not self.in_const_if(ctx)
        ):
            var amb = self.ambig_call(data, ctx, f, ty, half)
            if amb >= 0:
                return amb
        if n_tp > 0:
            targs = self.call_assignment(f, ty, ctx)
            for i in range(n_tp):
                if targs[i] < 0:
                    var ok = self.targ_choices(ctx, f, i)
                    # (the vwhere near miss wants a value only an assert
                    # gives evidence for)
                    if self.wants_near(NR_VWHERE):
                        var by_assert = List[Int]()
                        for v in ok:
                            if self.vw_by_assert(f, v):
                                by_assert.append(v)
                        if len(by_assert) > 0:
                            ok = by_assert^
                    # (the teq near miss, one whose evidence is written
                    # the other way round)
                    if self.wants_near(NR_TEQ):
                        var rev = List[Int]()
                        for t in ok:
                            if self.teq_reversed(f, i, t):
                                rev.append(t)
                        if len(rev) > 0:
                            ok = rev^
                    targs[i] = ok[pick(data, len(ok))]
        var tnear = False
        if self.wants_near(NR_TEQ):
            for i in range(n_tp):
                if self.teq_reversed(f, i, targs[i]):
                    tnear = self.near_chance(data, NR_TEQ)
                    break
        # MU_TEQ: a type argument that fails the function's type equality
        # (one with another binding, or a type parameter without evidence)
        var bad_i = -1
        var bad_t = -1
        if (
            n_tp > 0
            and self.wants(MU_TEQ)
            and not self.in_branch(ctx)
            and not self.in_const_if(ctx)
        ):
            var cands = List[Int]()
            for i in range(n_tp):
                var b = self.fns[f].bounds[i]
                if b < 0 or self.fns[f].teq_x[i] < 0:
                    continue
                var w = self.fns[f].wheres[i]
                for t in ctx.pool:
                    if (
                        self.conforms(t, b, ctx.bounds)
                        and (w < 0 or self.cond_conforms(t, w, ctx.bounds))
                        and not self.teq_holds(f, i, t)
                    ):
                        cands.append(i * 1024 + t)
            if len(cands) > 0 and self.chance(data, MU_TEQ):
                var x = cands[pick(data, len(cands))]
                bad_i = x // 1024
                bad_t = x % 1024
                self.mutated = True
        # MU_BOUND: a type argument that doesn't conform, (i, type)
        if n_tp > 0 and self.wants(MU_BOUND):
            var cands = List[Int]()
            for i in range(n_tp):
                if self.fns[f].bounds[i] < 0:
                    continue
                for t in ctx.pool:
                    if not self.conforms(t, self.fns[f].bounds[i], ctx.bounds):
                        cands.append(i * 1024 + t)
            if len(cands) > 0 and self.chance(data, MU_BOUND):
                var x = cands[pick(data, len(cands))]
                bad_i = x // 1024
                bad_t = x % 1024
                self.mutated = True
        # MU_WHERE: a type argument that would conform only through a
        # conditional conformance whose condition fails, or that fails the
        # function's `where`
        if (
            n_tp > 0
            and self.wants(MU_WHERE)
            and not self.in_branch(ctx)
            and not self.in_const_if(ctx)
        ):
            var cands = List[Int]()
            for i in range(n_tp):
                var b = self.fns[f].bounds[i]
                if b < 0:
                    continue
                var w = self.fns[f].wheres[i]
                for t in ctx.pool:
                    if self.cond_only(t, b, ctx.bounds) or (
                        w >= 0
                        and self.conforms(t, b, ctx.bounds)
                        and not self.cond_conforms(t, w, ctx.bounds)
                    ):
                        cands.append(i * 1024 + t)
            if len(cands) > 0 and self.chance(data, MU_WHERE):
                var x = cands[pick(data, len(cands))]
                bad_i = x // 1024
                bad_t = x % 1024
                self.mutated = True
        # MU_VALUE: another value given explicitly for a value parameter
        if self.wants(MU_VALUE):
            var vs = List[Int]()
            for i in range(n_tp):
                if self.fns[f].bounds[i] < 0:
                    vs.append(i)
            if len(vs) > 0 and self.chance(data, MU_VALUE):
                bad_i = vs[pick(data, len(vs))]
                bad_t = self.offset(targs[bad_i], data.draw(integers(1, 3)))
                self.mutated = True
        # MU_VWHERE: a value argument that breaks the function's `where`
        # (the arguments have the types it makes, so that's the only
        # error; not when the result's type would change); NR_VWHERE: one
        # that only a `comptime assert` gives evidence for
        var vbad = False
        var vnear = False
        var vi = self.vw_fn_index(f)
        if vi >= 0 and len(self.fns[f].vwhere) > 0:
            # (not in a ternary's branch: Mojo doesn't check a `where` in
            # the dead branch of one with a constant condition, like the
            # implicit copies of modular/modular#7770)
            if (
                self.wants(MU_VWHERE)
                and not self.in_branch(ctx)
                and not self.mentions(self.fns[f].ret, vi)
            ):
                var cands = List[Int]()
                var vs = self.tid[self.fns[f].params[vi]]
                for v in self.value_args(ctx, vs):
                    if not self.vw_holds(f, v):
                        cands.append(v)
                if len(cands) > 0 and self.chance(data, MU_VWHERE):
                    targs[vi] = cands[pick(data, len(cands))]
                    vbad = True
                    self.mutated = True
            elif (
                self.wants_near(NR_VWHERE)
                and self.vw_by_assert(f, targs[vi])
                and self.near_chance(data, NR_VWHERE)
            ):
                vnear = True
        var params = self.fns[f].params.copy()
        if n_tp > 0:
            params = self.subst_all(params, targs)
        # MU_COND_ARM: the other arm for a parameter of a conditional type
        # whose arm the value (or what the caller knows) picks
        var cond_bad = False
        if self.wants(MU_COND_ARM) and not self.in_branch(ctx):
            var js = List[Int]()
            var others = List[Int]()
            for j in range(len(params)):
                var p = self.fns[f].params[j]
                var got = self.refine(params[j])
                if self.tkind[p] != COND or self.tkind[got] == COND:
                    continue
                var d = self.conds[self.tid[p]].copy()
                var a = self.subst(d.a, targs)
                var b = self.subst(d.b, targs)
                if a != b:
                    js.append(j)
                    others.append(b if got == a else a)
            if len(js) > 0 and self.chance(data, MU_COND_ARM):
                var i = pick(data, len(js))
                params[js[i]] = others[i]
                cond_bad = True
                self.mutated = True
        var convs = self.fns[f].convs.copy()
        # MU_COND_USE: for a parameter of an arm's type (not a type
        # parameter's, which Mojo would infer as the conditional type), a
        # value of a conditional type whose arm nothing picks
        var use_j = -1
        var use_v = -1
        if self.wants(MU_COND_USE) and not self.assume_dead(ctx):
            var js = List[Int]()
            var vs = List[Int]()
            for j in range(len(params)):
                var typed = False
                for i in range(n_tp):
                    if self.fns[f].bounds[i] >= 0 and self.mentions(
                        self.fns[f].params[j], i
                    ):
                        typed = True
                if typed or convs[j] == CONV_MUT:
                    continue
                for v in range(len(ctx.types)):
                    var vt = ctx.types[v]
                    if (
                        not ctx.live[v]
                        or ctx.excl[v]
                        or self.tkind[vt] != COND
                        or (
                            convs[j] == CONV_VAR
                            and self.cap_of(vt, ctx.bounds) < CAP_C
                        )
                    ):
                        continue
                    ref d = self.conds[self.tid[vt]]
                    if d.a != d.b and (d.a == params[j] or d.b == params[j]):
                        js.append(j)
                        vs.append(v)
            if len(js) > 0 and self.chance(data, MU_COND_USE):
                var i = pick(data, len(js))
                use_j = js[i]
                use_v = vs[i]
                self.mutated = True
        var mut_call = has(convs, CONV_MUT)
        var mutated_before = self.mutated
        # half the calls leave out half the parameters with defaults (not
        # the cond_use mutant's)
        var given = List[Bool](length=len(params), fill=True)
        var dflt = self.fns[f].defaults.copy()
        if data.draw(booleans()):
            for j in range(len(params)):
                if dflt[j] >= 0 and j != use_j and data.draw(booleans()):
                    given[j] = False
        var gparams = List[Int]()
        var gconvs = List[Int]()
        for j in range(len(params)):
            if given[j]:
                gparams.append(params[j])
                gconvs.append(convs[j])
        # (a function without parameters of its own: its arguments may be
        # converted, and it may be overloaded)
        var cands = self.overloads(f) if n_tp == 0 else List[Int]()
        var gkids = self.checked_args(
            data, ctx, cands, f, gparams, gconvs, half, mut_call, n_tp == 0
        )
        var onear = self.overload_near(data, cands, f, gkids)
        var kids = List[Int](length=len(params), fill=-1)
        var gi = 0
        for j in range(len(params)):
            if given[j]:
                kids[j] = gkids[gi]
                gi += 1
        if use_j >= 0:
            var e = self.spell(data, ctx, use_v, -1)
            var vt = ctx.types[use_v]
            if (
                convs[use_j] == CONV_VAR
                and self.cap_of(vt, ctx.bounds) == CAP_C
            ):
                var text = String(self.exprs[e].text, ".copy()")
                e = self.add(E_COPY, 0, vt, [e], [], text^)
            kids[use_j] = e
        # an argument of another type might change what the type
        # arguments are inferred to be, so they're explicit then
        var forced = bad_i >= 0 or (self.mutated and not mutated_before)
        # MU_INFER: a value or type that can't be inferred left out
        var no_infer = False
        var wp = self.fns[f].wparam
        # (only for a value: Mojo matches `V[k + 1]` with `V[n + 1]`, n =
        # k, though not `V[1 + k]`, modular/modular#7816)
        if (
            ((self.noninfer(f) and self.tkind[targs[vi]] == VAL) or wp >= 0)
            and not forced
            and self.chance(data, MU_INFER)
        ):
            no_infer = True
            self.mutated = True
        var text = self.fns[f].name
        var explicit = self.noninfer(f) or wp >= 0
        if (
            n_tp > 0
            and (data.draw(booleans()) or forced or explicit)
            and not no_infer
        ):
            if (
                wp >= 0
                and not forced
                and not self.noninfer(f)
                and data.draw(booleans())
            ):
                # only W, by keyword (the others are inferred)
                text += String(
                    "[",
                    self.fn_names(f)[wp],
                    "=",
                    self.cty(targs[wp], ctx),
                    "]",
                )
            else:
                text += "["
                for i in range(n_tp):
                    if i > 0:
                        text += ", "
                    text += self.targ_str(
                        f, i, bad_t if i == bad_i else targs[i], ctx
                    )
                text += "]"
        # the arguments as written: a positional prefix, then keywords
        var order = List[Int]()
        var q = self.call_order(data, f, given, order)
        var kw_bad = False
        var args = self.call_args_text(data, ctx, f, kids, order, q, kw_bad)
        text += String("(", args, ")")
        var ekids = List[Int]()
        for j in order:
            ekids.append(kids[j])
        var e = self.add(E_CALL, f, ty, ekids^, targs^, text^)
        var identity = len(order) == len(params)
        for i in range(len(order)):
            if order[i] != i:
                identity = False
        if not identity:
            self.kw_order[e] = order.copy()
        var knear = False
        if not identity and self.wants_near(NR_KWARG):
            var out_of_order = False
            for i in range(q + 1, len(order)):
                if order[i] < order[i - 1]:
                    out_of_order = True
            var gap = False
            for j in range(len(params)):
                if not given[j] and has_later(order, j):
                    gap = True
            if out_of_order or gap:
                knear = True
        if vnear or tnear or knear or onear:
            return self.mark_near(e)
        return self.mark(e) if (
            bad_i >= 0 or vbad or no_infer or cond_bad or use_j >= 0 or kw_bad
        ) else e

    def mut_pack_call(
        mut self,
        mut data: ConjectureData,
        mut ctx: Ctx,
        j: Int,
        ty: Int,
        size: Int,
    ) raises -> Int:
        """A call of `mut` pack function j: zero to three mutable places of
        types conforming to its bound, taken as `mut` arguments are (so
        mut_read and alias reach them); pack_mut: an rvalue, or one place
        twice; NR_PACK_MUT: two disjoint fields of one variable."""
        var bound = self.packs[j].bound
        var fit = List[Int]()
        for t in ctx.pool:
            if self.conforms(t, bound, ctx.bounds):
                fit.append(t)
        # (no mutant that changes an argument's type: any conforming one
        # is fine)
        var mutant = self.mutant
        if mutant == MU_VALUE or mutant == MU_TYPE:
            self.mutant = -1
        var kids = List[Int]()
        try:
            # NR_PACK_MUT: two disjoint fields of a variable first
            if self.wants_near(NR_PACK_MUT):
                var pairs = List[Int]()
                for v in range(len(ctx.names)):
                    var fs = self.fields_of(ctx.types[v])
                    for f in range(len(fs)):
                        if not has(fit, fs[f]):
                            continue
                        for g in range(len(fs)):
                            if g != f and has(fit, fs[g]):
                                var pl = self.mut_places(ctx, fs[f])
                                var ql = self.mut_places(ctx, fs[g])
                                if has(pl, v * 64 + f + 1) and has(
                                    ql, v * 64 + g + 1
                                ):
                                    pairs.append((v * 64 + f) * 64 + g)
                if len(pairs) > 0 and self.near_chance(data, NR_PACK_MUT):
                    var x = pairs[pick(data, len(pairs))]
                    var v = x // 4096
                    for f in [(x // 64) % 64, x % 64]:
                        ctx.touched[v] = True
                        ctx.taken.append(v * 64 + f + 1)
                        kids.append(self.spell(data, ctx, v, f, True))
                    ctx.excl[v] = True
                    self.exclude_aliases(ctx, v)
                    kids[0] = self.mark_near(kids[0])
            for _ in range(data.draw(integers(0, 3))):
                var ok = List[Int]()
                for t in fit:
                    if len(self.mut_places(ctx, t)) > 0:
                        ok.append(t)
                if len(ok) == 0:
                    break
                var t = ok[pick(data, len(ok))]
                kids.append(self.take_place(data, ctx, t))
        except err:
            self.mutant = mutant
            raise err^
        self.mutant = mutant
        if self.wants(MU_PACK_MUT) and not self.in_branch(ctx):
            if (
                len(kids) > 0
                and data.draw(booleans())
                and self.chance(data, MU_PACK_MUT)
            ):
                # one place twice
                var k = kids[pick(data, len(kids))]
                var text = self.exprs[k].text.copy()
                var dup = self.add(E_LIT, 0, self.exprs[k].ty, [], [], text^)
                kids.insert(pick(data, len(kids) + 1), self.mark(dup))
            elif len(fit) > 0 and self.chance(data, MU_PACK_MUT):
                # an rvalue: a new value, or a copy
                var t = fit[pick(data, len(fit))]
                var e = self.gen_typed(data, ctx, t, size, P_OWNED)
                var k = self.exprs[e].kind
                if k != E_NEW and k != E_COPY:
                    raise Error("STUCK")
                kids.insert(pick(data, len(kids) + 1), self.mark(e))
        var text = String("pk", j, "(", self.args_text(kids, 0), ")")
        return self.add(E_PACK, j, ty, kids^, [], text^)

    def call_order(
        self,
        mut data: ConjectureData,
        f: Int,
        given: List[Bool],
        mut order: List[Int],
    ) raises -> Int:
        """The order a call of function f writes the parameters given in
        (into order), and how many of them are positional: a prefix up to
        the first left out or keyword-only one; in a quarter of the calls
        (half for the kwarg kinds, all when a later one is given) the
        others by keyword, half the time shuffled."""
        var n = len(given)
        var kwonly = self.fns[f].kwonly
        if kwonly < 0:
            kwonly = n
        var gs = List[Int]()
        for j in range(n):
            if given[j]:
                gs.append(j)
        var maxq = 0
        while maxq < n and given[maxq] and maxq < kwonly:
            maxq += 1
        var kwarg_kind = self.mutant == MU_KWARG or self.near == NR_KWARG
        var q = maxq
        # (the positional-only ones, all given, are positional)
        var lo = min(self.fns[f].posonly, maxq)
        if maxq < len(gs) or data.draw(integers(0, 3)) < (
            2 if kwarg_kind else 1
        ):
            q = data.draw(integers(lo, maxq))
        for i in range(q):
            order.append(gs[i])
        var rest = List[Int]()
        for i in range(q, len(gs)):
            rest.append(gs[i])
        if len(rest) > 1 and data.draw(booleans()):
            for i in range(len(rest) - 1, 0, -1):
                var k = data.draw(integers(0, i))
                var t = rest[i]
                rest[i] = rest[k]
                rest[k] = t
        order += rest^
        return q

    def call_args_text(
        mut self,
        mut data: ConjectureData,
        ctx: Ctx,
        f: Int,
        kids: List[Int],
        mut order: List[Int],
        mut q: Int,
        mut bad: Bool,
    ) raises -> String:
        """A call's arguments, kids (by parameter) written in order, the
        first q positionally. MU_KWARG: an unknown keyword, one given
        positionally too, a required one left out, or a positional one
        after a keyword one."""
        var n = len(kids)
        var extra = String()
        var bare_last = False
        # (not for an overloaded function: another might take the call)
        if (
            self.wants(MU_KWARG)
            and not self.in_branch(ctx)
            and len(self.overloads(f)) < 2
        ):
            var forms = List[Int]()
            forms.append(0)
            if q > 0:
                forms.append(1)
            for j in order:
                if self.fns[f].defaults[j] < 0:
                    forms.append(2)
                    break
            if len(order) - q >= 2:
                forms.append(3)
            var posonly = self.fns[f].posonly
            if posonly > 0 and q >= posonly:
                forms.append(4)
            if self.chance(data, MU_KWARG):
                var form = forms[pick(data, len(forms))]
                bad = True
                self.mutated = True
                if form == 0:
                    extra = String("p", n, "=1")
                elif form == 1:
                    var j = order[pick(data, q)]
                    extra = String("p", j, "=", self.exprs[kids[j]].text)
                elif form == 4:
                    # (a positional-only one by keyword: "missing required
                    # argument")
                    q = pick(data, posonly)
                elif form == 2:
                    var req = List[Int]()
                    for i in range(len(order)):
                        if self.fns[f].defaults[order[i]] < 0:
                            req.append(i)
                    _ = order.pop(req[pick(data, len(req))])
                    q = 0
                else:
                    # (the last keyword one without its name)
                    bare_last = True
        var parts = List[String]()
        for i in range(len(order)):
            var j = order[i]
            var t = self.exprs[kids[j]].text
            if i < q or (bare_last and i == len(order) - 1):
                parts.append(t)
            else:
                parts.append(String("p", j, "=", t))
        if extra.byte_length() > 0:
            parts.append(extra)
        return ", ".join(parts)

    def targ_str(self, f: Int, i: Int, t: Int, ctx: Ctx) -> String:
        """Type argument i of a call of function f: a type, or a value."""
        if self.fns[f].bounds[i] < 0:
            return self.val_str(t, ctx.param_names)
        return self.cty(t, ctx)

    def bad_type_text(
        mut self, mut data: ConjectureData, ctx: Ctx, ty: Int
    ) raises -> String:
        """For MU_BOUND, ty (a generic struct type) written with a type
        argument that doesn't conform to its bound; otherwise ""."""
        if (
            not self.wants(MU_BOUND)
            or self.tkind[ty] != STRUCT
            or not self.structs[self.tid[ty]].generic
        ):
            return ""
        var s = self.tid[ty]
        var cands = List[Int]()
        for t in ctx.pool:
            if not self.conforms(t, self.structs[s].bound, ctx.bounds):
                cands.append(t)
        if len(cands) == 0 or not self.chance(data, MU_BOUND):
            return ""
        self.mutated = True
        var t = cands[pick(data, len(cands))]
        return String(self.structs[s].name, "[", self.cty(t, ctx), "]")

    def conforming(mut self, ctx: Ctx, t: Int) -> List[Int]:
        var out = List[Int]()
        for r in ctx.pool:
            if self.conforms(r, t, ctx.bounds):
                out.append(r)
        for r in self.cond_types(ctx):
            if self.conforms(r, t, ctx.bounds):
                out.append(r)
        return out^

    def call_assignment(mut self, f: Int, ty: Int, ctx: Ctx) -> List[Int]:
        """Type arguments making generic function f return ty (-1 where
        free), or [] if there are none."""
        var n_tp = len(self.fns[f].bounds)
        if n_tp == 0:
            return []
        var assign = List[Int]()
        for _ in range(n_tp):
            assign.append(-1)
        self.pend_p = []
        self.pend_t = []
        self.pend_ty = []
        if not self.unify(self.fns[f].ret, ty, assign):
            return []
        # `-> T.E0`: a T whose E0 is the type wanted (the first one; T is
        # inferred from the arguments); a conditional result type: a value
        # selecting the arm wanted, giving the same conditional type, or
        # one the caller refines to the arm wanted
        for j in range(len(self.pend_p)):
            var p = self.pend_p[j]
            var pat = self.pend_t[j]
            var want = self.pend_ty[j]
            if assign[p] >= 0:
                if self.subst_one(pat, p, assign[p]) != want:
                    return []
                continue
            for c in self.targ_choices(ctx, f, p):
                var got = self.subst_one(pat, p, c)
                if got == want or self.refine(got) == want:
                    assign[p] = c
                    break
            if assign[p] < 0:
                return []
        for i in range(n_tp):
            var b = self.fns[f].bounds[i]
            if assign[i] >= 0:
                if b >= 0 and not self.conforms(assign[i], b, ctx.bounds):
                    return []
                if b < 0 and not self.vw_holds(f, assign[i]):
                    return []
                var w = self.fns[f].wheres[i]
                if w >= 0 and not self.cond_conforms(assign[i], w, ctx.bounds):
                    return []
                if b >= 0 and not self.teq_holds(f, i, assign[i]):
                    return []
            elif len(self.targ_choices(ctx, f, i)) == 0:
                return []
        return assign^

    # ---- the reference semantics: big-step, call by value, with a store
    # of variable slots; `mut` arguments are copied in and written back
    # (Mojo's exclusivity rules make that the same as by reference)

    def new_value(mut self, tag: Int, x: Int, var kids: List[Int]) -> Int:
        self.vtag.append(tag)
        self.vint.append(x)
        self.vkids.append(kids^)
        return len(self.vtag) - 1

    def new_int(mut self, x: Int) -> Int:
        return self.new_value(-1, x, [])

    def read_place(self, e: Int, frame: List[Int]) raises -> Int:
        if self.exprs[e].kind == E_VAR:
            if self.exprs[e].a >= len(frame):
                raise Error(
                    String(
                        "evaluator: variable out of the frame (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            var v = frame[self.exprs[e].a]
            if v < 0:
                raise Error(
                    String(
                        "evaluator: read of a moved variable (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            return v
        var base = self.read_place(self.exprs[e].kids[0], frame)
        var i = self.index_of(e, frame)
        self.check_index(e, base, i)
        return self.vkids[base][i]

    def index_of(self, e: Int, frame: List[Int]) raises -> Int:
        """The index of E_INDEX e: its literal, or the value of its index
        expression (index_expr), now; a field's number for an E_FIELD."""
        if self.exprs[e].kind != E_INDEX or len(self.exprs[e].kids) < 2:
            return self.exprs[e].a
        return self.index_value(self.exprs[e].kids[1], frame)

    def index_value(self, x: Int, frame: List[Int]) raises -> Int:
        """The value of index expression x: places, literals, `len`, `-`
        and `&` (index_expr)."""
        var kind = self.exprs[x].kind
        if kind == E_LIT:
            return self.exprs[x].a
        if kind == E_LEN:
            var l = self.read_place(self.exprs[x].kids[0], frame)
            if self.vtag[l] != -7:
                raise Error("evaluator: len of a non-list")
            return len(self.vkids[l])
        if kind == E_BIN:
            var a = self.index_value(self.exprs[x].kids[0], frame)
            var b = self.index_value(self.exprs[x].kids[1], frame)
            if self.exprs[x].a == 1:
                return a - b
            if self.exprs[x].a == 3:
                return a & b
            raise Error("evaluator: an index's operator")
        if kind == E_VAR or kind == E_FIELD or kind == E_INDEX:
            var v = self.read_place(x, frame)
            if self.vtag[v] != -1:
                raise Error("evaluator: an index not an Int")
            return self.vint[v]
        raise Error(
            String("evaluator: an index expression (", self.exprs[x].text, ")")
        )

    def check_index(self, e: Int, base: Int, i: Int) raises:
        """For an E_INDEX e of list value base, at i: raises if it's out of
        bounds (Mojo aborts: the generator should know better)."""
        if self.exprs[e].kind != E_INDEX:
            return
        if self.vtag[base] != -7 or i < 0 or i >= len(self.vkids[base]):
            raise Error(
                String(
                    "evaluator: an index out of bounds (",
                    self.exprs[e].text,
                    ")",
                )
            )

    def loop_alias(self, slot: Int) -> Bool:
        """Whether slot is a list loop's name (loop_aliases)."""
        var k = 0
        while k < len(self.loop_aliases):
            if self.loop_aliases[k] == slot:
                return True
            k += 3
        return False

    def write_place(mut self, e: Int, v: Int, mut frame: List[Int]) raises:
        if self.exprs[e].kind == E_SLICE:
            # (a slice passed for a mutable Span parameter, `x[a:b]` or
            # `Span(x)` (a = -2): its elements back into x's, from a on)
            var lk = self.exprs[e].kids[0]
            var base = self.read_place(lk, frame)
            var a = self.exprs[e].a
            var lo = 0 if a == -2 else a // 64
            if (
                self.vtag[base] != -7
                or self.vtag[v] != -7
                or lo + len(self.vkids[v]) > len(self.vkids[base])
            ):
                raise Error(
                    String(
                        "evaluator: a slice written back out of bounds (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            var elems = self.vkids[base].copy()
            for i in range(len(self.vkids[v])):
                elems[lo + i] = self.vkids[v][i]
            self.write_place(
                lk, self.new_value(-7, self.vint[base], elems^), frame
            )
            return
        if self.exprs[e].kind == E_VAR:
            var slot = self.exprs[e].a
            frame[slot] = v
            var k = 0
            while k < len(self.aliases):
                if self.aliases[k] == slot:
                    # (a `ref` name into a union place's payload, or a
                    # `for ref` loop's into a list)
                    if self.loop_alias(slot):
                        self.stats[STAT_LIST_FOR_REF] += 1
                    else:
                        self.stats[STAT_REF_PAYLOAD] += 1
                    var pe = self.aliases[k + 1]
                    var u = self.read_place(pe, frame)
                    if self.vtag[u] == -1:
                        raise Error("evaluator: a payload name of an Int")
                    var kids = self.vkids[u].copy()
                    kids[self.aliases[k + 2]] = v
                    var nu = self.new_value(self.vtag[u], self.vint[u], kids^)
                    self.write_place(pe, nu, frame)
                k += 3
            # (list loops' names: references, which see the write)
            k = 0
            while k < len(self.loop_aliases):
                var t = self.loop_aliases[k]
                if t != slot:
                    var l = self.read_place(self.loop_aliases[k + 1], frame)
                    frame[t] = self.vkids[l][self.loop_aliases[k + 2]]
                k += 3
            return
        var kid = self.exprs[e].kids[0]
        var base = self.read_place(kid, frame)
        var i = self.index_of(e, frame)
        self.check_index(e, base, i)
        if self.exprs[e].kind == E_INDEX or self.exprs[kid].kind == E_INDEX:
            self.stats[STAT_INDEX_SET] += 1
            var ie = e if self.exprs[e].kind == E_INDEX else kid
            if not self.exprs[ie].text.endswith("]"):  # (through `ref rN`)
                self.stats[STAT_ELEM_REF_USE] += 1
            if len(self.exprs[ie].kids) > 1:
                self.stats[STAT_INDEX_EXPR] += 1
            if self.exprs[self.exprs[ie].kids[0]].kind == E_INDEX:
                self.stats[STAT_NESTED_INDEX] += 1
        if (
            self.exprs[e].kind == E_INDEX
            and self.tkind[self.exprs[kid].ty] == SPAN
        ):
            self.stats[STAT_SPAN_WRITE] += 1
        var kids = self.vkids[base].copy()
        kids[i] = v
        var updated = self.new_value(self.vtag[base], self.vint[base], kids^)
        self.write_place(kid, updated, frame)

    def eval(
        mut self, e: Int, mut frame: List[Int], targs: List[Int]
    ) raises -> Int:
        self.steps += 1
        if self.steps > STEP_LIMIT:
            raise Error("STEP_LIMIT")
        var kind = self.exprs[e].kind
        var a = self.exprs[e].a
        var kids = self.exprs[e].kids.copy()
        if kind == E_LIT:
            return self.new_int(a)
        if kind == E_VAR:
            self.count_refs(e)
            return self.read_place(e, frame)
        if kind == E_FMOVE:  # (the field is reassigned before any use)
            self.stats[STAT_MOVE] += 1
            return self.read_place(kids[0], frame)
        if kind == E_MOVE:
            self.stats[STAT_MOVE] += 1
            var v = frame[a]
            if v < 0:
                raise Error("evaluator: move of a moved variable")
            frame[a] = -1
            return v
        if kind == E_COPY:
            self.stats[STAT_COPY] += 1
            return self.eval(kids[0], frame, targs)
        if kind == E_BIN:
            var x = self.vint[self.eval(kids[0], frame, targs)]
            var y = self.vint[self.eval(kids[1], frame, targs)]
            var r: Int
            if a == 0:
                r = x + y
            elif a == 1:
                r = x - y
            elif a == 2:
                r = x * y
            elif a == 3:
                r = x & y
            elif a == 4:
                r = x | y
            else:
                r = x ^ y
            return self.new_int(r)
        if kind == E_TERN:
            if a == OP_ISA:
                self.stats[STAT_VTERN] += 1
                var c_alt = self.exprs[kids[0]].a
                var c_var = self.exprs[kids[0]].kids[0]
                var x = self.eval(c_var, frame, targs)
                if self.vint[x] == c_alt:
                    return self.eval(kids[2], frame, targs)
                return self.eval(kids[3], frame, targs)
            if self.condition(a, kids[0], kids[1], frame, targs):
                return self.eval(kids[2], frame, targs)
            return self.eval(kids[3], frame, targs)
        if kind == E_VUNWRAP:
            self.stats[STAT_UNWRAP] += 1
            var x = self.eval(kids[0], frame, targs)
            if self.vtag[x] != -3 or self.vint[x] != a:
                raise Error(
                    String(
                        "evaluator: unwrap of the wrong alternative (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            return self.vkids[x][0]
        if kind == E_VREPL:
            self.stats[STAT_VREPLACE] += 1
            var moved = List[Int]()
            var val = self.eval_arg(kids[1], frame, targs, moved)
            for m in moved:
                frame[m] = -1
            var vi = self.exprs[kids[0]].a
            var x = frame[vi]
            if x < 0 or self.vtag[x] != -3 or self.vint[x] != a // 16:
                raise Error(
                    String(
                        "evaluator: replace of the wrong alternative (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            var old = self.vkids[x][0]
            frame[vi] = self.new_value(-3, a % 16, [val])
            return old
        if kind == E_FIELD:
            self.count_refs(e)
            var v = self.eval(kids[0], frame, targs)
            return self.vkids[v][a]
        if kind == E_INDEX:
            var l = self.eval(kids[0], frame, targs)
            var i = self.index_of(e, frame)
            self.check_index(e, l, i)
            self.stats[STAT_INDEX] += 1
            if self.exprs[kids[0]].kind == E_INDEX:
                self.stats[STAT_NESTED_INDEX] += 1
            if not self.exprs[e].text.endswith("]"):  # (through `ref rN`)
                self.stats[STAT_ELEM_REF_USE] += 1
            if len(kids) > 1:
                self.stats[STAT_INDEX_EXPR] += 1
            return self.vkids[l][i]
        if kind == E_OPT:
            if a == 0:
                return self.new_value(-4, 0, [])
            var moved = List[Int]()
            var x = self.eval_arg(kids[0], frame, targs, moved)
            for v in moved:
                frame[v] = -1
            return self.new_value(-4, 1, [x])
        if kind == E_CONV:
            self.stats[STAT_CONV] += 1
            return self.call(-1, a, -1, kids, [CONV_READ], frame, targs, [])
        if kind == E_SUM:
            var vals = List[Int]()
            var moved = List[Int]()
            for k in kids:
                vals.append(self.eval_arg(k, frame, targs, moved))
            for v in moved:
                frame[v] = -1
            return self.new_value(-6, a, vals^)
        if kind == E_ORELSE:
            var moved = List[Int]()
            var o = self.eval_arg(kids[0], frame, targs, moved)
            var d = self.eval_arg(kids[1], frame, targs, moved)
            for v in moved:
                frame[v] = -1
            if self.vtag[o] != -4:
                raise Error("evaluator: or_else of a non-Optional")
            self.stats[STAT_OR_ELSE] += 1
            if self.vint[o] == 1:
                return self.vkids[o][0]
            return d
        if kind == E_ISSOME:
            var o = self.eval(kids[0], frame, targs)
            return self.new_int(self.vint[o])
        if kind == E_OGET:
            var o = self.read_place(kids[0], frame)
            if self.vtag[o] != -4:
                raise Error("evaluator: value() of a non-Optional")
            if self.vint[o] == 0:
                if a == 5:
                    # (`o[]` raises EmptyOptionalError[T])
                    self.stats[STAT_OPT_RAISE] += 1
                    self.err_type = eoe_code(self.exprs[e].ty)
                    self.err_value = self.new_value(-3, 0, [])
                    raise Error("RAISE")
                if a >= 2:
                    raise Error(
                        "evaluator: an Optional known to hold a value is empty"
                    )
                return self.eval(kids[1], frame, targs)
            if a >= 2 and a <= 4:
                self.stats[STAT_OPT_KNOWN] += 1
            if a >= 4:
                self.stats[STAT_OPT_SUBSCRIPT] += 1
            if a == 1 or a == 3:
                self.stats[STAT_TAKE] += 1
                self.write_place(kids[0], self.new_value(-4, 0, []), frame)
            else:
                self.stats[STAT_OVALUE] += 1
            return self.vkids[o][0]
        if kind == E_OEQ:
            var x = self.eval(kids[0], frame, targs)
            var y = self.eval(kids[1], frame, targs)
            if self.vtag[x] != -4 or self.vtag[y] != -4:
                raise Error("evaluator: == of a non-Optional")
            self.stats[STAT_OPT_NONE if a >= 2 else STAT_OPT_EQ] += 1
            var eq = self.vint[x] == self.vint[y] and (
                self.vint[x] == 0
                or self.vint[self.vkids[x][0]] == self.vint[self.vkids[y][0]]
            )
            return self.new_int(Int(eq != (a % 2 == 1)))
        if kind == E_LIST:
            var vals = List[Int]()
            var moved = List[Int]()
            for k in kids:
                vals.append(self.eval_arg(k, frame, targs, moved))
            for v in moved:
                frame[v] = -1
            if len(vals) > 0 and self.vtag[vals[0]] == -7:
                self.stats[STAT_LIST_LIST] += 1
            return self.new_value(-7, 0, vals^)
        if kind == E_LSUM:
            var x = self.eval(kids[0], frame, targs)
            if self.vtag[x] != -7:
                raise Error("evaluator: _lsum of a non-list")
            var t = 0
            for k in self.vkids[x]:
                t += self.vint[k]
            return self.new_int(t)
        if kind == E_SLICE:
            # (`x[a:b]`, `x[a:]`, or `Span(x)` for a = -2)
            var x = self.eval(kids[0], frame, targs)
            if self.vtag[x] != -7:
                raise Error("evaluator: a slice of a non-list")
            var n = len(self.vkids[x])
            var lo = 0 if a == -2 else a // 64
            var hi = n if a == -2 or a % 64 == 0 else a % 64 - 1
            if lo < 0 or lo > hi or hi > n:
                raise Error(
                    String(
                        "evaluator: a slice out of bounds (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            if a != -2:
                self.stats[STAT_SLICE] += 1
            var vals = List[Int]()
            for i in range(lo, hi):
                vals.append(self.vkids[x][i])
            return self.new_value(-7, 0, vals^)
        if kind == E_LEN:
            var x = self.eval(kids[0], frame, targs)
            if self.vtag[x] != -7 and self.vtag[x] != -8:
                raise Error("evaluator: len of a non-list")
            return self.new_int(len(self.vkids[x]))
        if kind == E_APPEND:
            var moved = List[Int]()
            var x = self.eval_arg(kids[1], frame, targs, moved)
            for v in moved:
                frame[v] = -1
            var l = self.read_place(kids[0], frame)
            if self.vtag[l] != -7:
                raise Error("evaluator: append to a non-list")
            var elems = self.vkids[l].copy()
            elems.append(x)
            self.stats[STAT_APPEND] += 1
            if self.exprs[kids[0]].kind == E_INDEX:
                self.stats[STAT_ELEM_APPEND] += 1
            self.write_place(kids[0], self.new_value(-7, 0, elems^), frame)
            return self.new_int(0)
        if kind == E_VNEW:
            var moved = List[Int]()
            var x = self.eval_arg(kids[0], frame, targs, moved)
            for v in moved:
                frame[v] = -1
            return self.new_value(-3, a, [x])
        if kind == E_VGET:
            var x = self.eval(kids[0], frame, targs)
            if self.vtag[x] != -3 or self.vint[x] != a:
                raise Error(
                    String(
                        "evaluator: wrong variant alternative (",
                        self.exprs[e].text,
                        ")",
                    )
                )
            return self.vkids[x][0]
        if kind == E_NEW:
            var ty = self.subst(self.exprs[e].ty, targs)
            var vals = List[Int]()
            var moved = List[Int]()
            for k in kids:
                vals.append(self.eval_arg(k, frame, targs, moved))
            for v in moved:
                frame[v] = -1
            if self.tkind[ty] == RES:
                self.stats[STAT_RES] += 1
                return self.new_value(-2, 0, vals^)
            if self.plain_struct(ty) and len(self.ctors(self.tid[ty])) > 1:
                self.stats[STAT_OVERLOAD] += 1
            return self.new_value(self.tid[ty], 0, vals^)
        if kind == E_METHOD:
            if self.tkind[self.exprs[kids[0]].ty] == COND:
                self.stats[STAT_COND_TRAIT] += 1
            if self.tkind[self.exprs[kids[0]].ty] == ASSOC:
                self.stats[STAT_ASSOC] += 1
                if self.is_nested(self.exprs[kids[0]].ty):
                    self.stats[STAT_NESTED] += 1
            var recv_ty = self.subst(self.exprs[kids[0]].ty, targs)
            var convs: List[Int] = [self.methods[a].self_conv]
            if convs[0] == CONV_DEINIT:
                self.stats[STAT_DEINIT] += 1
                convs[0] = CONV_VAR  # (the receiver is passed owned)
            convs += self.methods[a].convs.copy()
            var m_targs = self.subst_all(self.exprs[e].tys.copy(), targs)
            if len(m_targs) > 0:
                self.stats[STAT_GENERIC_METHOD] += 1
                if self.methods[a].mvalue >= 0:
                    self.stats[STAT_VALUE_CALL] += 1
                if self.is_both(a):
                    self.stats[STAT_OWN2] += 1
            var pidx = List[Int]()
            var keyed = e in self.kw_order
            if keyed:
                pidx = self.kw_order[e].copy()
            var dflt = List[Int]()
            if e in self.call_dflt:
                dflt = self.call_dflt[e].copy()
                self.stats[STAT_MDEFAULT] += 1
            return self.call(
                a,
                -1,
                recv_ty,
                kids,
                convs,
                frame,
                targs,
                m_targs,
                pidx,
                keyed,
                dflt,
            )
        if kind == E_STATIC:
            if self.tkind[self.exprs[e].tys[0]] == ASSOC:
                self.stats[STAT_ASSOC] += 1
                if self.is_nested(self.exprs[e].tys[0]):
                    self.stats[STAT_NESTED] += 1
            var ty = self.subst(self.exprs[e].tys[0], targs)
            return self.call(a, -1, ty, kids, [CONV_READ], frame, targs, [])
        if kind == E_VALN:
            self.stats[STAT_VALUE] += 1
            var ty = self.subst(self.exprs[e].tys[0], targs)
            return self.new_int(self.tid[self.targ[ty]])
        if kind == E_K:
            self.stats[STAT_K] += 1
            if self.tkind[self.exprs[e].tys[0]] == ASSOC:
                self.stats[STAT_ASSOC] += 1
                if self.is_nested(self.exprs[e].tys[0]):
                    self.stats[STAT_NESTED] += 1
            var ty = self.subst(self.exprs[e].tys[0], targs)
            return self.new_int(self.k_value(ty, a))
        if kind == E_PACK:
            var vals = List[Int]()
            var tys = List[Int]()
            var is_mut = self.packs[a].is_mut
            for k in kids:
                if is_mut:
                    self.count_refs(k)
                    vals.append(self.read_place(k, frame))
                else:
                    vals.append(self.eval(k, frame, targs))
                tys.append(self.subst(self.exprs[k].ty, targs))
            var r = self.pack_eval(a, vals, tys)
            if is_mut:
                for i in range(len(kids)):
                    self.write_place(kids[i], vals[i], frame)
            return r
        # E_CALL
        if len(self.fns[a].bounds) == 0 and len(self.overloads(a)) > 1:
            self.stats[STAT_OVERLOAD] += 1
        if len(self.fns[a].bounds) > 0:
            self.stats[STAT_GENERIC] += 1
        if has(self.fns[a].bounds, -1):
            self.stats[STAT_VALUE_CALL] += 1
        for w in self.fns[a].wheres:
            if w >= 0:
                self.stats[STAT_WHERE] += 1
                break
        if len(self.fns[a].vwhere) > 0:
            self.stats[STAT_VWHERE] += 1
        for x in self.fns[a].teq_x:
            if x >= 0:
                self.stats[STAT_TEQ] += 1
                break
        var vi = self.vw_fn_index(a)
        if vi >= 0 and self.constrained(self.tid[self.fns[a].params[vi]]):
            self.stats[STAT_SWHERE] += 1
        var f_targs = self.subst_all(self.exprs[e].tys.copy(), targs)
        var convs = self.fns[a].convs.copy()
        var pidx = List[Int]()
        var keyed = e in self.kw_order
        if keyed:
            pidx = self.kw_order[e].copy()
            self.stats[STAT_KWARG] += 1
        return self.call(
            -1, a, -1, kids, convs, frame, targs, f_targs, pidx, keyed
        )

    def count_refs(mut self, e: Int):
        """A place's spelling, for the stats: through a `ref` (1), a `mut
        self` accessor (-8), a union origin (-7)."""
        for t in self.exprs[e].tys:
            if t == -7:
                self.stats[STAT_UNION] += 1
            elif t == -8:
                self.stats[STAT_MUT_ACC] += 1
            elif t > -1000:  # (not a decoy's variable)
                self.stats[STAT_REF] += 1

    def eval_arg(
        mut self,
        e: Int,
        mut frame: List[Int],
        targs: List[Int],
        mut moved: List[Int],
    ) raises -> Int:
        """An argument of a call: `x^` moves x at the call, after the other
        arguments are evaluated (they may use x), so x goes on `moved`."""
        if self.exprs[e].kind != E_MOVE:
            return self.eval(e, frame, targs)
        self.stats[STAT_MOVE] += 1
        var a = self.exprs[e].a
        if frame[a] < 0:
            raise Error("evaluator: move of a moved variable")
        moved.append(a)
        return frame[a]

    def condition(
        mut self,
        op: Int,
        l: Int,
        r: Int,
        mut frame: List[Int],
        targs: List[Int],
    ) raises -> Bool:
        """The comparison `l op r`. Mojo computes an expression of literals
        exactly (IntLiteral) and truncates it only when it becomes an Int,
        which wrapping at each step matches, except when both sides of a
        comparison are such expressions: then it compares exact values.
        Raises LITERAL when the result is uncertain: an exact value beyond
        Int128, or an associated constant that changes the answer (one on
        a concrete struct is a literal, one on a type parameter an Int)."""
        var xv = self.eval(l, frame, targs)
        var x = self.vint[xv]
        var y = self.vint[self.eval(r, frame, targs)]
        if self.vtag[xv] == -6:
            self.stats[STAT_ENUM_EQ] += 1
        var wrapped = self.compare(op, x, y)
        if not (self.literal_expr(l) and self.literal_expr(r)):
            return wrapped
        var uses_k = False
        var ex = self.exact(l, targs, uses_k)
        var ey = self.exact(r, targs, uses_k)
        var exact: Bool
        if op == 0:
            exact = ex < ey
        else:
            exact = ex == ey if op == 1 else ex != ey
        if uses_k and exact != wrapped:
            raise Error("LITERAL")
        return exact

    def literal_expr(self, e: Int) -> Bool:
        """Whether e is built from literals, the arithmetic operators and
        associated constants of structs (not of type parameters)."""
        ref x = self.exprs[e]
        if x.kind == E_LIT:
            return True
        if x.kind == E_K:
            var k = self.tkind[x.tys[0]]
            return k != PARAM and k != ASSOC
        if x.kind != E_BIN:
            return False
        return self.literal_expr(x.kids[0]) and self.literal_expr(x.kids[1])

    def exact(
        mut self, e: Int, targs: List[Int], mut uses_k: Bool
    ) raises -> Int128:
        """The exact value of a literal_expr (LITERAL beyond Int128)."""
        var kind = self.exprs[e].kind
        var a = self.exprs[e].a
        if kind == E_LIT:
            return Int128(a)
        if kind == E_K:
            uses_k = True
            var ty = self.subst(self.exprs[e].tys[0], targs)
            return Int128(self.k_value(ty, a))
        var l = self.exact(self.exprs[e].kids[0], targs, uses_k)
        var r = self.exact(self.exprs[e].kids[1], targs, uses_k)
        comptime LIM = Int128(1) << 100
        if l >= LIM or l <= -LIM or r >= LIM or r <= -LIM:
            raise Error("LITERAL")
        if a == 2:  # *
            comptime HALF = Int128(1) << 63
            if l >= HALF or l < -HALF or r >= HALF or r < -HALF:
                raise Error("LITERAL")
            return l * r
        if a == 0:
            return l + r
        if a == 1:
            return l - r
        if a == 3:
            return l & r
        if a == 4:
            return l | r
        return l ^ r

    def compare(self, op: Int, x: Int, y: Int) -> Bool:
        if op == 0:
            return x < y
        return x == y if op == 1 else x != y

    def call(
        mut self,
        m: Int,
        f: Int,
        recv_ty: Int,
        args: List[Int],
        convs: List[Int],
        mut frame: List[Int],
        targs: List[Int],
        f_targs: List[Int],
        pidx: List[Int] = [],
        keyed: Bool = False,
        dflt: List[Int] = [],
    ) raises -> Int:
        """Calls method m (receiver type recv_ty) or function f, with type
        arguments f_targs (a generic method's U): evaluates the arguments
        in order (in the caller's targs; with pidx, the parameter of each,
        as written, and defaults for the others), runs the body, then
        writes the `mut` ones back."""
        var n = len(convs) if keyed else len(args)
        var callee = List[Int](length=n, fill=-1)
        var has_mut = False
        var moved = List[Int]()
        for i in range(len(args)):
            var j = pidx[i] if keyed else i
            if (
                f >= 0
                and j < len(self.fns[f].params)
                and self.tkind[self.fns[f].params[j]] == SPAN
            ):
                self.stats[STAT_SPAN_ARG] += 1
            if convs[j] == CONV_MUT:
                self.count_refs(args[i])
                if self.exprs[args[i]].kind == E_SLICE:
                    # (a slice for a mutable Span parameter: its elements,
                    # written back into its list, write_place)
                    if self.exprs[args[i]].a != -2:
                        self.stats[STAT_MUT_SLICE] += 1
                    callee[j] = self.eval(args[i], frame, targs)
                else:
                    callee[j] = self.read_place(args[i], frame)
                has_mut = True
            else:
                callee[j] = self.eval_arg(args[i], frame, targs, moved)
        for j in range(n):
            if callee[j] < 0 and j < len(dflt) and dflt[j] >= 0:
                var none = List[Int]()
                callee[j] = self.eval(dflt[j], none, [])
                continue
            if callee[j] < 0:
                if f < 0 or self.fns[f].defaults[j] < 0:
                    raise Error(
                        String(
                            "evaluator: no argument for parameter ",
                            j,
                            " of ",
                            f,
                        )
                    )
                var none = List[Int]()
                callee[j] = self.eval(self.fns[f].defaults[j], none, [])
        for v in moved:
            frame[v] = -1
        if f >= 0:
            for p in self.fns[f].params:
                if self.tkind[p] == COND:
                    self.stats[STAT_COND] += 1
                    break
            if self.tkind[self.fns[f].ret] == COND:
                self.stats[STAT_COND_RET] += 1
        var result: Int
        # (the callee's frame has its own payload names)
        var outer_aliases = self.aliases.copy()
        var outer_loop_aliases = self.loop_aliases.copy()
        self.aliases = []
        self.loop_aliases = []
        try:
            if f >= 0:
                result = self.run_body(self.fns[f].body, callee, f_targs)
            else:
                result = self.call_method(m, recv_ty, callee, f_targs)
            self.aliases = outer_aliases.copy()
            self.loop_aliases = outer_loop_aliases.copy()
        except err:
            self.aliases = outer_aliases.copy()
            self.loop_aliases = outer_loop_aliases.copy()
            # (`mut` arguments are references: what the callee did to them
            # before it raised stays)
            if String(err) == "RAISE" and has_mut:
                for i in range(len(args)):
                    var j = pidx[i] if keyed else i
                    if convs[j] == CONV_MUT:
                        self.write_place(args[i], callee[j], frame)
            if String(err) == "RAISE" and f >= 0 and self.fns[f].raise_ty == -2:
                # (out of a function that `raises`, the error is an Error:
                # only `except:` catches it)
                self.err_type = -2
            raise err^
        if has_mut:
            self.stats[STAT_MUT_CALL] += 1
            for i in range(len(args)):
                var j = pidx[i] if keyed else i
                if convs[j] == CONV_MUT:
                    self.write_place(args[i], callee[j], frame)
        return result

    def run_body(
        mut self, b: Int, mut frame: List[Int], targs: List[Int]
    ) raises -> Int:
        # the body's own locals stay in scope for its result
        for s in self.bodies[b].stmts.copy():
            if self.exec(s, frame, targs) == SIG_RETURN:
                return self.ret_value
        if self.bodies[b].ret < 0:
            raise Error("evaluator: a body ended without returning")
        return self.eval(self.bodies[b].ret, frame, targs)

    def exec_block(
        mut self, stmts: List[Int], mut frame: List[Int], targs: List[Int]
    ) raises -> Int:
        """What the block did: SIG_NONE, or the SIG_* of the statement that
        ended it (a return's value is in ret_value)."""
        var n = len(frame)
        var sig = SIG_NONE
        for s in stmts:
            sig = self.exec(s, frame, targs)
            if sig != SIG_NONE:
                break
        while len(frame) > n:
            _ = frame.pop()
        return sig

    def match_pat(
        mut self, p: Int, val: Int, mut frame: List[Int], targs: List[Int]
    ) raises -> Bool:
        """Whether the value val matches pattern p; each binding that adds
        a variable adds its value to the frame."""
        var node = self.pats[p].copy()
        if node.kind == PK_WILD:
            return True
        if node.kind == PK_BIND or node.kind == PK_VAR or node.kind == PK_REF:
            if node.push:
                frame.append(val)
            return True
        if node.kind == PK_SOME or node.kind == PK_NONE:
            if self.vtag[val] != -4:
                raise Error("evaluator: an enum pattern on a non-Optional")
            self.stats[STAT_OPTIONAL] += 1
            if node.kind == PK_NONE:
                return self.vint[val] == 0
            if self.vint[val] == 0:
                return False
            ref kid = self.pats[node.kids[0]]
            if kid.kind == PK_REF and kid.push and kid.a >= 0:
                # (`.Some(ref bN)` on a variable: its slot, next)
                self.aliases += [len(frame), kid.a, 0]
            if has(self.opt_field_binds, node.kids[0]):
                self.stats[STAT_OPT_FIELD_BIND] += 1
            if has(self.opt_deep_binds, node.kids[0]):
                self.stats[STAT_OPT_DEEP_BIND] += 1
            if has(self.opt_deeper_binds, node.kids[0]):
                self.stats[STAT_OPT_DEEPER] += 1
            return self.match_pat(
                node.kids[0], self.vkids[val][0], frame, targs
            )
        if node.kind == PK_LIST:
            if self.vtag[val] != -7:
                raise Error("evaluator: a list pattern on a non-list")
            self.stats[STAT_LIST] += 1
            if has(self.list_field_pats, p):
                self.stats[STAT_LIST_FIELD] += 1
            var elems = self.vkids[val].copy()
            var n = len(node.kids)
            if node.a < 0:
                if len(elems) != n:
                    return False
                for i in range(n):
                    self.list_ref_alias(node.kids[i], i, len(frame))
                    if not self.match_pat(node.kids[i], elems[i], frame, targs):
                        return False
                return True
            if len(elems) < n:
                return False
            for i in range(node.a):
                self.list_ref_alias(node.kids[i], i, len(frame))
                if not self.match_pat(node.kids[i], elems[i], frame, targs):
                    return False
            var tail = len(elems) - (n - node.a)
            if node.b == 1:
                var mid = List[Int]()
                for i in range(node.a, tail):
                    mid.append(elems[i])
                frame.append(self.new_value(-7, 0, mid^))
            for i in range(node.a, n):
                var j = tail + (i - node.a)
                self.list_ref_alias(node.kids[i], j, len(frame))
                if not self.match_pat(node.kids[i], elems[j], frame, targs):
                    return False
            return True
        if node.kind == PK_AS:
            if not self.match_pat(node.kids[0], val, frame, targs):
                return False
            self.stats[STAT_AS] += 1
            if node.push:
                frame.append(val)
            return True
        if node.kind == PK_CASE:
            if self.vtag[val] != -6:
                raise Error("evaluator: a case pattern on another value")
            self.stats[STAT_SUM] += 1
            if node.b <= -7:  # (a pat_arity mutant)
                return False
            if not has(node.fields, self.vint[val]):
                return False
            for i in range(len(node.kids)):
                ref kid = self.pats[node.kids[i]]
                if self.vtag[self.vkids[val][i]] == -4:
                    self.stats[STAT_UNION_OPT] += 1
                if kid.kind == PK_REF and kid.push and kid.a >= 0:
                    # (`ref bN` into a place's payload: its slot, next)
                    self.aliases += [len(frame), kid.a, i]
                if not self.match_pat(
                    node.kids[i], self.vkids[val][i], frame, targs
                ):
                    return False
            return True
        if node.kind == PK_LIT:
            return self.vint[val] == self.literal_values[node.a]
        if node.kind == PK_OR:
            var x = self.vint[val]
            return (
                x == self.literal_values[node.a]
                or x == self.literal_values[node.b]
            )
        if node.kind == PK_EQ:
            var y = self.vint[self.eval(node.a, frame, targs)]
            return self.vint[val] == y
        # PK_STRUCT (fields) or PK_TUPLE (elements)
        if node.kind == PK_STRUCT and node.a == 1:
            self.stats[STAT_INIT_PAT] += 1
        for i in range(len(node.kids)):
            var f = node.fields[i] if node.kind == PK_STRUCT else i
            ref kid = self.pats[node.kids[i]]
            if kid.kind == PK_REF and kid.push and kid.a >= 0:
                # (`ref bN` into an Optional field's payload: its slot,
                # next)
                self.aliases += [len(frame), kid.a, f]
            if not self.match_pat(
                node.kids[i], self.vkids[val][f], frame, targs
            ):
                return False
        return True

    def list_ref_alias(mut self, k: Int, j: Int, slot: Int):
        """For element pattern k of a list pattern on a list place, a `ref
        bN` (its place in PatNode.a), matched against element j: bN's slot
        (the next) refers to that element, which no write moves while it's
        in scope (the list is frozen)."""
        ref kid = self.pats[k]
        if kid.kind == PK_REF and kid.push and kid.a >= 0:
            self.stats[STAT_LIST_REF] += 1
            self.aliases += [slot, kid.a, j]

    def run_clauses(
        mut self,
        cs: Int,
        mut frame: List[Int],
        targs: List[Int],
        subject: Int = -1,
    ) raises -> Bool:
        """Whether the clauses of set cs all hold, left to right (a
        `match`'s case against its subject's value); the bindings of those
        that held are on the frame."""
        for c in self.csets[cs].copy():
            var cl = self.clauses[c].copy()
            if cl.kind == CL_BOOL:
                if not self.condition(cl.op, cl.l, cl.r, frame, targs):
                    return False
                continue
            var val = subject
            if cl.subj >= 0:
                val = frame[cl.subj]
                if val < 0:
                    raise Error("evaluator: match of a moved variable")
            elif len(cl.sexprs) > 0:
                var moved = List[Int]()
                var vals = List[Int]()
                for e in cl.sexprs:
                    vals.append(self.eval_arg(e, frame, targs, moved))
                for v in moved:
                    frame[v] = -1
                if self.pats[cl.l].kind == PK_TUPLE:
                    val = self.new_value(-5, 0, vals^)
                else:
                    val = vals[0]
            if self.vtag[val] == -6 and (
                cl.subj >= 0
                or (
                    len(cl.sexprs) == 1
                    and self.exprs[cl.sexprs[0]].kind == E_FIELD
                )
            ):
                self.stats[STAT_SUM_PLACE] += 1
            if not self.match_pat(cl.l, val, frame, targs):
                return False
            self.stats[STAT_PATTERN] += 1
        return True

    def try_part(
        mut self, s: Int, mut frame: List[Int], targs: List[Int]
    ) raises -> Int:
        """A `try` statement s without its `finally`: the body, then the
        first handler for the error's type, with it bound (an error from
        the handler goes on); or, if the body finished without an exit,
        the `else` clause (likewise)."""
        var n = len(frame)
        var na = len(self.aliases)
        var sig = SIG_NONE
        var finished = False
        try:
            sig = self.exec_block(self.stmts[s].body.copy(), frame, targs)
            finished = True
        except err:
            if String(err) != "RAISE":
                raise err^
            # (the payload names of patterns the error left are gone)
            self.aliases.resize(na, 0)
        if finished:
            if sig != SIG_NONE:
                return sig
            for h in self.stmts[s].orelse.copy():
                if self.stmts[h].target == H_ELSE:
                    self.stats[STAT_ELSE] += 1
                    return self.exec_block(
                        self.stmts[h].body.copy(), frame, targs
                    )
            return SIG_NONE
        # (the try body's locals are gone)
        while len(frame) > n:
            _ = frame.pop()
        var t = self.err_type
        var v = self.err_value
        for h in self.stmts[s].orelse.copy():
            var ht = self.stmts[h].target
            if ht != t and ht != -1:
                continue
            self.stats[STAT_CATCH] += 1
            if is_eoe(ht):
                self.stats[STAT_OPT_CAUGHT] += 1
            if ht != -1 or self.stmts[h].e2 == 1:
                frame.append(v)
            var hsig = self.exec_block(self.stmts[h].body.copy(), frame, targs)
            while len(frame) > n:
                _ = frame.pop()
            return hsig
        raise Error("evaluator: an uncaught error type in a try")

    def exec(
        mut self, s: Int, mut frame: List[Int], targs: List[Int]
    ) raises -> Int:
        """What s did: SIG_NONE, SIG_RETURN (the value is in ret_value),
        SIG_BREAK or SIG_CONTINUE."""
        self.steps += 1
        if self.steps > STEP_LIMIT:
            raise Error("STEP_LIMIT")
        var kind = self.stmts[s].kind
        var e = self.stmts[s].e
        if kind == S_VAR:
            if e >= 0 and self.exprs[e].kind == E_SLICE:
                self.stats[STAT_SPAN_LOCAL] += 1  # (a Span local)
            # (`var x: T` starts moved)
            frame.append(self.eval(e, frame, targs) if e >= 0 else -1)
        elif kind == S_ASSIGN:
            self.stats[STAT_ASSIGN] += 1
            self.count_refs(self.stmts[s].target)
            var v = self.eval(e, frame, targs)
            self.write_place(self.stmts[s].target, v, frame)
        elif kind == S_VSET:
            var moved = List[Int]()
            var x = self.eval_arg(e, frame, targs, moved)
            for v in moved:
                frame[v] = -1
            frame[self.stmts[s].target] = self.new_value(
                -3, self.stmts[s].a, [x]
            )
        elif kind == S_ISA:
            self.stats[STAT_VARIANT] += 1
            var x = self.eval(e, frame, targs)
            if self.vint[x] == self.stmts[s].a:
                return self.exec_block(self.stmts[s].body.copy(), frame, targs)
            return self.exec_block(self.stmts[s].orelse.copy(), frame, targs)
        elif kind == S_IFSOME:
            self.stats[STAT_IF_SOME] += 1
            var x = self.eval(e, frame, targs)
            if self.vtag[x] != -4:
                raise Error("evaluator: `if o:` of a non-Optional")
            if self.vint[x] == 1:
                return self.exec_block(self.stmts[s].body.copy(), frame, targs)
            return self.exec_block(self.stmts[s].orelse.copy(), frame, targs)
        elif kind == S_EXPR:
            if self.exprs[e].kind == E_MOVE:  # `_ = x^` keeps x alive
                self.stats[STAT_MOVE] += 1
                return SIG_NONE
            _ = self.eval(e, frame, targs)
        elif kind == S_USE:
            var n = len(frame)
            for st in self.stmts[s].body.copy():
                var sig = self.exec(st, frame, targs)
                if sig != SIG_NONE:
                    return sig
            if self.stmts[s].target == 1:  # (a try body with nothing to catch)
                while len(frame) > n:
                    _ = frame.pop()
        elif kind == S_RETURN:
            self.stats[STAT_RETURN] += 1
            self.ret_value = self.eval(e, frame, targs)
            return SIG_RETURN
        elif kind == S_REF:  # (another spelling of a place)
            if self.stmts[s].a == 7:
                self.stats[STAT_ELEM_REF] += 1
            else:
                self.stats[
                    STAT_REF if self.stmts[s].a == 0 else STAT_HOLDER
                ] += 1
            if self.stmts[s].a >= 3:
                self.stats[STAT_HOLD_FN] += 1
        elif kind == S_HSET:  # (the place stays)
            self.stats[STAT_HSET] += 1
        elif kind == S_RAISE:
            self.stats[STAT_RAISE] += 1
            var slot = self.stmts[s].target
            if slot >= 0:  # `raise eN^`: the handler's error, as its type
                self.stats[STAT_RERAISE] += 1
                self.err_type = self.stmts[s].a
                self.err_value = frame[slot]
                raise Error("RAISE")
            var code = self.eval(e, frame, targs)
            var kids: List[Int] = [code]
            if self.stmts[s].e2 >= 0:  # (X2's value)
                self.stats[STAT_CARRY] += 1
                var moved = List[Int]()
                kids.append(
                    self.eval_arg(self.stmts[s].e2, frame, targs, moved)
                )
                for v in moved:
                    frame[v] = -1
            self.err_type = self.stmts[s].a
            self.err_value = self.new_value(-3, 0, kids^)
            raise Error("RAISE")
        elif kind == S_TRY:
            var n = len(frame)
            var fin = -1
            for h in self.stmts[s].orelse:
                if self.stmts[h].target == H_FINALLY:
                    fin = h
            var sig: Int
            try:
                sig = self.try_part(s, frame, targs)
            except err:
                if fin < 0 or String(err) != "RAISE":
                    raise err^
                # (`finally` runs, then the error goes on; an exit in it
                # drops the error)
                while len(frame) > n:
                    _ = frame.pop()
                var t = self.err_type
                var v = self.err_value
                self.stats[STAT_FINALLY] += 1
                var fsig = self.exec_block(
                    self.stmts[fin].body.copy(), frame, targs
                )
                if fsig != SIG_NONE:
                    return fsig
                self.err_type = t
                self.err_value = v
                raise err^
            while len(frame) > n:
                _ = frame.pop()
            if fin >= 0:
                # (a pending return's value survives calls in it)
                var ret = self.ret_value
                self.stats[STAT_FINALLY] += 1
                var fsig = self.exec_block(
                    self.stmts[fin].body.copy(), frame, targs
                )
                if fsig != SIG_NONE:
                    return fsig
                self.ret_value = ret
            return sig
        elif kind == S_BREAK:
            self.stats[STAT_BREAK] += 1
            return SIG_BREAK
        elif kind == S_CONTINUE:
            self.stats[STAT_BREAK] += 1
            return SIG_CONTINUE
        elif kind == S_CMATCH and self.stmts[s].target == 1:
            self.stats[STAT_TMATCH] += 1
            var t = self.subst(self.stmts[s].e2, targs)
            for c in self.stmts[s].body.copy():
                ref cs = self.stmts[c]
                if cs.a == 0 or cs.e2 == t:
                    return self.exec_block(cs.body.copy(), frame, targs)
        elif kind == S_CMATCH:
            self.stats[STAT_CMATCH] += 1
            var x = (
                self.vint[self.eval(self.stmts[s].e, frame, targs)]
                + self.stmts[s].a
            )
            for c in self.stmts[s].body.copy():
                ref cs = self.stmts[c]
                if cs.a == 0 or cs.target == x or (cs.a == 2 and cs.e2 == x):
                    return self.exec_block(cs.body.copy(), frame, targs)
        elif kind == S_CIF:
            self.stats[STAT_CIF] += 1
            var key = self.stmts[s].a
            var k = key % 4096 - 2048
            var rest = key // 4096
            var c = rest % 4096 - 2048
            var p = rest // 4096 // 2
            var ge = (rest // 4096) % 2 == 1
            var n = self.tid[targs[p]]
            if Self.prop_holds(n, Prop(c, ge, k, 0)):
                return self.exec_block(self.stmts[s].body.copy(), frame, targs)
            return self.exec_block(self.stmts[s].orelse.copy(), frame, targs)
        elif kind == S_MATCH:
            self.stats[STAT_MATCH] += 1
            var val: Int
            if self.stmts[s].target >= 0:
                val = frame[self.stmts[s].target]
                if val < 0:
                    raise Error("evaluator: match of a moved variable")
                if self.vtag[val] == -4:
                    self.stats[STAT_OPT_VAR] += 1
            else:
                var moved = List[Int]()
                val = self.eval_arg(e, frame, targs, moved)
                for v in moved:
                    frame[v] = -1
            if self.vtag[val] == -6 and (
                self.stmts[s].target >= 0 or self.exprs[e].kind == E_FIELD
            ):
                self.stats[STAT_SUM_PLACE] += 1
            if (
                self.vtag[val] == -7
                and self.stmts[s].target < 0
                and self.exprs[e].kind == E_FIELD
            ):
                self.stats[STAT_LIST_FIELD] += 1
            for c in self.stmts[s].body.copy():
                var n = len(frame)
                var na = len(self.aliases)
                try:
                    if self.run_clauses(self.stmts[c].a, frame, targs, val):
                        var sig = self.exec_block(
                            self.stmts[c].body.copy(), frame, targs
                        )
                        while len(frame) > n:
                            _ = frame.pop()
                        self.aliases.resize(na, 0)
                        return sig
                except err:
                    self.aliases.resize(na, 0)
                    raise err^
                self.aliases.resize(na, 0)
                while len(frame) > n:
                    _ = frame.pop()
        elif kind == S_IFC:
            self.stats[STAT_MATCH] += 1
            var n = len(frame)
            var na = len(self.aliases)
            try:
                if self.run_clauses(self.stmts[s].a, frame, targs):
                    var sig = self.exec_block(
                        self.stmts[s].body.copy(), frame, targs
                    )
                    while len(frame) > n:
                        _ = frame.pop()
                    self.aliases.resize(na, 0)
                    return sig
            except err:
                self.aliases.resize(na, 0)
                raise err^
            self.aliases.resize(na, 0)
            while len(frame) > n:
                _ = frame.pop()
            return self.exec_block(self.stmts[s].orelse.copy(), frame, targs)
        elif kind == S_GUARD or kind == S_DESTR:
            self.stats[STAT_MATCH] += Int(kind == S_GUARD)
            var n = len(frame)
            if self.run_clauses(self.stmts[s].a, frame, targs):
                return SIG_NONE  # (the bindings stay on the frame)
            if kind == S_DESTR:
                raise Error("evaluator: a destructuring that didn't match")
            while len(frame) > n:
                _ = frame.pop()
            self.stats[STAT_GUARD] += 1
            var sig = self.exec_block(self.stmts[s].orelse.copy(), frame, targs)
            if sig == SIG_NONE:
                raise Error("evaluator: a guard's else fell through")
            return sig
        elif kind == S_IF:
            if self.condition(
                self.stmts[s].a, e, self.stmts[s].e2, frame, targs
            ):
                return self.exec_block(self.stmts[s].body.copy(), frame, targs)
            return self.exec_block(self.stmts[s].orelse.copy(), frame, targs)
        elif self.stmts[s].target == 3:
            # `for bN in o`: o's payload, if any, a value of its own
            var moved = List[Int]()
            var o = self.eval_arg(e, frame, targs, moved)
            for v in moved:
                frame[v] = -1
            if self.vtag[o] != -4:
                raise Error("evaluator: `for` over a non-Optional")
            if self.vint[o] == 1:
                self.stats[STAT_OPT_FOR] += 1
                frame.append(self.vkids[o][0])
                var sig = self.exec_block(
                    self.stmts[s].body.copy(), frame, targs
                )
                _ = frame.pop()
                if sig == SIG_RETURN:
                    return SIG_RETURN
        elif self.stmts[s].target == 4:
            # `for bN in l`: in place, bN refers to l's element (a list
            # loop alias, which `for ref` writes through), the length
            # taken at the start (l is frozen: the body only assigns
            # elements); `for var bN`, and a temporary's, copies
            var place = self.stmts[s].e2 == 1
            var l: Int
            if place:
                l = self.read_place(e, frame)
            else:
                var moved = List[Int]()
                l = self.eval_arg(e, frame, targs, moved)
                for v in moved:
                    frame[v] = -1
            if self.vtag[l] != -7:
                raise Error("evaluator: `for` over a non-list")
            var aliased = place and self.stmts[s].a != 2
            var body = self.stmts[s].body.copy()
            for i in range(len(self.vkids[l])):
                if place:
                    l = self.read_place(e, frame)
                    self.stats[STAT_LIST_FOR] += 1
                var slot = len(frame)
                frame.append(self.vkids[l][i])
                var na = len(self.aliases)
                var nl = len(self.loop_aliases)
                if aliased:
                    self.aliases += [slot, e, i]
                    self.loop_aliases += [slot, e, i]
                var sig: Int
                try:
                    sig = self.exec_block(body, frame, targs)
                except err:
                    # (a raise leaves the loop: its names go out of scope)
                    self.aliases.resize(na, 0)
                    self.loop_aliases.resize(nl, 0)
                    raise err^
                self.aliases.resize(na, 0)
                self.loop_aliases.resize(nl, 0)
                _ = frame.pop()
                if sig == SIG_RETURN:
                    return SIG_RETURN
                if sig == SIG_BREAK:
                    break
        elif self.stmts[s].target == 2:
            # `while case`: the test, then the counter incremented, then the
            # body; the `else` when the test fails (not after a `break`)
            var body = self.stmts[s].body.copy()
            var slot = len(frame)
            frame.append(self.new_int(0))
            var i = 0
            while True:
                frame[slot] = self.new_int(i)
                var n = len(frame)
                if not self.run_clauses(self.stmts[s].e, frame, targs):
                    while len(frame) > slot:
                        _ = frame.pop()
                    return self.exec_block(
                        self.stmts[s].orelse.copy(), frame, targs
                    )
                if i > self.stmts[s].a:
                    raise Error("evaluator: a `while case` didn't stop")
                self.stats[STAT_WCASE] += 1
                if self.clauses[self.csets[self.stmts[s].e][0]].subj >= 0:
                    self.stats[STAT_WCASE_VAR] += 1
                i += 1
                frame[slot] = self.new_int(i)
                var sig = self.exec_block(body, frame, targs)
                while len(frame) > n:
                    _ = frame.pop()
                if sig == SIG_RETURN:
                    return SIG_RETURN
                if sig == SIG_BREAK:
                    break
            _ = frame.pop()
        else:
            var body = self.stmts[s].body.copy()
            # (a `while` loop's counter is incremented first)
            var first = 1 if self.stmts[s].target == 1 else 0
            var count = self.stmts[s].a
            if e >= 0:  # (`range(len(l))`)
                count = self.vint[self.eval(e, frame, targs)]
            for i in range(count):
                self.stats[STAT_LOOP] += 1
                if e >= 0:
                    self.stats[STAT_RANGE_LEN] += 1
                frame.append(self.new_int(i + first))
                var sig = self.exec_block(body, frame, targs)
                _ = frame.pop()
                if sig == SIG_RETURN:
                    return SIG_RETURN
                if sig == SIG_BREAK:
                    break
        return SIG_NONE

    def call_method(
        mut self,
        m: Int,
        recv_ty: Int,
        mut frame: List[Int],
        m_targs: List[Int] = [],
    ) raises -> Int:
        """Static dispatch on the receiver's type, resolved: the struct's
        own body, its implementation, or the trait's default. m_targs is
        a generic method's [U]."""
        if self.tkind[recv_ty] == INT:
            # (the SIMD extension's body: Int + c, after self += c2)
            self.stats[STAT_SIMD] += 1
            var cs = self.simd_c[m].copy()
            var x = self.vint[frame[0]]
            if self.methods[m].self_conv == CONV_MUT:
                x = x + cs[1]
                frame[0] = self.new_int(x)
            return self.new_int(x + cs[0])
        if self.tkind[recv_ty] != STRUCT:
            raise Error("evaluator: receiver type not resolved")
        var s = self.tid[recv_ty]
        var targs = List[Int]()
        if self.structs[s].generic or self.structs[s].valued:
            targs.append(self.targ[recv_ty])
        if len(m_targs) > 0:
            if len(targs) == 0:
                targs.append(self.int_ty)  # (PARAM 0 isn't used)
            targs += m_targs.copy()
        if self.methods[m].struct_id >= 0:
            self.stats[STAT_OWN] += 1
            if len(self.methods[m].kwhere) > 0:
                self.stats[STAT_KWHERE] += 1
            if self.structs[self.methods[m].struct_id].own_ext:
                self.stats[STAT_EXT] += 1
            return self.run_raising(
                self.methods[m].body, frame, targs, self.methods[m].raise_ty
            )
        if self.methods[m].is_static:
            self.stats[STAT_STATIC] += 1
        var i = index_of(self.structs[s].impl_methods, m)
        if i >= 0 and self.is_gated(s, m):
            self.stats[STAT_WHERE] += 1
        if i >= 0 and self.ext_block(s, m) >= 0:
            self.stats[STAT_EXT] += 1
        if i >= 0:
            self.stats[
                STAT_OVERRIDE if self.methods[m].has_default else STAT_REQUIRED
            ] += 1
            return self.run_raising(
                self.structs[s].impl_bodies[i],
                frame,
                targs,
                self.impl_raise(s, m),
            )
        self.stats[STAT_DEFAULT] += 1
        var d_targs: List[Int] = [recv_ty]
        d_targs += m_targs.copy()
        return self.run_raising(
            self.methods[m].body, frame, d_targs, self.methods[m].raise_ty
        )

    def run_raising(
        mut self, b: Int, mut frame: List[Int], targs: List[Int], r: Int
    ) raises -> Int:
        """Runs a method's body b, which raises r (FnDecl.raise_ty): an
        error leaving a `raises` one is an Error."""
        try:
            return self.run_body(b, frame, targs)
        except err:
            if String(err) == "RAISE":
                self.stats[STAT_RAISING_METHOD] += 1
                if r == -2:
                    self.err_type = -2
            raise err^

    def k_value(mut self, ty: Int, t: Int) raises -> Int:
        var s = self.tid[ty]
        var i = index_of(self.structs[s].k_traits, t)
        if i < 0:
            raise Error("evaluator: missing K")
        var v = self.structs[s].k_values[i]
        var source = self.structs[s].k_sources[i]
        if source >= 0:
            self.stats[STAT_K_SOURCE] += 1
            v += self.k_value(self.targ[ty], source)
        elif source == -2:  # `Self.n + v`
            self.stats[STAT_VALUE] += 1
            v += self.tid[self.targ[ty]]
        return v

    # ---- printing

    def block_text(self, stmts: List[Int], indent: String) -> String:
        if len(stmts) == 0:
            return String(indent, "pass\n")
        var s = String()
        for st in stmts:
            s += self.stmt_text(st, indent)
        return s^

    def stmt_text(self, st: Int, indent: String) -> String:
        var text = self.stmt_lines(st, indent)
        if has(self.marked_stmts, st):
            return text.replace("\n", String(MARK, "\n"))
        return text^

    def pat_text(self, p: Int) -> String:
        ref node = self.pats[p]
        if node.kind == PK_WILD:
            if node.b == -9:  # (an init_pat mutant's `{f0 = _}` on an Int)
                return node.name.copy()
            return "_"
        if node.kind == PK_BIND:
            return node.name.copy()
        if node.kind == PK_VAR:
            return String("var ", node.name)
        if node.kind == PK_REF:
            return String("ref ", node.name)
        if node.kind == PK_NONE:
            return String(".", node.name)
        if node.kind == PK_SOME:
            return String(".", node.name, "(", self.pat_text(node.kids[0]), ")")
        if node.kind == PK_AS:
            return String(self.pat_text(node.kids[0]), " as ", node.name)
        if node.kind == PK_LIST:
            var ps = List[String]()
            for k in node.kids:
                ps.append(self.pat_text(k))
            if node.a >= 0:
                var star = String("*_")
                if node.b == 1:
                    star = String("*", self.pats[node.fields[0]].name)
                ps.insert(node.a, star^)
                if node.b == -11:  # (a list_star mutant: another star)
                    if node.a > 0:
                        ps.insert(0, "*_")
                    else:
                        ps.append("*_")
                    return String(MARK, "[", ", ".join(ps), "]")
            return String("[", ", ".join(ps), "]")
        if node.kind == PK_CASE:
            var t = self.tid[node.ty]
            var alts = List[String]()
            for i in range(len(node.fields)):
                var name = node.name.copy() if i == 0 else self.case_name(
                    t, node.fields[i]
                )
                var text = String(".", name)
                if not self.sum_enum[t] or node.b == -8:
                    var ps = List[String]()
                    for k in node.kids:
                        ps.append(self.pat_text(k))
                    if node.b == -7:
                        _ = ps.pop()
                    elif node.b == -8 and not self.sum_enum[t]:
                        ps.append("_")
                    text += String("(", ", ".join(ps), ")")
                alts.append(text^)
            return String(" | ").join(alts)
        if node.kind == PK_LIT:
            return self.literals[node.a].copy()
        if node.kind == PK_OR:
            return String(self.literals[node.a], " | ", self.literals[node.b])
        if node.kind == PK_EQ:
            return String("== ", self.exprs[node.a].text)
        var brace = node.kind == PK_STRUCT and node.a == 1
        var parts = List[String]()
        for i in range(len(node.kids)):
            var kid = self.pat_text(node.kids[i])
            if node.kind == PK_STRUCT and not (brace and node.b == -9):
                # (`f= == e`: `f=== e` doesn't parse)
                var eq = " " if self.pats[node.kids[i]].kind == PK_EQ else ""
                var field = self.field_name(node.ty, node.fields[i])
                if node.b == -7 and i == 0:  # (a pat_field mutant)
                    field = "z"
                if brace:
                    kid = String(field, " = ", kid)
                else:
                    kid = String(field, "=", eq, kid)
            parts.append(kid^)
        if brace and node.b == -10:  # (an init_pat mutant: a field twice)
            parts.insert(
                1, String(self.field_name(node.ty, node.fields[0]), " = _")
            )
        var inner = String(", ").join(parts)
        if brace:
            # (a mark the head carried goes before the brace)
            var mark = String()
            if MARK in node.name:
                mark = String(MARK)
            elif MARK_NEAR in node.name:
                mark = String(MARK_NEAR)
            return String(mark, "{", inner, "}")
        if node.kind == PK_STRUCT:
            return String(node.name, "(", inner, ")")
        return String("(", inner, ")")

    def bool_text(self, c: Int) -> String:
        var ops = materialize[CMP_OPS]()
        ref cl = self.clauses[c]
        return String(
            self.exprs[cl.l].text, " ", ops[cl.op], " ", self.exprs[cl.r].text
        )

    def clauses_text(self, cs: Int) -> String:
        """The clauses of set cs, separated by `; `."""
        var parts = List[String]()
        for c in self.csets[cs]:
            ref cl = self.clauses[c]
            if cl.kind == CL_BOOL:
                parts.append(self.bool_text(c))
                continue
            var text = String("case ", self.pat_text(cl.l))
            if cl.subj >= 0:
                text += String(" = ", cl.text)
            elif len(cl.sexprs) > 0:
                var es = List[String]()
                for e in cl.sexprs:
                    es.append(self.exprs[e].text)
                var subject = String(", ").join(es)
                if self.pats[cl.l].kind == PK_TUPLE:
                    subject = String("(", subject, ")")
                text += String(" = ", subject)
            parts.append(text^)
        return String("; ").join(parts)

    def stmt_lines(self, st: Int, indent: String) -> String:
        ref s = self.stmts[st]
        if s.kind == S_VAR and s.e < 0:
            return String(indent, "var ", s.name, "\n")
        if s.kind == S_VAR:
            if s.a == 1:  # (`var vN: B = a`, converted)
                return String(
                    indent,
                    "var ",
                    s.name,
                    ": ",
                    self.ty_str(s.e2, [], -1),
                    " = ",
                    self.exprs[s.e].text,
                    "\n",
                )
            return String(
                indent, "var ", s.name, " = ", self.exprs[s.e].text, "\n"
            )
        if s.kind == S_ASSIGN:
            return String(
                indent,
                self.exprs[s.target].text,
                " = ",
                self.exprs[s.e].text,
                "\n",
            )
        if s.kind == S_EXPR:
            if s.a == 1:  # (an `append`, which returns nothing)
                return String(indent, self.exprs[s.e].text, "\n")
            return String(indent, "_ = ", self.exprs[s.e].text, "\n")
        if s.kind == S_VSET:
            return String(indent, s.name, "(", self.exprs[s.e].text, ")\n")
        if s.kind == S_IFSOME:
            var inner = String(indent, "    ")
            var cond = materialize[IFSOME_TEXTS]()[s.a].replace(
                "{}", self.exprs[s.e].text
            )
            var text = String(indent, "if ", cond, ":\n")
            if s.a >= IFSOME_POS:
                text += self.block_text(s.orelse, inner)
                text += String(indent, "else:\n")
                text += self.block_text(s.body, inner)
            else:
                text += self.block_text(s.body, inner)
                text += String(indent, "else:\n")
                text += self.block_text(s.orelse, inner)
            return text^
        if s.kind == S_ISA:
            var inner = String(indent, "    ")
            var text = String(
                indent, "if ", self.exprs[s.e].text, ".isa[", s.name, "]():\n"
            )
            text += self.block_text(s.body, inner)
            text += String(indent, "else:\n")
            text += self.block_text(s.orelse, inner)
            return text^
        if s.kind == S_RETURN:
            var died = String(indent, "_died()\n") if s.a == 1 else String()
            if self.init_text:
                return String(
                    died,
                    indent,
                    "self = ",
                    self.exprs[s.e].text,
                    "\n",
                    indent,
                    "return\n",
                )
            return String(died, indent, "return ", self.exprs[s.e].text, "\n")
        if s.kind == S_REF:
            var x = self.exprs[s.e].text
            if s.a == 1:
                return String(
                    indent, "var ", s.name, " = H(Pointer(to=", x, "))\n"
                )
            if s.a == 2:
                return String(indent, "var ", s.name, " = ", x, "\n")
            if s.a == 3:
                return String(indent, "var ", s.name, " = hold(", x, ")\n")
            if s.a == 4:
                return String(indent, "var ", s.name, " = pass_h(", x, ")\n")
            if s.a == 5:
                return String(indent, "var ", s.name, " = HW(", x, ")\n")
            if s.a == 6:
                return String(indent, "var ", s.name, " = HW(hold(", x, "))\n")
            return String(
                indent, "ref ", s.name, " = ", self.exprs[s.e].text, "\n"
            )
        if s.kind == S_HSET:
            var x = self.exprs[s.e].text
            if s.a == 1:
                return String(indent, s.name, " = hold(", x, ")\n")
            return String(indent, s.name, " = ", x, "\n")
        if s.kind == S_RAISE:
            if s.target >= 0:  # (a re-raise; e2 = 1 for the mutant)
                return String(
                    indent,
                    "raise ",
                    s.name,
                    "^",
                    MARK if s.e2 == 1 else "",
                    "\n",
                )
            var val = String()
            if s.e2 >= 0:
                val = String(", ", self.exprs[s.e2].text)
            return String(
                indent, "raise X", s.a, "(", self.exprs[s.e].text, val, ")\n"
            )
        if s.kind == S_BREAK:
            return String(indent, "break\n")
        if s.kind == S_CONTINUE:
            return String(indent, "continue\n")
        if s.kind == S_USE:
            if s.e >= 0:
                return String(indent, "_use(", self.exprs[s.e].text, ")\n")
            var group = String()
            for st in s.body:
                group += self.stmt_text(st, indent)
            if len(s.body) == 0:
                # (an empty `try` body as a group; not `pass`, which a trait
                # method's default body can't have)
                group = String(indent, "_ = 0\n")
            return group^
        if s.kind == S_DESTR:
            ref cl = self.clauses[self.csets[s.a][0]]
            var names = List[String]()
            for k in self.pats[cl.l].kids:
                names.append(self.pats[k].name)
            var es = List[String]()
            for e in cl.sexprs:
                es.append(self.exprs[e].text)
            return String(
                indent,
                "var (",
                String(", ").join(names),
                ") = (",
                String(", ").join(es),
                ")\n",
            )
        var inner = String(indent, "    ")
        if s.kind == S_MATCH:
            var subject = (
                s.name.copy() if s.target >= 0 else self.exprs[s.e].text.copy()
            )
            var text = String(indent, "match ", subject, ":\n")
            for c in s.body:
                ref set = self.csets[self.stmts[c].a]
                var head = String(
                    "case ", self.pat_text(self.clauses[set[0]].l)
                )
                if len(set) > 1:  # (a guard)
                    head += String(" if ", self.bool_text(set[1]))
                text += String(inner, head, ":\n")
                text += self.block_text(
                    self.stmts[c].body, String(inner, "    ")
                )
            return text^
        if s.kind == S_IFC:
            var text = String(indent, "if ", self.clauses_text(s.a), ":\n")
            text += self.block_text(s.body, inner)
            if len(s.orelse) > 0:
                text += String(indent, "else:\n")
                text += self.block_text(s.orelse, inner)
            return text^
        if s.kind == S_GUARD:
            var text = String(
                indent, "guard ", self.clauses_text(s.a), " else:\n"
            )
            text += self.block_text(s.orelse, inner)
            return text^
        if s.kind == S_TRY:
            var text = String(indent, "try:", MARK if s.a == 1 else "", "\n")
            text += self.block_text(s.body, inner)
            for h in s.orelse:
                ref hs = self.stmts[h]
                var mark = MARK_NEAR if hs.a == 1 else ""
                if hs.target == H_ELSE:
                    text += String(indent, "else:\n")
                elif hs.target == H_FINALLY:
                    text += String(indent, "finally:\n")
                elif is_eoe(hs.target):
                    text += String(
                        indent,
                        "except EmptyOptionalError[",
                        self.ty_str(eoe_payload(hs.target), [], -1),
                        "] __as ",
                        hs.name,
                        ":",
                        mark,
                        "\n",
                    )
                elif hs.target >= 0:
                    text += String(
                        indent,
                        "except X",
                        hs.target,
                        " __as ",
                        hs.name,
                        ":",
                        mark,
                        "\n",
                    )
                elif hs.e2 == 1:
                    text += String(indent, "except ", hs.name, ":", mark, "\n")
                else:
                    text += String(indent, "except:", mark, "\n")
                text += self.block_text(hs.body, inner)
            return text^
        if s.kind == S_CMATCH:
            var text = String(indent, "comptime match ", s.name, ":\n")
            var inner2 = String(inner, "    ")
            for c in s.body:
                ref cs = self.stmts[c]
                var pat = String("_")
                if s.target == 1:
                    pat = cs.name.copy()  # (`== A`, a type case)
                elif cs.a >= 1:
                    pat = String(cs.target)
                if cs.a == 2:
                    pat += String(" | ", cs.e2)
                text += String(inner, "case ", pat, ":\n")
                text += self.block_text(cs.body, inner2)
            return text^
        if s.kind == S_CIF:
            var text = String(indent, "comptime if ", s.name, ":\n")
            text += self.block_text(s.body, inner)
            if len(s.orelse) > 0:
                text += String(indent, "else:\n")
                text += self.block_text(s.orelse, inner)
            return text^
        if s.kind == S_IF:
            var ops = materialize[CMP_OPS]()
            var text = String(
                indent,
                "if ",
                self.exprs[s.e].text,
                " ",
                ops[s.a],
                " ",
                self.exprs[s.e2].text,
                ":\n",
            )
            text += self.block_text(s.body, inner)
            text += String(indent, "else:\n")
            text += self.block_text(s.orelse, inner)
            return text^
        if s.target == 3 or s.target == 4:
            var text = String(
                indent, "for ", s.name, " in ", self.exprs[s.e].text, ":\n"
            )
            text += self.block_text(s.body, inner)
            return text^
        if s.target == 2:
            var text = String(indent, "var ", s.name, " = 0\n")
            text += String(indent, "while ", self.clauses_text(s.e), ":\n")
            text += String(inner, s.name, " = ", s.name, " + 1\n")
            for st in s.body:
                text += self.stmt_text(st, inner)
            if len(s.orelse) > 0:
                text += String(indent, "else:\n")
                text += self.block_text(s.orelse, inner)
            return text^
        if s.target == 1:
            var text = String(indent, "var ", s.name, " = 0\n")
            text += String(indent, "while ", s.name, " < ", s.a, ":\n")
            text += String(inner, s.name, " = ", s.name, " + 1\n")
            for st in s.body:
                text += self.stmt_text(st, inner)
            return text^
        var count = String(s.a) if s.e < 0 else self.exprs[s.e].text.copy()
        var text = String(indent, "for ", s.name, " in range(", count, "):\n")
        text += self.block_text(s.body, inner)
        return text^

    def body_text(self, b: Int, indent: String) -> String:
        ref body = self.bodies[b]
        var s = String()
        for st in body.stmts:
            s += self.stmt_text(st, indent)
        if body.died:
            s += String(indent, "_died()\n")
        if body.ret < 0:
            pass  # (it ends with a `comptime if` returning in each branch)
        elif self.init_text:
            s += String(indent, "self = ", self.exprs[body.ret].text, "\n")
        else:
            s += String(indent, "return ", self.exprs[body.ret].text, "\n")
        return s^

    def sig_text(
        self,
        m: Int,
        params: List[Int],
        ret: Int,
        names: List[String],
        self_print: Int,
        where_clause: String = "",
        raise_ty: Int = -9,
        defaults: List[Int] = [],
    ) -> String:
        """Method m's signature; it raises raise_ty (-9: as declared), with
        these defaults (by parameter, -1 for none)."""
        if self.methods[m].is_static:
            return String(
                "    @staticmethod\n    def ",
                self.methods[m].name,
                "(x: Int) -> ",
                self.ty_str(ret, names, self_print),
                where_clause,
                ":\n",
            )
        var prefixes = materialize[CONV_PREFIX]()
        var s = String("    def ", self.methods[m].name)
        var renamed = False
        if self.is_generic_method(m):
            var u = names[1] if len(names) > 1 else String("U")
            renamed = u != "U" and self.methods[m].mbound >= 0
            if self.is_both(m):
                s += String(
                    "[",
                    u,
                    ": Tr",
                    self.methods[m].mbound,
                    ", ",
                    names[2],
                    ": Int]",
                )
            elif self.methods[m].mvalue >= 0:
                s += String("[", u, ": Int]")
            else:
                s += String("[", u, ": Tr", self.methods[m].mbound, "]")
        s += String("(", prefixes[self.methods[m].self_conv], "self")
        for i in range(len(params)):
            s += String(
                ", ",
                prefixes[self.methods[m].convs[i]],
                "p",
                i,
                ": ",
                self.ty_str(params[i], names, self_print),
            )
            if i < len(defaults) and defaults[i] >= 0:
                s += String(" = ", self.exprs[defaults[i]].text)
        var r = self.methods[m].raise_ty if raise_ty == -9 else raise_ty
        s += String(
            ")",
            raises_text(r),
            " -> ",
            self.ty_str(ret, names, self_print),
            where_clause,
        )
        s += ":"
        if renamed:
            s += MARK_NEAR
        s += "\n"
        return s^

    def counted_text(self, st: Int, names: List[String]) -> String:
        """A counted struct's field-wise `__init__`, copy constructor (if
        `Copyable`) and `__deinit__`."""
        ref fields = self.structs[st].fields
        var s = String("\n    def __init__(out self")
        for f in range(len(fields)):
            s += String(", var f", f, ": ", self.ty_str(fields[f], names, -1))
        s += "):\n"
        for f in range(len(fields)):
            s += String("        self.f", f, " = f", f, "^\n")
        s += "        _born()\n"
        if self.structs[st].cap == CAP_C:
            s += "\n    def __init__(out self, *, copy: Self):\n"
            for f in range(len(fields)):
                var dot = "" if fields[f] == self.int_ty else ".copy()"
                s += String("        self.f", f, " = copy.f", f, dot, "\n")
            s += "        _born()\n"
        s += "\n    def __deinit__(deinit self):\n        _died()\n\n"
        return s^

    def declarations_text(mut self) -> String:
        var s = String()
        if self.exceptions:
            for k in range(N_ERR):
                s += String(
                    "struct X",
                    k,
                    "(Copyable, Writable):\n    var code: Int\n\n",
                    "    def __init__(out self, code: Int):\n",
                    "        self.code = code\n        _born()\n\n",
                    "    def __init__(out self, *, copy: Self):\n",
                    "        self.code = copy.code\n        _born()\n\n",
                    "    def __deinit__(deinit self):\n        _died()\n\n\n",
                )
            if self.carry_ty >= 0:
                # (Writable by hand: `val`'s type isn't)
                var t = self.ty_str(self.carry_ty, [], -1)
                s += String(
                    "struct X",
                    N_ERR,
                    "(Copyable, Writable):\n    var code: Int\n",
                    "    var val: ",
                    t,
                    "\n\n    def __init__(out self, code: Int, var val: ",
                    t,
                    "):\n",
                    "        self.code = code\n        self.val = val^\n",
                    "        _born()\n\n",
                    "    def __init__(out self, *, copy: Self):\n",
                    "        self.code = copy.code\n",
                    "        self.val = copy.val.copy()\n        _born()\n\n",
                    "    def write_to(self, mut writer: Some[Writer]):\n",
                    '        writer.write("X',
                    N_ERR,
                    '(", self.code, ")")\n\n',
                    "    def __deinit__(deinit self):\n        _died()\n\n\n",
                )
        var cap_names = materialize[CAP_NAMES]()
        for t in range(len(self.traits)):
            s += String("trait Tr", t, "(")
            ref parents = self.traits[t].parents
            if len(parents) == 0:
                s += String(cap_names[self.traits[t].cap], ", Deinitable")
            for i in range(len(parents)):
                if i > 0:
                    s += ", "
                s += String("Tr", parents[i])
            if self.traits[t].strengthens:
                s += ", ImplicitlyCopyable"
            s += "):\n"
            if self.traits[t].has_k:
                s += String("    comptime K", t, ": Int\n")
            if self.traits[t].assoc >= 0:
                s += String(
                    "    comptime E", t, ": Tr", self.traits[t].assoc, "\n"
                )
            for m in self.traits[t].methods:
                s += "\n"
                s += self.sig_text(
                    m,
                    self.methods[m].params,
                    self.methods[m].ret,
                    self.trait_names(m),
                    -1,
                    defaults=self.sig_dflts(m, -1),
                )
                if self.methods[m].body >= 0:
                    s += self.body_text(self.methods[m].body, "        ")
                else:
                    s += "        ...\n"
            s += "\n\n"
        s += self.simd_text()
        for st in range(len(self.structs)):
            var generic = self.structs[st].generic
            var valued = self.structs[st].valued
            var names = ["Self.T"] if generic else (
                ["Self.n"] if valued else List[String]()
            )
            var self_ty = self.self_type(st)
            var marked = st == self.mark_struct
            var counted = self.is_counted(st)
            var bindings = String()
            for i in range(len(self.structs[st].a_traits)):
                bindings += String(
                    "    comptime E",
                    self.structs[st].a_traits[i],
                    " = ",
                    self.ty_str(self.structs[st].a_types[i], names, self_ty),
                    "\n",
                )
            if st == self.alias_struct:
                self.alias_ty = self.alias_saved
                self.alias_text = self.alias_saved_text
            if not counted:
                s += "@fieldwise_init\n"
            s += String("struct ", self.structs[st].name)
            if generic:
                s += String("[T: Tr", self.structs[st].bound, "]")
            elif valued:
                s += "[n: Int]"
            s += String("(", cap_names[self.structs[st].cap])
            for t in self.structs[st].traits:
                if not has(self.structs[st].ext, t):
                    s += String(", Tr", t)
            if self.structs[st].cond >= 0:
                s += String(
                    ", Tr",
                    self.structs[st].cond,
                    " where conforms_to(T, Tr",
                    self.structs[st].cond_req,
                    ")",
                )
            s += ")"
            var sconds = List[String]()
            for pr in self.structs[st].swhere.copy():
                sconds.append(self.prop_text(pr, 0, ["n"]))
            if len(sconds) > 0:
                s += " where " + " and ".join(sconds)
            s += String(":", MARK if marked else "", "\n")
            for f in range(len(self.structs[st].fields)):
                s += String(
                    "    var f",
                    f,
                    ": ",
                    self.ty_str(self.structs[st].fields[f], names, -1),
                    MARK if marked and self.mark_fields else "",
                    "\n",
                )
            if counted:
                s += self.counted_text(st, names)
            for f in range(len(self.fns)):
                if self.fns[f].conv != st:
                    continue
                s += String(
                    "\n    @implicit\n    def __init__(out self, ",
                    "var " if self.fns[f].convs[0] == CONV_VAR else "",
                    "p0: ",
                    self.ty_str(self.fns[f].params[0], names, -1),
                    ")",
                    raises_text(self.fns[f].raise_ty),
                    ":\n",
                )
                self.init_text = True
                s += self.body_text(self.fns[f].body, "        ")
                self.init_text = False
            for i in range(len(self.structs[st].k_traits)):
                s += String(
                    "    comptime K",
                    self.structs[st].k_traits[i],
                    " = ",
                )
                if self.structs[st].k_sources[i] >= 0:
                    s += String(
                        "Self.T.K", self.structs[st].k_sources[i], " + "
                    )
                elif self.structs[st].k_sources[i] == -2:
                    s += "Self.n + "
                s += String("(", self.structs[st].k_values[i], ")\n")
            s += bindings
            for f in range(len(self.structs[st].fields)):
                if not self.muts[st][f]:
                    continue
                s += String(
                    "\n    def f",
                    f,
                    "_mut(mut self) -> ref[self.f",
                    f,
                    "] ",
                    self.ty_str(self.structs[st].fields[f], names, -1),
                    ":\n        return self.f",
                    f,
                    "\n",
                )
            for f in range(len(self.structs[st].fields)):
                if not self.structs[st].refs[f]:
                    continue
                var bad = self.bad_ref == st * 64 + f
                var origin = self.bad_origin if bad else String("self.f", f)
                var mark = MARK if bad else ""
                s += String(
                    "\n    def f",
                    f,
                    "_ref(ref self) -> ref[",
                    origin,
                    "] ",
                    self.ty_str(self.structs[st].fields[f], names, -1),
                    ":",
                    mark,
                    "\n        return self.f",
                    f,
                    mark,
                    "\n",
                )
            # (the implementations an extension gives go in its block)
            var ext_texts = List[String]()
            for _ in range(len(self.structs[st].ext)):
                ext_texts.append(String())
            var body_text = s^
            for i in range(len(self.structs[st].impl_methods)):
                var m = self.structs[st].impl_methods[i]
                var b = self.structs[st].impl_bodies[i]
                var args = self.impl_args(st, m)
                var params = self.subst_all(self.methods[m].params.copy(), args)
                var ret = self.subst(self.methods[m].ret, args)
                var block = self.ext_block(st, m)
                s = String()
                s += "\n"
                var where_clause = self.where_text(st, m)
                if self.bad_where == st * 64 + i:
                    where_clause = String(
                        " where conforms_to(Self.T, Tr", self.bad_where_req, ")"
                    )
                var sig = self.sig_text(
                    m,
                    params,
                    ret,
                    self.bodies[b].names,
                    self.bodies[b].self_print,
                    where_clause,
                    self.impl_raise(st, m),
                    self.sig_dflts(m, st),
                )
                if marked and i == self.mark_impl:
                    sig = sig.replace("\n", String(MARK, "\n"))
                s += sig
                s += self.body_text(b, "        ")
                if block >= 0:
                    ext_texts[block] += s
                else:
                    body_text += s
            var own_text = String()
            for m in self.structs[st].own.copy():
                var b = self.methods[m].body
                s = String()
                s += "\n"
                var conds = List[String]()
                var names = self.bodies[b].names.copy()
                var j = 0
                for pr in self.methods[m].vwhere.copy():
                    if m != self.sw_meth or j != self.sw_prop:
                        conds.append(self.prop_text(pr, 0, names))
                    j += 1
                for pr in self.methods[m].kwhere.copy():
                    if m != self.sw_meth or j != self.sw_prop:
                        conds.append(self.prop_text(pr, self.k_index(m), names))
                    j += 1
                if m in self.mrel:
                    conds.append(self.rel_text(m, names))
                var where_clause = String()
                if len(conds) > 0:
                    where_clause = " where " + " and ".join(conds)
                var sig = self.sig_text(
                    m,
                    self.methods[m].params,
                    self.methods[m].ret,
                    self.bodies[b].names,
                    self.bodies[b].self_print,
                    where_clause,
                    defaults=self.sig_dflts(m, -1),
                )
                if m == self.sw_meth:
                    sig = sig.replace("\n", String(MARK, "\n"))
                s += sig
                s += self.body_text(b, "        ")
                own_text += s
            s = body_text^
            if not self.structs[st].own_ext:
                s += own_text
            s += "\n\n"
            # extension blocks, one per conformance (`pass` if the struct's
            # body or another block has the implementations)
            for i in range(len(self.structs[st].ext)):
                s += String(
                    "__extension ",
                    self.structs[st].name,
                    "(Tr",
                    self.structs[st].ext[i],
                    "):",
                    MARK if marked else "",
                    "\n",
                )
                if ext_texts[i].byte_length() == 0:
                    s += "    pass\n"
                else:
                    s += ext_texts[i]
                s += "\n\n"
            if self.structs[st].own_ext and own_text.byte_length() > 0:
                s += String("__extension ", self.structs[st].name, ":\n")
                s += own_text
                s += "\n\n"
            self.alias_ty = -1
        var prefixes = materialize[CONV_PREFIX]()
        for f in range(len(self.fns)):
            if self.fns[f].conv >= 0:
                continue  # (in its struct)
            var fn_names = self.fn_names(f)
            ref fd = self.fns[f]
            s += String("def ", fd.name)
            if len(fd.bounds) > 0:
                s += "["
                for i in range(len(fd.bounds)):
                    if i > 0:
                        s += ", "
                    if fd.bounds[i] < 0:
                        s += String(fn_names[i], ": Int")
                    else:
                        s += String(fn_names[i], ": Tr", fd.bounds[i])
                s += "]"
            s += "("
            for i in range(len(fd.params)):
                if i > 0:
                    s += ", "
                if i == fd.kwonly:
                    s += "*, "
                s += String(
                    # (a Span parameter's mutability is its type's)
                    "" if self.tkind[fd.params[i]]
                    == SPAN else prefixes[fd.convs[i]],
                    "p",
                    i,
                    ": ",
                    self.ty_str(fd.params[i], fn_names, -1),
                )
                if fd.defaults[i] >= 0:
                    s += String(" = ", self.exprs[fd.defaults[i]].text)
                if i == fd.posonly - 1:
                    s += ", /"
            s += String(
                ")",
                raises_text(fd.raise_ty),
                " -> ",
                self.ty_str(fd.ret, fn_names, -1),
            )
            var conds = List[String]()
            for i in range(len(fd.wheres)):
                if fd.wheres[i] >= 0:
                    conds.append(
                        String(
                            "conforms_to(",
                            fn_names[i],
                            ", Tr",
                            fd.wheres[i],
                            ")",
                        )
                    )
            for i in range(len(fd.teq_x)):
                if fd.teq_x[i] >= 0:
                    var lhs = String(fn_names[i], ".E", fd.teq_x[i])
                    var rhs = self.ty_str(fd.teq_a[i], fn_names, -1)
                    if fd.teq_form[i] == 0:
                        conds.append(String(lhs, " == ", rhs))
                    else:
                        conds.append(String(rhs, " == ", lhs))
            var vi = index_of(fd.bounds, -1)
            var vwhere = fd.vwhere.copy()
            var asserts = fd.asserts.copy()
            var body = fd.body
            for j in range(len(vwhere)):
                # (MU_SWHERE: one a type in the signature needs left out)
                if f == self.sw_fn and j == self.sw_prop:
                    continue
                conds.append(self.prop_text(vwhere[j], vi, fn_names))
            if len(conds) > 0:
                s += " where " + " and ".join(conds)
            s += ":"
            if f == self.sw_fn or f == self.dup_fn:
                s += MARK
            if f == self.sw_near_fn:
                s += MARK_NEAR
            s += "\n"
            for pr in asserts:
                s += String(
                    "    comptime assert ",
                    self.prop_text(pr, vi, fn_names),
                    "\n",
                )
            s += self.body_text(body, "    ")
            s += "\n\n"
        for j in range(len(self.packs)):
            ref pd = self.packs[j]
            s += String(
                "def pk",
                j,
                "[*Ts: Tr",
                pd.bound,
                "](mut *args: *Ts) -> Int:\n" if pd.is_mut else "](*args: *Ts) -> Int:\n",
            )
            if pd.callee < 0:
                s += "    var t = 0\n"
                s += "    comptime for i in range(args.__len__()):\n"
                if pd.method < 0:
                    s += "        t = t * 7 + 1\n"
                else:
                    s += String(
                        "        t = t * 7 + args[i].",
                        self.methods[pd.method].name,
                        "(",
                        self.args_text(pd.margs, 0),
                        ")\n",
                    )
                s += "    return t\n\n\n"
            else:
                s += String("    return pk", pd.callee, "(")
                for i in range(len(pd.items)):
                    if i > 0:
                        s += ", "
                    if pd.items[i] < 0:
                        s += "*args"
                    else:
                        s += self.exprs[pd.items[i]].text
                s += ")\n\n\n"
        if self.holder:
            s += String(
                "@fieldwise_init\n",
                "struct H[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](\n",
                "    ImplicitlyCopyable\n",
                "):\n",
                "    var p: Pointer[Self.T, Self.o]\n\n\n",
                "def at[\n",
                "    mut: Bool, //, T: AnyType, o: Origin[mut=mut]\n",
                "](h: H[T, o]) -> ref[o] T:\n",
                "    return h.p[]\n\n\n",
                "def hold[\n",
                "    mut: Bool, //, T: AnyType, o: Origin[mut=mut]\n",
                "](ref[o] x: T) -> H[T, o]:\n",
                "    return H(Pointer(to=x))\n\n\n",
                "def pass_h[\n",
                "    mut: Bool, //, T: AnyType, o: Origin[mut=mut]\n",
                "](h: H[T, o]) -> H[T, o]:\n",
                "    return h\n\n\n",
                "@fieldwise_init\n",
                "struct HW[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](\n",
                "    ImplicitlyCopyable\n",
                "):\n",
                "    var h: H[Self.T, Self.o]\n\n\n",
            )
        for i in range(len(self.sums)):
            var bad = i == self.sum_bad
            var cap = self.sum_bad_cap if bad else self.sum_cap[i]
            if self.sum_enum[i]:
                s += String("__enum ", self.sum_name(i), ":\n")
            else:
                var conf = String()
                if cap == CAP_C:
                    conf = "(Copyable)"
                elif cap == CAP_IC:
                    conf = "(ImplicitlyCopyable)"
                s += String("__union ", self.sum_name(i), conf, ":\n")
            for c in range(len(self.sums[i])):
                # (the sum_cap mutant's cases with a payload less capable
                # than declared: Mojo reports the first)
                var less = False
                for t in self.sums[i][c]:
                    less = less or self.cap_of(t, []) < cap
                s += String(
                    "    ",
                    MARK if bad and less else "",
                    "case ",
                    self.case_name(i, c),
                )
                if not self.sum_enum[i]:
                    var ps = List[String]()
                    for t in self.sums[i][c]:
                        ps.append(self.ty_str(t, [], -1))
                    s += String("(", ", ".join(ps), ")")
                s += "\n"
            s += "\n\n"
        for j in range(len(self.union_k)):
            var bad = j == self.bad_union
            var k = lit(self.union_k[j])
            s += String(
                "def u",
                j,
                "[T: AnyType](ref p0: T, ref p1: T, p2: Int) -> ref[",
                "p0" if bad else "p0, p1",
                "] T:\n",
            )
            var mark = MARK if bad else ""
            if self.union_form[j] == 0:
                s += String(
                    "    if p2 < ",
                    k,
                    ":\n        return p0\n    return p1",
                    mark,
                    "\n\n\n",
                )
            else:
                s += String(
                    "    return p0 if p2 < ", k, " else p1", mark, "\n\n\n"
                )
        for i in range(len(self.entries)):
            s += String("def run_f", i, "(a: Int, b: Int, c: Int) -> Int:\n")
            s += self.body_text(self.entries[i], "    ")
            s += "\n\n"
        return s^


def lit(x: Int) -> String:
    return String(x) if x >= 0 else String("(", x, ")")


def resolve_values(
    mut data: ConjectureData, text: String, near: Bool, mut made: Bool
) raises -> String:
    """Spells each value argument `@@=<k>@@` as an expression equal to k
    (Mojo folds it), drawn per occurrence: `V[3]`, `V[(1 + 2)]`, ...; and
    `@@=n;c@@` as one equal to `n + c`: `V[n + 1]`, `V[1 + n]`, .... With
    near (the value_expr near miss), `@@=n;0@@` may be spelled `n * 1`,
    ... (marked, and made says so); else it's `n`."""
    var out = String()
    var rest = text
    while True:
        var found = rest.find("@@=")
        if not found:
            break
        var i = found.value()
        var j = rest.find("@@", i + 3).value()
        var inner = String(rest[byte = i + 3 : j])
        out += rest[byte=:i]
        var semi = inner.find(";")
        if semi:
            var name = String(inner[byte = : semi.value()])
            var c = Int(inner[byte = semi.value() + 1 :])
            out += spell_sym(data, name, c, near, made)
            var tail = String(rest[byte = j + 2 :])
            rest = tail^
            continue
        var k = Int(inner)
        var form = data.draw(integers(0, 3))
        if form == 0:
            out += String(k) if k >= 0 else String("(", k, ")")
        elif form == 1:
            var a = data.draw(integers(-3, 3))
            out += String("(", a, " + ", k - a, ")")
        elif form == 2:
            var a = data.draw(integers(0, 6))
            out += String("(", k + a, " - ", a, ")")
        else:
            out += String("(", k, " * 1)")
        var tail = String(rest[byte = j + 2 :])
        rest = tail^
    out += rest
    return out^


def spell_sym(
    mut data: ConjectureData, name: String, c: Int, near: Bool, mut made: Bool
) raises -> String:
    """An expression equal to `name + c`, for resolve_values."""
    if c == 0:
        if not near or data.draw(integers(0, 2)) > 0:
            return name
        made = True
        var forms: List[String] = [
            "{} + 0",
            "0 + {}",
            "{} * 1",
            "1 * {}",
            "{} - 0",
            "({} + 2) - 2",
            "2 + {} - 2",
        ]
        return String(
            MARK_NEAR, forms[pick(data, len(forms))].replace("{}", name)
        )
    var form = data.draw(integers(0, 3))
    if form == 0:
        return String(name, " + ", c) if c > 0 else String(name, " - ", -c)
    if form == 1:
        return String(lit(c), " + ", name)
    if form == 2:
        var a = data.draw(integers(1, 3))
        return String("(", name, " + ", a, ") + ", lit(c - a))
    return String(name, " - ", lit(-c))


def resolve_marks(text: String) -> String:
    """Moves each line's marks to a `# MUTANT` (or `# NEAR`) comment at
    its end."""
    var out = String()
    var lines = text.split("\n")
    for i in range(len(lines)):
        var line = String(lines[i])
        if i > 0:
            out += "\n"
        if MARK in line:
            out += String(line.replace(MARK, ""), "  # MUTANT")
        elif MARK_NEAR in line:
            out += String(line.replace(MARK_NEAR, ""), "  # NEAR")
        else:
            out += line
    return out^


def kinds_from_env(var_name: String, names: List[String]) raises -> List[Int]:
    """The kinds (mutation or near miss) the environment variable asks
    for: none if it's unset, every kind for 1 or `all`, else the kinds
    named (comma-separated)."""
    var spec = getenv(var_name)
    var out = List[Int]()
    if spec == "":
        return out^
    if spec == "1" or spec == "all":
        for k in range(len(names)):
            out.append(k)
        return out^
    for part in spec.split(","):
        var found = False
        for k in range(len(names)):
            if names[k] == String(part):
                out.append(k)
                found = True
        if not found:
            raise Error(String("unknown kind in ", var_name, ": ", part))
    return out^


def draw_program(
    mut data: ConjectureData, kinds: List[Int], near_kinds: List[Int]
) raises -> Tuple[String, String, String]:
    """The program, its compile-time twin, and the expected output; with
    mutation kinds, an ill-typed mutant (and no twin or output); with near
    miss kinds, a program with a near miss."""
    var p = Program()
    if len(kinds) > 0:
        p.mutant = kinds[pick(data, len(kinds))]
    if len(near_kinds) > 0:
        p.near = near_kinds[pick(data, len(near_kinds))]
    try:
        p.draw_declarations(data)
        p.draw_bodies(data)
        if p.mutant >= MU_MISSING:
            p.mutate_declarations(data)
    except e:
        # an expression whose `mut` places were taken by earlier arguments
        if String(e) == "STUCK":
            if getenv("DECL_FUZZ_STATS") != "":
                print("stuck")
            assume(False)
        raise e^
    if p.mutant >= 0:
        if getenv("DECL_FUZZ_STATS") != "":
            var names = materialize[MU_NAMES]()
            print(
                "mutant" if p.mutated else "unmutated",
                names[p.mutant],
                String("chances=", p.chances),
            )
        if not p.mutated:  # no chance was taken
            assume(False)
    # (spelling the value arguments may make a value_expr near miss)
    var decls = resolve_values(
        data, p.declarations_text(), p.near == NR_VALUE_EXPR, p.near_made
    )
    if p.near == NR_ASSOC and MARK_NEAR not in decls:
        p.near_made = False  # (the alias was never written)
    # (DECL_FUZZ_DUMP=<file>: the declarations, written before they're
    # evaluated, to see one the evaluator crashes on)
    var dump = getenv("DECL_FUZZ_DUMP")
    if dump != "":
        with open(dump, "w") as out:
            out.write(decls)
    if p.near >= 0:
        if getenv("DECL_FUZZ_STATS") != "":
            var names = materialize[NR_NAMES]()
            print(
                "near" if p.near_made else "no_near",
                names[p.near],
                String("chances=", p.chances),
            )
        if not p.near_made:
            assume(False)
    var arg_lists = List[List[Int]]()
    for _ in range(data.draw(integers(1, 3))):
        var args = List[Int]()
        for _ in range(3):
            if data.draw(booleans()):
                args.append(p.literal_values[pick(data, len(p.literal_values))])
            else:
                args.append(data.draw(integers(-20, 20)))
        arg_lists.append(args^)

    var program = String(PRELUDE_HEAD, RUN_TIME_RES, decls, "def main():\n")
    program += "    _ledger_init()\n"
    var comptime_program = String(
        PRELUDE_HEAD, COMPILE_TIME_RES, decls, "def main():\n"
    )
    var expected = String()
    for i in range(len(p.entries)):
        for j in range(len(arg_lists)):
            var args = String(
                "(",
                arg_lists[j][0],
                "), (",
                arg_lists[j][1],
                "), (",
                arg_lists[j][2],
                ")",
            )
            var hidden = args.replace("), (", ")), black_box((")
            program += String(
                '    print("c", ', i, ", run_f", i, "(", args, "))\n"
            )
            program += String("    _check(", i, ")\n")
            program += String(
                '    print("b", ',
                i,
                ", run_f",
                i,
                "(black_box(",
                hidden,
                ")))\n",
            )
            program += String("    _check(", i, ")\n")
            var name = String("k", i, "_", j)
            comptime_program += String(
                "    comptime ", name, " = run_f", i, "(", args, ")\n"
            )
            comptime_program += String('    print("c", ', i, ", ", name, ")\n")
            if p.mutant >= 0:
                continue  # not evaluated: it doesn't have a meaning
            var frame = List[Int]()
            for k in range(3):
                frame.append(p.new_int(arg_lists[j][k]))
            var v: Int
            try:
                v = p.vint[p.run_body(p.entries[i], frame, [])]
            except e:
                # (LITERAL: a comparison of literals whose result is
                # uncertain)
                if String(e) == "STEP_LIMIT" or String(e) == "LITERAL":
                    assume(False)
                # (a generator bug: the program follows the message)
                raise Error(String(e, "\n", program))
            expected += String("c ", i, " ", v, "\n")
            expected += String("b ", i, " ", v, "\n")
    if p.mutant >= 0:
        var names = materialize[MU_NAMES]()
        var text = String("# FM mutant: ", names[p.mutant], "\n", program)
        return (resolve_marks(text), String(), String())
    if p.near >= 0:
        var names = materialize[NR_NAMES]()
        var head = String("# FM near miss: ", names[p.near], "\n")
        program = resolve_marks(head + program)
        comptime_program = resolve_marks(head + comptime_program)
    if getenv("DECL_FUZZ_STATS") != "":
        var line = String("stats")
        var names = materialize[STAT_NAMES]()
        for i in range(N_STATS):
            line += String(" ", names[i], "=", p.stats[i])
        print(line)
    return (program^, comptime_program^, expected^)


def log_verdict(log: String, first: String) raises:
    """Appends a verdict's first line to a campaign's log (DECL_FUZZ_LOG;
    worker processes share it)."""
    with open(log, "a") as f:
        f.write(first, "\n")


def keep_case(log: String, suffix: String, first: String) raises -> String:
    """Logs a campaign's verdict that isn't OK, and makes a directory for
    its case in <log><suffix>/, which it returns."""
    log_verdict(log, first)
    var out = run(
        String(
            "mkdir -p ", log, suffix, " && mktemp -d ", log, suffix, "/XXXXXX"
        )
    )
    return String(out.strip())


def process_dir(work_dir: String) raises -> String:
    """A directory of this process's own in `work_dir` (worker processes)."""
    var dir = String(work_dir, "/p", external_call["getpid", Int32]())
    _ = run(String("mkdir -p ", dir))
    return dir^


def main() raises:
    var work_dir = (
        String(argv()[1]) if len(argv()) > 1 else "build/decl_fuzz_work"
    )
    var kinds = kinds_from_env("DECL_FUZZ_MUTANTS", materialize[MU_NAMES]())
    var near_kinds = kinds_from_env("DECL_FUZZ_NEAR", materialize[NR_NAMES]())
    if len(kinds) > 0 and len(near_kinds) > 0:
        raise Error("DECL_FUZZ_MUTANTS and DECL_FUZZ_NEAR exclude each other")
    var script = String(
        "examples/decl_fuzz/check_rejected.sh" if len(kinds)
        > 0 else "examples/decl_fuzz/build_and_compare.sh"
    )
    if len(argv()) > 2:
        script = String(argv()[2])
    _ = run(String("mkdir -p ", work_dir))

    var log = getenv("DECL_FUZZ_LOG")

    def differential(
        mut data: ConjectureData,
    ) raises {imm work_dir, imm script, imm kinds, imm near_kinds, imm log}:
        var programs: Tuple[String, String, String]
        try:
            programs = draw_program(data, kinds, near_kinds)
        except e:
            var msg = String(e)
            if log == "" or msg.startswith("proptest."):
                raise e^
            # a campaign: log the generator error and go on
            var first = String(msg.split("\n")[0])
            var bad = keep_case(log, ".bad", String("GEN_ERROR ", first))
            with open(String(bad, "/gen_error.txt"), "w") as f:
                f.write(msg)
            return
        var dir = process_dir(work_dir)
        with open(String(dir, "/program.mojo"), "w") as f:
            f.write(programs[0])
        with open(String(dir, "/comptime.mojo"), "w") as f:
            f.write(programs[1])
        with open(String(dir, "/expected.txt"), "w") as f:
            f.write(programs[2])
        var verdict = run(String("bash ", script, " ", dir, " 2>&1"))
        if log != "":
            # a campaign: log the verdict, keep the case unless it's OK,
            # and go on
            var first = String(verdict.split("\n")[0])
            if first == "OK":
                log_verdict(log, first)
            else:
                var bad = keep_case(
                    log,
                    ".known" if first.startswith("KNOWN")
                    or first.startswith("SKIP") else ".bad",
                    first,
                )
                _ = run(String("cp ", dir, "/*.mojo ", dir, "/*.txt ", bad))
                with open(String(bad, "/verdict.txt"), "w") as f:
                    f.write(verdict)
            return
        if (
            not verdict.startswith("OK")
            and not verdict.startswith("KNOWN")
            and not verdict.startswith("SKIP")
        ):
            data.note(programs[0])
            data.note(verdict)
            for name in ["program.mojo", "comptime.mojo", "expected.txt"]:
                _ = run(
                    String(
                        "cp ", dir, "/", name, " ", work_dir, "/failing_", name
                    )
                )
            # BUILD_FAIL: the generator wrote ill-typed Mojo, or the
            # compiler rejected a well-typed program; ACCEPTED: the
            # compiler accepted a mutant
            fail(String(verdict.split("\n")[0]))

    var settings = Settings(
        database=None,
        deadline=None,
        max_examples=env_int("PROPTEST_MAX_EXAMPLES", 200),
        print_blob=True,
        workers=env_int("PROPTEST_WORKERS", WORKERS),
    )
    settings.phases = Phases(explain=False)
    if len(kinds) > 0 or len(near_kinds) > 0:
        # a program where the mutation wasn't made is filtered out (and
        # the vwhere kinds' bigger programs overrun often)
        settings.suppress_health_check = [
            HealthCheck.filter_too_much,
            HealthCheck.data_too_large,
        ]
    if getenv("DECL_FUZZ_NO_SHRINK") != "":
        settings.phases = Phases(shrink=False, explain=False)
    if getenv("DECL_FUZZ_FORK") != "":
        # (a crash in the generator becomes a failure, shrunk)
        settings.fork = True
    var blob = getenv("DECL_FUZZ_REPRODUCE")
    if blob != "":
        # replay a failure from its `reproduce=` blob
        settings.reproduce = blob^
    given_data(differential, settings)
    print("no differences")
