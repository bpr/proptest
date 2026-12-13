# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""ETNA's simply typed lambda calculus workload: de Bruijn terms, a
parallel reduction step, and the substitution bugs of ETNA's Haskell
workload (github.com/jwshii/etna, workloads/Haskell/STLC); the properties
say that reduction preserves types. The tasks and witnesses come from its
Racket port (github.com/alpaylan/etna-racket-stlc, MIT or Apache-2.0).

Types and terms live in one `LHeap`, as the trees do in `bst`.
"""

from proptest import ConjectureData, integers, booleans
from sexp import Sexp
from workload import Task, Workload, GEN_BESPOKE, index_of

comptime T_BOOL = 0
comptime T_FUN = 1

comptime VAR = 0
comptime BOOL = 1
comptime ABS = 2
comptime APP = 3

comptime SHIFT_VAR_NONE = 1
comptime SHIFT_VAR_ALL = 2
comptime SHIFT_VAR_LEQ = 3
comptime SHIFT_ABS_NO_INCR = 4
comptime SUBST_VAR_ALL = 5
comptime SUBST_VAR_NONE = 6
comptime SUBST_ABS_NO_SHIFT = 7
comptime SUBST_ABS_NO_INCR = 8
comptime SUBST_TOP_NO_SHIFT = 9
comptime SUBST_TOP_NO_SHIFT_BACK = 10

comptime SINGLE_PRESERVE = 0
comptime MULTI_PRESERVE = 1

comptime MAX_SIZE = 10
comptime TYPE_LABEL: UInt64 = 0x73746C635F747970
comptime EXPR_LABEL: UInt64 = 0x73746C635F657870


@fieldwise_init
struct TNode(TrivialRegisterPassable):
    var tag: Int
    var a: Int
    var b: Int


@fieldwise_init
struct ENode(TrivialRegisterPassable):
    var tag: Int
    var n: Int
    """A variable's index, or a boolean (0 or 1)."""
    var ty: Int
    """An abstraction's argument type."""
    var a: Int
    var b: Int


struct LHeap(Copyable):
    var types: List[TNode]
    var exprs: List[ENode]

    def __init__(out self):
        self.types = List[TNode]()
        self.exprs = List[ENode]()

    def ty(mut self, tag: Int, a: Int = -1, b: Int = -1) -> Int:
        self.types.append(TNode(tag, a, b))
        return len(self.types) - 1

    def ex(
        mut self, tag: Int, n: Int = 0, ty: Int = -1, a: Int = -1, b: Int = -1
    ) -> Int:
        self.exprs.append(ENode(tag, n, ty, a, b))
        return len(self.exprs) - 1


def teq(h: LHeap, x: Int, y: Int) -> Bool:
    var a = h.types[x]
    var b = h.types[y]
    if a.tag != b.tag:
        return False
    return a.tag == T_BOOL or (teq(h, a.a, b.a) and teq(h, a.b, b.b))


def get_typ(mut h: LHeap, ctx: List[Int], e: Int) -> Optional[Int]:
    """The type of `e` in `ctx` (innermost binding last), if it has one."""
    var n = h.exprs[e]
    if n.tag == VAR:
        if n.n >= 0 and n.n < len(ctx):
            return ctx[len(ctx) - 1 - n.n]
        return None
    if n.tag == BOOL:
        return h.ty(T_BOOL)
    if n.tag == ABS:
        var inner = ctx.copy()
        inner.append(n.ty)
        var t = get_typ(h, inner, n.a)
        if not t:
            return None
        return h.ty(T_FUN, n.ty, t.value())
    var f = get_typ(h, ctx, n.a)
    if not f or h.types[f.value()].tag != T_FUN:
        return None
    var x = get_typ(h, ctx, n.b)
    if not x:
        return None
    var ft = h.types[f.value()]
    if not teq(h, ft.a, x.value()):
        return None
    return ft.b


# ---- the implementation, with its mutants


def shift_from(mut h: LHeap, m: Int, d: Int, c: Int, e: Int) -> Int:
    var n = h.exprs[e]
    if n.tag == VAR:
        var keep: Bool
        if m == SHIFT_VAR_NONE:
            keep = True
        elif m == SHIFT_VAR_ALL:
            keep = False
        elif m == SHIFT_VAR_LEQ:
            keep = n.n <= c
        else:
            keep = n.n < c
        return e if keep else h.ex(VAR, n.n + d)
    if n.tag == BOOL:
        return e
    if n.tag == ABS:
        var body = shift_from(
            h, m, d, c if m == SHIFT_ABS_NO_INCR else c + 1, n.a
        )
        return h.ex(ABS, ty=n.ty, a=body)
    var f = shift_from(h, m, d, c, n.a)
    var x = shift_from(h, m, d, c, n.b)
    return h.ex(APP, a=f, b=x)


def shift(mut h: LHeap, m: Int, d: Int, e: Int) -> Int:
    return shift_from(h, m, d, 0, e)


def subst(mut h: LHeap, m: Int, n: Int, s: Int, e: Int) -> Int:
    """[n -> s]e"""
    var x = h.exprs[e]
    if x.tag == VAR:
        if m == SUBST_VAR_ALL:
            return s
        if m == SUBST_VAR_NONE:
            return e
        return s if x.n == n else e
    if x.tag == BOOL:
        return e
    if x.tag == ABS:
        var s2 = s if m == SUBST_ABS_NO_SHIFT else shift(h, m, 1, s)
        var n2 = n if m == SUBST_ABS_NO_INCR else n + 1
        var body = subst(h, m, n2, s2, x.a)
        return h.ex(ABS, ty=x.ty, a=body)
    var f = subst(h, m, n, s, x.a)
    var a = subst(h, m, n, s, x.b)
    return h.ex(APP, a=f, b=a)


def subst_top(mut h: LHeap, m: Int, s: Int, e: Int) -> Int:
    """[0 -> s]e"""
    if m == SUBST_TOP_NO_SHIFT:
        return subst(h, m, 0, s, e)
    var up = shift(h, m, 1, s)
    var r = subst(h, m, 0, up, e)
    if m == SUBST_TOP_NO_SHIFT_BACK:
        return r
    return shift(h, m, -1, r)


def pstep(mut h: LHeap, m: Int, e: Int) -> Optional[Int]:
    """One parallel reduction step, or None for a normal form."""
    var n = h.exprs[e]
    if n.tag == ABS:
        var body = pstep(h, m, n.a)
        if not body:
            return None
        return h.ex(ABS, ty=n.ty, a=body.value())
    if n.tag != APP:
        return None
    var f = h.exprs[n.a]
    if f.tag == ABS:
        var e1 = pstep(h, m, f.a).or_else(f.a)
        var e2 = pstep(h, m, n.b).or_else(n.b)
        return subst_top(h, m, e2, e1)
    var s1 = pstep(h, m, n.a)
    var s2 = pstep(h, m, n.b)
    if not s1 and not s2:
        return None
    return h.ex(APP, a=s1.or_else(n.a), b=s2.or_else(n.b))


def multistep(mut h: LHeap, m: Int, e: Int) -> Optional[Int]:
    """Steps to a normal form, or None after 40 steps without one."""
    var cur = e
    for _ in range(40):
        var next = pstep(h, m, cur)
        if not next:
            return cur
        cur = next.value()
    return None


def preserves(mut h: LHeap, e: Optional[Int], t: Int) -> Bool:
    """Haskell's `mtypeCheck`: no result, or one with type `t`."""
    if not e:
        return True
    var got = get_typ(h, List[Int](), e.value())
    return Bool(got) and teq(h, got.value(), t)


# ---- generators


def bespoke_type(
    mut h: LHeap, mut data: ConjectureData, size: Int
) raises -> Int:
    """Haskell's `sized go`: TBool, or a function type of half the size."""
    data.start_span(TYPE_LABEL)
    var t: Int
    if size == 0 or not data.draw(booleans()):
        t = h.ty(T_BOOL)
    else:
        var a = bespoke_type(h, data, size // 2)
        var b = bespoke_type(h, data, size // 2)
        t = h.ty(T_FUN, a, b)
    data.stop_span()
    return t


def gen_one(mut h: LHeap, mut data: ConjectureData, t: Int) raises -> Int:
    """A value of type `t`: a boolean, or functions returning one."""
    var n = h.types[t]
    if n.tag == T_BOOL:
        return h.ex(BOOL, 1 if data.draw(booleans()) else 0)
    var body = gen_one(h, data, n.b)
    return h.ex(ABS, ty=n.a, a=body)


def bespoke_expr(
    mut h: LHeap,
    mut data: ConjectureData,
    ctx: List[Int],
    t: Int,
    size: Int,
) raises -> Int:
    """A term of type `t` (Haskell's `genExactExpr`): a value, an
    abstraction, an application, or a variable of the type, chosen
    uniformly among the ones that apply."""
    data.start_span(EXPR_LABEL)
    var vars = List[Int]()
    for i in range(len(ctx)):
        if teq(h, ctx[len(ctx) - 1 - i], t):
            vars.append(i)
    var is_fun = h.types[t].tag == T_FUN
    # options: 0 a value, 1 an abstraction, 2 an application, 3 a variable
    var options = List[Int]()
    options.append(0)
    if size > 0:
        if is_fun:
            options.append(1)
        options.append(2)
    if len(vars) > 0:
        options.append(3)
    var pick = options[data.draw(integers(0, len(options) - 1))]
    var e: Int
    if pick == 0:
        e = gen_one(h, data, t)
    elif pick == 1:
        var ft = h.types[t]
        var inner = ctx.copy()
        inner.append(ft.a)
        var body = bespoke_expr(h, data, inner, ft.b, size - 1)
        e = h.ex(ABS, ty=ft.a, a=body)
    elif pick == 2:
        var arg_t = bespoke_type(h, data, size)
        var fun_t = h.ty(T_FUN, arg_t, t)
        var f = bespoke_expr(h, data, ctx, fun_t, size // 2)
        var x = bespoke_expr(h, data, ctx, arg_t, size // 2)
        e = h.ex(APP, a=f, b=x)
    else:
        e = h.ex(VAR, vars[data.draw(integers(0, len(vars) - 1))])
    data.stop_span()
    return e


def typed_type(
    mut h: LHeap, mut data: ConjectureData, depth: Int
) raises -> Int:
    data.start_span(TYPE_LABEL)
    var t: Int
    if depth == 0 or not data.draw(booleans()):
        t = h.ty(T_BOOL)
    else:
        var a = typed_type(h, data, depth - 1)
        var b = typed_type(h, data, depth - 1)
        t = h.ty(T_FUN, a, b)
    data.stop_span()
    return t


def typed_expr(
    mut h: LHeap, mut data: ConjectureData, depth: Int
) raises -> Int:
    """Any term: each constructor equally likely, variables 0 to 3."""
    data.start_span(EXPR_LABEL)
    var tag = data.draw(integers(0, 1 if depth == 0 else 3))
    var e: Int
    if tag == VAR:
        e = h.ex(VAR, data.draw(integers(0, 3)))
    elif tag == BOOL:
        e = h.ex(BOOL, 1 if data.draw(booleans()) else 0)
    elif tag == ABS:
        var t = typed_type(h, data, 2)
        var body = typed_expr(h, data, depth - 1)
        e = h.ex(ABS, ty=t, a=body)
    else:
        var f = typed_expr(h, data, depth - 1)
        var x = typed_expr(h, data, depth - 1)
        e = h.ex(APP, a=f, b=x)
    data.stop_span()
    return e


def read_type(mut h: LHeap, s: Sexp, i: Int) raises -> Int:
    var head = s.head(i)
    if head == "TBool":
        return h.ty(T_BOOL)
    if head != "TFun":
        raise Error(String("expected a type, got ", head))
    var kids = s.kids(i)
    var a = read_type(h, s, kids[1])
    var b = read_type(h, s, kids[2])
    return h.ty(T_FUN, a, b)


def read_expr(mut h: LHeap, s: Sexp, i: Int) raises -> Int:
    var head = s.head(i)
    var kids = s.kids(i)
    if head == "Var":
        return h.ex(VAR, s.int(kids[1]))
    if head == "Bool":
        return h.ex(BOOL, 1 if s.atom(kids[1]) == "#t" else 0)
    if head == "Abs":
        var t = read_type(h, s, kids[1])
        var body = read_expr(h, s, kids[2])
        return h.ex(ABS, ty=t, a=body)
    if head == "App":
        var f = read_expr(h, s, kids[1])
        var x = read_expr(h, s, kids[2])
        return h.ex(APP, a=f, b=x)
    raise Error(String("expected a term, got ", head))


# ---- a value-level shrinker, after ETNA's Haskell `shrinkExpr`


def _shrink_int(n: Int) -> List[Int]:
    """QuickCheck's first shrinks of a natural number."""
    if n <= 0:
        return []
    var out: List[Int] = [0]
    if n // 2 > 0:
        out.append(n // 2)
    if n - 1 > n // 2:
        out.append(n - 1)
    return out^


def shrink_type(mut h: LHeap, t: Int) -> List[Int]:
    """`TBool`, then the parts of a function type, then the function
    types with one part shrunk."""
    var n = h.types[t]
    if n.tag == T_BOOL:
        return []
    var out: List[Int] = [h.ty(T_BOOL), n.a, n.b]
    for a in shrink_type(h, n.a):
        out.append(h.ty(T_FUN, a, n.b))
    for b in shrink_type(h, n.b):
        out.append(h.ty(T_FUN, n.a, b))
    return out^


def shrink_expr(mut h: LHeap, e: Int) -> List[Int]:
    """Smaller terms (not all well typed: the property discards those):
    a body or an operand, the term with one part shrunk, and a smaller
    beta reduction."""
    var n = h.exprs[e]
    var out = List[Int]()
    if n.tag == VAR:
        for k in _shrink_int(n.n):
            out.append(h.ex(VAR, k))
    elif n.tag == BOOL:
        if n.n == 1:
            out.append(h.ex(BOOL, 0))
    elif n.tag == ABS:
        out.append(n.a)
        for t in shrink_type(h, n.ty):
            out.append(h.ex(ABS, ty=t, a=n.a))
        for b in shrink_expr(h, n.a):
            out.append(h.ex(ABS, ty=n.ty, a=b))
    else:
        out.append(n.a)
        out.append(n.b)
        for f in shrink_expr(h, n.a):
            out.append(h.ex(APP, a=f, b=n.b))
        for x in shrink_expr(h, n.b):
            out.append(h.ex(APP, a=n.a, b=x))
        var f = h.exprs[n.a]
        if f.tag == ABS:
            # a beta reduction, if it is smaller (it copies the operand
            # to each use of the variable)
            var r = subst_top(h, 0, n.b, f.a)
            if expr_size(h, r) < expr_size(h, e):
                out.append(r)
    return out^


def type_size(h: LHeap, t: Int) -> Int:
    var n = h.types[t]
    if n.tag == T_BOOL:
        return 1
    return 1 + type_size(h, n.a) + type_size(h, n.b)


def expr_size(h: LHeap, e: Int) -> Int:
    """Constructors in the term, its types' included."""
    var n = h.exprs[e]
    if n.tag == VAR or n.tag == BOOL:
        return 1
    if n.tag == ABS:
        return 1 + type_size(h, n.ty) + expr_size(h, n.a)
    return 1 + expr_size(h, n.a) + expr_size(h, n.b)


# ---- the workload


struct StlcArgs(Copyable):
    var heap: LHeap
    var expr: Int

    def __init__(out self):
        self.heap = LHeap()
        self.expr = -1


struct Stlc(Workload):
    comptime Args = StlcArgs

    @staticmethod
    def name() -> String:
        return "stlc"

    @staticmethod
    def mutants() -> List[String]:
        return [
            "none",
            "shift_var_none",
            "shift_var_all",
            "shift_var_leq",
            "shift_abs_no_incr",
            "subst_var_all",
            "subst_var_none",
            "subst_abs_no_shift",
            "subst_abs_no_incr",
            "substTop_no_shift",
            "substTop_no_shift_back",
        ]

    @staticmethod
    def properties() -> List[String]:
        return ["SinglePreserve", "MultiPreserve"]

    @staticmethod
    def tasks() raises -> List[Task]:
        var out = List[Task]()
        var ms = Self.mutants()
        var ps = Self.properties()

        def add(m: String, p: String, w: String) raises {mut out, ms, ps}:
            out.append(Task(index_of(ms, m), index_of(ps, p), w))

        add(
            "shift_var_none",
            "SinglePreserve",
            "(Abs TBool (App (Abs TBool (Var 1)) (Bool #t)))",
        )
        add(
            "shift_var_none",
            "MultiPreserve",
            "(Abs TBool (App (Abs TBool (Var 1)) (Bool #t)))",
        )
        add(
            "shift_var_all",
            "SinglePreserve",
            "(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))",
        )
        add(
            "shift_var_all",
            "MultiPreserve",
            "(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))",
        )
        add(
            "shift_var_leq",
            "SinglePreserve",
            (
                "(App (Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var"
                " 1))) (Var 0))) (Bool #t))"
            ),
        )
        add(
            "shift_var_leq",
            "MultiPreserve",
            (
                "(App (Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var"
                " 1))) (Var 0))) (Bool #t))"
            ),
        )
        add(
            "shift_abs_no_incr",
            "SinglePreserve",
            "(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))",
        )
        add(
            "shift_abs_no_incr",
            "MultiPreserve",
            "(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))",
        )
        add(
            "subst_var_all",
            "SinglePreserve",
            "(Abs (TFun TBool TBool) (App (Abs TBool (Var 1)) (Bool #t)))",
        )
        add(
            "subst_var_all",
            "MultiPreserve",
            "(Abs (TFun TBool TBool) (App (Abs TBool (Var 1)) (Bool #t)))",
        )
        add(
            "subst_var_none",
            "SinglePreserve",
            "(App (Abs TBool (Var 0)) (Bool #t))",
        )
        add(
            "subst_var_none",
            "MultiPreserve",
            "(App (Abs TBool (Var 0)) (Bool #t))",
        )
        add(
            "subst_abs_no_shift",
            "SinglePreserve",
            (
                "(App (Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var"
                " 1))) (Var 0))) (Bool #t))"
            ),
        )
        add(
            "subst_abs_no_shift",
            "MultiPreserve",
            (
                "(App (Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var"
                " 1))) (Var 0))) (Bool #t))"
            ),
        )
        add(
            "subst_abs_no_incr",
            "SinglePreserve",
            "(App (Abs TBool (Abs (TFun TBool TBool) (Var 1))) (Bool #t))",
        )
        add(
            "subst_abs_no_incr",
            "MultiPreserve",
            "(App (Abs TBool (Abs (TFun TBool TBool) (Var 1))) (Bool #t))",
        )
        add(
            "substTop_no_shift",
            "SinglePreserve",
            "(Abs TBool (App (Abs TBool (Var 1)) (Bool #t)))",
        )
        add(
            "substTop_no_shift",
            "MultiPreserve",
            "(Abs TBool (App (Abs TBool (Var 1)) (Bool #t)))",
        )
        add(
            "substTop_no_shift_back",
            "SinglePreserve",
            "(Abs TBool (App (Abs TBool (Var 0)) (Var 0)))",
        )
        add(
            "substTop_no_shift_back",
            "MultiPreserve",
            "(Abs TBool (App (Abs TBool (Var 0)) (Var 0)))",
        )
        return out^

    @staticmethod
    def draw(
        generator: Int, property: Int, mut data: ConjectureData
    ) raises -> StlcArgs:
        var a = StlcArgs()
        if generator == GEN_BESPOKE:
            var size = data.draw(integers(0, MAX_SIZE))
            var t = bespoke_type(a.heap, data, size)
            a.expr = bespoke_expr(a.heap, data, List[Int](), t, size)
        else:
            a.expr = typed_expr(a.heap, data, 5)
        return a^

    @staticmethod
    def size(args: StlcArgs) raises -> Int:
        return expr_size(args.heap, args.expr)

    @staticmethod
    def shrink(args: StlcArgs) raises -> List[StlcArgs]:
        var h = args.heap.copy()
        var out = List[StlcArgs]()
        for e in shrink_expr(h, args.expr):
            var a = StlcArgs()
            a.heap = h.copy()
            a.expr = e
            out.append(a^)
        return out^

    @staticmethod
    def parse(property: Int, witness: String) raises -> StlcArgs:
        var s = Sexp(witness)
        var a = StlcArgs()
        a.expr = read_expr(a.heap, s, s.root)
        return a^

    @staticmethod
    def check(p: Int, m: Int, mut a: StlcArgs) raises -> Optional[Bool]:
        ref h = a.heap
        var t = get_typ(h, List[Int](), a.expr)
        if not t:
            return None
        if p == SINGLE_PRESERVE:
            var e = pstep(h, m, a.expr)
            return preserves(h, e, t.value())
        var e = multistep(h, m, a.expr)
        return preserves(h, e, t.value())
