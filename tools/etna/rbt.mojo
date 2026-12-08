# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""ETNA's red-black tree workload: Okasaki's insertion and Kahrs's
deletion, with the bugs and properties of ETNA's Haskell workload
(github.com/jwshii/etna, workloads/Haskell/RBT). The tasks and witnesses
come from its Racket port (github.com/alpaylan/etna-racket-rbt, MIT or
Apache-2.0); `swap_bc` and `swap_cd` have none there.

Deletion can fail (Haskell's `Left IE`, when a tree breaks an invariant
it relies on): `delete` returns None, and a property comparing its result
is then false, as in Haskell. Nodes live in one `RHeap`, as in `bst`.
"""

from proptest import ConjectureData, integers, lists, tuples, booleans
from sexp import Sexp
from workload import Task, Workload, GEN_BESPOKE, index_of

comptime E = -1
comptime RED = 0
comptime BLACK = 1

comptime DELETE_4 = 1
comptime INSERT_1 = 2
comptime INSERT_2 = 3
comptime INSERT_3 = 4
comptime DELETE_5 = 5
comptime MISCOLOR_INSERT = 6
comptime MISCOLOR_DELETE = 7
comptime MISCOLOR_BAL_LEFT = 8
comptime MISCOLOR_BAL_RIGHT = 9
comptime MISCOLOR_JOIN_1 = 10
comptime MISCOLOR_JOIN_2 = 11
comptime NO_BALANCE_INSERT_1 = 12
comptime NO_BALANCE_INSERT_2 = 13
comptime SWAP_BC = 14
comptime SWAP_CD = 15

comptime INSERT_VALID = 0
comptime DELETE_VALID = 1
comptime INSERT_POST = 2
comptime DELETE_POST = 3
comptime INSERT_MODEL = 4
comptime DELETE_MODEL = 5
comptime INSERT_INSERT = 6
comptime INSERT_DELETE = 7
comptime DELETE_INSERT = 8
comptime DELETE_DELETE = 9

comptime MAX_KEY = 40
comptime MAX_VAL = 40
comptime TREE_LABEL: UInt64 = 0x7262745F74726565


@fieldwise_init
struct RNode(TrivialRegisterPassable):
    var c: Int
    var l: Int
    var k: Int
    var v: Int
    var r: Int


struct RHeap(Copyable):
    var nodes: List[RNode]

    def __init__(out self):
        self.nodes = List[RNode]()

    def mk(mut self, c: Int, l: Int, k: Int, v: Int, r: Int) -> Int:
        self.nodes.append(RNode(c, l, k, v, r))
        return len(self.nodes) - 1

    def is_red(self, t: Int) -> Bool:
        return t != E and self.nodes[t].c == RED

    def is_black_node(self, t: Int) -> Bool:
        return t != E and self.nodes[t].c == BLACK


# ---- the implementation, with its mutants


def balance(
    mut h: RHeap, m: Int, c: Int, a: Int, k: Int, v: Int, b: Int
) -> Int:
    if c == BLACK:
        if h.is_red(a) and h.is_red(h.nodes[a].l):
            # B (R (R a1 x b1) y c1) z d
            var ya = h.nodes[a]
            var xa = h.nodes[ya.l]
            var left = h.mk(BLACK, xa.l, xa.k, xa.v, xa.r)
            var right: Int
            if m == SWAP_CD:
                right = h.mk(BLACK, b, k, v, ya.r)
            else:
                right = h.mk(BLACK, ya.r, k, v, b)
            return h.mk(RED, left, ya.k, ya.v, right)
        if h.is_red(a) and h.is_red(h.nodes[a].r):
            # B (R a1 x (R b1 y c1)) z d
            var xa = h.nodes[a]
            var ya = h.nodes[xa.r]
            var left = h.mk(BLACK, xa.l, xa.k, xa.v, ya.l)
            var right = h.mk(BLACK, ya.r, k, v, b)
            return h.mk(RED, left, ya.k, ya.v, right)
        if h.is_red(b) and h.is_red(h.nodes[b].l):
            # B a x (R (R b1 y c1) z d)
            var zb = h.nodes[b]
            var yb = h.nodes[zb.l]
            var left: Int
            var right: Int
            if m == SWAP_BC:
                left = h.mk(BLACK, a, k, v, yb.r)
                right = h.mk(BLACK, yb.l, zb.k, zb.v, zb.r)
            else:
                left = h.mk(BLACK, a, k, v, yb.l)
                right = h.mk(BLACK, yb.r, zb.k, zb.v, zb.r)
            return h.mk(RED, left, yb.k, yb.v, right)
        if h.is_red(b) and h.is_red(h.nodes[b].r):
            # B a x (R b1 y (R c1 z d))
            var yb = h.nodes[b]
            var zb = h.nodes[yb.r]
            var left = h.mk(BLACK, a, k, v, yb.l)
            var right = h.mk(BLACK, zb.l, zb.k, zb.v, zb.r)
            return h.mk(RED, left, yb.k, yb.v, right)
    return h.mk(c, a, k, v, b)


def blacken(mut h: RHeap, t: Int) -> Int:
    if t == E:
        return E
    var n = h.nodes[t]
    return h.mk(BLACK, n.l, n.k, n.v, n.r)


def ins(mut h: RHeap, m: Int, x: Int, vx: Int, s: Int) -> Int:
    if s == E:
        return h.mk(BLACK if m == MISCOLOR_INSERT else RED, E, x, vx, E)
    var n = h.nodes[s]
    if m == INSERT_1:
        return h.mk(RED, E, x, vx, E)
    if m == INSERT_2:
        if x < n.k:
            var l = ins(h, m, x, vx, n.l)
            return balance(h, m, n.c, l, n.k, n.v, n.r)
        return h.mk(n.c, n.l, n.k, vx, n.r)
    if x < n.k:
        var l = ins(h, m, x, vx, n.l)
        if m == NO_BALANCE_INSERT_1:
            return h.mk(n.c, l, n.k, n.v, n.r)
        return balance(h, m, n.c, l, n.k, n.v, n.r)
    if x > n.k:
        var r = ins(h, m, x, vx, n.r)
        if m == NO_BALANCE_INSERT_2:
            return h.mk(n.c, n.l, n.k, n.v, r)
        return balance(h, m, n.c, n.l, n.k, n.v, r)
    if m == INSERT_3:
        return h.mk(n.c, n.l, n.k, n.v, n.r)
    return h.mk(n.c, n.l, n.k, vx, n.r)


def insert(mut h: RHeap, m: Int, k: Int, v: Int, t: Int) -> Int:
    var s = ins(h, m, k, v, t)
    return blacken(h, s)


def redden(mut h: RHeap, t: Int) -> Optional[Int]:
    if not h.is_black_node(t):
        return None
    var n = h.nodes[t]
    return h.mk(RED, n.l, n.k, n.v, n.r)


def bal_left(
    mut h: RHeap, m: Int, tl: Int, k: Int, v: Int, tr: Int
) -> Optional[Int]:
    if h.is_red(tl):
        var a = h.nodes[tl]
        var left = h.mk(BLACK, a.l, a.k, a.v, a.r)
        return h.mk(RED, left, k, v, tr)
    if h.is_black_node(tr):
        var b = h.nodes[tr]
        var right = h.mk(RED, b.l, b.k, b.v, b.r)
        return balance(h, m, BLACK, tl, k, v, right)
    if h.is_red(tr) and h.is_black_node(h.nodes[tr].l):
        # bl x (R (B a y b) z c)
        var zn = h.nodes[tr]
        var yn = h.nodes[zn.l]
        var c = zn.r
        if m != MISCOLOR_BAL_LEFT:
            var c2 = redden(h, c)
            if not c2:
                return None
            c = c2.value()
        var left = h.mk(BLACK, tl, k, v, yn.l)
        var right = balance(h, m, BLACK, yn.r, zn.k, zn.v, c)
        return h.mk(RED, left, yn.k, yn.v, right)
    return None


def bal_right(
    mut h: RHeap, m: Int, tl: Int, k: Int, v: Int, tr: Int
) -> Optional[Int]:
    if h.is_red(tr):
        var b = h.nodes[tr]
        var right = h.mk(BLACK, b.l, b.k, b.v, b.r)
        return h.mk(RED, tl, k, v, right)
    if h.is_black_node(tl):
        var a = h.nodes[tl]
        var left = h.mk(RED, a.l, a.k, a.v, a.r)
        return balance(h, m, BLACK, left, k, v, tr)
    if h.is_red(tl) and h.is_black_node(h.nodes[tl].r):
        # (R a x (B b y c)) z bl
        var xn = h.nodes[tl]
        var yn = h.nodes[xn.r]
        var a = xn.l
        if m != MISCOLOR_BAL_RIGHT:
            var a2 = redden(h, a)
            if not a2:
                return None
            a = a2.value()
        var left = balance(h, m, BLACK, a, xn.k, xn.v, yn.l)
        var right = h.mk(BLACK, yn.r, k, v, tr)
        return h.mk(RED, left, yn.k, yn.v, right)
    return None


def join(mut h: RHeap, m: Int, a: Int, b: Int) -> Optional[Int]:
    if a == E:
        return b
    if b == E:
        return a
    var x = h.nodes[a]
    var y = h.nodes[b]
    if x.c == RED and y.c == RED:
        var j = join(h, m, x.r, y.l)
        if not j:
            return None
        var t = j.value()
        if h.is_red(t):
            var z = h.nodes[t]
            var cl = BLACK if m == MISCOLOR_JOIN_1 else RED
            var left = h.mk(cl, x.l, x.k, x.v, z.l)
            var right = h.mk(cl, z.r, y.k, y.v, y.r)
            return h.mk(RED, left, z.k, z.v, right)
        var right = h.mk(RED, t, y.k, y.v, y.r)
        return h.mk(RED, x.l, x.k, x.v, right)
    if x.c == BLACK and y.c == BLACK:
        var j = join(h, m, x.r, y.l)
        if not j:
            return None
        var t = j.value()
        if h.is_red(t):
            var z = h.nodes[t]
            var cl = RED if m == MISCOLOR_JOIN_2 else BLACK
            var left = h.mk(cl, x.l, x.k, x.v, z.l)
            var right = h.mk(cl, z.r, y.k, y.v, y.r)
            return h.mk(RED, left, z.k, z.v, right)
        var right = h.mk(BLACK, t, y.k, y.v, y.r)
        return bal_left(h, m, x.l, x.k, x.v, right)
    if y.c == RED:
        var j = join(h, m, a, y.l)
        if not j:
            return None
        return h.mk(RED, j.value(), y.k, y.v, y.r)
    var j = join(h, m, x.r, b)
    if not j:
        return None
    return h.mk(RED, x.l, x.k, x.v, j.value())


def del_(mut h: RHeap, m: Int, x: Int, t: Int) -> Optional[Int]:
    if t == E:
        return E
    var n = h.nodes[t]
    if m == DELETE_4:
        if x < n.k:
            return del_(h, m, x, n.l)
        if x > n.k:
            return del_(h, m, x, n.r)
        return join(h, m, n.l, n.r)
    var go_left = x < n.k
    var go_right = x > n.k
    if m == DELETE_5:
        go_left = x > n.k
        go_right = x < n.k
    if go_left:
        var a = del_(h, m, x, n.l)
        if not a:
            return None
        if h.is_black_node(n.l):
            return bal_left(h, m, a.value(), n.k, n.v, n.r)
        return h.mk(RED, a.value(), n.k, n.v, n.r)
    if go_right:
        var b = del_(h, m, x, n.r)
        if not b:
            return None
        if h.is_black_node(n.r):
            return bal_right(h, m, n.l, n.k, n.v, b.value())
        return h.mk(RED, n.l, n.k, n.v, b.value())
    return join(h, m, n.l, n.r)


def delete(mut h: RHeap, m: Int, x: Int, t: Int) -> Optional[Int]:
    var d = del_(h, m, x, t)
    if not d or m == MISCOLOR_DELETE:
        return d
    return blacken(h, d.value())


# ---- the specification


def to_list(h: RHeap, t: Int, mut out: List[Int]):
    if t == E:
        return
    var n = h.nodes[t]
    to_list(h, n.l, out)
    out.append(n.k)
    out.append(n.v)
    to_list(h, n.r, out)


def items(h: RHeap, t: Int) -> List[Int]:
    var out = List[Int]()
    to_list(h, t, out)
    return out^


def find(h: RHeap, k: Int, t: Int) -> Optional[Int]:
    var cur = t
    while cur != E:
        var n = h.nodes[cur]
        if k < n.k:
            cur = n.l
        elif k > n.k:
            cur = n.r
        else:
            return n.v
    return None


def no_red_red(h: RHeap, t: Int) -> Bool:
    if t == E:
        return True
    var n = h.nodes[t]
    if n.c == RED and (h.is_red(n.l) or h.is_red(n.r)):
        return False
    return no_red_red(h, n.l) and no_red_red(h, n.r)


def black_height(h: RHeap, t: Int) -> Int:
    """The number of black nodes on every path down (counting the empty
    tree as one), or -1 if paths differ."""
    if t == E:
        return 1
    var n = h.nodes[t]
    var a = black_height(h, n.l)
    var b = black_height(h, n.r)
    if a < 0 or a != b:
        return -1
    return a + n.c  # BLACK is 1


def is_rbt(h: RHeap, t: Int) -> Bool:
    var kv = items(h, t)
    for i in range(2, len(kv), 2):
        if kv[i - 2] >= kv[i]:
            return False
    return black_height(h, t) >= 0 and no_red_red(h, t) and not h.is_red(t)


def same(a: Optional[Int], b: Optional[Int]) -> Bool:
    if a and b:
        return a.value() == b.value()
    return not a and not b


def equiv(h: RHeap, a: Optional[Int], b: Optional[Int]) -> Bool:
    """Haskell's `=~=`: both succeeded, with the same items."""
    if not a or not b:
        return False
    return items(h, a.value()) == items(h, b.value())


def delete_key(kv: List[Int], k: Int) -> List[Int]:
    var out = List[Int]()
    for i in range(0, len(kv), 2):
        if kv[i] != k:
            out.append(kv[i])
            out.append(kv[i + 1])
    return out^


def insert_sorted(kv: List[Int], k: Int, v: Int) -> List[Int]:
    var out = List[Int]()
    var done = False
    for i in range(0, len(kv), 2):
        if not done and k < kv[i]:
            out.append(k)
            out.append(v)
            done = True
        out.append(kv[i])
        out.append(kv[i + 1])
    if not done:
        out.append(k)
        out.append(v)
    return out^


# ---- the workload


struct RbtArgs(Copyable):
    var heap: RHeap
    var tree: Int
    var keys: List[Int]
    var vals: List[Int]

    def __init__(out self):
        self.heap = RHeap()
        self.tree = E
        self.keys = List[Int]()
        self.vals = List[Int]()


def arity(p: Int) -> Tuple[Int, Int]:
    """How many keys and values a property takes after its tree."""
    if p == INSERT_VALID or p == INSERT_MODEL:
        return (1, 1)
    if p == DELETE_VALID or p == DELETE_MODEL:
        return (1, 0)
    if p == INSERT_POST or p == INSERT_DELETE or p == DELETE_INSERT:
        return (2, 1)
    if p == INSERT_INSERT:
        return (2, 2)
    return (2, 0)  # DELETE_POST, DELETE_DELETE


def typed_tree(
    mut h: RHeap, mut data: ConjectureData, depth: Int
) raises -> Int:
    data.start_span(TREE_LABEL)
    var t = E
    if depth > 0 and data.draw(booleans()):
        var c = BLACK if data.draw(booleans()) else RED
        var l = typed_tree(h, data, depth - 1)
        var k = data.draw(integers(0, MAX_KEY))
        var v = data.draw(integers(0, MAX_VAL))
        var r = typed_tree(h, data, depth - 1)
        t = h.mk(c, l, k, v, r)
    data.stop_span()
    return t


def read_tree(mut h: RHeap, s: Sexp, i: Int) raises -> Int:
    if s.head(i) == "E":
        return E
    var kids = s.kids(i)
    if len(kids) != 6 or s.head(i) != "T":
        raise Error("expected (T c l k v r)")
    var c = RED if s.head(kids[1]) == "R" else BLACK
    var l = read_tree(h, s, kids[2])
    var r = read_tree(h, s, kids[5])
    return h.mk(c, l, s.int(kids[3]), s.int(kids[4]), r)


struct Rbt(Workload):
    comptime Args = RbtArgs

    @staticmethod
    def name() -> String:
        return "rbt"

    @staticmethod
    def mutants() -> List[String]:
        return [
            "none",
            "delete_4",
            "insert_1",
            "insert_2",
            "insert_3",
            "delete_5",
            "miscolor_insert",
            "miscolor_delete",
            "miscolor_balLeft",
            "miscolor_balRight",
            "miscolor_join_1",
            "miscolor_join_2",
            "no_balance_insert_1",
            "no_balance_insert_2",
            "swap_bc",
            "swap_cd",
        ]

    @staticmethod
    def properties() -> List[String]:
        return [
            "InsertValid",
            "DeleteValid",
            "InsertPost",
            "DeletePost",
            "InsertModel",
            "DeleteModel",
            "InsertInsert",
            "InsertDelete",
            "DeleteInsert",
            "DeleteDelete",
        ]

    @staticmethod
    def tasks() raises -> List[Task]:
        var out = List[Task]()
        var ms = Self.mutants()
        var ps = Self.properties()

        def add(m: String, p: String, w: String) raises {mut out, ms, ps}:
            out.append(Task(index_of(ms, m), index_of(ps, p), w))

        add(
            "delete_4",
            "DeleteDelete",
            "((T B (T B E -1 0 E) 0 3 (T B E 3 0 E)) -1 0)",
        )
        add("delete_4", "DeleteModel", "((T B E 1 0 E) 0)")
        add("delete_4", "DeletePost", "((T B E 0 0 E) 1 0)")
        add("delete_4", "DeleteInsert", "(E 0 1 0)")
        add("delete_4", "InsertDelete", "(E 0 0 0)")
        add("insert_1", "InsertPost", "((T B E -1 1 E) 0 -1 0)")
        add("insert_1", "InsertModel", "((T B E 1 0 E) 0 0)")
        add("insert_1", "DeleteInsert", "((T B E 0 0 E) -3 -3 0)")
        add("insert_1", "InsertInsert", "(E 0 1 0 0)")
        add("insert_2", "InsertPost", "((T B E -1 1 E) 0 0 0)")
        add("insert_2", "InsertModel", "((T B E 0 0 E) 1 0)")
        add("insert_2", "InsertDelete", "(E 0 0 0)")
        add("insert_2", "DeleteInsert", "((T B E -1 0 E) 0 0 1)")
        add("insert_2", "InsertInsert", "(E 1 0 1 0)")
        add("insert_3", "InsertPost", "((T B E 0 1 E) 0 0 0)")
        add("insert_3", "InsertModel", "((T B E -1 1 E) -1 0)")
        add("insert_3", "InsertDelete", "(E 0 0 0)")
        add("insert_3", "InsertInsert", "(E 3 3 0 1)")
        add(
            "delete_5",
            "DeleteModel",
            "((T B (T B E -2 1 E) 0 0 (T B E 1 4 E)) 1)",
        )
        add("delete_5", "DeletePost", "((T B E 3 0 (T R E 4 0 E)) 4 4)")
        add("delete_5", "DeleteDelete", "((T B E -4 6 (T R E 9 0 E)) 9 -4)")
        add("delete_5", "DeleteInsert", "((T B E 0 0 E) 1 1 0)")
        add("miscolor_insert", "InsertValid", "((T B E 0 0 E) 1 0)")
        add("miscolor_insert", "DeleteInsert", "((T B E 1 0 E) 0 0 0)")
        add("miscolor_delete", "DeleteValid", "((T B E 0 0 (T R E 1 1 E)) 2)")
        add(
            "miscolor_balLeft",
            "DeleteValid",
            (
                "((T B (T B E -5 0 E) 0 0 (T R (T B E 2 2 E) 5 6 (T B E 6 1"
                " E))) -5)"
            ),
        )
        add(
            "miscolor_balLeft",
            "DeleteDelete",
            (
                "((T B (T B E -2 6 E) -1 0 (T R (T B E 0 0 E) 3 0 (T B E 5 8"
                " E))) 5 -2)"
            ),
        )
        add(
            "miscolor_balRight",
            "DeleteValid",
            (
                "((T B (T R (T B E -8 0 E) -2 0 (T B E 0 0 E)) 6 0 (T B E 7 6"
                " E)) 7)"
            ),
        )
        add(
            "miscolor_balRight",
            "DeleteDelete",
            (
                "((T B (T R (T B E -9 1 E) -8 0 (T B E 0 0 E)) 3 0 (T B E 6 5"
                " E)) -9 6)"
            ),
        )
        add(
            "miscolor_join_1",
            "DeleteValid",
            (
                "((T B (T B (T R (T B E -12 2 E) -6 0 (T B E -3 0 E)) -2 0 (T R"
                " (T B (T R E 0 0 E) 3 0 E) 4 0 (T B E 5 4 E))) 6 3 (T B (T B E"
                " 8 8 E) 9 0 (T B E 10 0 E))) -2)"
            ),
        )
        add(
            "miscolor_join_2",
            "DeleteValid",
            (
                "((T B (T B E -5 0 (T R E -4 1 E)) -1 0 (T B (T R E 2 0 E) 4 0"
                " E)) -1)"
            ),
        )
        add(
            "miscolor_join_2",
            "DeleteDelete",
            (
                "((T (B) (T (B) (E) 0 0 (E)) 1 0 (T (R) (T (B) (E) 2 0 (T (R)"
                " (E) 3 0 (E))) 4 0 (T (B) (E) 5 0 (E)))) 4 0)"
            ),
        )
        add(
            "no_balance_insert_1",
            "InsertValid",
            "((T B (T R E 1 1 E) 2 2 E) 0 0)",
        )
        add(
            "no_balance_insert_1",
            "DeleteInsert",
            (
                "((T B (T R (T B E -8 0 E) 0 0 (T B E 1 0 (T R E 4 2 E))) 5 3"
                " (T B E 7 4 E)) 7 2 0)"
            ),
        )
        add("no_balance_insert_1", "InsertDelete", "(E 0 0 0)")
        add("no_balance_insert_2", "InsertValid", "((T B E -1 0 E) 0 0)")
        add("no_balance_insert_2", "DeleteInsert", "((T B E 0 0 E) 3 3 0)")
        add("no_balance_insert_2", "InsertDelete", "(E 0 0 0)")
        add("swap_bc", "InsertValid", "")
        add("swap_bc", "InsertModel", "")
        add("swap_bc", "InsertPost", "")
        add("swap_bc", "DeleteValid", "")
        add("swap_bc", "DeletePost", "")
        add("swap_bc", "DeleteModel", "")
        add("swap_bc", "DeleteDelete", "")
        add("swap_bc", "DeleteInsert", "")
        add("swap_bc", "InsertDelete", "")
        add("swap_bc", "InsertInsert", "")
        add("swap_cd", "InsertValid", "")
        add("swap_cd", "InsertModel", "")
        add("swap_cd", "InsertPost", "")
        add("swap_cd", "DeleteValid", "")
        add("swap_cd", "DeletePost", "")
        add("swap_cd", "DeleteModel", "")
        add("swap_cd", "DeleteDelete", "")
        add("swap_cd", "DeleteInsert", "")
        add("swap_cd", "InsertDelete", "")
        add("swap_cd", "InsertInsert", "")
        return out^

    @staticmethod
    def draw(
        generator: Int, property: Int, mut data: ConjectureData
    ) raises -> RbtArgs:
        var a = RbtArgs()
        if generator == GEN_BESPOKE:
            var kvs = data.draw(
                lists(
                    tuples(integers(0, MAX_KEY), integers(0, MAX_VAL)),
                    max_size=20,
                )
            )
            for kv in kvs:
                a.tree = insert(a.heap, 0, kv[0], kv[1], a.tree)
        else:
            a.tree = typed_tree(a.heap, data, 5)
        var n = arity(property)
        for _ in range(n[0]):
            a.keys.append(data.draw(integers(0, MAX_KEY)))
        for _ in range(n[1]):
            a.vals.append(data.draw(integers(0, MAX_VAL)))
        return a^

    @staticmethod
    def parse(property: Int, witness: String) raises -> RbtArgs:
        var s = Sexp(witness)
        var a = RbtArgs()
        var n = arity(property)
        var parts = s.kids(s.root)
        if len(parts) != 1 + n[0] + n[1]:
            raise Error(String("wrong number of inputs in ", witness))
        a.tree = read_tree(a.heap, s, parts[0])
        for i in range(n[0]):
            a.keys.append(s.int(parts[1 + i]))
        for i in range(n[1]):
            a.vals.append(s.int(parts[1 + n[0] + i]))
        return a^

    @staticmethod
    def check(p: Int, m: Int, mut a: RbtArgs) raises -> Optional[Bool]:
        ref h = a.heap
        var t = a.tree
        if not is_rbt(h, t):
            return None
        var k = a.keys[0]
        var k2 = a.keys[1] if len(a.keys) > 1 else 0
        var v = a.vals[0] if len(a.vals) > 0 else 0
        var v2 = a.vals[1] if len(a.vals) > 1 else 0
        if p == INSERT_VALID:
            return is_rbt(h, insert(h, m, k, v, t))
        if p == DELETE_VALID:
            var d = delete(h, m, k, t)
            return Bool(d) and is_rbt(h, d.value())
        if p == INSERT_POST:
            var got = find(h, k2, insert(h, m, k, v, t))
            var want = Optional[Int](v) if k == k2 else find(h, k2, t)
            return same(got, want)
        if p == DELETE_POST:
            var d = delete(h, m, k, t)
            if not d:
                return False
            var want = Optional[Int](None) if k == k2 else find(h, k2, t)
            return same(find(h, k2, d.value()), want)
        if p == INSERT_MODEL:
            var got = items(h, insert(h, m, k, v, t))
            return got == insert_sorted(delete_key(items(h, t), k), k, v)
        if p == DELETE_MODEL:
            var d = delete(h, m, k, t)
            return Bool(d) and items(h, d.value()) == delete_key(items(h, t), k)
        if p == INSERT_INSERT:
            var inner = insert(h, m, k2, v2, t)
            var lhs = insert(h, m, k, v, inner)
            var rhs: Int
            if k == k2:
                rhs = insert(h, m, k, v, t)
            else:
                var first = insert(h, m, k, v, t)
                rhs = insert(h, m, k2, v2, first)
            return equiv(h, lhs, rhs)
        if p == INSERT_DELETE:
            var lhs: Optional[Int] = None
            var d = delete(h, m, k2, t)
            if d:
                lhs = insert(h, m, k, v, d.value())
            var rhs: Optional[Int]
            if k == k2:
                rhs = insert(h, m, k, v, t)
            else:
                var i = insert(h, m, k, v, t)
                rhs = delete(h, m, k2, i)
            return equiv(h, lhs, rhs)
        if p == DELETE_INSERT:
            var i = insert(h, m, k2, v, t)
            var lhs = delete(h, m, k, i)
            var rhs: Optional[Int] = None
            if k == k2:
                rhs = delete(h, m, k, t)
            else:
                var d = delete(h, m, k, t)
                if d:
                    rhs = insert(h, m, k2, v, d.value())
            return equiv(h, lhs, rhs)
        # DELETE_DELETE
        var lhs: Optional[Int] = None
        var d2 = delete(h, m, k2, t)
        if d2:
            lhs = delete(h, m, k, d2.value())
        var rhs: Optional[Int] = None
        var d1 = delete(h, m, k, t)
        if d1:
            rhs = delete(h, m, k2, d1.value())
        return equiv(h, lhs, rhs)
