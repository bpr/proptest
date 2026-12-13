# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""ETNA's binary search tree workload: the implementation, bugs and
properties of Hughes's "How to Specify It", as in ETNA's Haskell workload
(github.com/jwshii/etna, workloads/Haskell/BST). The tasks and witnesses
come from its Racket port (github.com/alpaylan/etna-racket-bst, MIT or
Apache-2.0).

Trees are persistent: operations build new nodes and share the rest. Mojo
can't compile a struct that holds itself, so every node of a test case
lives in one `BHeap` and refers to its children by index (-1: empty).
"""

from proptest import ConjectureData, integers, lists, tuples, booleans
from sexp import Sexp
from workload import Task, Workload, GEN_BESPOKE, index_of

comptime E = -1
"""The empty tree."""

# Mutants, numbered as in `Bst.mutants`.
comptime INSERT_1 = 1
comptime INSERT_2 = 2
comptime INSERT_3 = 3
comptime DELETE_4 = 4
comptime DELETE_5 = 5
comptime UNION_6 = 6
comptime UNION_7 = 7
comptime UNION_8 = 8

# Properties, numbered as in `Bst.properties`.
comptime INSERT_VALID = 0
comptime DELETE_VALID = 1
comptime UNION_VALID = 2
comptime INSERT_POST = 3
comptime DELETE_POST = 4
comptime UNION_POST = 5
comptime INSERT_MODEL = 6
comptime DELETE_MODEL = 7
comptime UNION_MODEL = 8
comptime INSERT_INSERT = 9
comptime INSERT_DELETE = 10
comptime INSERT_UNION = 11
comptime DELETE_INSERT = 12
comptime DELETE_DELETE = 13
comptime DELETE_UNION = 14
comptime UNION_DELETE_INSERT = 15
comptime UNION_UNION_IDEM = 16
comptime UNION_UNION_ASSOC = 17

comptime MAX_KEY = 40
comptime MAX_VAL = 40
comptime TREE_LABEL: UInt64 = 0x6273745F74726565


@fieldwise_init
struct BNode(TrivialRegisterPassable):
    var l: Int
    var k: Int
    var v: Int
    var r: Int


struct BHeap(Copyable):
    var nodes: List[BNode]

    def __init__(out self):
        self.nodes = List[BNode]()

    def mk(mut self, l: Int, k: Int, v: Int, r: Int) -> Int:
        self.nodes.append(BNode(l, k, v, r))
        return len(self.nodes) - 1

    def write_tree(self, t: Int, mut out: String):
        if t == E:
            out += "E"
            return
        var n = self.nodes[t]
        out += "(T "
        self.write_tree(n.l, out)
        out += String(" ", n.k, " ", n.v, " ")
        self.write_tree(n.r, out)
        out += ")"


# ---- the implementation, with its mutants


def insert(mut h: BHeap, m: Int, k: Int, v: Int, t: Int) -> Int:
    if t == E:
        return h.mk(E, k, v, E)
    var n = h.nodes[t]
    if m == INSERT_1:
        return h.mk(E, k, v, E)
    if m == INSERT_2:
        if k < n.k:
            var l = insert(h, m, k, v, n.l)
            return h.mk(l, n.k, n.v, n.r)
        return h.mk(n.l, n.k, v, n.r)
    if k < n.k:
        var l = insert(h, m, k, v, n.l)
        return h.mk(l, n.k, n.v, n.r)
    if k > n.k:
        var r = insert(h, m, k, v, n.r)
        return h.mk(n.l, n.k, n.v, r)
    if m == INSERT_3:
        return h.mk(n.l, n.k, n.v, n.r)
    return h.mk(n.l, n.k, v, n.r)


def join(mut h: BHeap, l: Int, r: Int) -> Int:
    if l == E:
        return r
    if r == E:
        return l
    var a = h.nodes[l]
    var b = h.nodes[r]
    var mid = join(h, a.r, b.l)
    var right = h.mk(mid, b.k, b.v, b.r)
    return h.mk(a.l, a.k, a.v, right)


def delete(mut h: BHeap, m: Int, k: Int, t: Int) -> Int:
    if t == E:
        return E
    var n = h.nodes[t]
    if m == DELETE_4:
        if k < n.k:
            return delete(h, m, k, n.l)
        if k > n.k:
            return delete(h, m, k, n.r)
        return join(h, n.l, n.r)
    if m == DELETE_5:
        if k > n.k:
            var l = delete(h, m, k, n.l)
            return h.mk(l, n.k, n.v, n.r)
        if k < n.k:
            var r = delete(h, m, k, n.r)
            return h.mk(n.l, n.k, n.v, r)
        return join(h, n.l, n.r)
    if k < n.k:
        var l = delete(h, m, k, n.l)
        return h.mk(l, n.k, n.v, n.r)
    if k > n.k:
        var r = delete(h, m, k, n.r)
        return h.mk(n.l, n.k, n.v, r)
    return join(h, n.l, n.r)


def below(mut h: BHeap, k: Int, t: Int) -> Int:
    if t == E:
        return E
    var n = h.nodes[t]
    if k <= n.k:
        return below(h, k, n.l)
    var r = below(h, k, n.r)
    return h.mk(n.l, n.k, n.v, r)


def above(mut h: BHeap, k: Int, t: Int) -> Int:
    if t == E:
        return E
    var n = h.nodes[t]
    if n.k <= k:
        return above(h, k, n.r)
    var l = above(h, k, n.l)
    return h.mk(l, n.k, n.v, n.r)


def tree_union(mut h: BHeap, m: Int, l: Int, r: Int) -> Int:
    if l == E:
        return r
    if r == E:
        return l
    var a = h.nodes[l]
    var b = h.nodes[r]
    if m == UNION_6:
        var mid = tree_union(h, m, a.r, b.l)
        var right = h.mk(mid, b.k, b.v, b.r)
        return h.mk(a.l, a.k, a.v, right)
    if m == UNION_7 or m == UNION_8:
        if a.k == b.k:
            var ul = tree_union(h, m, a.l, b.l)
            var ur = tree_union(h, m, a.r, b.r)
            return h.mk(ul, a.k, a.v, ur)
        if a.k > b.k:
            return tree_union(h, m, r, l)
        if m == UNION_7:
            var mid = tree_union(h, m, a.r, b.l)
            var right = h.mk(mid, b.k, b.v, b.r)
            return h.mk(a.l, a.k, a.v, right)
        var lo = below(h, a.k, b.l)
        var ul = tree_union(h, m, a.l, lo)
        var hi = above(h, a.k, b.l)
        var rest = h.mk(hi, b.k, b.v, b.r)
        var ur = tree_union(h, m, a.r, rest)
        return h.mk(ul, a.k, a.v, ur)
    var lo = below(h, a.k, r)
    var ul = tree_union(h, m, a.l, lo)
    var hi = above(h, a.k, r)
    var ur = tree_union(h, m, a.r, hi)
    return h.mk(ul, a.k, a.v, ur)


# ---- the specification


def find(h: BHeap, k: Int, t: Int) -> Optional[Int]:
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


def to_list(h: BHeap, t: Int, mut out: List[Int]):
    """Appends key, value, key, value, ... in key order."""
    if t == E:
        return
    var n = h.nodes[t]
    to_list(h, n.l, out)
    out.append(n.k)
    out.append(n.v)
    to_list(h, n.r, out)


def items(h: BHeap, t: Int) -> List[Int]:
    var out = List[Int]()
    to_list(h, t, out)
    return out^


def is_bst(h: BHeap, t: Int) -> Bool:
    """Keys strictly increase in order, which is the same as the
    definition (every key in the left subtree below, every key in the
    right above, and both subtrees BSTs)."""
    var kv = items(h, t)
    for i in range(2, len(kv), 2):
        if kv[i - 2] >= kv[i]:
            return False
    return True


def same(a: Optional[Int], b: Optional[Int]) -> Bool:
    if a and b:
        return a.value() == b.value()
    return not a and not b


def tree_eq(h: BHeap, a: Int, b: Int) -> Bool:
    """Structural equality (Haskell's derived `==`)."""
    if a == E or b == E:
        return a == b
    var x = h.nodes[a]
    var y = h.nodes[b]
    return (
        x.k == y.k
        and x.v == y.v
        and tree_eq(h, x.l, y.l)
        and tree_eq(h, x.r, y.r)
    )


def delete_key(kv: List[Int], k: Int) -> List[Int]:
    var out = List[Int]()
    for i in range(0, len(kv), 2):
        if kv[i] != k:
            out.append(kv[i])
            out.append(kv[i + 1])
    return out^


def insert_sorted(kv: List[Int], k: Int, v: Int) -> List[Int]:
    """`Data.List.insert (k, v)` into a list sorted by key, without k."""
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


def union_model(a: List[Int], b: List[Int]) -> List[Int]:
    """`sort (unionBy ((==) on fst) a b)`: a's pairs, and b's whose key
    isn't in a, sorted."""
    var out = a.copy()
    for i in range(0, len(b), 2):
        var found = False
        for j in range(0, len(a), 2):
            if a[j] == b[i]:
                found = True
                break
        if not found:
            out = insert_sorted(out, b[i], b[i + 1])
    return out^


# ---- the workload


struct BstArgs(Copyable):
    var heap: BHeap
    var trees: List[Int]
    var keys: List[Int]
    var vals: List[Int]

    def __init__(out self):
        self.heap = BHeap()
        self.trees = List[Int]()
        self.keys = List[Int]()
        self.vals = List[Int]()


def arity(p: Int) -> Tuple[Int, Int, Int]:
    """How many trees, keys and values a property takes (in that order,
    as in the witnesses)."""
    if p == INSERT_VALID or p == INSERT_MODEL:
        return (1, 1, 1)
    if p == DELETE_VALID or p == DELETE_MODEL:
        return (1, 1, 0)
    if p == UNION_VALID or p == UNION_MODEL:
        return (2, 0, 0)
    if p == INSERT_POST or p == INSERT_DELETE or p == DELETE_INSERT:
        return (1, 2, 1)
    if p == DELETE_POST or p == DELETE_DELETE:
        return (1, 2, 0)
    if p == UNION_POST or p == DELETE_UNION:
        return (2, 1, 0)
    if p == INSERT_INSERT:
        return (1, 2, 2)
    if p == INSERT_UNION or p == UNION_DELETE_INSERT:
        return (2, 1, 1)
    if p == UNION_UNION_IDEM:
        return (1, 0, 0)
    return (3, 0, 0)  # UNION_UNION_ASSOC


def bespoke_tree(mut h: BHeap, mut data: ConjectureData) raises -> Int:
    """A tree built by inserting random pairs with the correct insert
    (ETNA's "correct" generator)."""
    var kvs = data.draw(
        lists(tuples(integers(0, MAX_KEY), integers(0, MAX_VAL)), max_size=20)
    )
    var t = E
    for kv in kvs:
        t = insert(h, 0, kv[0], kv[1], t)
    return t


def typed_tree(
    mut h: BHeap, mut data: ConjectureData, depth: Int
) raises -> Int:
    """Any tree (ETNA's "type-based" generator): empty or a node, half
    the time each, at most `depth` deep."""
    data.start_span(TREE_LABEL)
    var t = E
    if depth > 0 and data.draw(booleans()):
        var l = typed_tree(h, data, depth - 1)
        var k = data.draw(integers(0, MAX_KEY))
        var v = data.draw(integers(0, MAX_VAL))
        var r = typed_tree(h, data, depth - 1)
        t = h.mk(l, k, v, r)
    data.stop_span()
    return t


def read_tree(mut h: BHeap, s: Sexp, i: Int) raises -> Int:
    if s.head(i) == "E":
        return E
    var kids = s.kids(i)
    if len(kids) != 5 or s.head(i) != "T":
        raise Error("expected (T l k v r)")
    var l = read_tree(h, s, kids[1])
    var r = read_tree(h, s, kids[4])
    return h.mk(l, s.int(kids[2]), s.int(kids[3]), r)


struct Bst(Workload):
    comptime Args = BstArgs

    @staticmethod
    def name() -> String:
        return "bst"

    @staticmethod
    def mutants() -> List[String]:
        return [
            "none",
            "insert_1",
            "insert_2",
            "insert_3",
            "delete_4",
            "delete_5",
            "union_6",
            "union_7",
            "union_8",
        ]

    @staticmethod
    def properties() -> List[String]:
        return [
            "InsertValid",
            "DeleteValid",
            "UnionValid",
            "InsertPost",
            "DeletePost",
            "UnionPost",
            "InsertModel",
            "DeleteModel",
            "UnionModel",
            "InsertInsert",
            "InsertDelete",
            "InsertUnion",
            "DeleteInsert",
            "DeleteDelete",
            "DeleteUnion",
            "UnionDeleteInsert",
            "UnionUnionIdem",
            "UnionUnionAssoc",
        ]

    @staticmethod
    def tasks() raises -> List[Task]:
        var out = List[Task]()
        var ms = Self.mutants()
        var ps = Self.properties()

        def add(m: String, p: String, w: String) raises {mut out, ms, ps}:
            out.append(Task(index_of(ms, m), index_of(ps, p), w))

        add("insert_1", "InsertPost", "((T E 2 1 E) 0 2 0)")
        add("insert_1", "InsertModel", "((T E 1 0 E) 0 0)")
        add("insert_1", "DeleteInsert", "((T E 1 0 E) 0 0 0)")
        add("insert_1", "InsertInsert", "(E 1 0 0 0)")
        add("insert_1", "InsertUnion", "(E (T E 1 1 E) 0 0)")
        add("insert_1", "UnionDeleteInsert", "((T E 2 0 E) E 0 0)")
        add("insert_2", "InsertPost", "((T E 0 1 E) 1 0 0)")
        add("insert_2", "InsertModel", "((T E -2 0 E) 0 0)")
        add("insert_2", "InsertDelete", "((T E 0 2 (T E 1 0 E)) 0 0 0)")
        add("insert_2", "DeleteInsert", "((T E 0 0 E) 0 1 0)")
        add("insert_2", "InsertInsert", "(E 0 1 0 0)")
        add("insert_2", "InsertUnion", "(E (T E 0 0 E) 1 0)")
        add("insert_2", "UnionDeleteInsert", "((T E -2 0 E) E 0 0)")
        add("insert_3", "InsertPost", "((T E 3 0 E) 3 3 1)")
        add("insert_3", "InsertModel", "((T E 0 1 E) 0 0)")
        add("insert_3", "InsertDelete", "((T (T E 0 0 E) 2 0 E) 2 2 0)")
        add("insert_3", "InsertInsert", "(E 0 0 1 0)")
        add("insert_3", "InsertUnion", "(E (T E 0 0 E) 1 0)")
        add("insert_3", "UnionDeleteInsert", "((T E -2 2 E) E -2 0)")
        add("delete_4", "DeleteModel", "((T E 0 0 E) 1)")
        add("delete_4", "DeletePost", "((T E 0 0 E) 1 0)")
        add("delete_4", "DeleteDelete", "((T (T (T E 0 0 E) 3 5 E) 5 0 E) 5 3)")
        add("delete_4", "DeleteInsert", "(E 0 1 0)")
        add("delete_4", "DeleteUnion", "((T E -1 0 E) (T E 0 1 E) -1)")
        add("delete_4", "InsertDelete", "(E 0 1 0)")
        add("delete_4", "UnionDeleteInsert", "((T E 0 1 E) (T E 1 0 E) 0 0)")
        add("delete_5", "DeleteModel", "((T (T E 1 0 E) 3 0 E) 1)")
        add("delete_5", "DeletePost", "((T (T E 2 0 E) 4 1 E) 2 2)")
        add("delete_5", "DeleteDelete", "((T E -4 0 (T E 4 4 E)) 4 -4)")
        add("delete_5", "DeleteInsert", "((T E 2 0 E) -2 -2 0)")
        add(
            "delete_5",
            "DeleteUnion",
            "((T E -1 0 (T E 0 0 E)) (T E -2 2 E) -1)",
        )
        add("delete_5", "UnionDeleteInsert", "((T (T E -1 0 E) 0 0 E) E 0 0)")
        add("union_6", "UnionValid", "((T E 0 0 E) (T E 0 0 E))")
        add("union_6", "UnionPost", "((T E 0 0 (T E 1 1 E)) (T E 0 0 E) 1)")
        add("union_6", "UnionModel", "((T E 0 0 E) (T E 0 0 E))")
        add("union_6", "DeleteUnion", "((T E 2 2 E) (T E -1 0 E) -1)")
        add("union_6", "InsertUnion", "(E (T E 0 0 E) 1 0)")
        add("union_6", "UnionDeleteInsert", "((T E 0 0 E) (T E 0 0 E) 0 0)")
        add(
            "union_6",
            "UnionUnionAssoc",
            "((T E 0 1 E) (T E 0 1 E) (T E 0 0 E))",
        )
        add("union_6", "UnionUnionIdem", "(T E 0 0 E)")
        # the Racket witness, (E (T E 0 2 (T E 0 0 E))), has a second tree
        # that isn't a search tree, so the precondition discards it
        add("union_7", "UnionValid", "((T E 1 0 E) (T (T E 0 0 E) 2 0 E))")
        add("union_7", "UnionPost", "((T (T E -2 0 E) 2 0 E) (T E 0 0 E) -2)")
        add("union_7", "UnionModel", "((T E -1 0 E) (T (T E -2 1 E) 0 0 E))")
        add("union_7", "DeleteUnion", "((T E 0 0 E) (T (T E 0 0 E) 2 0 E) 2)")
        add("union_7", "InsertUnion", "((T E 0 0 E) (T E 1 1 E) 1 0)")
        add("union_7", "UnionDeleteInsert", "((T (T E -1 0 E) 0 0 E) E 0 0)")
        add(
            "union_7",
            "UnionUnionAssoc",
            "((T E 0 0 E) (T E 1 0 E) (T E 1 1 E))",
        )
        add(
            "union_8",
            "UnionPost",
            "((T (T E 4 4 E) 2147483647 0 E) (T E 4 0 E) 4)",
        )
        add("union_8", "UnionModel", "((T (T E -2 0 E) 2 0 E) (T E -2 1 E))")
        add("union_8", "DeleteUnion", "((T (T E -2 0 E) 1 0 E) (T E 0 0 E) 1)")
        add("union_8", "InsertUnion", "((T E 2 2 E) (T E -1 1 E) -1 0)")
        add("union_8", "UnionDeleteInsert", "((T E -1 3 E) (T E 3 1 E) -1 0)")
        add(
            "union_8",
            "UnionUnionAssoc",
            "((T E 2 1 E) (T E 2 0 E) (T E 0 0 E))",
        )
        return out^

    @staticmethod
    def draw(
        generator: Int, property: Int, mut data: ConjectureData
    ) raises -> BstArgs:
        var a = BstArgs()
        var n = arity(property)
        for _ in range(n[0]):
            var t: Int
            if generator == GEN_BESPOKE:
                t = bespoke_tree(a.heap, data)
            else:
                t = typed_tree(a.heap, data, 5)
            a.trees.append(t)
        for _ in range(n[1]):
            a.keys.append(data.draw(integers(0, MAX_KEY)))
        for _ in range(n[2]):
            a.vals.append(data.draw(integers(0, MAX_VAL)))
        return a^

    @staticmethod
    def parse(property: Int, witness: String) raises -> BstArgs:
        var s = Sexp(witness)
        var a = BstArgs()
        var n = arity(property)
        var parts = List[Int]()
        if n[0] + n[1] + n[2] == 1:
            parts.append(s.root)
        else:
            parts = s.kids(s.root)
        if len(parts) != n[0] + n[1] + n[2]:
            raise Error(String("wrong number of inputs in ", witness))
        for i in range(n[0]):
            a.trees.append(read_tree(a.heap, s, parts[i]))
        for i in range(n[1]):
            a.keys.append(s.int(parts[n[0] + i]))
        for i in range(n[2]):
            a.vals.append(s.int(parts[n[0] + n[1] + i]))
        return a^

    @staticmethod
    def check(p: Int, m: Int, mut a: BstArgs) raises -> Optional[Bool]:
        ref h = a.heap
        var t = a.trees[0]
        for i in range(len(a.trees)):
            if not is_bst(h, a.trees[i]):
                return None
        var k = a.keys[0] if len(a.keys) > 0 else 0
        var k2 = a.keys[1] if len(a.keys) > 1 else 0
        var v = a.vals[0] if len(a.vals) > 0 else 0
        var v2 = a.vals[1] if len(a.vals) > 1 else 0
        var t2 = a.trees[1] if len(a.trees) > 1 else E
        if p == INSERT_VALID:
            return is_bst(h, insert(h, m, k, v, t))
        if p == DELETE_VALID:
            return is_bst(h, delete(h, m, k, t))
        if p == UNION_VALID:
            return is_bst(h, tree_union(h, m, t, t2))
        if p == INSERT_POST:
            var got = find(h, k2, insert(h, m, k, v, t))
            var want = Optional[Int](v) if k == k2 else find(h, k2, t)
            return same(got, want)
        if p == DELETE_POST:
            var got = find(h, k2, delete(h, m, k, t))
            var want = Optional[Int](None) if k == k2 else find(h, k2, t)
            return same(got, want)
        if p == UNION_POST:
            var got = find(h, k, tree_union(h, m, t, t2))
            var want = find(h, k, t)
            if not want:
                want = find(h, k, t2)
            return same(got, want)
        if p == INSERT_MODEL:
            var got = items(h, insert(h, m, k, v, t))
            return got == insert_sorted(delete_key(items(h, t), k), k, v)
        if p == DELETE_MODEL:
            return items(h, delete(h, m, k, t)) == delete_key(items(h, t), k)
        if p == UNION_MODEL:
            var got = items(h, tree_union(h, m, t, t2))
            return got == union_model(items(h, t), items(h, t2))
        if p == INSERT_INSERT:
            var inner = insert(h, m, k2, v2, t)
            var lhs = insert(h, m, k, v, inner)
            var rhs: Int
            if k == k2:
                rhs = insert(h, m, k, v, t)
            else:
                var first = insert(h, m, k, v, t)
                rhs = insert(h, m, k2, v2, first)
            return items(h, lhs) == items(h, rhs)
        if p == INSERT_DELETE:
            var d = delete(h, m, k2, t)
            var lhs = insert(h, m, k, v, d)
            var rhs: Int
            if k == k2:
                rhs = insert(h, m, k, v, t)
            else:
                var i = insert(h, m, k, v, t)
                rhs = delete(h, m, k2, i)
            return items(h, lhs) == items(h, rhs)
        if p == INSERT_UNION:
            var u = tree_union(h, m, t, t2)
            var lhs = insert(h, m, k, v, u)
            var i = insert(h, m, k, v, t)
            var rhs = tree_union(h, m, i, t2)
            return items(h, lhs) == items(h, rhs)
        if p == DELETE_INSERT:
            var i = insert(h, m, k2, v, t)
            var lhs = delete(h, m, k, i)
            var rhs: Int
            if k == k2:
                rhs = delete(h, m, k, t)
            else:
                var d = delete(h, m, k, t)
                rhs = insert(h, m, k2, v, d)
            return items(h, lhs) == items(h, rhs)
        if p == DELETE_DELETE:
            var d2 = delete(h, m, k2, t)
            var lhs = delete(h, m, k, d2)
            var d1 = delete(h, m, k, t)
            var rhs = delete(h, m, k2, d1)
            return items(h, lhs) == items(h, rhs)
        if p == DELETE_UNION:
            var u = tree_union(h, m, t, t2)
            var lhs = delete(h, m, k, u)
            var d1 = delete(h, m, k, t)
            var d2 = delete(h, m, k, t2)
            var rhs = tree_union(h, m, d1, d2)
            return items(h, lhs) == items(h, rhs)
        if p == UNION_DELETE_INSERT:
            var d = delete(h, m, k, t)
            var i = insert(h, m, k, v, t2)
            var lhs = tree_union(h, m, d, i)
            var u = tree_union(h, m, t, t2)
            var rhs = insert(h, m, k, v, u)
            return items(h, lhs) == items(h, rhs)
        if p == UNION_UNION_IDEM:
            return items(h, tree_union(h, m, t, t)) == items(h, t)
        # UNION_UNION_ASSOC
        var t3 = a.trees[2]
        var u12 = tree_union(h, m, t, t2)
        var lhs = tree_union(h, m, u12, t3)
        var u23 = tree_union(h, m, t2, t3)
        var rhs = tree_union(h, m, t, u23)
        return tree_eq(h, lhs, rhs)
