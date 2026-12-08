# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""S-expressions, for reading the ETNA witnesses (`"((T E 2 1 E) 0 2 0)"`).

Mojo can't compile a struct holding a list of itself, so the nodes live in
one list and refer to their children by index.
"""


@fieldwise_init
struct SNode(Copyable):
    var atom: String
    """The atom's text; empty for a list."""
    var kids: List[Int]


struct Sexp(Movable):
    var nodes: List[SNode]
    var root: Int

    def __init__(out self, text: String) raises:
        self.nodes = List[SNode]()
        self.root = -1
        var stack = List[Int]()
        var atom = String()
        var bytes = text.as_bytes()
        for i in range(len(bytes) + 1):
            var c = Int(bytes[i]) if i < len(bytes) else 32
            var delim = c == 40 or c == 41 or c == 32 or c == 9 or c == 10
            if not delim:
                atom += chr(c)
                continue
            if atom.byte_length() > 0:
                _ = self._add(stack, SNode(atom, List[Int]()))
                atom = String()
            if c == 40:  # (
                var i_node = self._add(stack, SNode(String(), List[Int]()))
                stack.append(i_node)
            elif c == 41:  # )
                if len(stack) == 0:
                    raise Error(String("unbalanced ')' in ", text))
                _ = stack.pop()
        if len(stack) > 0 or self.root < 0:
            raise Error(String("unbalanced '(' in ", text))

    def _add(mut self, stack: List[Int], var node: SNode) raises -> Int:
        var i = len(self.nodes)
        self.nodes.append(node^)
        if len(stack) > 0:
            self.nodes[stack[len(stack) - 1]].kids.append(i)
        elif self.root < 0:
            self.root = i
        else:
            raise Error("more than one top-level expression")
        return i

    def is_atom(self, i: Int) -> Bool:
        return self.nodes[i].atom.byte_length() > 0

    def atom(self, i: Int) -> String:
        return self.nodes[i].atom

    def kids(self, i: Int) -> List[Int]:
        return self.nodes[i].kids.copy()

    def int(self, i: Int) raises -> Int:
        if not self.is_atom(i):
            raise Error("expected an integer, got a list")
        return atol(self.nodes[i].atom)

    def head(self, i: Int) -> String:
        """The name of a node: the atom itself, or a list's first atom
        (`(E)` and `E` both name `E`)."""
        if self.is_atom(i):
            return self.atom(i)
        ref kids = self.nodes[i].kids
        if len(kids) > 0 and self.is_atom(kids[0]):
            return self.atom(kids[0])
        return String()
