struct Res(Copyable):
    var val: Int

    def __init__(out self, val: Int):
        self.val = val


struct X1(Copyable, Writable):
    var code: Int

    def __init__(out self, code: Int):
        self.code = code


def g(p1: Res) raises X1 -> Res:
    return Res(1)


def g(var p1: Res) raises X1 -> Int:
    return 2


def main() raises:
    # A value: the `var` overload, as without `raises` (prints 2).
    print(g(Res(2)))
