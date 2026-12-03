# A `var` name bound out of a temporary tuple by a case pattern is
# destroyed after its last direct use, before a reference into it is read.
struct R(Copyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del", self.v)


def first(a: Int) -> Int:
    if case (var b1, var b2) = (List[R]([R(a)]), 0):
        return b1[0].v  # reads the freed buffer
    return -1


def main():
    print("run time:", first(7))  # expected 7
