# `for ref y in o` over an Optional variable binds a mutable reference to
# a copy: writes through y are lost. Over a List they write through.


@fieldwise_init
struct S(Copyable, Writable):
    var a: Int


def main():
    var o = Optional[S](S(5))
    for ref y in o:
        y.a = 9
    var l = [S(5)]
    for ref y in l:
        y.a = 9
    # expected: 9 9
    print(o.value().a, l[0].a)
