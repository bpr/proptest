# `mojo build` never finishes on this program.


@fieldwise_init
struct S(Movable):
    var x: Int


def may_raise() raises:
    pass


def f() raises:
    var s = S(0)
    for _ in range(1):
        s.x = 1
        may_raise()
    s.x = 2
    print(s.x)


def main() raises:
    f()
