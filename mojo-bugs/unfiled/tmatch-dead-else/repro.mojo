# A `comptime match` on a type parameter in the `else` of a `comptime if`
# that the function's `where` makes dead fails to build: "'Tr0' value has
# no attribute '_enum_case_names'".


trait Tr0(ImplicitlyCopyable):
    comptime K0: Int


@fieldwise_init
struct A(Tr0):
    comptime K0 = 1
    var x: Int


def f[n: Int, T: Tr0](p: T) -> Int where n < 2:
    var r = 0
    comptime if n <= 1:
        r = 2
    else:
        comptime match T:  # error: 'Tr0' value has no attribute '_enum_case_names'
            case == Int:
                r = 1
    return r


def g[n: Int, T: Tr0](p: T) -> Int:
    # (fine: the dead branch is a literal condition's)
    var r = 0
    comptime if 1 < 0:
        r = 2
    else:
        comptime match T:
            case == Int:
                r = 1
    return r


def main():
    print(f[0](A(1)), g[0](A(1)))  # expected: 2 0
