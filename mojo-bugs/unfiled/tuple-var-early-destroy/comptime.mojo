def first(a: Int) -> Int:
    if case (var b1, var b2) = (List[Int]([a]), 0):
        return b1[0]
    return -1


def main():
    comptime k = first(7)  # "accessing memory that was freed"
    print(k)
