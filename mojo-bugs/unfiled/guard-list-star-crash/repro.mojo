def f(l: List[Int]) -> Int:
    guard case [_, *m] = l else:
        return -1
    return len(m)


def main():
    print(f([4, 5, 6]))
