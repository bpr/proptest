def f(l: List[Int]) -> Int:
    guard case [a, *_] = l else:
        return -1
    return a


def main():
    print(f([4, 5]))
