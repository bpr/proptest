def f(n: Int) -> Int:
    match n:
        case 7:
            return 1
        case 7 as b:
            return b
    return 0


def main():
    print(f(2))
