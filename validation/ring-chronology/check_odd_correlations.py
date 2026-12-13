"""Check cyclic correlations directly, by binomial sums and by a necklace census."""

import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, prod
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from odd_correlations import compare, example_seven, krawtchouk


def direct(word, selected):
    return sum(
        prod(1 - 2 * int(word[(i + j) % len(word)]) for j in selected)
        for i in range(len(word))
    )


def checks():
    for n in range(1, 41):
        for k in range(min(n, 9) + 1):
            for d in range(n + 1):
                assert krawtchouk(n, d, k) == sum(
                    (-1) ** j * comb(d, j) * comb(n - d, k - j) for j in range(k + 1)
                )
    rng = Random(7129)
    pairs = 0
    for n in range(1, 11):
        words = ["".join(t) for t in product("01", repeat=n)]
        for a, b in (
            product(words, repeat=2)
            if n <= 5
            else (rng.choices(words, k=2) for _ in range(24))
        ):
            result = compare(a, b)
            pairs += 1
            for k, actual in result["squared_distances"].items():
                score = sum(
                    (direct(a, s) - direct(b, s)) ** 2
                    for s in combinations(range(n), k)
                )
                assert Fraction(actual) * n * n == score
            if result["positions"]:
                assert direct(a, result["positions"]) != direct(b, result["positions"])
    print("Independent subset comparisons", pairs)
    print("Non-rotation zero class", compare("010101", "000111"))


def necklaces(n):
    # Every binary necklace has one lexicographically least representative.
    # Extend a periodic prefix either periodically or by raising its next bit.
    a = [0] * (n + 1)

    def extend(t, p, value):
        if t > n:
            if n % p == 0:
                yield value
            return
        a[t] = a[t - p]
        yield from extend(t + 1, p, 2 * value + a[t])
        if a[t - p] == 0:
            a[t] = 1
            yield from extend(t + 1, t, 2 * value + 1)

    yield from extend(1, 1, 0)


def first(n):
    m = (1 << n) - 1
    # Gaps of a triple can be cyclically permuted and reversed without
    # changing vanishing. Repeated gaps imply a reflection fixing the triple.
    triples = [
        (a, a + b) for a in range(1, n) for b in range(a + 1, n - a) if b < n - a - b
    ]
    cnt = 0
    for x in necklaces(n):
        cnt += 1
        if x.bit_count() * 2 > n:
            continue  # Complement leaves the first nonzero order unchanged.
        r = [((x >> i) | (x << (n - i))) & m for i in range(n)]
        reverse = int(f"{x:0{n}b}"[::-1], 2)
        if reverse in r or (x ^ m) in r:
            continue  # Mirror matches via reflection or rotation.
        if all(
            (x ^ r[a] ^ r[b]).bit_count() == (x ^ r[-a] ^ r[-b]).bit_count()
            for a, b in triples
        ):
            return f"{x:0{n}b}"
    # Independently check that the necklace enumeration has the expected size.
    assert cnt * n == sum(2 ** gcd(i, n) for i in range(n))
    print(n, cnt, "necklaces exhausted")
    return None


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    checks()
    for n in range(3, 25):
        w = first(n)
        if w is not None:
            break
    assert w == "000000010000010101000101"
    print("First chiral word with vanishing triple contrast", w)
    assert compare(w, w[::-1])["first_difference"] == 5
    a = example_seven()
    assert len(a) == 720
    assert all(a[i:] + a[:i] != a for i in range(1, 720))
    observed = compare(a, a[::-1])
    assert observed["first_difference"] == 7
    assert observed["squared_distances"] == {
        1: "0",
        3: "0",
        5: "0",
        7: "13249806336000",
    }
    for I in (observed["positions"], [0, 1, 2, 3, 4, 5, 11]):
        z = direct(a, I) - direct(a, [-i for i in I])
        print("720 positions", I, "odd contrast numerator", z, "over", 2 * len(a))
        assert abs(z) == 64

    # Earlier single-residue choice had a fifth-order contrast.
    def single(i):
        if i % 2 == 0:
            return a[i]
        g = 1 if i % 5 == int(i % 3 == 1) else -1
        return str(int((g if i % 8 in (1, 7) else -g) < 0))

    old = "".join(map(single, range(720)))
    s = (0, 1, 4, 5, 14)
    assert direct(old, s) - direct(old, [-i for i in s]) == 96
    assert compare(old, old[::-1])["first_difference"] == 5
    print("Rejected single-residue construction, order five, numerator 96.")


if __name__ == "__main__":
    main()
