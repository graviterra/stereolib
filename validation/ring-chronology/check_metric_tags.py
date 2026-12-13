"""Check the tagged Hadamard obstruction on small parameter values."""

from itertools import product


def signed_zero(values):
    sums = {0}
    for v in sorted(values, reverse=False):
        sums = {abs(x + s * v) for x in sums for s in (-1, 1)}
    return 0 in sums


def check(h):
    x = [h**i for i in range(h)]
    H = [[(-1) ** ((i & j).bit_count()) for i in range(h)] for j in range(h)]
    y = [sum(a * b for a, b in zip(x, row)) for row in H]
    assert [sum(a * b for a, b in zip(y, row)) for row in H] == [h * z for z in x]
    d = 4 * h
    X = x + y + [-u for u in x + y]
    assert sum(X) == 0 and all(X)
    B = 5 + 4 * sum(map(abs, X))
    T = [B ** (i + 1) for i in range(d)]
    U = sum(T)
    for a, t in zip(X, T):
        assert signed_zero([a, t, t + a]) and signed_zero([a, t, t - a])
        assert not signed_zero([t + a, t - a])
        assert signed_zero([t, t, 2 * t])
    assert signed_zero([U] + T)
    if h > 2:
        return
    count = 0
    for sig in product((-1, 1), repeat=d):
        ans = sum(a * s for a, s in zip(X, sig)) == 0
        count += ans
        assert ans == signed_zero([U] + [t + a * s for t, a, s in zip(T, X, sig)])
        doubled = [2 * t for s, t in zip(sig, T) if s == 1]
        if doubled:
            assert not signed_zero(X + doubled)
    print(
        f"h={h}, d={d}, p={6 * d + 1}, masks={2**d}, closed={count}, forbidden tag subsets={2**d - 1}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    check(1)
    check(2)
    check(4)
