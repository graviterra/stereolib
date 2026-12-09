"""Compare direct harmonic coordinates and rooted-forest determinant averages, exactly."""

from fractions import Fraction as F
from itertools import product


def det(a, b, c, d):
    v, w, u = ([r - s for r, s in zip(k, a)] for k in (b, c, d))
    return sum(
        v[i] * (w[(i + 1) % 3] * u[(i + 2) % 3] - w[(i + 2) % 3] * u[(i + 1) % 3])
        for i in range(3)
    )


def check(adj, coords, weights, q):
    a, b = adj
    p, r = ({v: F(x, sum(w)) for v, x in zip(n, w)} for n, w in zip(adj, weights))
    alpha, beta = p[1], r[0]
    den = 1 - alpha * beta
    v = [sum(p[i] * coords[i][k] for i in a if i != 1) for k in range(3)]
    w = [sum(r[i] * coords[i][k] for i in b if i != 0) for k in range(3)]
    ys = {
        **coords,
        0: [(x + alpha * y) / den for x, y in zip(v, w)],
        1: [(y + beta * x) / den for x, y in zip(v, w)],
    }
    expected = det(*(ys[i] for i in q))
    num = tot = F(0)
    Ds = set()
    for i, j in product(a, b):
        if (i, j) == (1, 0):
            continue
        gp = {0: j if i == 1 else i, 1: i if j == 0 else j}
        d = det(*(coords[gp.get(k, k)] for k in q))
        Ds.add(d)
        tot += p[i] * r[j]
        num += d * p[i] * r[j]
    assert tot == den and num / tot == expected
    return expected, Ds


def main():
    xyz = {2: (0, 0, 0), 3: (1, 0, 0), 4: (0, 1, 0), 5: (0, 0, 1), 6: (0, 0, -1)}
    n = ((1, 2, 3, 4), (0, 2, 3, 5))
    _, ds = check(n, xyz, ((2, 3, 4, 5), (5, 2, 7, 1)), n[0])
    assert len(ds) == 2 and 0 in ds
    n = ((1, 2, 3, 4), (0, 2, 5, 6))
    lo, ds = check(n, xyz, ((1, 1, 1, 1), (1, 1, 30, 1)), n[0])
    hi, ds2 = check(n, xyz, ((1, 1, 1, 1), (1, 1, 1, 30)), n[0])
    assert lo * hi < 0 and ds == ds2 == {-1, 0, 1}
    flat, _ = check(n, xyz, ((1, 1, 1, 1), (1, 1, 30, 30)), n[0])
    assert not flat
    print(
        "Exact forest and harmonic determinant agree, with one forced sign, two attainable opposite signs and a flat intermediate."
    )


if __name__ == "__main__":
    main()
