"""Larger test for W03, k = 20 with four choices of strip tail."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

from itertools import pairwise

# z=(1+i*sqrt(8))/3. Each power is represented by two integers
# (x,y) in the basis (1,i*sqrt(8)), with common denominator D.
D = 2 * 3**5
power = {0: (D, 0)}
for j in range(1, 6):
    x, y = power[j - 1]
    power[j] = ((x - 8 * y) // 3, (x + y) // 3)
power[-1] = (D // 3, -D // 3)
assert all(x * x + 8 * y * y == D * D for x, y in power.values())


def turns(steps):
    ds = [b - a for a, b in pairwise(steps)]
    assert all(abs(t) == 1 for t in ds)
    return ds


def check(k, tail):
    q = (2 * k + 5) // 7  # ceiling of (2*k-1)/7, including k=0
    e, m = 3 * q + 3, 7 * q + 4
    w = [0, 1] * e + [2, 1] * m + [2, 3] * 2 + [4, 3] * m + [4, 5] * e
    assert len(w) == 40 * q + 32
    assert tuple(map(sum, zip(*(power[j] for j in w)))) == (0, 0)
    w += ([4, 5] * ((tail + 1) // 2))[:tail]
    old = turns(w)
    changed = set()
    for a in range(1, 2 * k + 2, 2):
        b = [2, 1] * a + [0, 1] + [0, -1] * (m - a - 1)
        r = [0, 1] * e + b + [0, 1] * 2 + b + [0, 1] * e
        r += ([0, 1] * ((tail + 1) // 2))[:tail]
        assert len(r) == len(w)
        change = {i for i, (u, v) in enumerate(zip(old, turns(r))) if u != v}
        assert len(change) == 6 and not (change & changed)
        changed.update(change)
        x = y = 0
        layers = []
        for (ax, ay), (bx, by) in pairwise(power[j] for j in [1] + r + [tail % 2]):
            # Rail points have the same planar coordinates. Their
            # vertical separation only increases squared distance.
            layers.append((x, y, x + (ax - bx) // 2, y + (ay - by) // 2))
            x += bx
            y += by
        assert len(layers) == len(w) + 1
        low = 2 * D**2
        for i, (x, y, s, t) in enumerate(layers):
            for u, v, c, d in layers[:i]:
                low = min(
                    low,
                    (x - u) ** 2 + 8 * (y - v) ** 2,
                    (s - c) ** 2 + 8 * (t - d) ** 2,
                    (x - c) ** 2 + 8 * (y - d) ** 2 + 2 * D**2 // 3,
                    (s - u) ** 2 + 8 * (t - v) ** 2 + 2 * D**2 // 3,
                )
        assert low == D**2
    return k + 1


print(sum(check(k, t) for k in (20,) for t in (0, 1, 2, 39)), "repairs")
