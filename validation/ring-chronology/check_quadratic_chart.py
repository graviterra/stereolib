"""Finite checks for paired-quadratic.tex. Python 3.10+, standard library only."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

X = tuple(range(16))
ALL = (1 << 16) - 1
P = 1009


def require(test, message):
    if not test:
        raise ValueError(message)


def extend(basis, row):
    """Insert into a row basis modulo P, preserving identity for dependencies."""
    a = list(row)
    for k, v in basis.items():
        if a[k]:
            a = [(x - a[k] * y) % P for x, y in zip(a, v)]
    for j, x in enumerate(a):
        if x:
            return {**basis, j: [(v * pow(x, -1, P)) % P for v in a]}
    return basis


def boxes(extra):
    """Return normalized sign patterns safe under the specified zero relations.

    The three-bit signs have the last physical group pinned. Variables 0..3
    are the first levels. Each position of extra is the group varying there.
    """
    options = [[i] + [j for j, k in enumerate(extra, 4) if i == k] for i in range(4)]
    tuples = sorted(product(*options), key=lambda x: sum(i >= 4 for i in x))
    n = 4 + len(extra)

    def vector(*iv):
        row = [0] * n
        for i, v in iv:
            row[i] += v
        return row

    reject = [vector((j, 1)) for j in range(n)]
    for opt in options:
        for i, j in combinations(opt, 2):
            reject.extend(vector((i, 1), (j, s)) for s in (1, -1))
    rows = [
        [
            vector(*((i, 1 - 2 * (s >> j & 1)) for j, i in enumerate(x)))
            for s in range(8)
        ]
        for x in tuples
    ]

    def visit(basis, sig):
        if len(sig) == len(tuples):
            yield basis
            return
        x = tuples[len(sig)]
        for s, row in enumerate(rows[len(sig)]):
            if not sig and s:
                continue
            if sum(j >= 4 for j in x) == 1 and any(
                j >= 4 and s >> i & 1 for i, j in enumerate(x)
            ):
                continue
            new = extend(basis, row)
            if any(extend(new, v) is new for v in reject):
                continue
            labels = sig + [s]
            if any(
                extend(new, v) is new
                for i, t in enumerate(labels)
                for j, v in enumerate(rows[i])
                if j != t
            ):
                continue
            yield from visit(new, labels)

    for basis in visit({}, []):
        if extra == [0, 1, 1]:

            def holds(*iv, basis=basis):
                return extend(basis, vector(*iv)) is basis

            def ladder(c, d, mid):
                if not any(holds((c, 1), (d, 2 * t)) for t in (-1, 1)):
                    return False
                for j in (0, 4, 1, 5, 6):
                    if j == mid:
                        continue
                    w = 1 if j in (0, 4) else 2
                    if not any(
                        holds((j, t), (mid, -1), (d, w * u))
                        for t, u in product((-1, 1), repeat=2)
                    ):
                        return False
                return True

            require(
                any(
                    ladder(c, d, mid) for c, d in ((2, 3), (3, 2)) for mid in (1, 5, 6)
                ),
                "unexpected box",
            )
        yield basis


# A subgroup of affine input permutations suffices. No group order is assumed.
MOVES = (
    tuple(i ^ 1 for i in X),
    tuple(2 * i % 16 + i // 8 for i in X),
    tuple(i ^ ((i & 1) * 2) for i in X),
)


def act(g, b):
    return sum(1 << g[i] for i in X if b >> i & 1)


def parts():
    seen = set()
    for size in range(1, 9):
        for index in combinations(X, size):
            a = sum(1 << i for i in index)
            if a in seen:
                continue
            table = {a: X}
            stack = [a]
            while stack:
                b = stack.pop()
                for g in MOVES:
                    c = act(g, b)
                    if c not in table:
                        table[c] = tuple(g[v] for v in table[b])
                        stack.append(c)
            seen.update(table)
            seen.update(ALL ^ t for t in table)
            yield a, table


def triples():
    for a, table in parts():
        if a.bit_count() > 5:
            continue
        inv = {v: tuple(p.index(x) for x in X) for v, p in table.items()}
        stab = set()
        for v, p in table.items():
            for g in MOVES:
                t = inv[act(g, v)]
                stab.add(tuple(t[g[p[x]]] for x in X))
        used = set()
        rest = ALL ^ a
        b = rest
        while b:
            c = rest ^ b
            if a.bit_count() <= b.bit_count() <= c.bit_count() and b not in used:
                stack = [b]
                while stack:
                    d = stack.pop()
                    if d in used:
                        continue
                    used.add(d)
                    stack.extend(act(g, d) for g in stab)
                    if d.bit_count() == (rest ^ d).bit_count():
                        stack.append(rest ^ d)
                yield a, b, c
            b = (b - 1) & rest


def sign_masks(colors):
    def add(row):
        while row:
            p = row.bit_length() - 1
            if p not in basis:
                basis[p] = row
                return
            row ^= basis[p]

    basis = {}
    for j in (0, 1, 2, 4, 8):
        add(1 << j)
    for i, j, k in combinations(X, 3):
        l = i ^ j ^ k
        if l > k and colors[i] ^ colors[j] ^ colors[k] ^ colors[l] == 0:
            add((1 << i) | (1 << j) | (1 << k) | (1 << l))
    free = sum(1 << j for j in X if j not in basis)
    t = free
    while True:
        v = t
        for i, row in sorted(basis.items()):
            v |= ((row & v).bit_count() & 1) << i
        yield v
        if not t:
            return
        t = (t - 1) & free


F = [[1 - 2 * ((i & j).bit_count() & 1) for j in X] for i in X]


def walsh(values):
    return [sum(a * b for a, b in zip(values, row)) for row in F]


def broaden(z, first=0):
    """All signed sums after flipping pairs in each nonzero magnitude class."""
    classes = {}
    for i, x in enumerate(z):
        if i >= first and x:
            classes.setdefault(abs(x), []).append(i)
    answers = set()
    for row in F:
        vals = {0}
        for e, ids in classes.items():
            t = sum(z[i] * row[i] for i in ids)
            fresh = range(-e * len(ids), e * len(ids) + 1, 2 * e)
            vals = {a + b for a in vals for b in fresh if (b - t) % (4 * e) == 0}
        answers.update(vals)
    return answers


def binary():
    cases = Counter()
    for mask, _ in parts():
        cases["partitions"] += 1
        colors = [mask >> i & 1 for i in X]
        require(
            len(list(sign_masks(colors))) <= 2,
            "expected len(list(sign_masks(colors))) <= 2",
        )
        z = walsh([1 - 2 * v for v in colors])
        if sum(bool(x) for x in z[1:]) <= 4:
            cases["small"] += 1
            continue
        raw = broaden(z, 1)
        require(len(raw) >= 4, "expected len(raw) >= 4")
        for a, b in combinations(raw, 2):
            t = Fraction(-a - b, 2)
            if t == z[0]:
                continue
            zz = [t.numerator] + [v * t.denominator for v in z[1:]]
            levels = {abs(v) for v in broaden(zz)}
            if 0 in levels or len(levels) > 3:
                continue
            n = sum(bool(x) for x in zz)
            h = max(Counter(abs(x) for x in zz if x).values())
            if len(levels) == 2:
                require(n == h == 8, "expected n == h == 8")
            else:
                require(
                    len(levels) == 3 and n <= 10 and (n <= 8 or h >= 7),
                    "expected len(levels) == 3 and n <= 10 and (n <= 8 or h >= 7)",
                )
            cases[len(levels), n, h] += 1
    return cases


def candidates(u, v):
    """Find a necessary equality on r by a formal equal-pair flip."""
    for i, j in combinations(X, 2):
        if not (u[i] or v[i]) or (u[i], v[i]) not in ((u[j], v[j]), (-u[j], -v[j])):
            continue
        a, b = u[:], v[:]
        for k in (i, j):
            a[k] *= -1
            b[k] *= -1
        for x, y in zip(walsh(a), walsh(b)):
            if abs(x) != 16 or y not in (0, -32, 32):
                return {
                    Fraction(t - y, x - s)
                    for s in (-16, 16)
                    for t in (0, -32, 32)
                    if x != s
                }
    # If formal swaps did not constrain r, use two levels of a quadratic twist.
    for twist in TWISTS:
        a = walsh([x * y for x, y in zip(u, twist)])
        b = walsh([x * y for x, y in zip(v, twist)])
        for i in range(1, 16):
            if abs(a[0]) != abs(a[i]):
                return {
                    Fraction(t - b[0] + s * b[i], a[0] - s * a[i])
                    for t in (-64, -32, 0, 32, 64)
                    for s in (-1, 1)
                }
    raise AssertionError("Unrestricted parameter")


def twisted_triples(z, den):
    for twist in TWISTS:
        levels = sorted({abs(v) for v in walsh([x * y for x, y in zip(z, twist)])})
        if len(levels) != 3 or not levels[0]:
            return False
        a, b, c = levels
        for t, s in product((-1, 1), repeat=2):
            x, y, w = sorted((a, b * t, c * s))
            if y - x == w - y == 32 * den:
                break
        else:
            return False
    return True


def twists():
    pairs = list(combinations(range(4), 2))
    for mask in range(64):
        yield [
            (-1)
            ** sum(
                (mask >> p & 1) * (x >> i & 1) * (x >> j & 1)
                for p, (i, j) in enumerate(pairs)
            )
            for x in X
        ]


TWISTS = list(twists())


def ternary():
    cases = Counter()
    for a, b, c in triples():
        cases["partitions"] += 1
        colors = [(a >> i & 1) + 2 * (b >> i & 1) for i in X]
        for mask in sign_masks(colors):
            s = [1 - 2 * (mask >> i & 1) for i in X]
            u = walsh(s)
            for mid in range(3):
                cases["normalized patterns"] += 1
                v = walsh([2 * t * ((j - mid + 1) % 3 - 1) for j, t in zip(colors, s)])
                if sum(bool(x or y) for x, y in zip(u, v)) < 9:
                    continue
                cases["formal support"] += 1
                for r in candidates(u, v):
                    if r in (-2, -1, 0, 1, 2):
                        continue
                    den = r.denominator
                    z = [r.numerator * x + den * y for x, y in zip(u, v)]
                    count = Counter(abs(t) for t in z if t)
                    n = sum(count.values())
                    if n < 9 or n - sum(v - 3 for v in count.values() if v >= 7) < 6:
                        continue
                    cases["support"] += 1
                    if {abs(x) for x in broaden(z)} != {abs(x) for x in walsh(z)}:
                        continue
                    cases["swaps"] += 1
                    require(
                        not twisted_triples(z, den),
                        "expected not twisted_triples(z, den)",
                    )
    return cases


def replay():
    cube = len(list(boxes([0, 1, 2])))
    rectangle = len(list(boxes([0, 1, 1])))
    require((cube, rectangle) == (0, 12), "cancellation boxes")
    two = binary()
    require(two["partitions"] == 17, "binary partitions")
    three = ternary()
    require(
        three
        == {
            "partitions": 184,
            "normalized patterns": 2214,
            "formal support": 2121,
            "support": 6881,
            "swaps": 12,
        },
        "ternary totals",
    )
    return {
        "cube": cube,
        "rectangle": rectangle,
        "binary": {str(k): v for k, v in two.items()},
        "ternary": dict(three),
    }


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True, indent=2))
