"""One variable group and three constant-magnitude markers.

Uses NumPy for bounded integer matrix operations, with the manuscript's
check_sextet_charts and check_quadratic_chart modules on the import path.
"""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd

import numpy as np
from check_quadratic_chart import F, broaden, parts, require, walsh
from check_sextet_charts import PLANES, D, insert, marked_graphs, total

X = np.arange(16, dtype=np.int64)
W = np.array(F, dtype=np.int64)
TARGETS = tuple(product((-16, 16), repeat=3))
ZERO = (0, 0, 0)


def normalize(vector):
    u = tuple(map(int, vector))
    d = gcd(*u)
    if not d:
        return ZERO
    if next(a for a in u if a) < 0:
        d = -d
    return tuple(a // d for a in u)


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return normalize((y * w - z * v, z * u - x * w, x * v - y * u))


@lru_cache(None)
def normals(row):
    return tuple(normalize(a - b for a, b in zip(row, s)) for s in TARGETS)


@lru_cache(None)
def cut(rows):
    """Cover the weights by candidate subspaces. Extra weights are harmless."""
    possible = {(3, ZERO)}
    for row in rows:
        tests = normals(row)
        next_set = set()
        for dim, v in possible:
            if dim == 1:
                if sum(sum(a * b for a, b in zip(v, u)) == 0 for u in tests) == 1:
                    next_set.add((dim, v))
            elif dim == 2:
                fixed = tests.count(ZERO) + tests.count(v)
                if fixed == 1:
                    next_set.add((dim, v))
                elif fixed == 0:
                    for u in tests:
                        direction = cross(v, u)
                        if all(direction):
                            next_set.add((1, direction))
            elif ZERO in tests:
                next_set.add((dim, v))
            else:
                for u in tests:
                    if tests.count(u) == 1 and u.count(0) < 2:
                        next_set.add((2, u))
        possible = next_set
        if not possible:
            break
    return tuple(sorted(possible))


def constant_blocks():
    check = Counter()
    for mask, _ in parts():
        z = walsh([1 - 2 * (mask >> i & 1) for i in range(16)])
        if 0 in broaden(z):
            check["zero"] += 1
            continue
        labels = [i for i, x in enumerate(z) if x]
        if len(labels) != 1:
            require(len(labels) == 4 and total(labels) == 0, "constant support")
            require(all(abs(z[i]) == 8 for i in labels), "constant weight")
            require(sum(z[i] < 0 for i in labels) % 2 == 1, "constant signs")
        check[len(labels)] += 1
    return check


def available(f):
    """Quadratic masks from the aligned chart and the parity prefilter."""
    mask = [
        sum(1 << i for i in range(16) if (i & v).bit_count() & 1) for v in range(16)
    ]
    basis = {}
    for v in (65535, mask[1], mask[2], mask[4], mask[8]):
        insert(basis, v)
    table = {}
    for plane, _ in PLANES:
        i, j, k, _ = plane
        s = total(f[v] for v in plane)
        u, v = i ^ j, i ^ k
        table.setdefault(tuple(sorted((u, v, u ^ v))), set()).add(s)
        if not s:
            insert(basis, mask[u] & mask[v])
    directions = {}
    for values in table.values():
        if 0 in values:
            for a in values:
                insert(directions, a)
    return basis, len(directions) < 3


def marker_spectra(f, bent):
    """Choose marker characters and phases, setting the first phase to zero."""
    if bent:
        require(max(f) == 3, "projected rank")
        witnesses = []
        for j in range(1 << 10):
            h = np.zeros(16, dtype=np.int64)
            h[15] = 1
            h[[i for i in range(16) if i not in D]] = (j >> np.arange(10)) & 1
            if all(
                total(int(h[x]) for x in plane) == 0
                for plane, _ in PLANES
                if total(f[x] for x in plane) == 0
            ):
                witnesses.append(1 - 2 * h)
        require(len(witnesses) == 4, "majority bit")
        table = np.vstack([W[np.ix_(np.arange(4), f)], witnesses])
        bases = [
            (i, j, k) for i, j in combinations(range(1, 4), 2) for k in range(4, 8)
        ]
    else:
        table = W[np.ix_(np.arange(8), f)]
        bases = [(i, j, k) for i, j, k in combinations(range(1, 8), 3) if i ^ j ^ k]
    params = np.array(
        [(*basis, 0, p, q) for basis in bases for p, q in product(X, repeat=2)]
    )
    labels = params[:, 3:]
    spectrum = (table @ W)[params[:, :3, None], labels[:, :, None] ^ X].transpose(
        0, 2, 1
    )
    extra = (labels[:, : 2 if bent else 3, None] == X).any(axis=1)
    return spectrum, extra


def check(f, bent, count):
    base, admissible = available(f)
    if not admissible and not bent:
        return
    count["charts"] += 1
    spectra, extra = marker_spectra(f, bent)
    count["signatures"] += len(spectra)
    # Encoding each formal coefficient by a balanced radix 33 preserves
    # equality and equality up to sign since each entry has magnitude <= 16.
    code = spectra @ np.array((1, 33, 1089))
    i, j = np.array(list(combinations(range(16), 2))).T
    forbidden = np.where(W[i ^ j][:, D].sum(axis=1) > 0, -1, 1)
    need = (~(extra[:, i] & extra[:, j])) * forbidden
    keep = ((code != 0) | extra).all(axis=1)
    keep &= ~((code[:, i] == need * code[:, j]) & (need != 0)).any(axis=1)
    count["formal"] += int(keep.sum())
    for t in np.flatnonzero(keep):
        masks = base.copy()
        first = {0: 0}
        for k, a in enumerate(abs(code[t])):
            if a in first:
                insert(masks, first[a] ^ (1 << k))
            else:
                first[a] = 1 << k
        signs = 1 - 2 * ((np.array(list(masks.values()))[:, None] >> X) & 1)
        rows = ((signs[:, None, :] * W) @ spectra[t]).reshape(-1, 3)
        # These sums are at most 256 per coordinate in absolute value.
        encoded = rows @ np.array((1, 1024, 1024**2))
        distinct = rows[np.unique(abs(encoded), return_index=True)[1]]
        tests = tuple(
            sorted(
                max((a, b, c), (-a, -b, -c))
                for a, b, c in (tuple(map(int, r)) for r in distinct)
            )
        )
        for d, vec in cut(tests):
            require(d == 1, "unresolved plane")
            count["rays"] += 1
            z = spectra[t] @ np.array(vec)
            if ((z != 0) | extra[t]).all():
                require(
                    ((z[i] == z[j] * need[t]) & (need[t] != 0)).any(),
                    "surviving weights",
                )


def main():
    const = constant_blocks()
    require(const == {"zero": 14, 1: 1, 4: 2}, "constant cases")
    charts, _, _ = marked_graphs()
    require(len(charts) == 492, "marked graphs")
    regular, bent = Counter(), Counter()
    for f, _ in charts.values():
        check(f, False, regular)
        if max(f) <= 3:
            check(f, True, bent)
    require(
        regular
        == {"charts": 141, "signatures": 1010688, "formal": 22048, "rays": 1941},
        "even totals",
    )
    require(
        bent == {"charts": 1, "signatures": 3072, "formal": 1152, "rays": 27},
        "odd totals",
    )
    print(
        json.dumps(
            {
                "constant": {str(k): v for k, v in const.items()},
                "even": regular,
                "odd": bent,
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
