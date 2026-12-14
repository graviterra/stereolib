"""Check a family with the first odd projected point at unbounded marker depth."""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_join_depth import depth_system
from ring_join_parity import join, side


def require(test):
    if not test:
        raise AssertionError("Unexpected depth certificate")


def reading(mask, p):
    return sum(((mask >> (2 * j)) ^ (mask >> (2 * j + 1))) % 2 << j for j in range(p))


def verify(h, t):
    a = depth_system(h, t)
    p = a.inputs
    d = 1 << p
    size = 1 << h
    require(a.width == 12 * h + 3 * d // 2 + 6 + 2 * p)
    cols = a.columns
    full = (1 << d) - 1
    require(len(set(cols) | {c ^ full for c in cols}) == 2 * a.width)
    rows = a.representatives()
    bits = list(range(p))
    bits[1], bits[2] = bits[2], bits[1]
    for i, r in enumerate(rows):
        expected = sum((i >> j & 1) << k for k, j in enumerate(bits))
        require(reading(r, p) == expected)
        require(reading(r >> (a.width - 2), 1) == i.bit_count() % 2)
        require(r.bit_count() % 2 == 0)
    model = side(a.width, rows)
    require(len(model.pivots) == d and model.height == h)
    require(model.slope is not None and model.normal is not None)
    # Each odd normal gives a constant-zero row function; use the
    # empty support at the sign level only as an orientation.
    for r in rows:
        require(
            sum(x * (1 - 2 * (r >> j & 1)) for j, x in enumerate(model.normal)) == 0
        )
    require(all(x % 2 for x in model.normal))
    require((model.slope + 1 - t * size).numerator % (2 * size) == 0)
    y = a.scaled_point()
    check_lift(a, y)
    require(y[-2:] == (-1, -1))
    require(all(x % size == 0 for x in y[:-2]))
    require([j for j, x in enumerate(y[: 2 * p]) if x] == ([2] if t else []))
    require(sum(y[2 * p : -2]) % (2 * size) == 0)
    require(y[2] == t * (-2) ** h)
    return a, model, tuple((reading(r, p), r >> (a.width - 2)) for r in rows)


def check_lift(system, lift):
    """Reconstruct twice the row coefficients from a sparse set of columns."""
    observed = dict(zip(system.columns, lift, strict=True))
    total = observed[0]
    b = [0] * len(system.charges)
    b[0] = total - observed[1]
    for start in range(0, 8 * system.depth, 8):
        first = 1 << start
        if start:
            link = (9 << (start - 8)) | first
            b[start] = total - observed[link] - b[start - 8] - b[start - 5]
        for j in (1, 2, 5, 6):
            b[start + j] = total - observed[first | (first << j)] - b[start]
        for j in (3, 4, 7):
            b[start + j] = total - observed[(first << 1) | (first << j)] - b[start + 1]
    for j in range(8 * system.depth, len(b)):
        b[j] = total - observed[1 << j]
    require(sum(b) == 2 * total)
    for mask, value in observed.items():
        while mask:
            unit = mask & -mask
            value += b[unit.bit_length() - 1]
            mask -= unit
        require(value == total)


def check_pairs(pair, wanted):
    (a, x, rx), (b, y, ry) = pair
    k = join(x, y)
    ext = (a.width - 2, b.width - 2)
    if wanted is None:
        require(k.normal is not None and k.odd_point is None)
        # Either side's exterior equation must evaluate to a function
        # of the common marker alone, with opposite values at the join.
        funcs = []
        for z, normal in ((a, k.normal[: ext[0]]), (b, k.normal[ext[0] :])):
            require(all(q % 2 for q in normal) and len(normal) == z.width - 2)
            f = {}
            for row in z.representatives():
                val = sum(q * (1 - 2 * (row >> j & 1)) for j, q in enumerate(normal))
                marker = row >> (z.width - 2)
                require(
                    f.setdefault(marker, val) == val
                    and f.setdefault(marker ^ 3, -val) == -val
                )
            funcs.append(f)
        require(all(funcs[0][i] + funcs[1][i] == 0 for i in range(4)))
        return
    require(k.depth == wanted and k.odd_point is not None and sum(k.odd_point) % 2)
    require(k.scaled_lifts is not None)
    u, v = k.scaled_lifts
    check_lift(a, u)
    check_lift(b, v)
    require(u[-2:] == v[-2:] and all(i % 2 for i in u[-2:]))
    require(tuple(i << wanted for i in k.odd_point) == u[:-2] + v[:-2])
    require(
        (
            sum(k.odd_point[: 2 * a.inputs])
            + sum(k.odd_point[ext[0] : ext[0] + 2 * b.inputs])
        )
        % 2
    )
    if a.depth == b.depth:
        # Pin the first empty column. The right side has one matching
        # orientation for every reading of matching parity.
        words = set()
        count = 0
        for i, r in rx:
            for j, s in ry:
                for orientation in (0, 3):
                    if s ^ orientation == r:
                        count += 1
                        words.add(i | (j << a.inputs))
        require(count == len(words) == 1 << (a.inputs + b.inputs - 1))
        require(all(w.bit_count() % 2 == 0 for w in words))


def main():
    reports = []
    cases = {}
    for h in (*range(1, 9), 12, 16):
        zero, one = [verify(h, t) for t in (0, 1)]
        a, b = zero[0], one[0]
        require(
            [
                j
                for j, (i, k) in enumerate(zip(a.columns, b.columns, strict=True))
                if i != k
            ]
            == [2, 3]
        )
        require(zero[2] == one[2])
        for child in (zero, one):
            check_pairs((child, child), None)
        check_pairs((zero, one), h)
        check_pairs((one, zero), h)
        cases[h] = (zero, one)
        reports.append(
            {
                "depth": h,
                "modulus": 2 << h,
                "arms_per_side": a.width,
                "observed_sites_after_join": 2 * a.inputs,
                "even_words": 1 << (2 * a.inputs - 1),
                "changed_sign_columns": [2, 3],
                "nonzero_visible_witness_index": 2,
                "normalized_residues": [(1 << h) * i - 1 for i in (0, 1)],
            }
        )
    cross = 0
    for h, (zero, one) in cases.items():
        for k, (other0, other1) in cases.items():
            if h < k:
                check_pairs((one, other0), h)
                check_pairs((one, other1), h)
                check_pairs((zero, other1), None)
                cross += 3
    print(
        json.dumps(
            {
                "model": "partial observation",
                "examples": reports,
                "unequal_depth_tests": cross,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
