"""Independent finite checks of the lattice and the two observed pairings.

Use the full sign half-difference matrix for the Smith calculation. For
fullness, check a small certificate in the columns, without searching an
exponential sign cube. See the proof in mate-geometry.tex.
"""

import json
import sys
from collections import defaultdict
from itertools import product
from math import gcd, prod
from pathlib import Path

from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_lattice_family import Family, construct


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise AssertionError(detail)


def certificate(f: Family) -> None:
    """Find all cross edges and supports avoiding each vertex for both signs."""
    cols = set(f.columns)
    require(() in cols, "missing anchor")
    for j in range(0, f.rows, 16):
        require(all((j + a, j + b) in cols for a in range(8) for b in range(8, 16)), j)
    d = f.rows // 16
    choices = defaultdict(list)
    for col in cols:
        v = [0] * d
        for i in col:
            v[i // 16] += 1 if i % 16 < 8 else -1
        if any(v):
            choices[tuple(v)].append(set(col))

    def avoids_every_vertex(supports: list[set[int]]) -> bool:
        return bool(supports) and not set.intersection(*supports)

    forcing = [
        v
        for v, ls in choices.items()
        if avoids_every_vertex(ls)
        and avoids_every_vertex(choices.get(tuple(-a for a in v), []))
    ]
    require(Matrix(forcing).rank() == d, "residual directions")


def invariants(orders: tuple[int, ...]) -> list[int]:
    """Compute invariant factors by gcd/lcm, without using the builder."""
    out = list(orders)
    for i in range(len(out)):
        for j in range(i + 1, len(out)):
            g = gcd(out[i], out[j])
            out[i], out[j] = g, out[i] * out[j] // g
    return [x for x in out if x != 1]


def character(mask: int, element: tuple[int, ...]) -> int:
    return sum(x for j, x in enumerate(element) if mask & (1 << j)) % 2


def test(
    orders: tuple[int, ...], total: int, visible: tuple[int, int], smith: bool
) -> dict:
    f = construct(orders, total, visible)
    n, width = f.rows, len(f.columns)
    full = (1 << n) - 1
    masks = tuple(sum(1 << i for i in c) for c in f.columns)
    require(width % 2 == 0 and all(0 <= m <= full for m in masks), "width")
    require(len({min(m, full ^ m) for m in masks}) == width, "equal arms")
    require(all(2 * m.bit_count() != n for m in masks), "anchor covariance")
    require(
        all(sum((m >> i) & 1 for m in masks) % 2 == 0 for i in range(n)), "sign product"
    )
    certificate(f)
    pairings = []
    for pairs in f.readings:
        require(
            len({i for pair in pairs for i in pair}) == 2 * len(pairs), "not disjoint"
        )
        words = tuple(masks[a] ^ masks[b] for a, b in pairs)
        pairings.append(words)
        observed = {
            sum(((w >> i) & 1) << j for j, w in enumerate(words)) for i in range(n)
        }
        require(
            observed == {x for x in range(2 * n) if x.bit_count() % 2 == 0}, "coverage"
        )
    require(pairings[0] == pairings[1], "different reading")
    require(
        sum(a != b for a, b in zip(*f.readings, strict=True)) == 1, "pair substitution"
    )
    generators = []
    for j, order in enumerate(orders):
        elems = tuple(int(i == j) for i in range(len(orders)))
        generators.append(f.lattice_point(elems))
        require(
            f.lattice_point(tuple(order * x for x in elems)) == (0,) * width, "period"
        )
    members = prod(orders)
    tests = (
        list(product(*(range(m) for m in orders)))
        if members <= 4096
        else [
            tuple(
                (pow(i + 2, 17 + j, m) + 2 * j + ((j >> i) & 1)) % m
                for i, m in enumerate(orders)
            )
            for j in range(32)
        ]
    )
    require(len(set(tests)) == len(tests), "duplicate test point")
    for elem in tests:
        z = f.lattice_point(elem)
        require(sum(z) % 2 == character(total, elem), "total character")
        for pairs, wanted in zip(f.readings, visible, strict=True):
            bits = [(z[a] + z[b]) % 2 for a, b in pairs]
            require(
                bits
                == [character(wanted, elem) if j == 2 else 0 for j in range(len(bits))],
                (elem, bits, wanted),
            )
    report = {
        "orders": orders,
        "arms": width,
        "representatives": n,
        "points": len(tests),
        "total": total,
        "visible": visible,
    }
    if smith:
        # Generate Γ with R₀ and (R₀−Rᵢ)/2. Full row rank checks real rank too.
        data = [[(1 - 2 * (m & 1)) for m in masks]]
        data.extend([[((m >> i) & 1) - (m & 1) for m in masks] for i in range(1, n)])
        diag = smith_normal_form(Matrix(data), domain=ZZ).diagonal()
        actual = [int(abs(x)) for x in diag if abs(x) != 1]
        require(actual == invariants(orders), (orders, actual))
        report["smith"] = actual
        # The class generators must saturate Γ, not just have the right parity.
        if generators:
            extended = smith_normal_form(
                Matrix([*data, *generators]), domain=ZZ
            ).diagonal()
            require(
                sum(x != 0 for x in extended) == n
                and all(abs(x) <= 1 for x in extended),
                "incomplete generators",
            )
    return report


def main() -> None:
    cases = [
        ((), 0, (0, 0)),
        ((2,), 1, (1, 1)),
        ((3,), 0, (0, 0)),
        ((4,), 0, (0, 1)),
        ((5,), 0, (0, 0)),
        ((6, 10), 1, (1, 2)),
        ((2, 2, 2, 2), 15, (5, 10)),
        ((3, 4, 6), 2, (0, 6)),
        ((7, 8), 2, (2, 0)),
        ((16, 4, 9, 2), 11, (1, 10)),
    ]
    checked = [test(*case, smith=True) for case in cases]
    large = test((2**40, 3**10, 10), 5, (1, 4), smith=False)
    # Change the group and characters, retaining every observed column, not just products.
    baseline = construct((), min_blocks=16)
    shared = 0
    for case in cases:
        instance = construct(*case, min_blocks=16)
        require(instance.readings == baseline.readings, "wiring changed")
        require(len(instance.columns) == len(baseline.columns), "different widths")
        positions = {
            i for pairing in instance.readings for edge in pairing for i in edge
        }
        require(
            all(instance.columns[i] == baseline.columns[i] for i in positions),
            "visible signs changed",
        )
        require(
            all(
                x == y or 1 + 64 * 16 <= j < 1 + 72 * 16
                for j, (x, y) in enumerate(
                    zip(instance.columns, baseline.columns, strict=True)
                )
            ),
            "column outside presentation changed",
        )
        shared = len(positions)
    for args in [
        ((1,), 0, (0, 0)),
        ((3,), 1, (0, 0)),
        ((2,), 0, (2, 0)),
        ((4,), -1, (0, 0)),
    ]:
        try:
            construct(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    print(
        json.dumps(
            {
                "full_smith": checked,
                "large_certificate_only": large,
                "common_layout": {
                    "arms": len(baseline.columns),
                    "representatives": baseline.rows,
                    "visible_positions": shared,
                    "instances": len(cases),
                },
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
