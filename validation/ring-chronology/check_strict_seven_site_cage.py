"""Realize every chamber with all seven carbons strict, then quotient by graph relabelling."""

import sys
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from four_pole_ring_motion import det, weights
from strict_seven_site_cage import component, from_weights, plane_chart

BASE = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))


def representatives():
    for mask in range(1, 15, 2):
        part = tuple(i for i in range(4) if mask >> i & 1)
        u, v, _, cuts = plane_chart(part)
        centre = [
            Fraction(1, 2 * (len(part) if i in part else 4 - len(part)))
            for i in range(4)
        ]
        limits = (cuts[0] - 4, *cuts, cuts[-1] + 4)
        nb = len(cuts) + 1
        for bands in combinations_with_replacement(range(nb), 3):
            samples = [
                limits[k] + Fraction(j + 1, 4) * (limits[k + 1] - limits[k])
                for j, k in enumerate(bands)
            ]
            for order, sense in product(permutations(range(3)), (1, -1)):
                s12, s13, s23 = samples[::sense]
                t = (s23 - s13) / (s23 - s12)
                offsets = [
                    (0,) * 4,
                    tuple(t * (s12 * x + y) for x, y in zip(u, v, strict=True)),
                    tuple(s13 * x + y for x, y in zip(u, v, strict=True)),
                ]
                scale = 1 / (8 * (1 + max(abs(e) for row in offsets for e in row)))
                rows = [()] * 3
                for i, delta in zip(order, offsets, strict=True):
                    rows[i] = tuple(
                        x + scale * d for x, d in zip(centre, delta, strict=True)
                    )
                rows = tuple(rows)
                key = from_weights(1, rows)
                assert key == (1, part, order, sense, bands[::sense])
                yield rows, key


def explicit_hydrogens(base, apices):
    # Exactly tetrahedral centroid condition; each new H lies on its own
    # exterior corner ray, so new bonds do not cross the old tetrahedron.
    return tuple(
        tuple(4 * u[k] - sum(p[k] for p in apices) for k in range(3)) for u in base
    )


def valid_seven(base, poles):
    try:
        embedded(base + poles, [(i, 4 + j) for i in range(4) for j in range(3)])
    except ValueError:
        return False
    for u in base:
        if not det(*(tuple(x - y for x, y in zip(p, u, strict=True)) for p in poles)):
            return False
    return True


def main():
    witness = {}
    for rows, key in representatives():
        xyz = tuple(tuple(r[1:]) for r in rows)
        assert valid_seven(BASE, xyz)
        assert component(BASE, xyz) == key
        atoms = BASE + xyz + explicit_hydrogens(BASE, xyz)
        bonds = [(i, j) for i in range(4) for j in (4, 5, 6)] + [
            (i, 7 + i) for i in range(4)
        ]
        # Apply a strictly positive diagonal projectivity with a different
        # scale at each corner, which takes the plane away from the standard slice.
        diag = (2, 7, 1, 5)
        lifted = tuple(tuple(x * y for x, y in zip(w, diag, strict=True)) for w in rows)
        assert from_weights(1, lifted) == key
        for h in (-1, 1):
            key = (h, *key[1:])
            a = tuple((h * x, y, z) for x, y, z in atoms)
            embedded(a, bonds)
            assert component(a[:4], a[4:7]) == key
            for i in range(4):
                _, (bary,) = weights((*a[4:7], a[7 + i]), (a[i],))
                assert bary == (Fraction(1, 4),) * 4
            assert key not in witness
            witness[key] = rows
    assert len(witness) == 1248
    # Compute the action on chamber keys of five adjacent generating transpositions.
    perms4 = [
        tuple(i + 1 if i == k else i - 1 if i == k + 1 else i for i in range(4))
        for k in range(3)
    ]
    perms3 = [(1, 0, 2), (0, 2, 1)]
    seen = {}
    for start in witness:
        if start in seen:
            continue
        stack = [start]
        seen[start] = start
        while stack:
            key = stack.pop()
            hand = key[0]
            r = witness[key]
            adj = [
                from_weights(-hand, tuple(tuple(w[i] for i in p) for w in r))
                for p in perms4
            ]
            adj += [from_weights(hand, tuple(r[i] for i in p)) for p in perms3]
            for k in adj:
                if k not in seen:
                    seen[k] = start
                    stack.append(k)
                else:
                    assert seen[k] == start
    reps = set(seen.values())
    mirror = {k: seen[(-k[0], *k[1:])] for k in reps}
    assert all(mirror[v] == k for k, v in mirror.items())
    assert all(seen[(-k[0], *k[1:])] == mirror[v] for k, v in seen.items())
    fixed = sum(k == v for k, v in mirror.items())
    assert (len(reps), fixed, (len(reps) - fixed) // 2) == (12, 0, 6)
    print(
        "1,248 labelled components, all with explicit H coordinates, passed exact segment and strict-interior tests."
    )
    print(
        "Unnumbered classes, self-mirror classes, mirror pairs:",
        len(reps),
        fixed,
        (len(reps) - fixed) // 2,
    )
    rng = Random(178)
    for _ in range(600):
        rows = [tuple(rng.randint(1, 5) for _ in range(4)) for _ in range(3)]
        xyz = tuple(tuple(Fraction(x, sum(row)) for x in row[1:]) for row in rows)
        expected = valid_seven(BASE, xyz)
        try:
            component(BASE, xyz)
        except ValueError:
            assert not expected
        else:
            assert expected


if __name__ == "__main__":
    main()
