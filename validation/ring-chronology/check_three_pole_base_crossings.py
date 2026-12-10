"""Compare the two-cut theorem to explicit plane transfers and six-site Gale walls."""

import sys
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from six_vertex_ring_motion import QUADS, component_labels, gale_catalogue, realize
from three_pole_base_crossings import class_from_orders, motion_name
from three_pole_ring_motion import endpoint, one_side_name


@cache
def profiles(labels):
    return tuple(product(permutations(labels), repeat=3))


@cache
def normal(profile):
    return one_side_name(profile)


def transfer_graph(n):
    states, transfers = set(), set()
    for sides in product((0, 1), repeat=n):
        populations = [tuple(i for i, v in enumerate(sides) if s == v) for s in (0, 1)]
        for orders in product(*(profiles(labels) for labels in populations)):
            before = tuple(map(normal, orders))
            states.add(before)
            for s in (0, 1):
                source, dest = orders[s], orders[1 - s]
                for x in populations[s]:
                    # Check raw Cartesian extremal signs, independently of SCCs.
                    choices = [
                        tuple(k for k in (0, 1) if row[-1 if k else 0] == x)
                        for row in source
                    ]
                    for extremes in product(*choices):
                        if not any(extremes):
                            continue
                        src = tuple(tuple(z for z in row if z != x) for row in source)
                        dst = tuple(
                            row + (x,) if high else (x,) + row
                            for row, high in zip(dest, extremes, strict=True)
                        )
                        after = tuple(map(normal, (dst, src) if s else (src, dst)))
                        transfers.add((before, after, x))
    return states, transfers


def verify_partition(name_pairs):
    forward, backward = {}, {}
    for first, second in name_pairs:
        assert forward.setdefault(first, second) == second
        assert backward.setdefault(second, first) == first
    return len(forward)


def check_graphs():
    for n, expected in enumerate(
        ((1,), (1, 2), (1, 2, 6), (26, 28, 36, 48), (678, 732, 804, 888, 984))
    ):
        states, transfers = transfer_graph(n)
        found = []
        for r in range(n + 1):
            strict = tuple(range(r))
            parents = {s: s for s in states}

            def representative(k, parents=parents):
                while parents[k] != k:
                    parents[k] = parents[parents[k]]
                    k = parents[k]
                return k

            for a, b, x in transfers:
                if x not in strict:
                    parents[representative(a)] = representative(b)
            found.append(
                verify_partition(
                    (representative(s), class_from_orders(s, strict)) for s in states
                )
            )
        assert tuple(found) == expected
        print(f"{n} apices, counts by number of fixed apex sides: {found}")


def check_six_sites():
    es = frozenset(product(range(3), range(3, 6)))
    orders = {}
    for mask, dual in gale_catalogue().items():
        p = realize(dual)
        orders[mask] = endpoint(p[:3], p[3:])[1]
    for r in range(4):
        for strict in combinations(range(3), r):
            minors = frozenset(QUADS.index((0, 1, 2, i + 3)) for i in strict)
            reference = component_labels(es, minors)
            assert (
                verify_partition(
                    (c, class_from_orders(orders[m], strict))
                    for m, c in reference.items()
                )
                == (26, 28, 36, 48)[r]
            )
    print(
        "All 3,120 labelled six-site configurations agree with the independent "
        "Gale wall solver for each of the eight choices of marked apices."
    )


def check_planar():
    base = ((0, 0, 0), (1, 0, 0), (0, 1, 0))
    half = Fraction(1, 2)
    for x, y in ((2, 1), (-1, -1), (-1, 1), (half, half), (half, Fraction(1, 5))):
        others = ((Fraction(1, 7), Fraction(1, 9), 1),)

        def frame(z, x=x, y=y, others=others):
            return ((x, y, z), *others)

        names = [
            motion_name(base, frame(h), (1,))
            for h in (-Fraction(1, 1000), 0, Fraction(1, 1000))
        ]
        assert len(set(names)) == 1
        try:
            motion_name(base, frame(0), (0, 1))
        except ValueError:
            pass
        else:
            raise AssertionError("coplanar strict apex accepted")

    # Simultaneously move two legal planar stars to either or both sides.
    a, b = (half, Fraction(1, 4)), (-3, -3)
    # Verify geometric validity separately at every sampled perturbation.
    pts = [(*a, 0), (*b, 0)]
    planar = motion_name(base, pts)
    delta = Fraction(1, 1000)
    assert all(
        motion_name(base, ((*a, za), (*b, zb))) == planar
        for za, zb in product((-delta, delta), repeat=2)
    )

    collinear = ((0, 0, 0), (1, 0, 0), (2, 0, 0))
    stars = ((0, 1, 0), (0, 0, 1), (0, -1, -1))
    at_line = motion_name(collinear, stars)
    assert all(
        motion_name((*collinear[:2], (2, dy, dz)), stars) == at_line
        for dy, dz in product((-delta, delta), repeat=2)
    )


if __name__ == "__main__":
    check_planar()
    check_graphs()
    check_six_sites()
