"""Check hydrogen exchanges on a 72-carbon cycle with one reversed lift.

Default output is a numerical JSON report. Use --xyz to write the two
216-atom frames instead. Carbon labels are fixed. At each carbon the two
hydrogens may exchange labels. All atom and parent indices are zero-based.
Distances in angstroms are illustrative geometric readings, not measurements.
"""

import argparse
import json
from collections.abc import Iterator
from itertools import combinations, product
from math import dist, sqrt
from typing import TypeAlias, cast

if __package__:
    from . import ring_tetrahedral_audit as ring
else:
    import ring_tetrahedral_audit as ring

Point: TypeAlias = tuple[float, float, float]
Pair: TypeAlias = tuple[int, int]
Pose: TypeAlias = list[Point]
N = 72
ATOMS = range(3 * N)
CC = 1.54
CH = 1.09
TOL = 1e-7
REJECT = 1e-3
FLIP = 5


def parent(atom: int) -> int:
    return atom if atom < N else (atom - N) // 2


def swap(atom: int, sites: set[int]) -> int:
    return atom ^ 1 if atom >= N and parent(atom) in sites else atom


def hops(i: int, j: int) -> int:
    if i == j:
        return 0
    d = abs(parent(i) - parent(j))
    return min(d, N - d) + (i >= N) + (j >= N)


def dot(a: Point, b: Point) -> float:
    return sum(u * v for u, v in zip(a, b))


def direction(a: Point, b: Point) -> Point:
    d = dist(a, b)
    return (b[0] - a[0]) / d, (b[1] - a[1]) / d, (b[2] - a[2]) / d


def complete(carbons: Pose) -> Pose:
    """The plus hydrogen follows the predecessor cross successor normal."""
    atoms = carbons.copy()
    for i, p in enumerate(carbons):
        u = direction(p, carbons[i - 1])
        v = direction(p, carbons[(i + 1) % N])
        x, y, z = u
        a, b, c = v
        normal = (y * c - z * b, z * a - x * c, x * b - y * a)
        for sign in (1, -1):
            # For unit vectors at tetrahedral angle the cross product has
            # length sqrt(8/9). Its coefficient below gives length sqrt(2/3).
            hx, hy, hz = [
                p[j] + CH * (-(u[j] + v[j]) / 2 + sign * sqrt(3) / 2 * normal[j])
                for j in range(3)
            ]
            atoms.append((hx, hy, hz))
        neighbors = [carbons[i - 1], carbons[(i + 1) % N], *atoms[-2:]]
        ring.require(abs(dist(p, neighbors[1]) - CC) < TOL, "C-C length")
        ring.require(
            all(abs(dist(p, q) - CH) < TOL for q in neighbors[2:]), "C-H length"
        )
        for q, r in combinations(neighbors, 2):
            ring.require(
                abs(dot(direction(p, q), direction(p, r)) + 1 / 3) < TOL, "angle"
            )
    return atoms


def frames() -> tuple[Pose, Pose]:
    base = ring.audit(4, 12, coordinates=True)
    ring.require(base["lift_indices"] == list(range(FLIP, N, 6)), "lift labels")
    rows = cast(list[list[float]], base["xyz"])
    carbons = [(CC * x, CC * y, CC * z) for x, y, z in rows]
    other = carbons.copy()
    x, y, z = other[FLIP]
    other[FLIP] = (x, y, -z)
    return complete(carbons), complete(other)


def read(pose: Pose, pair: Pair, sites: set[int]) -> float:
    a, b = pair
    return dist(pose[swap(a, sites)], pose[swap(b, sites)])


def choices(centers: list[int]) -> Iterator[tuple[str, set[int]]]:
    for bits in product((0, 1), repeat=len(centers)):
        yield "".join(map(str, bits)), {i for i, b in zip(centers, bits) if b}


def classify(delta: float) -> bool:
    ring.require(delta < TOL or delta > REJECT, "ambiguous distance comparison")
    return delta < TOL


def patches(first: Pose, second: Pose, observed: set[Pair]) -> dict[str, object]:
    """Test every two-hop ball and verify coverage of every short pair."""
    # Give each carbon the singleton support {i} and each hydrogen
    # the carbon triple {i-1,i,i+1}. Pairwise graph distances <=4 put
    # the union on one arc of width <=4. Its midpoint carbon (padding
    # the arc to width four) covers the whole patch within two steps.
    union: set[Pair] = set()
    identity = 0
    for i in range(N):
        atoms = [j for j in ATOMS if hops(i, j) <= 2]
        pairs = list(combinations(atoms, 2))
        centers = sorted({parent(a) for a in atoms if a >= N})
        ring.require(len(atoms) == 11 and len(centers) == 3, "ball size")
        union.update(pairs)
        matches = []
        for bits, sites in choices(centers):
            error = max(
                abs(read(first, p, set()) - read(second, p, sites)) for p in pairs
            )
            if classify(error):
                matches.append(bits)
        ring.require(bool(matches), "local exchange")
        identity += "000" in matches
    ring.require(union == observed, "ball coverage")
    return {
        "centers": N,
        "atoms_per_ball": 11,
        "pairs_per_ball": 55,
        "matched": N,
        "requiring_exchange": N - identity,
    }


def windows(first: Pose, second: Pose, radius: int) -> dict[str, object]:
    """Enumerate every maximal patch and every exchange on its H pairs."""
    union: set[Pair] = set()
    failures, required = [], []
    unique = 0
    for start in range(N):
        carbons = [(start + j) % N for j in range(radius + 1)]
        interior = carbons[1:-1]
        atoms = carbons + [N + 2 * i + e for i in interior for e in (0, 1)]
        pairs = [tuple(sorted((a, b))) for a, b in combinations(atoms, 2)]
        union.update(pairs)
        matches = [
            mask
            for mask, sites in choices(interior)
            if classify(
                max(abs(read(first, p, set()) - read(second, p, sites)) for p in pairs)
            )
        ]
        if not matches:
            failures.append(start)
        elif "0" * len(interior) not in matches:
            required.append(start)
        unique += len(matches) == 1
    expected = {p for p in combinations(ATOMS, 2) if hops(*p) <= radius}
    ring.require(union == expected, "maximal window coverage")
    if radius == 5:
        ring.require(unique == N and len(required) == 6, "unique local assignments")
    if radius == 6:
        ring.require(failures == [5, 71], "neighboring lifts become visible")
    return {
        "radius": radius,
        "windows": N,
        "atoms_per_window": 3 * radius - 1,
        "observations": len(expected),
        "unique_matches": unique,
        "requires_exchange_at_starts": required,
        "no_match_at_starts": failures,
    }


def contradiction(first: Pose, second: Pose) -> dict[str, object]:
    """Four radius-three readings on three hydrogen pairs form a conflict."""
    centers = [7, 8, 9]
    a, b, c = [N + 2 * i for i in centers]
    pairs = [(5, a), (a, b), (b, c), (11, c)]
    ring.require(all(hops(i, j) == 3 for i, j in pairs), "witness radius")
    rows = []
    for pair in pairs:
        subset = sorted({parent(a) for a in pair if a >= N})
        target = read(first, pair, set())
        readings = {key: read(second, pair, sites) for key, sites in choices(subset)}
        accepted = [
            key for key, value in readings.items() if classify(abs(value - target))
        ]
        rows.append(
            {
                "atoms": pair,
                "swap_sites": subset,
                "all_positive": round(target, 9),
                "flipped_by_bits": {k: round(v, 9) for k, v in readings.items()},
                "matching_bits": accepted,
            }
        )
    # Exhaustive over the only three variables present. Check minimality
    # by exhibiting a compatible assignment after deleting each one reading.
    errors = [
        [abs(read(first, p, set()) - read(second, p, sites)) for p in pairs]
        for _, sites in choices(centers)
    ]
    best = min(map(max, errors))
    ring.require(best > REJECT, "global inconsistency")
    for j in range(len(pairs)):
        ring.require(
            any(max(row[:j] + row[j + 1 :]) < TOL for row in errors), "minimal conflict"
        )
    return {
        "pairs": rows,
        "assignments_checked": len(errors),
        "matching_assignments": 0,
        "minimum_maximum_discrepancy": round(best, 9),
        "each_proper_subset_matches": True,
    }


def global_bound(
    first: Pose, second: Pose, pairs: set[Pair], radius: int
) -> dict[str, object]:
    """Bracket the global minimax error using seven variables and one full swap."""
    observed = [p for p in pairs if hops(*p) <= radius]
    centers = list(range(5, 12))
    restricted = [
        p
        for p in observed
        if p[1] >= N and all(parent(a) in centers for a in p if a >= N)
    ]

    def worst(rows: list[Pair], sites: set[int]) -> float:
        return max(abs(read(first, p, set()) - read(second, p, sites)) for p in rows)

    # Every assignment restricts to one of 128 masks. Dropping all other
    # constraints gives a lower bound; one global candidate gives an upper.
    lo = min(worst(restricted, sites) for _, sites in choices(centers))
    candidate = set(range(2, 8))
    hi = worst(observed, candidate)
    ring.require(lo > REJECT and abs(hi - lo) < TOL, "global minimax bracket")
    return {
        "radius": radius,
        "pairs": len(observed),
        "lower_bound_sites": centers,
        "lower_bound_pairs": len(restricted),
        "upper_bound_swaps": sorted(candidate),
        "approx_lower_bound": round(lo, 9),
        "approx_upper_bound": round(hi, 9),
    }


def nearest(pose: Pose) -> dict[str, object]:
    def closest(different: bool) -> dict[str, object]:
        d, i, j = min(
            (round(dist(pose[i], pose[j]), 8), i, j)
            for i, j in combinations(range(N, 3 * N), 2)
            if not different or parent(i) != parent(j)
        )
        return {"distance": d, "atoms": [i, j]}

    return {"any": closest(False), "different_parents": closest(True)}


def audit(first: Pose, second: Pose) -> dict[str, object]:
    through_five = {p for p in combinations(ATOMS, 2) if hops(*p) <= 5}
    pairs = {p for p in through_five if hops(*p) <= 4}
    carbon = {p for p in pairs if p[1] < N}
    changed = {
        p
        for p in pairs
        if not classify(abs(read(first, p, set()) - read(second, p, set())))
    }
    ring.require(not (carbon & changed), "carbon invariance")
    return {
        "units": "angstrom",
        "carbons": N,
        "hydrogens": 2 * N,
        "CC": CC,
        "CH": CH,
        "hydrogen_labels": "72+2*i, 73+2*i at carbon i; 1 means exchange",
        "reversed_lift": FLIP,
        "match_below": TOL,
        "reject_above": REJECT,
        "radius_4": {
            "pairs": len(pairs),
            "carbon_pairs": len(carbon),
            "changed_carbon_pairs": 0,
            "changed_before_exchange": len(changed),
            "balls": patches(first, second, pairs),
        },
        "radius_3_conflict": contradiction(first, second),
        "maximal_windows": [windows(first, second, r) for r in (5, 6)],
        "global_minimax_discrepancy": [
            global_bound(first, second, through_five, r) for r in (3, 4, 5)
        ],
        "nearest_HH": {
            "ties": "lexicographically first at eight decimal places",
            "all_positive": nearest(first),
            "flipped": nearest(second),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--xyz", action="store_true")
    args = parser.parse_args()
    first, second = frames()
    result = audit(first, second)
    if args.xyz:
        for title, pose in (("all positive", first), ("lift 5 reversed", second)):
            print(len(pose))
            print(f"C72H144, {title}, angstrom")
            for i, (x, y, z) in enumerate(pose):
                print(f"{'C' if i < N else 'H'} {x:.10f} {y:.10f} {z:.10f}")
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
