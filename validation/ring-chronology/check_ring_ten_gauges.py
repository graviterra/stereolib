"""Exclude a full three-dimensional gauge space in a shortest ten's span.

Fold ten-bit subsets modulo complement. The original ten singletons anchor
one section of the odd-subset space. A transversal of the gauge cosets
would add only weight-five points, since each folded triple has both
neighbors and nonneighbors among the singletons. The graph at folded
distance two must be a disjoint union of cliques. No lift assumptions
beyond these necessary conditions are used in the search.
"""

import json
from collections import Counter
from itertools import combinations_with_replacement, product

FULL = (1 << 10) - 1
PROFILES = (
    (0, 0, 0, 1, 2, 3, 4, 5, 6, 7),
    (1, 1, 2, 2, 3, 3, 4, 5, 6, 7),
)


def require(test: bool, message: str) -> None:
    if not test:
        raise AssertionError(message)


def fold(x: int) -> int:
    return min(x, x ^ FULL)


def edge(x: int, y: int) -> bool:
    return (x ^ y).bit_count() in (2, 8)


def gauges(labels: tuple[int, ...]) -> tuple[int, ...]:
    """Column labels encode the three binary gauge generators."""
    return tuple(
        sum(((h & x).bit_count() % 2) << i for i, x in enumerate(labels))
        for h in range(8)
    )


def orbit(labels: tuple[int, ...]) -> set[tuple[int, ...]]:
    """Basis changes and complements of generators, modulo index permutations."""
    images = set()
    for a, b, c in product(range(1, 8), repeat=3):
        if a == b or c in (a, b, a ^ b):
            continue
        values = [
            (a if x & 1 else 0) ^ (b if x & 2 else 0) ^ (c if x & 4 else 0)
            for x in labels
        ]
        for offset in range(8):
            images.add(tuple(sorted(v ^ offset for v in values)))
    return images


def domains(labels: tuple[int, ...]) -> dict[int, tuple[int, ...]]:
    """Reserve the anchor cosets and collect all eligible remaining points."""
    group = gauges(labels)

    def coset(x: int) -> int:
        return min(fold(x ^ g) for g in group)

    odd = [x for x in range(1 << 9) if x.bit_count() % 2]
    anchors = tuple(fold(1 << i) for i in range(10))
    occupied = {coset(x) for x in anchors}
    require(len(occupied) == 10, "Anchor collision")
    remaining = sorted({coset(x) for x in odd} - occupied)
    require(len(remaining) == 22, "Incorrect number of remaining cosets")
    choices = {k: [] for k in remaining}
    for x in odd:
        if x in anchors:
            continue
        degree = sum(edge(x, y) for y in anchors)
        if degree:
            require(degree < 10, "A new point could extend the anchor clique")
            continue
        require(x.bit_count() == 5, "Unexpected nonneighbor")
        key = coset(x)
        if key in choices:
            choices[key].append(x)
    return {k: tuple(v) for k, v in choices.items()}


def search(choices: dict[int, tuple[int, ...]]) -> list[int]:
    """Branch on the smallest domain. Reject only induced two-edge triples."""
    visits = Counter()

    def visit(chosen, pending):
        visits[len(chosen)] += 1
        require(pending, "Found a transversal satisfying the clique tests")
        key = min(pending, key=lambda k: (len(pending[k]), k))
        for x in pending[key]:

            def admissible(y, x=x):
                return all(edge(x, y) + edge(x, z) + edge(y, z) != 2 for z in chosen)

            updated = {
                k: tuple(y for y in candidates if admissible(y))
                for k, candidates in pending.items()
                if k != key
            }
            visit(chosen + (x,), updated)

    visit((), choices)
    return [visits[d] for d in range(max(visits) + 1)]


def main() -> None:
    # No nonzero gauge is a pair difference. In particular none is an
    # anchor edge, leaving only weights four and six before folding.
    eligible = {
        labels
        for labels in combinations_with_replacement(range(8), 10)
        if all(g.bit_count() in (4, 6) for g in gauges(labels)[1:])
    }
    covered = set()
    reports = []
    for labels in PROFILES:
        images = orbit(labels)
        require(covered.isdisjoint(images), "Repeated gauge orbit")
        covered.update(images)
        choices = domains(labels)
        counts = Counter(map(len, choices.values()))
        visits = search(choices)
        reports.append(
            {
                "labels": labels,
                "orbit_size": len(images),
                "cosets_by_domain_size": dict(sorted(counts.items())),
                "empty_cosets": [k for k, v in choices.items() if not v],
                "calls_by_depth": visits,
                "maximum_depth": len(visits) - 1,
                "transversals": 0,
            }
        )
    require(covered == eligible, "Gauge profiles do not exhaust admissible multisets")
    print(json.dumps({"multisets": len(eligible), "profiles": reports}, indent=2))


if __name__ == "__main__":
    main()
