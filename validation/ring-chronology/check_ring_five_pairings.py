"""Check the two five-edge tilings and every common three-block partition.

An orientation word has five bits, one per edge. Complementing all bits
does not change the class, so pin bit five to zero. Edges 1,2 and 3,4
belong to opposite two-edge stars. Edge 5 forms the remaining component.
This calculation concerns the possible orientation lists after conditioning.
It does not assume every family can occur in one homogeneous sign system.
"""

import json
from collections import Counter
from itertools import combinations, product

WordList = tuple[int, ...]
Partition = tuple[int, ...]
FULL = 31
WORDS = range(16)
PLANES = {
    "P13": (1, 4, 5),
    "P14": (1, 8, 9),
    "P23": (2, 4, 6),
    "P24": (2, 8, 10),
    "Q1": (5, 10, 15),
    "Q2": (6, 9, 15),
}


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise AssertionError(detail)


def pin(word: int) -> int:
    return word ^ FULL if word & 16 else word


def differences(words: WordList) -> WordList:
    return tuple(sorted({x ^ y for x, y in combinations(words, 2)}))


def lists() -> tuple[dict[WordList, list[WordList]], WordList]:
    """Compute the forbidden differences and compare with direct sum counts."""
    stars = ((3, 4, 8, 16), (1, 2, 12, 16))
    layers = [tuple(map(pin, row)) for row in stars]
    forbidden = set().union(*(differences(layer) for layer in layers))
    require(forbidden == {3, 7, 11, 12, 13, 14}, forbidden)
    by_plane: dict[WordList, list[WordList]] = {}
    expected = Counter(WORDS)
    for fiber in combinations(WORDS, 4):
        delta = differences(fiber)
        tiles = all(
            Counter(x ^ y for x in fiber for y in row) == expected for row in layers
        )
        require(tiles == forbidden.isdisjoint(delta), fiber)
        if tiles:
            require({x ^ fiber[0] for x in fiber} == {0, *delta}, fiber)
            by_plane.setdefault(delta, []).append(fiber)
    require(set(by_plane) == set(PLANES.values()), by_plane)
    require(all(len(group) == 4 for group in by_plane.values()), by_plane)
    return by_plane, tuple(sorted(forbidden))


def partitions() -> dict[Partition, WordList]:
    """Each part represents an arbitrary common flip on its edges."""
    out = {}
    for colors in product(range(3), repeat=5):
        if len(set(colors)) != 3:
            continue
        blocks = tuple(
            sorted(
                sum(1 << i for i, c in enumerate(colors) if c == j) for j in range(3)
            )
        )
        # Modulo reversal each nonempty proper union is a single block.
        out[blocks] = tuple(sorted(map(pin, blocks)))
    shapes = Counter(tuple(sorted(x.bit_count() for x in part)) for part in out)
    require(shapes == {(1, 2, 2): 15, (1, 1, 3): 10}, shapes)
    return out


def readings(word: int, part: Partition) -> int:
    """Read agreement with one fixed root in each block."""
    value = 0
    for block in part:
        ports = [i for i in range(5) if block & (1 << i)]
        for i in ports[1:]:
            value = (value << 1) | (((word >> i) ^ (word >> ports[0])) & 1)
    return value


def replay() -> dict:
    by_plane, forbidden = lists()
    blocks = partitions()
    for part, diagonal in blocks.items():
        for delta, fibers in by_plane.items():
            for fiber in fibers:
                exact = {readings(x, part) for x in fiber} == set(range(4))
                require(exact == set(delta).isdisjoint(diagonal), (fiber, part))

    failed: list[frozenset[str]] = []
    minimal = []
    sizes = {}
    rescued = 0
    for n in range(1, len(PLANES) + 1):
        good = bad = 0
        for names in combinations(PLANES, n):
            family = frozenset(names)
            union = set().union(*(PLANES[name] for name in family))
            valid = [part for part, diag in blocks.items() if union.isdisjoint(diag)]
            paired = [part for part in valid if all(x.bit_count() <= 2 for x in part)]
            if valid and not paired:
                rescued += 1
            matching = {"P13", "P24"} <= family or {"P14", "P23"} <= family
            obstructed = matching and bool(family & {"Q1", "Q2"})
            require(obstructed == (not paired), names)
            if paired:
                good += 1
            else:
                bad += 1
                if not any(other < family for other in failed):
                    minimal.append(names)
                failed.append(family)
        sizes[n] = {"admit_pairing": good, "obstructed": bad}
    require(len(failed) == 21 and len(minimal) == 4, failed)
    require(rescued == 0, rescued)
    return {
        "four_sets": sum(1 for _ in combinations(WORDS, 4)),
        "tiling_both": sum(map(len, by_plane.values())),
        "forbidden": forbidden,
        "planes": PLANES,
        "partitions": len(blocks),
        "families": sum(sum(counts.values()) for counts in sizes.values()),
        "admit_pairing": sum(counts["admit_pairing"] for counts in sizes.values()),
        "obstructed": len(failed),
        "families_by_size": sizes,
        "minimal_obstructions": minimal,
        "rescued_by_other_partitions": rescued,
    }


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
