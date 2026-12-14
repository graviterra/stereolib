"""Finite geometry of the eight-row boundary, independent of sign realization.

W is the even subsets of eight positions modulo complement. Representatives
omit bit seven. D translates the odd singleton torsor to W by the first
singleton. Only the size-eight section and clique hypotheses are inputs.
"""

import json
from collections import Counter, defaultdict
from collections.abc import Iterator
from itertools import combinations

Section = tuple[int, ...]
W = {x for x in range(128) if x.bit_count() % 2 == 0}


def fold(x: int) -> int:
    """Choose the representative omitting the last position."""
    return min(x, 255 ^ x)


D = tuple(fold(1 ^ (1 << i)) for i in range(8))
EDGES = {x ^ y for x, y in combinations(D, 2)}
FOURS = W - EDGES - {0}
NEIGHBORS = {v: sum(1 << (v ^ e) for e in EDGES) for v in W}
TYPES = {28: "star", 12: "split", 4: "matching", 0: "affine"}


def require(test: bool, message: str) -> None:
    if not test:
        raise AssertionError(message)


def sections(chosen: Section, candidates: int) -> Iterator[Section]:
    """Forbid exactly triples having two edges, in increasing point order."""
    if len(chosen) == 8:
        yield chosen
        return
    while candidates.bit_count() >= 8 - len(chosen):
        bit = candidates & -candidates
        candidates ^= bit
        v = bit.bit_length() - 1
        rest = candidates
        for u in chosen:
            if u ^ v in EDGES:
                rest &= ~(NEIGHBORS[u] ^ NEIGHBORS[v])
            else:
                rest &= ~(NEIGHBORS[u] & NEIGHBORS[v])
        yield from sections((*chosen, v), rest)


def canonical(section: Section) -> Section:
    """Every translate containing zero uses one of the section points."""
    return min(tuple(sorted(x ^ y for x in section)) for y in section)


def edge_set(section: Section) -> frozenset[int]:
    return frozenset(x ^ y for x, y in combinations(section, 2) if x ^ y in EDGES)


def odd(x: int, y: int) -> bool:
    return bool((x & y).bit_count() % 2)


def check_section(section: Section) -> str:
    """Check clique sizes, the edge character and the underlying index blocks."""
    edges = edge_set(section)
    for e in EDGES:
        endpoints = {x for x in section if x ^ e in section}
        ones = {x for x in section if odd(x, e)}
        if e in edges:
            require(len(endpoints) == 2, "Repeated edge")
            require(endpoints in (ones, set(section) - ones), "Edge character")
        else:
            require(len(ones) == 4, "Unbalanced nonedge")
    kind = TYPES[len(edges)]
    size = {"star": 8, "split": 4, "matching": 2, "affine": 1}[kind]
    for points in (section, D):
        for x in points:
            group = {y for y in points if x == y or x ^ y in edges}
            require(len(group) == size, "Wrong clique size")
            require(all(a ^ b in edges for a, b in combinations(group, 2)), "Nonclique")
    if kind == "affine":
        require(all(x ^ y in section for x in section for y in section), "Not linear")
    return kind


def labels(matching: frozenset[int]) -> dict[int, frozenset[int]]:
    """Each direction splitting two matching blocks has label a_i + a_j."""
    return {
        v: pair
        for v in FOURS
        if len(pair := frozenset(e for e in matching if odd(e, v))) == 2
    }


def conflict(pairs: set[frozenset[int]]) -> bool:
    """Equal labels on pairs sharing one block would identify distinct a_i."""
    return any(a & b for a, b in combinations(pairs, 2))


def matching_gauges(section: Section, affine: list[Section]) -> int:
    """Gauge differences over a matching must be block unions, up to adjustment."""
    key = edge_set(section)
    unions = {v for v in W if not any(odd(v, e) for e in key)}
    transversals = {v for v in W if all(odd(v, e) for e in key)}
    even_unions = unions - key
    require(len(unions) == len(transversals) == 8, "Matching cosets")
    require(even_unions == {0} | (unions & FOURS), "Singular block unions")
    # Use the same translation for all four pairs, allowing endpoint swaps
    # so that their individual shifts are even block unions.
    centers = W.copy()
    for e in key:
        x = next(v for v in section if v ^ e in section)
        y = next(v for v in D if v ^ e in D)
        centers &= {x ^ y ^ v ^ t for v in even_unions for t in (0, e)}
    missing = W - {x ^ y for x in section for y in D}
    require(len(centers) == 8, "Matching translations")
    for c in centers:
        require({x ^ c for x in missing} == transversals, "Transversal complement")
    require({x ^ y for x in missing for y in missing} == unions, "Gauge differences")
    directions = {x ^ y for x, y in combinations(section, 2)}
    compatible = [set(h) for h in affine if directions.isdisjoint(h)]
    for h in compatible:
        require(h & unions == even_unions, "Affine direction misses an even union")
    return len(compatible)


def check_matching(matchings: list[Section]) -> None:
    """Compare one matching with all others, and with all four-four splits."""
    keys = [edge_set(s) for s in matchings]
    require(len(set(keys)) == 105, "A matching has multiple translation classes")
    for section, key in zip(matchings, keys, strict=True):
        differences = {x ^ y for x, y in combinations(section, 2)}
        require(differences == set(key) | labels(key).keys(), "Missing split direction")

    fixed = labels(keys[0])
    for key in keys[1:]:
        other = labels(key)
        forced = defaultdict(set)
        for v in fixed.keys() & other.keys():
            forced[fixed[v]].add(other[v])
        require(any(conflict(group) for group in forced.values()), "Second matching")
    for p in FOURS:
        require(conflict({fixed[v] for v in fixed if odd(v, p)}), "Matching and split")


def gauge_checks(affine: list[Section], others: list[Section]) -> dict[str, int]:
    """For gauges over stars or splits, check both endpoint orders on each edge."""
    pairs = [
        (set(h), set(k))
        for h, k in combinations(affine, 2)
        if len(set(h) & set(k)) == 4
    ]
    require(len(pairs) == 105, "Affine pairs")
    counts = Counter()
    for section in others:
        # A center c fits modulo H if every section edge e reduces to the
        # original edge plus c. Its endpoints may be interchanged.
        offsets = {}
        for e in edge_set(section):
            x = next(v for v in section if v ^ e in section)
            y = next(v for v in D if v ^ e in D)
            offsets[e] = x ^ y
        differences = {x ^ y for x in section for y in D}
        for h, k in pairs:
            centers = W.copy()
            for e, offset in offsets.items():
                for space in (h, k):
                    centers &= {offset ^ v ^ t for v in space for t in (0, e)}
                if not centers:
                    break
            outside = {x ^ y for x in h for y in k} - (h | k)
            for c in centers:
                counts[TYPES[len(offsets)]] += 1
                require(all(w ^ c in differences for w in outside), "Gauge not covered")
    require(counts == {"star": 420, "split": 1260}, "Center count")
    return dict(counts)


def main() -> None:
    """Check every section through zero and report orbits under W translation."""
    normalized = list(sections((0,), sum(1 << x for x in W if x)))
    families = defaultdict(list)
    for section in sorted({canonical(s) for s in normalized}):
        families[check_section(section)].append(section)
    counts = {kind: len(group) for kind, group in families.items()}
    require(len(normalized) == 1158, "Section count")
    require(counts == {"star": 1, "split": 35, "matching": 105, "affine": 30}, "Orbits")
    check_matching(families["matching"])
    compatible = [matching_gauges(s, families["affine"]) for s in families["matching"]]
    require(set(compatible) == {2}, "Compatible affine directions")
    stars_and_splits = families["star"] + families["split"]
    minimum = min(
        len({min(x ^ v for v in h) for x in s})
        for h in families["affine"]
        for s in stars_and_splits + families["matching"]
    )
    require(minimum == 4, "Unexpected nonaffine projection minimum")
    print(
        json.dumps(
            {
                "through_zero": len(normalized),
                "translation_orbits": counts,
                "minimum_nonaffine_projection": minimum,
                "matching_affine_pairs": sum(compatible),
                "gauge_centers_over_stars_and_splits": gauge_checks(
                    families["affine"], stars_and_splits
                ),
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
