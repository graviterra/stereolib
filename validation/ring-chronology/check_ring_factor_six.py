"""Exhaust the six-port difference graphs and test a complementary sign gadget.

A negative port has bit one. Even masks modulo reversal are encoded by
four bits. Edge sets are fifteen-bit integers, indexed by pairs of ports.
All fibers, including translations, are counted before taking differences.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

PORTS = range(6)
FULL = 63
EDGES = tuple((1 << i) | (1 << j) for i, j in combinations(PORTS, 2))
BIT = {e: 1 << i for i, e in enumerate(EDGES)}
ALL_EDGES = (1 << len(EDGES)) - 1
Fiber = tuple[int, ...]


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise AssertionError(detail)


def lift(word: int) -> int:
    """Restore even parity on port four and pin port five positive."""
    return word | ((word.bit_count() & 1) << 4)


def encode(mask: int) -> int:
    require(mask.bit_count() % 2 == 0, ("odd mask", mask))
    return (mask ^ FULL if mask & 32 else mask) & 15


def differences(fiber: Fiber) -> int:
    graph = 0
    for x, y in combinations(fiber, 2):
        mask = lift(x ^ y)
        graph |= BIT[mask if mask.bit_count() == 2 else mask ^ FULL]
    return graph


def clique(mask: int) -> int:
    return sum(BIT[e] for e in EDGES if e & mask == e)


def families() -> tuple[dict[int, list[Fiber]], set[int], dict[str, int]]:
    """Compare exact edge sets against the three templates, without degree tests."""
    triangles = {clique(x) for x in range(64) if x.bit_count() == 3}
    matchings = {
        BIT[a] | BIT[b] | BIT[c]
        for a, b, c in combinations(EDGES, 3)
        if a | b | c == FULL
    }
    tetra = set()
    for edge in EDGES:
        whole = BIT[edge] | clique(FULL ^ edge)
        tetra.update(whole ^ bit for bit in BIT.values() if whole & bit)
    by_graph = defaultdict(list)
    for fiber in combinations(range(16), 4):
        by_graph[differences(fiber)].append(fiber)
    require(set(by_graph) == triangles | matchings | tetra, "difference templates")
    counts = {}
    for name, graphs, copies in (
        ("triangle", triangles, 4),
        ("matching", matchings, 4),
        ("tetrahedron", tetra, 16),
    ):
        require(all(len(by_graph[g]) == copies for g in graphs), name)
        counts[name] = len(graphs)
    require(counts == {"triangle": 20, "matching": 15, "tetrahedron": 105}, counts)
    return dict(by_graph), matchings, counts


def pair_census(graphs: dict[int, list[Fiber]], matchings: set[int]) -> dict[str, int]:
    """A graph is a union exactly when all contained templates cover its edges."""
    candidates = set()
    unions = 0
    for g in range(1 << 15):
        covered = 0
        for h in graphs:
            if h & g == h:
                covered |= h
        if g and covered == g:
            unions += 1
            if all(g & p for p in matchings):
                candidates.add(g)

    pairs = set()
    for g in candidates:
        available = ALL_EDGES ^ g
        h = available
        while h:
            if h > g and h in candidates:
                pairs.add((g, h))
            h = (h - 1) & available

    expected = {3: set(), 4: set()}
    for anchors in EDGES:
        leaves = [i for i in PORTS if not anchors >> i & 1]
        complete = clique(FULL ^ anchors)
        for size, group in expected.items():
            for selected in combinations(leaves, size):
                fan = 0
                for i in selected:
                    fan |= clique(anchors | (1 << i))
                group.add(tuple(sorted((complete, fan))))
    templates = expected[3] | expected[4]
    require(pairs == templates, ("pair mismatch", sorted(pairs ^ templates)[:5]))
    return {
        "nonempty_unions": unions,
        "meeting_every_matching": len(candidates),
        "unordered_pairs": len(pairs),
        "three_leaves": len(expected[3]),
        "four_leaves": len(expected[4]),
    }


def gadget(i: int, j: int, parity: int) -> set[int]:
    """Put z at i,j. Switch the last y port if the requested parity is even."""
    ports = (i, j, *(k for k in PORTS if k not in (i, j)))
    rows = set()
    for z, *ys in product((-1, 1), repeat=5):
        if sum(ys) != 2 * z:
            continue
        signs = (z, z, *ys)
        row = sum(1 << k for k, sign in zip(ports, signs, strict=True) if sign < 0)
        if parity == 0:
            row ^= 1 << ports[-1]
        rows.add(row)
    require(len(rows) == 8 and all(x ^ FULL in rows for x in rows), "orientations")
    return rows


def conditioned(fiber: Fiber, rows: set[int], i: int, parity: int) -> Counter[int]:
    """Retain both orientations, identify port i with z, then omit that pair."""
    masks = {lift(a) ^ (parity << 5) ^ rev for a in fiber for rev in (0, FULL)}
    others = tuple(k for k in PORTS if k != i)
    observed = Counter()
    for a, b in product(masks, rows):
        word = a ^ b
        if not word >> i & 1:
            observed[sum(((word >> k) & 1) << p for p, k in enumerate(others))] += 1
    return observed


def check_gadgets(graphs: dict[int, list[Fiber]]) -> dict[str, int]:
    """Check each ordered anchor choice, fan triangle, translation and input parity."""
    cases = 0
    expected = [
        Counter({x: 2 for x in range(32) if x.bit_count() % 2 == p}) for p in (0, 1)
    ]
    for i, j in permutations(PORTS, 2):
        anchors = (1 << i) | (1 << j)
        for parity in (0, 1):
            rows = gadget(i, j, parity)
            shift = parity << 5
            reduced = tuple(sorted({encode(x ^ shift) for x in rows}))
            require(differences(reduced) == clique(FULL ^ anchors), (i, j, parity))
            for leaf in PORTS:
                if leaf in (i, j):
                    continue
                for fiber in graphs[clique(anchors | (1 << leaf))]:
                    cases += 1
                    products = Counter(a ^ b for a in fiber for b in reduced)
                    require(products == Counter(range(16)), ("tiling", i, j, fiber))
                    for p in (0, 1):
                        observed = conditioned(fiber, rows, i, p)
                        require(
                            observed == expected[parity ^ p],
                            ("conditioning", i, j, parity, p, fiber),
                        )
    require(cases == 960, cases)
    return {"tilings": cases, "conditioned_fibers": 2 * cases, "readings_per_fiber": 16}


if __name__ == "__main__":
    data, perfect, kinds = families()
    print(
        json.dumps(
            {
                "graphs": kinds,
                "pairs": pair_census(data, perfect),
                "gadget": check_gadgets(data),
            },
            indent=2,
            sort_keys=True,
        )
    )
