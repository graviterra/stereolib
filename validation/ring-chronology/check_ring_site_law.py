"""Replay the proper-site marginal theorem by exact counting of both orientations."""

import json
import sys
from collections import Counter
from itertools import product
from math import comb, gcd
from pathlib import Path

from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_ring_lattice_family import certificate, require
from ring_lattice_family import construct
from ring_site_law import Law, minimum_table, selected_sites, with_quotient


def distribution(splits: tuple[int, ...], weight: int) -> dict[str, int]:
    """Use two possible relations between first arms at each product word."""
    m = len(splits).bit_length() - 1
    counts: Counter[str] = Counter()
    for r, split in enumerate(splits):
        for variant, count in enumerate((split, weight - split)):
            for orientation in range(2):
                bits = []
                for j in range(m):
                    a = orientation ^ (variant if j == 1 else 0)
                    bits.extend((a, a ^ ((r >> j) & 1)))
                if count:
                    counts["".join("+-"[b] for b in bits)] += count
    return dict(counts)


def check_table(table, sites: tuple[int, ...], counts: dict[str, int]) -> None:
    n = table.rows
    masks = [sum(1 << i for i in c) for c in table.columns]
    require(len(masks) % 2 == 0, "width")
    parity = 0
    for c in masks:
        parity ^= c
    require(parity == 0, "total parity")
    for pairs in table.readings:
        require(len(pairs) > len(sites) and 1 << (len(pairs) - 1) == n, "size")
        require(len({a for pair in pairs for a in pair}) == 2 * len(pairs), "wiring")
        words = set()
        observed: Counter[str] = Counter()
        for i in range(n):
            bits = tuple(((masks[a] ^ masks[b]) >> i) & 1 for a, b in pairs)
            require(sum(bits) % 2 == 0, "odd word")
            words.add(bits)
            sample = [masks[a] >> i & 1 for j in sites for a in pairs[j]]
            for orientation in range(2):
                observed["".join("+-"[x ^ orientation] for x in sample)] += 1
        require(len(words) == n, "duplicate word")
        require(set(observed) == {s for s, c in counts.items() if c}, "support")
        total = sum(counts.values())
        require(all(observed[s] * total == c * 2 * n for s, c in counts.items()), "law")


def check(counts: dict[str, int], *, smith: bool = False) -> int:
    law = Law.from_counts(counts)
    q = law.exponent
    require((1 << q) * gcd(*counts.values()) == sum(counts.values()), "denominator")
    compact = minimum_table(law)
    check_table(compact, tuple(range(law.sites)), counts)
    require(len(compact.readings[0]) == q, "minimality")
    require(
        () in compact.columns
        and all((i,) in compact.columns for i in range(compact.rows)),
        "markers",
    )

    f = with_quotient(law, (2,), 1, (0, 1))
    sites = selected_sites(law)
    require(len(f.readings[0]) == max(7, q + 1), "overhead")
    check_table(f, sites, counts)
    original = construct((2,), 1, (0, 1), min_blocks=f.rows // 16)
    chosen = {a for j in sites for a in f.readings[0][j]}
    require(f.readings == original.readings, "pair layout")
    for i, (a, b) in enumerate(zip(f.columns, original.columns, strict=True)):
        if i not in chosen:
            require(a == b, "outside change")
        else:
            frequencies = Counter(u // 8 for u in a)
            require(all(frequencies[j] == 4 for j in range(f.rows // 8)), "balance")
    require(f.lattice_point((1,)) == original.lattice_point((1,)), "character")
    if smith:
        certificate(f)
        cols = [set(col) for col in f.columns]
        data = [[1 - 2 * int(0 in c) for c in cols]]
        data.extend(
            [[int(i in c) - int(0 in c) for c in cols] for i in range(1, f.rows)]
        )
        diagonal = smith_normal_form(Matrix(data), domain=ZZ).diagonal()
        require(
            sorted(abs(z) for z in diagonal) == [1] * (f.rows - 1) + [2], "quotient"
        )
    return q


def main() -> None:
    # All two-site laws with conditional orbit weights in quarters.
    hist = Counter(check(distribution(s, 4)) for s in product(range(5), repeat=4))
    require(hist == {3: 16, 4: 65, 5: 544}, hist)
    branch = distribution((1,) * 8, 1)
    require(all(s[0] == s[2] == s[4] for s in branch), "three copies")
    require(check(branch, smith=True) == 4, "branch")
    require(check(distribution((0, 1, 2, 3) * 8, 4), smith=True) == 8, "selectors")
    require(check(distribution((1, 1), 3)) == 2, "one site")
    require(check({**branch, "-+++++": 0}) == 4, "zero weights")
    invalid = [
        {},
        {"++": 0},
        {"++": True},
        {"xy": 1},
        {"+": 1},
        {"++": -1},
        {"++": 1},
        {"++": 1, "--": 1},
        {"++": 1, "--": 1, "+-": 3, "-+": 3},
        distribution((1, 1, 1, 1), 3),
        {s: c for s, c in branch.items() if s.count("-") % 2 == 0},
    ]
    for bad in invalid:
        try:
            Law.from_counts(bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    try:
        with_quotient(Law.from_counts(branch), (100,), max_rows=64)
    except ValueError as exc:
        require("max-rows" in str(exc), "group size guard")
    else:
        raise AssertionError("group size guard")
    # Integer base case for the large-q pigeonhole argument, not a collision search.
    require(comb(256, 16) > 17**20, "counting base")
    print(
        json.dumps(
            {
                "two_site_laws_by_q": dict(hist),
                "branch_signings": len(branch),
                "smith_checks": 2,
                "invalid": len(invalid),
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
