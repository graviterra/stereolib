"""Compare the two-reading test to projection counts and exact scalar cuts."""

import json
import sys
from collections import Counter
from dataclasses import asdict
from itertools import product
from pathlib import Path
from random import Random

from check_seven_sections import CYCLE, FIRST, PAIRS, SECOND, pack, solve

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_lift_recovery import reading
from ring_parity_cuts import factor_signs, parity_cuts


def require(test):
    if not test:
        raise AssertionError("Unexpected parity cut")


def arm_mask(n, side):
    return sum(3 << (2 * i) for i in range(n) if side >> i & 1)


def by_projection(n, rows):
    full = (1 << n) - 1
    result = []
    for side in range(1, full, 2):
        for part in (side, side ^ full):
            mask = arm_mask(n, part)
            if len({row & mask for row in rows}) != 1 << (part.bit_count() + 1):
                break
        else:
            result.append(side)
    return tuple(result)


def by_weights(weights, rows):
    n = len(weights) // 2
    cuts = []
    for side in range(1, (1 << n) - 1, 2):
        mask = arm_mask(n, side)
        levels = {0: set(), 1: set()}
        for row in rows:
            partial = sum(
                w * (1 - 2 * (row >> i & 1))
                for i, w in enumerate(weights)
                if mask >> i & 1
            )
            levels[(mask & row).bit_count() % 2].add(abs(partial))
        if all(len(s) == 1 for s in levels.values()):
            cuts.append(side)
    return tuple(cuts)


def rejoin(n, factors):
    """Independently rebuild every signing from the local tables."""
    full = (1 << n) - 1
    by_shore = {full ^ next(b for b in f.blocks if b & 1): f for f in factors}
    require(len(by_shore) == len(factors))

    def expand(block, pair):
        if block.bit_count() == 1:
            return (pair << (2 * (block.bit_length() - 1)),)
        child = by_shore[block]
        return assemble(child, pair ^ 3)

    def assemble(factor, required=None):
        parent = next(j for j, b in enumerate(factor.blocks) if b & 1)
        values = []
        for row in factor.rows:
            if required is not None and (row >> (2 * parent) & 3) != required:
                continue
            options = [
                expand(b, (row >> (2 * j)) & 3)
                for j, b in enumerate(factor.blocks)
                if j != parent or required is None
            ]
            values.extend(sum(signs) for signs in product(*options))
        return values

    return assemble(by_shore[full ^ 1])


def check_table(n, rows, rng, weights=None):
    full = (1 << (2 * n)) - 1
    require(len(rows) == len(set(rows)) == 1 << n)
    require(all(row ^ full in rows for row in rows))
    lifts = [row ^ rng.choice((0, full)) for row in sorted(rows) if row & 1]
    rng.shuffle(lifts)
    result = parity_cuts(n, lifts)
    require(result.odd_certificate is None)
    if n <= 9:
        require(result.cuts == by_projection(n, rows))
    if weights is not None:
        require(result.cuts == by_weights(weights, rows))
    for a, b in product(result.cuts, repeat=2):
        if a & ~b and b & ~a and (a | b) != (1 << n) - 1:
            require(a & b in result.cuts and a | b in result.cuts)
    if n >= 3:
        factors = factor_signs(n, iter(lifts))
        reconstructed = rejoin(n, factors)
        require(len(reconstructed) == len(rows) and set(reconstructed) == rows)
        require(factors == factor_signs(n, (s for s in sorted(rows) if not s & 1)))
    return list(result.cuts)


def split_site(weights, site):
    # Inserting (z,-z) with z larger than every original absolute sum
    # forces a freely reversible shared pair between the resulting sites.
    z = sum(map(abs, weights)) + 1
    j = 2 * site + 1
    return weights[:j] + (z, -z) + weights[j:]


def doubled(first, rng):
    # Reuse the three matchings of check_seven_sections.compose. Test all
    # 8191 cuts against the scalar equations of the two factors separately.
    keep = PAIRS[:4] + (PAIRS[5],)
    retained = keep + tuple((i + 14, j + 14) for i, j in keep)
    transitions = ((8, 13), (9, 12), (22, 27), (23, 26))

    def circuit(order):
        return retained + tuple(
            (transitions[i][1], transitions[j][0])
            for i, j in zip(order, order[1:] + order[:1], strict=True)
        )

    chain = tuple(p for i, p in enumerate(PAIRS) if i not in (0, 4))
    chain += tuple(
        (i + 14, j + 14) for k, (i, j) in enumerate(PAIRS) if k not in (1, 3)
    )
    chain += ((1, 16), (9, 17), (0, 20), (8, 21))
    result = {}
    for name, pairs in (
        ("separate_visits", circuit((0, 1, 2, 3))),
        ("interlaced", circuit((0, 2, 1, 3))),
        ("chain", chain),
    ):
        order = tuple(i for pair in pairs for i in pair)
        rows = {
            pack(tuple((a + b)[i] for i in order)) for a, b in product(first, repeat=2)
        }
        found = check_table(14, rows, rng)
        # With independent factors, one exact scalar uses disjoint integer
        # scales. Cache partial sums modulo the selected arms in each copy.
        levels = {}

        def partial(mask, levels=levels):
            if mask not in levels:
                levels[mask] = {
                    (
                        sum(row[i] for i in range(14) if mask >> i & 1) % 2,
                        sum(
                            FIRST[i] * (1 - 2 * row[i])
                            for i in range(14)
                            if mask >> i & 1
                        ),
                    )
                    for row in first
                }
            return levels[mask]

        expected = []
        scale = 1 + 2 * sum(FIRST)
        for side in range(1, (1 << 14) - 1, 2):
            mask = sum(1 << j for i, j in enumerate(order) if side >> (i // 2) & 1)
            left, right = partial(mask & 16383), partial(mask >> 14)
            values = {}
            for (p, x), (q, y) in product(sorted(left), sorted(right)):
                w = abs(x + scale * y)
                if values.setdefault(p ^ q, w) != w:
                    break
            else:
                expected.append(side)
        require(found == expected)
        require(len(found) == (18 if name == "separate_visits" else 14))
        diagonals = {}
        for a, b in product(found, repeat=2):
            if a >= b or not (a & ~b and b & ~a and (a | b) != 16383):
                continue
            require(name == "separate_visits" and {a, b} == {3103, 9247})
            side = a ^ b
            require(side == (1 << 11) | (1 << 13))
            census = Counter(
                sum(
                    (1 - 2 * (row >> j & 1))
                    * FIRST[index % 14]
                    * (scale if index >= 14 else 1)
                    for j, index in enumerate(order)
                    if side >> (j // 2) & 1
                )
                for row in rows
            )
            require(len(census) == 16 and set(census.values()) == {1024})
            require(
                census
                == {x + 649 * y: 1024 for x, y in product((-76, -10, 10, 76), repeat=2)}
            )
            for part in (side, side ^ 16383):
                mask = arm_mask(14, part)
                projections = Counter(row & mask for row in rows)
                require(len(projections) == 1 << (part.bit_count() + 2))
                require(len(set(projections.values())) == 1)
            diagonals[str(side)] = dict(sorted(census.items()))
        require(len(diagonals) == int(name == "separate_visits"))
        nodes = factor_signs(14, (s for s in rows if s & 1))
        arities = sorted(len(f.blocks) for f in nodes)
        require(arities == ([4, 7, 7] if name == "separate_visits" else [14]))
        result[name] = {
            "cuts": found,
            "diagonals": diagonals,
            "factor_blocks": [f.blocks for f in nodes],
        }
    return result


def negative_control():
    rows = [
        sum((x >> i & 1) << (2 * i + 1) for i in range(4))
        for x in range(16)
        if x.bit_count() % 2 == 0
    ]
    result = parity_cuts(4, rows)
    witness = result.odd_certificate
    require(len(result.cuts) == 7 and witness is not None)
    require(all(s in rows or s ^ 255 in rows for s in witness.rows))
    for j in range(8):
        a, b, c, d = (1 - 2 * (s >> j & 1) for s in witness.rows)
        require(a + b + c - d == 2 * (1 - 2 * (witness.odd_row >> j & 1)))
    require(reading(witness.odd_row, 4).bit_count() == 1)
    return asdict(witness)


def main():
    rng = Random(577)
    for bad in ([0], [0, 0], [0, 1], [0, 16], [0, -1]):
        try:
            parity_cuts(2, bad)
        except ValueError:
            continue
        raise AssertionError("Accepted invalid table")
    report = {}
    for n in range(2, 8):
        weights = tuple(w for i in range(n) for w in (2**i, -(2 ** ((i + 1) % n))))
        cuts = check_table(n, set(map(pack, solve(weights))), rng, weights)
        require(len(cuts) == n * (n - 1) // 2)
        report["cycle" + str(n)] = cuts
    require(CYCLE == weights)
    for name, weights in (("first", FIRST), ("second", SECOND)):
        cuts = check_table(7, set(map(pack, solve(weights))), rng, weights)
        require(len(cuts) == 7)
        report[name] = cuts
    expanded = split_site(split_site(FIRST, 0), 1)
    report["three_site_path"] = check_table(
        9, set(map(pack, solve(expanded))), rng, expanded
    )
    require(len(report["three_site_path"]) == 12)
    report["two_factors"] = doubled(solve(FIRST), rng)
    report["abstract_obstruction"] = negative_control()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
