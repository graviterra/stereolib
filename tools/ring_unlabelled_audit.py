"""Decode one of 122 ideal C72H144 shapes after an arbitrary atom permutation.

With --decode read a square JSON matrix of 216 by 216 integer distances
in units of 10^-12 angstrom. The promise is that every entry lies within
ERROR ticks of one ideal lift model, under one common permutation. The
decoder recovers the least word under rotations, reversal and complement.
It does not certify membership of arbitrary input in the promised family.

Without arguments audit the exact templates and the common quotient
distance, measured by the maximum absolute error over corresponding
pairs. Congruence includes reflections. No chemical stability is assumed.
"""

from __future__ import annotations

import argparse
import json
from functools import cmp_to_key
from itertools import combinations, product
from pathlib import Path
from typing import Any

if __package__:
    from . import ring_ideal_exchange_audit as r
else:
    import ring_ideal_exchange_audit as r

check = r.check
N = 72
ATOMS = range(3 * N)
TICKS = 10**12
ERROR = 387410502153
UNIT = TICKS // 1000
NEAR = 1500 * UNIT
LIMITS = (1940, 2600, 3470)  # thousandths of an angstrom
ADJACENT = (1540, 2164, 3060)
DISTANT = (2340, 3140, 3880)
MASK = 4095
# Maximal CH2-to-CH2 length six carbons along the ring. Each row contains
# floors for equal and unequal lift signs. The audit checks every digit.
MAXIMA = (
    (8606783340446, 8497453017571),
    (6943380690153, 6943380690153),
    (7901889047372, 7901889047372),
    (6943380690153, 6943380690153),
    (8606783340446, 8497453017571),
    (7541891565889, 8316712570195),
)
Block = tuple[int, ...]
Matrix = list[list[int]]


def canonical(word: int) -> int:
    """Least integer in the signed dihedral orbit of a 12-bit lift word."""
    check(0 <= word <= MASK, "expected a 12-bit word")
    rev = sum(((word >> j) & 1) << (-j % 12) for j in range(12))
    best = word
    for x in (word, rev):
        for _ in range(12):
            best = min(best, x, x ^ MASK)
            x = (x >> 1) | ((x & 1) << 11)
    return best


def read_roles(maxima: list[int]) -> int:
    """Test all six possible origins of the recovered unoriented cycle."""
    check(len(maxima) == N, "expected 72 maxima")
    answers = set()
    for phase in range(6):
        word = sign = 0
        for i, x in enumerate(maxima):
            role = (i + phase) % 6
            a, b = MAXIMA[role]
            # Each true maximum is strictly between its floor and floor+1.
            same = a - ERROR < x <= a + ERROR
            flip = b - ERROR < x <= b + ERROR
            if not (same or flip):
                break
            if role == 5:
                word |= sign << (i // 6)
                sign ^= int(flip)
        else:
            if not sign:  # transitions must integrate around a closed cycle
                answers.add(canonical(word))
    check(len(answers) == 1, "no unique cyclic lift class")
    return answers.pop()


def recover_blocks(d: Matrix) -> list[Block]:
    """Remove optional C-C edges without knowing any element labels."""
    check(isinstance(d, list) and len(d) == len(ATOMS), "expected 216 rows")
    for i, row in enumerate(d):
        check(isinstance(row, list) and len(row) == len(ATOMS), "expected 216 columns")
        check(
            all(type(x) is int and x >= 0 for x in row),
            "expected nonnegative integer ticks",
        )
        check(
            row[i] == 0 and all(row[j] == d[j][i] for j in range(i)),
            "invalid distance matrix",
        )
    near = [
        {j for j, x in enumerate(row) if i != j and x < NEAR} for i, row in enumerate(d)
    ]
    # H has at most two neighbors. Either end of any inter-block edge
    # is a C with both its H neighbors and at least one C neighbor.
    unseen = set(ATOMS)
    blocks = []
    while unseen:
        pending = [unseen.pop()]
        part = []
        while pending:
            i = pending.pop()
            part.append(i)
            for j in near[i] & unseen:
                if min(len(near[i]), len(near[j])) < 3:
                    pending.append(j)
                    unseen.remove(j)
        check(len(part) == 3, "failed CH2 partition")
        blocks.append(tuple(part))
    return blocks


def recover_cycle(d: Matrix, blocks: list[Block]) -> list[Block]:
    """Read adjacency from three order statistics of nine distances."""
    adj = [set() for _ in blocks]
    for i, j in combinations(range(N), 2):
        v = sorted(d[u][w] for u, w in product(blocks[i], blocks[j]))
        if all(v[k] < t * UNIT for k, t in zip((0, 4, 8), LIMITS, strict=True)):
            adj[i].add(j)
            adj[j].add(i)
    check(all(len(x) == 2 for x in adj), "expected degree two at every block")
    order = [0, min(adj[0])]
    while True:
        (j,) = adj[order[-1]] - {order[-2]}
        if j == 0:
            break
        order.append(j)
    check(len(order) == N, "disconnected cycle")
    return [blocks[i] for i in order]


def decode(d: Matrix) -> int:
    cycle = recover_cycle(d, recover_blocks(d))
    return read_roles(
        [
            max(d[u][v] for u, v in product(block, cycle[(i + 6) % N]))
            for i, block in enumerate(cycle)
        ]
    )


def block(i: int) -> Block:
    i %= N
    return i, N + 2 * i, N + 2 * i + 1


def symmetries(base: r.Frame) -> None:
    # transport checks the rotation and all single lifts. Complement
    # reflects the whole frame and exchanges each hydrogen pair.
    r.transport(base)
    check(
        r.ideal(MASK) == [r.mirror(base[i if i < N else i ^ 1]) for i in ATOMS],
        "complement",
    )
    # The reversal preserves z, so also preserves every distance after
    # reflecting the corresponding groups. It preserves the H ordering.
    p = {a: b for i in range(N) for a, b in zip(block(i), block(10 - i), strict=True)}
    for i in ATOMS:
        check(base[i][2] == base[p[i]][2], "reversal height")
        g, h = r.group(i), r.group(p[i])
        check(h == -g % 12 if g < 12 else h >= 12, "reversal lift")
    for i, j in combinations(ATOMS, 2):
        check(
            r.squared(base[i], base[j]) == r.squared(base[p[i]], base[p[j]]), "reversal"
        )


def compare(x: r.F, y: r.F) -> int:
    return r.sign(r.sub(x, y))


def limit(x: r.F, thousandths: int) -> int:
    return compare(r.scale(1000**2, x), r.constant((thousandths * r.DEN) ** 2))


def templates(base: r.Frame) -> list[tuple[r.F, r.F]]:
    """Check all block pairs modulo cell rotation and simultaneous reflection."""
    rows = []
    for i in range(6):
        c, h, k = block(i)
        check(all(limit(r.squared(base[c], base[a]), 1090) == 0 for a in (h, k)), "CH")
        for offset in range(1, N // 2 + 1):
            j = (i + offset) % N
            maxima = []
            for flip in range(1 + int(r.group(i) != r.group(j))):
                ds = []
                for a, b in product(block(i), block(j)):
                    d = r.squared(base[a], r.mirror(base[b]) if flip else base[b])
                    if a >= N or b >= N:
                        check(limit(d, 1890) > 0, "inter-block H neighbor")
                    ds.append(d)
                ds.sort(key=cmp_to_key(compare))
                stats = (ds[0], ds[4], ds[8])
                if offset == 1:
                    check(
                        tuple(limit(d, t) for d, t in zip(stats, ADJACENT, strict=True))
                        == (0, -1, -1),
                        "missed cycle edge",
                    )
                else:
                    check(
                        any(
                            limit(d, t) > 0 for d, t in zip(stats, DISTANT, strict=True)
                        ),
                        "spurious cycle edge",
                    )
                if offset == 6:
                    maxima.append(ds[8])
            if offset == 6:
                rows.append((maxima[0], maxima[1]))
    return rows


def audit() -> dict[str, Any]:
    base = r.ideal(0)
    symmetries(base)
    rows = templates(base)
    width = (rows[5][1], rows[5][0])
    upper = r.upper(r.envelope(base), r.compare_length)[38]
    check(r.compare_length(width, upper) == 0, "exchange upper bound")
    check(r.floor_ticks(width, "length") == 2 * ERROR, "width floor")
    check(
        TICKS == r.bottleneck.TICKS and 2 * ERROR + 1 < 780 * UNIT, "half-width margin"
    )
    check(1090 * UNIT + 390 * UNIT < NEAR <= (1890 - 390) * UNIT, "component threshold")
    check(
        all(
            a + 390 < b <= c - 390
            for a, b, c in zip(ADJACENT, LIMITS, DISTANT, strict=True)
        ),
        "cycle thresholds",
    )
    check(
        r.compare_length(
            (r.scale(TICKS**2, width[0]), r.scale(TICKS**2, width[1])),
            (r.constant((2 * ERROR * r.DEN) ** 2), r.ZERO),
        )
        > 0,
        "integer radius",
    )
    for row, floors in zip(rows, MAXIMA, strict=True):
        for x, t in zip(row, floors, strict=True):
            check(r.floor_ticks((x, r.ZERO), "length") == t, "maximum floor")
            check(
                compare(r.scale(TICKS**2, x), r.constant((t * r.DEN) ** 2)) > 0,
                "integer maximum",
            )
    # Every dihedral cycle registration reduces to a phase shift because
    # reversal i -> 10-i already acts by a lift-word symmetry.
    for shift in (1, 3, 5):
        check(
            any(
                all(
                    r.compare_length((a, b), width) >= 0
                    for a, b in product(row, rows[(j + shift) % 6])
                )
                for j, row in enumerate(rows)
            ),
            "odd registration",
        )
    for shift in (2, 4):
        # A transition at role 5 on either side faces a low role on
        # the other side. Thus only constant words could fit both ways.
        check(
            all(
                r.compare_length((rows[5][1], b), width) >= 0
                for b in rows[(5 + shift) % 6]
            ),
            "even registration",
        )
    check(MAXIMA[5][1] - MAXIMA[5][0] >= 2 * ERROR, "ambiguous integer transition")
    classes = {canonical(w) for w in range(MASK + 1)}
    check(len(classes) == 122, "orbit count")
    return {
        "sign_words": MASK + 1,
        "classes_under_all_atom_permutations_and_reflections": len(classes),
        "distance_metric": "minimum over common permutations of the maximum absolute pair length error",
        "tick_angstrom": "1e-12",
        "distinct_class_distance_floor_ticks": 2 * ERROR,
        "certified_input_error_ticks": ERROR,
        "distance_squared_numerators": width,
        "coordinate_denominator": r.DEN,
        "role_maxima_floor_ticks": MAXIMA,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--decode", type=Path)
    args = parser.parse_args()
    try:
        result = (
            audit()
            if args.decode is None
            else {"representative": decode(json.loads(args.decode.read_text()))}
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
