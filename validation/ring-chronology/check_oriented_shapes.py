"""Exact finite checks for the mirror and reconstruction thresholds.

No floating-point Fourier coefficients or distance clustering are used.
Long witnesses are stored as hand and template strings, not dense point sets.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import ring_deck_geometry as geo
import stereo_channel as channel
from check_ring_deck_inverse import lengths, rule
from flexible_six import SCALE, Interval, require
from ring_deck_inverse import EXTRA_24, states


def geometry():
    result = []
    for m, top, limit, expected in (
        (12, 259, 205, [126, 267105, 231494, 205003]),
        (22, 143, 209, [65, 273532, 234946, 209029]),
    ):
        checks = geo.certify(
            Interval(0, top * SCALE // 1000), limit, z_offset=Interval(0, 1)
        )
        summary = [len(checks), *(min(col) for col in zip(*checks, strict=True))]
        require(summary == expected, "contact bound")
        result.append([m, *summary])
    for size, short, offset in ((8, 8, Interval(0, 1)), (24, None, Interval(1, -1))):
        try:
            geo.build(geo.sin_half(size), short, z_offset=offset)
        except ValueError:
            continue
        raise ArithmeticError("accepted invalid offset")
    return result


def letters(x, depth):
    """Complete words only. Use the declared maximum as a test bound."""
    n = len(x)
    hist = Counter()
    out = []
    for i, b in enumerate(x):
        for d in range(2, depth + 1):
            right = x[(i + d) % n] == x[(i + 1) % n]
            left = x[i - d] == x[i - 1]
            if right != left:
                out.append("SR"[int(b) ^ right])
                hist[d] += 1
                break
        else:
            raise ArithmeticError(f"unresolved at {i}")
    return "".join(out), [hist[d] for d in range(2, depth + 1)]


def hits(y, sites):
    return [
        (a, e)
        for a in range(len(y))
        for e in (1, -1)
        if all(y[(a + e * t) % len(y)] for t in sites)
    ]


def short_pair():
    a, b = EXTRA_24["mirror"]
    require(rule(a)[0] == rule(b)[0] == "RRRSSS" * 4, "wrong letters")
    sites = (0, 1, 3, 7)
    first, second = [hits(states(x), sites) for x in (a, b)]
    require(
        first == [(23, -1)]
        and len(second) == 1
        and second[0][1] * (-1) ** second[0][0] == -1,
        "short contrast",
    )
    table = lengths(24)
    cell = geo.build(geo.sin_half(24))
    q = next(
        atom.point
        for atom in cell.atoms
        if atom.owner == 3 and not atom.hydrogen and atom.state == 1
    )
    pt = []
    for i in range(8):
        if i in sites:
            pt.append(q)
        q = cell.move(q)
    a, b, c, d = pt
    normal = (b - a).cross(c - a)
    vol = sum((u * v for u, v in zip(normal, d - a, strict=True)), geo.ZERO)
    require(vol.lo > 0 or vol.hi < 0, "coplanar")
    return {
        "sites": sites,
        "matches": [first, second],
        "edges_millipm": [table[j - i, 1, 1] for i, j in combinations(sites, 2)],
        "det_pm3": [vol.lo // SCALE, 1 + vol.hi // SCALE],
    }


def f(i):
    return i % 9 in (0, 1, 8)


def g(i):
    return min(i % 5, -i % 5) == 1 + (i % 3 == 1)


def six_bit(i):
    t = min(i % 31, -i % 31)
    if t in (0, 6):
        return 1
    if t in (1, 3):
        return int(f(i))
    if t in (2, 5):
        return int(g(i))
    if t == 4:
        return 0
    j = i % 31 - 7
    tile = "001000010111000100"
    return int(tile[j] if (i - j) % 4 < 2 else tile[17 - j])


def save(folder, stem, chart, assignment):
    if folder is not None:
        (folder / f"{stem}.json").write_text(
            json.dumps(
                {
                    "hands": chart,
                    "template": "".join(map(str, states(chart))),
                    "letters": assignment,
                },
                indent=2,
            )
            + "\n",
            encoding="ascii",
        )


def order_six(folder):
    n = 4 * 9 * 5 * 31
    y = [six_bit(i) for i in range(n)]
    require(sum(y) == 2148, "weight")
    x = "".join(str(v ^ (i % 2)) for i, v in enumerate(y))
    z = "".join("10"[int(x[(i + n // 4) % n])] for i in range(n))
    sites = (0, 12, 13, 14, 17, 28)
    a, b = hits(y, sites), hits(states(z), sites)
    require(a == [(5441, 1)] and b == [(4046, 1)], "long contrast")
    label, hist = letters(x, 9)
    require(
        hist == [2776, 2136, 392, 124, 108, 16, 12, 16]
        and (label, hist) == letters(z, 9),
        "long letters",
    )
    for name, word in zip(("six-a", "six-b"), (x, z), strict=True):
        save(folder, name, word, label)
    return {
        "marks": n,
        "weight": sum(y),
        "depths": hist,
        "sites": sites,
        "matches": [a, b],
    }


def tiles():
    choices = (channel.LEFT, channel.BASE, channel.RIGHT)
    for a, b in product(choices, repeat=2):
        require(rule(a + b) == (channel.LABEL * 2, 3), "tile rule")
    for a in choices:
        require(sum(states(a)) == 10, "weight")
    label = channel.LABEL
    sym = [
        (t, e, c)
        for t in range(24)
        for e in (1, -1)
        for c in (0, 1)
        if all((x != label[(t + e * i) % 24]) == c for i, x in enumerate(label))
    ]
    require(sym == [(0, 1, 0), (23, -1, 0)], "label symmetry")
    for a, b in zip(choices, choices[::-1], strict=True):
        require(all(x != y for x, y in zip(a, b[::-1], strict=True)), "tile mirror")
    return sym


def record(i, flip=False):
    a = -i if flip else i
    return (a % 4 < 2, min(a % 14, -a % 14) in (1, 2), f(i), g(i))


def pair_record(n, feature, lag):
    from math import prod

    def bit(i, j):
        return 2 * record(i)[feature + j] - 1

    def total(e):
        return sum(
            prod(bit(i + e * t, j) for j, t in ((0, 0), (0, 1), (1, 0), (1, lag)))
            for i in range(n)
        )

    return [total(1), total(-1)]


def reversal_tests(n, feature):
    """Translate the first site to zero and check the other two in either order.

    Bits are idempotent, so repeated sites include all lower orders as well.
    """
    masks = {}
    for i in range(n):
        for j in range(2):
            masks[i, j] = sum(1 << a for a in range(n) if record(a + i)[feature + j])
    count = 0
    for root in (0, 1):
        for (i, u), (j, v) in combinations_with_replacement(masks, 2):
            forward = masks[0, root] & masks[i, u] & masks[j, v]
            reverse = masks[0, root] & masks[-i % n, u] & masks[-j % n, v]
            require(forward.bit_count() == reverse.bit_count(), "asymmetric triple")
            count += 1
    return count


def compact(row):
    a, b = channel.LEFT, channel.RIGHT
    return "".join(
        [
            *(b if x else a for x in row),
            channel.BASE,
            *(a if x else b for x in row[::-1]),
        ]
    )


def order_eight(folder):
    checks = reversal_tests(28, 0) + reversal_tests(45, 2)
    pairs = [pair_record(28, 0, 2), pair_record(45, 2, 3)]
    require(pairs == [[-8, 8], [9, -7]], "factor sums")
    sites = (0, 24, 48, 72, 216, 264, 456, 720)
    n = 1260 * 216
    stabilizer = [
        (i, e)
        for i in sites
        for e in (1, -1)
        if {(i + e * t) % n for t in sites} == set(sites)
    ]
    require(stabilizer == [(0, 1)], "stabilizer")
    counts = []
    for flip in (False, True):
        x = "".join(compact(record(i, flip)) for i in range(1260))
        label, _ = letters(x, 3)
        require(label == channel.LABEL * (n // 24), "long label")
        save(folder, ("eight-a", "eight-b")[flip], x, label)
        starts = hits(states(x), sites)
        counts.append([sum(e == 1 for _, e in starts), sum(e == -1 for _, e in starts)])
    require(counts == [[68772, 68856], [68816, 68820]], "eight-atom incidence")
    return {
        "marks": n,
        "reversal_checks": checks,
        "factor_sums": pairs,
        "sites": sites,
        "direction_counts": counts,
        "totals": list(map(sum, counts)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    folder = parser.parse_args().export
    if folder is not None:
        folder.mkdir(exist_ok=True, parents=True)
    print(
        json.dumps(
            {
                "contact_ranges": geometry(),
                "replay_24": short_pair(),
                "order_six": order_six(folder),
                "tile_symmetries": tiles(),
                "order_eight": order_eight(folder),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
