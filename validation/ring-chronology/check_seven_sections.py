"""Verify seven-site parity examples, their compositions and optional projections.

The exhaustive checks here use the actual cube, independently of any
classification of linear spaces. Coordinates require RDKit only on export.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path

CYCLE = tuple(x for j in range(7) for x in (2**j, -(2 ** ((j + 1) % 7))))
SIGNED = (5, -13, -31, -9, -9, 5, -19, 45, 33, -13, -59, -7, 43, 33)
FIRST = tuple(map(abs, SIGNED))
SECOND = (1, 13, 3, 27, 7, 13, 15, 41, 15, 67, 19, 35, 19, 41)
PAIRS = tuple((2 * j, 2 * j + 1) for j in range(7))


def solve(weights):
    return [
        b
        for b in product((0, 1), repeat=len(weights))
        if sum(w * (1 - 2 * t) for w, t in zip(weights, b, strict=True)) == 0
    ]


def pack(bits):
    return sum(x << i for i, x in enumerate(bits))


def readings(b, pairs=PAIRS):
    return tuple(b[i] ^ b[j] for i, j in pairs)


def pin(rows, pairs):
    """Check the entire table, rather than just one lift of each reading."""
    n = len(pairs)
    assert sorted(i for pair in pairs for i in pair) == list(range(2 * n))
    assert len(rows) == len(set(rows)) == 2**n
    pinned = {}
    for b in rows:
        x = readings(b, pairs)
        assert sum(x) % 2 == 0
        i = pack(x[:-1])
        if b[0] == 0:
            assert i not in pinned
            pinned[i] = b
    assert len(pinned) == 2 ** (n - 1)
    for b in rows:
        if b[0]:
            assert tuple(1 - z for z in b) == pinned[pack(readings(b, pairs)[:-1])]
    return [pinned[i] for i in range(2 ** (n - 1))]


def degree(table):
    """Simultaneous Boolean Möbius transform on the pinned arm bits."""
    values = list(map(pack, table))
    n = len(values).bit_length() - 1
    assert len(values) == 1 << n
    for j in range(n):
        for i in range(1 << n):
            if (i >> j) & 1:
                values[i] ^= values[i ^ (1 << j)]
    return max(i.bit_count() for i, c in enumerate(values) if c)


def difference_rank(rows):
    basis = []
    for b in rows:
        z = pack(b) ^ pack(rows[0])
        for r in basis:
            z = min(z, z ^ r)
        if z:
            basis.append(z)
    return len(basis)


def site_counts(rows, size):
    return dict(
        sorted(
            Counter(
                len({tuple(b[j] for i in sites for j in PAIRS[i]) for b in rows})
                for sites in combinations(range(7), size)
            ).items()
        )
    )


def matchings(weights, rows):
    """A proper sublist of the readings must be uniform on the pinned rows."""
    signature = sorted(
        tuple(sorted(p)) for p in zip(weights[::2], weights[1::2], strict=True)
    )

    def extend(rest, chosen, buckets):
        if len(rest) == 2:
            pairs = chosen + (rest,)
            assert (
                sorted(tuple(sorted((weights[i], weights[j]))) for i, j in pairs)
                == signature
            )
            assert len({readings(b, pairs) for b in rows}) == 64
            return 1
        count = 0
        i = rest[0]
        for pos, j in enumerate(rest[1:], 1):
            children = []
            for group in buckets:
                zero, one = [], []
                for b in group:
                    (zero, one)[b[i] ^ b[j]].append(b)
                if len(zero) != len(one):
                    break
                children.extend((zero, one))
            else:
                count += extend(
                    rest[1:pos] + rest[pos + 1 :], chosen + ((i, j),), children
                )
        return count

    return extend(tuple(range(14)), (), [rows])


def determinant(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    sign = 1
    for j in range(len(a)):
        k = next(k for k in range(j, len(a)) if a[k][j])
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        for i in range(j + 1, len(a)):
            q = a[i][j] / a[j][j]
            a[i] = [x - q * y for x, y in zip(a[i], a[j], strict=True)]
    return sign * prod(row[j] for j, row in enumerate(a))


def ports(rows):
    """Verify the transition functions, the kernel minor and the chain inputs."""
    retain = PAIRS[:4] + (PAIRS[5],)
    table = {}
    gh = {}
    for b in rows:
        y = readings(b, retain)
        f = ((y[1] ^ y[2]) & (1 - y[3]) & (1 - y[4])) ^ y[3] ^ y[4]
        assert b[8] ^ b[13] == f
        assert b[9] ^ b[12] == f ^ (sum(y) % 2)
        key = pack(y + (b[9], b[8]))
        assert key not in table
        table[key] = b
        x = readings(b)
        key = (pack(x[1:4] + x[5:]), x[0])
        pair = (b[1] ^ b[9], b[2] ^ b[6])
        assert gh.setdefault(key, pair) == pair
    assert len(table) == 128 and len(gh) == 64
    assert all(gh[z, 0][0] == gh[z, 1][0] for z in range(32))
    assert sum(h for g, h in gh.values()) == 33
    assert sum(gh[z, 0][1] ^ gh[z, 1][1] for z in range(32)) == 3
    assert sum(table[i][6] for i in range(64)) == 27
    ids = (0, 1, 2, 3, 4, 8, 10, 12, 14, 15, 16, 24, 32)
    minor = determinant([[1 - 2 * x for x in table[i][1:]] for i in ids])
    assert minor == -20480
    return {
        "pinned_minor": int(minor),
        "h_weight": 33,
        "derivative_weight": 3,
        "local_bit_weight": 27,
    }


def compose(rows):
    """Exercise three actual matchings, including both circuit orders."""
    joint = [a + b for a, b in product(rows, repeat=2)]
    assert difference_rank(joint) == 26
    keep = PAIRS[:4] + (PAIRS[5],)
    retain = keep + tuple((a + 14, b + 14) for a, b in keep)
    transitions = ((8, 13), (9, 12), (22, 27), (23, 26))

    def circuit(order):
        return retain + tuple(
            (transitions[i][1], transitions[j][0])
            for i, j in zip(order, order[1:] + order[:1], strict=True)
        )

    chain = tuple(p for i, p in enumerate(PAIRS) if i not in (0, 4))
    chain += tuple(
        (a + 14, b + 14) for i, (a, b) in enumerate(PAIRS) if i not in (1, 3)
    )
    chain += ((1, 16), (9, 17), (0, 20), (8, 21))
    layouts = {
        "separate_visits": circuit((0, 1, 2, 3)),
        "interlaced": circuit((0, 2, 1, 3)),
        "chain": chain,
    }
    found = {k: degree(pin(joint, pairs)) for k, pairs in layouts.items()}
    assert list(found.values()) == [6, 8, 11]
    return found


def projections(weights, table, out):
    from check_fano_projection import base
    from check_hamming_projection import Projection

    class Seven(Projection):
        def reference(self):
            return base()

    lifts = {
        "".join("ZE"[x] for x in readings(b)): [
            (1 - 2 * b[i], 1 - 2 * b[j]) for i, j in PAIRS
        ]
        for b in table
    }
    assert len(lifts) == 64
    model = Seven(7, 10**6, 10**24, Fraction(1, 10**28), 100)
    result = model.verify(
        list(zip(weights[::2], weights[1::2], strict=True)), lifts, out
    )
    if out is not None:
        (out / "lifts.json").write_text(
            json.dumps(lifts, sort_keys=True) + "\n", encoding="ascii"
        )
    return result


def verify(geometry=False, out=None):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    report = {}
    for name, w, rank, counts in [
        ("cycle", CYCLE, 7, {8: 7, 16: 14}),
        ("first", FIRST, 13, {14: 2, 16: 19}),
        ("second", SECOND, 13, {16: 21}),
    ]:
        rows = solve(w)
        table = pin(rows, PAIRS)
        assert difference_rank(rows) == rank
        assert site_counts(rows, 2) == counts
        assert degree(table) == (1 if rank == 7 else 6)
        info = {
            "weights": w,
            "signings": len(rows),
            "pinned": len(table),
            "difference_rank": rank,
            "degree": degree(table),
            "two_sites": counts,
            "three_sites": site_counts(rows, 3),
            "four_sites": site_counts(rows, 4),
        }
        if name != "cycle":
            assert all(a % 2 for a in w) and sum(w) % 4 == 0
            info["labelled_matchings"] = matchings(w, table)
            assert info["labelled_matchings"] == 16
        if name == "first":
            switch = tuple(int(x < 0) for x in SIGNED)
            assert sum(switch) % 2 == 0
            assert {
                tuple(a ^ s for a, s in zip(b, switch, strict=True)) for b in rows
            } == set(solve(SIGNED))
            info["ports"] = ports(rows)
            info["degrees_two_copies"] = compose(rows)
        if geometry or out is not None:
            info["projection"] = projections(
                w, table, None if out is None else out / name
            )
        report[name] = info
    if out is not None:
        import rdkit

        report["rdkit"] = rdkit.__version__
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--geometry",
        action="store_true",
        help="verify interval coordinates without SD export",
    )
    parser.add_argument(
        "--export",
        type=Path,
        help="also write projections, witnesses and checked SD files using RDKit",
    )
    args = parser.parse_args()
    print(json.dumps(verify(args.geometry, args.export), indent=2, sort_keys=True))
