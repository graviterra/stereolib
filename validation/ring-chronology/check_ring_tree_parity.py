"""Certify minimal failures on paths and branching trees of partial readings."""

import json
import sys
from itertools import combinations
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_join_depth import depth_system
from ring_join_parity import side
from ring_tree_parity import Piece, tree_test


def require(check):
    if not check:
        raise AssertionError("Unexpected tree certificate")


def marker_labels(piece):
    return [2 * e + i for e in piece.edges for i in (0, 1)]


def verify(pieces, want, *, family=True):
    result = tree_test(tuple(pieces))
    require(result.depth == want)
    if want is None:
        boundary = [0] * (2 * len(pieces) - 2)
        for p, normal in zip(pieces, result.equations, strict=True):
            require(len(normal) == p.width and all(c % 2 for c in normal))
            for row in p.rows:
                require(
                    sum(c * (1 - 2 * (row >> j & 1)) for j, c in enumerate(normal)) == 0
                )
            slots = marker_labels(p)
            for j, c in zip(slots, normal[-len(slots) :], strict=True):
                boundary[j] += c
        require(not any(boundary))
        return
    n = 1 << want
    require(result.equations is None and len(result.numerators) == 2 * len(pieces) - 2)
    if family:
        require(all(x % 2 for x in result.numerators))
    total = 0
    common = {}
    exterior = []
    for p, actual in zip(pieces, result.scaled_lifts, strict=True):
        slots = marker_labels(p)
        target = (0,) * (p.width - len(slots)) + tuple(
            result.numerators[i] for i in slots
        )
        # Recompose each residue using only the local span. The actual
        # exterior may change by n times an integer, which is allowed.
        c = side(p.width, p.rows)
        scale = lcm(*(row[j] for j, row in c.pivots))
        reconstructed = [0] * p.width
        for j, row in c.pivots:
            if actual[j]:
                coefficient = actual[j] * (scale // row[j])
                for i, v in enumerate(row):
                    reconstructed[i] += v * coefficient
        require(tuple(reconstructed) == tuple(scale * x for x in actual))
        for slot, value in zip(slots, actual[-len(slots) :], strict=True):
            require(
                common.setdefault(slot, value) == value
                and value % n == result.numerators[slot]
            )
        exterior.extend(actual[: -len(slots)])
        if not want:
            continue
        lifted = [0] * p.width
        for j, row in c.pivots:
            coeff = target[j] * pow(row[j], -1, n) % n
            for q, v in enumerate(row):
                lifted[q] += coeff * v
        require(all((a - b) % n == 0 for a, b in zip(lifted, target, strict=True)))
        total += sum(a * b for a, b in zip(c.normal, target, strict=True))
    require(tuple(exterior) == tuple(n * x for x in result.odd_point))
    require(sum(result.odd_point) % 2)
    if want:
        require(total % (2 * n) == n)


def piece(h, t, edges):
    a = depth_system(h, t, len(edges))
    d = 1 << a.inputs
    rows = a.representatives()
    require(
        len(set(a.columns) | {((1 << d) - 1) ^ c for c in a.columns}) == 2 * a.width
    )
    offset = a.width - 2 * a.degree
    seen = set()
    for r in rows:
        bits = tuple(
            (r >> j ^ r >> (j + 1)) & 1
            for j in (*range(0, 2 * a.visible, 2), *range(offset, a.width, 2))
        )
        require(sum(bits) % 2 == r.bit_count() % 2 == 0)
        seen.add(bits)
    require(len(seen) == d)
    v = a.scaled_point()
    require(v[offset:] == (-1,) * (2 * a.degree))
    require(all(x % (1 << h) == 0 for x in v[:offset]))
    require(sum(v[2 * a.visible : offset]) % (2 << h) == 0)
    require([j for j, x in enumerate(v[: 2 * a.visible]) if x] == ([2] if t else []))
    require(v[2] == t * (-2) ** h)
    return Piece(a.width, edges, rows), a.visible


def project(p, labels):
    m = p.width - 2 * len(p.edges)
    order = sorted(p.edges, key=lambda e: e in labels)
    rows = tuple(
        (r % (1 << m))
        | sum(
            (r >> (m + 2 * p.edges.index(e)) & 3) << (m + 2 * i)
            for i, e in enumerate(order)
        )
        for r in p.rows
    )
    return Piece(p.width, tuple(labels[e] for e in order if e in labels), rows)


def test(name, h, edges):
    size = len(edges) + 1
    items = [
        piece(h, int(i == 0), tuple(e for e, pair in enumerate(edges) if i in pair))
        for i in range(size)
    ]
    pieces = [p for p, _ in items]
    verify(pieces, h)
    control = pieces.copy()
    control[0] = piece(h, 0, pieces[0].edges)[0]
    verify(control, None)
    second = pieces.copy()
    second[-1] = piece(h, 1, pieces[-1].edges)[0]
    verify(second, None)
    count = 0
    for k in range(1, size):
        for nodes in combinations(range(size), k):
            inside = [e for e, (u, v) in enumerate(edges) if u in nodes and v in nodes]
            if len(inside) != k - 1:
                continue
            count += 1
            if k == 1:
                p = pieces[nodes[0]]
                require(side(p.width, p.rows).normal is not None)
            else:
                mapping = {e: i for i, e in enumerate(inside)}
                verify([project(pieces[i], mapping) for i in nodes], None)
    readings = sum(v for _, v in items)
    return {
        "tree": name,
        "edges": edges,
        "height": h,
        "visible_bits": readings,
        "even_words_by_count": 1 << (readings - 1),
        "proper_connected_checks": count,
    }


def edge_cases():
    # The raw residues on the first vertex sum to two, but its real
    # rows sum to zero. Exact lifting requires an integer correction.
    example = (
        Piece(4, (1, 0), (6, 3, 5)),
        Piece(4, (2, 0), (5, 0)),
        Piece(6, (1, 3), (16, 4, 7)),
        Piece(4, (2,), (2, 1, 7)),
        Piece(4, (3,), (5, 3, 0)),
    )
    verify(example, 1, family=False)
    first = Piece(4, (0,), (0, 5))
    bad = Piece(4, (0,), tuple(i for i in range(16) if i.bit_count() % 2 == 0))
    verify((first, bad), 0, family=False)
    verify((bad, first), 0, family=False)
    for pieces in (
        (first, first, first),
        (first, Piece(4, (0,), (0, 3))),
        (Piece(4, (0, 0), (0, 5)), first),
    ):
        try:
            tree_test(pieces)
        except ValueError:
            continue
        raise AssertionError("Invalid tree accepted")


if __name__ == "__main__":
    edge_cases()
    reports = [
        test("edge", 1, ((0, 1),)),
        test("path", 4, tuple((i, i + 1) for i in range(5))),
        test("star", 3, ((0, 1), (0, 2), (0, 3))),
        test("branched", 2, ((0, 1), (1, 2), (1, 3), (3, 4), (3, 5))),
        test("path", 8, ((0, 1), (1, 2))),
    ]
    print(json.dumps(reports, indent=2))
