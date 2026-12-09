"""Enumerate all simple six-vertex graphs and their straight-edge motion components."""

import argparse
import csv
from collections import Counter
import hashlib
import math
import re
import subprocess
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from six_vertex_ring_motion import QUADS, V, component_labels, minor

OUT = ROOT / "docs/papers/data/six-vertex-motion/census.tsv"
# Lexicographically minimal graph6 representation. First edge is the high bit.
PAIRS = tuple((i, j) for j in V for i in range(j))
WEIGHTS = {pair: 1 << (14 - i) for i, pair in enumerate(PAIRS)}
FULL = (1 << 15) - 1
PERMS = tuple(permutations(V))


def graph_code(m):
    return "E" + "".join(chr(63 + ((m << 3) >> k & 63)) for k in (12, 6, 0))


def edge_set(mask):
    return frozenset(e for e in PAIRS if WEIGHTS[e] & mask)


def edge_id(edges):
    return sum(WEIGHTS[tuple(sorted(e))] for e in edges)


def perm_edges(edges, p):
    return edge_id((p[a], p[b]) for a, b in edges)


def named_masks():
    c6 = [(i, (i + 1) % 6) for i in V]
    tri = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
    defs = {
        "C6": c6,
        "triangular-prism": tri + [(0, 3), (1, 4), (2, 5)],
        "two-triangles": tri,
        "K3,3": [(a, b) for a in range(3) for b in range(3, 6)],
        "K6": PAIRS,
        "K6-e": PAIRS[:-1],
        "octahedron": [e for e in PAIRS if e not in ((0, 1), (2, 3), (4, 5))],
        "K5+isolated": [e for e in PAIRS if 5 not in e],
    }
    return {min(perm_edges(e, p) for p in PERMS): n for n, e in defs.items()}


def graphs():
    available = set(range(1 << 15))
    while available:
        mask = min(available)
        es = edge_set(mask)
        permuted = [perm_edges(es, p) for p in PERMS]
        orbit = set(permuted)
        autos = [p for p, m in zip(PERMS, permuted) if m == mask]
        assert (
            mask == min(orbit) and orbit <= available and len(orbit) * len(autos) == 720
        )
        available -= orbit
        yield mask, es, autos


def transform(p):
    """Permutation action on the 15 oriented four-point signs."""
    inputs = []
    flip = 0
    for i, q in enumerate(QUADS):
        image = tuple(p[j] for j in q)
        idx = QUADS.index(tuple(sorted(image)))
        inputs.append(idx)
        if minor(FULL, image) < 0:
            flip |= 1 << i

    def action(m):
        return flip ^ sum(((m >> k) & 1) << i for i, k in enumerate(inputs))

    return action


def connected(es):
    seen = {0}
    for _ in V:
        for a, b in es:
            if a in seen or b in seen:
                seen.update((a, b))
    return len(seen) == 6


def all_rows():
    names = named_masks()
    actions = {p: transform(p) for p in PERMS}
    rows = []
    for mask, edges, autos in graphs():
        labels = component_labels(edges, frozenset())
        comps = set(labels.values())
        labelled_achiral = sum(labels[q ^ FULL] == q for q in comps)
        # Compute entire automorphism orbit from each new representative.
        quotient = {}
        for q in sorted(comps):
            if q in quotient:
                continue
            orbit = {labels[actions[p](q)] for p in autos}
            assert q == min(orbit) and not quotient.keys() & orbit
            quotient.update((a, q) for a in orbit)
        assert quotient.keys() == comps
        unlabelled = set(quotient.values())
        mirror = {q: quotient[labels[FULL ^ q]] for q in unlabelled}
        assert all(mirror[r] == q for q, r in mirror.items())
        free = sum(q == r for q, r in mirror.items())
        ds = sorted(sum(i in e for e in edges) for i in V)
        rows.append(
            (
                graph_code(mask),
                names.get(mask, "."),
                len(edges),
                "".join(map(str, ds)),
                int(connected(edges)),
                len(autos),
                len(comps),
                labelled_achiral,
                (len(comps) - labelled_achiral) // 2,
                len(unlabelled),
                free,
                (len(unlabelled) - free) // 2,
            )
        )
    rows.sort(key=lambda r: (r[2], r[0]))
    assert len(rows) == 156 and sum(r[4] for r in rows) == 112
    assert sum(720 // r[5] for r in rows) == 32768
    assert any(r[1] == "K6" and r[6] == 260 and r[9] == 3 for r in rows)
    assert any(r[1] == "K6-e" and r[6] == 158 for r in rows)
    assert any(r[1] == "triangular-prism" and r[6] == 15 and r[9] == 5 for r in rows)
    assert any(r[1] == "C6" and r[6] == 5 and r[9] == 3 for r in rows)
    return rows


def historical(rows):
    """Compare the numerical statements printed in Glushak 2008 to the census."""
    with (OUT.parent / "glushak-2008.tsv").open() as handle:
        records = list(csv.DictReader(handle, delimiter="\t"))
    table = {r[0]: r for r in rows}
    assert len(records) == 156 and {r["graph6"] for r in records} == table.keys()
    checked, failures = Counter(), []
    for r in records:
        actual = table[r["graph6"]][6]
        q = int(r["edges"])
        assert q == table[r["graph6"]][2]
        rel, bound = r["2008_relation"], r["2008_count"]
        if rel == "?":
            assert bound == "."
            checked["unquantified"] += 1
        elif rel == "=":
            assert actual == int(bound)
            checked["exact"] += 1
        elif rel == ">=":
            bound = int(bound)
            if actual < bound:
                failures.append(
                    (q, int(r["index_within_edge_count"]), r["graph6"], bound, actual)
                )
            else:
                checked["tight" if actual == bound else "stronger"] += 1
        else:
            raise ValueError("unknown historical relation")
    assert checked == {"exact": 95, "unquantified": 10, "tight": 31, "stronger": 19}
    assert failures == [(12, 3, "EJ~w", 30, 28)]
    # Nemzer, Table A.2: Harary index (6,12,3) uniquely has -1 as a triple
    # eigenvalue. Check this multiplicity with exact integer polynomial arithmetic.
    ranks = {}
    for r in records:
        if r["edges"] != "12":
            continue
        mask = 0
        for c in r["graph6"][1:]:
            mask = 64 * mask + ord(c) - 63
        es = edge_set(mask >> 3)
        # Coefficients of det(t I-(A+I)); for fixed entries use polynomial
        # multiplication by (t-1), and for off-diagonal edges by (-1).
        coeff = [0] * 7
        for p in PERMS:
            if any(a != b and tuple(sorted((a, b))) not in es for a, b in enumerate(p)):
                continue
            f = sum(a == b for a, b in enumerate(p))
            odd = sum(p[i] > p[j] for i, j in PAIRS)
            for k in range(f + 1):
                coeff[k] += (-1) ** (odd + 6 - k) * math.comb(f, k)
        ranks[r["graph6"]] = next(i for i, c in enumerate(coeff) if c)
    assert [m for m, r in ranks.items() if r == 3] == ["EJ~w"]
    return records


def verify_clancy(pdf, records):
    """Read the published diagrams' six circles and edge endpoints from Fig. 29."""
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == (
        "712bda1b7dec3e71f4290fb6a7cddb0c29030d81870a63aab46319e5b10974a4"
    )
    with TemporaryDirectory() as temp:
        svg = Path(temp) / "figure.svg"
        subprocess.run(
            ["pdftocairo", "-f", "61", "-l", "61", "-svg", str(pdf), str(svg)],
            check=True,
        )
        root = ET.parse(svg)
    vs, edges, figures = [], [], []

    def finish():
        assert len(vs) == 6 and len(set(edges)) == len(edges)
        figures.append(tuple(edges))
        vs.clear()
        edges.clear()

    for p in root.iter():
        if p.get("stroke-width") != "0.518":
            continue
        vals = list(map(float, re.findall(r"-?[\d.]+", p.get("transform"))))
        assert vals[:4] == [1, 0, 0, -1]
        x, y = vals[-2:]
        d = p.get("d")
        if " C " in d:
            if len(vs) == 6:
                finish()
            vs.append((x - 1.728, y))
            continue
        assert " L " in d and len(vs) == 6
        u, v, w, z = map(float, re.findall(r"-?[\d.]+", d))

        def nearest(point):
            ds = sorted(
                (sum((a - b) ** 2 for a, b in zip(pt, point)), i)
                for i, pt in enumerate(vs)
            )
            assert ds[0][0] < 5 and ds[1][0] > 20
            return ds[0][1]

        i, j = nearest((x + u, y - v)), nearest((x + w, y - z))
        assert i != j
        edges.append(tuple(sorted((i, j))))
    finish()
    assert len(figures) == 156
    seen = Counter()
    for edges, r in zip(figures, records, strict=True):
        q = len(edges)
        seen[q] += 1
        m = min(perm_edges(edges, p) for p in PERMS)
        assert (q, seen[q], graph_code(m)) == (
            int(r["edges"]),
            int(r["index_within_edge_count"]),
            r["graph6"],
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--write", action="store_true", help="create or refresh the computed TSV"
    )
    p.add_argument(
        "--figure-pdf", type=Path, help="also read the original Clancy et al. Figure 29"
    )
    args = p.parse_args()
    rows = all_rows()
    records = historical(rows)
    if args.figure_pdf:
        verify_clancy(args.figure_pdf, records)
    head = (
        "graph6",
        "name",
        "edges",
        "degrees_sorted",
        "connected",
        "automorphisms",
        "labelled",
        "labelled_achiral",
        "labelled_mirror_pairs",
        "unlabelled",
        "unlabelled_achiral",
        "unlabelled_mirror_pairs",
    )
    out = "\n".join("\t".join(map(str, row)) for row in (head, *rows)) + "\n"
    if args.write:
        OUT.write_text(out)
    else:
        assert OUT.read_text() == out, "census table does not match recomputation"
    print("156 graphs, 112 connected; 32,768 labelled graphs covered.")
    print(
        "Component sums over graph types:",
        tuple(sum(r[i] for r in rows) for i in range(6, 12)),
    )
    for r in rows:
        if r[1] != ".":
            print(r[1], r[0], r[6:])


if __name__ == "__main__":
    main()
