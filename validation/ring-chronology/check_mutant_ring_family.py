"""Integer-coordinate mutant local knots on a Hopf-linked pair of isotope-traced rings.

For m disjoint knot boxes, vary the number j of Conway summands from 0 to m.
All m+1 links have the same full oriented Jones and Conway polynomials for
each fixed E/Z, while their nontrivial component has Seifert genus 2m+j.
See docs/papers/mutant-ring-polynomials.md for proofs and external inputs.
"""

import sys
from collections import Counter
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_polynomial import bracket
from alkene_ring_linking import (
    cross,
    crossing_sum,
    dot,
    edges,
    embedded,
    same_side,
    sub,
)
from ring_link_diagram import conway, exact_diagram

# Sage reference examples for 11n34 and 11n42, using the same handedness.
CONWAY = (1, 1, 2, -3, 2, -3, 1, -2, -2, -3, -3)
KT = (1, -2, 3, -2, 3, -2, -2, -1, 2, -3, -3, 2, 2)
BLOCK = 200
# Knot Atlas common Jones in q; the polygon reader uses q=A^-4.
KNOT_JONES = {4: -1, 3: 2, 2: -2, 1: 2, -2: 1, -3: -2, -4: 2, -5: -2, -6: 1}


def knot_arc(word):
    """Cut the leftmost closure arc of a four-strand braid; pad to 13 slabs."""
    word = tuple(word) + (0,) * (13 - len(word))
    traces = []
    for start in range(4):
        j = start
        pts = [(4 * j, 8, 0)]
        for i, g in enumerate(word):
            y = 8 + 4 * i
            a = abs(g) - 1
            swap = bool(g) and j in (a, a + 1)
            dest = 2 * a + 1 - j if swap else j
            z = (1 if (j == a) == (g > 0) else -1) if swap else 0
            pts.extend(((4 * j, y + 1, z), (4 * dest, y + 3, z), (4 * dest, y + 4, 0)))
            j = dest
        traces.append((pts, j))
    arc = [(0, 0, 0)]
    j = 0
    used = set()
    while j not in used:
        used.add(j)
        pts, j = traces[j]
        arc.extend(pts)
        if j:
            offset = 2 * (4 - j)
            x, outer = 4 * j, 20 + offset
            arc.extend(
                (
                    (x, 60 + offset, 0),
                    (outer, 60 + offset, 0),
                    (outer, 8 - offset, 0),
                    (x, 8 - offset, 0),
                )
            )
    assert len(used) == 4 and j == 0
    arc.append((0, BLOCK, 0))
    assert len(arc) == 174 and all(0 < y < BLOCK for _, y, _ in arc[1:-1])
    return arc


def family(m, j):
    """Two equal cycles. The right-hand return contains m local knot boxes."""
    if not 0 <= j <= m:
        raise ValueError("require 0 <= j <= m")
    knots = [knot_arc(CONWAY if i < j else KT) for i in range(m)]
    result = []
    for side in (-1, 1):
        s = side
        pts = [(5 * s, -10, 0), (8 * s, -5, 0), (5 * s, 0, 0)]
        for i in range(2):
            y = 15 * i
            z = -5 * s
            pts.extend(((5 * s, y + 5, z), (-5 * s, y + 10, z), (-5 * s, y + 15, 0)))
            s = -s
        top = 40 + BLOCK * m
        pts.extend(((5 * s, top + 3, 0), (100 * s, top + 3, 0)))
        for i in reversed(range(m)):
            shape = (
                knots[i] if s == 1 else [(0, (t * BLOCK) // 173, 0) for t in range(174)]
            )
            # Blocks share one boundary point, which is included only once.
            pts.extend(
                (
                    (s * (100 + x), 40 + i * BLOCK + y, z)
                    for x, y, z in reversed(shape if i == m - 1 else shape[:-1])
                )
            )
        pts.extend(((100 * s, -15, 0), (8 * s, -15, 0)))
        result.append(pts)
    assert len(result[0]) == len(result[1]) == (173 * m + 14 if m else 13)
    return result


def simplified(cycle):
    """Suppress exact collinear subdivisions; preserve the polygon's image."""
    pts = list(cycle)
    while True:
        for i, b in enumerate(pts):
            u, v = sub(b, pts[i - 1]), sub(pts[(i + 1) % len(pts)], b)
            if not any(cross(u, v)) and dot(u, v) > 0:
                del pts[i]
                break
        else:
            return pts


def diagram(cycles):
    a, b = map(simplified, cycles)
    pts = a + b
    rows = (tuple(range(len(a))), tuple(range(len(a), len(pts))))
    assert a[0] == cycles[0][0] and b[0] == cycles[1][0]
    embedded(pts, [*edges(rows[0]), *edges(rows[1]), (0, len(a))])
    return exact_diagram(pts, rows, (1, 3, 10000))


def molecule(cycles, label):
    a, b = cycles
    n = len(a)
    graph = Chem.RWMol()
    for _ in a + b:
        graph.AddAtom(Chem.Atom(6))
    for base in (0, n):
        for i in range(n):
            graph.AddBond(base + i, base + (i + 1) % n, Chem.BondType.SINGLE)
    graph.AddBond(0, n, Chem.BondType.DOUBLE)
    for i in (1, n + 1 if label == "Z" else 2 * n - 1):
        graph.GetAtomWithIdx(i).SetIsotope(13)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    conf = Chem.Conformer(2 * n)
    conf.Set3D(True)
    for i, pt in enumerate(a + b):
        conf.SetAtomPosition(i, pt)
    mol.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    assert mol.GetBondBetweenAtoms(0, n).GetProp("_CIPCode") == label
    return mol


def directed_words(words, label):
    a, b = words
    if label == "Z":
        return words
    mixed = {x[0] for x in a} & {x[0] for x in b}
    return tuple(
        tuple((i, o, -s if i in mixed else s) for i, o, s in row)
        for row in (a, reversed(b))
    )


def check(m, j, polys):
    a, b = family(m, j)
    n = len(a)
    assert same_side(a + b, list(range(n)), list(range(n, 2 * n)))
    words = diagram((a, b))
    # At generic slight tilt, only the two Hopf crossings plus the braid
    # crossings survive; check the self-crossings against the source words.
    assert len({i for row in words for i, _, _ in row}) == 2 + j * len(CONWAY) + (
        m - j
    ) * len(KT)
    # Each entire knot box occupies only x >= 100. A ball around its
    # slab misses the companion ring, bridge, and the braid to the left.
    assert crossing_sum(a, b, (1, 2)) == 2
    ids = []
    for label in ("E", "Z"):
        w = directed_words(words, label)
        poly = (
            (tuple(sorted(bracket(w, oriented=True).items())), conway(w))
            if m <= 1
            else None
        )
        if poly is not None:
            assert polys.setdefault((m, label), poly) == poly
            assert poly[1] == (0, 1 if label == "Z" else -1)
            if m == 1:
                expected = Counter()
                for h, c in polys[(0, label)][0]:
                    for degree, v in KNOT_JONES.items():
                        expected[h - 4 * degree] += c * v
                assert dict(poly[0]) == {i: v for i, v in expected.items() if v}
        mol = molecule((a, b), label)
        inchi = Chem.MolToInchi(mol)
        assert inchi.startswith("InChI=1S/") and "/i" in inchi
        ids.append((Chem.MolToSmiles(mol), inchi))
    assert ids[0] != ids[1]
    return tuple(ids)


def main():
    polys = {}
    for m in range(3):
        ids = {check(m, j, polys) for j in range(m + 1)}
        assert len(ids) == 1
        print(
            f"m={m}: {m + 1} placements, {len(family(m, 0)[0])} carbons per ring, assigned E and Z."
        )
    # Polynomial equality was recomputed directly on the full coordinate
    # diagrams for a knot of either type. For m>1 use the connected-sum theorem.
    print(
        "Full Jones and Conway match for the two one-box links at each fixed E/Z; all six diagrams pass."
    )


if __name__ == "__main__":
    main()
