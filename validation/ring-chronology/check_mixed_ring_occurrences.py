"""Differential checks on reflected unsaturated ring constitutions with arbitrary donor placement."""

import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read_tetrahedral

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
CIS = Chem.BondStereo.STEREOCIS
TRANS = Chem.BondStereo.STEREOTRANS
HALOGENS = (9, 17, 35, 53)
DECORATIONS = (
    (1, 1),
    *((1, h) for h in HALOGENS),
    *combinations(HALOGENS, 2),
    *((h, h) for h in HALOGENS),
)


def generate(n, rng, *, antipodal=False, central_alkene=False):
    """Build bonds, then set hands and carrier references in the resulting neighbour order."""
    ring_bonds = list(range(1, n - 1))
    rng.shuffle(ring_bonds)
    if central_alkene:
        ring_bonds.insert(0, (n - 1) // 2)
    if antipodal:
        ring_bonds = [1]
    doubles, occupied = {}, set()
    for i in ring_bonds:
        orbit = {i, n - 1 - i}
        sites = {v for a in orbit for v in (a, a + 1)}
        if len(sites) != 2 * len(orbit) or occupied & sites:
            continue
        if not doubles or rng.random() < 0.45:
            together = rng.choice((False, True))
            doubles.update((k, together) for k in orbit)
            occupied.update(sites)
    assert doubles
    satellite = {}
    for i in range(n // 2 + 1):
        satellite[i] = (1,) if i in occupied else rng.choice(DECORATIONS)
        if antipodal and i not in occupied:
            satellite[i] = (1, 35) if i == n // 2 else (1, 1)
        satellite[-i % n] = satellite[i]
    satellite[0] = (9, 17)
    g = Chem.RWMol()
    for _ in range(n):
        g.AddAtom(Chem.Atom(6))
    edges = list(range(n))
    rng.shuffle(edges)
    for i in edges:
        k = (i + 1) % n
        a, b = (k, i) if rng.randrange(2) else (i, k)
        g.AddBond(a, b, Chem.BondType.DOUBLE if i in doubles else Chem.BondType.SINGLE)
    for i in range(n):
        for z in satellite[i]:
            a = g.AddAtom(Chem.Atom(z))
            g.AddBond(i, a, Chem.BondType.SINGLE)
        if len(set(satellite[i])) == 2:
            g.GetAtomWithIdx(i).SetChiralTag(rng.choice((CW, CCW)))
    m = g.GetMol()
    Chem.SanitizeMol(m)
    for i, together in doubles.items():
        j = (i + 1) % n
        b = m.GetBondBetweenAtoms(i, j)
        refs = []
        for v, w in ((i, j), (j, i)):
            other = [x for x in m.GetAtomWithIdx(v).GetNeighbors() if x.GetIdx() != w]
            pick = rng.choice(other)
            refs.append(pick.GetIdx())
            if pick.GetAtomicNum() == 1:
                together = not together
        if b.GetBeginAtomIdx() != i:
            refs.reverse()
        b.SetStereoAtoms(*refs)
        b.SetStereo(CIS if together else TRANS)
    if central_alkene:
        assert n % 2 and (n - 1) // 2 in doubles
    return m, satellite


def compare(m, focus):
    independent = Chem.Mol(m)
    for a in independent.GetAtoms():
        a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(independent)
    a = independent.GetAtomWithIdx(focus)
    expected = a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else None
    reading = read_tetrahedral(m, focus)
    assert reading.descriptor == expected, (
        focus,
        Chem.MolToSmiles(m),
        reading,
        expected,
    )
    return reading


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rng = Random(174931)
    counts = Counter()
    for n in range(8, 18):
        for sample in range(22):
            antipodal = sample < 2 and n % 2 == 0
            central = sample < 4 and n % 2 == 1
            m, satellites = generate(
                n, rng, antipodal=antipodal, central_alkene=central
            )
            root = compare(m, 0)
            counts[root.ring_rule] += 1
            if antipodal:
                assert (root.ring_rule, root.ring_sphere) == ("5", n // 2)
                assert root.descriptor in ("r", "s")
                # One physical donor appears on both paths. Its two
                # occurrence-specific hands must oppose for this Rule 5 call.
                inverted = Chem.Mol(m)
                inverted.GetAtomWithIdx(n // 2).InvertChirality()
                opposite = compare(inverted, 0)
                assert opposite.ring_rule == "5" and opposite.ring_sphere == n // 2
                assert (root.descriptor, opposite.descriptor) in (
                    ("r", "s"),
                    ("s", "r"),
                )
                missing = Chem.Mol(m)
                missing.GetAtomWithIdx(n // 2).SetChiralTag(
                    Chem.ChiralType.CHI_UNSPECIFIED
                )
                assert compare(missing, 0).descriptor is None
            if sample % 5 == 0:
                order = list(range(m.GetNumAtoms()))
                rng.shuffle(order)
                p = Chem.RenumberAtoms(m, order)
                r = compare(p, order.index(0))
                assert (r.ring_rule, r.ring_sphere, r.descriptor) == (
                    root.ring_rule,
                    root.ring_sphere,
                    root.descriptor,
                )
                for i in range(1, n):
                    if len(set(satellites[i])) == 2:
                        compare(p, order.index(i))
    assert counts["4b"] and counts["5"] and counts[None]
    print(
        f"RDKit {rdBase.rdkitVersion}: {sum(counts.values())} reflected ring roots: {dict(counts)}"
    )


if __name__ == "__main__":
    main()
