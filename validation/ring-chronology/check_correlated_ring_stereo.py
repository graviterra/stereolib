"""Replay the stereochemical collision and the full bare embedding paths."""

import gzip
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdDetermineBonds, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import cross, dot, sub
from check_whitehead_cleavage_embedding import verify
from correlated_ring_stereo import mirror, read, seed, standard_state, xyz_grid

DATA = ROOT / "docs/papers/data/correlated-ring-stereo"


def bonds(mol):
    return {
        tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in mol.GetBonds()
    }


def sdf(stem):
    return next(iter(Chem.SDMolSupplier(str(DATA / (stem + ".sdf")), removeHs=False)))


def local_stereo(m):
    out = Chem.Mol(m)
    Chem.RemoveStereochemistry(out)
    Chem.AssignStereochemistryFrom3D(out)
    rdCIPLabeler.AssignCIPLabels(out)
    labels = {
        a.GetIdx(): a.GetProp("_CIPCode")
        for a in out.GetAtoms()
        if a.HasProp("_CIPCode")
    }
    assert set(labels) == {16, 34}
    p = xyz_grid(m)
    # Priority F > adjacent CHF > ring CH > H by Rule 1a.
    for i, j, ipso in [(16, 34, 0), (34, 16, 18)]:
        ns = m.GetAtomWithIdx(i).GetNeighbors()
        (h,) = [a.GetIdx() for a in ns if a.GetAtomicNum() == 1]
        (f,) = [a.GetIdx() for a in ns if a.GetAtomicNum() == 9]
        assert {f, j, ipso, h} == {a.GetIdx() for a in ns}
        volume = dot(sub(p[f], p[h]), cross(sub(p[j], p[h]), sub(p[ipso], p[h])))
        assert volume and labels[i] == ("R" if volume < 0 else "S")
    return Chem.MolToSmiles(Chem.RemoveHs(out)), Chem.MolToInchi(out), labels


def exact_path(original, final, edges):
    den = lcm(
        *(v.denominator for coords in [original, final] for pt in coords for v in pt)
    )

    def scale(points):
        return [tuple(int(v * den) for v in row) for row in points]

    return verify(scale(original), scale(final), edges)


def main():
    src, A, B = map(sdf, ("seed", "threaded", "mirror"))
    heavy = bonds(src)
    assert xyz_grid(seed()) == xyz_grid(src) and len(heavy) == 53
    assert bonds(A) == bonds(B) and len(bonds(A)) == 149
    assert rdMolDescriptors.CalcMolFormula(A) == "C50H96F2"
    ap, bp = xyz_grid(A), xyz_grid(B)
    assert bp == [(x, y, -z) for x, y, z in ap]
    ordinary_a = local_stereo(A)
    ordinary_b = local_stereo(B)
    assert ordinary_a[:2] == ordinary_b[:2]
    assert Chem.InchiToInchiKey(ordinary_a[1]) == "VGNQQRJZQGDGNN-SVDAGORYSA-N"
    assert ordinary_a[2] == {16: "S", 34: "R"} and ordinary_b[2] == {16: "R", 34: "S"}
    assert read(A) == (("R", 0), ("S", 1)) and read(B) == (("R", 1), ("S", 0))
    # The reader cannot use input numbering to break the end exchange.
    for m in [A, B]:
        assert read(Chem.RenumberAtoms(m, list(range(m.GetNumAtoms()))[::-1])) == read(
            m
        )
    unsupported = Chem.Mol(A)
    unsupported.GetAtomWithIdx(0).SetIsotope(13)
    try:
        read(unsupported)
    except ValueError as exc:
        assert "isotope" in str(exc)
    else:
        raise AssertionError("isotope-labelled structure accepted")
    mapped_h = Chem.Mol(A)
    next(a for a in mapped_h.GetAtoms() if a.GetAtomicNum() == 1).SetAtomMapNum(4)
    try:
        read(mapped_h)
    except ValueError as exc:
        assert "unnumbered" in str(exc)
    else:
        raise AssertionError("mapped hydrogen accepted")
    # Recover the atom graph independently from full decimal optimized coordinates.
    x = Chem.MolFromXYZFile(str(DATA / "xtbopt.xyz"))
    assert [a.GetAtomicNum() for a in x.GetAtoms()] == [
        a.GetAtomicNum() for a in A.GetAtoms()
    ]
    assert xyz_grid(x) == ap
    rdDetermineBonds.DetermineConnectivity(x)
    assert bonds(x) == bonds(A)
    wbo = [line.split() for line in (DATA / "wbo").read_text().splitlines()]
    assert {
        tuple(sorted((int(a) - 1, int(b) - 1))) for a, b, k in wbo if float(k) > 0.3
    } == bonds(A)
    exact = [
        tuple(map(Fraction, row.split()[1:]))
        for row in (DATA / "xtbopt.xyz").read_text().splitlines()[2:]
    ]
    base = [tuple(Fraction(v, 10**4) for v in row) for row in xyz_grid(src)]
    assert exact_path(base, exact, heavy) == 1378
    assert verify(xyz_grid(src), ap, heavy) == 1378
    reflected = xyz_grid(mirror(src))
    # Reverse just the guest traversal. Only the two dangling F positions now differ.
    relabel = list(range(36)) + [36 + (-i) % 16 for i in range(16)]
    assert {tuple(sorted((relabel[i], relabel[j]))) for i, j in heavy} == heavy
    target = [reflected[j] for j in relabel]
    assert {i for i, (p, q) in enumerate(zip(xyz_grid(src), target)) if p != q} == {
        17,
        35,
    }
    assert verify(xyz_grid(src), target, heavy) == 1378
    # Eight numbered standard constructions. The rotated pairs swap both ends at once.
    correlated = Counter()
    marginals = set()
    for a, b, t in product([-1, 1], repeat=3):
        m = standard_state(a, b, t)
        obs = read(m)
        correlated[obs] += 1
        marginals.add((tuple(h for h, k in obs), tuple(sorted(k for h, k in obs))))
        partner = standard_state(-b, -a, -t)
        # Rotation by pi about y maps ring traversal i->i, guest traversal i->-i or i+8.
        rotated = [(-x, y, -z) for x, y, z in xyz_grid(m)]
        other = xyz_grid(partner)
        # Use each atom's unique transformed position to reconstruct the one graph automorphism.
        assert len(set(other)) == 52 and set(rotated) == set(other)
        g = [other.index(q) for q in rotated]
        assert {tuple(sorted((g[i], g[j]))) for i, j in heavy} == heavy
        assert read(partner) == obs
    assert len(marginals) == 3 and sorted(correlated.values()) == [2, 2, 2, 2]
    assert (
        "GEOMETRY OPTIMIZATION CONVERGED"
        in gzip.decompress((DATA / "opt.log.gz").read_bytes()).decode()
    )
    hesslog = gzip.decompress((DATA / "hess.log.gz").read_bytes()).decode()
    assert "normal termination of xtb" in hesslog
    rows = [r.split() for r in (DATA / "vibspectrum").read_text().splitlines()]
    freq = [float(r[2]) for r in rows if len(r) >= 3 and r[0].isdigit() and r[1] == "a"]
    assert len(freq) == 438 and min(freq) == 7.20
    print(ordinary_a[0], Chem.InchiToInchiKey(ordinary_a[1]))
    print(
        "8 numbered seeds, 4 joint classes, 3 marginal classes; exact bare graph paths and mirror verified."
    )


if __name__ == "__main__":
    main()
