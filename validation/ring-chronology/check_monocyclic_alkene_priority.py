"""Replay the public reader, its domain, the cap witnesses and the published octyl input."""

import json
import sys
from pathlib import Path
from random import Random

from check_alkene_tetrahedral_transfer import cases, difference, molecule, rows
from check_two_ended_alkene_return import cycloalkene, directional_smiles
from rdkit import Chem, rdBase

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from monocyclic_alkene_priority import read

ST = Chem.BondStereo


def verify(m):
    d = read(m)
    h = Chem.AddHs(m)
    for e in d.ends:
        pair = difference(
            rows(h, e.atom, e.ring_neighbor), rows(h, e.atom, e.pendant_neighbor)
        )
        assert pair == (1 if e.senior == e.ring_neighbor else -1, e.sphere)
    return d


def actual_cap(m, tail, cap):
    """Read the original two bonds in the independently constructed saturated graph."""
    g = Chem.RWMol(m)
    g.GetBondWithIdx(0).SetBondType(Chem.BondType.SINGLE)
    if cap:  # null adds H on both ends via ordinary implicit valence
        lig = Chem.MolFromSmiles(cap)
        for end in (0, 1):
            start = g.GetNumAtoms()
            g.InsertMol(lig)
            g.AddBond(end, start, Chem.BondType.SINGLE)
    final = g.GetMol()
    Chem.SanitizeMol(final)
    final = Chem.AddHs(final)
    return difference(rows(final, 0, 2), rows(final, 0, tail))


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    rng = Random(2636)
    carbon = hetero = late = 0
    for kind, n, left, right, decs in cases():
        m, _ = molecule(n, left, right, decs)
        d = verify(m)
        carbon += len(d.ends)
        if kind not in ("matched-decorated", "random"):
            continue
        g = Chem.RWMol(m)
        # Paired atom-number changes are unnecessary for the theorem. Keep
        # a sample unmodified at the exterior so that some long ties survive.
        for a in g.GetAtoms():
            if a.GetIdx() < 2 or rng.random() >= 0.18:
                continue
            options = {1: [7, 8, 9, 16, 17, 35, 53], 2: [7, 8, 16], 3: [7]}.get(
                a.GetDegree(), []
            )
            if options:
                a.SetAtomicNum(rng.choice(options))
        if all(a.GetAtomicNum() == 6 for a in g.GetAtoms()):
            continue
        m = g.GetMol()
        Chem.SanitizeMol(m)
        if any(a.GetIsAromatic() for a in m.GetAtoms()):
            continue  # Sanitization can perceive aromaticity in the modified small cycles.
        d = verify(m)
        hetero += len(d.ends)
        late += sum(e.sphere == n + 1 for e in d.ends)
    # Deliberately carry the same heteroatom down both paths to the late fork.
    for s in ("O", "N", "S"):
        d = verify(Chem.MolFromSmiles(f"C1(CCC{s}CCC(C)(C)C)=C(C)CC{s}CCC1"))
        assert d.ends[0].sphere == d.ring_size + 1

    controls = 0
    for n in (8, 10):
        for mask in ("00", "10", "01", "11"):
            for rev in (False, True):
                for together in (False, True):
                    desired = "Z" if together == (mask in ("00", "11")) else "E"
                    built = cycloalkene(n - 1, n, rev, together, n, mask)
                    parsed = Chem.MolFromSmiles(
                        directional_smiles(n, mask, rev, together)
                    )
                    for m in (built, parsed, Chem.AddHs(parsed)):
                        order = list(range(m.GetNumAtoms()))
                        rng.shuffle(order)
                        for view in (m, Chem.RenumberAtoms(m, order)):
                            assert verify(view).descriptor == desired
                            controls += 1
                    g = Chem.Mol(built)
                    b = g.GetBondWithIdx(0)
                    k = list(b.GetStereoAtoms())
                    e = read(g).ends[0]
                    k[0] = e.pendant_neighbor
                    b.SetStereoAtoms(*k)
                    b.SetStereo(ST.STEREOTRANS if together else ST.STEREOCIS)
                    assert read(g).descriptor == desired
    for near, expected in (([-1, 0, 1, 1], -1), ([-1, 0, 1], 1)):
        m, _ = molecule(3, near, [])
        assert (verify(m).ends[0].senior == 2) == (expected == 1)
        for cap in (None, "C", "CC", "CO", "F", "N", "O", "S", "Cl", "Br", "I"):
            result = actual_cap(m, 3, cap)
            if cap == "C":
                assert result[0] == expected
            if expected == -1 and cap not in (None, "C"):
                assert result[0] == 1
            if expected == 1 and cap is None:
                assert result == (-1, 4)
    for bad in (
        "CC=C",
        "C1=CCC1.C",
        "c1ccccc1",
        "C1=CC=CC1",
        "C1=C2CCC1CC2",
        "C1=NCCC1",
        "C1=C[NH2+]CCC1",
        "O=S1(=O)CC=CC1",
    ):
        try:
            read(Chem.MolFromSmiles(bad))
        except ValueError:
            continue
        raise AssertionError(bad)
    assert read(Chem.MolFromSmiles("C1=CCCCCCC1")).descriptor is None
    # PubChem atom and directional records use the archived isomeric SMILES.
    saved = (
        ROOT
        / "validation/ring-chronology/random-rings/cyclic-alkene-configuration/pubchem-140927347.json"
    )

    (section,) = [
        x
        for x in json.loads(saved.read_text())["Record"]["Section"]
        if x["TOCHeading"] == "SMILES"
    ]
    smi = section["Information"][0]["Value"]["StringWithMarkup"][0]["String"]
    got = verify(Chem.MolFromSmiles(smi))
    assert got.descriptor == "Z" and sorted(e.sphere for e in got.ends) == [1, 8]
    explicit = Chem.AddHs(Chem.MolFromSmiles(smi))
    base = read(explicit)
    for atom in explicit.GetAtoms():
        atom.SetIsotope(2 if atom.GetAtomicNum() == 1 else 13)
        assert read(explicit) == base
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "carbon endpoint comparisons",
        carbon,
        "heteroatom endpoint comparisons",
        hetero,
        "heteroatom random at r+1",
        late,
        "plus three matched O/N/S late controls;",
        controls,
        "stereo presentations;",
        "two cap discriminants, input-domain checks and octyl CID passed",
    )


if __name__ == "__main__":
    main()
