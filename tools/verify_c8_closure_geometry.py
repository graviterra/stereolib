"""Verify a fixed-coordinate C8 ring closure against PubChem and optional live OPSIN."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

DATA = Path(__file__).resolve().parents[1] / "docs/papers/data/carbon-ring-closure"
OPSIN = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"
CIDS = (14974679, 59469669)


def determinant(x, y, z):
    return (
        x[0] * (y[1] * z[2] - y[2] * z[1])
        - x[1] * (y[0] * z[2] - y[2] * z[0])
        + x[2] * (y[0] * z[1] - y[1] * z[0])
    )


def volume(points):
    return determinant(
        *[tuple(a - b for a, b in zip(p, points[3], strict=True)) for p in points[:3]]
    )


def molecule(geometry, closed):
    names = list(geometry["atoms"])
    m = Chem.RWMol()
    for atom_name in names:
        m.AddAtom(Chem.Atom(1 if atom_name in ("HA", "HB") else 6))
    for x, y in geometry["single_bonds"] + (
        [geometry["closure_bond"]] if closed else []
    ):
        m.AddBond(names.index(x), names.index(y), Chem.BondType.SINGLE)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    c = Chem.Conformer(m.GetNumAtoms())
    c.Set3D(True)
    for i, name in enumerate(names):
        c.SetAtomPosition(i, geometry["atoms"][name])
    m.AddConformer(c)
    Chem.AssignStereochemistryFrom3D(m)
    for atom in m.GetAtoms():
        atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return names, m


def sorted_smiles(m):
    return Chem.MolToSmiles(Chem.RemoveHs(m))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--opsin-jar", type=Path)
    args = p.parse_args()
    g = json.loads((DATA / "c8-geometry.json").read_text())
    xyz = g["atoms"]
    inputs = (DATA / "c8-names.txt").read_text().splitlines()
    reads = (DATA / "c8-opsin.smi").read_text().splitlines()
    assert len(inputs) == len(reads) == 3
    if args.opsin_jar:
        assert hashlib.sha256(args.opsin_jar.read_bytes()).hexdigest() == OPSIN
        run = subprocess.run(
            ["java", "-Xmx128m", "-jar", str(args.opsin_jar), "-osmi"],
            input="\n".join(inputs) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        assert run.stdout.splitlines() == reads
    molecules = []
    for closed, (cid, word, formula, expected, which) in enumerate(
        zip(
            CIDS,
            ("open", "closed"),
            ("C8H18", "C8H16"),
            ("R", "S"),
            ((0,), (1, 2)),
            strict=True,
        )
    ):
        names, m = molecule(g, closed)
        molecules.append(m)
        (r,) = json.loads((DATA / f"c8-pubchem-{cid}.json").read_text())[
            "PropertyTable"
        ]["Properties"]
        assert r["CID"] == cid and r["IUPACName"] == inputs[which[-1]]
        assert r["MolecularFormula"] == rdMolDescriptors.CalcMolFormula(m) == formula
        assert sorted_smiles(m) == sorted_smiles(Chem.MolFromSmiles(r["SMILES"]))
        assert r["InChIKey"] == Chem.MolToInchiKey(m)
        assert all(
            sorted_smiles(m) == sorted_smiles(Chem.MolFromSmiles(reads[i]))
            for i in which
        )
        found = {
            names[a.GetIdx()]: a.GetProp("_CIPCode")
            for a in m.GetAtoms()
            if a.HasProp("_CIPCode")
        }
        assert found == {"A": expected, "B": expected}
        for site in ("A", "B"):
            frame = g["open_priority_order"][site]
            ranked = g[f"{word}_priority_order"][site]
            center = m.GetAtomWithIdx(names.index(site))
            assert (
                set(frame)
                == set(ranked)
                == {names[a.GetIdx()] for a in center.GetNeighbors()}
            )
            assert volume([xyz[n] for n in frame]) == -32
            assert volume([xyz[n] for n in ranked]) == (32 if closed else -32)
        print(f"{word}: {formula} {expected},{expected}; CID {cid}; {r['InChIKey']}")
    tree, ring = molecules
    assert (
        tree.GetConformer().GetPositions() == ring.GetConformer().GetPositions()
    ).all()

    def edges(m):
        return {
            frozenset((names[b.GetBeginAtomIdx()], names[b.GetEndAtomIdx()]))
            for b in m.GetBonds()
        }

    assert not edges(tree) - edges(ring)
    assert edges(ring) - edges(tree) == {frozenset(("UA", "UB"))}
    print(
        "All eight carbons and both stereocentre hydrogens retain their coordinates; each unchanged frame has determinant -32."
    )


if __name__ == "__main__":
    main()
