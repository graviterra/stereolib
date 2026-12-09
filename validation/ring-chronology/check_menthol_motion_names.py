"""Classify explicitly hydrogenated Cartesian conformers of the eight ordinary menthol stereoisomers."""

from pathlib import Path
import sys
import gzip
import json
from rdkit import Chem
from rdkit.Chem import AllChem, rdCIPLabeler
from rdkit.Chem.EnumerateStereoisomers import EnumerateStereoisomers

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from short_ring_motion_name import name

DATA = (
    Path(__file__).resolve().parents[2]
    / "docs/papers/data/menthol-motion/menthol.sdf.gz"
)


def generate():
    structures = sorted(
        Chem.MolToSmiles(m)
        for m in EnumerateStereoisomers(Chem.MolFromSmiles("CC(C)C1CCC(C)CC1O"))
    )
    assert len(structures) == 8
    with gzip.GzipFile(str(DATA), "wb", mtime=0) as f:
        for i, s in enumerate(structures):
            m = Chem.AddHs(Chem.MolFromSmiles(s))
            par = AllChem.ETKDGv3()
            par.randomSeed = 3292 + i
            par.numThreads = 1
            ids = list(AllChem.EmbedMultipleConfs(m, numConfs=4, params=par))
            assert len(ids) == 4
            for j in ids:
                assert AllChem.MMFFOptimizeMolecule(m, confId=j, maxIters=1000) == 0
                m.SetProp("_Name", s)
                f.write((Chem.MolToMolBlock(m, confId=j) + "$$$$\n").encode())


def replay():
    stereo = {}
    with gzip.open(DATA, "rb") as f:
        for m in Chem.ForwardSDMolSupplier(f, removeHs=False):
            smiles = m.GetProp("_Name")
            ref = Chem.MolFromSmiles(smiles)
            Chem.RemoveStereochemistry(m)
            Chem.AssignStereochemistryFrom3D(m)
            rdCIPLabeler.AssignCIPLabels(m)
            assert Chem.MolToSmiles(Chem.RemoveHs(m)) == Chem.MolToSmiles(ref)
            hubs = [a.GetIdx() for a in m.GetAtoms() if a.HasProp("_CIPCode")]
            assert len(hubs) == 3 and m.GetNumAtoms() == 31
            # No R/S tags or input SMILES enter the motion name. It measures
            # the four-ligand parities from the rounded Cartesian coordinates.
            r = dict(
                vertex=[a.GetSymbol() for a in m.GetAtoms()],
                bonds=[
                    (b.GetBeginAtomIdx(), b.GetEndAtomIdx(), "single")
                    for b in m.GetBonds()
                ],
                xyz=[
                    list(map(lambda x: round(x * 10000), p))
                    for p in m.GetConformer().GetPositions()
                ],
                tetrahedral_centers=hubs,
            )
            k = name(r)
            assert k["ambient_knot"] == "unknot"
            stereo.setdefault(smiles, []).append(json.dumps(k))
    assert len(stereo) == 8 and all(
        len(rows) == 4 and len(set(rows)) == 1 for rows in stereo.values()
    )
    assert len({r[0] for r in stereo.values()}) == 8
    print(
        "32 independently embedded and relaxed conformers, eight distinct unknotted motion names. No CIP labels were supplied to the classifier."
    )


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--generate",
        action="store_true",
        help="regenerate the supplemental SDF before replay",
    )
    if p.parse_args().generate:
        generate()
    replay()
