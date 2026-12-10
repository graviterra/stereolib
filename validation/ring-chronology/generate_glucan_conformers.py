"""Optionally regenerate one deposited explicit-H conformation in a new directory."""

import argparse
import json
from pathlib import Path

from check_glucopyranose_tree_cip import molecule
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/glucan-ring-motion"


def generate(stem, alternate, out):
    links = [(i, 4) for i in range(6 if stem == "reference-7" else 11)]
    if stem == "branched-12":
        links = links[:7] + [(3, 6), (8, 4), (9, 4), (10, 4)]
    mol, ids = molecule(links)
    if stem == "reference-7":
        ref = json.loads((DATA / "pubchem-9919918.json").read_text())
        assert (
            Chem.MolToInchiKey(mol) == ref["PropertyTable"]["Properties"][0]["InChIKey"]
        )
    seed = 6977 if alternate else 2731
    mol = Chem.AddHs(mol)
    settings = AllChem.ETKDGv3()
    settings.randomSeed = seed
    settings.useRandomCoords = True
    settings.numThreads = 1
    settings.maxIterations = 70
    assert AllChem.EmbedMolecule(mol, settings) == 0
    code = AllChem.MMFFOptimizeMolecule(mol, maxIters=2000)
    if code != 0:
        raise RuntimeError(f"MMFF94 optimization failed to converge (status {code})")
    name = stem + ("-b" if alternate else "")
    out.mkdir(parents=True, exist_ok=True)
    with (out / (name + ".sdf")).open("x") as f:
        f.write(Chem.MolToMolBlock(mol) + "$$$$\n")
    meta = {
        "rdkit": rdBase.rdkitVersion,
        "mmff_status": code,
        "links": links,
        "residue_and_monomer_atom": sorted(ids, key=ids.get),
        "canonical_smiles": Chem.MolToSmiles(Chem.RemoveHs(mol)),
    }
    with (out / (name + ".json")).open("x") as f:
        f.write(json.dumps(meta, indent=1) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stem", choices=["reference-7", "linear-12", "branched-12"])
    p.add_argument("--alternate", action="store_true")
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    generate(a.stem, a.alternate, a.out)
