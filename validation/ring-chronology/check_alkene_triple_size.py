"""Audit conformer-specific ring-size energies and topological classifications."""

import gzip
import re

import numpy as np
from rdkit import Chem
from rdkit.Chem import rdDetermineBonds

from check_alkene_ring_linking import check_wbo
from check_alkene_triple_link import DATA, graph_checks

# Signs are determined independently of whether the generating seed was linked.
SIGNS = {
    "linked-32": 1,
    "control-32": 0,
    "linked-40": -1,
    "control-40": 0,
    "linked-48": -1,
    "control-48": 0,
    "linked-40-seed4": -1,
    "linked-40-seed5": 1,
    "linked-40-seed7": -1,
    "control-40-seed4": 0,
    "control-40-seed5": 0,
}


def read_case(name, sign):
    base = DATA / name
    mol = Chem.SDMolSupplier(str(base.with_suffix(".sdf")), removeHs=False)[0]
    xyz = Chem.MolFromXYZFile(str(base.with_suffix(".xyz")))
    assert [a.GetAtomicNum() for a in mol.GetAtoms()] == [
        a.GetAtomicNum() for a in xyz.GetAtoms()
    ]
    assert (
        np.max(
            abs(mol.GetConformer().GetPositions() - xyz.GetConformer().GetPositions())
        )
        < 5.01e-5
    )
    mol.RemoveAllConformers()
    mol.AddConformer(xyz.GetConformer())
    rdDetermineBonds.DetermineConnectivity(xyz)

    def bonds(m):
        return {
            tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx())))
            for b in m.GetBonds()
        }

    assert bonds(mol) == bonds(xyz)
    orders = {
        tuple(sorted((int(i) - 1, int(j) - 1))): float(w)
        for i, j, w in (
            line.split() for line in base.with_suffix(".wbo").read_text().splitlines()
        )
    }
    check_wbo(mol, orders)
    graph_checks(name, mol, sign)
    log = gzip.decompress(base.with_suffix(".opt.log.gz").read_bytes()).decode()
    assert (
        "GEOMETRY OPTIMIZATION CONVERGED" in log and "normal termination of xtb" in log
    )
    row = base.with_suffix(".xyz").read_text().splitlines()[1].split()
    energy, gradient = float(row[1]), float(row[3])
    assert 0 < gradient < 0.0008
    assert (
        abs(float(re.findall(r"\| TOTAL ENERGY\s+(-?[\d.]+) Eh", log)[-1]) - energy)
        < 2e-7
    )
    return energy, (Chem.MolToInchi(mol), Chem.MolToSmiles(Chem.RemoveHs(mol)))


if __name__ == "__main__":
    cases = {tag: read_case(tag, s) for tag, s in SIGNS.items()}
    e = {tag: v[0] for tag, v in cases.items()}
    for n in (32, 40, 48):
        assert len({v[1] for k, v in cases.items() if int(k.split("-")[1]) == n}) == 1
    for n, expected in ((32, 49.91), (40, -13.11), (48, -37.64)):
        d = (e[f"linked-{n}"] - e[f"control-{n}"]) * 627.509474
        assert abs(d - expected) < 0.015, (n, d)
        print(n, round(d, 2))
    lowest = {
        s: min(e[k] for k in e if SIGNS[k] == s and "-40" in k) for s in (-1, 0, 1)
    }
    assert all(
        abs((lowest[s] - lowest[0]) * 627.509474 - expected) < 0.01
        for s, expected in ((-1, -15.14), (1, 4.02))
    )
    print(
        "Selected C120 conformers relative to best sampled unlink (kcal/mol)",
        {s: round((v - lowest[0]) * 627.509474, 2) for s, v in lowest.items()},
    )
