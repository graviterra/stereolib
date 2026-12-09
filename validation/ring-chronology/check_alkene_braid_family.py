"""Replay the constructive crossing and CIP claims on finite polygonal examples."""
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

from alkene_braid_family import carbon_walk, molecule
from alkene_ring_linking import crossing_sum, read


def main():
    count = 0
    for cap in (0, 1, 2, 4, 6):
        ids = {code: set() for code in (None, "E", "Z")}
        for turn in range(-cap, cap+1):
            p, q = (carbon_walk(cap, turn, s) for s in (-1, 1))
            assert len(p) == len(q) == 12*cap+10
            segs = [*zip(p, p[1:]+p[:1]), *zip(q, q[1:]+q[:1]), (p[0], q[0])]
            assert max(sum((a-b)**2 for a, b in zip(v, w)) for v, w in segs) == 169
            assert all(y % 5 == z % 5 == 0 for _, y, z in p+q)
            assert crossing_sum(p, q, (0, 0)) == 2*turn
            for code in ids:
                mol = molecule(cap, turn, code)
                assert read(mol).signed_link == turn
                rdCIPLabeler.AssignCIPLabels(mol)
                axis = mol.GetBondBetweenAtoms(0, len(p))
                assert (axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None) == code
                ids[code].add((Chem.MolToSmiles(mol), Chem.MolToInchi(mol)))
                count += 1
        assert all(len(group) == 1 for group in ids.values())
        assert len(set.union(*ids.values())) == 3
    print(f"{count} polygonal models checked, including signed linking -6 through +6 at fixed E and fixed Z")


if __name__ == "__main__":
    main()
