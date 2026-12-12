"""Differential replay for the bounded independent-end Rule 1a polyene reader."""

import json
import subprocess
import sys
from itertools import combinations
from pathlib import Path
from random import Random

from check_conjugated_alkene_orbit import molecule as unsaturated_c26
from rdkit import Chem, rdBase

TOOLS = Path(__file__).resolve().parents[2] / "tools"
sys.path.insert(0, str(TOOLS))
from monocyclic_polyene_priority import read
from polycyclic_alkene_priority import read as general


def molecule(n, doubles, arms=(), reverse=False, stereo=True):
    mol = Chem.RWMol()
    for _ in range(n):
        mol.AddAtom(Chem.Atom(6))
    for i in range(n):
        v = (i+1) % n
        u, v = (v, i) if reverse and i in doubles else (i, v)
        mol.AddBond(u, v, Chem.BondType.DOUBLE if i in doubles else Chem.BondType.SINGLE)
    for i, smi in arms:
        start = mol.GetNumAtoms()
        mol.InsertMol(Chem.MolFromSmiles(smi))
        mol.AddBond(i, start, Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    if stereo:
        for j, i in enumerate(doubles):
            b = mol.GetBondWithIdx(i)
            refs = ((i-1)%n, (i+2)%n)
            b.SetStereoAtoms(*(refs[::-1] if reverse else refs))
            b.SetStereo(Chem.BondStereo.STEREOTRANS if j%2 else Chem.BondStereo.STEREOCIS)
    return mol.GetMol()


def compare(mol):
    result = read(mol)
    for axis in result:
        oracle = general(mol, bond_index=axis.bond_index)
        assert oracle.descriptor == axis.descriptor
        for e, o in zip(axis.ends, oracle.ends, strict=True):
            assert o.atom == e.atom and o.rule == "1a" and o.senior == e.senior and o.sphere == e.sphere
            assert 1 <= e.sphere <= e.horizon
    return result


def indexed(axes, indices):
    return {indices[e.atom]: (indices[e.senior], e.sphere, e.horizon, axis.descriptor)
            for axis in axes for e in axis.ends}


def layouts():
    layouts = axes = 0
    for n in range(4, 10):
        for m in range(2, n//2+1):
            for doubles in combinations(range(n), m):
                if any((i+1) % n in doubles for i in doubles):
                    continue
                mol = molecule(n, doubles)
                if any(a.GetIsAromatic() for a in mol.GetAtoms()):
                    continue
                report = compare(mol)
                assert len(report) == m
                assert max(e.horizon for b in report for e in b.ends) <= n-2*m+3
                # Both endpoints compete with H on these unsubstituted rings.
                assert all(e.senior == e.ring_neighbor and e.sphere == 1 for a in report for e in a.ends)
                layouts += 1
                axes += m
    print(f"{layouts} accepted disjoint C=C layouts on 4–9 carbons; all {axes} axes "
          "agree with the general comparison.")


def decorated():
    rng = Random(713)
    motifs = ["C", "CC(O)C", "C(F)(Cl)Br", "CCC(C)(C)C", "OC", "C(C)(CF)CO",
              "B(C)C", "NC", "SC", "I", "[13CH3]", "[2H]"]
    checked = 0
    for i, arm in enumerate(motifs):
        n = 8 + i%3
        ds = (0, 3)
        arms = ((0, arm), (1, "CCC"), (3, "C(C)CO"), (4, motifs[(i+2)%len(motifs)]), (6, "CF"))
        mol = Chem.AddHs(molecule(n, ds, arms))
        ids = tuple(range(mol.GetNumAtoms()))
        baseline = indexed(compare(mol), ids)
        flipped = Chem.AddHs(molecule(n, ds, arms, reverse=True))
        assert indexed(compare(flipped), ids) == baseline
        order = list(ids)
        rng.shuffle(order)
        assert indexed(compare(Chem.RenumberAtoms(mol, order)), order) == baseline
        checked += len(ds)*3
    print(f"{checked} decorated axes including H/D, isotopes and heteroatoms: identical exterior "
          "atom, first sphere and physical descriptor after endpoint reversal and atom renumbering.")


def sharp_bounds():
    for n, m in ((6, 2), (8, 2), (13, 2), (21, 2), (9, 3), (14, 4), (17, 5)):
        # The backward path reaches the distal carbon and its duplicate at
        # depth h-1. Two methyls imitate their atomic numbers, not their children.
        h = n-2*m+3
        arm = "C"*(h-2) + "(C)C"
        mol = molecule(n, tuple(range(0, 2*m, 2)), ((0, arm),))
        e = compare(mol)[0].ends[0]
        assert (e.sphere, e.horizon) == (h, h)
    print("Seven conjugated polyenes with 2–5 double bonds attain the global bound r−2m+3.")


def boundaries():
    for smi in ("C1=CCCCCCC1", "C1=C=CCCCCC1", "C1=CC=CCC1C=C", "C1=CC=CCC1C2CC2",
                "C1=CC=CCO1", "C1=CC=CCC1[N+](C)(C)C", "C1=CC=CCC1S(=O)(=O)C", "c1ccccc1"):
        mol = Chem.MolFromSmiles(smi)
        assert mol is not None
        try:
            read(mol)
        except ValueError:
            continue
        raise AssertionError(smi)
    mol = unsaturated_c26()
    assert mol.GetNumAtoms() == 26
    try:
        read(mol)
    except ValueError as e:
        assert "single bonds elsewhere" in str(e)
    else:
        raise AssertionError("accepted unsaturated C26 pendants")
    missing = molecule(8, (0, 2), stereo=False)
    missing.GetBondWithIdx(0).SetStereo(Chem.BondStereo.STEREOANY)
    assert all(r.descriptor is None for r in compare(missing))
    args = [sys.executable, str(TOOLS / "monocyclic_polyene_priority.py"), "C1=CC=CCCCC1"]
    output = json.loads(subprocess.run(args, capture_output=True, check=True, text=True).stdout)
    assert [r["bond_index"] for r in output] == [0, 2] and all(r["descriptor"] is None for r in output)
    print("Unspecified geometry, unsupported C26, heterocyclic/exocyclic, cumulative, "
          "aromatic, charged, multicyclic and hypervalent controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    print(f"RDKit {rdBase.rdkitVersion}")
    layouts()
    decorated()
    sharp_bounds()
    boundaries()
