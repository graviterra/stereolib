"""Validate ring Rule 1a keys against independent CIP and ring-reflection controls."""

import sys
from collections import Counter
from itertools import zip_longest
from pathlib import Path
from random import Random

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from unicyclic_constitutional_priority import ligand_keys


def reflection(mol, root, left, right):
    """Distinguish the focus and its directions by temporary unique isotope colours."""

    def coloured(i, j):
        m = Chem.Mol(mol)
        Chem.RemoveStereochemistry(m)
        for v, isotope in ((root, 12), (i, 13), (j, 14)):
            m.GetAtomWithIdx(v).SetIsotope(isotope)
        return Chem.MolToSmiles(m)

    return coloured(left, right) == coloured(right, left)


def checked(smiles):
    m = Chem.MolFromSmiles(smiles)
    root = 1
    keys = ligand_keys(m, root)
    (ring,) = m.GetRingInfo().AtomRings()
    left, right = (v for v in keys if v in ring)
    a, b = keys[left], keys[right]
    assert (a == b) == reflection(m, root, left, right)
    if a == b:
        return None, (a, b)
    expanded = Chem.AddHs(m)
    focus = expanded.GetAtomWithIdx(root)
    ordered = [keys[n.GetIdx()] for n in focus.GetNeighbors()]
    assert len(set(ordered)) == 4
    inversions = sum(x < y for j, x in enumerate(ordered) for y in ordered[j + 1 :])
    cw = focus.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW
    predicted = "R" if cw ^ (inversions % 2) else "S"
    rdCIPLabeler.AssignCIPLabels(m)
    assert predicted == m.GetAtomWithIdx(root).GetProp("_CIPCode"), smiles
    return predicted, (a, b)


def no_duplicate_slots(m, root, atom, parent):
    """Deliberately broken comparator to expose the closure boundary."""
    z = m.GetAtomWithIdx(atom).GetAtomicNum()
    if atom == root:
        return ((z,),)
    children = sorted(
        (
            no_duplicate_slots(m, root, a.GetIdx(), atom)
            for a in m.GetAtomWithIdx(atom).GetNeighbors()
            if a.GetIdx() != parent
        ),
        reverse=True,
    )
    return ((z,),) + tuple(
        tuple(i for block in d for i in block)
        for d in zip_longest(*children, fillvalue=())
    )


def main():
    # At the first pair of adjacent ring positions 2-fluoroethyl outranks ethyl,
    # but removing one *different* ring fluorine reverses the full priorities.
    for smiles, result in (
        ("F[C@H]1C(CCF)CCC(F)C1CC", "S"),
        ("F[C@H]1C(CCF)CCCC1CC", "R"),
    ):
        assert checked(smiles)[0] == result
    label, (l, r) = checked("F[C@H]1C(C(C(C)C)C)CCCC1C(CC)CC")
    assert label == "R" and l > r and list(map(Counter, l)) == list(map(Counter, r))

    closure = "F[C@H]1C(C(CC)CC)C(C(C(C)C)C)1"
    label, (l, r) = checked(closure)
    assert label == "S" and l < r
    m = Chem.AddHs(Chem.MolFromSmiles(closure))
    (ring,) = m.GetRingInfo().AtomRings()
    i, j = [
        n.GetIdx() for n in m.GetAtomWithIdx(1).GetNeighbors() if n.GetIdx() in ring
    ]
    assert no_duplicate_slots(m, 1, i, 1) > no_duplicate_slots(m, 1, j, 1)
    rev = list(reversed(range(m.GetNumAtoms())))
    old = ligand_keys(m, 1)
    assert ligand_keys(Chem.RenumberAtoms(m, rev), rev.index(1)) == {
        rev.index(k): v for k, v in old.items()
    }

    # Domain rejection is part of the public interface.
    for sm, root in (
        ("C1CCO1", 0),
        ("C1=CCC1", 0),
        ("[13CH2]1CC1", 0),
        ("[CH]1CC1", 0),
        ("CC1CC1", 0),
        ("C12CCC1CC2", 0),
        ("C1CC1.C", 0),
    ):
        try:
            ligand_keys(Chem.MolFromSmiles(sm), root)
        except ValueError:
            pass
        else:
            raise AssertionError((sm, root))

    rng = Random(356)
    units = [
        "C",
        "C(C)",
        "C(CC)",
        "C(F)",
        "C(Cl)",
        "C(C(C)C)",
        "C(C(C(C)C)C)",
        "C(C(CC)CC)",
    ]
    result = Counter()
    for _ in range(3000):
        n = rng.randint(3, 13)
        s = "F[C@H]1" + "".join(rng.choices(units, k=n - 2)) + rng.choice(units) + "1"
        result[checked(s)[0]] += 1
    assert result == {"R": 1515, "S": 1407, None: 78}
    print(
        "3,000 seeded inputs: 2,922 strict RDKit CIP matches and 78 constitutional reflection ties. "
        "Both pendant counterexamples and the ring-closure reversal passed."
    )


if __name__ == "__main__":
    main()
