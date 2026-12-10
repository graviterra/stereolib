"""Independent molecular controls for the matched pendant comparison at ring carbon."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereogenic_side_chain_priority import assign_side_chain_focus


def molecule(left, right, ring="C(F)C1", tag="@"):
    mol = Chem.MolFromSmiles(f"[C{tag}]1({left})({right}){ring}")
    assert mol is not None
    return mol


def compare(mol, order):
    renumbered = Chem.RenumberAtoms(mol, order)
    root = order.index(0)
    # Clear any legacy labels produced by the SMILES reader. Only the
    # independent modern CIP implementation supplies the reference letter.
    for atom in renumbered.GetAtoms():
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    result = assign_side_chain_focus(renumbered, root)
    rdCIPLabeler.AssignCIPLabels(renumbered)
    atom = renumbered.GetAtomWithIdx(root)
    expected = atom.GetProp("_CIPCode") if atom.HasProp("_CIPCode") else None
    assert result.descriptor == expected, (Chem.MolToSmiles(mol), result, expected)
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run this verification with Python assertions enabled")
    rng = Random(41017)
    counts = Counter()
    witnesses = {}
    for template, depths in (
        ("[C{}H](F)Cl", (1,)),
        ("[C{}H](F)[C{}H](Cl)C", (1, 2)),
        ("CC[C{}H](F)C[C{}H](Cl)Br", (3, 5)),
        ("[C{}](C)(F)C[C{}H](Cl)C[C{}H](Br)I", (1, 3, 5)),
    ):
        hands = tuple(product(("@", "@@"), repeat=len(depths)))
        for left, right, focus in product(hands, hands, ("@", "@@")):
            mol = molecule(template.format(*left), template.format(*right), tag=focus)
            order = list(range(mol.GetNumAtoms()))
            result = compare(mol, order)
            rng.shuffle(order)
            shuffled = compare(mol, order)
            assert (shuffled.descriptor, shuffled.rule, shuffled.distance) == (
                result.descriptor, result.rule, result.distance
            )
            assert all(tuple(d for d, _ in chain) == depths for chain in result.chains)
            changed = tuple(x != y for x, y in zip(left, right, strict=True))
            if not any(changed):
                rule, distance = "tie", None
            elif all(changed):
                rule, distance = "5", depths[0]
            else:
                rule = "4b"
                distance = next(d for d, bit in zip(depths, changed) if bit != changed[0])
            assert (result.rule, result.distance) == (rule, distance)
            counts[rule] += 1
            if depths == (1, 2) and left == ("@", "@") and focus == "@":
                witnesses[right] = result.descriptor

    assert [witnesses[h] for h in (("@", "@"), ("@", "@@"), ("@@", "@@"))] == [None, "S", "s"]

    arm = "[C@H](F)Cl"
    for mol in (
        molecule(arm, "[C@H](F)Br"),  # constitutionally different
        molecule(arm, arm, ring="CC1"),  # ring directions tie
        molecule(arm, "C(F)Cl"),  # missing pendant configuration
        molecule(arm, "[C@@H](F)Cl", tag=""),  # missing resolved focus
        molecule("[C@H](F)C=C", "[C@@H](F)C=C"),  # unsaturated arms
    ):
        try:
            assign_side_chain_focus(mol, 0)
        except ValueError:
            continue
        raise AssertionError(f"outside-domain structure accepted: {Chem.MolToSmiles(mol)}")
    print(f"RDKit {rdBase.rdkitVersion}: {sum(counts.values())} molecules, each in two numberings; {dict(counts)}; 5 refusals")


if __name__ == "__main__":
    main()
