"""Compare sparse pendant donors on both sides of an exocyclic alkene ring."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read


def examine(left, right, size):
    # The two substituted ring carbons are the neighbours of the axis carbon.
    mol = Chem.MolFromSmiles("FC(Cl)=C1" + left + "C" * (size - 3) + right + "1")
    axis = mol.GetBondBetweenAtoms(1, 3)
    axis.SetStereoAtoms(2, 4)
    axis.SetStereo(Chem.BondStereo.STEREOCIS)
    result = read(mol, bond_index=axis.GetIdx())
    axis.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    code = axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
    return result, {"z": "seqCis", "e": "seqTrans"}.get(code, code)


def arm(ring_hand, pendant_hand, spacer):
    return f"[C{ring_hand}H]({spacer}[C{pendant_hand}H](F)Cl)"


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    outcomes = Counter()
    for size, length in product((7, 8), (0, 1, 3)):
        for a, b, c, d in product(("@", "@@"), repeat=4):
            left = arm(a, b, "C" * length)
            right = arm(c, d, "C" * length)
            result, expected = examine(left, right, size)
            end = result.ends[1]
            assert result.descriptor == expected, (left, right, size, result, expected)
            if end.rule == "4b":
                assert end.sphere == length + 2
            elif end.rule == "5":
                assert end.sphere == 1
            outcomes[end.rule] += 1
    assert outcomes == {"4b": 48, "5": 24, None: 24}, outcomes

    # In the six-membered ring with a three-carbon spacer, the first pendant
    # and the far occurrence of the other ring donor coincide in sphere five.
    result, expected = examine(arm("@", "@", "CCC"), arm("@", "@@", "CCC"), 6)
    assert result.descriptor == expected == "seqTrans", result
    assert (result.ends[1].rule, result.ends[1].sphere) == ("5", 1), result

    twins = "[C@H](C([C@H](F)Cl)[C@@H](F)Cl)"
    controls = (
        (twins, twins),
        ("[C@H](C(F)Cl)", arm("@", "@@", "")),
    )
    for left, right in controls:
        result, expected = examine(left, right, 6)
        end = result.ends[1]
        assert expected is not None and result.descriptor is None
        assert end.senior is None and end.rule is None
        assert end.retained_occurrences == 0
    print(
        f"96 non-antipodal controls {dict(outcomes)} plus 1 simultaneous case and 2 scope refusals"
    )


if __name__ == "__main__":
    main()
