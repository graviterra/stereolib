"""Compare odd-site chirality and lowercase counts with independent molecular graphs."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

from check_halocycloalkane_priority import molecule
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from heterocycle_ring_recovery import read_ring_frame
from ring_chirality_inventory import inventory


def labels(m, ring):
    for a in m.GetAtoms():
        a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return tuple(m.GetAtomWithIdx(i).GetPropsAsDict().get("_CIPCode") for i in ring)


def key(m):
    fresh = Chem.Mol(m)
    Chem.AssignStereochemistry(fresh, cleanIt=True, force=True)
    return Chem.MolToSmiles(fresh, isomericSmiles=True)


def exhaustive(m):
    ring, sites, hands = read_ring_frame(m)
    active = [j for j, v in enumerate(hands) if v is not None]
    theory = inventory(sites)
    classes = {}
    for bs in product((False, True), repeat=len(active)):
        one, mirror = Chem.Mol(m), Chem.Mol(m)
        for j, b in zip(active, bs, strict=True):
            (one if hands[j] != b else mirror).GetAtomWithIdx(ring[j]).InvertChirality()
        first, second = key(one), key(mirror)
        achiral = first == second
        word = labels(one, ring)
        lower = sum(d in ("r", "s") for d in word)
        assert not lower or achiral
        if len(active) % 2:
            assert bool(lower) == achiral, (sites, bs, word, first, second)
        assert classes.setdefault(first, (lower, achiral)) == (lower, achiral)
    assert len(classes) == theory.configurations
    assert sum(flag for _, flag in classes.values()) == theory.achiral
    if len(active) % 2:
        assert Counter(k for k, yes in classes.values() if yes) == dict(
            theory.lowercase_spectrum
        )
    return theory


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for locants, expected in (
        ((0, 1, 2), (4, 2)),
        ((0, 2, 4), (2, 2)),
        ((0, 1, 3), (8, 0)),
    ):
        z = [6 if i in locants else 1 for i in range(6)]
        ans = exhaustive(molecule(z, [False if v == 6 else None for v in z]))
        assert (ans.configurations, ans.achiral) == expected
        print("C9H18 methyl locants", tuple(i + 1 for i in locants), ans)
    for size in range(3, 11):
        ans = exhaustive(molecule([17] * size, [False] * size))
        if size == 9:
            assert ans.lowercase_spectrum == ((1, 14), (3, 1), (9, 1))
            print("C9H9Cl9", ans)
    for smiles in (
        "O1[C@H](F)[C@H](O)[C@H](F)1",
        "S1[C@H](F)[C@H](O)[C@H](F)1",
        "O1[C@H](C(C)(C)C)[C@](F)(Cl)[C@H](C(C)(C)C)1",
        "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O",
    ):
        ans = exhaustive(Chem.MolFromSmiles(smiles))
        print(smiles, ans)
    print("RDKit", rdBase.rdkitVersion, "molecular mirror comparisons passed.")


if __name__ == "__main__":
    main()
