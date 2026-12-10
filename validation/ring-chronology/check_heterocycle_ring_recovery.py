"""Compare the heterocycle forward and inverse with independent RDKit molecular labels."""

import sys
from collections import defaultdict
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from heterocycle_ring_recovery import (
    assign_ring_descriptors,
    assignments,
    read_ring_frame,
    recover,
)


def check(smiles):
    mol = Chem.MolFromSmiles(smiles, sanitize=False)
    Chem.SanitizeMol(mol)
    ring, sites, hands = read_ring_frame(mol)
    active = [i for i, hand in enumerate(hands) if hand is not None]
    fibres = defaultdict(set)
    rules = set()
    for bits in product((False, True), repeat=len(active)):
        m = Chem.Mol(mol)
        h = hands.copy()
        for i, bit in zip(active, bits):
            if h[i] != bit:
                m.GetAtomWithIdx(ring[i]).InvertChirality()
            h[i] = bit
        for atom in m.GetAtoms():
            if atom.HasProp("_CIPCode"):
                atom.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(m)
        expected = tuple(
            m.GetAtomWithIdx(j).GetPropsAsDict().get("_CIPCode") for j in ring
        )
        rows = assignments(sites, h)
        assert tuple(r.descriptor for r in rows) == expected, (
            smiles,
            bits,
            rows,
            expected,
        )
        reverse = list(reversed(range(m.GetNumAtoms())))
        renamed = assign_ring_descriptors(Chem.RenumberAtoms(m, reverse))
        assert tuple(renamed[len(reverse) - 1 - j] for j in ring) == expected
        rules.update(r.rule for r in rows)
        # Canonical isomeric SMILES supplies the independent symmetry quotient.
        Chem.AssignStereochemistry(m, cleanIt=True, force=True)
        fibres[expected].add(Chem.MolToSmiles(m))
    for obs, names in fibres.items():
        assert len(recover(sites, obs).configurations) == len(names), (
            smiles,
            obs,
            names,
        )
    return len(fibres), rules


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    glucose = "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O"
    m = Chem.MolFromSmiles(glucose)
    for expected, flip in (
        ("SRSSR", None),
        ("SSSSR", 4),
    ):  # alpha-D-glucose, alpha-D-mannose
        if flip is not None:
            m.GetAtomWithIdx(flip).InvertChirality()
        codes = assign_ring_descriptors(m)
        assert "".join(codes[i] for i in (5, 4, 3, 2, 1)) == expected
    assert check(glucose)[0] == 32
    assert check("CO[C@H]1O[C@H](CO)[C@@H](O)[C@H](O)[C@H]1O")[0] == 32
    rules = set()
    for skeleton in (
        "O1[C@H](F)[C@H](O)[C@H](F)1",
        "S1[C@H](F)[C@H](O)[C@H](F)1",
        "[C@H]1(O)O[C@H](F)[C@H](O)[C@H](F)O1",
    ):
        _, r = check(skeleton)
        rules.update(r)
    assert {"1a", "4b", "5", "tie"} <= rules, rules
    for smiles in (
        "[13CH2]1CCO1",
        "OC1COC(C)C1",
        "F[C@H](Cl)C1COC1",
        "O=C1COC1",
        "O1CC1.C",
    ):
        try:
            read_ring_frame(Chem.MolFromSmiles(smiles))
        except ValueError:
            pass
        else:
            raise AssertionError(f"Unsupported structure admitted: {smiles}")
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "all glucose-family hands, methyl glycosides and symmetric O/S rings agree",
        sorted(rules),
    )
