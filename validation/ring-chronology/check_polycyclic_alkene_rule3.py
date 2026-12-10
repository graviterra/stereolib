"""Compare mono-H alkene reporters at fresh tetrahedral and double-bond foci."""

import json
import subprocess
import sys
from itertools import product
from pathlib import Path

from check_ring_geometry_word_inverse import TILES, molecule, reading
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read, read_tetrahedral

SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
CIS, TRANS = Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS
CW, CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def model(words, closed, exocyclic, geometry):
    graph = Chem.RWMol()
    focus = graph.AddAtom(Chem.Atom(6))
    starts, ends, reporters = [], [], []
    for word in words:
        last = focus
        for position, bit in enumerate(word):
            segment = [graph.AddAtom(Chem.Atom(6)) for _ in range(4)]
            lead, near, far, trail = segment
            graph.AddBond(last, lead, SINGLE)
            graph.AddBond(lead, near, SINGLE)
            graph.AddBond(near, far, DOUBLE)
            graph.AddBond(far, trail, SINGLE)
            reporters.append((lead, near, far, trail, bit))
            if position == 0:
                starts.append(lead)
            last = trail
        ends.append(last)
    if closed:
        graph.AddBond(*ends, SINGLE)
    head = graph.AddAtom(Chem.Atom(6)) if exocyclic else focus
    if exocyclic:
        graph.AddBond(focus, head, DOUBLE)
    fluorine = graph.AddAtom(Chem.Atom(9))
    chlorine = graph.AddAtom(Chem.Atom(17))
    graph.AddBond(head, fluorine, SINGLE)
    graph.AddBond(head, chlorine, SINGLE)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    for lead, near, far, trail, bit in reporters:
        bond = mol.GetBondBetweenAtoms(near, far)
        if bit is not None:
            bond.SetStereoAtoms(lead, trail)
            bond.SetStereo(CIS if bit else TRANS)
    axis = None
    if exocyclic:
        bond = mol.GetBondBetweenAtoms(focus, head)
        if geometry is not None:
            bond.SetStereoAtoms(starts[0], chlorine)
            bond.SetStereo(CIS if geometry else TRANS)
        axis = bond.GetIdx()
    elif geometry is not None:
        mol.GetAtomWithIdx(focus).SetChiralTag(CW if geometry else CCW)
    return mol, starts, (fluorine, chlorine), axis


def oracle(mol, axis, focus):
    copy = Chem.Mol(mol)
    rdCIPLabeler.AssignCIPLabels(copy)
    unit = copy.GetAtomWithIdx(focus) if axis is None else copy.GetBondWithIdx(axis)
    return unit.GetProp("_CIPCode") if unit.HasProp("_CIPCode") else None


def check(words, closed, exocyclic, geometry, reverse=False, reader=True):
    mol, starts, (fluorine, chlorine), axis = model(words, closed, exocyclic, geometry)
    focus = 0
    if reverse:
        count = mol.GetNumAtoms()
        mol = Chem.RenumberAtoms(mol, list(reversed(range(count))))
        focus = count - 1
        starts = [count - 1 - i for i in starts]
        fluorine, chlorine = count - 1 - fluorine, count - 1 - chlorine
    mismatch = next((i for i, (a, b) in enumerate(zip(*words, strict=True)) if a != b), None)
    def descriptor_for(winner):
        if winner is None or geometry is None:
            return None
        same = geometry == (winner == 0)
        return ("Z" if same else "E") if exocyclic else ("S" if same else "R")

    # RDKit compares assigned reporters against zero for absent annotations.
    winner = None
    if mismatch is not None:
        def value(bit):
            return -1 if bit is None else bit
        winner = int(value(words[1][mismatch]) > value(words[0][mismatch]))
    reference = descriptor_for(winner)
    assigned = oracle(mol, axis, focus)
    assert assigned == reference, ("RDKit", words, closed, exocyclic, geometry, reference, assigned)
    if not reader:
        return
    # The reader requires a known observation at every sphere through the decision.
    if mismatch is not None and any(None in word[:mismatch + 1] for word in words):
        winner = None
    descriptor = descriptor_for(winner)
    expected = (words, closed, exocyclic, geometry, descriptor)
    if exocyclic:
        result = read(mol, bond_index=axis)
        end, far = result.ends
        rank = (None, None, None) if winner is None else (starts[winner], "Centres-3", 2 + 4*mismatch)
        assert (end.senior, end.rule, end.sphere) == rank, (expected, rank, end)
        assert (far.senior, far.rule, far.sphere) == (chlorine, "1a", 1)
    else:
        result = read_tetrahedral(mol, focus)
        priority = None if winner is None else (chlorine, fluorine, starts[winner], starts[1-winner])
        assert result.priority == priority, (expected, priority, result)
    assert result.descriptor == descriptor, (expected, result)


def check_imine_and_cli():
    smiles = r"F[C@](Cl)(C/C=C/CC=NC)C/C=C\CC=NC"
    mol = Chem.MolFromSmiles(smiles)
    assert oracle(mol, None, 1) in ("R", "S")
    blocked = read_tetrahedral(mol, 1)
    assert (blocked.priority, blocked.descriptor) == (None, None)
    mol.GetAtomWithIdx(3).SetIsotope(13)
    resolved = read_tetrahedral(mol, 1)
    assert resolved.descriptor == oracle(mol, None, 1) in ("R", "S")

    script = Path(__file__).resolve().parents[2] / "tools" / "polycyclic_alkene_priority.py"
    for smiles, flag, focus in (
        (r"F[C@](Cl)(C/C=C/C)C/C=C\C", "--atom", 1),
        (r"F/C(Cl)=C(/C/C=C/C)C/C=C\C", "--bond", 2),
    ):
        mol = Chem.MolFromSmiles(smiles)
        expected = oracle(mol, focus if flag == "--bond" else None, focus)
        result = subprocess.run(
            [sys.executable, str(script), smiles, flag, str(focus)],
            check=True, text=True, capture_output=True,
        )
        data = json.loads(result.stdout)
        assert expected is not None and data["descriptor"] == expected, (smiles, data, expected)
        if flag == "--bond":
            assert any((e["rule"], e["sphere"]) == ("Centres-3", 2) for e in data["ends"])


def check_large_ring():
    word = TILES[0] * 10 + TILES[1] * 10
    for gap, first_pair in ((0, 1), (80, 3)):
        assert reading(word, gap) == (first_pair, -1)
        mol = molecule(word, gap, clockwise=True)
        focus = 3 * gap
        assert read_tetrahedral(mol, focus).descriptor == "R"
        # Supply the remote double bonds as well as the focus to the labeler.
        axes = [b.GetIdx() for b in mol.GetBonds() if b.GetBondType() == DOUBLE]
        rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[focus], bondsToLabel=axes)
        assert mol.GetAtomWithIdx(focus).GetProp("_CIPCode") == "R"


def main():
    cases = 0
    for length in (1, 2, 3):
        words = list(product((0, 1), repeat=length))
        for pair in product(words, repeat=2):
            for exocyclic, geometry, reverse in product((False, True), repeat=3):
                check(pair, True, exocyclic, geometry, reverse)
                cases += 1
    for pair in (((0, 1), (1, 0)), ((1, 0), (1, 1)), ((1,), (1,)), ((None,), (None,))):
        for exocyclic, geometry, reverse in product((False, True), repeat=3):
            check(pair, False, exocyclic, geometry, reverse)
            cases += 1
    for closed, exocyclic, reverse in product((False, True), repeat=3):
        check(((1,), (0,)), closed, exocyclic, None, reverse)
        cases += 1
    for pair in (
        ((None,), (0,)), ((0,), (None,)), ((None,), (1,)), ((1,), (None,)),
        ((None, 0), (None, 1)), ((1, None), (0, None)), ((0, None), (1, 1)),
    ):
        for closed, exocyclic, geometry, reverse in product((False, True), repeat=4):
            check(pair, closed, exocyclic, geometry, reverse)
            cases += 1
    check_imine_and_cli()
    check_large_ring()
    print(f"{cases} tetrahedral and alkene cases and two 480-carbon ring probes passed")


if __name__ == "__main__":
    main()
