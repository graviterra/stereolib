"""Check mixed C/N ring returns and the oxygen/nitrogen mass scales on fresh carbon roots.

--queries writes physical source and exported reporter comparisons for IsotopeStageOracle.
The separate adversarial origin cases relabel one pair of occurrence rows. Those edited
spans test the general transfer argument and are not presented as chemical structures.
"""
import argparse
from collections import defaultdict
from contextlib import nullcontext
from itertools import product
from pathlib import Path
import sys
from unittest.mock import patch

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import alkene_isotope_order_reporter as reporter
from alkene_rule1a_reporter import _expanded, _hand, _origin_probe, _probe, from_smiles
from check_crossed_origin_isotopes import query


CAGE = "C1N2CC12"
HAND = {-1: "S", 0: None, 1: "R"}


def specimen(left, right):
    mol = from_smiles(f"[C](Br)([H])({left}){right}")
    ports = tuple(n.GetIdx() for n in mol.GetAtomWithIdx(0).GetNeighbors())[2:]
    return mol, ports


def native_hand(mol, atom=0):
    focus = mol.GetAtomWithIdx(atom)
    if focus.HasProp("_CIPCode"):
        focus.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[atom])
    return focus.GetProp("_CIPCode") if focus.HasProp("_CIPCode") else None


def mass_pairs(oracle):
    # Genuine O on OH or C=O, genuine tricoordinate tertiary N, and nitrile N.
    # Duplicate O/N on a multiple bond must retain natural composition.
    oxygen = (16, 0, 17, 18)
    nitrogen = (14, 0, 15)
    series = (
        ("hydroxy", oxygen, lambda m: f"[{m}OH]" if m else "O"),
        ("carbonyl", oxygen, lambda m: f"C=[{m}O]" if m else "C=O"),
        ("tertiary", nitrogen, lambda m: f"[{m}N](C)C" if m else "N(C)C"),
        ("nitrile", nitrogen, lambda m: f"C#[{m}N]" if m else "C#N"),
        ("cage-O", oxygen, lambda m: CAGE + (f"[{m}OH]" if m else "O")),
        ("cage-N", nitrogen, lambda m: CAGE + (f"[{m}NH2]" if m else "N")),
    )
    count = 0
    for name, order, ligand in series:
        for (i, a), (j, b) in product(enumerate(order), repeat=2):
            mol, ports = specimen(ligand(a), ligand(b))
            sign = (i > j) - (i < j)
            mol.GetAtomWithIdx(0).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
            built = reporter.build_carriers(mol, 0, ports)
            assert built.clockwise() == native_hand(mol) == HAND[sign], (name, a, b)
            assert built.no_mixed_child_row == (not name.startswith("cage") or not (a or b))
            # Track the frame atom across an independent reporter SMILES readback.
            copy = Chem.Mol(built.molecule)
            copy.GetAtomWithIdx(0).SetAtomMapNum(1)
            readback = from_smiles(Chem.MolToSmiles(copy))
            centre = next(x for x in readback.GetAtoms() if x.GetAtomMapNum() == 1)
            centre.SetAtomMapNum(0)
            assert native_hand(readback, centre.GetIdx()) == HAND[sign]
            if oracle:
                query(oracle, f"{name}-{a}-{b}-source", mol, 0, *ports, 0, sign)
                query(oracle, f"{name}-{a}-{b}-reporter", built.molecule, 0, 3, 4, 0, sign)
            count += 1
    return count


def mixed_rows(base, duplicates):
    """Find the pair of corresponding double returns and verify their physical spans."""
    parents = {b.GetEndAtomIdx(): b.GetBeginAtomIdx() for b in base.GetBonds()}
    groups = defaultdict(dict)
    for idx, (depth, span) in duplicates.items():
        if span:
            groups[parents[idx]][base.GetAtomWithIdx(idx).GetAtomicNum()] = idx
    by_port = {}
    for parent, group in groups.items():
        if set(group) != {14, 15}:
            continue
        c, n = group[14], group[15]
        assert (duplicates[c], duplicates[n]) == ((5, 4), (5, 3))
        outward = {a.GetIdx() for a in base.GetAtomWithIdx(parent).GetNeighbors()
                   if a.GetIdx() != parents[parent]}
        remaining, = outward - {c, n}
        assert base.GetAtomWithIdx(remaining).GetAtomicNum() == 32 and remaining not in duplicates
        while parents[parent]:
            parent = parents[parent]
        assert parent not in by_port
        by_port[parent] = (n, c)
    assert set(by_port) == {3, 4}
    return by_port


def crossed_origins():
    mol, ports = specimen(CAGE + "O", CAGE + "O")
    expanded = _expanded(mol)
    marks, real = {}, {}
    base, full = _probe(expanded, 0, ports, 128, 100_000, marks, real)
    assert full
    groups = mixed_rows(base, marks)
    # A row lists N, then C. X=(3,5) vs Y=(4,3) favours Y, even though
    # pooling the two marks without element blocks would select X.
    labels = ((3, 5), (4, 3), (4, 5), (3, 4))
    for lhs, rhs in product(labels, repeat=2):
        expected = HAND[(lhs > rhs) - (lhs < rhs)]
        changed = dict(marks)
        for port, ranks in zip((3, 4), (lhs, rhs)):
            for idx, rank in zip(groups[port], ranks):
                changed[idx] = (5, rank)
        immediate = _origin_probe(base, changed, 5, 100_000)
        assert _hand(immediate) == expected, (lhs, rhs, "isotope-graft")

        # Inject only the adversarial origin annotations into the genuine complete
        # occurrence tree. Exercise the production delayed constitutional encoder.
        def probe(_mol, _focus, _ports, _depth, _budget, duplicates, genuine):
            duplicates.update(changed)
            genuine.update(real)
            return base, True

        with patch.object(reporter, "_probe", probe):
            delayed = reporter.build_carriers(mol, 0, ports)
        assert delayed.clockwise() == expected, (lhs, rhs, "delayed-graft")
    return len(labels) ** 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queries", type=Path, help="write IsotopeStageOracle input")
    args = parser.parse_args()
    with args.queries.open("w") if args.queries else nullcontext() as handle:
        physical = mass_pairs(handle)
    print(f"{physical} molecular mass pairs and {crossed_origins()} mixed C/N origin-row pairs passed")
