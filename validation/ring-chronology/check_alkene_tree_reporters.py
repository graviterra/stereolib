"""Realize bounded Rule 1a ligand trees of ordinary hydrocarbons as acyclic tetrahedral reporters.

The input uses explicit H and localized integral bonds. The target comparison starts at
two singly bonded exterior carriers of one alkene carbon, with that carbon already visited.
No isotope or subsequent sequence rule is encoded. RDKit supplies only the final R/S read.
"""
import argparse
import csv
from io import StringIO
from collections import Counter
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_alkene_pairing_search import census
from alkene_isotope_reference import isotope_reference
from alkene_pairing_action import analyze_pairing, verify_action
from alkene_rule1a_reporter import compare, from_smiles, ReporterLimit

ENCODING = {0: 6, 1: 14, 6: 32}
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def reporter(mol, focus, ports, depth):
    """Insert root bonds in the order Br, H, port A, port B."""
    if depth < 1:
        raise ValueError("Expected a positive sphere number")
    if any(a.GetTotalNumHs() for a in mol.GetAtoms()):
        raise ValueError("Expand all molecular H before encoding")
    rw = Chem.RWMol()
    root = rw.AddAtom(Chem.Atom(6))

    def attach(parent, element):
        idx = rw.AddAtom(Chem.Atom(element))
        rw.AddBond(parent, idx, Chem.BondType.SINGLE)
        return idx

    def branch(parent, element, path, remaining):
        node = attach(parent, ENCODING[element])
        if remaining == 1:
            return
        children = []
        if path is not None:
            current = mol.GetAtomWithIdx(path[-1])
            for bond in current.GetBonds():
                nxt = bond.GetOtherAtom(current)
                idx = nxt.GetIdx()
                z = nxt.GetAtomicNum()
                if idx != path[-2]:
                    children.append((z, None if idx in path else (*path, idx)))
                order = bond.GetBondTypeAsDouble()
                if order not in (1, 2, 3):
                    raise ValueError("Expected a localized integral bond")
                children.extend([(z, None)] * (int(order) - 1))
        if len(children) > 3:
            raise ValueError("Daughter count exceeds three")
        children.extend([(0, None)] * (3 - len(children)))
        for child, next_path in children:
            branch(node, child, next_path, remaining - 1)

    attach(root, 35)
    attach(root, 1)
    for port in ports:
        branch(root, mol.GetAtomWithIdx(port).GetAtomicNum(), (focus, port), depth)
    result = rw.GetMol()
    Chem.SanitizeMol(result)
    return result


def read_hand(mol, tag):
    focus = mol.GetAtomWithIdx(0)
    if focus.HasProp("_CIPCode"):
        focus.ClearProp("_CIPCode")
    focus.SetChiralTag(tag)
    rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[0])
    return focus.GetProp("_CIPCode") if focus.HasProp("_CIPCode") else "-"


def test_pair(mol, end):
    # For CW and [Br,H,A,B] the rank sequence [1,4,2,3] is even iff A wins.
    for depth in range(1, end.sphere + 1):
        probe = reporter(mol, end.atom, end.ligands, depth)
        hands = (read_hand(probe, CW), read_hand(probe, CCW))
        if depth < end.sphere:
            assert hands == ("-", "-"), (end, depth, hands)
        else:
            expected = ("R", "S") if end.senior == end.ligands[0] else ("S", "R")
            assert hands == expected, (end, depth, hands)
    return hands[0]


def isotope_witness(mol, ref, end, actions):
    a, b = end.ligands
    swap = next((act for act in actions if act.status == "witness" and
                 not act.swap_ends and act.image[a] == b and act.image[b] == a), None)
    assert swap is not None and verify_action(mol, 0, swap), end
    # A bijection of the unmarked molecular graph lifts to the occurrence tree
    # and preserves every duplicate origin. Rules 1a and 1b therefore tie.
    marked = {s.atom for s in ref.substitutions}
    assert len(marked.intersection((a, b))) == 1
    tracer, other = (a, b) if a in marked else (b, a)
    atoms = ref.derivative.GetAtoms()
    assert atoms[tracer].GetAtomicNum() == atoms[other].GetAtomicNum()
    assert atoms[tracer].GetMass() > atoms[other].GetMass()
    assert end.rule == "Centres-2" and end.sphere == 1 and end.senior == tracer
    return ",".join(map(str, swap.image))


def controls():
    marked = compare(from_smiles("[H]C([H])=CC=C"), 2, 3)
    assert (marked.status, marked.senior, marked.sphere) == ("strict", 4, 1)
    try:
        compare(from_smiles("C=C(C<-C)C"), 0, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("A coordinate bond is outside the domain")
    # The first arm has two extending branches at the earlier sphere. The
    # second has one longer chain; walking that chain first would reverse it.
    branched = compare(from_smiles("C=C(C(CCC)CC)C(CCCC)C"), 0, 1)
    assert (branched.senior, branched.sphere) == (2, 3)
    for smiles, focus, senior, sphere in (("CCCCCCCCC1=CCCCCCC1", 8, 15, 8),
                                         ("CC(C)CC1=CC1", 4, 3, 4)):
        mol = Chem.MolFromSmiles(smiles)
        axis, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        idx = axis.GetIdx()
        result = compare(mol, idx, focus)
        assert (result.status, result.senior, result.sphere) == ("strict", senior, sphere)
        assert compare(mol, idx, focus, max_depth=sphere - 1).status == "depth_limit"
        try:
            compare(mol, idx, focus, max_atoms=4)
        except ReporterLimit:
            pass
        else:
            raise AssertionError("Reporter atom limit was ignored")
        parsed = Chem.MolFromSmiles(result.reporter_smiles)
        rdCIPLabeler.AssignCIPLabels(parsed)
        assert [a.GetProp("_CIPCode") for a in parsed.GetAtoms()
                if a.HasProp("_CIPCode")] == [result.clockwise]
        print(smiles, "sphere", sphere, "senior", senior, "reporter", result.reporter_smiles)


def main(output, census_path):
    if output.exists() and output.samefile(census_path):
        raise ValueError("Export must differ from the input census")
    with census_path.open(newline="") as stream:
        baseline = list(csv.DictReader(stream, delimiter="\t"))
    assert len(baseline) == 452
    drawings = iter(baseline)
    counts = Counter()
    differences = 0
    with StringIO(newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("skeleton", "end", "carrier_a", "carrier_b", "rule",
                         "sphere", "CW_reporter", "senior", "unmarked_exchange",
                         "mapped_derivative", "reporter_SMILES"))

        def visit(mol):
            nonlocal differences
            smi = Chem.MolToSmiles(Chem.RemoveHs(mol))
            # Mark locations as in the saved census. For Rule 1a only elements matter.
            ref = isotope_reference(mol, 0)
            mapped = Chem.Mol(ref.derivative)
            for atom in mapped.GetAtoms():
                atom.SetAtomMapNum(atom.GetIdx() + 1)
            mapped_smiles = Chem.MolToSmiles(mapped)
            actions = (analyze_pairing(mol, 0).actions if any(
                end.rule != "1a" for end in ref.reading.ends) else ())
            winners = []
            ports = []
            for end in ref.reading.ends:
                sparse = compare(ref.derivative, 0, end.atom)
                ports.append(sparse.ports)
                assert sparse.ports == end.ligands
                hand = test_pair(mol, end) if end.rule == "1a" else ""
                image = "" if hand else isotope_witness(mol, ref, end, actions)
                if hand:
                    assert (sparse.status, sparse.sphere, sparse.senior, sparse.clockwise) == (
                        "strict", end.sphere, end.senior, hand)
                    winners.append(sparse.senior)
                else:
                    assert sparse.status == "rule_1a_tie"
                    winners.append(end.senior)  # Verified by isotope_witness above.
                counts[end.rule, end.sphere] += 1
                writer.writerow((smi, end.atom, *end.ligands, end.rule,
                                 end.sphere, hand, end.senior, image, mapped_smiles,
                                 sparse.reporter_smiles or ""))

            a, b = next((i, j) for i in ports[0] for j in ports[1] if i != j)
            for same in (True, False):
                row = next(drawings)
                assert row["skeleton"] == smi and row["references_cis"] == str(same)
                letter = "Z" if same ^ (winners[0] != a) ^ (winners[1] != b) else "E"
                assert letter == row["reader"]
                differences += letter != row["RDKit"]

        census(visit)
        serialized = stream.getvalue()
    assert sum(counts.values()) == 452 and next(drawings, None) is None and differences == 26
    controls()
    output.write_text(serialized)
    print("Endpoint comparisons by rule and sphere", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", required=True, type=Path)
    parser.add_argument("--census", required=True, type=Path)
    args = parser.parse_args()
    main(args.export, args.census)
