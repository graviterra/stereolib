"""Two matched polyether ligands with an inlet substitution that reverses alkene priority.

With a fresh carbon root, neutral oxygen may close a ring but cannot be the
atom duplicated by a ring closure. Its two neighbors were used on the simple
path through it. A localized C=O can still produce an unmarked oxygen copy.
"""

import argparse
import csv
import sys
from collections import Counter
from contextlib import ExitStack
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_isotope_order_reporter import build
from alkene_rule1a_reporter import compare
from polycyclic_alkene_priority import _compare, read


def module(bridge_word, cage):
    """Three equal bridges, or three stems leading to separate matched rings."""
    assert bridge_word == bridge_word[::-1]
    if cage:
        return f"C12{bridge_word}C({bridge_word}1){bridge_word}2"
    pendant = f"{bridge_word}C1{bridge_word}1"
    return f"C({pendant})({pendant}){pendant}"


def specimen(k, oxygen_inlet, slash):
    # Both bridge interiors have length k-1, two isolated ethers and identical
    # elemental composition. One touches each junction through O, the other C.
    outer = "O" + "C" * (k - 3) + "O"
    inner = "CO" + "C" * (k - 5) + "OC"
    inlets = ("O", "C") if oxygen_inlet == "outer" else ("C", "O")

    def arm(a):
        outer_slot = inlets[0] + module(outer, cage=a)
        inner_slot = inlets[1] + module(inner, cage=not a)
        return f"C({outer_slot}){inner_slot}"

    smiles = f"C/C=C({slash}{arm(True)}){arm(False)}"
    mol = Chem.MolFromSmiles(smiles)
    focus, a = 2, 3
    (b,) = [x.GetIdx() for x in mol.GetAtomWithIdx(focus).GetNeighbors()
            if x.GetIdx() not in (1, a)]
    # Cap the two isolated arms with the same H before comparing formulae.
    assert rdMolDescriptors.CalcMolFormula(Chem.MolFromSmiles(arm(True))) == (
        rdMolDescriptors.CalcMolFormula(Chem.MolFromSmiles(arm(False))))
    return smiles, mol, focus, (a, b)


def arm_tree(mol, path, returns, copies):
    """Independently unfold a physical ray, discarding marks from its structural key."""
    here, parent = path[-1], path[-2]
    atom = mol.GetAtomWithIdx(here)
    kids = []
    for bond in atom.GetBonds():
        neighbor = bond.GetOtherAtom(atom)
        idx, z = neighbor.GetIdx(), neighbor.GetAtomicNum()
        if idx != parent:
            if idx in path:
                returns[len(path), atom.GetAtomicNum(), z, len(path) - path.index(idx)] += 1
                kids.append((z, ()))
            else:
                kids.append(arm_tree(mol, (*path, idx), returns, copies))
        for _ in range(int(bond.GetBondTypeAsDouble()) - 1):
            copies[z] += 1
            kids.append((z, ()))
    return atom.GetAtomicNum(), tuple(sorted(kids))


def verify(k, oxygen_inlet, slash):
    smiles, mol, focus, ports = specimen(k, oxygen_inlet, slash)
    m = Chem.AddHs(mol)
    keys = []
    sphere = 2 * k + 3
    for port in ports:
        returns, copies = Counter(), Counter()
        keys.append(arm_tree(m, (focus, port), returns, copies))
        assert not copies
        outer, inner = (2 * k, k) if port == ports[0] else (k, 2 * k)
        assert returns == {(sphere, 8, 6, outer): 6, (sphere, 6, 6, inner): 6}
    assert keys[0] == keys[1]  # complete Rule 1a tie, including all explicit H
    first = oxygen_inlet == "outer"
    winner = ports[0 if first else 1]
    descriptor = "E" if (slash == "/") == first else "Z"
    run = read(mol, bond_index=1)
    site = next(e for e in run.ends if e.atom == focus)
    assert (site.rule, site.senior, site.sphere, run.descriptor) == (
        "Centres-1b", winner, sphere, descriptor)
    axis = mol.GetBondWithIdx(1)
    if axis.HasProp("_CIPCode"):
        axis.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    assert axis.GetProp("_CIPCode") == descriptor
    return (k, oxygen_inlet, slash, "A" if first else "B", sphere, descriptor,
            rdMolDescriptors.CalcMolFormula(mol), smiles), m, focus, ports


def carbonyl_control():
    # In this cyclic ester the exocyclic carbonyl gives an O bond duplicate,
    # whereas the only positive marks terminate on the entry carbon.
    m = Chem.AddHs(Chem.MolFromSmiles("CC1COC(=O)C1"))
    returns, copies = Counter(), Counter()
    arm_tree(m, (0, 1), returns, copies)
    assert copies[8] > 0 and copies[6] > 0
    assert returns and {target for _, _, target, _ in returns} == {6}


def local_read(m, paths, *, suppress_origins=False):
    """Compare two outward occurrences while retaining their full paths from the root."""
    labels, marks, edges, heights, masses = [], [], [], [], []

    def visit(path):
        here = path[-1]
        atom = m.GetAtomWithIdx(here)
        repeated = here in path[:-1]
        children = () if repeated else tuple(
            visit((*path, n.GetIdx())) for n in atom.GetNeighbors() if n.GetIdx() != path[-2])
        index = len(labels)
        labels.append(atom.GetAtomicNum())
        marks.append(len(path) - 1 - path.index(here) if repeated and not suppress_origins else 0)
        edges.append(children)
        heights.append(1 + max((heights[i] for i in children), default=-1))
        # These controls use only natural atoms, 13C and 18O; each element has one enriched rank.
        assert atom.GetIsotope() in (0, 13, 18)
        masses.append(int(not repeated and atom.GetIsotope() != 0))
        return index

    tops = tuple(visit(path) for path in paths)
    return _compare(labels, marks, edges, tops, max(heights), masses)


def spiro_control():
    # Oxirane shares a carbon with 1,3-dioxane. At the spiro atom the
    # older-ring and oxirane oxygen rays have identical O–C–(C) trees.
    m = Chem.AddHs(Chem.MolFromSmiles("CC1COC2(C[18O]2)OC1"))
    prefix = (0, 1, 2, 3, 4)
    rays = tuple((*prefix, atom) for atom in (7, 6))
    trees = []
    for ray, span in zip(rays, (6, 3), strict=True):
        returns, copies = Counter(), Counter()
        trees.append(arm_tree(m, ray, returns, copies))
        assert returns == {(7, 6, 6, span): 1} and not copies
    assert trees[0] == trees[1]
    assert local_read(m, rays) == ("Centres-1b", 1, 3)
    assert local_read(m, rays, suppress_origins=True) == ("Centres-2", -1, 1)


def exported_hand(smiles):
    mol = Chem.MolFromSmiles(smiles)
    for atom in mol.GetAtoms():
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    assert mol.GetNumBonds() + 1 == mol.GetNumAtoms()
    rdCIPLabeler.AssignCIPLabels(mol)
    (hand,) = [a.GetProp("_CIPCode") for a in mol.GetAtoms() if a.HasProp("_CIPCode")]
    return hand


def reporter_replay(record, mol, focus, ports, writer):
    k, inlet, drawing, senior, sphere, descriptor, _, _ = record
    winner = ports[0 if senior == "A" else 1]
    junior = ports[1 if senior == "A" else 0]
    # The closer isotope contrast favors the losing arm if origins are suppressed.
    (oxygen,) = [a for a in mol.GetAtomWithIdx(junior).GetNeighbors() if a.GetAtomicNum() == 8]
    oxygen.SetIsotope(18)
    paths = tuple((focus, p) for p in ports)
    assert local_read(mol, paths, suppress_origins=True) == (
        "Centres-2", -1 if winner == ports[0] else 1, 2)
    origin = compare(mol, 1, focus, origins=True)
    mass = build(mol, 1, focus)
    order = "R" if mass.ports[0] == winner else "S"
    assert (origin.status, origin.senior, origin.sphere, origin.clockwise) == (
        "strict_centres_1b", winner, sphere, order)
    assert mass.clockwise() == order
    mass_smiles = Chem.MolToSmiles(mass.molecule)
    assert exported_hand(origin.reporter_smiles) == exported_hand(mass_smiles) == order
    source = Chem.RemoveHs(mol)
    if source.GetBondWithIdx(1).HasProp("_CIPCode"):
        source.GetBondWithIdx(1).ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(source)
    assert source.GetBondWithIdx(1).GetProp("_CIPCode") == descriptor
    if writer:
        writer.writerow((k, inlet, drawing, oxygen.GetIdx(), descriptor, sphere, order,
                         Chem.MolToSmiles(source), origin.reporter_smiles, mass_smiles))


def write_query(out, name, m, focus, ports, sign, before=None):
    atoms = ",".join(f"{a.GetAtomicNum()}:{a.GetIsotope()}" for a in m.GetAtoms())
    bonds = ",".join(f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:{int(b.GetBondTypeAsDouble())}"
                     for b in m.GetBonds())
    a, b = ports
    prior = sign if before is None else before
    queries = f"{focus}:{a}:{b}:{prior}:{sign};{focus}:{b}:{a}:{-prior}:{-sign}"
    print(name, atoms, bonds, queries, sep="\t", file=out)


def mixed_spiro_reporters(writer, queries, masked):
    # One arm labels the oxetane O, the other the tetrahydrofuran O. Both
    # keep the same isotope inventory, including any label on oxetane CH2.
    for carbon13 in (False, True):
        carbon = "[13CH2]" if carbon13 else "C"
        new_ring = f"C1C2([18O]{carbon}C2)OCC1"
        old_ring = f"C1C2(O{carbon}C2)[18O]CC1"
        for first_wins in (False, True):
            a, b = (old_ring, new_ring) if first_wins else (new_ring, old_ring)
            smiles = f"C/C=C(/{a}){b}"
            m = Chem.MolFromSmiles(smiles)
            explicit = Chem.AddHs(m)
            ports = tuple(n.GetIdx() for n in m.GetAtomWithIdx(2).GetNeighbors() if n.GetIdx() != 1)
            paths = tuple((2, p) for p in ports)
            sign = 1 if first_wins else -1
            descriptor = "E" if first_wins else "Z"
            blind_sign = -sign if carbon13 else sign
            assert compare(m, 1, 2, origins=True).status == "through_centres_1b_tie"
            assert local_read(explicit, paths) == ("Centres-2", sign, 3)
            assert local_read(explicit, paths, suppress_origins=True) == ("Centres-2", blind_sign, 4)
            answer = read(m, bond_index=1)
            end = next(e for e in answer.ends if e.atom == 2)
            assert (end.senior, end.rule, end.sphere, answer.descriptor) == (
                ports[0 if first_wins else 1], "Centres-2", 3, descriptor)
            rdCIPLabeler.AssignCIPLabels(m)
            assert m.GetBondWithIdx(1).GetProp("_CIPCode") == descriptor
            reporter = build(m, 1, 2)
            compact = build(m, 1, 2, compact=True)
            assert compact.grafted_duplicates == reporter.duplicates > 0
            assert compact.clockwise() == reporter.clockwise()
            hand = "R" if first_wins else "S"
            assert reporter.clockwise() == hand
            encoded = Chem.MolToSmiles(reporter.molecule)
            assert exported_hand(encoded) == hand
            if writer:
                writer.writerow((smiles, rdMolDescriptors.CalcMolFormula(m, separateIsotopes=True),
                                 carbon13, "A" if first_wins else "B", 3, descriptor,
                                 "A" if blind_sign > 0 else "B", 4, hand, encoded))
            name = f"mixed-spiro-{carbon13}-{first_wins}"
            if queries:
                write_query(queries, name, explicit, 2, ports, sign, before=0)
            if masked:
                write_query(masked, name, explicit, 2, ports, sign, before=blind_sign)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path)
    parser.add_argument("--queries", type=Path, help="queries for IsotopeStageOracle.java")
    parser.add_argument("--reporters", type=Path, help="export both reporter SMILES on 18O derivatives")
    parser.add_argument("--spiro-table", type=Path, help="export the mixed-ring isotope reversal and controls")
    parser.add_argument("--masked-queries", type=Path, help="input for CactusIsotopeOriginOracle.java")
    args = parser.parse_args()
    carbonyl_control()
    spiro_control()
    with ExitStack() as stack:
        writer = None
        if args.table:
            out = stack.enter_context(args.table.open("w", newline=""))
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("bridge_bonds", "oxygen_inlet", "drawing", "senior_arm",
                             "sphere", "descriptor", "formula", "source_SMILES"))
        queries = stack.enter_context(args.queries.open("w")) if args.queries else None
        reporter_writer = None
        if args.reporters:
            out = stack.enter_context(args.reporters.open("w", newline=""))
            reporter_writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            reporter_writer.writerow(("bridge_bonds", "oxygen_inlet", "drawing", "18O_base_input_index",
                                      "descriptor", "sphere", "reporter_hand", "source_18O_SMILES",
                                      "origin_reporter_SMILES", "isotope_reporter_SMILES"))
        spiro_writer = None
        if args.spiro_table:
            out = stack.enter_context(args.spiro_table.open("w", newline=""))
            spiro_writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            spiro_writer.writerow(("source_SMILES", "formula", "common_13C", "senior", "sphere",
                                   "descriptor", "origin_suppressed_senior", "origin_suppressed_sphere",
                                   "reporter_hand", "isotope_reporter_SMILES"))
        masked = stack.enter_context(args.masked_queries.open("w")) if args.masked_queries else None
        mixed_spiro_reporters(spiro_writer, queries, masked)
        count = 0
        for k in (6, 7, 8):
            for inlet in ("inner", "outer"):
                for slash in ("/", "\\"):
                    record, m, focus, ports = verify(k, inlet, slash)
                    if writer:
                        writer.writerow(record)
                    if queries:
                        write_query(queries, f"k{k}-{inlet}-{count}", m, focus, ports,
                                    1 if record[3] == "A" else -1)
                    reporter_replay(record, m, focus, ports, reporter_writer)
                    if queries:
                        write_query(queries, f"k{k}-{inlet}-{count}-18O", m, focus, ports,
                                    1 if record[3] == "A" else -1)
                    count += 1
    print(f"RDKit {rdBase.rdkitVersion}: {count} polyether alkenes and their 18O derivatives, both exported reporters, cyclic ester and spiro controls passed.")


if __name__ == "__main__":
    main()
