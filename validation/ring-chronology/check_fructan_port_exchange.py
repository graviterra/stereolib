"""Compare fructan ligands through the same reducing-end anomeric oxygen on a Br/H carbon.

The tagged comparison carbon has neighbor order Br,H,A,B. An R reading selects ligand A
and S selects B. The 31-residue twin cases use exact rooted-graph exchange. Only compact
isotope cases require fully unfolded three-stage reporter molecules.
"""
import argparse
import csv
from contextlib import ExitStack
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

from check_oxygen_glycan_reporters import fructan, residue_sites
from check_crossed_origin_isotopes import query
from alkene_rule1a_reporter import compare_carriers, from_smiles
from alkene_isotope_order_reporter import build_carriers
from cactus_port_equivalence import cactus_exchange


def c1_oxygen(mol, c2):
    c1, = (a for a in mol.GetAtomWithIdx(c2).GetNeighbors()
           if a.GetAtomicNum() == 6 and not a.IsInRing())
    oxygen, = (a for a in c1.GetNeighbors() if a.GetAtomicNum() == 8)
    return oxygen.GetIdx()


def ligand(n, shape, label):
    if shape == "linear":
        links = [(i, i - 1, 6) for i in range(1, n)]
    else:
        assert shape == "binary"
        links = [(i, (i - 1) // 2, 1 if i % 2 else 6) for i in range(1, n)]
    mol = fructan(n, links)
    anomers = [row[0] for row in residue_sites(mol)]
    (c2, entry), = ((c, a.GetIdx()) for c in anomers
                    for a in mol.GetAtomWithIdx(c).GetNeighbors()
                    if a.GetAtomicNum() == 8 and a.GetDegree() == 1)
    site, mass = label
    marked = None
    if site == "entry":
        marked = entry
    elif site == "distal-O1":
        assert n == 2
        distal, = set(anomers) - {c2}
        marked = c1_oxygen(mol, distal)
    else:
        assert site == "none" and not mass
    if marked is not None:
        mol.GetAtomWithIdx(marked).SetIsotope(mass)
    return mol, entry, c1_oxygen(mol, c2), marked


def frame(n, shapes, labels):
    rw = Chem.RWMol()
    for z in (6, 35, 1):
        rw.AddAtom(Chem.Atom(z))
    for atom in (1, 2):
        rw.AddBond(0, atom, Chem.BondType.SINGLE)
    ports, oxygen1, marked = [], [], []
    for shape, label in zip(shapes, labels):
        glycan, entry, o1, site = ligand(n, shape, label)
        start = rw.GetNumAtoms()
        rw.InsertMol(glycan)
        ports.append(start + entry)
        oxygen1.append(start + o1)
        marked.append(None if site is None else start + site)
        rw.AddBond(0, ports[-1], Chem.BondType.SINGLE)
    mol = rw.GetMol()
    Chem.SanitizeMol(mol)
    mol.GetAtomWithIdx(0).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    return mol, tuple(ports), oxygen1, marked


def intact_hand(mol, idx):
    focus = mol.GetAtomWithIdx(idx)
    if focus.HasProp("_CIPCode"):
        focus.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[idx], maxRecursiveIterations=1_250_000)
    return focus.GetProp("_CIPCode") if focus.HasProp("_CIPCode") else None


def reporter_readback(mol):
    tagged = Chem.Mol(mol)
    tagged.GetAtomWithIdx(0).SetAtomMapNum(1)
    readback = from_smiles(Chem.MolToSmiles(tagged))
    root, = (a for a in readback.GetAtoms() if a.GetAtomMapNum() == 1)
    root.SetAtomMapNum(0)
    return intact_hand(readback, root.GetIdx())


def run(out, oracle):
    writer = csv.writer(out)
    writer.writerow(("residues_per_arm", "arm_A", "arm_B", "label_A", "label_B", "frame_formula",
                     "frame_atoms_with_H", "bare_exchange", "decision", "sphere", "senior",
                     "intact_hand", "acyclic_reporter_hand", "reporter_atoms", "compact_atoms"))
    natural = ("none", 0)
    entry18, entry16, distal18 = ("entry", 18), ("entry", 16), ("distal-O1", 18)
    cases = [
        (31, "linear", "linear", natural, natural),
        (31, "binary", "binary", natural, natural),
        (31, "linear", "binary", natural, natural),
        (31, "binary", "linear", natural, natural),
        (3, "linear", "binary", natural, natural),
        (3, "binary", "linear", natural, natural),
        (3, "linear", "binary", entry18, natural),
        (2, "linear", "linear", natural, natural),
        (2, "linear", "linear", entry18, natural),
        (2, "linear", "linear", entry16, natural),
        (2, "linear", "linear", distal18, natural),
        (2, "linear", "linear", natural, distal18),
    ]
    for n, left, right, a, b in cases:
        mol, ports, oxygen1, marked = frame(n, (left, right), (a, b))
        expanded = Chem.AddHs(mol)
        exchange = cactus_exchange(mol, 0, ports)
        assert exchange is (left == right)
        sphere = ""
        sign = before = 0
        native = hand = None
        size = compact_size = ""
        if left != right:
            # The first four spheres tie. From the reducing-end C2 through C1
            # to O1, the binary arm continues to carbon; the linear arm to H.
            next_z = []
            for port, o1 in zip(ports, oxygen1):
                path = Chem.GetShortestPath(expanded, 0, o1)
                assert path[1] == port and len(path) == 5
                child, = (x for x in expanded.GetAtomWithIdx(o1).GetNeighbors()
                          if x.GetIdx() != path[-2])
                next_z.append(child.GetAtomicNum())
            assert next_z == [6 if shape == "binary" else 1 for shape in (left, right)]
            sign = before = 1 if left == "binary" else -1
            result = compare_carriers(mol, 0, ports, max_depth=5)
            assert (result.status, result.sphere, result.senior) == (
                "strict", 5, ports[0 if sign > 0 else 1])
            stage, sphere, hand = "Rule 1a", 5, result.clockwise
            probe = from_smiles(result.reporter_smiles)
            rdCIPLabeler.AssignCIPLabels(probe)
            assert [x.GetProp("_CIPCode") for x in probe.GetAtoms() if x.HasProp("_CIPCode")] == [hand]
            size = probe.GetNumAtoms()
        elif a != b:
            # The two constitutions and all ring origins match. No genuine
            # occurrence of the unique labelled O precedes its shortest path.
            mass = max(a[1], b[1])
            sign = (1 if a[1] else -1) * (1 if mass == 18 else -1)
            site, = (idx for idx in marked if idx is not None)
            sphere = len(Chem.GetShortestPath(mol, 0, site)) - 1
            assert sphere == (9 if "distal-O1" in (a[0], b[0]) else 1)
            stage = "Rule 2"
        else:
            stage = "identical arms"
        if n == 2:
            full = build_carriers(mol, 0, ports)
            hand = full.clockwise()
            assert reporter_readback(full.molecule) == hand
            size = full.molecule.GetNumAtoms()
            compact = build_carriers(mol, 0, ports, compact=True)
            compact_size = compact.molecule.GetNumAtoms()
            assert compact.grafted_duplicates == 0 < compact.duplicates
            assert compact_size < size and reporter_readback(compact.molecule) == hand
        expected = {-1: "S", 0: None, 1: "R"}[sign]
        measured = bool(sign) or n == 2
        if measured:
            native = intact_hand(mol, 0)
            assert native == hand == expected
            if oracle:
                query(oracle, f"{n}-{left}-{right}-{a}-{b}", mol, 0, *ports, before, sign)
        writer.writerow((n, left, right, f"{a[0]}-{a[1]}", f"{b[0]}-{b[1]}",
                         rdMolDescriptors.CalcMolFormula(mol, separateIsotopes=True),
                         expanded.GetNumAtoms(), exchange, stage, sphere,
                         {0: "tie", 1: "A", -1: "B"}[sign],
                         (native or "tie") if measured else "not run",
                         (hand or "tie") if measured else "not run", size, compact_size))
    return len(cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="results CSV (default stdout)")
    parser.add_argument("--queries", type=Path, help="optional stock Centres input TSV")
    args = parser.parse_args()
    with ExitStack() as stack:
        out = stack.enter_context(args.output.open("w", newline="")) if args.output else sys.stdout
        oracle = stack.enter_context(args.queries.open("w")) if args.queries else None
        count = run(out, oracle)
    print(f"{count} fructan port comparisons passed.", file=sys.stderr)
