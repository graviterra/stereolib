"""Prepare and replay isotope-free Rule 4a alkene witnesses.

The twelve endocyclic records preserve the published coordinates byte for byte.
Four ring-cut monoene records are recapped and relaxed. Two independent acyclic
records start from configured SMILES. All three readers get plain 3D V2000.
"""
import argparse
import csv
from hashlib import sha256
from itertools import product
from pathlib import Path

from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import JAR_SHA256, check, read_labels
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_transfer import check_stock_comparisons, drawing, encode, labels
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem, rdMolDescriptors

PARENT_HASH = "b010a229f67b9d9fbf0ef946ea0ae1d17c2b0171de55094dc11bb7e0d8a97172"


def plain_block(mol, name):
    Chem.RemoveStereochemistry(mol)
    mol.SetProp("_Name", name)
    lines = Chem.MolToMolBlock(mol).splitlines()
    end = 4 + mol.GetNumAtoms()
    for i in range(4, end):
        lines[i] = lines[i][:39] + "  0" + lines[i][42:]
    for i in range(end, end + mol.GetNumBonds()):
        lines[i] = lines[i][:9] + "  0" + lines[i][12:]
    return "\n".join(lines) + "\n"


def ethynyl_arm(right):
    def donor_a(second):
        return f"[C@H](C)[C{second}H](C)CC"

    def donor_b(hand):
        return f"[C{hand}H](C)C#C"

    side = int(right)
    a = f"[C@H:{11+side}]({donor_a('@')}){donor_a('@@' if right else '@')}"
    b = f"[C@H:{21+side}]({donor_b('@')}){donor_b('@' if right else '@@')}"
    return f"[C@H:{31+side}]({a}){b}"


def ethynyl_model(flip):
    direction = "/" if flip else "\\"
    mol = Chem.MolFromSmiles(f"C/[CH:50]=[C:51]({direction}{ethynyl_arm(False)}){ethynyl_arm(True)}")
    mol = Chem.AddHs(mol)
    params = AllChem.ETKDGv3()
    params.randomSeed = 4321
    params.numThreads = 1
    params.maxIterations = 100
    params.useRandomCoords = True
    check(AllChem.EmbedMolecule(mol, params), 0)
    check(AllChem.MMFFOptimizeMolecule(mol, maxIters=3000), 0)
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    return plain_block(mol, f"ethynyl-flip{flip}")


def opened_monoene(parent, sites, monocyclic):
    mol = Chem.RWMol(Chem.RemoveHs(parent))
    for atom in mol.GetAtoms():
        atom.SetIsotope(0)
        atom.SetNumExplicitHs(0)
        atom.SetNoImplicit(False)
    # Open each cyclopropyl at its distal edge to obtain an isopropyl group.
    triangles = [r for r in parent.GetRingInfo().AtomRings() if len(r) == 3]
    check(len(triangles), 4)
    for ring in triangles:
        first, second = [i for i in ring if mol.GetAtomWithIdx(i).GetDegree() == 2]
        mol.RemoveBond(first, second)
    mol.RemoveBond(0, sites[43])
    if not monocyclic:
        # Detach the entire return path. Keep both pendants on the alkene side.
        for side in (0, 1):
            port = sites[41 + side]
            onward, = (n.GetIdx() for n in mol.GetAtomWithIdx(port).GetNeighbors()
                       if n.GetIdx() not in (sites[51], sites[31 + side]))
            mol.RemoveBond(port, onward)
    fragments = Chem.GetMolFrags(mol, asMols=True, sanitizeFrags=False)
    residue, = (frag for frag in fragments if any(
        b.GetBondType() == Chem.BondType.DOUBLE for b in frag.GetBonds()))
    Chem.SanitizeMol(residue)
    Chem.RemoveStereochemistry(residue)
    result = Chem.AddHs(residue, addCoords=True)
    check(AllChem.MMFFOptimizeMolecule(result, maxIters=3000), 0)
    return result


def generate(parents, destination):
    check(sha256(parents.read_bytes()).hexdigest(), PARENT_HASH)
    originals = blocks(parents)
    records = []
    for ternary, size, flip in product((False, True), (8, 9, 10), (0, 1)):
        root = f"{'three-classes-' if ternary else ''}ring{size}-flip{flip}-swap0"
        versions = []
        for element in ("C", "H"):
            lines = originals[f"{root}-{element}"].splitlines()
            versions.append("\n".join([root, *(line for line in lines[1:] if not line.startswith("M  ISO "))]) + "\n")
        check(*versions)
        records.append(versions[0])
    for flip in (0, 1):
        parent, _ = coordinate_mol(originals[f"three-classes-ring8-flip{flip}-swap0-C"])
        _, sites = drawing(8, flip, False, True)
        for monocyclic in (False, True):
            name = f"{'exocyclic' if monocyclic else 'acyclic'}-monoene-flip{flip}"
            records.append(plain_block(opened_monoene(parent, sites, monocyclic), name))
        records.append(ethynyl_model(flip))
    destination.write_text("".join(record + "$$$$\n" for record in records))


def measure(sdf, centres, jmol, sources, output, prefixes, atom_output=None):
    if not __debug__:
        raise ValueError("The signed comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    check(sha256(centres.read_bytes()).hexdigest(), JAR_SHA256)
    raw = blocks(sdf)
    ring_keys = {f"{prefix}ring{size}-flip{flip}-swap0" for prefix, size, flip in
                 product(("", "three-classes-"), (8, 9, 10), (0, 1))}
    extra_keys = {f"{family}-flip{flip}" for family, flip in
                  product(("acyclic-monoene", "exocyclic-monoene", "ethynyl"), (0, 1))}
    check(set(raw), ring_keys | extra_keys)
    stock = read_labels(centres.resolve(), sdf.resolve(), len(raw))
    jread = read_jmol(sdf, jmol, sources)
    traces, atoms = [], []
    with output.open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(("model", "formula", "rings", "double_bonds", "triple_bonds", "carbons",
                         "CH_end", "fork_end", "left", "right", "cos_left", "cos_right", "RDKit",
                         "Centres", "Jmol", "Jmol_CH_rule", "Jmol_fork_rule", "support_carbons",
                         "support_assigned", "support_mismatches"))
        for name, block in raw.items():
            mol, _ = coordinate_mol(block)
            check({(a.GetAtomicNum(), a.GetIsotope()) for a in mol.GetAtoms()}, {(6, 0), (1, 0)})
            check(len(Chem.GetMolFrags(mol)), 1)
            axis, = (b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
            far, near = axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()
            left, right = sorted(n.GetIdx() for n in mol.GetAtomWithIdx(near).GetNeighbors()
                                 if n.GetIdx() != far)
            cosines, carriers = carrier_cosines(mol, {50: far, 51: near, 41: left, 42: right})
            check(cosines[0] > 0, "flip0" in name)
            ring_count = mol.GetRingInfo().NumRings()
            triples = sum(b.GetBondType() == Chem.BondType.TRIPLE for b in mol.GetBonds())
            if name in extra_keys:
                check((ring_count, triples), (int(name.startswith("exocyclic")), 4 * int(name.startswith("ethynyl"))))
                check(axis.IsInRing(), False)
            else:
                sizes = [len(r) for r in mol.GetRingInfo().BondRings() if axis.GetIdx() in r]
                check(min(sizes), int(name.split("ring")[1].split("-")[0]))
                check((ring_count, triples), (6, 0))
            stock_letter = "Z" if cosines[1] > 0 else "E"
            jmol_left_wins = not name.startswith("ring")
            jmol_letter = "Z" if cosines[0 if jmol_left_wins else 1] > 0 else "E"
            result = labels(mol)
            check(stock[name], encode(result))
            check((result[far], result[near]), (stock_letter, stock_letter))
            check((jread[name][far], jread[name][near]), ((jmol_letter, "1a"), (jmol_letter, "4a")))
            support = [i for i in jread[name] if i not in (near, far)]
            atoms.extend((name,i,result.get(i,"-"),jread[name][i][0]) for i in sorted(jread[name]))
            mismatch = sum(result.get(i, "-") != jread[name][i][0] for i in support)
            check(mismatch, 0)
            traces.append([((near, left, right), stock_letter, [0, 0, 0, 0, -1]),
                           ((far, carriers[6], carriers[1]), stock_letter, [1])])
            writer.writerow((name, rdMolDescriptors.CalcMolFormula(mol), ring_count, 1, triples,
                             len(support)+2, far, near, left, right, *(f"{v:.6f}" for v in cosines),
                             result[near], stock_letter, jmol_letter, "1a", "4a", len(support),
                             sum(i in result for i in support), mismatch))
    check_stock_comparisons(sdf.resolve(), centres.resolve(), traces, prefixes)
    if atom_output:
        with atom_output.open("w", newline="") as out:
            writer = csv.writer(out,delimiter="\t",lineterminator="\n")
            writer.writerow(("model","atom_zero_based","centres","jmol"))
            writer.writerows(atoms)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("sdf", "centres", "jmol", "sources", "output", "prefixes"):
        cli.add_argument("--" + key, type=Path, required=True)
    cli.add_argument("--atoms", type=Path)
    cli.add_argument("--starting-sdf", type=Path,
                     help="rebuild the input SDF from the pinned endocyclic coordinate archive")
    args = cli.parse_args()
    if args.starting_sdf:
        generate(args.starting_sdf, args.sdf)
    measure(args.sdf, args.centres, args.jmol, args.sources, args.output, args.prefixes,args.atoms)
    print("Verified all carbon readings and both signed terminal comparisons in 18 unmarked hydrocarbon records.")
