"""Probe both C=C serializations with fixed physical donor signs and face."""
import argparse
import itertools
import json
from collections import Counter
from pathlib import Path

from rdkit import Chem, __version__
from check_bond_orientation import neighbors, read, samples
from check_donor_geometry import CCW, CW
from check_donor_retention import fixed_face
from check_relative_trees import geometry


def bridge(length, *positions):
    """Two equivalent saturated bridges with methyl donors at the supplied positions."""
    bonds = [[0, 1, 2]]
    for start in (2, 2+length):
        path = [0, *range(start, start+length), 1]
        bonds.extend([a, b, 1] for a, b in itertools.pairwise(path))
    carbons = 2 + 2*length
    for start in (2, 2+length):
        for loc in positions:
            bonds.append([start+loc-1, carbons, 1])
            carbons += 1
    degree = [0]*carbons
    for a, b, n in bonds:
        degree[a] += n
        degree[b] += n
    atoms = ["C"]*carbons
    for a, used in enumerate(degree):
        for _ in range(4-used):
            bonds.append([a, len(atoms), 1])
            atoms.append("H")
    return dict(atoms=atoms, bonds=bonds)


def make_mol(case, reverse):
    mol = Chem.RWMol()
    for elem in case["atoms"]:
        atom = Chem.Atom(elem)
        atom.SetNoImplicit(True)
        mol.AddAtom(atom)
    for a, b, order in case["bonds"]:
        if reverse and order == 2:
            a, b = b, a
        mol.AddBond(a, b, Chem.BondType.DOUBLE if order == 2 else Chem.BondType.SINGLE)
    mol = mol.GetMol()
    Chem.SanitizeMol(mol)
    return mol


def evaluate(name, case, face, saved=None):
    mols = [make_mol(case, rev) for rev in (False, True)]
    ns = neighbors(mols[0])
    assert ns == neighbors(mols[1])
    (p, q, _), = [b for b in case["bonds"] if b[2] == 2]
    a, b = [i for i in ns[p] if i != q]
    x, y = [i for i in ns[q] if i != p]
    axis = (p, q, a, b, x, y)
    for m in mols:
        fixed_face(m, axis, face)
    sites = [i for i, row in enumerate(ns) if len(row) == 4 and sum(case["atoms"][v] == "H" for v in row) <= 1]
    both = []
    for mask in range(1 << len(sites)):
        output = []
        for mol in mols:
            m = Chem.Mol(mol)
            for bit, atom in enumerate(sites):
                m.GetAtomWithIdx(atom).SetChiralTag(CW if mask & (1 << bit) else CCW)
            output.append(read(m, p, q))
        both.append(output)
    rows = []
    for mask, directions in enumerate(both):
        reflected = both[len(both)-1-mask]
        labels = []
        for fresh in (True, False):
            sides = []
            for result in (directions, reflected):
                if any(r[0] == "-" for r in result):
                    break
                fwd, rev = [tuple(map(int, r[1].split(","))) for r in result]
                left, right = (fwd[0], rev[1]) if fresh else (rev[0], fwd[1])
                if left not in [a,b] or right not in [x,y]:
                    raise ValueError("senior ligand outside the supplied physical frame")
                sides.append(((left == a) == (right == x)) == face)
            if len(sides) < 2:
                labels.append("?")
            else:
                label = "Z" if sides[0] else "E"
                labels.append(label if sides[0] == sides[1] else label.lower())
        if saved is not None:
            if labels[0] not in ("?", saved[mask]):
                raise ValueError("fresh-end reconstruction differs from the archived geometry")
            labels[0] = saved[mask]
        rows.append(dict(mask=mask, values=[r[0] for r in directions]+labels))
    return dict(name=name, atoms=case["atoms"], bonds=case["bonds"], p=p, q=q,
                face=face, sites=sites, rows=rows)


def export(path, nonlinear):
    endo = {}
    original = None
    controls = []
    for family, seed, case in samples():
        if family not in {"endo", "octyl", "didecyl-cis", "didecyl-trans"}:
            continue
        _, p, q, face, sites, mask = geometry(case)
        if family == "endo":
            original = case
            for v, desc in zip((mask, mask ^ 15), case["jmol"], strict=True):
                if endo.setdefault(v, desc) != desc:
                    raise ValueError("inconsistent archived Jmol configuration")
        else:
            controls.append(evaluate(family, case, face))
    if len(endo) != 16 or len(controls) != 3:
        raise ValueError("missing original controls")
    graphs = [evaluate("saved-endo", original, True, endo), *controls]
    for length in range(4, 9):
        for i,j in itertools.combinations(range(1, length+1), 2):
            if (i,j) <= (length+1-j,length+1-i) and (length,i,j) != (6,2,4):
                graphs.append(evaluate(f"bridge-{length}-{i}-{j}", bridge(length,i,j), True))
    for length in (9,12,16):
        graphs.append(evaluate(f"bridge-{length}-2-4",bridge(length,2,4),True))
    if nonlinear:
        graphs = [evaluate("three-pairs", bridge(5,1,2,4), True),
                  evaluate("four-pairs", bridge(6,1,2,3,5), True)]
    with path.open("w") as stream:
        for graph in graphs:
            print(json.dumps(graph,separators=(",",":")),file=stream)
    rows = [r["values"] for g in graphs for r in g["rows"]]
    print(f"{len(graphs)} graphs and specified faces, {len(rows)} sign assignments, "
          f"{sum(a != b for a,b,_,_ in rows)} sensitive to bond serialization")
    print("Symmetric labels reconstructed or archived:", dict(Counter(v for r in rows for v in r[2:])))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--nonlinear", action="store_true")
    args = cli.parse_args()
    if __version__ != "2025.09.6":
        raise ValueError("requires RDKit 2025.09.6")
    old = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(False)
        export(args.output, args.nonlinear)
    finally:
        Chem.SetUseLegacyStereoPerception(old)
