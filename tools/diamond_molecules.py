"""Explicit molecular witnesses for diamond_geometry (RDKit and igraph).

The integer sign word is the primary record. A junction is a carbon with
at least three carbon neighbours, even when two branches are equivalent.
SMILES tags retain these indexed frames and need not denote CIP centres.
All indices are zero-based. Lengths in angstrom, MMFF94 energies in kcal/mol.
"""

import json
from itertools import combinations
from math import dist, sqrt

import diamond_geometry as lattice
import igraph as ig
from diamond_cycle import orientation
from rdkit import Chem
from rdkit.Chem import AllChem


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def parity(order):
    return sum(i > j for i, j in combinations(order, 2)) % 2


def symmetry(adj, word, motions):
    """Check every candidate against the graph and the port permutations.

    BLISS counts automorphisms of the carbon skeleton. The H count on each
    site is fixed by valence. Permutations of geminal H are factored out.
    """
    edges = [(i, j) for i, row in enumerate(adj) for j in row if i < j]
    order = ig.Graph(n=len(adj), edges=edges).count_automorphisms()
    signs = {}
    for image, determinant in motions:
        require(sorted(image) == list(range(len(adj))), "not a permutation")
        for i, row in enumerate(adj):
            moved = [image[j] for j in row]
            require(sorted(moved) == adj[image[i]], "non-graph motion")
            if len(row) >= 3:
                flip = int(word[i]) ^ int(word[image[i]]) ^ parity(moved)
                require((-1)**flip == determinant, "inconsistent frame transport")
        require(image not in signs, "carbon action is not faithful")
        signs[image] = determinant
    require(order == len(signs), "missing graph automorphisms")
    return {"bliss_order": order, "preserving": sum(d == 1 for d in signs.values()),
            "reversing": sum(d == -1 for d in signs.values())}


def ideal(points, adj):
    """Carbon indices precede H indices in lattice.vacancies order."""
    idx = {p: i for i, p in enumerate(points)}
    hyd = lattice.vacancies(points)
    xyz = [tuple(154*x for x in lattice.xyz(p)) for p in points]
    xyz.extend(lattice.hydrogen(p, q) for p, q in hyd)
    mol = Chem.RWMol()
    conf = Chem.Conformer(len(xyz))
    for i, pos in enumerate(xyz):
        mol.AddAtom(Chem.Atom(6 if i < len(points) else 1))
        conf.SetAtomPosition(i, tuple(x / sqrt(30000) for x in pos))
    mol.AddConformer(conf)
    for i, row in enumerate(adj):
        for j in row:
            if i < j:
                mol.AddBond(i, j, Chem.BondType.SINGLE)
    for j, (p, _) in enumerate(hyd, start=len(points)):
        mol.AddBond(idx[p], j, Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    Chem.AssignAtomChiralTagsFromStructure(mol)
    for i, row in enumerate(adj):
        if len(row) < 3:
            mol.GetAtomWithIdx(i).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    return mol.GetMol()


def frame_smiles(mol, adj, word):
    """Read back indexed junctions before any stereo cleanup."""
    compact = Chem.RemoveHs(mol)
    params = Chem.SmilesWriteParams()
    params.cleanStereo = False
    params.canonical = False
    smiles = Chem.MolToSmiles(compact, params)
    order = json.loads(compact.GetProp("_smilesAtomOutputOrder"))
    read = Chem.MolFromSmiles(smiles, sanitize=False)
    require(read is not None and read.GetNumAtoms() == len(adj), "SMILES size")
    Chem.SanitizeMol(read)
    tags = {Chem.ChiralType.CHI_TETRAHEDRAL_CCW: 0, Chem.ChiralType.CHI_TETRAHEDRAL_CW: 1}
    for atom, i in zip(read.GetAtoms(), order, strict=True):
        row = [order[a.GetIdx()] for a in atom.GetNeighbors()]
        require(sorted(row) == adj[i] and atom.GetAtomicNum() == 6
                and atom.GetTotalNumHs() == 4-len(row), "SMILES constitution")
        if len(row) >= 3:
            tag = tags.get(atom.GetChiralTag())
            require(tag is not None and tag ^ parity(row) == int(word[i]), "SMILES frame")
    # Also record the result a reader sees with ordinary stereo cleanup.
    standard = Chem.MolFromSmiles(smiles)
    require(standard is not None, "default SMILES parser failed")
    dropped = []
    for atom, i in zip(standard.GetAtoms(), order, strict=True):
        if word[i] == "-":
            continue
        if atom.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED:
            dropped.append(i)
        else:
            require(atom.GetChiralTag() == read.GetAtomWithIdx(atom.GetIdx()).GetChiralTag(),
                    "default SMILES parser changed a retained frame")
    junctions = len(word) - word.count("-")
    return {"smiles": smiles, "smiles_to_carbon": order, "junctions": junctions,
            "default_smiles_tags": junctions - len(dropped),
            "default_smiles_dropped_sites": sorted(dropped)}


def measurements(mol, adj, word):
    coords = mol.GetConformer().GetPositions().tolist()
    hyd = [(a.GetIdx(), a.GetNeighbors()[0].GetIdx()) for a in mol.GetAtoms()
           if a.GetAtomicNum() == 1]
    hh, u, v = min((dist(coords[i], coords[j]), i, j)
                   for (i, p), (j, q) in combinations(hyd, 2) if p != q)
    for i, row in enumerate(adj):
        if len(row) >= 3:
            full = row + [j for j, p in hyd if p == i]
            for order in (row, full):
                det = orientation(coords[i], [coords[j] for j in order])
                require(det * (-1)**int(word[i]) > 0, "junction inversion or degeneracy")
    cc = [dist(coords[i], coords[j]) for i, row in enumerate(adj) for j in row if i < j]
    ch = [dist(coords[i], coords[p]) for i, p in hyd]
    return {"hh_min": hh, "hh_pair": [u, v], "cc_range": [min(cc), max(cc)],
            "ch_range": [min(ch), max(ch)], "frames_preserved": True}


def sdf(mol, adj, word, name):
    mol.SetProp("_Name", name)
    mol.SetProp("JUNCTION_WORD", word)
    text = Chem.SDWriter.GetText(mol, force_v3000=True)
    read = Chem.MolFromMolBlock(text, removeHs=False)
    require(read is not None and read.GetNumAtoms() == mol.GetNumAtoms(), "SDF size")
    for a, b in zip(mol.GetAtoms(), read.GetAtoms(), strict=True):
        require(a.GetAtomicNum() == b.GetAtomicNum() and
                sorted(n.GetIdx() for n in a.GetNeighbors()) ==
                sorted(n.GetIdx() for n in b.GetNeighbors()), "SDF constitution")
    require(all(dist(x, y) < 1e-5 for x, y in zip(mol.GetConformer().GetPositions(),
                read.GetConformer().GetPositions(), strict=True)), "SDF coordinates")
    measurements(read, adj, word)
    return text


def witness(name, points):
    """Single-start MMFF94 relaxation, with no geometry constraints."""
    adj = lattice.ports(points)
    lattice.validate(adj)
    word = lattice.signs(points, adj)
    group = symmetry(adj, word, lattice.motions(points))
    mol = ideal(points, adj)
    pre = measurements(mol, adj, word)
    report = lattice.profile(points)
    require(abs(pre["hh_min"] - report["angstrom"]) < 1e-9, "ideal H-H mismatch")
    require(report["chiral"] == (group["reversing"] == 0), "chirality mismatch")
    smi = frame_smiles(mol, adj, word)
    start = sdf(mol, adj, word, name + " ideal")
    props = AllChem.MMFFGetMoleculeProperties(mol, mmffVariant="MMFF94")
    require(props is not None, "MMFF94 parameters missing")
    ff = AllChem.MMFFGetMoleculeForceField(mol, props)
    pre["energy"] = ff.CalcEnergy()
    status = ff.Minimize(maxIts=2000)
    post = measurements(mol, adj, word)
    post.update(energy=ff.CalcEnergy(), status=status, converged=status == 0)
    end = sdf(mol, adj, word, name + " MMFF94")
    return {"name": name, "profile": report, "sites": points, "adjacency": adj,
            "frames": word, "symmetry": group, **smi, "ideal": pre,
            "mmff94": post}, start, end
