"""Check fourth-order chirality, all strict sublinks and the fully E-labelled isotope pair."""

import gzip
import re
import sys
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
from random import Random

import numpy as np
from rdkit import Chem
from rdkit.Chem import AllChem, rdCIPLabeler, rdDetermineBonds, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import dot, embedded, same_side, sub
from borromean_carbon_rings import classify, simplify
from brunnian_alkene_chain import chemical_frames, extract, read
from brunnian_braid import diagram_milnor
from check_alkene_ring_linking import mirror
from check_brunnian_braid import direct_gauss_coefficient
from check_whitehead_cleavage_embedding import verify as verify_bond_path
from ring_link_diagram import exact_diagram

DATA = ROOT / "docs/papers/data/alkene-quadruple-link"
PARENT_KEY = "AVHPUVGIGCIANZ-GWEYPCLESA-N"
EEE_KEY = "AVHPUVGIGCIANZ-FYXORSSQSA-N"
UNLABELLED_EEE_KEY = "GQJQNPUXOZPVHQ-AVVZIVJVSA-N"


def bonds(m):
    return {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in m.GetBonds()}


def load_model(stem, formula):
    m = Chem.SDMolSupplier(str(DATA / f"{stem}.sdf"), removeHs=False)[0]
    xyz = Chem.MolFromXYZFile(str(DATA / f"{stem}.xyz"))
    assert [a.GetSymbol() for a in m.GetAtoms()] == [a.GetSymbol() for a in xyz.GetAtoms()]
    assert np.max(np.abs(m.GetConformer().GetPositions() - xyz.GetConformer().GetPositions())) < 5.5e-5
    m.RemoveAllConformers()
    m.AddConformer(xyz.GetConformer())
    rdDetermineBonds.DetermineConnectivity(xyz)
    assert bonds(m) == bonds(xyz)
    assert rdMolDescriptors.CalcMolFormula(m) == formula
    return m


def cips(m):
    rdCIPLabeler.AssignCIPLabels(m)
    assert all(not a.HasProp("_CIPCode") for a in m.GetAtoms())
    return sorted(b.GetProp("_CIPCode") for b in m.GetBonds() if b.HasProp("_CIPCode"))


def all_e_roundtrip(t, expected_key):
    assert cips(t) == ["E", "E", "E"]
    smiles = Chem.MolToSmiles(Chem.RemoveHs(t))
    restored = Chem.MolFromSmiles(smiles)
    assert cips(restored) == ["E", "E", "E"]
    inchi = Chem.MolToInchi(restored)
    assert Chem.InchiToInchiKey(inchi) == expected_key
    roundtrip = Chem.MolFromInchi(inchi)
    assert cips(roundtrip) == ["E", "E", "E"] and Chem.MolToSmiles(roundtrip) == smiles
    return smiles, inchi


def structural_frame(edges, other_end):
    """Use only an unordered heavy-atom adjacency graph. Atom IDs serve solely as vertex handles."""
    neighbors = {}
    for i, j in edges:
        neighbors.setdefault(i, set()).add(j)
        neighbors.setdefault(j, set()).add(i)
    leaves = {i for i, ns in neighbors.items() if len(ns) == 1}
    landmarks = {next(iter(neighbors[i])) for i in leaves}
    if len(leaves) != 4 or len(landmarks) != 2 or any(len(neighbors[i] & leaves) != 2 for i in landmarks):
        raise ValueError("two distinct terminal geminal branch points required")
    adj = {i: (ns - leaves) for i, ns in neighbors.items() if i not in leaves}

    def reachable(i, skip=None):
        seen, todo = {i}, [i]
        while todo:
            v = todo.pop()
            for j in adj[v] - seen:
                if skip is not None and {v, j} == skip:
                    continue
                seen.add(j)
                todo.append(j)
        return seen

    bridges = [(i, j) for i in adj for j in adj[i] if i < j and j not in reachable(i, {i, j})]
    assert len(bridges) == 3
    for i, j in bridges:
        adj[i].remove(j)
        adj[j].remove(i)
    assert all(len(ns) == 2 for ns in adj.values())
    cycles, remaining = [], set(adj)
    while remaining:
        v = min(remaining)
        cycle = [v]
        prev, cur = v, min(adj[v])
        while cur != v:
            cycle.append(cur)
            (nxt,) = adj[cur] - {prev}
            prev, cur = cur, nxt
        cycles.append(tuple(cycle))
        remaining.difference_update(cycle)
    owner = {v: i for i, c in enumerate(cycles) for v in c}
    hubs = [{} for c in cycles]
    for a, b in bridges:
        i, j = owner[a], owner[b]
        hubs[i][j], hubs[j][i] = a, b
    ends = [i for i, row in enumerate(hubs) if len(row) == 1]
    assert len(cycles) == 4 and len(ends) == 2 and sorted(map(len, hubs)) == [1, 1, 2, 2]
    order = [ends[int(other_end)]]
    while len(order) < 4:
        (nxt,) = set(hubs[order[-1]]) - set(order)
        order.append(nxt)
    framed = []
    for k, i in enumerate(order):
        row = cycles[i]
        anchor = hubs[i][order[1 if k == 0 else k - 1]]
        pos = row.index(anchor)
        row = row[pos:] + row[:pos]
        if k in (0, 3):
            (mark,) = landmarks & set(row)
            assert mark in (row[1], row[-1])
            flip = (row[1] != mark) if k == 0 else (row[1] == mark)
        else:
            distance = row.index(hubs[i][order[k + 1]])
            assert distance * 2 != len(row)
            flip = distance * 2 > len(row)
        if flip:
            row = row[:1] + row[:0:-1]
        framed.append(row)
    return tuple(framed)


def structural_read(m, other_end, view):
    # Use only unordered bonds and positions, even for recognizing hydrogens.
    # The all-atom fixtures are explicit hydrocarbons. Every H has degree one
    # and every carbon has degree at least three in their complete graphs.
    adjacency = bonds(m)
    degrees = Counter(i for edge in adjacency for i in edge)
    assert set(degrees.values()) == {1, 3, 4}
    heavy = {edge for edge in adjacency if all(degrees[i] > 1 for i in edge)}
    rows = structural_frame(heavy, other_end)
    xyz = [tuple(round(float(v) * 1_000_000) for v in p) for p in m.GetConformer().GetPositions()]
    return diagram_milnor(exact_diagram(xyz, rows, view), (1, 2, 3, 4))


def check_geometry(m, deletion_views, *, decorated=False, direct_all_e=False):
    xyz, cycles, bridges = extract(m)
    if decorated:
        embedded(xyz, bonds(m))
    assert len(bridges) == 3 and tuple(map(len, cycles)) == (40,) * 4
    # Require a well-defined matching on all three bonds, including the central
    # bond between two multiply substituted cycles.
    owner = {a: c for c in cycles for a in c}

    def at(c, i):
        k = c.index(i)
        return c[k:] + c[:k]

    for a, b in bridges:
        same_side(xyz, at(owner[a], a), at(owner[b], b))

    # Actual unlink types of every maximal proper sublink, via exactly
    # recomputed Reidemeister moves, independent of Milnor indeterminacy.
    for k, view in enumerate(deletion_views):
        sublink = tuple(c for i, c in enumerate(cycles) if i != k)
        proof = simplify(exact_diagram(xyz, sublink, view))
        assert proof is not None and classify(proof[0]) == "unlink"

    both = {}
    for hand, mol in ((1, m), (-1, mirror(m))):
        Chem.RemoveStereochemistry(mol)
        Chem.AssignStereochemistryFrom3D(mol)
        if decorated:
            assert cips(mol) == ["E", "E", "E"]
        else:
            assert cips(mol) == ["E"] and Chem.MolToInchiKey(mol) == PARENT_KEY
        for other_end in (False, True):
            for v in ((1, 2, 5), (2, 1, -4)):
                assert read(mol, other_end=other_end, views=(v,)) == hand
        coordinates, subrings, axes = extract(mol)
        frames = chemical_frames(coordinates, subrings, axes)
        raw_diagram = exact_diagram(coordinates, frames, (1, 2, 5))
        assert direct_gauss_coefficient(raw_diagram, (1, 2, 3, 4)) == hand
        order = list(range(mol.GetNumAtoms()))
        Random(1957).shuffle(order)
        permuted = Chem.RenumberAtoms(mol, order)
        assert read(permuted, views=((1, 2, 5),)) == hand
        if decorated:
            for sample in (mol, permuted):
                for other_end in (False, True):
                    assert structural_read(sample, other_end, (1, 2, 5)) == hand
        t = Chem.Mol(mol)
        if not decorated:
            # Deposited numbering, 1-based C2 and C142, one at either terminal alkene.
            for i in (1, 141):
                t.GetAtomWithIdx(i).SetIsotope(13)
            Chem.RemoveStereochemistry(t)
            Chem.AssignStereochemistryFrom3D(t)
        both[hand] = all_e_roundtrip(t, UNLABELLED_EEE_KEY if decorated else EEE_KEY)
        if direct_all_e:
            # The optimized XYZ also supplies enough geometric information for
            # InChI to recover each of the three geometrical configurations.
            direct = Chem.MolToInchi(t)
            assert direct == both[hand][1] and cips(Chem.MolFromInchi(direct)) == ["E", "E", "E"]
    assert both[1] == both[-1]
    return both[1]


def check_mmff(stem, energy):
    # Rounded saved starting geometry of the final unrestrained MMFF94 stage.
    m = Chem.SDMolSupplier(str(DATA / f"{stem}-start.sdf"), removeHs=False)[0]
    props = AllChem.MMFFGetMoleculeProperties(m, mmffVariant="MMFF94")
    ff = AllChem.MMFFGetMoleculeForceField(m, props, nonBondedThresh=20.0, ignoreInterfragInteractions=False)
    assert ff.Minimize(maxIts=2500) == 0
    assert abs(ff.CalcEnergy() - energy) < 0.05
    assert read(m, views=((1, 2, 5),)) == 1


def log_energy(filename):
    log = gzip.decompress((DATA / filename).read_bytes()).decode()
    assert "normal termination of xtb" in log
    values = re.findall(r"\| TOTAL ENERGY\s+(-?[\d.]+) Eh", log)
    assert values
    return log, float(values[-1])


def quantum_optimization(stem, m, expected_energy):
    header = (DATA / f"{stem}.xyz").read_text().splitlines()[1].split()
    energy, gradient = float(header[1]), float(header[3])
    log, reported = log_energy(f"{stem}.opt.log.gz")
    assert "GEOMETRY OPTIMIZATION CONVERGED" in log and gradient < 0.0008
    assert abs(reported - energy) < 2e-7 and abs(energy - expected_energy) < 2e-7
    rows = [row.split() for row in (DATA / f"{stem}.wbo").read_text().splitlines()]
    orders = {tuple(sorted((int(i) - 1, int(j) - 1))): float(w) for i, j, w in rows}
    assert len(rows) == len(orders) and set(orders) == bonds(m)
    for b in m.GetBonds():
        if b.GetBondType() == Chem.BondType.DOUBLE:
            assert orders[tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx())))] > 1.65
    return energy


def control(stem, formula, key, labels, mmff, sp):
    m = load_model(f"{stem}unlink-mmff", formula)
    assert Chem.MolToInchiKey(m) == key and cips(m) == labels
    xyz, cycles, _ = extract(m)
    assert exact_diagram(xyz, cycles, (0, 0, 1)) == ((), (), (), ())
    if stem:
        assert structural_read(m, False, (1, 2, 5)) == structural_read(m, True, (1, 2, 5)) == 0
    ff = AllChem.MMFFGetMoleculeForceField(
        m, AllChem.MMFFGetMoleculeProperties(m), nonBondedThresh=20.0, ignoreInterfragInteractions=False
    )
    assert abs(ff.CalcEnergy() - mmff) < 0.05
    sp_log, free_sp = log_energy(f"{stem}unlink-gfn2-single.log.gz")
    assert "GEOMETRY OPTIMIZATION" not in sp_log and abs(free_sp - sp) < 2e-7
    return free_sp


def geometry_path(start_name, end_name):
    """Prove the entire straight interpolation embedded, with all alkene matchings intact."""
    start, end = [
        Chem.SDMolSupplier(str(DATA / f"{tag}.sdf"), removeHs=False)[0] for tag in (start_name, end_name)
    ]
    x, cycles, bridges = extract(start)
    y, end_cycles, end_bridges = extract(end)
    assert cycles == end_cycles and bridges == end_bridges and bonds(start) == bonds(end)
    heavy = {e for e in bonds(start) if all(start.GetAtomWithIdx(i).GetAtomicNum() == 6 for i in e)}
    assert verify_bond_path(x, y, heavy) == comb(len(heavy), 2)
    owner = {a: c for c in cycles for a in c}

    def displacement(i, j):
        initial = sub(x[i], x[j])
        return initial, sub(sub(y[i], y[j]), initial)

    def scalar_product(u, v):
        return dot(u[0], v[0]), dot(u[0], v[1]) + dot(u[1], v[0]), dot(u[1], v[1])

    def multiply_quadratics(a, b):
        return [sum(a[i] * b[k - i] for i in range(3) if 0 <= k - i < 3) for k in range(5)]

    for a, b in bridges:
        w = displacement(b, a)
        ring_a, ring_b = owner[a], owner[b]
        ia, ib = ring_a.index(a), ring_b.index(b)
        for di in (-1, 1):
            for dj in (-1, 1):
                u = displacement(ring_a[(ia + di) % len(ring_a)], a)
                v = displacement(ring_b[(ib + dj) % len(ring_b)], b)
                lhs = multiply_quadratics(scalar_product(u, v), scalar_product(w, w))
                rhs = multiply_quadratics(scalar_product(u, w), scalar_product(v, w))
                coeffs = [p - q for p, q in zip(lhs, rhs)]
                # Degree-four Bernstein coefficients times the common denominator 12.
                controls = [
                    sum(coeffs[i] * comb(k, i) * (12 // comb(4, i)) for i in range(k + 1)) for k in range(5)
                ]
                assert min(controls) > 0 or max(controls) < 0
    return comb(len(heavy), 2)


def main():
    manifest = {
        name: digest
        for digest, name in (row.split() for row in (DATA / "SHA256SUMS").read_text().splitlines())
    }
    assert set(manifest) == {p.name for p in DATA.iterdir() if p.is_file()} - {"SHA256SUMS"}
    assert all(sha256((DATA / name).read_bytes()).hexdigest() == digest for name, digest in manifest.items())
    check_mmff("mmff", 1135.601)
    m = load_model("mmff", "C160H308")
    check_geometry(m, ((-1, 1, 1), (-1, 0, 1), (-1, 0, 1), (-1, 0, 2)))
    print("Unrestrained MMFF94: every proper sublink is an unlink; mu1234 is +1 and -1 on reflection.")
    check_mmff("all-e-mmff", 1294.339)
    m = load_model("all-e-mmff", "C164H316")
    check_geometry(m, ((-1, 1, 1), (-1, 0, 1), (-1, 1, 1), (-1, 1, 1)), decorated=True)
    print("All-E unlabelled C164H316: same local descriptors, opposite nonzero quadruple linking.")
    m = load_model("gfn2", "C160H308")
    energy = quantum_optimization("gfn2", m, -499.028728107844)
    check_geometry(m, ((-1, 1, 1), (-1, 0, 1), (0, 0, 1), (0, 0, 1)), direct_all_e=True)
    assert geometry_path("mmff", "gfn2") == 13203
    free_sp = control("", "C160H308", PARENT_KEY, ["E"], 114.963, -500.046410523300)
    assert abs((energy - free_sp) * 627.509474 - 638.6054) < 0.002
    print("GFN2 quadruple link converged. A same-graph unlink geometry is 638.61 kcal/mol lower at GFN2.")
    all_e_control = control("all-e-", "C164H316", UNLABELLED_EEE_KEY, ["E"] * 3, 174.009, -512.664858495070)
    m = load_model("all-e-gfn2", "C164H316")
    energy = quantum_optimization("all-e-gfn2", m, -511.587342859683)
    assert abs((energy - all_e_control) * 627.509474 - 676.1513) < 0.002
    check_geometry(m, ((-1, 1, 1), (0, 0, 1), (-1, 1, 1), (0, 0, 1)), decorated=True, direct_all_e=True)
    assert geometry_path("all-e-mmff", "all-e-gfn2") == 13861
    restart = (DATA / "all-e-gfn2.restart.xyz").read_text().splitlines()
    prefix = gzip.decompress((DATA / "all-e-gfn2.preopt.log.gz").read_bytes()).decode()
    assert len(restart) == int(restart[0]) + 2 == 482
    assert re.findall(r"\.+ CYCLE\s+(\d+) \.+", prefix)[-1] == "204"
    start_energy = float(restart[1].split()[1])
    assert abs(float(re.findall(r"\* total energy\s+:\s+(-?[\d.]+) Eh", prefix)[-1]) - start_energy) < 1e-7
    print(
        "All-E GFN2 C164H316 converged. Its matched unlink is 676.15 kcal/mol lower at the control geometry."
    )


if __name__ == "__main__":
    main()
