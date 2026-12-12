#!/usr/bin/env python3
"""Compare two synthetic populations of indexed cyclohexadeca-1,5,9,13-tetraene.

Every member has probability 1/8 in its population. Coordinates share one
laboratory frame. The populations are constructed and have no energy weighting.
Requires RDKit with InChI. --export writes exact records, a truth table and SDF.
"""

import argparse
import csv
import json
from collections import Counter, defaultdict
from itertools import combinations, product
from math import acos, degrees, dist, floor, isclose, sqrt
from pathlib import Path

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolTransforms


N = 16
AXES = (1, 5, 9, 13)
HEIGHT = 3*sqrt(3)/4
EXPORT = Path(__file__).resolve().parents[2] / "tmp/stereo-population/tetraene"
DIRECTIONS = ((1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1))


def sign(a, b):
    """Exact sign of a + b sqrt(2) for integral coefficients."""
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    square_diff = a*a - 2*b*b
    return ((square_diff > 0) - (square_diff < 0)) * (1 if a > 0 else -1)


def projection():
    # Each site is (a,b,c,d) for x=(a+b√2)/100, y=(c+d√2)/100 Å.
    sites = []
    side_sites = []
    a = b = c = d = 0
    for side, (dx, dy) in enumerate(DIRECTIONS):
        edge_indices = []
        for step in ((75, 134, 75) if side % 2 == 0 else (75,)):
            edge_indices.append(len(sites))
            sites.append((a, b, c, d))
            if side % 2:
                b += step*dx
                d += step*dy
            else:
                a += step*dx
                c += step*dy
        side_sites.append(edge_indices)
    assert (a, b, c, d) == (0, 0, 0, 0) and len(set(sites)) == N
    # A strictly convex octagon with each subdivision in positive side order
    # has no crossings or overlapping segments. All its spatial lifts embed.
    for (dx, dy), indices in zip(DIRECTIONS, side_sites):
        x, u, y, v = sites[indices[0]]
        on_side = {*indices, (indices[-1]+1) % N}
        for i, (a, b, c, d) in enumerate(sites):
            side_sign = sign(dx*(c-y)-dy*(a-x), dx*(d-v)-dy*(b-u))
            assert side_sign == (0 if i in on_side else 1)
    # The four chosen spacer carbons form an exact square. Consecutive side
    # vectors differ by a quarter turn in both rational and irrational parts.
    square = sites[3::4]
    sides = [tuple(q-p for p, q in zip(square[i], square[(i+1) % 4])) for i in range(4)]
    for i, (x, u, y, v) in enumerate(sides):
        assert sides[(i+1) % 4] == (-y, -v, x, u)
    return tuple(sites)


def levels(bits):
    signs = tuple(2*b-1 for b in bits)
    return tuple(value for i in range(4) for value in (signs[i-1], 0, 0, signs[i]))


def graph():
    mol = Chem.RWMol()
    for _ in range(N):
        mol.AddAtom(Chem.Atom(6))
    for i in range(N):
        order = Chem.BondType.DOUBLE if i in AXES else Chem.BondType.SINGLE
        mol.AddBond(i, (i+1) % N, order)
    Chem.SanitizeMol(mol)
    return Chem.AddHs(mol.GetMol())


def read_3d(mol):
    # Discard incoming stereo tags so the SDF reader must recover the letters from xyz.
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
    rdCIPLabeler.AssignCIPLabels(mol)
    return "".join(mol.GetBondBetweenAtoms(i, i+1).GetProp("_CIPCode") for i in AXES)


def chemical_class(word):
    count = word.count("E")
    if count in (0, 4):
        return word
    assert count == 2
    return "two adjacent E" if "EE" in word+word else "two opposite E"


def hydrogen_indices(mol, i):
    return sorted(a.GetIdx() for a in mol.GetAtomWithIdx(i).GetNeighbors() if a.GetAtomicNum() == 1)


def unit(vector):
    return vector / np.linalg.norm(vector)


def add_hydrogens(mol, conf):
    for i in range(N):
        hs = hydrogen_indices(mol, i)
        center = np.array(conf.GetAtomPosition(i))
        u, v = (unit(np.array(conf.GetAtomPosition(j))-center) for j in ((i-1) % N, (i+1) % N))
        bisector = unit(u+v)
        if len(hs) == 1:
            offsets = [-1.08*bisector]
        else:
            assert len(hs) == 2
            normal = unit(np.cross(u, v))
            offsets = [1.09*(-bisector/sqrt(3) + side*sqrt(2/3)*normal) for side in (1, -1)]
        for j, offset in zip(hs, offsets):
            conf.SetAtomPosition(j, tuple(center+offset))
            assert isclose(dist(center, conf.GetAtomPosition(j)), 1.08 if len(hs) == 1 else 1.09)


def separation(mol):
    """Conservative lower bound for every nonincident bond pair via a sample covering."""
    xyz = mol.GetConformer().GetPositions()
    for atom in mol.GetAtoms():
        i = atom.GetIdx()
        for j, k in combinations([n.GetIdx() for n in atom.GetNeighbors()], 2):
            assert 1 < rdMolTransforms.GetAngleDeg(mol.GetConformer(), j, i, k) < 179
    pairs = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()]
    ii, jj = zip(*[(i, j) for i, j in combinations(range(len(pairs)), 2)
                   if set(pairs[i]).isdisjoint(pairs[j])])
    samples = np.linspace(xyz[[a for a, _ in pairs]], xyz[[b for _, b in pairs]], 9).transpose(1, 0, 2)
    # Every point of a bond lies within L/16 of one of its nine samples.
    differences = samples[list(ii), :, None, :] - samples[list(jj), None, :, :]
    bound = np.linalg.norm(differences, axis=-1).min() - 2*1.5/16
    assert bound > 0.01
    nonbonded = [(i, j) for i, j in combinations(range(len(xyz)), 2)
                 if len(Chem.GetShortestPath(mol, i, j)) >= 4]
    heavy = min(dist(xyz[i], xyz[j]) for i, j in nonbonded if j < N)
    hydrogen = min(dist(xyz[i], xyz[j]) for i, j in nonbonded if j >= N)
    return bound, heavy, hydrogen


def check_geometry(mol, bits, planar, heights):
    conf = Chem.Conformer(mol.GetNumAtoms())
    conf.Set3D(True)
    for i, ((x, y), k) in enumerate(zip(planar, heights)):
        conf.SetAtomPosition(i, (x, y, HEIGHT*k))
    add_hydrogens(mol, conf)
    mol.AddConformer(conf)
    for i in range(N):
        j = (i+1) % N
        assert isclose(rdMolTransforms.GetBondLength(conf, i, j), 1.34 if i in AXES else 1.50)
        angle = rdMolTransforms.GetAngleDeg(conf, (i-1) % N, i, j)
        expected_angle = 120 if i % 4 in (1, 2) else degrees(acos(-sqrt(2)/4))
        assert isclose(angle, expected_angle, abs_tol=1e-9)
    expected = "".join("E" if bits[i-1] != bits[i] else "Z" for i in range(4))
    for i, letter in zip(AXES, expected):
        torsion = rdMolTransforms.GetDihedralDeg(conf, i-1, i, i+1, i+2)
        assert isclose(abs(torsion), 180 if letter == "E" else 0, abs_tol=1e-8)
    assert read_3d(mol) == expected
    smiles = Chem.MolToSmiles(Chem.RemoveHs(mol))
    key = Chem.MolToInchiKey(mol)
    decoded = Chem.MolFromMolBlock(Chem.MolToMolBlock(mol), removeHs=False)
    assert read_3d(decoded) == expected and Chem.MolToSmiles(Chem.RemoveHs(decoded)) == smiles
    assert Chem.MolToInchiKey(Chem.MolFromSmiles(smiles)) == key
    return expected, smiles, key


def volume_reading(mol, heights):
    reps = (3, 7, 11, 15)
    points = mol.GetConformer().GetPositions()[list(reps)]
    sides = np.roll(points[:, :2], -1, axis=0)-points[:, :2]
    side_squared = sides[0] @ sides[0]
    assert np.allclose(sides @ sides.T, side_squared*np.array([
        [1, 0, -1, 0], [0, 1, 0, -1], [-1, 0, 1, 0], [0, -1, 0, 1]
    ]))
    determinant = np.linalg.det(points[1:]-points[0])
    # Expanding the determinant over a cyclic square gives this integer exactly.
    reading = abs(sum(weight*heights[i] for weight, i in zip((1, -1, 1, -1), reps)))
    assert isclose(abs(determinant)/(HEIGHT*side_squared), reading, abs_tol=1e-12)
    return reading


def check_marginals(rows, molecules):
    # Symbolic site codes determine exact xyz, including the normalized H directions.
    # Each H uses only its parent's position and the positions of its two carbon neighbours.
    exact = [[], []]
    numeric = [[], []]
    for row, mol in zip(rows, molecules):
        h = row["levels"]
        codes = list(h) + [None]*(mol.GetNumAtoms()-N)
        for i in range(N):
            local = (h[(i-1) % N], h[i], h[(i+1) % N])
            for j in hydrogen_indices(mol, i):
                codes[j] = local
        exact[row["parity"]].append(tuple(codes))
        numeric[row["parity"]].append(tuple(map(tuple, mol.GetConformer().GetPositions())))
    assert all(len(pop) == len(set(pop)) == 8 for pop in exact)
    # Verify which single bit determines each site's coordinate over the whole cube.
    for i in range(40):
        for k in range(4):
            groups = defaultdict(set)
            for parity in (0, 1):
                members = [r for r in rows if r["parity"] == parity]
                for row, codes, coords in zip(members, exact[parity], numeric[parity]):
                    groups[row["bits"][k]].add((codes[i], coords[i]))
            if all(len(values) == 1 for values in groups.values()):
                break
        else:
            raise AssertionError(f"Site {i} depends on more than one junction bit")

    def law(pop, indices):
        return Counter(tuple(record[i] for i in indices) for record in pop)

    for size, expected in ((1, 40), (2, 780), (3, 9880)):
        tested = 0
        for indices in combinations(range(40), size):
            for even, odd in (exact, numeric):
                assert law(even, indices) == law(odd, indices)
            tested += 1
        assert tested == expected
        print(f"{tested} registered joint coordinate distributions of order {size} agree exactly.")
    reps = (3, 7, 11, 15)
    even, odd = (law(pop, reps) for pop in exact)
    assert len(even) == len(odd) == 8 and even.keys().isdisjoint(odd)
    print(f"The four junction representatives {reps} have disjoint joint supports.")


def export(rows, sites, molecules):
    EXPORT.mkdir(parents=True, exist_ok=True)
    (EXPORT / "coordinates.json").write_text(json.dumps({
        "molecule": "cyclohexadeca-1,5,9,13-tetraene", "double_bond_start_indices": AXES,
        "indexing": "zero-based ring order L0 A0 B0 R0 L1 A1 B1 R1 ...",
        "coordinate_units": "angstrom",
        "xy_encoding": "[a,b,c,d] means x=(a+b*sqrt(2))/100, y=(c+d*sqrt(2))/100",
        "z_encoding": "z=levels[i]*3*sqrt(3)/4",
        "hydrogen_indices_by_parent": [hydrogen_indices(molecules[0], i) for i in range(N)],
        "hydrogen_construction": {
            "u,v": "unit vectors from parent carbon i to carbons i-1,i+1 (cyclic)",
            "m,n": "unit(u+v), unit(cross(u,v))",
            "CH": "parent - 1.08*m",
            "CH2": "parent + 1.09*(-m/sqrt(3) +/- sqrt(2/3)*n), + for smaller H index",
        },
        "projection": sites, "population_weight_per_member": "1/8", "conformers": rows,
    }, indent=2) + "\n")
    fields = ("bits", "parity", "word", "class", "normalized_abs_volume6", "SMILES", "InChIKey")
    with (EXPORT / "truth-table.tsv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, delimiter="\t", lineterminator="\n",
                                extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)
    path = EXPORT / "structures.sdf"
    with Chem.SDWriter(str(path)) as writer:
        for row, mol in zip(rows, molecules):
            mol.SetProp("_Name", f"tetraene junctions {row['bits']}")
            for key in fields:
                mol.SetProp(key, str(row[key]))
            writer.write(mol)
    for row, original, mol in zip(rows, molecules, Chem.SDMolSupplier(str(path), removeHs=False), strict=True):
        assert mol.GetProp("bits") == row["bits"] and read_3d(mol) == row["word"]
        assert Chem.MolToSmiles(Chem.RemoveHs(mol)) == row["SMILES"] and Chem.MolToInchiKey(mol) == row["InChIKey"]
        assert all(dist(original.GetConformer().GetAtomPosition(i),
                        mol.GetConformer().GetAtomPosition(i)) < 1e-4 for i in range(40))


def run(write):
    sites = projection()
    planar = [((a+b*sqrt(2))/100, (c+d*sqrt(2))/100) for a, b, c, d in sites]
    skeleton = graph()
    rows, molecules = [], []
    counts = [Counter(), Counter()]
    identities = defaultdict(set)
    for bits in product((0, 1), repeat=4):
        mol = Chem.Mol(skeleton)
        heights = levels(bits)
        word, smiles, key = check_geometry(mol, bits, planar, heights)
        cls = chemical_class(word)
        parity = sum(bits) % 2
        counts[parity][cls] += 1
        identities[cls].add((smiles, key))
        rows.append(dict(bits="".join(map(str, bits)), parity=parity, levels=heights, word=word,
                         normalized_abs_volume6=volume_reading(mol, heights),
                         **{"class": cls, "SMILES": smiles, "InChIKey": key}))
        molecules.append(mol)
    assert counts == [{"ZZZZ": 2, "EEEE": 2, "two opposite E": 4}, {"two adjacent E": 8}]
    assert len(identities) == 4 and all(len(ids) == 1 for ids in identities.values())
    canonical = set.union(*identities.values())
    assert all(len({entry[i] for entry in canonical}) == 4 for i in (0, 1))
    volumes = [Counter(row["normalized_abs_volume6"] for row in rows if row["parity"] == p)
               for p in (0, 1)]
    assert volumes == [{0: 6, 4: 2}, {2: 8}]
    print(f"Absolute sixfold spacer volumes in units h*s²: {volumes}")
    check_marginals(rows, molecules)
    bound, heavy, hydrogen = map(min, zip(*(separation(mol) for mol in molecules)))
    print(f"All-atom nonincident bond separation ≥ {floor(bound*10000)/10000:.4f} Å (sample covering); "
          f"minimum C···C {heavy:.4f} Å, H-involving {hydrogen:.4f} Å (graph distance ≥3).")
    print(f"RDKit {rdBase.rdkitVersion}; class counts per 8 members: {counts}")
    print(f"Every C=C is 1.34 Å, every C–C single bond 1.50 Å. Angles 120° (sp2), "
          f"{degrees(acos(-sqrt(2)/4)):.8f}° (sp3). Simple projected perimeter for all lifts.")
    if write:
        export(rows, sites, molecules)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true")
    run(parser.parse_args().export)
