"""Compare all registered C16/C20 closed height lifts to the grouped SD examples."""

import io
from collections import Counter
from itertools import combinations
from math import comb, cos, dist, isclose, pi, radians, sin, sqrt

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolTransforms

from check_polyene_dihedral_records import OUTPUT, decode


RISE = 3 * sqrt(3) / 4


def projection(n):
    xy = []
    x = y = 0.0
    for side in range(2 * n):
        angle = side * pi / n
        for length in ((0.75, 1.34, 0.75) if side % 2 == 0 else (1.5,)):
            xy.append((x, y))
            x += length * cos(angle)
            y += length * sin(angle)
    assert dist((x, y), (0, 0)) < 1e-12
    return xy


def graph(n):
    mol = Chem.MolFromSmiles("C1C=CC" + "CC=CC" * (n - 1) + "1")
    count = 4 * n
    assert mol.GetNumAtoms() == mol.GetNumBonds() == count
    for i in range(count):
        bond = mol.GetBondBetweenAtoms(i, (i + 1) % count)
        assert bond.GetBondTypeAsDouble() == (2 if i % 4 == 1 else 1)
        assert bond.GetStereo() == Chem.BondStereo.STEREONONE
    return mol


def pose(xy, rises):
    level = 0
    levels = []
    conf = Chem.Conformer(len(xy))
    conf.Set3D(True)
    for i, (x, y) in enumerate(xy):
        levels.append(level)
        conf.SetAtomPosition(i, (x, y, RISE * level))
        if i % 2 == 0:
            level += rises[i // 2]
    assert level == 0 and levels[0] == 0
    return conf, tuple(levels)


def read_from_coordinates(graph, conf, n):
    mol = Chem.Mol(graph)
    mol.AddConformer(conf)
    raw = Chem.MolToV3KMolBlock(mol) + "$$$$\n"
    assert "3D" in raw.splitlines()[1] and "COLLECTION" not in raw
    # RDKit may mark unspecified double bonds CFG=2. Remove only those
    # declarations before supplying the untagged coordinate record.
    for line in raw.splitlines():
        if "CFG=" in line:
            _, _, _, bond_type, left, right, cfg = line.split()
            assert bond_type == "2" and cfg == "CFG=2"
            assert int(left) % 4 == 2 and int(right) == int(left) + 1
    raw = raw.replace(" CFG=2", "")
    assert "CFG=" not in raw
    mol, = Chem.ForwardSDMolSupplier(io.BytesIO(raw.encode("ascii")), removeHs=False)
    assert mol.GetConformer().Is3D()
    Chem.RemoveStereochemistry(mol)
    assert all(b.GetStereo() == Chem.BondStereo.STEREONONE and not b.HasProp("_CIPCode")
               for b in mol.GetBonds())
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    return "".join(mol.GetBondBetweenAtoms(i, i + 1).GetProp("_CIPCode")
                   for i in range(1, 4 * n, 4))


def check_pose(n, conf, rises):
    count = 4 * n
    for i in range(count):
        left, right = (i - 1) % count, (i + 1) % count
        length = rdMolTransforms.GetBondLength(conf, i, right)
        assert isclose(length, 1.34 if i % 4 == 1 else 1.5)
        angle = rdMolTransforms.GetAngleDeg(conf, left, i, right)
        expected_cos = -0.5 if i % 4 in (1, 2) else -0.5 * cos(pi / n)
        assert isclose(cos(radians(angle)), expected_cos, abs_tol=1e-10)
    letters = []
    for i in range(1, count, 4):
        trans = rises[(i - 1) // 2] == rises[(i + 1) // 2]
        dihedral = rdMolTransforms.GetDihedralDeg(conf, i - 1, i, i + 1, i + 2)
        assert isclose(abs(dihedral), 180.0 if trans else 0.0, abs_tol=1e-8)
        letters.append("E" if trans else "Z")
    return "".join(letters)


def check(n):
    xy = projection(n)
    scaffold = graph(n)
    counts = Counter()
    anchored = set()
    for up in combinations(range(2 * n), n):
        rises = tuple(1 if i in up else -1 for i in range(2 * n))
        conf, levels = pose(xy, rises)
        assert levels not in anchored
        anchored.add(levels)
        word = read_from_coordinates(scaffold, conf, n)
        assert word == check_pose(n, conf, rises)
        counts[word] += 1
    assert len(anchored) == comb(2 * n, n) and len(counts) == 2 ** (n - 1)
    for word, number in counts.items():
        k = word.count("E")
        assert k % 2 == 0 and number == 2 ** (n - k) * comb(k, k // 2)
    groups = ((0, 1), (2, 4)) if n == 5 else ((0, 1), (2, 3))
    sites = [(4 * i + 2, 4 * i + 3) for i in range(n)]
    raw = (OUTPUT / f"c{4 * n}-unmarked.sdf").read_text()
    _, admitted = decode(raw, "Z" * n, groups, sites, False)
    missing = set(counts) - admitted
    assert admitted <= set(counts)
    assert missing == (set() if n == 5 else {"EZEZ", "ZEZE"})
    print(f"C{4 * n}, {len(anchored)} anchored coordinate lifts: {dict(sorted(counts.items()))}")
    print(f"Grouped record covers {len(admitted)}/{len(counts)} geometric words; "
          f"missing {','.join(sorted(missing)) or 'none'}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    print(f"RDKit {rdBase.rdkitVersion}, coordinate-only V3000 readback")
    for size in (4, 5):
        check(size)
