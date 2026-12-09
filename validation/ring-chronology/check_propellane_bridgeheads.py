"""Test two gas-phase cage geometries and bond-order sensitivity of 3D stereo perception."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import atan2, degrees, dist, isclose
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

D = Path(__file__).resolve().parents[2] / "docs/papers/data/bridgehead-geometry"


def coordinates(path):
    rows = path.read_text().splitlines()
    assert len(rows) == int(rows[0]) + 2
    return [tuple(map(Fraction, s.split()[1:])) for s in rows[2:]]


def det(a, b, c, d):
    v, w, u = [tuple(x - y for x, y in zip(k, d)) for k in (a, b, c)]
    return (
        v[0] * (w[1] * u[2] - w[2] * u[1])
        - v[1] * (w[0] * u[2] - w[2] * u[0])
        + v[2] * (w[0] * u[1] - w[1] * u[0])
    )


def weights(v, c):
    return tuple(det(*(v[:i] + [c] + v[i + 1 :])) / det(*v) for i in range(4))


def stereo(m, hub):
    Chem.RemoveStereochemistry(m)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    return "".join(
        m.GetAtomWithIdx(i).GetProp("_CIPCode")
        if m.GetAtomWithIdx(i).HasProp("_CIPCode")
        else "-"
        for i in hub
    )


def assemble(xyz, es, bridge13, d2):
    m = Chem.RWMol(xyz)
    for i, j in es:
        m.AddBond(i, j, Chem.BondType.SINGLE)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    if bridge13 is not None:
        m.GetAtomWithIdx(bridge13).SetIsotope(13)
        for i in d2:
            m.GetAtomWithIdx(i).SetIsotope(2)
    return m


def check_propellane():
    p = coordinates(D / "propellane-nist.xyz")
    hub = (1, 4)
    eq = (0, 2, 3)
    x = Chem.MolFromXYZFile(str(D / "propellane-nist.xyz"))
    heavy = tuple((i, j) for i in eq for j in hub) + (hub,)
    h = tuple((i, j) for i, row in zip(eq, ((5, 6), (7, 8), (9, 10))) for j in row)
    assert dist(p[1], p[4]) == 1.596
    assert all(abs(dist(p[i], p[j]) - 1.525) < 0.0001 for i in eq for j in hub)
    for a, b in (hub, hub[::-1]):
        lig = [p[i] for i in (*eq, b)]
        bary = weights(lig, p[a])
        assert bary[3] == -1 and min(bary[:3]) > 0 and sum(bary) == 1
        # Every possible RDKit three-vector input is well away from its 0.1 cutoff.
        assert min(abs(det(*triple, p[a])) for triple in combinations(lig, 3)) > 2
    assert stereo(assemble(x, heavy + h, None, ()), hub) == "--"
    counts = Counter()
    for order in permutations(heavy):
        m = assemble(x, order + h, eq[0], (7, 8))
        actual = stereo(m, hub)
        last = [next(edge for edge in reversed(order) if i in edge) == hub for i in hub]
        assert actual == ("R" if last[0] else "S") + ("S" if last[1] else "R")
        counts[actual] += 1
    assert counts == {"SR": 3240, "RS": 720, "RR": 540, "SS": 540}
    # The SDF texts differ only in the sequence of their bond rows.
    normalized = []
    smiles, inchis = set(), set()
    for pair in sorted(counts):
        filename = D / f"propellane-order-{pair}.sdf"
        lines = filename.read_text().splitlines()
        n = int(lines[3][:3])
        e = int(lines[3][3:6])
        start = 4 + n
        normalized.append(
            [*lines[:start], *sorted(lines[start : start + e]), *lines[start + e :]]
        )
        m = next(iter(Chem.SDMolSupplier(str(filename), removeHs=False)))
        assert stereo(m, hub) == pair
        smiles.add(Chem.MolToSmiles(Chem.RemoveHs(m)))
        # The InChI library warns about ambiguous stereo on this geometry.
        with rdBase.BlockLogs():
            inchis.add(Chem.MolToInchi(m))
    assert all(rows == normalized[0] for rows in normalized)
    assert len(smiles) == 3 and len(inchis) == 1
    print("Propellane, 5,040 heavy-bond input orders:", dict(counts))


def check_bcp():
    f = D / "bicyclopentane-reconstructed.xyz"
    p = coordinates(f)
    eq = (1, 2, 3)
    hub = (0, 4)
    x = Chem.MolFromXYZFile(str(f))
    carbon = tuple((i, j) for i in eq for j in hub)
    ch2 = tuple((i, j) for i, row in zip(eq, ((7, 8), (9, 10), (11, 12))) for j in row)
    ch = ((0, 5), (4, 6))
    assert isclose(dist(p[0], p[4]), 1.874)
    assert all(isclose(dist(p[i], p[j]), 1.557, abs_tol=1e-8) for i, j in carbon)
    assert all(isclose(dist(p[i], p[j]), 1.107, abs_tol=1e-8) for i, j in ch + ch2)
    for i, row in zip(eq, ((7, 8), (9, 10), (11, 12))):
        x1, y1 = [float(a - b) for a, b in zip(p[row[0]][:2], p[i][:2])]
        x2, y2 = [float(a - b) for a, b in zip(p[row[1]][:2], p[i][:2])]
        assert (
            abs(degrees(atan2(abs(x1 * y2 - x2 * y1), x1 * x2 + y1 * y2)) - 111.7)
            < 1e-6
        )
    for a, h in ch:
        lig = [p[j] for j in (*eq, h)]
        bary = weights(lig, p[a])
        assert bary[3] == Fraction(937, 2044) and min(bary) > 0
        assert min(abs(det(*tri, p[a])) for tri in combinations(lig, 3)) > 1
    assert stereo(assemble(x, carbon + ch + ch2, None, ()), hub) == "--"
    for order in permutations(carbon + ch):
        assert stereo(assemble(x, order + ch2, eq[0], (9, 10)), hub) == "SR"
    print("Bicyclo[1.1.1]pentane, 40,320 relevant input orders: SR only")


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    check_propellane()
    check_bcp()
