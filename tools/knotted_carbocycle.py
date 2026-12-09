"""Generate a carbon ring on the ten-row Knot Atlas arc presentation of 8_17."""

import argparse
from pathlib import Path

import numpy as np
from rdkit import Chem
from rdkit.Chem import AllChem

ROWS = [
    (7, 10),
    (9, 2),
    (10, 4),
    (3, 5),
    (4, 8),
    (6, 9),
    (5, 1),
    (2, 7),
    (1, 6),
    (8, 3),
]


def grid():
    vertices = []
    i = 0
    visited = set()

    def point(x, y, z):
        return np.array((2.7 * x, 2.7 * (y + 1), z))

    while i not in visited:
        visited.add(i)
        a, b = ROWS[i]
        (j,) = [k for k, (c, _) in enumerate(ROWS) if c == b]
        sign = np.sign(j - i)
        ramp = min(0.65, abs(j - i) / 2)
        vertices.extend(
            [point(a, i, 0), point(b, i, 0), point(b, i + sign * ramp, 3.5)]
        )
        if abs(j - i) > 2 * ramp:
            vertices.append(point(b, j - sign * ramp, 3.5))
        i = j
    assert i == 0 and len(visited) == len(ROWS)
    points = []
    for a, b in zip(vertices, np.roll(vertices, -1, axis=0)):
        count = max(1, round(np.linalg.norm(b - a) / 1.27))
        points.extend(a + (b - a) * k / count for k in range(count))
    return np.array(points)


def carbon_ring(n):
    m = Chem.RWMol()
    for _ in range(n):
        m.AddAtom(Chem.Atom(6))
    for i in range(n):
        m.AddBond(i, (i + 1) % n, Chem.BondType.SINGLE)
    mol = m.GetMol()
    Chem.SanitizeMol(mol)
    return mol


def prepare(dest):
    """Write reproducible force-field starts. No quantum software is invoked."""
    dest.mkdir(parents=True, exist_ok=True)
    p = grid()
    n = len(p)
    mol = carbon_ring(n)
    c = Chem.Conformer(n)
    with (dest / "grid.xyz").open("w") as f:
        print(n, "oriented grid", sep="\n", file=f)
        for x, y, z in p:
            print(f"C {x:.9f} {y:.9f} {z:.9f}", file=f)
    for i in range(n):
        t = p[(i + 1) % n] - p[i - 1]
        t /= np.linalg.norm(t)
        v = np.cross(t, [0.31, 0.56, 0.77])
        v /= np.linalg.norm(v)
        c.SetAtomPosition(i, p[i] + v * 0.38 * (-1) ** i)
    mol.AddConformer(c)
    mol = Chem.AddHs(mol, addCoords=True)
    props = AllChem.MMFFGetMoleculeProperties(mol)
    for force in (100, 20, 4, 0):
        ff = AllChem.MMFFGetMoleculeForceField(mol, props)
        if force:
            for k in range(n):
                ff.MMFFAddPositionConstraint(k, 0.20, force)
        code = ff.Minimize(maxIts=5000, forceTol=1e-4, energyTol=1e-8)
        if code:
            raise RuntimeError("MMFF relaxation did not converge")
        if force in (4, 0):
            Chem.MolToXYZFile(mol, str(dest / f"mmff{force}.xyz"), precision=9)
        print(f"restraint {force}, MMFF94 energy {ff.CalcEnergy():.6f} kcal/mol")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    prepare(parser.parse_args().directory)
