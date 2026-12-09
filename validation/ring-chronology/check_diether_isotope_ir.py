"""Mass-edit the Cartesian Hessians of three E,E diethers and identify both bridge stretches."""

import gzip
from pathlib import Path

import numpy as np
from rdkit import Chem

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "docs/papers/data/alkene-triple-link"
MASSES = {"H": 1.00794075, "C": 12.01073590, "O": 15.99940492}  # Unmodified xTB reference in u
C13 = 13.00335483507
WAVENUMBER = 5140.48714  # sqrt(Eh / (bohr^2 u)) / (2 pi c), in inverse cm
# Frequencies listed by dominant bond, never by ascending eigenvalue.
EXPECTED = {
    "negative": (
        (1660.80, 1662.59),
        (1602.63, 1662.56),
        (1660.83, 1604.08),
        (1602.57, 1604.14),
    ),
    "positive": (
        (1638.29, 1665.43),
        (1584.42, 1665.43),
        (1638.30, 1606.82),
        (1584.41, 1606.84),
    ),
    "unlink": (
        (1705.59, 1697.80),
        (1642.21, 1697.80),
        (1705.59, 1635.12),
        (1642.21, 1635.12),
    ),
}


def frequencies(hessian, xyz, masses, axes):
    scale = np.repeat(1 / np.sqrt(masses), 3)
    eigenvalues, vectors = np.linalg.eigh(scale[:, None] * hessian * scale)
    scores = []
    for i, j in axes:
        normal = xyz[j] - xyz[i]
        normal /= np.linalg.norm(normal)
        gradient = (
            vectors[3 * j : 3 * j + 3] * scale[3 * j]
            - vectors[3 * i : 3 * i + 3] * scale[3 * i]
        ).T @ normal
        scores.append(gradient**2)
    winners = np.argmax(scores, axis=1)
    # Independently assign the two most strongly stretching modes, across all 3N eigenvectors.
    assert len(set(winners)) == 2 and set(winners) == set(
        np.argsort(np.sum(scores, axis=0))[-2:]
    )
    assert (
        min(scores[i][k] for i, k in enumerate(winners)) > 0.09
        and min(eigenvalues[winners]) > 0
    )
    return WAVENUMBER * np.sqrt(eigenvalues[winners])


def replay(tag):
    path = DATA / f"diether-{tag}-24"
    mol = Chem.SDMolSupplier(str(path.with_suffix(".sdf")), removeHs=False)[0]
    xyz = Chem.MolFromXYZFile(str(path.with_suffix(".xyz")))
    axes = sorted(
        tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx())))
        for b in mol.GetBonds()
        if b.GetBondType() == Chem.BondType.DOUBLE
    )
    assert axes == [(18, 32), (42, 56)]
    symbols = [a.GetSymbol() for a in xyz.GetAtoms()]
    assert symbols == [a.GetSymbol() for a in mol.GetAtoms()] and all(
        symbols[i] == "C" for ax in axes for i in ax
    )
    base = np.array([MASSES[s] for s in symbols])
    coords = xyz.GetConformer().GetPositions()
    text = gzip.decompress(path.with_suffix(".hessian.gz").read_bytes()).decode()
    header, values = text.split("\n", 1)
    assert header.strip() == "$hessian"
    hessian = np.fromstring(values, sep=" ").reshape(3 * len(base), -1)
    assert np.array_equal(hessian, hessian.T)
    for mark, expected in zip([(), axes[0], axes[1], axes[0] + axes[1]], EXPECTED[tag]):
        mass = base.copy()
        for i in mark:
            mass[i] = C13
        freq = frequencies(hessian, coords, mass, axes)
        assert np.max(abs(freq - expected)) < 0.015, (tag, mark, freq)
        if not mark:
            raw = [
                float(a[2])
                for row in path.with_suffix(".vibspectrum").read_text().splitlines()
                if (a := row.split()) and a[0] in {"479", "480"}
            ]
            assert len(raw) == 2 and np.max(abs(np.sort(freq) - raw)) < 0.015
        print(tag, tuple(i + 1 for i in mark), *(round(f, 2) for f in freq))


if __name__ == "__main__":
    for tag in EXPECTED:
        replay(tag)
