"""Replay the stretching assignments and single 13C edits at the two middle-ring sites."""

import gzip
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/alkene-triple-link"
BONDS = np.array([[18, 32], [42, 56]])  # zero-based C19=C33 and C43=C57
MASS = {1: 1.00794075, 6: 12.01073590, 8: 15.99940492}  # xTB 6.7.1
C13 = 13.00335483507
CM = 219474.63067 / np.sqrt(1822.888486209)
# For each unlabeled/13C33/13C43 structure, list wavenumbers by bond identity.
EXPECTED = {
    "negative": [(1660.7986, 1662.5852), (1631.3633, 1662.5584), (1660.8292, 1633.7076)],
    "positive": [(1638.2876, 1665.4319), (1609.4282, 1665.4303), (1638.3682, 1636.7098)],
    "unlink": [(1705.5896, 1697.7950), (1673.5934, 1697.7955), (1705.5893, 1667.2691)],
}


def read_g98(path):
    with gzip.open(path, "rt") as src:
        lines = src.read().splitlines()
    start = next(i for i, row in enumerate(lines) if "Standard orientation:" in row) + 5
    end = next(i for i in range(start, len(lines)) if "---" in lines[i])
    geom = np.array([row.split() for row in lines[start:end]], dtype=float)
    numbers = geom[:, 1].astype(int)
    n = len(geom)
    assert n == 204 and np.array_equal(geom[:, 0], np.arange(1, n + 1))
    frequencies, vectors = [], []
    for i, row in enumerate(lines):
        if not row.startswith(" Frequencies --"):
            continue
        ids = list(map(int, lines[i - 2].split()))
        first = len(frequencies) + 1
        assert ids == list(range(first, first + 3))
        frequencies.extend(map(float, row.split("--")[1].split()))
        assert lines[i + 6].split()[:2] == ["Atom", "AN"]
        block = np.array([s.split() for s in lines[i + 7:i + 7 + n]], dtype=float)
        assert np.array_equal(block[:, 0], geom[:, 0]) and np.array_equal(block[:, 1], numbers)
        vectors.extend(block[:, 2:].reshape(n, 3, 3).transpose(1, 0, 2))
    assert len(frequencies) == 3 * n - 6
    return numbers, geom[:, 3:], np.array(frequencies), np.array(vectors)


def projections(q, xyz, m):
    """Overlap of each unit mass-weighted mode with normalized bond-length gradients."""
    result = []
    for i, j in BONDS:
        axis = xyz[j] - xyz[i]
        axis /= np.linalg.norm(axis)
        delta = q[:, j] / np.sqrt(m[j]) - q[:, i] / np.sqrt(m[i])
        result.append((delta @ axis) / np.sqrt(1 / m[i] + 1 / m[j]))
    return np.column_stack(result)


def replay(state):
    prefix = DATA / f"diether-{state}-24"
    z, xyz, freq, q = read_g98(prefix.with_suffix(".g98.out.gz"))
    n = len(z)
    masses = np.array([MASS[i] for i in z])
    assert dict(zip(*np.unique(z, return_counts=True))) == {1: 132, 6: 70, 8: 2}
    # Check atom order and double bond identities against the SDF and saved final geometry.
    sdf = prefix.with_suffix(".sdf").read_text().splitlines()
    assert int(sdf[3][:3]) == n and "V2000" in sdf[3]
    bonds = [tuple(sorted((int(r[:3])-1, int(r[3:6])-1))) for r in
             sdf[4+n:4+n+int(sdf[3][3:6])] if int(r[6:9]) == 2]
    assert sorted(bonds) == [tuple(b) for b in BONDS]
    reference = [r.split() for r in prefix.with_suffix(".xyz").read_text().splitlines()[2:]]
    symbols = [{1: "H", 6: "C", 8: "O"}[i] for i in z]
    assert [r[0] for r in reference] == [s[31:34].strip() for s in sdf[4:4+n]] == symbols
    aligned = np.array([r[1:] for r in reference], dtype=float)
    aligned -= aligned.mean(axis=0)
    centered = xyz - xyz.mean(axis=0)
    u, _, vt = np.linalg.svd(centered.T @ aligned)
    assert np.linalg.det(u @ vt) > 0 and np.max(abs(centered @ u @ vt - aligned)) < 3e-6

    p = projections(q, xyz, masses)
    parent = np.array([479, 480]) - 7  # g98 omits the first six external modes
    rest = np.ones(len(freq), dtype=bool)
    rest[parent] = False
    assert np.array_equal(np.sort(np.argsort((p**2).sum(axis=1))[-2:]), parent)
    # Each printed component has uncertainty ±0.005; the unit gradient has ≤6 entries.
    eps = 0.013  # exceeds sqrt(6)*0.005, including 6-decimal coordinate rounding
    assert np.min((np.maximum(0, abs(p[parent])-eps)**2).sum(axis=1)) > 0.88
    assert np.max(((abs(p[rest])+eps)**2).sum(axis=1)) < 0.018
    spectrum = [r.split() for r in prefix.with_suffix(".vibspectrum").read_text().splitlines()]
    bands = [r for r in spectrum if r and r[0] in {"479", "480"}]
    assert [r[0] for r in bands] == ["479", "480"]
    assert np.max(abs(np.array([float(r[2]) for r in bands]) - freq[parent])) < 0.0051
    print(f"{state}: parent cm^-1, km/mol, squared C19=C33 and C43=C57 projections")
    for k, row in zip(parent, bands):
        print(f"  {k+7}: {freq[k]:.4f}, {float(row[3]):.5f}, {p[k,0]**2:.4f}, {p[k,1]**2:.4f}")

    with gzip.open(prefix.with_suffix(".hessian.gz"), "rt") as src:
        assert src.readline().strip() == "$hessian"
        h = np.fromstring(src.read(), sep=" ").reshape(3*n, 3*n)
    assert np.array_equal(h, h.T)
    for mark, expected in zip((None, 33, 43), EXPECTED[state]):
        m = masses.copy()
        if mark:
            assert z[mark-1] == 6
            m[mark-1] = C13
        w = np.repeat(1/np.sqrt(m), 3)
        ev, v = np.linalg.eigh(w[:, None]*h*w)
        nu = np.sign(ev)*np.sqrt(abs(ev))*CM
        vectors = v.T.reshape(3*n, n, 3)
        scores = projections(vectors, xyz, m)**2
        winners = np.argmax(scores, axis=0)
        assert len(set(winners)) == 2 and min(scores[winners, np.arange(2)]) > 0.84
        assert set(np.argsort(scores.sum(axis=1))[-2:]) == set(winners)
        assert np.max(abs(nu[winners]-expected)) < 0.00011, (state, mark, nu[winners])
        if mark is None:
            assert np.max(abs(nu[6:]-freq)) < 0.001
            # Finite precision printed mode vectors permit an arbitrary overall sign.
            for k in parent:
                v0 = q[k].ravel()
                assert abs(v0 @ vectors[k+6].ravel()) / np.linalg.norm(v0) > 0.995
        f1, f2 = nu[winners]
        print(f"  13C {mark or 'none'}: {f1:.4f}, {f2:.4f}; gap {abs(f2-f1):.4f} cm^-1")


if __name__ == "__main__":
    for name in EXPECTED:
        replay(name)
