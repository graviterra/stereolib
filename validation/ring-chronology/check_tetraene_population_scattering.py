"""Replay single-pose squared gyration radii and Debye intensities for both tetraene populations.

Run with RDKit and NumPy. Pass --sdf to select the rounded records produced
by check_tetraene_population_geometry.py --export. Each of the eight members
of each population has weight 1/8. Coordinates are in Å. Scattering amplitudes
are constant, with either unit carbon weights or C=6 and H=1. Debye intensities
include self terms and both orders of every pair, without normalization.
"""

import argparse
from itertools import product
from math import sqrt
from pathlib import Path

import numpy as np
from check_tetraene_population_geometry import (
    HEIGHT,
    N,
    add_hydrogens,
    graph,
    hydrogen_indices,
    levels,
    projection,
)
from rdkit import Chem

Q = 0.2  # inverse Å
SIGNS = tuple(product((-1, 1), repeat=4))


def constructed(mol):
    xy = [((a + b*sqrt(2))/100, (c + d*sqrt(2))/100) for a, b, c, d in projection()]
    poses = {}
    for signs in SIGNS:
        conf = Chem.Conformer(mol.GetNumAtoms())
        h = levels([int(s > 0) for s in signs])
        for i, ((x, y), z) in enumerate(zip(xy, h, strict=True)):
            conf.SetAtomPosition(i, (x, y, HEIGHT*z))
        add_hydrogens(mol, conf)
        poses[signs] = conf.GetPositions()
    return poses


def read_rounded(path, mol, reference):
    """Decode the four signs from carbon coordinates, independent of SDF annotations."""
    poses = {}
    for record in Chem.SDMolSupplier(str(path), removeHs=False):
        assert record is not None and record.GetNumAtoms() == mol.GetNumAtoms()
        assert [a.GetAtomicNum() for a in record.GetAtoms()] == [a.GetAtomicNum() for a in mol.GetAtoms()]
        xyz = record.GetConformer().GetPositions()
        signs = tuple(int(np.sign(xyz[i, 2])) for i in range(3, N, 4))
        assert signs in reference and signs not in poses
        assert np.max(np.abs(xyz - reference[signs])) <= 0.000050001
        poses[signs] = xyz
    assert poses.keys() == reference.keys()
    return poses


def check_local_reflections(poses, mol):
    """Flipping one junction reflects its atoms and exchanges the two H labels on each CH2."""
    positive = poses[(1, 1, 1, 1)]
    for signs, xyz in poses.items():
        for carbon in range(N):
            junction = ((carbon - 2) // 4) % 4
            side = signs[junction]
            hs = hydrogen_indices(mol, carbon)
            src = [carbon, *(reversed(hs) if side < 0 else hs)]
            expected = positive[src] * [1, 1, side]
            assert np.allclose(xyz[[carbon, *hs]], expected, atol=1e-10, rtol=0)


def statistics(poses, weights, label, rounded):
    # Rg² is the weighted central second moment, so only the z centroid varies.
    n = len(weights)
    positions = np.stack([poses[s][:n] for s in SIGNS])
    centroids = np.average(positions, weights=weights, axis=1)
    r2 = np.average(np.sum(positions**2, axis=2), weights=weights, axis=1)
    assert np.allclose(centroids[:, :2], centroids[0, :2], atol=1e-12, rtol=0)
    assert np.allclose(r2, r2[0], atol=1e-12, rtol=0)
    sign_sums = np.sum(SIGNS, axis=1)
    coefficient = centroids[-1, 2] / 4
    assert coefficient > 0 and np.allclose(centroids[:, 2], coefficient*sign_sums, atol=1e-12, rtol=0)
    rg2 = np.average(np.sum((positions - centroids[:, None, :])**2, axis=2), weights=weights, axis=1)
    even = np.prod(SIGNS, axis=1) == 1
    assert even.sum() == 8
    if n == N:
        # The rounded file has its own printed carbon step.
        h = positions[-1, 3, 2] if rounded else HEIGHT
        xy = positions[0, :, :2]
        rxy2 = np.sum((xy - xy.mean(axis=0))**2) / N
        assert np.allclose(rg2, rxy2 + h*h/2 - h*h*sign_sums**2/64, rtol=0, atol=1e-12)
        assert np.isclose(rg2[even].var(), 3*h**4/256, rtol=1e-11)
    # np.sinc(x) = sin(pi*x)/(pi*x), including its limit 1 at zero.
    distances = np.linalg.norm(positions[:, :, None, :] - positions[:, None, :, :], axis=3)
    intensities = np.sum(np.sinc(Q*distances/np.pi) * np.outer(weights, weights), axis=(1, 2))
    assert np.isclose(rg2[even].var(), 48*coefficient**4, rtol=1e-11)
    assert np.ptp(rg2[~even]) < 1e-11
    for name, values in (("Rg²", rg2), ("I(0.2)", intensities)):
        left, right = values[even], values[~even]
        assert np.isclose(left.mean(), right.mean(), rtol=0, atol=1e-10)
        gap = np.min(np.abs(left[:, None] - right))
        assert gap > 0.01 and left.var() > right.var() + 0.001
        print(f"{label} {name}: mean={left.mean():.10f}, variance even={left.var():.10g}, "
              f"odd={right.var():.10g}, minimum cross-population distance={gap:.10g}")
    print(f"{label} z-centroid per unit sign sum={coefficient:.10f} Å")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdf", type=Path, default=Path(__file__).resolve().parents[2] / "docs/papers/data/stereo-population/tetraene/structures.sdf")
    args = parser.parse_args()
    mol = graph()
    reference = constructed(mol)
    for source, poses in (("constructed", reference), ("rounded SDF", read_rounded(args.sdf, mol, reference))):
        check_local_reflections(poses, mol)
        for label, weights in (("C", np.ones(N)), ("C/H", np.array([a.GetAtomicNum() for a in mol.GetAtoms()]))):
            statistics(poses, weights, f"{source} {label}", source == "rounded SDF")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    main()
