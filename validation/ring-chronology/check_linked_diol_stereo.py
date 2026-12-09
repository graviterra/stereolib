"""Replay the diol parity and certify the mirror relationship of the two deposited models.

Uses exact arithmetic on both SDF and full-precision XYZ decimal coordinates
for the continuous mirror path. Geometric paths model connected configurations,
without constraints on electronic energies or bond distortions.
"""

import random
import sys
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

from rdkit import Chem

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import alkene_ring_linking as alkene
import linked_diol_stereo as diol
from check_whitehead_cleavage_embedding import cycle_edges, verify

DATA = ROOT / "docs/papers/data"


def mirror(v):
    return (v[0], -v[1], v[2])


def calibration():
    """Enumerate both faces, either matching and both choices of syn face."""
    p, q = (0, 0, 0), (2, 0, 0)
    for match, face, mode in product((1, -1), repeat=3):
        left = ((-1, 1, 0), (-1, -1, 0))
        right = ((3, match, 0), (3, -match, 0))
        h = diol.tetra_sign(q, *left, (0, 0, face))
        k = diol.tetra_sign(p, *right, (2, 0, face * mode))
        assert h * k == -match * mode


def exact_coords(base, fmt):
    if fmt == "xyz":
        lines = base.with_suffix(".xyz").read_text().splitlines()
        assert len(lines) == int(lines[0]) + 2
        rows = [line.split() for line in lines[2:]]
    else:
        lines = base.with_suffix(".sdf").read_text().splitlines()
        count = int(lines[3][:3])
        rows = [
            [line[31:34].strip(), *(line[i : i + 10].strip() for i in (0, 10, 20))]
            for line in lines[4 : 4 + count]
        ]
    elements = [symbol for symbol, *_ in rows if symbol != "H"]
    assert elements == ["C"] * 32 + (["O", "O"] if "diol" in base.name else [])
    return [tuple(map(Fraction, row[1:])) for row in rows if row[0] != "H"]


def certify_junction(start, end, root, ligands):
    """Each coefficient of each oriented volume has the required strict sign.

    For affine edge motions each determinant is a cubic in the Bernstein basis.
    The coefficients here include the positive binomial factors. Substituting
    the junction center for each ligand in turn proves strict containment
    throughout via the four positive barycentric coordinates.
    """
    expected = diol.tetra_sign(*(start[i] for i in ligands))
    for ids in [ligands, *(ligands[:i] + (root,) + ligands[i + 1 :] for i in range(4))]:
        rows = [
            tuple(alkene.sub(points[i], points[ids[-1]]) for i in ids[:3])
            for points in (start, end)
        ]
        coefficients = [0] * 4
        for endpoint in product((0, 1), repeat=3):
            a, b, c = (rows[e][i] for i, e in enumerate(endpoint))
            coefficients[sum(endpoint)] += alkene.dot(a, alkene.cross(b, c))
        assert all(expected * v > 0 for v in coefficients)


def checked_motions(bases, products, parent):
    l, r, o, s = diol.rings_and_oxygens(products[0])
    assert (l, r, o, s) == diol.rings_and_oxygens(products[1])
    assert (l, r) == alkene.rings(parent)
    p, q = l[0], r[0]
    backbone = cycle_edges([l, r]) | {(p, q)}
    molecule = backbone | {(p, o), (q, s)}
    perm = list(range(34))
    for j, i in enumerate(l):
        perm[i] = l[-j]
    for fmt in ("sdf", "xyz"):
        raw = [exact_coords(f, fmt) for f in bases]
        den = lcm(*(v.denominator for coords in raw for pt in coords for v in pt))
        a, syn, anti = [
            [tuple(int(v * den) for v in pt) for pt in coords] for coords in raw
        ]
        for endpoint in (syn, anti):
            assert verify(a, endpoint, backbone) == 528
        reflected_anti = [mirror(anti[i]) for i in perm]
        assert verify(syn, reflected_anti, molecule) == 595
        certify_junction(syn, reflected_anti, p, (q, l[1], l[-1], o))
        certify_junction(syn, reflected_anti, q, (p, r[1], r[-1], s))


def main():
    calibration()
    bases = [
        DATA / "alkene-linked-rings/linked-16",
        *(DATA / f"alkene-link-types/{m}-diol-16" for m in ("syn", "anti")),
    ]
    parent, *products = [
        Chem.SDMolSupplier(str(f.with_suffix(".sdf")), removeHs=False)[0] for f in bases
    ]
    j = alkene.read(parent).signed_link
    assert j == -1
    smiles = []
    for m, expected in zip(products, (-j, j), strict=True):
        result = diol.read(m)
        assert result.ring_sizes == (16, 16) and result.signed_link == expected
        copy = Chem.RemoveHs(m)
        assert diol.read(copy) == result
        smiles.append(Chem.MolToSmiles(copy, isomericSmiles=True))
        for seed in range(24):
            ids = list(range(copy.GetNumAtoms()))
            random.Random(seed).shuffle(ids)
            renumbered = Chem.RenumberAtoms(copy, ids)
            assert diol.read(renumbered) == result
            coords = renumbered.GetConformer()
            for i in range(len(ids)):
                coords.SetAtomPosition(i, mirror(coords.GetAtomPosition(i)))
            assert diol.read(renumbered).signed_link == -expected
    assert smiles[0] == smiles[1]
    for test in (
        lambda: diol.read(parent),
        lambda: diol.tetra_sign((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)),
        lambda: diol.junction_sign(
            (2, 2, 2), ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
        ),
    ):
        try:
            test()
        except ValueError:
            pass
        else:
            raise AssertionError("invalid input accepted")
    checked_motions(bases, list(map(Chem.RemoveHs, products)), Chem.RemoveHs(parent))
    print(
        "Parent J = -1, syn K = +1, anti K = -1. 48 renumberings and 48 mirrors passed."
    )
    print(
        "Syn to reflected anti: 595 bond pairs, both tetrahedra retained for the full path."
    )
    print(
        "Parent to both product backbones: 528 bond pairs each. Repeated on SDF and XYZ."
    )


if __name__ == "__main__":
    main()
