"""Read fresh C24 alkene assignments at two calibrated spacer endpoint depths."""

import argparse
import io
from collections import Counter
from itertools import product
from math import cos, dist, isclose, pi, sin, sqrt
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolTransforms


OUTPUT = Path(__file__).resolve().parents[2] / "docs/papers/data/polyene-symmetry-records"
COUNT = 24
AXES = tuple(range(1, COUNT, 6))
H = 3 * sqrt(3) / 4
UNIT = H / 2
LENGTHS = (1.5, 1.34, 1.5, 1.5, 1.5, 1.5)
MAGNITUDES = (2, 0, 2, 1, 2, 1)   # heights in UNIT
WORDS = {"".join(w) for w in product("ZE", repeat=4)}


def scaffold():
    mol = Chem.MolFromSmiles("C1C=CCCC" + "CC=CCCC" * 3 + "1")
    assert mol.GetNumAtoms() == mol.GetNumBonds() == COUNT
    edges = set()
    for i in range(COUNT):
        bond = mol.GetBondBetweenAtoms(i, (i + 1) % COUNT)
        assert bond.GetBondTypeAsDouble() == (2 if i in AXES else 1)
        assert bond.GetStereo() == Chem.BondStereo.STEREONONE
        if i in AXES:
            edges.add(frozenset((i, i + 1)))
    actions = mol.GetSubstructMatches(mol, uniquify=False, useChirality=False)
    induced = {tuple(frozenset((perm[i], perm[i + 1])) for i in AXES) for perm in actions}
    assert len(actions) == len(induced) == 8
    assert all(set(a) == edges for a in induced)
    return mol


def projection():
    xy = []
    x = y = 0.0
    turns = (0, 0, 0, pi / 8, pi / 4, 3 * pi / 8)
    for site in range(4):
        for length, mag, turn in zip(LENGTHS, MAGNITUDES, turns, strict=True):
            xy.append((x, y))
            span = sqrt(length ** 2 - (mag * UNIT) ** 2)
            angle = site * pi / 2 + turn
            x += span * cos(angle)
            y += span * sin(angle)
    assert dist((x, y), (0, 0)) < 1e-12 and len(set(xy)) == COUNT
    # Every vertex is on the left of every directed boundary segment.
    for i, (ax, ay) in enumerate(xy):
        bx, by = xy[(i + 1) % COUNT]
        assert all((bx - ax) * (cy - ay) - (by - ay) * (cx - ax) > -1e-10 for cx, cy in xy)
    for separation, cutoff in ((2, 2.065), (3, 2.737), (4, 3.815)):
        assert min(dist(xy[i], xy[j]) for j in range(COUNT) for i in range(j)
                   if min(j - i, COUNT - j + i) >= separation) > cutoff
    return xy


def spacer_choices(drift):
    return [steps for steps in product((-1, 1), (-2, 2), (-1, 1)) if sum(steps) == drift]


def lifts(drift):
    spacer_options = [spacer_choices(0)] * 3 + [spacer_choices(drift)]
    for arms in product((-2, 2), repeat=8):
        if sum(arms) + drift:
            continue
        for spacers in product(*spacer_options):
            steps = tuple(step for i in range(4)
                          for step in (arms[2 * i], 0, arms[2 * i + 1], *spacers[i]))
            levels = []
            level = 0
            for step in steps:
                levels.append(level)
                level += step
            assert level == 0
            yield tuple(levels)


def untagged_sdf(mol, xy, levels):
    mol = Chem.Mol(mol)
    conf = Chem.Conformer(COUNT)
    conf.Set3D(True)
    for i, ((x, y), k) in enumerate(zip(xy, levels, strict=True)):
        conf.SetAtomPosition(i, (x, y, k * UNIT))
    mol.AddConformer(conf)
    raw = Chem.MolToV3KMolBlock(mol) + "$$$$\n"
    # Drop RDKit's optional unspecified-double-bond flags before readback.
    for line in raw.splitlines():
        if "CFG=" in line:
            _, _, _, bond_type, a, b, cfg = line.split()
            assert (bond_type, cfg) == ("2", "CFG=2") and int(a) - 1 in AXES and int(b) == int(a) + 1
    raw = raw.replace(" CFG=2", "")
    assert "CFG=" not in raw and "COLLECTION" not in raw
    return raw


def read_pose(raw, xy, drift):
    assert "CFG=" not in raw and "COLLECTION" not in raw
    mol, = Chem.ForwardSDMolSupplier(io.BytesIO(raw.encode("ascii")), removeHs=False)
    assert mol is not None and mol.GetNumAtoms() == mol.GetNumBonds() == COUNT
    conf = mol.GetConformer()
    assert conf.Is3D()
    pos = [conf.GetAtomPosition(i) for i in range(COUNT)]
    for i, p in enumerate(pos):
        assert dist((p.x, p.y), xy[i]) < 1e-6
        bond = mol.GetBondBetweenAtoms(i, (i + 1) % COUNT)
        assert bond.GetBondTypeAsDouble() == (2 if i in AXES else 1)
        length = rdMolTransforms.GetBondLength(conf, i, (i + 1) % COUNT)
        assert isclose(length, LENGTHS[i % 6], abs_tol=2e-6)
    assert abs(pos[0].z) < 1e-6
    for i, target in enumerate((0, 0, 0, drift)):
        start, end = 6 * i + 3, (6 * i + 6) % COUNT
        net = pos[end].z - pos[start].z
        assert isclose(net, target * UNIT, abs_tol=2e-6)
        spacer_chord = (pos[end] - pos[start]).Length()
        expected_chord = 4.159518130 if target else 3.248321270
        assert isclose(spacer_chord, expected_chord, abs_tol=2e-6)
    Chem.RemoveStereochemistry(mol)
    assert all(b.GetStereo() == Chem.BondStereo.STEREONONE and not b.HasProp("_CIPCode")
               for b in mol.GetBonds())
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    word = "".join(mol.GetBondBetweenAtoms(i, i + 1).GetProp("_CIPCode") for i in AXES)
    for i, ch in zip(AXES, word, strict=True):
        phi = rdMolTransforms.GetDihedralDeg(conf, i - 1, i, i + 1, i + 2)
        assert isclose(abs(phi), 180 if ch == "E" else 0, abs_tol=1e-4)
    angles = [rdMolTransforms.GetAngleDeg(conf, (i - 1) % COUNT, i, (i + 1) % COUNT)
              for i in range(COUNT)]
    return word, min(angles), max(angles)


def check(mol, xy, drift, export):
    counts = Counter()
    seen = set()
    min_angle, max_angle = 180, 0
    example = None
    example_word = "ZZZZ" if drift == 0 else "EZZZ"
    for levels in lifts(drift):
        assert levels not in seen
        seen.add(levels)
        raw = untagged_sdf(mol, xy, levels)
        word, low, high = read_pose(raw, xy, drift)
        min_angle = min(min_angle, low)
        max_angle = max(max_angle, high)
        expected = "".join("E" if levels[a] - levels[a - 1] == levels[a + 2] - levels[a + 1]
                           else "Z" for a in AXES)
        assert word == expected
        counts[word] += 1
        if example is None and word == example_word:
            example = raw
    assert set(counts) == {w for w in WORDS if w.count("E") % 2 == (drift == 4)}
    expected_counts = {0: 256, 2: 128, 4: 96} if drift == 0 else {1: 64, 3: 48}
    assert all(number == expected_counts[w.count("E")] for w, number in counts.items())
    assert len(seen) == (1120 if drift == 0 else 448)
    assert example is not None
    path = OUTPUT / f"spacer-{'zero' if drift == 0 else 'plus-2h'}.sdf"
    if export:
        path.write_text(example)
    assert read_pose(path.read_text(), xy, drift)[0] == example_word
    print(f"Last spacer rise {drift}*(h/2), {len(seen)} distinct lifts, angles "
          f"{min_angle:.3f} to {max_angle:.3f} deg: {dict(sorted(counts.items()))}")
    return set(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate two untagged example poses")
    options = parser.parse_args()
    skeleton, xy = scaffold(), projection()
    print(f"RDKit {rdBase.rdkitVersion}, C24 coordinate-only V3000; 24 identical registered XY "
          "positions and common bond-length list in both conditions")
    even = check(skeleton, xy, 0, options.export)
    odd = check(skeleton, xy, 4, options.export)
    assert even.isdisjoint(odd) and even | odd == WORDS
