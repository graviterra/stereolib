"""Read a shuffled triene coordinate ensemble with one registered atom per pose.

Each V2000 record has an atom-map value of 1 at the designated saturated
carbon. The next atom in the registered walk is its vinyl neighbour. This is
an experimental registration convention. Coordinates share one depth axis.
The writer uses RDKit. The Open Babel reader can run in a separate interpreter.
"""

import argparse
from itertools import product
from math import cos, pi, sin, sqrt
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory


def write_record(path):
    from check_triene_coordinate_record import source_coordinates, triene_graph
    from rdkit import Chem

    rng = Random(121259)
    poses = source_coordinates()
    rng.shuffle(poses)
    blocks = []
    for points in poses:
        mol = triene_graph()
        frame = Chem.Conformer(12)
        frame.Set3D(True)
        for i, point in enumerate(points):
            frame.SetAtomPosition(i, point)
        mol.AddConformer(frame)
        Chem.AssignStereochemistryFrom3D(mol)
        mol.GetAtomWithIdx(0).SetAtomMapNum(1)
        order = list(range(12))
        rng.shuffle(order)
        block = Chem.MolToMolBlock(Chem.RenumberAtoms(mol, order))
        # Input evidence is the coordinates, single/double graph and one map.
        # No bond-direction fields, SD data tags or names encode the answer.
        lines = block.splitlines()
        assert not lines[0] and "V2000" in lines[3] and "3D" in lines[1]
        assert all(int(line[9:12]) == 0 for line in lines[16:28])
        assert lines[28:] == ["M  END"]
        blocks.append(block + "$$$$\n")
    path.write_text("".join(blocks), encoding="ascii")


def registration(neighbours, markers):
    assert len(neighbours) == 12 and len(markers) == 1
    (root,) = markers

    def vinyl(atom):
        return any(order == 2 for _, order in neighbours[atom])

    assert not vinyl(root)
    (second,) = [atom for atom, _ in neighbours[root] if vinyl(atom)]
    walk = [root, second]
    while len(walk) < 12:
        (following,) = [a for a, _ in neighbours[walk[-1]] if a != walk[-2]]
        assert following not in walk
        walk.append(following)
    for i, a in enumerate(walk):
        assert sorted(neighbours[a]) == sorted(
            [
                (walk[(i - 1) % 12], 2 if i % 4 == 2 else 1),
                (walk[(i + 1) % 12], 2 if i % 4 == 1 else 1),
            ]
        )
    return walk


def shoulder_steps(walk, coordinates):
    # Verify the shared horizontal frame and the anchored altitude.
    points = [coordinates[a] for a in walk]
    x = y = 0.0
    projected = []
    for side in range(6):
        for length in (0.75, 1.34, 0.75) if side % 2 == 0 else (1.5,):
            projected.append((x, y))
            x += length * cos(side * pi / 3)
            y += length * sin(side * pi / 3)
    for (x, y, _), (px, py) in zip(points, projected, strict=True):
        assert max(abs(x - px), abs(y - py)) < 0.000051
    level = sqrt(1.5**2 - 0.75**2)
    assert abs(points[0][2]) < 0.000051
    assert all(abs(z - round(z / level) * level) < 0.000051 for _, _, z in points)
    deltas = [points[(j + 1) % 12][2] - p[2] for j, p in enumerate(points)]
    assert all(abs(d) < 0.0002 for d in deltas[1::2])
    assert all(1.2988 < abs(d) < 1.2993 for d in deltas[::2])
    return tuple(1 if d > 0 else -1 for d in deltas[::2])


def read_rdkit(path):
    from rdkit import Chem, rdBase
    from rdkit.Chem import rdCIPLabeler

    records = []
    for mol in Chem.SDMolSupplier(str(path), removeHs=False):
        assert mol is not None and all(
            not a.HasQuery()
            and a.GetAtomicNum() == 6
            and a.GetIsotope() == 0
            and a.GetFormalCharge() == 0
            and a.GetNumRadicalElectrons() == 0
            for a in mol.GetAtoms()
        )
        assert not any(b.HasQuery() for b in mol.GetBonds())
        neighbours = [
            [(b.GetOtherAtomIdx(i), int(b.GetBondTypeAsDouble())) for b in a.GetBonds()]
            for i, a in enumerate(mol.GetAtoms())
        ]
        walk = registration(
            neighbours, [a.GetIdx() for a in mol.GetAtoms() if a.GetAtomMapNum()]
        )
        assert mol.GetAtomWithIdx(walk[0]).GetAtomMapNum() == 1
        for a in mol.GetAtoms():
            a.SetAtomMapNum(0)
        Chem.RemoveStereochemistry(mol)
        Chem.AssignStereochemistryFrom3D(mol)
        rdCIPLabeler.AssignCIPLabels(mol)
        word = "".join(
            mol.GetBondBetweenAtoms(walk[i], walk[i + 1]).GetProp("_CIPCode")
            for i in (1, 5, 9)
        )
        records.append((shoulder_steps(walk, mol.GetConformer().GetPositions()), word))
    return "RDKit " + rdBase.rdkitVersion, records


def read_babel(path):
    from openbabel import openbabel as ob

    converter = ob.OBConversion()
    assert converter.SetInFormat("sdf")
    mol = ob.OBMol()
    available = converter.ReadFile(mol, str(path))
    records = []
    while available:
        atoms = list(ob.OBMolAtomIter(mol))
        assert len(atoms) == 12 and all(
            a.GetAtomicNum() == 6 and a.GetIsotope() == 0 and a.GetFormalCharge() == 0
            for a in atoms
        )
        neighbours = [
            [
                (b.GetNbrAtom(a).GetIdx() - 1, b.GetBondOrder())
                for b in ob.OBAtomBondIter(a)
            ]
            for a in atoms
        ]
        markers = [i for i, a in enumerate(atoms) if a.HasData("Atom Class")]
        walk = registration(neighbours, markers)
        assert (
            ob.toPairInteger(atoms[walk[0]].GetData("Atom Class")).GetGenericValue()
            == 1
        )
        facade = ob.OBStereoFacade(mol)
        word = []
        for i in (1, 5, 9):
            bond = mol.GetBond(atoms[walk[i]], atoms[walk[i + 1]])
            assert facade.HasCisTransStereo(bond.GetId())
            stereo = facade.GetCisTransStereo(bond.GetId())
            assert stereo.GetConfig().specified
            ligands = (atoms[walk[i - 1]].GetId(), atoms[walk[i + 2]].GetId())
            trans, cis = stereo.IsTrans(*ligands), stereo.IsCis(*ligands)
            assert trans != cis
            word.append("E" if trans else "Z")
        records.append(
            (
                shoulder_steps(walk, [(a.GetX(), a.GetY(), a.GetZ()) for a in atoms]),
                "".join(word),
            )
        )
        mol = ob.OBMol()
        available = converter.Read(mol)
    return "Open Babel " + ob.OBReleaseVersion(), records


def verify(path, reader):
    assert all(
        line == "M  END"
        for line in path.read_text(encoding="ascii").splitlines()
        if line.startswith("M  ")
    )
    library, rows = reader(path)
    truth = {
        steps: "".join("E" if a == b else "Z" for a, b in zip(steps[::2], steps[1::2]))
        for steps in product((-1, 1), repeat=6)
        if sum(steps) == 0
    }
    assert len(rows) == len(truth) == 20 and dict(rows) == truth

    def answer(records, pattern):
        return {
            w
            for s, w in records
            if all(not r or r == v for r, v in zip(pattern, s, strict=True))
        }

    for pattern in product((-1, 0, 1), repeat=6):
        assert answer(rows, pattern) == answer(truth.items(), pattern)
    # Reassign the first pose's marker to the next equivalent methylene.
    # Coordinates, connectivity, marker count and ensemble parity survive.
    # A reader accepting this file would have lost the stated registration.
    lines = path.read_text(encoding="ascii").splitlines(keepends=True)
    atoms = lines[4:16]
    (root,) = [i for i, line in enumerate(atoms) if int(line[60:63]) == 1]
    neighbours = [[] for _ in atoms]
    for line in lines[16:28]:
        a, b, order = (int(line[i : i + 3]) for i in (0, 3, 6))
        neighbours[a - 1].append((b - 1, order))
        neighbours[b - 1].append((a - 1, order))
    shifted = registration(neighbours, [root])[4]
    for pos, mark in ((root, 0), (shifted, 1)):
        line = lines[pos + 4]
        lines[pos + 4] = line[:60] + f"{mark:3d}" + line[63:]
    with TemporaryDirectory() as directory:
        wrong = Path(directory) / "shifted-marker.sdf"
        wrong.write_text("".join(lines), encoding="ascii")
        try:
            reader(wrong)
        except AssertionError:
            pass
        else:
            raise AssertionError("Reassigned SDF marker accepted")
    print(
        f"{library}: 20 individually registered poses, 729 joint observations passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this replay.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument(
        "--write", action="store_true", help="write using RDKit before verification"
    )
    parser.add_argument("--reader", choices=("rdkit", "openbabel"), default="rdkit")
    args = parser.parse_args()
    if args.write:
        args.path.parent.mkdir(parents=True, exist_ok=True)
        write_record(args.path)
    verify(args.path, read_rdkit if args.reader == "rdkit" else read_babel)
