"""Compare geometric cubane mirrors with and without reversing the ligand hands.

The molecule has five unsubstituted cubane CH groups, one cage fluorine, and
two 1-fluoroethyl groups of opposite hand. The control reflects the scaffold
while preserving both arm configurations. All graph comparisons retain the
tetrahedral frames of the scaffold.
"""

import argparse
import csv
from collections import Counter
from itertools import permutations
from pathlib import Path
from random import Random

import numpy as np
from check_cubane_isotope_chirality import (
    CCW,
    CW,
    SINGLE,
    distances,
    inversion_parity,
    native_id,
)
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdinchi, rdMolDescriptors

CASES = {"U": (0, 0, 0, 1, 2, 0, 0, 3), "V": (0, 0, 0, 0, 0, 1, 2, 3)}
MIRROR = (0, 2, 1, 3)  # cage H, S-1-fluoroethyl, R-1-fluoroethyl, cage F


def build(word, reflect):
    mol = Chem.RWMol()
    points = []

    def add(number, point):
        idx = mol.AddAtom(Chem.Atom(number))
        points.append(point)
        return idx

    for x in range(8):
        add(6, 0.8 * np.array([2 * ((x >> i) & 1) - 1 for i in range(3)]))
    for x in range(8):
        for i in range(3):
            y = x ^ (1 << i)
            if x < y:
                mol.AddBond(x, y, SINGLE)

    for x, label in enumerate(word):
        if not label:
            continue
        direction = points[x] / np.linalg.norm(points[x])
        tangent = np.array([-direction[1], direction[0], 0])
        tangent /= np.linalg.norm(tangent)
        normal = np.cross(direction, tangent)
        root = add(9 if label == 3 else 6, points[x] + 1.5 * direction)
        mol.AddBond(x, root, SINGLE)
        if label == 3:
            continue
        fluorine = add(9, points[root] + 0.46 * direction + 1.23 * tangent)
        methyl = add(
            6,
            points[root]
            + 0.5 * direction
            - 0.69 * tangent
            + (1 if label == 1 else -1) * 1.16 * normal,
        )
        mol.AddBond(root, fluorine, SINGLE)
        mol.AddBond(root, methyl, SINGLE)

    conf = Chem.Conformer(len(points))
    conf.Set3D(True)
    for i, (x, y, z) in enumerate(points):
        conf.SetAtomPosition(i, (-x if reflect else x, y, z))
    Chem.SanitizeMol(mol)
    mol.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
    return mol.GetMol()


def signed_frame(atom, frame):
    """RDKit orders the virtual hydrogen last in a degree-three tetrahedral tag."""
    neighbours = [a.GetIdx() for a in atom.GetNeighbors()]
    if len(neighbours) == 3:
        assert atom.GetTotalNumHs() == 1
        neighbours.append(None)
    assert (
        len(neighbours) == 4
        and set(neighbours) == set(frame)
        and atom.GetChiralTag() in (CW, CCW)
    )
    return int(atom.GetChiralTag() == CW) ^ inversion_parity(
        [neighbours.index(i) for i in frame]
    )


def read_words(mol):
    """Recover the arm configurations and intrinsic cube charts without atom maps."""
    assert (
        mol.GetNumAtoms() == 15
        and mol.GetNumBonds() == 19
        and len(Chem.GetMolFrags(mol)) == 1
    )
    atoms = tuple(mol.GetAtoms())
    assert all(
        not a.GetAtomMapNum()
        and not a.GetFormalCharge()
        and not a.GetNumRadicalElectrons()
        and not a.GetIsotope()
        for a in atoms
    )
    assert all(b.GetBondType() == SINGLE for b in mol.GetBonds())
    assert rdMolDescriptors.CalcMolFormula(mol) == "C12H13F3"
    for a in atoms:
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    cage = {a.GetIdx() for a in atoms if a.IsInRing()}
    assert len(cage) == 8 and all(atoms[v].GetAtomicNum() == 6 for v in cage)
    edges = {}
    outside = {}
    labels = {}
    used = set(cage)
    local_signs = {}
    for v in cage:
        neighbours = {a.GetIdx() for a in atoms[v].GetNeighbors()}
        edges[v] = neighbours & cage
        assert len(edges[v]) == 3
        exo = tuple(neighbours - cage)
        outside[v] = exo[0] if exo else None
        if not exo:
            labels[v] = 0
            continue
        (root,) = exo
        assert root not in used
        used.add(root)
        a = atoms[root]
        if a.GetAtomicNum() == 9:
            assert a.GetDegree() == 1
            labels[v] = 3
            continue
        assert a.GetAtomicNum() == 6 and a.GetDegree() == 3
        others = sorted(
            (n for n in a.GetNeighbors() if n.GetIdx() != v),
            key=lambda n: n.GetAtomicNum(),
        )
        me, f = others
        assert (
            me.GetAtomicNum(),
            me.GetTotalNumHs(),
            f.GetAtomicNum(),
            f.GetDegree(),
        ) == (6, 3, 9, 1)
        assert not used.intersection([me.GetIdx(), f.GetIdx()])
        used.update([me.GetIdx(), f.GetIdx()])
        # Absolute rank here: F > cubyl C > methyl C > H. The neighbours
        # one shell farther on the cubyl carbon are C,C,C, versus H,H,H.
        cip = a.GetProp("_CIPCode")
        labels[v] = {"S": 1, "R": 2}[cip]
        local_signs[cip] = signed_frame(a, [f.GetIdx(), v, me.GetIdx(), None])
    assert used == set(range(len(atoms))) and Counter(labels.values()) == {
        0: 5,
        1: 1,
        2: 1,
        3: 1,
    }
    assert local_signs == {"S": 0, "R": 1}
    assert sum(a.GetChiralTag() in (CW, CCW) for a in atoms) == 10
    lengths = {v: distances(edges, v) for v in cage}
    charts = []
    for origin in cage:
        for basis in permutations(edges[origin]):
            chart = {}
            for v in cage:
                x = sum(
                    (lengths[n][v] < lengths[origin][v]) << i
                    for i, n in enumerate(basis)
                )
                assert x not in chart and x.bit_count() == lengths[origin][v]
                chart[x] = v
            signs = set()
            for x, v in chart.items():
                frame = [chart[x ^ (1 << i)] for i in range(3)]
                assert set(frame) == edges[v]
                signs.add(
                    signed_frame(atoms[v], frame + [outside[v]]) ^ (x.bit_count() % 2)
                )
            (hand,) = signs
            charts.append((hand, tuple(labels[chart[x]] for x in range(8))))
    assert len(charts) == 48
    return sorted(charts), labels


def improper_maps(word, mirror_arms):
    count = 0
    for axes in permutations(range(3)):
        for delta in range(8):
            if (inversion_parity(axes) + delta.bit_count()) % 2 == 0:
                continue
            image = [
                delta ^ sum(((x >> i) & 1) << axes[i] for i in range(3))
                for x in range(8)
            ]
            count += all(
                word[y] == (MIRROR[word[x]] if mirror_arms else word[x])
                for x, y in enumerate(image)
            )
    return count


def verify(mol, word):
    frames, labels = read_words(mol)
    assert tuple(labels[x] for x in range(8)) == word
    identifier = native_id(mol)
    smiles = Chem.MolToSmiles(mol)
    sdf = Chem.MolToV3KMolBlock(mol) + "$$$$\n"
    order = list(range(mol.GetNumAtoms()))
    Random(407).shuffle(order)
    shuffled = Chem.RenumberAtoms(mol, order)
    from_id, code, message, _ = rdinchi.InchiToMol(identifier)
    assert code == 0 and not message
    reread = Chem.MolFromMolBlock(sdf)
    geometry = Chem.Mol(reread)
    Chem.RemoveStereochemistry(geometry)
    Chem.AssignStereochemistryFrom3D(geometry, replaceExistingTags=True)
    for m in (
        shuffled,
        reread,
        geometry,
        from_id,
        Chem.MolFromSmiles(smiles),
        Chem.MolFromSmiles(Chem.MolToSmiles(shuffled)),
        Chem.MolFromMolBlock(Chem.MolToV3KMolBlock(shuffled)),
    ):
        assert (
            m is not None and read_words(m)[0] == frames and native_id(m) == identifier
        )
    return frames, identifier, smiles, sdf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}")
    rows = []
    for case, word in CASES.items():
        flipped = tuple(MIRROR[c] for c in word)
        source = verify(build(word, False), word)
        whole = verify(build(word, True), flipped)
        # Prepare the opposite arm hands, then reflect all coordinates. The
        # resulting comparison reverses the cage while retaining original arms.
        frozen = verify(build(flipped, True), word)
        scalar_count, actual_count = (
            improper_maps(word, flip) for flip in (False, True)
        )
        assert (scalar_count, actual_count) == ({"U": (1, 0), "V": (0, 1)}[case])
        for model, count in ((whole, actual_count), (frozen, scalar_count)):
            for i in (0, 1, 2):
                assert (source[i] == model[i]) == bool(count)
        print(
            f"{case}: opposite label hands S,R; scalar mirror maps {scalar_count}, physical mirror maps {actual_count}"
        )
        rows.append(
            (
                case,
                "".join(map(str, word)),
                scalar_count,
                actual_count,
                source[1],
                whole[1],
                frozen[1],
            )
        )
        if args.export:
            for name, record in (
                ("source", source),
                ("geometric-mirror", whole),
                ("frozen-arms", frozen),
            ):
                (args.export / f"{case}-{name}.smi").write_text(record[2] + "\n")
                (args.export / f"{case}-{name}.sdf").write_text(record[3])
    if args.export:
        with (args.export / "mirror-readback.tsv").open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(
                (
                    "case",
                    "vertex_word",
                    "improper_fixed_arm_maps",
                    "improper_real_mirror_maps",
                    "source_inchi",
                    "geometric_mirror_inchi",
                    "fixed_arm_mirror_inchi",
                )
            )
            writer.writerows(rows)


if __name__ == "__main__":
    main()
