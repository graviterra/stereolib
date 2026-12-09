"""Cross-check the four-word rule, port-swap orbits and the two deposited 3D stereographs."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

import numpy as np
from rdkit import Chem, rdBase
from check_crosslinked_span_widths import descriptor, specimen

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from balanced_cage_stereo import Reading, classify, read_coordinates


def check_patterns():
    for width in range(1, 5):
        words = tuple(product((0, 1), repeat=width))
        plates = [specimen(width + 1, width + 1, 3, 4, face) for face in (False, True)]
        counts = Counter()
        for a, b, c, d in product(words, repeat=4):
            matrix = ((a, b), (c, d))
            swaps_one = (a, b, c, d) in ((c, d, a, b), (b, a, d, c))
            swaps_both = (a, b, c, d) == (d, c, b, a)
            kind = "exchangeable" if swaps_one else "coupled" if swaps_both else "ranked"
            for face, (base, _, arcs) in zip((False, True), plates, strict=True):
                reading = classify(matrix, face)
                assert reading.kind == kind
                mol = Chem.Mol(base)
                for (i, j), path in arcs.items():
                    for k, heavy in zip(path[1:-1], matrix[i][j], strict=True):
                        if heavy:
                            mol.GetAtomWithIdx(k).SetIsotope(13)
                assert descriptor(mol) == reading.isotope_ez, (matrix, face, reading)
                if face:
                    counts[kind] += 1
        q = len(words)
        assert counts == {"ranked": q**4 - 3*q*q + 2*q,
                          "coupled": q*(q-1), "exchangeable": 2*q*q - q}
        print(f"{width} interior sites per arc, both frames: {counts}", flush=True)


def check_junction_configurations():
    for signs in product((False, True), repeat=4):
        readings, strings = [], []
        for face in (False, True):
            mol, _, arcs = specimen(3, 3, 5, 6, face)
            for pair in ((0, 0), (1, 1)):
                mol.GetAtomWithIdx(arcs[pair][1]).SetIsotope(13)
            for idx, sign in enumerate(signs, 2):
                hand = Chem.ChiralType.CHI_TETRAHEDRAL_CCW if sign else Chem.ChiralType.CHI_TETRAHEDRAL_CW
                mol.GetAtomWithIdx(idx).SetChiralTag(hand)
            Chem.SetDoubleBondNeighborDirections(mol)
            readings.append(descriptor(mol))
            strings.append(Chem.MolToSmiles(mol))
        preserves_swap = signs[0] != signs[1] and signs[2] != signs[3]
        if preserves_swap:
            assert readings == [None, None], signs
        else:
            assert set(readings) == {"E", "Z"}, signs
        assert (strings[0] == strings[1]) == preserves_swap, signs


def check_mirrors():
    directory = ROOT / "docs/papers/data/coupled-isotope-cage"
    keys = {}
    for face in ("cis", "trans"):
        source = Chem.SDMolSupplier(str(directory / (face + ".sdf")), removeHs=False)[0]
        for labelled, reflected in product((False, True), repeat=2):
            mol = Chem.Mol(source)
            if not labelled:
                for atom in mol.GetAtoms():
                    atom.SetIsotope(0)
            if reflected:
                conf = mol.GetConformer()
                for i in range(mol.GetNumAtoms()):
                    point = conf.GetAtomPosition(i)
                    conf.SetAtomPosition(i, (-point.x, point.y, point.z))
            Chem.RemoveStereochemistry(mol)
            Chem.AssignStereochemistryFrom3D(mol)
            if labelled:
                assert read_coordinates(mol) == Reading("coupled", heavier_arc_pairing=face)
            keys[labelled, face, reflected] = Chem.MolToInchiKey(mol)
    assert keys[False, "cis", False] != keys[False, "trans", False]
    for face, opposite in (("cis", "trans"), ("trans", "cis")):
        assert keys[False, face, False] == keys[False, opposite, True]
    assert len({key for (labelled, _, _), key in keys.items() if labelled}) == 4


def check_collision():
    smiles = []
    direct_keys = []
    inchi_round_trips = []
    junction_signs = []
    rng = Random(1977)
    for name, same_side in (("cis", True), ("trans", False)):
        file = ROOT / "docs/papers/data/coupled-isotope-cage" / (name + ".sdf")
        mol = Chem.SDMolSupplier(str(file), removeHs=False)[0]
        assert mol.GetNumAtoms() == 88
        inchi = Chem.MolToInchi(mol)
        direct_keys.append(Chem.InchiToInchiKey(inchi))
        inchi_round_trips.append(Chem.MolToInchiKey(Chem.MolFromInchi(inchi)))
        expected = Reading("coupled", heavier_arc_pairing=name)
        assert read_coordinates(mol) == expected
        for _ in range(12):
            order = list(range(88))
            rng.shuffle(order)
            shuffled = Chem.RenumberAtoms(mol, order)
            assert read_coordinates(shuffled) == expected
            assert Chem.MolToInchiKey(shuffled) == direct_keys[-1]
        xyz = mol.GetConformer().GetPositions()
        signs = []
        for i in range(2, 6):
            neighbors = sorted(atom.GetIdx() for atom in mol.GetAtomWithIdx(i).GetNeighbors())
            tetra = xyz[neighbors]
            volume = np.linalg.det(tetra[:3] - tetra[3])
            assert abs(volume) > 1
            signs.append(volume > 0)
        junction_signs.append(signs)
        bare = Chem.RemoveHs(mol)
        direct_smiles = Chem.MolToSmiles(bare, isomericSmiles=True)
        _, tails, arcs = specimen(3, 3, 5, 6, same_side)
        # Do not let a cleared bond flag explain an absent descriptor.
        axis = bare.GetBondBetweenAtoms(0, 1)
        axis.SetStereoAtoms(tails[0][0][1], tails[1][0][1])
        axis.SetStereo(Chem.BondStereo.STEREOCIS if same_side else Chem.BondStereo.STEREOTRANS)
        Chem.SetDoubleBondNeighborDirections(bare)
        assert descriptor(bare) is None
        smiles.append(Chem.MolToSmiles(bare))
        assert smiles[-1] == direct_smiles
        assert Chem.MolToInchiKey(bare) == direct_keys[-1]
        # Keep coordinates and graph fixed while exercising all three reader outcomes.
        for atom in bare.GetAtoms():
            atom.SetIsotope(0)
        assert read_coordinates(bare) == Reading("exchangeable")
        bare.GetAtomWithIdx(arcs[0, 0][1]).SetIsotope(13)
        assert read_coordinates(bare) == Reading("ranked", isotope_ez="Z" if same_side else "E")
        bare.GetAtomWithIdx(tails[0][0][1]).SetIsotope(13)
        try:
            read_coordinates(bare)
        except ValueError as error:
            assert "outside arc interiors" in str(error)
        else:
            raise AssertionError("unsupported tail label accepted")
    assert junction_signs[0] == junction_signs[1]
    assert smiles[0] == smiles[1]
    assert direct_keys == ["GVNUCUFAMVUEQK-BCLFTFELSA-N", "GVNUCUFAMVUEQK-BRTQYPIESA-N"]
    print("Matching junction hands, one canonical isomeric SMILES:", smiles[0])
    print("Direct InChIKeys:", *direct_keys)
    round_trip = Chem.MolToInchiKey(Chem.MolFromSmiles(smiles[0]))
    assert round_trip == "GVNUCUFAMVUEQK-XTQSROKLSA-N"
    assert inchi_round_trips == [round_trip, round_trip]
    print("Key after reading the shared SMILES:", round_trip)


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    check_collision()
    check_mirrors()
    check_junction_configurations()
    check_patterns()
