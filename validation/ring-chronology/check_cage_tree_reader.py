"""Compare physical-molecule results with the two closed orderings and count collisions."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random
import sys

from rdkit import Chem

from check_cage_tree_rankings import grouped_key, label, molecule

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read, read_smiles


def classes():
    current = ("0", "1")
    for depth in range(5):
        yield depth, current
        current = tuple(b + a for a, b in combinations_with_replacement(sorted(current), 2))


def counts():
    expected = [(1, 0, 0), (3, 0, 0), (14, 0, 1), (178, 10, 22), (20580, 3436, 2549)]
    for depth, words in classes():
        cases = Counter()
        for a, b in combinations(sorted(words), 2):
            ma, mb = a.count("0"), b.count("0")
            outcome = "opposite" if ma > mb else "agreement" if ma < mb else "collision"
            cases[outcome] += 1
        actual = tuple(cases[k] for k in ("opposite", "agreement", "collision"))
        assert actual == expected[depth]
        print(depth, len(words), *actual, sep="\t")


def check_pair(a, b, cis, *, shuffled=False):
    m = molecule(a, b, cis, invert=shuffled)
    axis = (1, 3)
    if shuffled:
        perm = list(range(m.GetNumAtoms()))
        Random(8923).shuffle(perm)
        m = Chem.RenumberAtoms(m, perm)
        axis = tuple(perm.index(v) for v in axis)
    g = label(grouped_key(a), grouped_key(b), cis)
    p = label(a.count("0"), b.count("0"), cis)
    alphabet = str.maketrans("10", "HM")
    words = tuple(grouped_key(w).translate(alphabet) for w in (a, b))
    paired = words if cis else words[::-1]
    for order, expected in (("consensus", g if g == p else "-"), ("grouped", g), ("pooled", p)):
        result = read(m, cage_order=order)
        end = next(e for e in result.ends if e.atom == axis[1])
        report = end.cage_comparison
        assert report is not None
        assert (result.descriptor or "-") == expected, (a, b, order, result)
        assert result.cage_profiles_cis_trans_to_cl == paired
        assert report.first_sphere == (5 if len(a) == 1 else 2 * (len(a).bit_length()-1) + 6)
        assert report.second_sphere == report.first_sphere + 4
        assert (end.rule == "tie") == (grouped_key(a) == grouped_key(b))
        if expected != "-":
            assert end.rule == ("4b" if order == "consensus" else order + "-4b")
            assert end.sphere == {"consensus": None, "grouped": report.first_sphere,
                                  "pooled": report.second_sphere}[order]


def check_molecules():
    for d, words in classes():
        if d > 2:
            break
        for a, b in product(words, repeat=2):
            check_pair(a, b, True)
    for a,b in (("0011","0101"), ("00000011","00010101"), ("11000000","00110000")):
        for cis in (True, False):
            check_pair(a, b, cis, shuffled=True)
    # Repeating each whole arm in two sister slots preserves both strict
    # comparisons, while it doubles the number of cage leaves per ligand.
    for factor in (2, 4, 8):
        check_pair("00000011" * factor, "00010101" * factor, True)
    for left, right in (("0", "1"), ("0011", "0101"), ("00000011", "00010101")):
        for cis in (True, False):
            drawing = molecule(left, right, cis)
            direct = read(drawing)
            for canonical in (False, True):
                smiles = Chem.MolToSmiles(drawing, canonical=canonical)
                replay = read_smiles(smiles)
                assert replay.descriptor == direct.descriptor
                assert replay.cage_profiles_cis_trans_to_cl == direct.cage_profiles_cis_trans_to_cl
    m = molecule("0011", "0101", True)
    bond = m.GetBondBetweenAtoms(1, 3)
    # Change the recorded carrier to F and invert the encoded relation.
    bond.SetStereoAtoms(2, 4)
    bond.SetStereo(Chem.BondStereo.STEREOTRANS)
    assert read(m).cage_profiles_cis_trans_to_cl == ("HHMM", "HMHM")
    bond.SetStereo(Chem.BondStereo.STEREONONE)
    assert read(m).cage_profiles_cis_trans_to_cl is None
    # A missing input configuration and a labelled heavy atom invalidate the
    # full two-sphere grammar; the public reader continues earlier-rule work.
    m = molecule("00000011", "00010101", True)
    line = Chem.MolToSmiles(m, canonical=False)
    assert "(F)=C" in line
    assert read_smiles(line.replace("(F)=C", "(/F)=C", 1)).descriptor == "Z"
    for bad in (line.replace("(F)=C", "(\\F)=C", 1), line.replace("CN(", "C/N(", 1)):
        try:
            rejected = read_smiles(bad)
        except ValueError as exc:
            assert "bond directions" in str(exc)
        else:
            assert rejected.descriptor is None and rejected.cage_profiles_cis_trans_to_cl is None
    for i, j, mark in ((1, 3, Chem.BondDir.EITHERDOUBLE), (1, 3, Chem.BondDir.BEGINWEDGE),
                       (4, 5, Chem.BondDir.ENDUPRIGHT)):
        changed = Chem.Mol(m)
        changed.GetBondBetweenAtoms(i, j).SetBondDir(mark)
        reading = read(changed)
        assert reading.descriptor is None and reading.cage_profiles_cis_trans_to_cl is None
        assert all(e.cage_comparison is None for e in reading.ends)
    changed = Chem.Mol(m)
    for w in (0, 2):
        carrier = changed.GetBondBetweenAtoms(1, w)
        mark = carrier.GetBondDir()
        assert mark in (Chem.BondDir.ENDUPRIGHT, Chem.BondDir.ENDDOWNRIGHT)
        carrier.SetBondDir(Chem.BondDir.ENDDOWNRIGHT if mark == Chem.BondDir.ENDUPRIGHT
                           else Chem.BondDir.ENDUPRIGHT)
    assert read(changed).cage_profiles_cis_trans_to_cl is None
    site = next(a.GetIdx() for a in m.GetAtoms()
                if a.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    for change in ("tag", "isotope"):
        changed = Chem.Mol(m)
        atom = changed.GetAtomWithIdx(site)
        if change == "tag":
            atom.SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
        else:
            atom.SetIsotope(13)
        end = next(e for e in read(changed).ends if e.atom == 3)
        assert end.cage_comparison is None
        if change == "isotope":
            assert end.rule == "Centres-2"
    print("Cage reader, redraws and perturbations passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("height\tclasses\topposite\tagreement\tcollision")
    counts()
    check_molecules()
