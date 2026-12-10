"""Replay the CHCl ring collision census and the finite certificate for arbitrary splices."""

from collections import Counter, defaultdict
from itertools import product
import sys
from pathlib import Path

from rdkit import Chem, rdBase

from check_halocycloalkane_priority import letters, molecule

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from halocycloalkane_priority import assignments

A = "010000101110001001000010"
B = "111101101110001001000010"
W = "SSRRSSRRSRSSRSRRSSRRSSRR"
OCTAGONS = {
    "00001001": "YVFMUPCGGZJBDB-SCEOJGHWSA-N",
    "01100110": "YVFMUPCGGZJBDB-NQZOXMSESA-N",
}
CENSUS = {3: (2, 2), 4: (4, 4), 5: (4, 4), 6: (9, 9), 7: (10, 10), 8: (22, 18),
          9: (30, 27), 10: (62, 47)}


def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def orbit(word, *, frame):
    reverse = word[::-1]
    if frame:
        reverse = reverse.translate(str.maketrans("01", "10"))
    return rotations(word) | rotations(reverse)


def molecular_result(word):
    hands = tuple(bit == "1" for bit in word)
    atoms = (17,) * len(hands)
    mol = molecule(atoms, hands)
    observed = "".join(v or "-" for v in letters(mol, range(len(word))))
    predicted = "".join(a.descriptor or "-" for a in assignments(atoms, hands))
    assert observed == predicted, (word, observed, predicted)
    return mol, observed


def check_census():
    for n, expected in CENSUS.items():
        bins = defaultdict(set)
        for h in product("01", repeat=n):
            word = "".join(h)
            _, output = molecular_result(word)
            bins[min(orbit(output, frame=False))].add(min(orbit(word, frame=True)))
        orbits = set.union(*bins.values())
        assert sum(map(len, bins.values())) == len(orbits)
        assert (len(orbits), len(bins)) == expected
        if n == 8:
            assert Counter(map(len, bins.values())) == {1: 15, 2: 2, 3: 1}
        print(f"C{n}: {len(orbits)} configurations, {len(bins)} descriptor sequences")


def short_rule(window):
    """Uniform CHCl positive/negative like tests, stopping after the third neighbour."""
    assert len(window) == 7
    for d in (2, 3):
        plus = window[3 + d] == window[4]
        minus = window[3 - d] == window[2]
        if plus != minus:
            return ("R" if (window[3] == "1") != plus else "S"), d
    raise AssertionError(f"Not decided within radius three: {window}")


def check_splices():
    assert len(A) == len(B) == len(W) == 24
    assert A.count("1") == 8 and B.count("1") == 12
    assert A[-6:] == B[-6:]
    assert len(rotations(W)) == 24
    assert W.translate(str.maketrans("RS", "SR")) not in orbit(W, frame=False)
    depths = Counter()
    for left, block, right in product((A, B), repeat=3):
        padded = left[-3:] + block + right[:3]
        decisions = [short_rule(padded[i:i + 7]) for i in range(len(block))]
        assert "".join(label for label, _ in decisions) == W
        depths.update(d for _, d in decisions)
    print(f"All 192 centred windows across eight block contexts pass: {dict(depths)}")
    for count in range(1, 5):
        classes = set()
        for blocks in product((A, B), repeat=count):
            word = "".join(blocks)
            _, output = molecular_result(word)
            assert output == W * count
            classes.add(min(orbit(word, frame=True)))
        assert len(classes) == (2, 3, 4, 6)[count - 1]
        print(f"{24 * count} carbons: all {2**count} block strings agree, "
              f"{len(classes)} distinct constructed configurations")


def check_coordinate_files():
    directory = ROOT / "docs/papers/ring-descriptor-collisions/structures"
    expected_rows = []
    for name, word in zip(("octagon-a", "octagon-b", "block-a", "block-b", "joined-ab"),
                          (*OCTAGONS, A, B, A + B), strict=True):
        mol = Chem.MolFromMolFile(str(directory / (name + ".mol")), removeHs=False)
        n = len(word)
        assert mol is not None and mol.GetNumAtoms() == mol.GetNumBonds() == 3 * n
        conf = mol.GetConformer()
        assert conf.Is3D()
        for i, bit in enumerate(word):
            center = mol.GetAtomWithIdx(i)
            assert (center.GetAtomicNum(), mol.GetAtomWithIdx(n + i).GetAtomicNum(),
                    mol.GetAtomWithIdx(2 * n + i).GetAtomicNum()) == (6, 17, 1)
            assert {a.GetIdx() for a in center.GetNeighbors()} == {
                (i - 1) % n, (i + 1) % n, n + i, 2 * n + i}
            assert conf.GetAtomPosition(i).z == 0
            assert conf.GetAtomPosition(n + i).z * (1 if bit == "1" else -1) > 0
            assert conf.GetAtomPosition(n + i).z * conf.GetAtomPosition(2 * n + i).z < 0
        Chem.AssignStereochemistryFrom3D(mol)
        output = "".join(letters(mol, range(n)))
        assert output == ("RRSSRRSS" if n == 8 else W * (n // 24))
        expected_rows.append(f"CHECK {name} {output}")
    assert (directory / "jmol-14.29.17.txt").read_text().splitlines() == [
        *expected_rows, "FINISHED"]
    print("Five coordinate files agree with the archived Jmol output at all 112 sites.")


def main():
    if not __debug__:
        raise RuntimeError("Run this verification with Python assertions enabled")
    print(f"RDKit {rdBase.rdkitVersion}")
    for word, expected_key in OCTAGONS.items():
        mol, output = molecular_result(word)
        assert output == "RRSSRRSS" and Chem.MolToInchiKey(mol) == expected_key
        print(word, output, expected_key, Chem.MolToSmiles(mol))
    check_coordinate_files()
    check_census()
    check_splices()


if __name__ == "__main__":
    main()
