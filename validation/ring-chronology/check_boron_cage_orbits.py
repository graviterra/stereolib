"""Test the recursive signed-isomorphism classification of pointed cage ligands."""

from itertools import product
from pathlib import Path
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_repeated_reference_sites import cage
from signed_arm_exchange import find_signed_arm_exchange, verify_signed_arm_exchange


def profile(bits):
    if len(bits) == 1:
        return bits[0]
    mid = len(bits) // 2
    return tuple(sorted((profile(bits[:mid]), profile(bits[mid:]))))


def ligand(bits, flip, offset=0):
    """Use both drawings of each leaf class, including on the swapped arm."""
    if len(bits) == 1:
        a = (offset + flip) % 2
        return cage(1, (a, a ^ bits[0]))
    mid = len(bits) // 2
    left = ligand(bits[:mid], flip, offset)
    right = ligand(bits[mid:], flip, offset + mid)
    return f"N(C{left})C{right}"


def check(left, right):
    spacer = "C" if len(left) > 1 else ""
    arms = [spacer + ligand(word, i) for i, word in enumerate((left, right))]
    m = Chem.AddHs(Chem.MolFromSmiles(f"ClC(F)=C({arms[0]}){arms[1]}"))
    root, partner = 3, 1
    starts = tuple(w.GetIdx() for w in m.GetAtomWithIdx(root).GetNeighbors()
                   if w.GetIdx() != partner)
    image = find_signed_arm_exchange(m, root, partner, starts)
    expected = profile(left) == profile(right)
    assert (image is not None) == expected, (left, right)
    if expected:
        assert verify_signed_arm_exchange(m, root, partner, starts, image)
    return expected


def main():
    classes = 2
    for depth in range(3):
        words = list(product(range(2), repeat=2**depth))
        assert len({profile(bits) for bits in words}) == classes
        ties = sum(check(left, right) for left, right in product(words, repeat=2))
        print(f"height {depth}: {classes} classes, {ties} exchanges in {len(words)**2} pairs")
        classes = classes * (classes + 1) // 2
    assert not check((0, 0, 1, 1), (0, 1, 0, 1))
    left = (0, 0, 1, 0, 1, 1, 0, 0)
    assert check(left, left[::-1])
    assert not check(left, (1, 0, 1, 0, 1, 0, 0, 0))
    print("Equal-population controls and height-three exchanges passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
