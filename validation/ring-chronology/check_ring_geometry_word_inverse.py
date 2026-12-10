"""Check CIP word comparisons and what single-focus ring substitutions reveal."""
from __future__ import annotations

from collections import Counter
from itertools import chain, combinations, product

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def reading(word: str, gap: int) -> tuple[int, int]:
    """Return (first unequal pair, direction), with (0, 0) for a tie."""
    for index in range(len(word) // 2):
        forward = word[(gap + index) % len(word)]
        backward = word[(gap - 1 - index) % len(word)]
        if forward != backward:
            return index + 1, 1 if forward == 'Z' else -1
    return 0, 0


def molecule(word: str, gap: int, clockwise: bool) -> Chem.Mol:
    """Cycle spacer_i–CH=CH–spacer_(i+1); install F and Cl at gap."""
    size = 3 * len(word)
    mol = Chem.RWMol()
    for element in [6] * size + [9, 17]:
        mol.AddAtom(Chem.Atom(element))
    for i in range(size):
        order = Chem.BondType.DOUBLE if i % 3 == 1 else Chem.BondType.SINGLE
        mol.AddBond(i, (i + 1) % size, order)
    focus = 3 * gap
    for atom in (size, size + 1):
        mol.AddBond(focus, atom, Chem.BondType.SINGLE)
    # At carbon 0 the outgoing edge was added first; elsewhere it came second.
    tag = (Chem.ChiralType.CHI_TETRAHEDRAL_CW if clockwise == (gap == 0)
           else Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
    mol.GetAtomWithIdx(focus).SetChiralTag(tag)
    Chem.SanitizeMol(mol)
    for j, geometry in enumerate(word):
        left = 3 * j + 1
        bond = mol.GetBondBetweenAtoms(left, left + 1)
        bond.SetStereoAtoms(left - 1, (left + 2) % size)
        bond.SetStereo(Chem.BondStereo.STEREOCIS if geometry == 'Z'
                       else Chem.BondStereo.STEREOTRANS)
    return mol


def verify_combinatorics() -> None:
    for size in range(2, 13):
        counts = Counter()
        for letters in product('EZ', repeat=size):
            word = ''.join(letters)
            readings = [reading(word, gap) for gap in range(size)]
            counts[readings[0]] += 1
            # Test reconstruction without supplying the initial letter.
            recovered = [0]
            for gap in range(1, size):
                recovered.append(recovered[-1] ^ (readings[gap][0] == 1))
            if any(recovered):
                gap = next(j for j in range(1, size) if readings[j][0] == 1)
                flip = recovered[gap] != (readings[gap][1] == 1)
                assert ''.join('Z' if bit ^ flip else 'E' for bit in recovered) == word
            else:
                assert len(set(word)) == 1
        assert counts[0, 0] == 2 ** ((size + 1) // 2)
        for j in range(1, size // 2 + 1):
            assert counts[j, 1] == counts[j, -1] == 2 ** (size - j - 1)

    for size in range(3, 65):
        signatures = set()
        for half_width in range(size // 2):
            word = ''.join('Z' if min(j, size - j) <= half_width else 'E'
                           for j in range(size))
            signatures.add(tuple(reading(word, gap)[1] for gap in range(size)))
        assert len(signatures) == 1


TILES = ('EEEEEZEZ', 'ZEEEZZEZ')
DIRECTIONS = (-1, -1, -1, 1, 1, 1, -1, 1)
DECIDING_PAIRS = ((1, 2, 3, 3, 2, 1, 1, 1), (3, 1, 2, 2, 1, 3, 1, 1))


def bracelet(word: str) -> str:
    return min(w[i:] + w[:i] for w in (word, word[::-1]) for i in range(len(w)))


def verify_tiles() -> None:
    for previous, tile, following in product(TILES, repeat=3):
        word = previous + tile + following
        for gap in range(8):
            assert reading(word, 8 + gap) == (DECIDING_PAIRS[TILES.index(tile)][gap],
                                              DIRECTIONS[gap])
    for length in range(1, 8):
        images = {}
        for choices in product('01', repeat=length):
            labels = ''.join(choices)
            word = ''.join(TILES[int(c)] for c in labels)
            key = bracelet(word)
            image = bracelet(labels)
            assert images.setdefault(key, image) == image
        assert len(set(images.values())) == len(images)


def verify_fixed_content_bracelets() -> tuple[int, int]:
    representatives = set()
    for occupied in combinations(range(20), 10):
        blocks = ['0'] * 20
        for i in occupied:
            blocks[i] = '1'
        representatives.add(bracelet(''.join(blocks)))
    assert len(representatives) == 4752

    checked = 0
    for blocks in representatives:
        word = ''.join(TILES[int(block)] for block in blocks)
        assert word.count('Z') == 60
        observations = [reading(word, gap) for gap in range(len(word))]
        assert tuple(direction for _, direction in observations) == DIRECTIONS * 20
        assert ''.join('0' if pair == 1 else '1' for pair, _ in observations[::8]) == blocks
        checked += len(observations)
    assert checked == 760320
    return len(representatives), checked


def verify_molecules() -> int:
    checked = 0
    short_words = (''.join(w) for size in range(3, 7) for w in product('EZ', repeat=size))
    tiled_words = (''.join(tiles) for n in (2, 3) for tiles in product(TILES, repeat=n))
    for word in chain(short_words, tiled_words):
        size = len(word)
        for gap in range(size):
            direction = reading(word, gap)[1]
            for clockwise in (True, False):
                mol = molecule(word, gap, clockwise)
                rdCIPLabeler.AssignCIPLabels(mol)
                code = mol.GetAtomWithIdx(3 * gap).GetPropsAsDict().get('_CIPCode')
                expected = ('S' if (direction > 0) == clockwise else 'R') if direction else None
                assert code == expected, (word, gap, clockwise, direction, code, expected)
                for j, geometry in enumerate(word):
                    left = 3 * j + 1
                    assert mol.GetBondBetweenAtoms(left, left + 1).GetProp('_CIPCode') == geometry
                checked += 1
    return checked


if __name__ == '__main__':
    verify_combinatorics()
    verify_tiles()
    representatives, gaps = verify_fixed_content_bracelets()
    print(f'{representatives:,} fixed-content bracelets with 60 Z bonds each: '
          f'{gaps:,} gap readings share one signature; boundary queries recover every block.')
    print(f'RDKit {rdBase.rdkitVersion}: {verify_molecules()} indexed tetrahedral readings.')
