"""Check mixed-chirality fibres, transcribed 2017 examples, and inverse face recovery."""

from collections import Counter
from itertools import product
from math import comb

from rdkit import Chem, rdBase

from check_complete_ring_descriptor_collisions import orbit, short_rule
from check_halocycloalkane_priority import letters, molecule
from chlorocycloalkane_recovery import recover

A = "010000100100001011100010"
B = "010000101111011011100010"
W = "SSRRSSRRSSRRSSRRSRSSRSRR"
C = "SSRSRRSRSSRRSSRRSSRRSSRR"
MARKER = "RSRRSSRS"
SWAP = str.maketrans("01", "10")


def graph(h, z=17):
    return molecule([z] * len(h), [b == "1" for b in h])


def reference(h):
    return "r" + "".join("c" if b == h[0] else "t" for b in h[1:])


def check_eight():
    # Clockwise from the upper-left carbon of Mayfield, Lowe and Sayle, slide 27.
    # First two rows are transcribed, the third is the mirror of the second,
    # renumbered to retain exactly the same CIP sequence.
    words = ("00011110", "00101110", "00011101")
    assert len({min(orbit(h, frame=True)) for h in words}) == 3
    assert words[0][::-1] in orbit(words[0], frame=True)
    assert words[2] in orbit(words[1][::-1], frame=True)
    for z in (6, 17):
        keys = []
        for h in words:
            mol = graph(h, z)
            assert "".join(letters(mol, range(8))) == "RSRRSRSS"
            keys.append(Chem.MolToInchiKey(mol))
        assert len(set(keys)) == 3
        print(f"Z={z}, shared RSRRSRSS (achiral, enantiomer, mirror):", *keys)


def check_certificate():
    assert C == W[::-1].translate(str.maketrans("RS", "SR"))
    assert A.count("1") == 8 and B.count("1") == 12 and len(A) == len(B) == 24
    blocks = {A: W, B: W, A[::-1]: C, B[::-1]: C}
    assert len(blocks) == 4
    for left, center, right in product(blocks, repeat=3):
        window = left[-3:] + center + right[:3]
        assert "".join(short_rule(window[i:i+7])[0] for i in range(24)) == blocks[center]
    # Start positions 0..23 cover every offset, even a crossing to the next block.
    for first, second in product((W, C), repeat=2):
        starts = [j for j in range(24) if (first + second).startswith(MARKER, j)]
        assert starts == ([20] if (first, second) == (W, C) else [])
    print("All 1,536 seven-bit windows checked. The marker occurs only at W|C.")
    for m in (1, 2, 3):
        halves = ["".join(u) for u in product((A, B), repeat=m)]
        groups = {}
        populations = Counter()
        for u, v in product(halves, repeat=2):
            h = u + v[::-1]
            key = min(orbit(h, frame=True))
            assert key not in groups
            groups[key] = (u, v)
            populations[h.count("1"), u == v] += 1
            assert (h[::-1] in orbit(h, frame=True)) == (u == v)
            assert (v + u[::-1]) in orbit(h.translate(SWAP), frame=True)
            if m <= 2:
                assert "".join(letters(graph(h), range(len(h)))) == W*m + C*m
        for k in range(2*m + 1):
            ones = 16*m + 4*k
            achiral = comb(m, k//2) if k % 2 == 0 else 0
            assert populations[ones, True] == achiral
            assert populations[ones, False] == comb(2*m, k) - achiral
        assert len(groups) == 4**m
        print(f"C{48*m}: {len(groups)} constructed configurations, {2**m} achiral")


def check_240():
    diagonal = B * 2 + A * 3
    left, right = B * 4 + A, A * 5
    wanted = W * 5 + C * 5
    classes = set()
    for i, (u, v) in enumerate(((diagonal, diagonal), (left, right), (right, left))):
        h = u + v[::-1]
        assert h.count("1") == 96 and len(h) == 240
        assert (h[::-1] in orbit(h, frame=True)) == (i == 0)
        assert "".join(letters(graph(h), range(240))) == wanted
        classes.add(min(orbit(h, frame=True)))
    assert len(classes) == 3
    print("C240: RDKit agrees at all 720 sites in an achiral example and a mirror pair, all 96:144.")


def check_recovery():
    total = 0
    for n in range(3, 11):
        for digits in product("01", repeat=n):
            h = "".join(digits)
            rel = reference(h)
            result = recover(rel)
            desired = min(orbit(h, frame=True))
            self_mirror = h[::-1] in orbit(h, frame=True)
            assert desired in result.configurations
            assert len(result.configurations) == (1 if self_mirror else 2)
            if not self_mirror:
                i = result.anchor_site
                assert i is not None
                label = letters(graph(h), range(n))[i]
                assert recover(rel, (i, label)).configurations == (desired,)
            else:
                assert result.anchor_site is None
            total += 1
    assert recover("rcc", (0, "S")).configurations == ()
    for invalid in ("", "rrc", "trc", "rc"):
        try:
            recover(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    print(f"Recovered all {total} indexed inputs across C3–C10 up to molecular symmetry.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for verification")
    print(f"RDKit {rdBase.rdkitVersion}")
    check_eight()
    check_certificate()
    check_240()
    check_recovery()
