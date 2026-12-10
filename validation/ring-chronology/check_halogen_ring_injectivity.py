"""Validate the linear symmetry test, counting formula, and constructed collisions."""

import sys
from itertools import product
from pathlib import Path
from random import Random

from check_halocycloalkane_priority import letters, molecule

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from halogen_ring_injectivity import ambiguous_constitutions, classify, collision
from halocycloalkane_priority import assignments

HALOGENS = (9, 17, 35, 53)


def audit(z, *, molecular):
    n = len(z)
    axes = [a for a in range(n) if (n % 2 or a % 2 == 0)
            and all(z[i] == z[(a-i) % n] for i in range(n))]
    answer = classify(z)
    assert set(axes) == set(answer.vertex_reflections)
    pair = collision(z)
    if answer.injective:
        assert pair is None
        return False
    a, b = pair
    target = None
    for h in (a, b):
        hands = [v == "1" for v in h]
        d = [v.descriptor for v in assignments(z, hands)]
        if molecular:
            assert letters(molecule(z,hands),range(n)) == d
        if target is not None:
            assert d == target
        target = d
    # Exclude equivalence even with a mirror, allowing any ring labelling.
    for direction, offset in product((-1, 1), range(n)):
        perm = [(offset + direction*i) % n for i in range(n)]
        if all(z[i] == z[j] for i,j in enumerate(perm)):
            eq = [a[i] == b[j] for i,j in enumerate(perm)]
            assert not all(eq) and any(eq)
    return True


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in range(3,13):
        n_bad = sum(not classify(z).injective for z in product(HALOGENS[:2], repeat=n))
        assert n_bad == ambiguous_constitutions(n,2)
    four = sum(not classify(z).injective for z in product(HALOGENS, repeat=8))
    assert four == ambiguous_constitutions(8,4) == 112
    assert ambiguous_constitutions(48,2) == 101112
    rng = Random(1768)
    counts = 0
    for n in range(3,37):
        for _ in range(6):
            z = tuple(rng.choices(HALOGENS,k=n))
            counts += audit(z,molecular=False)
    # Construct palettes with guaranteed axes and sweep odd/even spacing,
    # protected orientations, different orders of the four halogens and both
    # odd and even pole counts. Check the actual constitution after rotation.
    for gap in range(1,8):
        for blocks in range(2,10):
            motif = tuple(rng.choices(HALOGENS,k=gap+1))
            half = motif + motif[-2:0:-1]
            z = half*blocks
            counts += audit(z,molecular=(blocks in (2,3)))
            if gap % 2:
                symmetric = motif[:(gap+1)//2]
                z = (symmetric + symmetric[:0:-1])*blocks
                if len(z)>=3:
                    counts += audit(z,molecular=(blocks in (3,5)))
    for n in range(8,42):
        counts += audit((35,)*n,molecular=(n<=18))
        if n%2 == 0:
            counts += audit((9,53)*(n//2),molecular=(n<=18))
    print(f"Validated {counts} explicit collision pairs, binary counts through n=12 and all 65,536 four-halogen constitutions at n=8.")


if __name__ == "__main__":
    main()
