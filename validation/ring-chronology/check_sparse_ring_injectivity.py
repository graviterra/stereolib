#!/usr/bin/env python3
"""Check compact sparse assignments and injectivity against full signed ring orbits."""

from itertools import product
from random import Random

from check_halocycloalkane_priority import letters, molecule
from halocycloalkane_priority import assignments as full_assignments
from sparse_ring_injectivity import classify, collision, compact_assignments


def symmetries(z):
    """List the color-preserving rotations and reflections on the physical cycle."""
    n = len(z)
    return tuple(
        (step, tuple((offset + step * i) % n for i in range(n)))
        for step in (1, -1)
        for offset in range(n)
        if all(z[i] == z[(offset + step * i) % n] for i in range(n))
    )


def signed_class(bits, actions):
    flip = {"0": "1", "1": "0", ".": "."}
    return min(
        "".join(bits[i] if step == 1 else flip[bits[i]] for i in perm)
        for step, perm in actions
    )


def frame(z, word):
    assert len(word) == len(z) and set(word) <= set("01.")
    assert all((v == ".") == (x == 1) for v, x in zip(word, z, strict=True))
    return tuple(None if v == "." else v == "1" for v in word)


def full_labels(z, h):
    return tuple(r.descriptor for r in full_assignments(z, h))


def check_witness(z, actions, *, molecular):
    verdict = classify(z)
    actual_axes = {
        perm[0]
        for step, perm in actions
        if step == -1 and any(i == j and z[i] != 1 for i, j in enumerate(perm))
    }
    assert set(verdict.active_reflections) == actual_axes, (z, verdict, actual_axes)
    pair = collision(z)
    if verdict.injective:
        assert pair is None, (z, pair)
        return False
    assert pair is not None, z
    a, b = pair
    assert signed_class(a, actions) != signed_class(b, actions), (z, pair)
    outputs = []
    for bits in pair:
        h = frame(z, bits)
        target = full_labels(z, h)
        assert compact_assignments(z, h) == target
        if molecular:
            assert tuple(letters(molecule(z, h), range(len(z)))) == target, (z, bits)
        outputs.append(target)
    assert outputs[0] == outputs[1], (z, pair, outputs)
    return True


def bracelets(n, palette):
    seen = set()
    for z in product(palette, repeat=n):
        if z in seen:
            continue
        for base in (z, z[::-1]):
            seen.update(base[i:] + base[:i] for i in range(n))
        yield z


def exhaustive(z):
    actions = symmetries(z)
    seen = {}
    ambiguous = False
    checked = 0
    for parts in product(*((".",) if v == 1 else ("0", "1") for v in z)):
        bits = "".join(parts)
        h = frame(z, bits)
        target = full_labels(z, h)
        assert compact_assignments(z, h) == target, (z, bits, target)
        representative = signed_class(bits, actions)
        if seen.setdefault(target, representative) != representative:
            ambiguous = True
        checked += 1
    assert ambiguous == check_witness(z, actions, molecular=True), (z, ambiguous)
    return checked


def active_frame(z):
    """Use full-ring rankings on the all-false frame to calibrate each primary letter."""
    sites = tuple(i for i, atom in enumerate(z) if atom != 1)
    actions = {
        (step, tuple(sites.index(perm[i]) for i in sites))
        for step, perm in symmetries(z)
    }
    poles = {
        i for step, perm in actions if step == -1 for i, j in enumerate(perm) if i == j
    }
    rows = full_assignments(z, [False if x != 1 else None for x in z])
    assert poles == {j for j, i in enumerate(sites) if rows[i].rule != "1a"}
    return sites, actions, poles, tuple(rows[i].descriptor for i in sites)


def normalized_pair(left, right, *, group_size, pole_count):
    lsites, lactions, lpoles, lbase = active_frame(left)
    rsites, ractions, rpoles, rbase = active_frame(right)
    assert lactions == ractions and len(lactions) == group_size
    assert lpoles == rpoles and len(lpoles) == pole_count
    size = len(lsites)
    assert size == len(rsites)
    flips = tuple(i not in lpoles and lbase[i] != rbase[i] for i in range(size))
    assert any(flips), "This pair must require nontrivial hand conversion"

    def transport(bits):
        return tuple(a ^ b for a, b in zip(bits, flips, strict=True))

    def active_labels(z, sites, bits):
        h = [None] * len(z)
        for i, bit in zip(sites, bits, strict=True):
            h[i] = bit
        labels = full_labels(z, h)
        return tuple(labels[i] for i in sites)

    for bits in product((False, True), repeat=size):
        mapped = transport(bits)
        assert active_labels(left, lsites, bits) == active_labels(right, rsites, mapped)
        for step, perm in lactions:
            left_image = tuple(bits[j] ^ (step == -1) for j in perm)
            right_image = tuple(mapped[j] ^ (step == -1) for j in perm)
            assert transport(left_image) == right_image
        assert transport(tuple(not b for b in bits)) == tuple(not b for b in mapped)
    return 2**size


def normalized_controls():
    return sum(
        (
            normalized_pair(
                (6, 1, 7, 17, 7, 1) * 2,
                (53, 8, 1, 1, 6, 1, 1, 8) * 2,
                group_size=4,
                pole_count=4,
            ),
            normalized_pair(
                (6, 1, 7, 17, 7, 1),
                (53, 8, 1, 1, 6, 1, 1, 8),
                group_size=2,
                pole_count=2,
            ),
            normalized_pair(
                (6, 7, 1, 8, 9, 17), (53, 16, 9, 1, 1, 8, 6), group_size=1, pole_count=0
            ),
            normalized_pair(
                (6, 6, 7, 8, 1, 17), (9, 1, 17, 1, 6, 7, 8), group_size=1, pole_count=0
            ),
        )
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    frames = skeletons = 0
    for palette, end in (((1, 6), 10), ((1, 6, 17), 7)):
        for n in range(3, end + 1):
            for z in bracelets(n, palette):
                frames += exhaustive(z)
                skeletons += 1
    matched = normalized_controls()
    rng = Random(731501)
    larger = 0
    collisions = 0
    # Palindromic blocks preserve multiple axes after repetition, with
    # different inter-donor distances, axial colours and methyl donors.
    for motif in (
        (6, 1, 6, 6, 1),
        (17, 1, 1, 6, 9, 6, 1, 1),
        (6, 8, 1, 1, 17, 1, 1, 8),
        (7, 1, 6, 1, 1, 53, 1, 1, 6, 1),
        (6, 1, 1, 1),
        (1, 16, 35, 35, 16),
    ):
        for copies in (2, 3, 4, 5):
            z = motif * copies
            k = rng.randrange(len(z))
            z = z[k:] + z[:k]
            collisions += check_witness(z, symmetries(z), molecular=True)
            h = tuple(None if v == 1 else rng.choice((False, True)) for v in z)
            expected = tuple(letters(molecule(z, h), range(len(z))))
            assert compact_assignments(z, h) == full_labels(z, h) == expected
            larger += 1
    assert collisions >= 5
    print(
        f"{skeletons} small bracelets, {frames} full indexed assignments, "
        f"{larger} larger rings, {collisions} larger RDKit collision pairs and "
        f"{matched} normalized hand correspondences passed."
    )


if __name__ == "__main__":
    main()
