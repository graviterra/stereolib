"""Classify every carbon of all 256 binary isotope placements in outward-H cubane.

The prism(4) atom order is two identically indexed square rails. Axes at a
focus are its three carbon neighbours. An axis code has two bits (the
neighbour's isotope, its antipode's isotope). The stabilizer of a cube vertex
permutes the axes as S3 and fixes the opposite vertex. Its coloured subgroup
permutes equal codes. Three equal codes retain a proper threefold axis.
For distinct codes the adjacent isotope decides first; if it ties, one
distance-two carbon occurs on both arms, and each arm sees the other arm's
antipodal isotope. Hence compare heavier near first, then lighter far.

For a repeated and a singleton code the local mirror test is evaluated
independently. From repeated neighbour A, the rootward direction ranks first.
The A+B carbon (B the other repeated neighbour) has the singleton's far
label, the A+C carbon (C the singleton) the repeated far label. On equality
their next rows have the opposite vertex and H in common, leaving B against
C. Reflection in the plane bisecting root--A reverses the bare local frames.
The primary reads r precisely when A+C outranks A+B; moving C by two slots
in the tied-pair primary frame is even. The resulting pseudoasymmetric hand
uses heavier far, then lighter near. Every retained entry order is checked.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from itertools import permutations, product
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem

from check_cage_isotope_activation import cage, prism
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from check_mirror_cage_priority import full_word
from mirror_cage_priority import mirror_cage_priority


CORNERS = tuple((x, y, z) for z in (0, 1)
                for x, y in ((0, 0), (1, 0), (1, 1), (0, 1)))
REFLECT = str.maketrans("RS", "SR")


def parity(items):
    return sum(a > b for i, a in enumerate(items) for b in items[i+1:]) % 2


def geometry():
    graph, framed = cage(*prism(4))
    maps = []
    for axes in permutations(range(3)):
        for flips in product((0, 1), repeat=3):
            p = tuple(CORNERS.index(tuple(c[axes[i]] ^ flips[i] for i in range(3)))
                      for c in CORNERS)
            maps.append((p, (parity(axes) + sum(flips)) % 2))
    assert {p for p, _ in maps} == set(graph.GetSubstructMatches(graph, uniquify=False))
    adjacent = tuple(tuple(a.GetIdx() for a in atom.GetNeighbors()) for atom in graph.GetAtoms())
    opposite = tuple(CORNERS.index(tuple(1-k for k in c)) for c in CORNERS)
    for p, reverses in maps:
        for i, row in enumerate(adjacent):
            # The explicit H maps to H at the image. It is the fourth port
            # in the RDKit frame at every carbon in these generated fixtures.
            atom, image = (framed.GetAtomWithIdx(k) for k in (i, p[i]))
            assert atom.GetNeighbors()[-1].GetAtomicNum() == image.GetNeighbors()[-1].GetAtomicNum() == 1
            perm = [adjacent[p[i]].index(p[j]) for j in row]
            assert parity(perm) ^ (atom.GetChiralTag() != image.GetChiralTag()) == reverses
    return framed, maps, adjacent, opposite


def molecule(base, mask):
    mol = Chem.Mol(base)
    for i in range(8):
        if mask & (1 << i):
            mol.GetAtomWithIdx(i).SetIsotope(13)
    mol.SetProp("_Name", f"cube-{mask:02x}")
    return mol


def transport(mask, word, p, reverses):
    image = sum(1 << p[i] for i in range(8) if mask & (1 << i))
    letters = list(word.translate(REFLECT) if reverses else word)
    output = [""] * 8
    for i, j in enumerate(p):
        output[j] = letters[i]
    return image, "".join(output)


def orbit_words(base, maps, sdf, jar):
    observed, representatives, expected = {}, {}, {}
    with Chem.SDWriter(str(sdf)) as writer:
        for mask in range(256):
            if mask in observed:
                continue
            mol = molecule(base, mask)
            word = full_word(mol, 8)
            writer.write(mol)
            expected[mol.GetProp("_Name")] = " ".join(
                f"{i+1}{letter}" for i, letter in enumerate(word) if letter != "-")
            for p, reverses in maps:
                image, letters = transport(mask, word, p, reverses)
                assert observed.setdefault(image, letters) == letters
                assert representatives.setdefault(image, mask) == mask
    assert len(expected) == 22 and len(observed) == 256
    if jar:
        if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
            raise ValueError("Expected the pinned executable Centres 1.0 release jar")
        assert read_labels(str(jar), sdf, len(expected)) == expected
    return observed, representatives


def check_site(mol, mask, i, adjacent, opposite):
    ports = adjacent[i]
    codes = tuple(((mask >> v) & 1, (mask >> opposite[v]) & 1) for v in ports)
    counts = Counter(codes)
    if len(counts) == 3:
        order = sorted(range(3), key=lambda j: (-codes[j][0], codes[j][1]))
        clockwise = mol.GetAtomWithIdx(i).GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW
        answer = "R" if clockwise != bool(parity(order)) else "S"
    elif len(counts) == 2:
        repeated, = (code for code, n in counts.items() if n == 2)
        singleton, = (code for code, n in counts.items() if n == 1)
        answer = "r" if (repeated[1], -repeated[0]) > (singleton[1], -singleton[0]) else "s"
        result = mirror_cage_priority(mol, i)
        assert result is not None and result.descriptor == answer, (mask, i, codes)
        pair = [v for v, c in zip(ports, codes) if c == repeated]
        unique, = (v for v, c in zip(ports, codes) if c == singleton)
        assert {entry.atom for entry in result.entries} == set(pair)
        # The two continuing directions can be read off the isotope bits.
        # A+B is opposite the singleton. A+C is opposite the other repeated
        # neighbour. Hydrogen indices follow the eight carbons in cage().
        for entry in result.entries:
            other, = (v for v in pair if v != entry.atom)
            ab, ac = opposite[unique], opposite[other]
            directions = (ac, ab) if answer == "r" else (ab, ac)
            assert entry.order == (i, *directions, entry.atom + 8)
    else:
        answer = "-"
    return codes, answer


def run(sdf, jar, direct_all):
    base, maps, adjacent, opposite = geometry()
    observed, reps = orbit_words(base, maps, sdf, jar)
    # The all-strict sets are exactly geodesics of three edges between
    # antipodes. Retaining a path permits its identity and reversal. The
    # reversal flips all bits and exchanges its first and last axes, so it
    # preserves the orientation of the regular cage.
    geodesics = {sum(1 << i for i in (a, b, c, opposite[a]))
                 for a in range(8) for b in adjacent[a] for c in adjacent[b]
                 if opposite[a] in adjacent[c]}
    all_strict = {mask for mask, word in observed.items() if all(v in "RS" for v in word)}
    assert len(geodesics) == 24 and all_strict == geodesics
    for mask in all_strict:
        actions = [rev for p, rev in maps if transport(mask, observed[mask], p, rev)[0] == mask]
        assert actions == [0, 0] and mask.bit_count() == 4
    rows = []
    for mask in range(256):
        mol = molecule(base, mask)
        # Check signed transport also on raw structures that were not used
        # as orbit representatives, across the full enrichment range.
        if direct_all or mask % 11 == 0 or mask in (254, 255):
            assert full_word(mol, 8) == observed[mask]
        for i in range(8):
            codes, answer = check_site(mol, mask, i, adjacent, opposite)
            assert answer == observed[mask][i], (mask, i, codes, answer, observed[mask])
            rows.append((mask, reps[mask], i, ",".join(map(str, adjacent[i])),
                         ",".join(f"{a}{b}" for a, b in codes), len(set(codes)), answer))
    assert Counter(r[-1] for r in rows) == {"R": 384, "S": 384, "r": 576, "s": 576, "-": 128}
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write one row per indexed placement and carbon")
    parser.add_argument("--structures", type=Path, help="write 22 representative explicit-H models")
    parser.add_argument("--centres-jar", type=Path, default=os.environ.get("CENTRES_JAR"))
    parser.add_argument("--direct-all", action="store_true", help="also read all 256 patterns directly with RDKit")
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        rows = run(args.structures or Path(work) / "cube.sdf", args.centres_jar, args.direct_all)
    if args.output:
        with args.output.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("mark_bitmask", "representative_bitmask", "carbon", "carbon_ports",
                             "axis_codes_near_far", "distinct_codes", "descriptor"))
            writer.writerows(rows)
    print("256 patterns, 22 symmetry representatives and 2048 sites. "
          "384 R, 384 S, 576 r, 576 s, 128 unlabelled. "
          "All 1152 two-equal sites have opposite first-entry hands.")
