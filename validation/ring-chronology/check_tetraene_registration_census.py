"""Enumerate all 4096 indexed C16 tetraenes and test the three projected identifiers.

Each of four alkene motifs gets a digit 0..7, whose binary expansion is
(G,C,D) in that order. G is the ring-arm E bit and C and D mark both vinyl
carbons or both vinyl hydrogens. Each identifier is full Standard InChI text.
No AuxInfo or atom maps are used. Use --export DIR for the complete orbit
table and the three two-member collision classes.
"""

import argparse
import csv
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random

from check_tetraene_feature_registration import build, read_orbit, standard
from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi

MASKS = ("GCD", "GC", "GD", "CD")
SITES = tuple(product((0, 1), repeat=3))


def orbit(word):
    """Rotations of each of the two traversals of the indexed ring."""
    return {order[j:] + order[:j] for order in (word, word[::-1]) for j in range(4)}


def mask_word(word, mask):
    bitmask = sum(1 << i for i, channel in enumerate("DCG") if channel in mask)
    return tuple(digit & bitmask for digit in word)


def code(word):
    return "".join(str(x) for x in word)


def census():
    rng = Random(1903)
    by_identifier = {mask: {} for mask in MASKS}
    by_projected_orbit = {mask: {} for mask in MASKS}
    full_orbits = defaultdict(set)
    summaries = {}
    for word in product(range(8), repeat=4):
        sites = tuple(SITES[x] for x in word)
        identifiers = []
        for mask in MASKS:
            mol = build(sites, mask)
            value = standard(mol, mask)
            shuffled = Chem.RenumberAtoms(
                mol, rng.sample(range(mol.GetNumAtoms()), mol.GetNumAtoms())
            )
            assert standard(shuffled, mask) == value, (word, mask)
            # Compute the native ID before taking the dihedral quotient. Test
            # both directions, so merging distinct or splitting equivalent
            # records is detected separately at every feature projection.
            key = min(orbit(mask_word(word, mask)))
            assert by_identifier[mask].setdefault(value, key) == key
            assert by_projected_orbit[mask].setdefault(key, value) == value
            identifiers.append(value)
        full_orbits[identifiers[0]].add(word)
        assert summaries.setdefault(identifiers[0], tuple(identifiers[1:])) == tuple(
            identifiers[1:]
        )

    grouped = defaultdict(list)
    table = []
    for full, words in full_orbits.items():
        rep = min(words)
        assert words == orbit(rep)
        decoded, status, message, _ = rdinchi.InchiToMol(full)
        assert decoded is not None and (status, message) == (0, "")
        assert read_orbit(decoded) == {tuple(SITES[d] for d in w) for w in words}
        pair_ids = summaries[full]
        grouped[pair_ids].append((code(rep), full))
        table.append((code(rep), len(words), full, *pair_ids))

    assert sum(map(len, full_orbits.values())) == 4096
    assert [len(by_identifier[m]) for m in MASKS] == [666, 55, 55, 55]
    assert Counter(map(len, grouped.values())) == {1: 660, 2: 3}
    collisions = []
    for ids, members in grouped.items():
        if len(members) == 2:
            (a, left), (b, right) = sorted(members)
            collisions.append((a, b, left, right, *ids))
    return sorted(table), sorted(collisions)


def write(path, header, rows):
    with path.open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    table, collisions = census()
    print(
        f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}: "
        "4096 indexed assignments, 666 full identifiers; "
        "55 identifiers for each two-channel projection."
    )
    print("663 tuples of projected identifiers: 660 singletons and three pairs.")
    for a, b, *_ in collisions:
        print(a, b, sep="\t")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        write(
            args.export / "census.tsv", ("representative", "orbit_size", *MASKS), table
        )
        write(
            args.export / "collisions.tsv",
            ("left", "right", "left_GCD", "right_GCD", *MASKS[1:]),
            collisions,
        )


if __name__ == "__main__":
    main()
