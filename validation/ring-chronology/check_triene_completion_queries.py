"""Round-trip possible and necessary even E parity for the indexed, neutral triene.

Each ? independently admits E and Z before conditioning on the parity relation.
These molecular queries are for a single unsubstituted cyclododeca-1,5,9-triene
target. The truth oracle enumerates full words compatible with a partial input.
"""
import argparse
import csv
from itertools import product
from math import comb
from pathlib import Path

from check_triene_parity_query import (
    OPS,
    candidate,
    combine,
    make_query,
    ring_text,
    site_predicate,
)
from rdkit import Chem, rdBase


def possible_even_query():
    scaffold = Chem.MolFromSmarts(ring_text("???"))
    for atom in scaffold.GetAtoms():
        hydrogens = 1 if atom.GetIdx() % 4 in (1, 2) else 2
        atom.ExpandQuery(Chem.AtomFromSmarts(f"[D2H{hydrogens}+0]"), OPS.COMPOSITE_AND)

    all_assigned = Chem.MolFromSmarts("[C]")
    for site in range(3):
        assigned = site_predicate(site, "E")
        combine(assigned, site_predicate(site, "Z"), OPS.COMPOSITE_OR)
        combine(all_assigned, assigned, OPS.COMPOSITE_AND)

    # Within the carbon scaffold, C XOR all_assigned means some site is unknown.
    some_unknown = Chem.MolFromSmarts("[C]")
    combine(some_unknown, all_assigned, OPS.COMPOSITE_XOR)
    odd_z = site_predicate(0, "Z")
    for site in (1, 2):
        combine(odd_z, site_predicate(site, "Z"), OPS.COMPOSITE_XOR)
    combine(odd_z, some_unknown, OPS.COMPOSITE_OR)
    combine(scaffold, odd_z, OPS.COMPOSITE_AND)
    return scaffold


BUILDERS = {"possible": possible_even_query, "necessary": make_query}


def read_queries(directory):
    result = {}
    for name in BUILDERS:
        query, = Chem.JSONToMols((directory / f"{name}-even.rdkit.json").read_text())
        result[name] = query
    return result


def truth(pattern):
    outcomes = [
        word.count("E") % 2 == 0
        for word in product("EZ", repeat=3)
        if all(mark == "?" or mark == state for mark, state in zip(pattern, word, strict=True))
    ]
    return any(outcomes), all(outcomes)


def even_completions(pattern):
    choices = ["EZ" if mark == "?" else mark for mark in pattern]
    return frozenset("".join(word) for word in product(*choices) if word.count("E") % 2 == 0)


def verify_supported_domains():
    counts = []
    for n in range(1, 9):
        supports = {even_completions(p) for p in product("EZ?", repeat=n)}
        counts.append(len(supports))
        assert len(supports) == 1 + 2 ** (n - 1) + sum(
            comb(n, d) * 2 ** (n - d) for d in range(2, n + 1))
        for support in supports:
            domains = [{w[i] for w in support} for i in range(n)]
            rebuilt = {"".join(w) for w in product(*domains) if w.count("E") % 2 == 0}
            assert rebuilt == support
    # Both records initially admit both parities. Learning that site 1 is E
    # excludes even parity in one and forces it in the other.
    assert truth("?ZZ") == truth("?EZ") == (True, False)
    assert truth("EZZ") == (False, False) and truth("EEZ") == (True, True)
    return counts


def replay(queries):
    rows = []
    for letters in product("EZ?", repeat=3):
        pattern = "".join(letters)
        expected = truth(pattern)
        target = candidate(pattern)
        # All rotations and reversals of the atom table, with stereo retained.
        for step in (1, -1):
            for start in range(12):
                order = [(start + step * i) % 12 for i in range(12)]
                mol = Chem.RenumberAtoms(target, order)
                actual = tuple(mol.HasSubstructMatch(queries[name], useChirality=True)
                               for name in ("possible", "necessary"))
                assert actual == expected, (pattern, start, step, expected, actual)
        rows.append((pattern, *map(int, expected)))

    for text in ("C1CCCCCCCCCCC1", "CC=CCCC=CCCC=CC",
                 ring_text("???").replace("C1", "C1(C)", 1)):
        control = Chem.MolFromSmiles(text)
        assert all(not control.HasSubstructMatch(q, useChirality=True) for q in queries.values())
    assert sum(row[1] for row in rows) == 23 and sum(row[2] for row in rows) == 4
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", type=Path, help="generate and verify both queries and the truth table")
    mode.add_argument("--read", type=Path, help="verify saved queries and the truth table")
    args = parser.parse_args()
    directory = args.write or args.read
    if args.write:
        directory.mkdir(parents=True, exist_ok=True)
        for name, build in BUILDERS.items():
            (directory / f"{name}-even.rdkit.json").write_text(Chem.MolToJSON(build()) + "\n")
    rows = replay(read_queries(directory))
    counts = verify_supported_domains()
    headings = ("indexed_input", "even_possible", "even_necessary")
    table = directory / "membership.tsv"
    if args.write:
        with table.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(headings)
            writer.writerows(rows)
    with table.open(newline="") as stream:
        saved = list(csv.reader(stream, delimiter="\t"))
    assert saved == [[str(value) for value in row] for row in [headings, *rows]]
    print("Distinct even-completion sets at widths 1 through 8:", *counts)
    print(f"RDKit {rdBase.rdkitVersion}: 27 patterns × 24 atom orders per query. "
          "4 forced even, 19 admit both parities, 4 exclude even. Three scaffold controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for this replay.")
    main()
