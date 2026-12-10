#!/usr/bin/env python3
"""Check affine inverse counts against explicit hand enumeration and molecular CIP."""

import argparse
import sys
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))

from affine_ring_inverse import count, possible, solve
from check_halocycloalkane_priority import letters, molecule
from heterocycle_ring_recovery import _sites, assignments, read_ring_frame
from rdkit import Chem
from ring_cip_inverse_count import C, W


def encoded(hands):
    return "".join("." if h is None else str(int(h)) for h in hands)


def brute_rows(sites):
    _, pairs = _sites(sites)
    choices = [(False, True) if p and p[0] != p[1] else (None,) for p in pairs]
    return [
        (encoded(h), tuple(r.descriptor for r in assignments(sites, h)))
        for h in product(*choices)
    ]


def molecular_rows(smiles):
    mol = Chem.MolFromSmiles(smiles, sanitize=False)
    Chem.SanitizeMol(mol)
    ring, sites, initial = read_ring_frame(mol)
    rows = []
    choices = [(None,) if v is None else (False, True) for v in initial]
    for h in product(*choices):
        m = Chem.Mol(mol)
        for i, bit in enumerate(h):
            if bit != initial[i]:
                m.GetAtomWithIdx(ring[i]).InvertChirality()
        rows.append((encoded(h), tuple(letters(m, ring))))
    return sites, rows


def check_rows(sites, rows, rng):
    n = len(sites)
    observed = {target for _, target in rows}
    queries = set(observed)
    for target in sorted(observed, key=repr):
        queries.add(tuple(v if rng.random() < 0.5 else "?" for v in target))
    queries.update((v,) * n for v in (None, "?", "r", "S"))
    active = [i for i, v in enumerate(rows[0][0]) if v != "."]
    cases = 0
    for j, target in enumerate(sorted(queries, key=repr)):
        equations = []
        if j % 3 == 0 and active:
            equations = [
                ([active[0], active[-1]], j % 2),
                ([active[0], active[0], active[len(active) // 2]], (j // 3) % 2),
            ]
        matching = {
            word
            for word, out in rows
            if all(v == "?" or v == y for v, y in zip(target, out, strict=True))
        }
        if equations:
            assert count(sites, target) == len(matching)
        expected = {
            word
            for word in matching
            if all(
                sum(int(word[k]) for k in indices) % 2 == rhs
                for indices, rhs in equations
            )
        }
        result = solve(sites, target, equations=equations, limit=len(rows))
        assert result.count == len(expected) and set(result.examples) == expected, (
            sites,
            target,
            equations,
        )
        assert len(result.examples) == len(expected)
        if j % 5 == 0:
            cut = solve(sites, target, limit=1, equations=equations)
            assert (
                len(cut.examples) == min(1, len(expected))
                and set(cut.examples) <= expected
            )
            assert possible(sites, target, equations=equations) == bool(expected)
            assert count(sites, target, equations=equations) == len(expected)
        cases += 1
    return cases


def invalid_inputs():
    sites = [(17, 1), 8, (1, 17)]
    for data, target, kwargs in (
        (sites, "??", {}),
        (sites, "??.", {}),
        (sites, "???", {"limit": True}),
        (sites, "???", {"limit": -1}),
        (sites, "???", {"equations": [([1], 1)]}),
        (sites, "???", {"equations": [([3], 0)]}),
        (sites, "???", {"equations": [([-1], 0)]}),
        (sites, "???", {"equations": [([True], 0)]}),
        (sites, "???", {"equations": [([0], 2)]}),
        (sites, "???", {"equations": [([0], 0.5)]}),
        ([(1, 17)] * 2, "??", {}),
        ([(1, (1, 9, 17))] * 3, "???", {}),
    ):
        try:
            solve(data, target, **kwargs)
        except ValueError:
            continue
        raise AssertionError((data, target, kwargs))
    assert count(sites, "???", equations=[([0, 0], 1)]) == 0
    assert count(sites, "???", equations=[([], 1)]) == 0
    assert count(sites, "???", equations=[([], 0)]) == 4


def large():
    # The 64 reflected pairs must have equal hands for Rule 5, and choosing
    # 'r' fixes the focus relative to its first donor. Each pair is otherwise free.
    sites = [((9, 9, 9), 1)] * 129
    target = "r" + "?" * 128
    result = solve(sites, target, limit=3)
    assert result.count == 2**64 and len(set(result.examples)) == 3
    for h in result.examples:
        assert all(h[i] == h[-i] for i in range(1, 65))
    assert count(sites, "?" * 129) == 2**129


def c48():
    result = solve([(17, 1)] * 48, W + C, limit=2)
    assert result.count == 1287 and len(set(result.examples)) == 2
    for h in result.examples:
        m = molecule([17] * 48, [v == "1" for v in h])
        assert "".join(letters(m, range(48))) == W + C
    print("C48 affine count 1,287; both requested examples agree with RDKit.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--c48", action="store_true", help="also run the full 48-site count"
    )
    args = cli.parse_args()
    rng = Random(1452)
    cases = 0
    for sites in (
        [(17, 1)] * 8,
        [(1, 17), (17, 1)] * 3,
        [((9, 9, 9), (1, 1, 1)), 8, (1, 17), 16, (17, 1), 8],
        [(1, (9, 9, 1)), ((1, 9, 9), 1), (1, 1), (1, 1)],
        [(1, 1), 8, 16],
        [(1, 17), 8, 16],
    ):
        cases += check_rows(sites, brute_rows(sites), rng)
    graphs = 0
    for smiles in (
        "O1[C@H](F)[C@H](O)[C@H](F)1",
        "S1[C@H](F)[C@H](O)[C@H](F)1",
        "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O",
    ):
        sites, rows = molecular_rows(smiles)
        graphs += len(rows)
        cases += check_rows(sites, rows, rng)
    invalid_inputs()
    large()
    print(
        f"{cases} inverse queries passed, including controls from {graphs} RDKit graphs; "
        "the 129-site single-r count is 2^64."
    )
    if args.c48:
        c48()


if __name__ == "__main__":
    main()
