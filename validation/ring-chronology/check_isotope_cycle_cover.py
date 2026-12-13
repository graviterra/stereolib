"""Count exact covers directly from intersections of isotope graph maps.

The molecular calculation uses the isotope sets and the automorphisms of
the stripped files. It does not use branch words, the target chain, parity
equations or the exact-cover solver. They supply independent controls.
"""

import argparse
import sys
from collections import Counter
from math import factorial
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from branch_exact_cover import analyze, encode
from exact_cover import read_json, verify
from isotope_cycle_cover import export, read_population
from stereo_branch_law import compare


def _marked(m):
    selected = frozenset(a.GetIdx() for a in m.GetAtoms() if a.GetIsotope() == 13)
    # Check the induced cycle without relying on any computed ring lists.
    pending = [next(iter(selected))]
    seen = set()
    while pending:
        i = pending.pop()
        if i in seen:
            continue
        seen.add(i)
        nbrs = {a.GetIdx() for a in m.GetAtomWithIdx(i).GetNeighbors()} & selected
        assert len(nbrs) == 2
        pending.extend(nbrs - seen)
    assert seen == selected
    return selected


def _matches(x, y, limit):
    maps = y.GetSubstructMatches(
        x, useChirality=True, uniquify=False, maxMatches=limit + 1
    )
    assert len(maps) <= limit
    return set(maps)


def _classes(rows):
    plain = Chem.Mol(rows[0][0])
    for a in plain.GetAtoms():
        a.SetIsotope(0)
    maps = sorted(_matches(plain, plain, 512))
    data = [Counter(map(_marked, side)) for side in rows]
    samples = {_marked(m): m for side in rows for m in side}

    def move(g, state):
        return frozenset(g[i] for i in state)

    pending = set(samples)
    constraints = []
    while pending:
        start = min(pending, key=sorted)
        orbit = {move(g, start) for g in maps}
        pending -= orbit
        left, right = ({s for s in orbit if d[s]} for d in data)
        assert all(sum(d[s] for s in orbit) == 4 for d in data)
        assert len(left) == len(right) == len(orbit) // 2
        for side in data:
            assert len({side[s] for s in orbit if side[s]}) == 1
        end = min(right, key=sorted)
        actual = _matches(samples[start], samples[end], len(maps))
        assert actual == {g for g in maps if move(g, start) == end}
        allowed = 0
        for j, g in enumerate(maps):
            image = {move(g, s) for s in left}
            if image == right:
                allowed |= 1 << j
            else:
                assert image.isdisjoint(right)
        assert 2 * allowed.bit_count() == len(maps)
        constraints.append(allowed)
    return len(maps), constraints


def _separating(size, constraints, k):
    # The empty intersection after at least one draw means disjoint supports.
    states = Counter({(1 << size) - 1: 1})
    for i in range(1, k + 1):
        next_states = Counter()
        for previous, n in states.items():
            for allowed in constraints:
                next_states[previous & allowed] += n
        states = next_states
        assert sum(states.values()) == len(constraints) ** i
        yield states[0]


def check(examples, folder, stem, write):
    instance = read_json(examples / f"{stem}.json")
    proof = read_json(examples / f"{stem}-proof.json")
    assert verify(instance, proof)
    triples = stem != "empty"
    directory = folder / stem
    if write:
        export(instance, directory, triples=triples)
    paths = [directory / f"{s}.sdf" for s in ("left", "right")]
    rows = [list(Chem.SDMolSupplier(str(f), removeHs=False)) for f in paths]
    size, constraints = _classes(rows)
    k = 6 if triples else 4
    counts = list(_separating(size, constraints, k + 2))
    assert not any(counts[: k - 1]) and counts[k - 1] == factorial(k) * proof["count"]
    assert counts[k - 1 :] == {
        "yes": [720, 30240, 735840],
        "late": [720, 30240, 776160],
        "no": [0, 0, 40320],
    }.get(stem, counts[k - 1 :])
    # Cross-check all indexed records and the solver on the original problem.
    left, right, _ = encode(instance, triples)
    r = len(next(iter(left)))
    assert size == 2**r and len(constraints) * 4 == sum(left.values())
    assert [read_population(f, r) for f in paths] == [left, right]
    analysis = analyze(instance, triples)
    assert analysis["threshold"] == k and analysis["count"] == proof["count"]
    assert compare(left, right)["first_difference"] == next(
        (i for i, v in enumerate(counts, 1) if v), None
    )
    for side in rows:
        for m in side:
            assert len(_marked(m)) == 8 * r - 3
            assert m.GetNumBonds() - m.GetNumAtoms() + 1 == 2 * r + 1
            assert not any(a.GetChiralTag() for a in m.GetAtoms())
    formula = rdMolDescriptors.CalcMolFormula(rows[0][0], separateIsotopes=True)
    print(
        stem,
        formula,
        "maps",
        size,
        "classes",
        len(constraints),
        "K",
        k,
        "separating",
        counts[k - 1 :],
        "covers",
        counts[k - 1] // factorial(k),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-dir", type=Path)
    mode.add_argument("--read-dir", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion)
    for stem in ("yes", "late", "no", "multiple", "empty"):
        check(
            args.examples,
            args.write_dir or args.read_dir,
            stem,
            args.write_dir is not None,
        )


if __name__ == "__main__":
    main()
