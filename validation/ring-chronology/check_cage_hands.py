"""Cross-check the cage census, graph records and uniform substitution law.

Without --short, run both complete enumerations. The comparison of the two
SMILES uses their common atom traversal, not the construction's block labels.
"""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path

import igraph
import numpy as np
from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cage_blocks import PAIR, audit, base, example, write_record
from cage_hands import LETTERS, actions, apply, census, parts, pfaffian, summary
from cage_reconstruction import evaluate, exceptional, products, refine
from frame_orbit import action, basis_of, permute, quotient, reduce_mask
from odd_correlations import krawtchouk
from site_skeleton import _check_map, _parse, _shape, _transport
from stereo_frame_key import molecular_key


def require(test):
    if not test:
        raise ArithmeticError("cage regression failed")


def check_symmetry():
    """Enumerate just the fixed sets of elements of prime order in S6."""
    from cage_hands import _fixed

    orderings = list(permutations(LETTERS))
    checks = []
    mixed = next(t for mask, t in products(3) if mask == 32771)
    for g in [
        (1, 0, 2, 3, 4, 5),
        (1, 0, 3, 2, 4, 5),
        (1, 0, 3, 2, 5, 4),
        (1, 2, 0, 3, 4, 5),
        (1, 2, 0, 4, 5, 3),
        (1, 2, 3, 4, 0, 5),
    ]:
        a, b = parts()[orderings.index(g)]
        counts = [_fixed(q, False) for q in (a, b)]
        words = []
        if min(counts):
            left, right = (
                [v for v in range(1 << 15) if apply(q, v) == v] for q in (a, b)
            )
            require(counts == [len(left), len(right)])
            words = [
                i + (j << 15)
                for i in left
                for j in right
                if pfaffian(i) == -pfaffian(j)
            ]
        vals = evaluate(np.array(words, np.uint32), mixed) if words else []
        survivors = [w for w, u in zip(words, vals, strict=True) if u == 0]
        require(
            all(
                any(apply(t, w) == w ^ ((1 << 30) - 1) for t in actions())
                for w in survivors
            )
        )
        checks.append(
            {
                "permutation": g,
                "fixed_in_parts": counts,
                "opposite": len(words),
                "mixed_cubic_counts": dict(sorted(Counter(map(int, vals)).items())),
                "verified_self": len(survivors),
            }
        )
    require([r["verified_self"] for r in checks] == [0, 0, 0, 0, 0, 16])
    return checks


def save(folder, name, text, indices):
    if folder:
        target = folder / name
        target.mkdir()
        (target / "record.smi").write_text(text + "\n", encoding="ascii")
        (target / "site-order.json").write_text(
            json.dumps(indices) + "\n", encoding="ascii"
        )


def single(word, order, folder, name):
    n = len(word)
    text, indices, mol, frames = write_record(base(n), word)
    expected = list(actions()) if n == 30 else [a for a, b in parts()]
    info = audit(mol, frames, 1, expected)
    require(info["automorphisms"] == len(expected))
    a = action(text, stated_tetrahedra=True)
    require(len(a.frames) == n and not a.fixed_basis)
    orbit = quotient(a)
    x = int(word[::-1], 2)
    images = {apply(g, x) ^ x for g in expected}
    dist = Counter(i.bit_count() for i in orbit)
    require(dist == Counter(i.bit_count() for i in images))
    first = next(
        (
            j
            for j in range(1, n + 1, 2)
            if sum(t * krawtchouk(n, d, j) for d, t in dist.items())
        ),
        0,
    )
    require(first == order and (a.mirror in orbit) == (order == 0))
    save(folder, name, text, indices)
    return {**info, "orbit_size": len(orbit), "first_odd_or_zero": first}


def compress(first, second):
    """Infer blocks from the bare action on SMILES tags, registered by traversal."""
    mol, frames = _parse(first)
    other, next_frames = _parse(second)
    idx = list(range(mol.GetNumAtoms()))
    shape = _shape(mol)
    _check_map(shape, _shape(other), idx)
    require(len(frames) == len(next_frames))
    alignment = _transport(frames, next_frames, idx)
    require(list(map(abs, alignment)) == list(range(1, len(frames) + 1)))
    delta = sum(1 << i for i, j in enumerate(alignment) if j < 0)
    graph = igraph.Graph(n=len(idx), edges=[(i, j) for i, j in shape[1] if i < j])

    def row(p):
        _check_map(shape, shape, p)
        signed = _transport(frames, frames, p)
        return tuple(abs(j) - 1 for j in signed), sum(
            1 << (abs(j) - 1) for j in signed if j < 0
        )

    colors = [0] * len(idx)
    for i, (_, (j,), _) in enumerate(frames, 1):
        colors[j] = i
    fixed = basis_of(row(p)[1] for p in graph.automorphism_group(color=colors, sh="fl"))
    # e_i and e_j have the same residue iff their joint flip is possible.
    blocks = {}
    for i in range(len(frames)):
        blocks.setdefault(reduce_mask(1 << i, fixed), []).append(i)
    blocks = list(blocks.values())
    n = len(blocks)
    require(n == 30 and len(fixed) == len(frames) - n)
    require(len({len(b) for b in blocks}) == 1)

    def compress_word(x):
        return sum((sum(x >> i & 1 for i in b) % 2) << j for j, b in enumerate(blocks))

    require(all(compress_word(x) == 0 for x in fixed))
    masks = {frozenset(b): j for j, b in enumerate(blocks)}
    gens = set()
    for p in graph.automorphism_group(sh="fl"):
        sigma, m = row(p)
        pi = tuple(masks[frozenset(sigma[j] for j in b)] for b in blocks)
        gens.add((pi, compress_word(m)))

    def orbit(x):
        members = {x}
        todo = [x]
        for w in todo:
            for p, m in gens:
                v = permute(w, p) ^ m
                if v not in members:
                    members.add(v)
                    todo.append(v)
        return members

    u = compress_word(delta)
    left, right = orbit(0), orbit(u)
    require(len(left) == len(right) == 1440 and left.isdisjoint(right))
    require(((1 << n) - 1) in left and (u ^ ((1 << n) - 1)) in right)
    own = Counter(v.bit_count() for v in left)
    require(own == Counter((u ^ v).bit_count() for v in right))
    cross = Counter(v.bit_count() for v in right)
    energies = [
        Fraction(
            sum((own[d] - cross[d]) * krawtchouk(n, d, j) for d in own | cross), 720
        )
        for j in range(31)
    ]
    require(energies[:7] == [0] * 6 + [Fraction(5632, 3)])
    return {
        "inferred_block_size": len(blocks[0]),
        "first_difference": 6 * len(blocks[0]),
        "common_self_histogram_after_projection": dict(sorted(own.items())),
        "squared_differences_at_multiples": [str(x) for x in energies],
    }


def blocks(width, folder):
    texts = []
    for side in "AB":
        report, text, indices = example(width, side)
        save(folder, f"r{width}-{side}", text, indices)
        texts.append(text)
    result = compress(*texts)
    require(result["inferred_block_size"] == width)
    if width <= 4:
        require(len({molecular_key(s, stated_tetrahedra=True) for s in texts}) == 2)
        a = action(texts[0], stated_tetrahedra=True)
        require(len(a.fixed_basis) == 30 * (width - 1) and len(quotient(a)) == 1440)
    del report["side"]
    if width & (width - 1) == 0:
        require(report["automorphisms"] == 1440 * (1 << (60 * (width - 1))))
    return {**report, **result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="create a new directory")
    parser.add_argument("--short", action="store_true")
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True)
    require(
        summary()["both_parts"]
        == {"classes": 746708, "self_mirror": 820, "mirror_pairs": 372944}
    )
    result = {
        "rdkit": rdBase.rdkitVersion,
        "igraph": igraph.__version__,
        "numpy": np.__version__,
    }
    result["prime_order"] = check_symmetry()
    test = exceptional(*(int(s[::-1], 2) for s in PAIR))
    require(test["means"] == ["2/9", "-2/15"])
    require(test["full_order_six"] == "5632/3")
    require(test["minimum_distance"] == 6)
    for i, row in enumerate(test["squared_differences_before_exchange"]):
        for j, v in enumerate(row):
            a, b = min(i, 15 - i), min(j, 15 - j)
            require((v != "0") == (a >= 2 and b >= 2 and a + b >= 5))
    if not args.short:
        counts = census()
        refined = refine()
        require(tuple(refined["last_pair"]) == PAIR)
        require(
            [s["tied_pairs"] for s in refined["steps"]]
            == [278786045278, 28670880138, 42747810, 1263, 1, 0]
        )
        require(set(refined["first_odd"]) == {"0", "3", "5"})
        for key, item in counts["full_by_order"].items():
            row = refined["first_odd"]["0" if key == "self" else key]
            require(all(row[k] == item[k] for k in ("classes", "labelled")))
        require(refined["first_odd"]["5"]["stabilizers"] == {1: 2480})
        result["censuses_agree"] = True
    cases = [
        ("0" * 15, 3, "half"),
        ("000100100000000011010111100000", 0, "self"),
        ("000100100000000111010100000000", 3, "cubic"),
        ("010110010000000010101001100000", 5, "quintic"),
    ]
    result["examples"] = {name: single(s, k, args.export, name) for s, k, name in cases}
    result["pairs"] = [
        blocks(r, args.export) for r in ([1, 2] if args.short else [1, 2, 3, 4, 5, 8])
    ]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
