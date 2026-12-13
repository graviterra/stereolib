"""Find all nearest E/Z assignments for three certified ring projections.

The word length selects a fixed design from the flow-closure supplement.
Use --projection to check that an observation matches that design.
Site indices are zero-based in traversal order. A nearest word assumes
the fewest possible letter errors. A tie is always reported in full.
"""

import argparse
import json
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import combinations
from operator import xor
from pathlib import Path

import balanced_ring_closure as balanced
import golay_ring_closure as golay
from affine_ring_closure import null_basis
from contact_codes import transpose
from polyene_projection import increments

# Sorted-key JSON digests pin the observations for which sufficiency was
# proved. Matching the rounded rises alone would only certify necessity.
REGISTERED = {
    23: "134b31b9ce86325e4c055a1ae29a80a52ff4363a3e3f2583d0df5044c9a4fcac",
    24: "3b4f07dcfe7892497bd040dbdece5030218bd40f284500361d09f2bab8d55232",
    31: "aa1e061deef6d95c50aedbf6d48a3450560dbc584aeb7528fb95e0a020b6a676",
}


def coefficients(n):
    if n == 31:
        return balanced.build(list(range(1, 32)), 5)[1]
    return golay.build(n)[1]


def check_projection(view, n):
    data = json.dumps(view, sort_keys=True, separators=(",", ":")).encode("ascii")
    if sha256(data).hexdigest() != REGISTERED[n]:
        raise ValueError(
            "the observation does not match the registered design for this length"
        )
    arms, drift = increments(view)
    tick = view["units_per_angstrom"] // (10**11 if n == 31 else 10**15)
    for pair, target in zip(arms, coefficients(n), strict=True):
        for (lo, hi), integer in zip(pair, target, strict=True):
            centre = integer * tick
            if not lo <= centre <= hi:
                raise ValueError("inconsistent arm coefficient")
            drift += max(centre - lo, hi - centre)
    if drift >= tick:
        raise ValueError("insufficient precision to certify the closure")


@lru_cache(maxsize=3)
def decoder(n):
    """Syndrome table of all minimum-weight corrections in the given code."""
    if n not in REGISTERED:
        raise ValueError("expected 23, 24, or 31 sites")
    if n == 31:
        columns = tuple(range(1, 32))
        radius = 1
    else:
        columns = transpose(null_basis(golay.canonical_generators(n), n), n)
        radius = n - 20
    leaders = {}
    for weight in range(radius + 1):
        for errors in combinations(range(n), weight):
            key = reduce(xor, (columns[j] for j in errors), 0)
            if key not in leaders:
                leaders[key] = [errors]
            elif len(leaders[key][0]) == weight:
                leaders[key].append(errors)
    return columns, leaders


def nearest(word):
    if not isinstance(word, str) or set(word) - {"E", "Z"}:
        raise ValueError("word must use only E and Z")
    columns, leaders = decoder(len(word))
    syndrome = reduce(
        xor, (x for x, c in zip(columns, word, strict=True) if c == "E"), 0
    )
    return tuple(leaders[syndrome])


def parity_tree(choices, indices):
    """Locate a correction by comparing true and reported parity on <=2 sites."""
    if len(indices) == 1:
        return {"repair_index": indices[0]}
    cut = min(2, len(indices) // 2)
    return {
        "sites": [choices[j][0] for j in indices[:cut]],
        "different": parity_tree(choices, indices[:cut]),
        "same": parity_tree(choices, indices[cut:]),
    }


def repair(word, *, projection=None):
    candidates = nearest(word)
    n = len(word)
    if projection is not None:
        check_projection(projection, n)
    corrections = []
    for positions in candidates:
        corrected = "".join(
            "ZE"[(c == "E") ^ (i in positions)] for i, c in enumerate(word)
        )
        if n == 31:
            signs = balanced.lift(list(range(1, 32)), 5, corrected)
        else:
            signs = golay.lift(corrected)
        corrections.append({"flip_sites": positions, "word": corrected, "signs": signs})
    return {
        "reported": word,
        "projection_checked": projection is not None,
        "distance": len(candidates[0]),
        "unique": len(candidates) == 1,
        "repairs": corrections,
        "parity_vs_report": parity_tree(candidates, range(len(candidates))),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="23, 24 or 31 E/Z letters")
    parser.add_argument(
        "--projection", type=Path, help="registered projection JSON from the supplement"
    )
    args = parser.parse_args()
    try:
        options = {}
        if args.projection is not None:
            view = json.loads(args.projection.read_text(encoding="ascii"))
            if not isinstance(view, dict):
                raise ValueError("expected a registered projection object")
            options["projection"] = view
        print(json.dumps(repair(args.word, **options), indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
