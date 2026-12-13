"""Replay the mixed ring compiler, including the three-carbon switch.

Requires python-flint. Exports examples to a new directory if requested.
The graph reader sees shuffled, independently reoriented bonds and
renumbered atoms. It receives no coefficients, frame, or site labels.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_mixed_musical_switch import musical_tables
from mixed_ring_geometry import render
from mixed_ring_layout import alphabet, carbon_count, design, mirror
from mixed_ring_projection import report, signings

MIXED = {
    "centres": 2,
    "cores": [1, 2, 3, 4],
    "words": ["RSZMEP", "SRZPEM", "RREPEM", "SSEMEP"],
}


def renamed(data, rng):
    perm = list(range(len(data["xy"])))
    rng.shuffle(perm)
    xy = [None] * len(perm)
    for i, k in enumerate(perm):
        xy[k] = data["xy"][i]
    bonds = []
    for i, j, k in data["bonds"]:
        a, b = perm[i], perm[j]
        bonds.append([a, b, k] if rng.randrange(2) else [b, a, k])
    rng.shuffle(bonds)
    return {**data, "xy": xy, "bonds": bonds}


def verify(data, rng, switch=None, save=None, tag=None):
    parts, weights = design(data, switch=switch)
    embed = render(parts, weights)
    d = embed.drawing
    h, cores = data["centres"], data["cores"]
    pure = not h and all(k % 2 for k in cores)
    want = Counter(data["words"] * (1 + pure))
    slots = len(data["words"]) // (1 if pure else 2)
    if switch:
        b = switch.bit_length()
        slots = 2 * ((b << (h + len(cores) - int(not pure))) + b - 1)
    assert len(d["xy"]) == carbon_count(h, cores, slots)
    ans = report(renamed(d, rng))
    assert ans["components"] == len(weights)
    assert ans["candidate_sign_counts"] == want, (data, ans)
    if save and tag:
        assert report(d) == ans
        lifts = 0
        for signs in signings([(w, w) for w in weights], 0):
            xyz = embed.integers(signs)
            assert all(list(p[:2]) == q for p, q in zip(xyz, d["xy"], strict=True))
            lifts += 1
        assert lifts == sum(want.values())
        for suffix, obj in (("input", data), ("xy", d), ("counts", ans)):
            (save / f"{tag}-{suffix}.json").write_text(json.dumps(obj, indent=2) + "\n")
    return d, weights


def robust_switch(rng, save):
    reps = ["R" + "".join(t) for t in product("ZE", "MP", "ZE")]
    odd = sum(1 << i for i, w in enumerate(reps) if (w.count("E") + w.count("P")) % 2)
    table = {}
    totals = 0
    settings = set()
    for mask in range(256):
        words = [
            x for i, w in enumerate(reps) if (mask >> i) & 1 for x in (w, mirror(w))
        ]
        tags = {odd: "odd", 255 - odd: "even", 0: "empty", 255: "full"}
        data = {"centres": 1, "cores": [1, 2, 3], "words": words}
        d, w = verify(data, rng, 1, save, tags.get(mask))
        if not mask:
            base, fixed = d, w[1:]
        assert w[1:] == fixed
        assert {k: v for k, v in d.items() if k != "xy"} == {
            k: v for k, v in base.items() if k != "xy"
        }
        settings.add(w[0])
        table[mask] = d["xy"], words
        totals += len(words)
    assert len(settings) == 256
    changed = []
    maximum = 0
    for i in range(len(base["xy"])):
        coords = {tuple(p[i]) for p, _ in table.values()}
        if len(coords) > 1:
            changed.append(i)
            assert len(coords) == 256
            for axis in zip(*coords, strict=True):
                maximum = max(maximum, max(axis) - min(axis))
    assert changed == [4, 5, 6]
    even_words, odd_words = [table[k][1] for k in (255 - odd, odd)]
    assert set(even_words).isdisjoint(odd_words)
    for ids in combinations(range(4), 3):
        for group in (even_words, odd_words):
            counts = Counter("".join(w[i] for i in ids) for w in group)
            assert len(counts) == 8 and set(counts.values()) == {1}
    return {
        "tables": len(settings),
        "sign_assignments": totals,
        "carbons": len(base["xy"]),
        "components": 1 + len(fixed),
        "changed": changed,
        "grid": base["units_per_angstrom"],
        "largest_component_change_ticks": maximum,
        "even": even_words,
        "odd": odd_words,
    }


def replay_counts(rng, save):
    # Exhaust all 4^2 and 8^2 tables on two inequivalent mirror orbits.
    total = 0
    signs = 0
    for limit, reps, h, cores in (
        (3, ["Z", "E"], 0, [1]),
        (7, ["ZM", "EM"], 0, [3, 2]),
    ):
        for i, j in product(range(limit + 1), repeat=2):
            words = reps[0:1] * i + reps[1:] * j
            if limit == 7:
                words += list(map(mirror, words))
            tag = "counts" if (limit, i, j) == (7, 5, 7) else None
            d, w = verify(
                {"centres": h, "cores": cores, "words": words}, rng, limit, save, tag
            )
            if i == j == 0:
                base, fixed = d, w[1:]
            assert (
                fixed == w[1:] and d["units_per_angstrom"] == base["units_per_angstrom"]
            )
            assert d["bonds"] == base["bonds"]
            assert all(
                a == b
                for k, (a, b) in enumerate(zip(d["xy"], base["xy"], strict=True))
                if k not in (4, 5, 6)
            )
            total += 1
            signs += 2 * (i + j)
    return {"tables": total, "sign_assignments": signs}


def replay_music(rng, save):
    tables = musical_tables()
    if save:
        (save / "music.json").write_text(json.dumps(tables, indent=2) + "\n")
    readings = []
    for i, data in enumerate(tables):
        parts, w = design(tables, table=i)
        d = render(parts, w).drawing
        if not i:
            base, fixed = d, w[1:]
        assert fixed == w[1:] and d["bonds"] == base["bonds"]
        assert d["units_per_angstrom"] == base["units_per_angstrom"]
        assert [
            j
            for j, (a, b) in enumerate(zip(d["xy"], base["xy"], strict=True))
            if a != b
        ] == ([4, 5, 6] if i else [])
        ans = report(renamed(d, rng))
        assert ans["components"] == len(w) and ans["candidate_sign_counts"] == Counter(
            data["words"]
        )
        readings.append(sum(ans["candidate_sign_counts"].values()))
        if save:
            for suffix, obj in (("xy", d), ("counts", ans)):
                (save / f"music-{i}-{suffix}.json").write_text(
                    json.dumps(obj, indent=2) + "\n"
                )
    return {"carbons": len(base["xy"]), "components": 1 + len(fixed), "words": readings}


def tests(save):
    rng = Random(4711)
    d, w = verify(MIXED, rng, save=save, tag="mixed")
    extra = 0
    for h, cores in (
        [(i, []) for i in range(1, 8)]
        + [(0, [k]) for k in range(1, 17)]
        + [(3, list(range(1, 17))), (0, [100]), (2, [1, 2, 1, 2])]
    ):
        word = "".join(rng.choice(p) for p in alphabet(h, cores))
        for rows in ([], [word, mirror(word)] * 2):
            verify({"centres": h, "cores": cores, "words": rows}, rng)
            extra += 1
    for bad, options in [
        ({"centres": 1, "cores": [], "words": ["R"]}, {}),
        ({"centres": 0, "cores": [2], "words": ["E"]}, {}),
        ({"centres": 0, "cores": [1], "words": ["E", "E"]}, {"switch": 1}),
        ({"centres": 10**30, "cores": [], "words": []}, {"switch": 1}),
        ({"centres": 0, "cores": [10**30], "words": []}, {}),
        (MIXED, {"switch": 0}),
        (MIXED, {"capacity": -1}),
        ([MIXED], {"table": 1}),
        ([MIXED, MIXED], {"table": 0, "switch": 2}),
        ([MIXED, {"centres": 1, "cores": [], "words": []}], {"table": 0}),
    ]:
        try:
            design(bad, max_carbons=50000, **options)
        except ValueError:
            continue
        raise AssertionError(bad)
    return {
        "mixed": {"carbons": len(d["xy"]), "components": len(w)},
        "other_sparse": extra,
        "support_switch": robust_switch(rng, save),
        "multiplicity_switch": replay_counts(rng, save),
        "music": replay_music(rng, save),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", type=Path)
    folder = parser.parse_args().examples
    if folder:
        folder.mkdir(parents=True, exist_ok=False)
    print(json.dumps(tests(folder), indent=2))
