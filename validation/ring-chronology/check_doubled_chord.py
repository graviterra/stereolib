"""Three-bit parity from unlabelled pair counts on a 24-mark ring.

Without --export use only integer and rational checks. With --export also
write the four carriers as V3000, read them back, and independently
decode the three bits using just the unlabelled carbon coordinates.
"""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import dist, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_ring_deck_inverse import lengths, rule
from flexible_six import require
from ring_deck_geometry import positions


def trisets(h, allowed):
    """All nonempty cliques through zero, with no identification by reflection."""

    def extend(row, possible):
        yield row
        for i, z in enumerate(possible):
            yield from extend(
                (*row, z),
                [j for j in possible[i + 1 :] if min(j - z, h - j + z) in allowed],
            )

    return extend((0,), [i for i in range(1, h) if min(i, h - i) in allowed])


def tally(s, h):
    return Counter(min(b - a, h - b + a) for a, b in combinations(sorted(s), 2))


def read(hist):
    require(set(hist) <= {1, 3, 4, 8, 9, 11}, "forbidden lag")
    require(all(hist[g] + hist[12 - g] == 1 for g in (1, 3, 4)), "projected counts")
    return "".join("ZE"[hist[g]] for g in (11, 9, 8))


def canonical(points):
    return min(
        tuple(sorted((e * (j - i)) % 24 for j in points))
        for e in (1, -1)
        for i in points
    )


def census():
    valid = set()
    sizes = Counter()
    for s in trisets(24, {1, 3, 4, 8, 9, 11}):
        sizes[len(s)] += 1
        h = tally(s, 24)
        require(len(s) <= 3, "large clique")
        if len(s) == 3 and h[1] + h[11]:
            valid.add((canonical(s), read(h)))
    require(len(valid) == 4, "four configurations")
    return sizes, valid


def higher(n):
    """Replay the general three-sum construction, including all maximal lifts."""
    p = max(5, n | 1)
    while any(p % i == 0 for i in range(3, isqrt(p) + 1, 2)):
        p += 2
    base = 3 * p
    notes = [i + base * (i**2 % p) + base**2 * (i**3 % p) for i in range(n)]
    h = 2 * (3 * max(notes) // 2 + 1)
    sums = Counter(sum(t) % h for t in combinations_with_replacement(notes, 3))
    require(max(sums.values()) == 1, "triple collision")
    edges = [(i, j, abs(notes[i] - notes[j])) for i, j in combinations(range(n), 2)]
    allowed = {g for _, _, g in edges}
    projected = Counter(len(row) for row in trisets(h, allowed))
    require(max(projected) == n and projected[n] == 2 * n, "unexpected projections")
    cuts = set()
    for rest in product((0, 1), repeat=n - 1):
        v = (0, *rest)
        hist = tally([a + h * b for a, b in zip(notes, v, strict=True)], 2 * h)
        cut = tuple(hist[h - g] for _, _, g in edges)
        require(cut == tuple(v[i] ^ v[j] for i, j, _ in edges), "cut mismatch")
        cuts.add(cut)
    require(len(cuts) == 2 ** (n - 1), "lift collision")
    return {
        "notes": notes,
        "marks": 2 * h,
        "rooted_sizes": projected,
        "cuts": len(cuts),
    }


def lifted(tables):
    for a, b in product((0, 1), repeat=2):
        sites = sorted((0, 1 + 12 * a, 4 + 12 * b))
        bits = "".join(str((i in sites) ^ (i % 2)) for i in range(24))
        word = read(tally(sites, 24))
        require(word == "".join("ZE"[d] for d in (a, a ^ b, b)), "XOR")
        require((canonical(sites), word) in tables, "missing lift")
        yield word, sites, bits


def recover(means):
    x, y, z = map(Fraction, means)
    law = {
        "ZZZ": 1 - (x + y + z) / 2,
        "ZEE": (y + z - x) / 2,
        "EZE": (x + z - y) / 2,
        "EEZ": (x + y - z) / 2,
    }
    require(all(v >= 0 for v in law.values()), "inconsistent means")
    return {k: str(v) for k, v in law.items()}


def transfer(folder, records, edges):
    import diamond_molecules as dm
    from check_flexible_molecules import chart, labels, molecule
    from diamond_logic import methyl_ring
    from rdkit import Chem, rdBase

    graph = methyl_ring(72, range(0, 72, 3))
    order = list(map(sorted, graph))
    canonical_smiles = set()
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "carriers.sdf").open("x") as stream:
        for name, entry in records.items():
            code = entry["hands"]
            pts = positions(code)
            carbons = [p.xyz() for _, h, p in sorted(pts) if not h]
            hydrogens = [p.xyz() for _, h, p in pts if h]
            parents = [i for i, h, _ in pts if h]
            word = chart(graph, code)
            mol = molecule(graph, word, (carbons, hydrogens, parents))
            text = dm.sdf(mol, order, word, "C96H192 parity carrier " + name)
            stream.write(text)
            back = Chem.MolFromMolBlock(text, removeHs=False)
            frame = dm.frame_smiles(back, order, word)
            smi = Chem.MolFromSmiles(frame["smiles"])
            canonical_smiles.add(Chem.MolToSmiles(smi))
            expected = {3 * i: letter for i, letter in enumerate(entry["letters"])}
            require(
                labels(back)
                == {frame["smiles_to_carbon"][i]: v for i, v in labels(smi).items()}
                == expected,
                "CIP",
            )
            # No tags, connectivity or atom order supplied to the distance count.
            xyz = [
                pt
                for atom, pt in zip(
                    back.GetAtoms(), back.GetConformer().GetPositions(), strict=True
                )
                if atom.GetAtomicNum() == 6
            ]
            hist = Counter()
            for p, q in combinations(xyz, 2):
                d = 100000 * dist(p, q)
                for gap, (low, high) in edges.items():
                    if low - 3 <= d <= high + 3:
                        hist[gap] += 1
            require(
                hist == tally(entry["outer"], 24) and read(hist) == name,
                "V3000 distances",
            )
            entry.update(
                {
                    "smiles": frame["smiles"],
                    "recovered_from_carbon_distances": read(hist),
                }
            )
    require(len(canonical_smiles) == 4, "distinct SMILES")
    return rdBase.rdkitVersion


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    folder = parser.parse_args().export
    edges = {d: q for (d, a, b), q in lengths(24).items() if a == b == 1}
    sizes, valid = census()
    records = {
        name: {"outer": s, "hands": bits, "letters": rule(bits)[0]}
        for name, s, bits in lifted(valid)
    }
    result = {
        "general": [higher(n) for n in range(3, 9)],
        "rooted_sizes": sizes,
        "intervals_millipm": edges,
        "records": records,
        "mixture": recover(["7/10", "1/2", "3/5"]),
    }
    if folder is not None:
        result["rdkit"] = transfer(folder, records, edges)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
