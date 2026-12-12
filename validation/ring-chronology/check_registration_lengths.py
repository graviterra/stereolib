"""Test minimal conflicts of full binary ring features and their molecular realizations.

The combinatorial replay covers 1 through 160 sites. The optional --molecules
replay writes and reads the geometry and isotope features on C(4n) polyenes at
representative lengths. Use --tsv FILE with --molecules for the identifiers.
"""
import argparse
import csv
import sys
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from cyclic_feature_registration import compare_layers


def prime_factors(n):
    factors = []
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            factors.append(p)
            n //= p
    if n > 1:
        factors.append(n)
    return factors


def claimed_bound(n):
    factors = prime_factors(n)
    if n == 1:
        return 1
    if len(factors) == 1:
        return 2
    if len(set(factors)) == 1 or (len(factors) == 2 and factors[0] == 2):
        return 3
    return 4


def witness(n):
    def layer(period, a, b=None):
        assert n % period == 0
        def word(indices):
            residues = {j % period for j in indices}
            return "".join("1" if i % period in residues else "0" for i in range(n))
        return word(a), word(a if b is None else b)

    def opposite_spikes(period, spacing):
        return [layer(period, [0]), layer(period, [spacing], [-spacing])]

    def middle_pair(p):
        return [(p - 1) // 2, (p + 1) // 2]

    factors = prime_factors(n)
    if n == 1:
        pairs = [("0", "1")]
    elif len(factors) == 1:
        pairs = [layer(n, [0]), layer(n, [0], [1])]
    elif len(set(factors)) == 1:
        p = factors[0]
        if p == 2:
            # Even-parity site triples 000, 011, 101, 110 and their complements.
            pairs = [layer(4, ones, set(range(4)) - set(ones))
                     for ones in ([2, 3], [1, 3], [1, 2])]
        else:
            pairs = opposite_spikes(p * p, p) + [layer(p, [1])]
    elif len(factors) == 2 and factors[0] == 2:
        p = factors[1]
        pair = middle_pair(p)
        pairs = [layer(2*p, [0]), layer(2*p, pair, [-j for j in pair]), layer(p, [1])]
    else:
        divisors = [d for d in range(3, n+1) if n % d == 0]
        coprime = next(((u, v) for u, v in combinations(divisors, 2) if gcd(u, v) == 1), None)
        if coprime:
            u, v = coprime
            pairs = opposite_spikes(u, 1) + [layer(v, [0]), layer(v, [1])]
        else:
            # n=2*p^a with p an odd prime and a>=2. Use primitive periods
            # p^2 and 2p whose common modulus is p.
            p = factors[-1]
            assert n % (2*p*p) == 0
            pairs = opposite_spikes(p*p, p) + [layer(2*p, [0]), layer(2*p, middle_pair(p))]
    return dict(zip("ABCD"[:len(pairs)], pairs, strict=True))


def subsets(layers):
    for width in range(len(layers) + 1):
        for names in combinations(layers, width):
            yield "".join(names)


def direct_maps(layers, keep, n):
    return {(s, t) for s, t in product((-1, 1), range(n))
            if all(all(left[i] == right[(s*i+t) % n] for i in range(n))
                   for name in keep for left, right in [layers[name]])}


def check(n):
    layers = witness(n)
    assert len(layers) == claimed_bound(n)
    for keep in subsets(layers):
        maps = direct_maps(layers, keep, n)
        assert bool(maps) == (len(keep) < len(layers)), (n, keep, maps)
        if keep:
            result = compare_layers({name: layers[name] for name in keep})
            assert result["equivalent"] == bool(maps)
            reconstructed = {(row["sign"], t) for row in result["orientations"]
                             if "residue" in row for t in range(row["residue"], n, row["period"])}
            assert reconstructed == maps
            if not maps:
                assert set(result["conflict"]) == set(layers)
    return len(layers)


def molecular_rows():
    from check_twelve_site_registration import CHANNELS, verify
    from rdkit import rdBase
    from rdkit.Chem import rdinchi

    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}")
    for n in (3, 4, 6, 9, 12, 15, 18):
        layers = witness(n)
        for keep in subsets(layers):
            ids = []
            for side in (0, 1):
                rows = [tuple(c in keep and layers[c][side][i] == "1" for c in CHANNELS)
                        for i in range(n)]
                value, _ = verify(rows, keep)
                ids.append(value)
            maps = direct_maps(layers, keep, n)
            assert (ids[0] == ids[1]) == bool(maps)
            yield n, keep or "-", len(maps), *ids
        print(f"C{4*n}: {n} sites, {len(layers)} features, every projection checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--molecules", action="store_true")
    parser.add_argument("--tsv", type=Path)
    args = parser.parse_args()
    if not __debug__ or (args.tsv and not args.molecules):
        parser.error("enable assertions and supply --molecules when exporting a TSV")
    counts = Counter(check(n) for n in range(1, 161))
    print(f"Minimal binary conflicts on every cycle length from 1 to 160: {dict(sorted(counts.items()))}")
    if args.molecules:
        records = list(molecular_rows())
        if args.tsv:
            with args.tsv.open("w", newline="") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(("sites", "features", "maps", "source_inchi", "target_inchi"))
                writer.writerows(records)


if __name__ == "__main__":
    main()
