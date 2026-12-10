"""Replay fixed-formula methylcycloalkane comparisons, including the exact 48-site fibre."""

import argparse
import csv
import sys
from itertools import product
from pathlib import Path

from check_halocycloalkane_priority import letters, molecule
from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from ring_cip_inverse_count import C, W, inverse
from sparse_ring_injectivity import classify, compact_assignments


def positions(m, arrangement):
    if arrangement == "shifted":
        return (1, *range(2, 2 * m, 2))
    alternating = arrangement == "alternating"
    return tuple(4 * (j // 2) + (j % 2) if alternating else 2 * j for j in range(m))


def graph(word, arrangement):
    if not isinstance(word, str) or len(word) < 3 or set(word) - {"0", "1"}:
        raise ValueError("Expected a binary hand word on at least three occupied sites")
    if arrangement not in ("regular", "shifted", "alternating"):
        raise ValueError("Unknown methyl arrangement")
    if arrangement == "alternating" and len(word) % 2:
        raise ValueError(
            "Alternating one- and three-bond gaps require an even site count"
        )
    m = len(word)
    sites = positions(m, arrangement)
    z, h = [1] * (2 * m), [None] * (2 * m)
    for j, b in zip(sites, word, strict=True):
        z[j], h[j] = 6, b == "1"
    mol = molecule(z, h)
    assert rdMolDescriptors.CalcMolFormula(mol) == f"C{3 * m}H{6 * m}"
    labels = tuple(letters(mol, range(2 * m)))
    assert labels == compact_assignments(z, h)
    assert all(labels[j] is None for j in range(2 * m) if z[j] == 1)
    assert classify(z).injective == (arrangement != "regular" or m < 8)
    return "".join(labels[j] or "." for j in sites), mol


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel", type=Path, help="the saved C48 configurations.tsv")
    parser.add_argument("--output", type=Path, help="write the recalculated C48 table")
    args = parser.parse_args()
    if args.output and not args.panel:
        parser.error("--output requires --panel")
    small = {}
    for b in product("01", repeat=3):
        d, mol = graph("".join(b), "shifted")
        small[d] = Chem.MolToInchi(mol)
    assert len(small) == len(set(small.values())) == 8
    # Original ring atoms 1, 2 and 4 (zero based) have IUPAC locants 1, 2 and 4.
    assert (
        small["SSR"]
        == "InChI=1S/C9H18/c1-7-4-5-8(2)9(3)6-7/h7-9H,4-6H2,1-3H3/t7-,8+,9+/m1/s1"
    )
    print(
        "Shifted C9H18: all eight descriptors distinct; SSR reproduces PubChem CID 12536912."
    )
    # Mayfield, Lowe and Sayle, slide 27, clockwise from the upper-left carbon.
    for b, expected in (("00011110", "RSSRRRRS"), ("00101110", "RSRSRRRS")):
        assert graph(b, "regular")[0] == "RSRRSRSS"
        assert graph(b, "shifted")[0] == expected
    staggered, shifted = set(), set()
    for b in product("01", repeat=8):
        word = "".join(b)
        d, _ = graph(word, "alternating")
        assert len(d) == 8 and set(d) <= {"R", "S"}
        staggered.add(d)
        shifted.add(graph(word, "shifted")[0])
    assert len(staggered) == len(shifted) == 256
    for b in ("00001001", "01100110"):
        regular, mol = graph(b, "regular")
        alternate, _ = graph(b, "alternating")
        assert regular == "RRSSRRSS"
        once, _ = graph(b, "shifted")
        print(
            f"C24H48 {b}  uniform {regular}  alternating {alternate}  one moved {once}"
        )
        print("  uniform-gap graph:", Chem.MolToSmiles(mol, isomericSmiles=True))
    print(
        f"RDKit {rdBase.rdkitVersion}: all 256 indexed C24H48 arrays distinct on each redistributed constitution."
    )
    for arr, expected in (
        ("alternating", "100110011001100111100001100001111001100110011001"),
        ("shifted", "101100110011001101001011001011010011001100110011"),
    ):
        baseline, _ = graph("0" * 48, arr)
        unique = "".join(str(int(a != b)) for a, b in zip(baseline, W + C, strict=True))
        assert unique == expected and graph(unique, arr)[0] == W + C
        print(f"C144H288 {arr} sole preimage of saved word: {unique}")
    if args.panel:
        rows = []
        source_words, _ = inverse(W + C)
        indexed = dict(enumerate(sorted(source_words), start=1))
        seen_ids = set()
        with args.panel.open() as f:
            for line in csv.DictReader(f, delimiter="\t"):
                h = line["hand_at_locants_1_to_48"]
                key = int(line["id"])
                assert (
                    line["id"] == str(key) and key not in seen_ids and indexed[key] == h
                )
                seen_ids.add(key)
                assert len(h) == 48
                regular, _ = graph(h, "regular")
                alternate, _ = graph(h, "alternating")
                assert regular == W + C and set(alternate) <= {"R", "S"}
                once, _ = graph(h, "shifted")
                assert set(once) <= {"R", "S"}
                rows.append((line["id"], h, regular, alternate, once))
        assert seen_ids == set(indexed)
        assert (
            len(rows)
            == len({row[3] for row in rows})
            == len({row[4] for row in rows})
            == 1287
        )
        if args.output:
            with args.output.open("w") as f:
                w = csv.writer(f, delimiter="\t", lineterminator="\n")
                w.writerow(
                    [
                        "saved_id",
                        "hands_at_48_methyl_sites",
                        "C144H288_uniform_gap_CIP",
                        "C144H288_alternating_gap_CIP",
                        "C144H288_one_methyl_moved_CIP",
                    ]
                )
                w.writerows(rows)
        print(
            "C144H288: 1287 uniform-gap inputs share one array; all 1287 arrays distinguish the structures on each redistributed constitution."
        )


if __name__ == "__main__":
    main()
