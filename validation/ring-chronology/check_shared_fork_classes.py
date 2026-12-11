"""Read a tetrahedral head whose two fluorinated ring arms meet at one carbon.

Each word is indexed outward from the head in the frame (parent,F,next,H).
The two paths share one brominated carbon. It can be configured in either
hand, unspecified, or a gem-dibromo control that cannot carry a hand.
"""

import argparse
import csv
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_hanson_duplicate_history import check
from check_late_isotope_transfer import check_stock_comparisons, encode, labels
from centres_rule4a_inheritance import JAR_SHA256, checked_bytes, labels as stock_labels, structure_input


RETURN = {"0": "[C@H](Br)", "1": "[C@@H](Br)", "unspecified": "[CH](Br)", "gem": "C(Br)(Br)"}


def drawing(left, right, end, head):
    def methine(bit):
        return "[C" + "@" * (bit + 1) + "H](F)"

    # Reversing the traversal transposes parent and next. On the final carbon
    # the ring digit before F introduces a second transposition.
    backward = "".join(methine(1 - bit) for bit in reversed(right[1:]))
    last = "[C" + "@" * (right[0] + 1) + "H]1F"
    # Explicit head H lets the primary-sort observer identify every neighbour.
    return ("C[C" + "@" * (head + 1) + "]([H])1"
            + "".join(map(methine, left)) + RETURN[end] + backward + last)


def predict(left, right, end, head):
    """Predict the stock signed primary prefix in the left:right direction."""
    like_left = tuple(bit == left[0] for bit in left)
    like_right = tuple(bit == right[0] for bit in right)
    if like_left != like_right:
        win = like_left > like_right
    elif left == right and end in ("0", "1"):
        # At the shared CHBr, the earlier real head outranks its terminal
        # duplicate. The left-arrival auxiliary is R for @, S for @@.
        win = left[0] != int(end)
    elif left != right:
        win = left[0] == 1
        return ("r" if win != bool(head) else "s"), [0] * 7 + [2 if win else -2]
    else:
        return "-", [0] * 9
    return ("R" if win != bool(head) else "S"), [0] * 5 + [1 if win else -1]


def run(jar, out, max_length):
    check(rdBase.rdkitVersion, "2025.09.6")
    jar = jar.resolve()
    checked_bytes(jar, JAR_SHA256)
    out.mkdir(parents=True, exist_ok=True)
    structures = out / "shared-forks.smi"
    counts = Counter()
    vectors, traces = [], []
    params = Chem.SmilesParserParams()
    params.removeHs = False
    with structures.open("w") as smi:
        for length in range(1, max_length + 1):
            words = tuple(product((0, 1), repeat=length))
            for head, left, right, end in product((0, 1), words, words, RETURN):
                name = "_".join(("".join(map(str, left)), "".join(map(str, right)), end, str(head)))
                smiles = drawing(left, right, end, head)
                print(smiles, name, sep="\t", file=smi)
                mol = Chem.MolFromSmiles(smiles, params)
                vector = labels(mol)
                focus = mol.GetAtomWithIdx(1)
                ring_neighbours = sorted(a.GetIdx() for a in focus.GetNeighbors() if a.IsInRing())
                check(len(ring_neighbours), 2)
                letter, prefix = predict(left, right, end, head)
                check((name, vector.get(1, "-")), (name, letter))
                vectors.append((name, encode(vector)))
                traces.append([((1, *ring_neighbours), letter, prefix)])
                kind = "inactive" if letter == "-" else "mirror" if letter.islower() else "ordinary"
                counts[length, end, kind] += 1
    with TemporaryDirectory() as scratch:
        work = Path(scratch)
        records, titles = structure_input(structures, work)
        check(stock_labels(work, str(jar), records, titles), vectors)
    check_stock_comparisons(structures, jar, traces, out / "shared-fork-prefixes.tsv")
    with (out / "shared-fork-vectors.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("model", "rdkit_and_centres_site_vector"))
        writer.writerows(vectors)
    with (out / "shared-fork-counts.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("arm_length", "shared_carbon", "inactive", "mirror", "ordinary"))
        for length, end in product(range(1, max_length + 1), RETURN):
            words = 2 ** length
            inactive = 0 if end in ("0", "1") else 2 * words
            expected = (inactive, 2 * words, 2 * words ** 2 - 2 * words - inactive)
            counts_row = tuple(counts[length, end, kind] for kind in ("inactive", "mirror", "ordinary"))
            check(counts_row, expected)
            writer.writerow((length, end, *counts_row))
    print(f"Verified {len(vectors)} complete RDKit/Centres vectors and signed stock head comparisons.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--centres", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--max-length", type=int, choices=range(1, 6), default=4)
    args = cli.parse_args()
    run(args.centres, args.out, args.max_length)
