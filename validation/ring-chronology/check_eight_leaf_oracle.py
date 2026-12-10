"""Assign each pair of eight-leaf ligands at an alkene or an acyclic CH(F) fork."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import product, repeat
from pathlib import Path

from check_acyclic_nonmirror_fork import capped
from check_nested_twin_forks import label, labelled, molecule, term

WORDS = tuple(product((0, 1), repeat=8))
TREES = tuple(map(term, WORDS))


def row(left, acyclic):
    results = []
    for right, other in enumerate(TREES):
        if acyclic:
            graph, root = capped((TREES[left], other, 0))
            focus = labelled(graph).GetAtomWithIdx(root)
        else:
            graph, ends, _ = molecule(TREES[left], other)
            focus = labelled(graph).GetBondBetweenAtoms(*ends)
        descriptor = label(focus) or "-"
        results.append(f"{left:08b}\t{right:08b}\t{descriptor}\n")
    return "".join(results)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, choices=range(1, 9), default=1)
    p.add_argument(
        "--acyclic", action="store_true", help="Assign the spacer-free CH(F) fork"
    )
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    with (
        args.output.open("w") as out,
        ProcessPoolExecutor(max_workers=args.workers) as pool,
    ):
        out.write("left\tright\tdescriptor\n")
        for result in pool.map(
            row, range(len(WORDS)), repeat(args.acyclic, len(WORDS))
        ):
            out.write(result)
            out.flush()
    print("RDKit assigned all 65,536 physical ligand pairs.")
