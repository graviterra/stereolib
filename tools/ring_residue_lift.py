"""Lift distinct binary masks to integer points with specified lattice factors.

Bits run least significant first. Each even order adds one real dimension
beyond the binary affine rank. The convex hull contains exactly the returned
integer points. This is a lattice construction, with no sign-cube constraint.
"""

import argparse
import json


def _normalize(masks):
    # Keep each pivot row equal to a unit vector. Operations on columns
    # leave all earlier pivot rows intact, even when clearing a low bit.
    rows = [m ^ masks[0] for m in masks]
    rank = 0
    steps = []
    basis = [0]
    for index in range(1, len(rows)):
        tail = rows[index] >> rank
        if not tail:
            continue
        pivot = rank + (tail & -tail).bit_length() - 1
        if pivot != rank:
            steps.append(("swap", rank, pivot))
            flip = (1 << rank) | (1 << pivot)
            rows = [x ^ flip if ((x >> rank) ^ (x >> pivot)) & 1 else x for x in rows]
        clear = rows[index] ^ (1 << rank)
        bits = clear
        while bits:
            bit = bits & -bits
            steps.append(("add", rank, bit.bit_length() - 1))
            bits ^= bit
        rows = [x ^ clear if x & (1 << rank) else x for x in rows]
        basis.append(index)
        rank += 1
    return rows, steps, basis


def lift(width, masks, orders=()):
    """Return rows in input order, including the integral change of coordinates."""
    masks = list(masks)
    orders = list(orders)
    if type(width) is not int or width < 1:
        raise ValueError("use a positive integer width")
    if not masks or any(
        type(v) is not int or v < 0 or v.bit_length() > width for v in masks
    ):
        raise ValueError("provide at least one unsigned mask within the given width")
    if len(set(masks)) != len(masks):
        raise ValueError("masks must be distinct")
    if any(type(d) is not int or d < 2 or d % 2 for d in orders):
        raise ValueError("all cyclic orders must be positive even integers")
    heads, steps, basis = _normalize(masks)
    rank = len(basis) - 1
    limit = min(width, len(masks) - 1) - rank
    if len(orders) > limit:
        raise ValueError(f"at most {limit} cyclic factors fit these masks")
    pivots = set(basis)
    extra = [i for i in range(len(masks)) if i not in pivots][: len(orders)]
    tails = {i: (rank + j, orders[j]) for j, i in enumerate(extra)}
    points = []
    for i, h in enumerate(heads):
        row = [(h >> j) & 1 for j in range(width)]
        if i in tails:
            j, length = tails[i]
            row[j] = length
        for op, src, dst in reversed(steps):
            if op == "swap":
                row[src], row[dst] = row[dst], row[src]
            else:
                row[dst] -= row[src]
        points.append([v + ((masks[0] >> j) & 1) for j, v in enumerate(row)])
    return {
        "width": width,
        "masks": masks,
        "points": points,
        "binary_affine_rank": rank,
        "real_affine_rank": rank + len(orders),
        "cyclic_orders": orders,
        "basis_indices": basis,
        "tail_indices": extra,
        "head_masks": heads,
        "normalizing_steps": steps,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("masks", type=int, nargs="+")
    parser.add_argument("--order", type=int, action="append", default=[])
    args = parser.parse_args()
    try:
        result = lift(args.width, args.masks, args.order)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
