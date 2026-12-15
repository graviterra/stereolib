"""Find the minimum through three hidden signs for a nonempty affine binary code.

Each --check MASK BIT enforces the parity of the indicated negative signs,
using bit 0 for the first visible position. Returned equations have columns
[constant, visible signs..., hidden signs...] and right hand side zero.
A null minimum means the bounds differ and at least four signs are necessary.
The equations implement the upper bound. Use --unique to require exactly one
hidden assignment per legal input, including for three equal-parity triples.
"""

import argparse
import json
from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class Result:
    visible: int
    minimum: int | None
    lower_bound: int
    upper_bound: int
    representatives: tuple[int, ...]
    basis: tuple[int, ...]
    equations: tuple[tuple[int, ...], ...]
    unique_witnesses: bool


def indices(mask: int):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _parameterize(n, checks):
    """Separate one solution from the linear labels of all coordinates."""
    pivots = {}
    for mask, rhs in checks:
        if (
            type(mask) is not int
            or mask < 0
            or mask.bit_length() > n
            or type(rhs) is not int
            or rhs not in (0, 1)
        ):
            raise ValueError("each check needs an in-range mask and a bit")
        while mask:
            p = mask.bit_length() - 1
            if p not in pivots:
                pivots[p] = (mask, rhs)
                break
            m, b = pivots[p]
            mask ^= m
            rhs ^= b
        else:
            if rhs:
                raise ValueError("inconsistent checks give an empty code")
    labels = [1]
    signs = [1]
    for i in range(n):
        if i not in pivots:
            labels.append(1 << (i + 1))
            signs.append(1)
            continue
        mask, rhs = pivots[i]
        label = 0
        sign = (-1) ** rhs
        for j in indices(mask ^ (1 << i)):
            label ^= labels[j + 1]
            sign *= signs[j + 1]
        # Homogenize with coordinate 0 as a reference sign.
        labels.append(label if label.bit_count() % 2 else label ^ 1)
        signs.append(sign)
    return labels, signs


def _relations(columns):
    """Return independent parity checks on the distinct switched signs."""
    basis = []
    pivots = {}
    for i, label in enumerate(columns):
        check = 1 << i
        while label:
            p = label.bit_length() - 1
            if p not in pivots:
                pivots[p] = label, check
                break
            row, support = pivots[p]
            label ^= row
            check ^= support
        else:
            basis.append(check)
    return tuple(basis)


def _short_basis(basis):
    """Through rank four, greedily minimize check lengths over the span."""
    if len(basis) not in (2, 3, 4):
        return basis
    space = {0}
    for row in basis:
        space |= {value ^ row for value in space}
    selected = []
    span = {0}
    for row in sorted(space, key=lambda value: (value.bit_count(), value)):
        if row not in span:
            selected.append(row)
            span |= {value ^ row for value in span}
    return tuple(selected)


def _triples(basis):
    if len(basis) != 2:
        return ()
    a, b = basis
    parts = (a & b, a & ~b, b & ~a)
    return parts if all(mask.bit_count() == 3 for mask in parts) else ()


def analyze(
    n: int, checks: list[tuple[int, int]], *, require_unique: bool = False
) -> Result:
    """Construct a lift and decide every minimum through three hidden signs."""
    if type(n) is not int or n < 0:
        raise ValueError("visible sign count must be a nonnegative integer")
    labels, signs = _parameterize(n, checks)
    first = {}
    repeats = []
    for i, label in enumerate(labels):
        j = first.setdefault(label, i)
        if j != i:
            repeats.append((i, j))
    reps = tuple(first.values())
    basis = _short_basis(_relations(first))
    # The sole exception to independent counters through three hidden signs
    # consists of three triples constrained to have the same parity.
    triples = () if require_unique else _triples(basis)
    needed = [(mask.bit_count() // 2 - 1).bit_length() for mask in basis]
    upper = 3 if triples else sum(needed)
    lower = upper if len(basis) <= 1 else min(4, upper)
    # After pinning the reference, disjoint checks have independent changes.
    # Saturating this rank requires all blocks to have size at most four.
    blocks = [mask & ~1 for mask in basis]
    used = 0
    for block in blocks:
        if used & block:
            break
        used |= block
    else:
        chain = 1 + sum((mask.bit_count() - 1) // 2 for mask in blocks)
        saturated = all(mask.bit_count() <= 4 for mask in blocks)
        lower = max(lower, (chain - 1).bit_length(), len(blocks) + int(not saturated))
    minimum = upper if lower == upper else None
    equations = []
    for i, j in repeats:
        row = [0] * (1 + n + upper)
        row[i], row[j] = signs[i], -signs[j]
        equations.append(tuple(row))
    offset = n + 1
    if triples:
        # Equate the first corrected sum to each of the other two.
        for k in (1, 2):
            row = [0] * (offset + 3)
            for group, factor in ((0, 1), (k, -1)):
                for i in indices(triples[group]):
                    j = reps[i]
                    row[j] = factor * signs[j]
                row[offset + group] = -2 * factor
            equations.append(tuple(row))
        return Result(n, minimum, lower, upper, reps, basis, tuple(equations), False)
    for mask, cost in zip(basis, needed, strict=True):
        row = [0] * (1 + n + upper)
        for i in indices(mask):
            j = reps[i]
            row[j] = signs[j]
        # Exactly the allowed signs have score 2 mod 4. The assigned
        # hidden powers cover this entire signed progression without overlap.
        if mask.bit_count() % 4 == 0:
            j = reps[next(indices(mask))]
            row[j] = -row[j]
        for i in range(cost):
            row[offset + i] = -(2 << i)
        offset += cost
        equations.append(tuple(row))
    return Result(n, minimum, lower, upper, reps, basis, tuple(equations), True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("visible", type=int)
    parser.add_argument("--unique", action="store_true")
    parser.add_argument(
        "--check", nargs=2, metavar=("MASK", "BIT"), action="append", default=[]
    )
    args = parser.parse_args()
    try:
        result = analyze(
            args.visible,
            [(int(mask, 0), int(rhs)) for mask, rhs in args.check],
            require_unique=args.unique,
        )
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(result), indent=2))


if __name__ == "__main__":
    main()
