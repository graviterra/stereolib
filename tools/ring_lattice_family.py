"""Construct a full homogeneous sign table with a prescribed finite lattice quotient.

A column is the set of row indices where the sign is negative. Include the
negatives of all rows. Two lists of disjoint observed pairs read the same
even words. Other signs remain in the real equations but are unobserved.
The output defines the equations by the real span of the listed sign rows.
"""

import argparse
import json
from dataclasses import asdict, dataclass
from itertools import combinations, product
from math import prod

Column = tuple[int, ...]
Relation = tuple[tuple[int, int], ...]  # (block index, coefficient)
Pair = tuple[int, int]


@dataclass(frozen=True)
class Family:
    orders: tuple[int, ...]
    total: int
    visible: tuple[int, int]
    # Per block, (factor, multiple), (-1, 0) for padding or (-2, character mask).
    multiples: tuple[tuple[int, int], ...]
    relations: tuple[Relation, ...]
    columns: tuple[Column, ...]
    readings: tuple[tuple[Pair, ...], tuple[Pair, ...]]

    @property
    def rows(self) -> int:
        return 16 * len(self.relations)

    def lattice_point(self, element: tuple[int, ...]) -> tuple[int, ...]:
        """Integral representative of the requested class in sign coordinates."""
        if len(element) != len(self.orders):
            raise ValueError("one residue per cyclic factor is required")
        modulus = prod(self.orders)
        fractions = []
        for factor, mult in self.multiples:
            if factor == -2:
                bit = sum(x for j, x in enumerate(element) if mult & (1 << j)) % 2
                fractions.append(bit * (modulus // 2))
            elif factor == -1:
                fractions.append(0)
            else:
                order = self.orders[factor]
                fractions.append((element[factor] * mult % order) * (modulus // order))
        values = []
        for col in self.columns:
            numerator = sum(
                -fractions[i // 16] if i % 16 < 8 else fractions[i // 16] for i in col
            )
            value, rem = divmod(numerator, modulus)
            if rem:
                raise ArithmeticError("column does not annihilate the presentation")
            values.append(value)
        return tuple(values)


def _presentation(
    orders: tuple[int, ...],
) -> tuple[list[tuple[int, int]], list[Relation], dict[int, int]]:
    """Read the binary expansion of each order using doubling and addition."""
    variables: list[tuple[int, int]] = []
    relations: list[Relation] = []
    terminals = {}
    for factor, order in enumerate(orders):
        start = len(variables)
        variables.append((factor, 1))
        operations = []
        for digit in bin(order)[3:]:
            operations.append("double")
            if digit == "1":
                operations.append("add")
        for j, op in enumerate(operations):
            prev = len(variables) - 1
            value = variables[prev][1]
            if op == "double":
                row = [(prev, 2)]
                value *= 2
            else:
                row = [(start, 1), (prev, 1)]
                value += 1
            if j + 1 < len(operations):
                row.append((len(variables), -1))
                variables.append((factor, value))
            elif op == "double":
                terminals[factor] = prev
            relations.append(tuple(row))
    return variables, relations, terminals


def _characters(
    orders: tuple[int, ...],
    bits: tuple[int, ...],
    min_blocks: int,
    max_rows: int | None,
):
    variables, relations, terminals = _presentation(orders)
    available = sum(1 << i for i in terminals)
    final = []
    for mask in bits:
        if mask < 0 or mask & ~available:
            raise ValueError(
                "a character may select only an existing even-order factor"
            )
        terms = [(j, 1 << i) for i, j in terminals.items() if mask & (1 << i)]
        while len(terms) > 2:
            i, a = terms.pop()
            j, b = terms.pop()
            k = len(variables)
            relations.append(((i, 1), (j, 1), (k, -1)))
            variables.append((-2, a ^ b))
            terms.append((k, a ^ b))
        final.append((mask, [i for i, _ in terms]))
    size = 1 << (max(min_blocks, len(variables) + 3) - 1).bit_length()
    if max_rows is not None and 16 * size > max_rows:
        raise ValueError("prescribed group table exceeds --max-rows")
    while len(variables) < size - 3:
        relations.append(((len(variables), 1),))
        variables.append((-1, 0))
    for mask, terms in final:
        relations.append(tuple([(j, 1) for j in terms] + [(len(variables), -1)]))
        variables.append((-2, mask))
    return variables, relations


def _four(rel: Relation, sign: int):
    """Four representatives, each occupied vertex used twice."""
    parts = [16 * j + (0 if a * sign > 0 else 8) for j, a in rel for _ in range(abs(a))]
    if len(parts) == 1:
        parts.extend([parts[0], parts[0] ^ 8])
    for a, b in product((0, 1), repeat=2):
        yield tuple(
            sorted(
                part + 2 * i + bit
                for i, (part, bit) in enumerate(zip(parts, (a, b, a ^ b), strict=False))
            )
        )


def _core(relations: list[Relation]) -> list[Column]:
    cols: list[Column] = [()]
    for j in range(len(relations)):
        cols.extend(
            (16 * j + a, 16 * j + b) for a, b in product(range(8), range(8, 16))
        )
    for rel in relations:
        for sign in (1, -1):
            cols.extend(_four(rel, sign))
    i = 16 * (len(relations) - 3)
    cols.extend(((i + 6, i + 7), (i, i + 6, i + 8, i + 9), (i, i + 7, i + 8, i + 9)))
    return cols


def _masks(n: int) -> list[set[int]]:
    """Independent balanced bit functions and their XOR on the row labels."""
    masks = []
    for j in range(n.bit_length() - 1):
        index = (1 << j) ^ (1 if j == 3 else 2 if j >= 4 else 0)
        masks.append({i for i in range(n) if (i & index).bit_count() % 2})
    last: set[int] = set()
    for mask in masks:
        last.symmetric_difference_update(mask)
    return [*masks, last]


def _tags(mask: set[int], blocks: set[int], n: int):
    if blocks:
        # Bit 2 is set on just one of these three positive and one negative vertices.
        for inside in (4, 5, 6, 7):
            yield tuple(16 * j + i for j in sorted(blocks) for i in (0, 1, inside, 8))
        return
    for a, b in combinations(range(0, n, 16), 2):
        yield from product(
            *(sorted(set(range(i, i + 8)) - mask) for i in (a, a + 8, b, b + 8))
        )


def construct(
    orders: tuple[int, ...],
    total: int = 0,
    visible: tuple[int, int] = (0, 0),
    *,
    min_blocks: int = 0,
    max_rows: int | None = None,
) -> Family:
    """Bit i of a character selects the parity of cyclic factor i (zero based)."""
    if any(m < 2 for m in orders):
        raise ValueError("orders must be at least two")
    if len(visible) != 2:
        raise ValueError("two visible characters are required")
    if min_blocks < 0:
        raise ValueError("minimum block count must be nonnegative")
    variables, relations = _characters(orders, (total, *visible), min_blocks, max_rows)
    n = 16 * len(variables)
    cols = _core(relations)
    masks = _masks(n)
    used = set(cols)

    def attach(mask: set[int], blocks: set[int]) -> Pair:
        for tag in _tags(mask, blocks, n):
            if tag not in used:
                other = tuple(sorted(mask.symmetric_difference(tag)))
                if other in used:
                    raise ArithmeticError("duplicate companion")
                used.update((tag, other))
                cols.extend((tag, other))
                return len(cols) - 2, len(cols) - 1
        raise ArithmeticError("no unused tag")

    neutral = [attach(m, set()) for m in masks]

    def observation(j: int) -> tuple[Pair, ...]:
        chosen = {len(relations) - 2 + j}
        result = neutral.copy()
        result[2] = attach(masks[2], chosen)
        attach(masks[2], chosen)  # second copy of the character cancels total parity
        return tuple(result)

    readings = (observation(0), observation(1))
    return Family(
        orders,
        total,
        visible,
        tuple(variables),
        tuple(relations),
        tuple(cols),
        readings,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="*")
    parser.add_argument(
        "--total", type=int, default=0, help="mask of even cyclic factors"
    )
    parser.add_argument(
        "--visible", type=int, nargs=2, default=(0, 0), help="two projection masks"
    )
    parser.add_argument(
        "--min-blocks",
        type=int,
        default=0,
        help="minimum number of blocks of 16 rows; rounded up to a power of two",
    )
    args = parser.parse_args()
    instance = construct(
        tuple(args.orders), args.total, tuple(args.visible), min_blocks=args.min_blocks
    )
    print(json.dumps(asdict(instance), separators=(",", ":")))


if __name__ == "__main__":
    main()
