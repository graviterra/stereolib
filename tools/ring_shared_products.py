"""Encode equality of sign products by shared real affine equations.

Each --block is a list of nonzero signed indices. The literal -j uses
the opposite of visible sign j, starting at one. Repeated positions and
overlapping blocks are allowed. Each equation is [constant, visible signs,
hidden signs], with right hand side zero. The default representation may
have multiple witnesses. --unique adds a common residual sign if needed.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from math import prod


def _signs(values, length):
    if len(values) != length or any(type(x) is not int or abs(x) != 1 for x in values):
        raise ValueError(f"expected {length} signs, each -1 or 1")


@dataclass(frozen=True)
class EqualProducts:
    visible: int
    blocks: tuple[tuple[int, ...], ...]
    unique: bool = False

    def __post_init__(self):
        if type(self.visible) is not int or self.visible < 1:
            raise ValueError("expected a positive number of visible signs")
        if len(self.blocks) < 2 or not all(self.blocks):
            raise ValueError("use at least two nonempty blocks")
        for block in self.blocks:
            for literal in block:
                if type(literal) is not int or not 1 <= abs(literal) <= self.visible:
                    raise ValueError("use nonzero signed indices in the visible range")

    @property
    def widths(self):
        # Pad an even length to the next odd length with a fixed +1.
        return tuple((len(block) // 2).bit_length() for block in self.blocks)

    @property
    def residual(self):
        # A one-sign block already forces the common residual to be a sign.
        return self.unique and min(self.widths) > 0

    @property
    def hidden(self):
        return sum(self.widths) + int(self.residual)

    def _rows(self):
        offset = 1 + self.visible
        for block, width in zip(self.blocks, self.widths, strict=True):
            row = [0] * (1 + self.visible + self.hidden)
            # Orient the score so the product determines its residue.
            # For width > 0 the counter is 2 modulo 4.
            length = len(block) | 1
            orientation = 1 if (length - 2 * int(width > 0)) % 4 == 1 else -1
            row[0] = orientation * (length - len(block))
            for literal in block:
                row[abs(literal)] += orientation if literal > 0 else -orientation
            for j in range(width):
                row[offset + j] = -(2 << j)
            offset += width
            if self.residual:
                row[-1] = -1
            yield row

    def equations(self):
        rows = list(self._rows())
        if self.residual:
            return rows
        return [[b - a for a, b in zip(rows[0], row, strict=True)] for row in rows[1:]]

    def witness(self, signs):
        """Return one canonical witness, or None when products disagree."""
        _signs(signs, self.visible)
        hidden = []
        common = None
        for block, row, width in zip(
            self.blocks, self._rows(), self.widths, strict=True
        ):
            value = prod(signs[abs(i) - 1] * (1 if i > 0 else -1) for i in block)
            if common is not None and value != common:
                return None
            common = value
            score = row[0] + sum(
                a * x for a, x in zip(row[1 : self.visible + 1], signs, strict=True)
            )
            # Digit q encodes the signed counter 4q - 2(2^width - 1).
            q, rem = divmod(score - common + 2 * ((1 << width) - 1), 4)
            if rem or not 0 <= q < 1 << width:
                raise ArithmeticError("counter did not cover an admissible score")
            hidden.extend(1 if (q >> i) & 1 else -1 for i in range(width))
        if self.residual:
            hidden.append(common)
        return tuple(hidden)

    def multiplicity(self, hidden):
        """Size of the hidden score fiber. Supply a solution for counting."""
        _signs(hidden, self.hidden)
        if self.residual:
            return 1
        offset = 0
        lower = []
        upper = []
        for width in self.widths:
            q = sum(1 << i for i in range(width) if hidden[offset + i] == 1)
            lower.append(q)
            upper.append((1 << width) - 1 - q)
            offset += width
        return 1 + min(lower) + min(upper)

    def weight(self, hidden):
        """Exact correction for a joint solution with private hidden signs."""
        return Fraction(1, self.multiplicity(hidden))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("visible", type=int)
    parser.add_argument("--block", type=int, action="append", nargs="+", required=True)
    parser.add_argument("--unique", action="store_true")
    args = parser.parse_args()
    try:
        model = EqualProducts(
            args.visible, tuple(map(tuple, args.block)), unique=args.unique
        )
    except ValueError as exc:
        parser.error(str(exc))
    print(
        json.dumps(
            {
                "visible": model.visible,
                "blocks": model.blocks,
                "counter_widths": model.widths,
                "hidden": model.hidden,
                "extra_residual_sign": model.residual,
                "equations": model.equations(),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
