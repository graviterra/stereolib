"""Sign systems where a two-sign join first loses parity at a chosen depth.

For a piece of degree g the first p+1-g pairs are visible exterior
readings and the last g pairs are markers. The intervening columns are unobserved. Even if paired too,
their readings would not be covered. The construction tests sign-span and
lattice claims without asserting an example in the fully observed model.
"""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class DepthSystem:
    depth: int
    twist: int
    inputs: int
    charges: tuple[int, ...]
    columns: tuple[int, ...]
    degree: int

    @property
    def visible(self):
        return self.inputs + 1 - self.degree

    @property
    def width(self):
        return len(self.columns)

    def row(self, index: int) -> int:
        """One sign representative per input, oriented by the empty column."""
        if not 0 <= index < len(self.charges):
            raise IndexError(index)
        return sum(((col >> index) & 1) << j for j, col in enumerate(self.columns))

    def representatives(self):
        return tuple(self.row(i) for i in range(len(self.charges)))

    def scaled_point(self):
        """An integral vector in the span, with exterior divisible by 2**depth."""
        return tuple(
            -sum(q for i, q in enumerate(self.charges) if mask >> i & 1)
            for mask in self.columns
        )


def _mask(indices):
    return sum(1 << i for i in indices)


def depth_system(depth: int, twist: int, degree: int = 1) -> DepthSystem:
    """Make one piece with degree incident markers in the last 2*degree columns.

    The first inputs-degree+1 pairs are exterior readings. `inputs` is
    the number of free bits before any identifications, including markers.
    """
    if type(degree) is not int or degree < 1:
        raise ValueError("Expected a positive number of markers")
    if type(depth) is not int or depth < 1 or twist not in (0, 1):
        raise ValueError("Expected positive depth and twist zero or one")
    p = max(4, 3 + (depth - 1).bit_length())
    if degree > 1:
        p = max(p + 1, degree + 3)
    d = 1 << p
    bits = list(range(p))
    bits[1], bits[2] = bits[2], bits[1]
    # A directed cycle of input indices with no edge between 0 and 1.
    # Cutting a bit by its successor gives two disjoint, balanced columns.
    columns = []
    for j, k in zip(bits, bits[1:] + bits[:1], strict=True):
        if 3 <= j < degree + 2:
            continue
        if twist and j == 2:
            # Change only an observed pair, preserving its XOR. Positions
            # zero and four in the last level have the same positive label
            # and opposite values of input bit two.
            first = 8 * (depth - 1)
            mask = _mask((first, first + 4))
            columns.extend((mask, mask ^ _mask(i for i in range(d) if i >> 2 & 1)))
            continue
        for value in range(2):
            columns.append(
                _mask(i for i in range(d) if i >> j & 1 and i >> k & 1 == value)
            )
    columns.append(0)
    charges = [0] * d
    for level in range(depth):
        start = 8 * level
        pos = tuple(start + i for i in (0, 3, 4, 7))
        neg = tuple(start + i for i in (1, 2, 5, 6))
        for i in pos:
            charges[i] = (-2) ** level
        for i in neg:
            charges[i] = -((-2) ** level)
        columns.extend(_mask((i, j)) for i, j in product(pos, neg))
        for group in (pos, neg):
            if level + 1 < depth:
                # Each of two disjoint pairs combined with each of two
                # singleton positions of the next group, same sign.
                for pair, j in product((group[:2], group[2:]), group[:2]):
                    columns.append(_mask((*pair, j + 8)))
            else:
                columns.extend(_mask((group[j], group[(j + 1) % 4])) for j in range(4))
    # These three masks together with the empty column contribute even
    # parity on the exterior integer lattice.
    pos0, pos1, pos2, pos3 = pos
    a = _mask((pos0, pos1, pos2, neg[0]))
    b = _mask((pos0, pos1, pos3, neg[1]))
    columns.extend((a, b, a ^ b))
    for i in range(8 * depth, d, 2):
        columns.extend((1 << i, 1 << (i + 1), 3 << i))
    # The negative set of the second marker is the first toggled by
    # the parity of the observed inputs.
    columns.extend((1, 1 ^ _mask(i for i in range(d) if i.bit_count() % 2)))
    # The extra markers replace ordinary input pairs, with the same
    # readings. Each uses its own dummy index of zero charge.
    for j in range(3, degree + 2):
        mask = 1 | (1 << (d // 2 + j - 3))
        columns.extend((mask, mask ^ _mask(i for i in range(d) if i >> j & 1)))
    return DepthSystem(depth, twist, p, tuple(charges), tuple(columns), degree)
