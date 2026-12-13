"""Encode exact cover entirely by allowed frame reversals on one fixed library.

For t optional sites the three populations are the same for every instance.
Binary generator masks specify the reversals allowed on those sites, with
bit zero at block 7. All seven other sites permit independent reversal.
The report gives the first differing order, the full distance there and
the exact count from the distance at the incidence threshold. A filtered
experiment is included as a separate control.

Use --encode-only to avoid the potentially exponential binary optimization.
Use --export DIR to write the three fully framed V3000 populations. Reversal
permissions are supplied separately in the JSON, never by editing a file.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial, gcd
from pathlib import Path

if __package__:
    from .branch_exact_cover import _prepare
    from .exact_cover import read_cli_problem
    from .parity_trellis import minimum_xor
    from .ternary_cover import _text, export, problem
else:
    from branch_exact_cover import _prepare
    from exact_cover import read_cli_problem
    from parity_trellis import minimum_xor
    from ternary_cover import _text, export, problem


@dataclass(frozen=True)
class Code:
    slots: int
    generators: tuple[int, ...]
    threshold_weight: int
    starts: tuple[tuple[int, int], ...]


def library(slots):
    """Fixed six classes and a pair of two-site classes per optional block."""
    if type(slots) is not int or slots < 0:
        raise ValueError("expected a nonnegative number of optional sites")
    return problem({"universe": [0, 1, 2], "sets": [[0, 1, 2]] + [[0, 2]] * slots})


def encode(instance):
    """Construct generators. Odd checks hit each item an odd number of times."""
    n, rows = _prepare(instance, False)
    # Dividing incidences by a common odd divisor preserves parity.
    scale = gcd(n, *(s.bit_count() for s in rows.values()))
    scale //= scale & -scale
    need = n // scale
    starts = []
    items = [0] * n
    generators = []
    t = 0
    for index, mask in rows.items():
        size = mask.bit_count() // scale
        starts.append((index, t))
        generators.extend(3 << j for j in range(t, t + size - 1))
        while mask:
            bit = mask & -mask
            items[bit.bit_length() - 1] |= 1 << t
            mask ^= bit
        t += size
    if need % 2:
        # Orthogonality means all item syndromes must agree.
        generators.extend(m ^ items[0] for m in items[1:])
    else:
        # For even threshold weight, tag the common syndrome with one bit.
        generators.extend(m | 1 << t for m in items)
        need += 1
        t += 1
    return Code(t, tuple(sorted(set(generators) - {0})), need, tuple(starts))


def _columns(slots, generators):
    if type(slots) is not int or slots < 0:
        raise ValueError("expected a nonnegative number of optional sites")
    columns = [1] * slots
    for j, mask in enumerate(generators, 1):
        if type(mask) is not int or mask < 0 or mask.bit_length() > slots:
            raise ValueError("invalid reversal generator")
        while mask:
            bit = mask & -mask
            columns[bit.bit_length() - 1] |= 1 << j
            mask ^= bit
    return columns


def shortest(slots, generators):
    """Solve from the reversal group alone. Count all shortest odd checks."""
    return minimum_xor(_columns(slots, generators), 1)


def first_distinction(slots, left, right, offset=1):
    """First moment distinguishing two random relabelling laws at fixed phase.

    The second return value is a parity check and the side on which it
    holds. A distinguishing check violates at least one generator on
    the other side. Search for each such violation, keeping the cheapest.
    """
    if type(offset) is not int or offset not in (0, 1, 2):
        raise ValueError("expected a trit")
    sides = tuple(left), tuple(right)
    columns = [_columns(slots, g) for g in sides]
    best = None
    for side, base in enumerate(columns):
        flag = 1 << (1 + len(sides[side]))
        for generator in sides[1 - side]:
            data = [c | flag if generator >> i & 1 else c for i, c in enumerate(base)]
            for odd in range(1 + bool(offset)):
                trial = minimum_xor(data, flag | odd)
                if trial is not None:
                    answer = (2 * trial.cost + 6 * odd, (trial.selected, side))
                    if best is None or answer < best:
                        best = answer
    return (None, None) if best is None else best


def conditional_tv(d, mixed):
    """Opposite phases on one minimum support, with mixed LR pairs."""
    if (
        type(d) is not int
        or d < 1
        or d % 2 == 0
        or type(mixed) is not int
        or not 0 <= mixed <= d
    ):
        raise ValueError("expected positive odd support and valid mixed count")
    if not mixed:
        return Fraction(2, 3) ** (6 + d)
    u = 3**mixed
    p = 2 * (2**mixed - 2)
    q = 0 if mixed % 2 else 2
    mean = Fraction(2 * u * u - (u - p - q) ** 2 - (u - q) ** 2, 4 * u * u)
    return Fraction(2, 3) ** (5 + d - mixed) * mean


def distance(classes, d, count):
    """Unfiltered distance at the first difference of the opposite phases."""
    if not count:
        return Fraction(0)
    k = 6 + 2 * d
    total = sum(comb(d, m) * conditional_tv(d, m) for m in range(d + 1))
    return Fraction(count * factorial(k), classes**k) * total


def analyze(code, encode_only=False):
    t = code.slots
    d = code.threshold_weight
    k = 6 + 2 * d
    r = 6 + 2 * t
    report = {
        "optional_sites": t,
        "reversal_generators": [hex(x) for x in code.generators],
        "blocks": 7 + t,
        "classes": r,
        "records_per_population": 9 * r,
        "threshold": k,
    }
    if encode_only:
        return report
    best = shortest(t, code.generators)
    if best is not None and best.cost < d:
        raise ArithmeticError("odd incidence bound violated")
    count = 0
    cover = None
    if best is not None and best.cost == d:
        count = best.count
        selected = set(best.selected)
        cover = [i for i, start in code.starts if i >= 0 and start in selected]
    first_tv = Fraction(0) if best is None else distance(r, best.cost, best.count)
    report.update(
        {
            "first_01": 6,
            "first_12": None if best is None else 6 + 2 * best.cost,
            "shortest_odd_check": None if best is None else best.selected,
            "minimum_count": 0 if best is None else best.count,
            "cover": cover,
            "count": count,
            "tv_12_at_first": None if best is None else _text(first_tv),
            "tv_12_at_threshold": _text(first_tv if count else Fraction(0)),
            "filtered_tv_12_at_threshold": _text(
                Fraction(count, r**k) * Fraction(2, 3) ** (6 + d)
            ),
        }
    )
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--encode-only", action="store_true")
    args = parser.parse_args()
    try:
        code = encode(read_cli_problem(args.instance))
        result = analyze(code, args.encode_only)
        if args.export:
            export(library(code.slots), args.export)
        print(json.dumps(result, indent=2))
    except (ArithmeticError, ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
