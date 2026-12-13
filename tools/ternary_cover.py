"""Exact cover with fully oriented carbon junctions and threefold rotations.

Each class of perimeters is uniform on one trit equation. The first target
row has right hand side 0, 1 or 2 in the three populations. --pin keeps
the local frame at the specified zero-based blocks, and allows reflections
at the others. With no --pin, all frames are kept. --pin alone erases all.
The threshold distances can be calculated without writing molecular files.
Pinning is applied to the observation after import. Exported SDFs always
include every frame and all 3D coordinates.

The ternary elimination is exponential in cut width. Writing the indexed
populations requires only polynomial space and can be selected on its own.
"""

import argparse
import json
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from itertools import product
from math import factorial
from pathlib import Path

if __package__:
    from .branch_exact_cover import _chains, _prepare
    from .diamond_cycle import construct, write_records
    from .exact_cover import read_cli_problem
else:
    from branch_exact_cover import _chains, _prepare
    from diamond_cycle import construct, write_records
    from exact_cover import read_cli_problem


@dataclass(frozen=True)
class Row:
    chain: int
    terms: tuple[tuple[int, int], ...]
    charged: tuple[int, ...]


@dataclass(frozen=True)
class Problem:
    sites: int
    threshold: int
    rows: tuple[Row, ...]


def problem(instance, triples=False):
    """One signed equation per chain vertex, with a private column per link."""
    n, candidates = _prepare(instance, triples)
    chains, sites = _chains(n, candidates, triples)
    rows = []
    for chain, masks in chains.items():
        for j, mask in enumerate(masks):
            terms = []
            charged = []
            while mask:
                bit = mask & -mask
                mask ^= bit
                i = bit.bit_length() - 1
                if i < n:
                    sign = -1 if chain == -1 else 1
                    # Every item is used by the target. Charge it just there.
                    if chain == -1:
                        charged.append(i)
                else:
                    sign = -1 if j and masks[j - 1] & bit else 1
                    # A used private site occurs at both ends of its link.
                    if sign == 1:
                        charged.append(i)
                terms.append((i, sign))
            rows.append(Row(chain, tuple(terms), tuple(charged)))
    threshold = n - 2 + n // 3 if triples else 2 * n
    return Problem(sites, threshold, tuple(rows))


def population(spec, rhs):
    """Integer multiplicities. Every class has total mass nine."""
    if type(rhs) is not int or rhs not in (0, 1, 2):
        raise ValueError("right hand side must be a trit")
    data = {}
    for j, row in enumerate(spec.rows):
        for assignment in product(range(3), repeat=len(row.terms)):
            word = ["-"] * spec.sites
            total = 0
            for (i, sign), value in zip(row.terms, assignment, strict=True):
                word[i] = str(value)
                total += sign * value
            if total % 3 == (0 if j else rhs):
                key = "".join(word)
                if key in data:
                    raise ArithmeticError("overlapping classes")
                data[key] = 3 ** (3 - len(row.terms))
    return data


def _add(left, right, scale):
    result = dict(left)
    for i, c in right.items():
        new = (result.get(i, 0) + scale * c) % 3
        if new:
            result[i] = new
        else:
            result.pop(i, None)
    return result


def _coordinates(spec):
    """Right-to-left basis. An entry at i can no longer change after row i."""
    pivots = {}

    def reduce_vector(vector):
        used = {}
        while vector:
            p = max(vector)
            if p not in pivots:
                break
            v, combination = pivots[p]
            scale = vector[p]
            vector = _add(vector, v, -scale)
            used = _add(used, combination, scale)
        return vector, used

    columns = [None] * len(spec.rows)
    for j in reversed(range(len(spec.rows))):
        vector = {i: c % 3 for i, c in spec.rows[j].terms}
        if j == 0:
            vector[spec.sites] = 1
        rest, used = reduce_vector(vector)
        if rest:
            p = max(rest)
            inv = rest[p]  # each nonzero trit is its own inverse
            combo = _add({j: 1}, used, -1)
            pivots[p] = (_add({}, rest, inv), _add({}, combo, inv))
            columns[j] = {j: 1}
        else:
            columns[j] = used
    rest, target = reduce_vector({spec.sites: 1})
    return columns, None if rest else tuple(sorted(target.items()))


def minimum(spec, pinned, *, require_hit=False):
    """Minimize nonzero dual coefficients with lambda[0]=1.

    Each shortest bad support has a unique normalized dependence. Count
    its union of protected and erased sites using the chain charges.
    """
    columns, start = _coordinates(spec)
    if start is None:
        return None, (), Counter(), 0
    live = {(start, False): (0, (), Counter({(False, 0): 1}))}
    peak = 1
    for j, delta in enumerate(columns):
        nxt = {}
        charges = spec.rows[j].charged
        erased = sum(i not in pinned for i in charges)
        locked = erased < len(charges)
        for (state, reached), (cost, example, hist) in live.items():
            for c in (0, 1, 2):
                residual = _add(state, delta, -c)
                if j in residual:
                    continue
                key = (
                    tuple(sorted(residual.items())),
                    reached or (require_hit and locked and bool(c)),
                )
                score = cost + bool(c)
                if key in nxt and score > nxt[key][0]:
                    continue
                if key not in nxt or score < nxt[key][0]:
                    nxt[key] = (score, example + ((j, c),) if c else example, Counter())
                out = nxt[key][2]
                for (hit, m), count in hist.items():
                    out[hit or (locked and bool(c)), m + (erased if c else 0)] += count
        live = nxt
        peak = max(peak, len(live))
    if ((), require_hit) not in live:
        return None, (), Counter(), peak
    cost, example, hist = live[(), require_hit]
    return cost, example, hist, peak


def _text(value):
    return (
        str(Decimal(value.numerator))
        if value.denominator == 1
        else f"{Decimal(value.numerator)}/{Decimal(value.denominator)}"
    )


def analyze(spec, pinned=None):
    """First distinguishing orders and exact TV at the incidence threshold."""
    pins = set(range(spec.sites) if pinned is None else pinned)
    if any(type(i) is not int or not 0 <= i < spec.sites for i in pins):
        raise ValueError("invalid pinned site")
    cost, example, hist, peak = minimum(spec, pins)
    first12 = None
    certificate12 = ()
    if pins and cost is not None:
        # For offsets 1 versus 2 every contributing character product
        # must link the marked row to a protected sign. A dependence
        # already touching one works. Otherwise draw a touching row
        # twice with opposite Fourier coefficients. It shares an item
        # site with the mandatory target chain, so passes on its sign.
        best, hitting, _, peak12 = minimum(spec, pins, require_hit=True)
        peak = max(peak, peak12)
        if best is not None and best <= cost + 2:
            first12, certificate12 = best, hitting
        else:
            j = next(
                j for j, row in enumerate(spec.rows) if pins.intersection(row.charged)
            )
            first12 = cost + 2
            certificate12 = example + ((j, 1), (j, 2))
    k = spec.threshold
    if cost is not None and cost < k:
        raise ArithmeticError("incidence lower bound violated")
    count = 0
    witness = None
    zero_one = one_two = Fraction(0)
    if cost == k:
        witness = sorted(
            {spec.rows[i].chain for i, _ in example if spec.rows[i].chain >= 0}
        )
        for (locked, m), weight in hist.items():
            count += weight
            if locked:
                contribution = weight * Fraction(2, 3) ** m
                one_two += contribution
                zero_one += contribution
            else:
                zero_one += weight * Fraction(2, 3) ** (m - 1)
    scale = Fraction(factorial(k), len(spec.rows) ** k)
    return {
        "sites": spec.sites,
        "classes": len(spec.rows),
        "records_per_population": 9 * len(spec.rows),
        "pinned": sorted(pins),
        "threshold": k,
        "first_01": cost,
        "first_12": first12,
        "cover": witness,
        "count": count,
        "tv_01_at_threshold": _text(scale * zero_one),
        "tv_12_at_threshold": _text(scale * one_two),
        "normalized_01": _text(zero_one),
        "normalized_12": _text(one_two),
        "minimum_certificate": example,
        "certificate_12": certificate12,
        "peak_states": peak,
    }


def export(spec, folder):
    """Write an orientated V3000 library for each target offset."""
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    carbon = construct(spec.sites)
    for b in range(3):
        write_records(carbon, population(spec, b), folder / f"offset-{b}.sdf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--triples", action="store_true")
    parser.add_argument("--pin", type=int, nargs="*")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--encode-only", action="store_true")
    args = parser.parse_args()
    if args.encode_only and not args.export:
        parser.error("--encode-only requires --export")
    if args.encode_only and args.pin is not None:
        parser.error("--pin applies only to analysis, not --encode-only")
    try:
        spec = problem(read_cli_problem(args.instance), args.triples)
        if not args.encode_only:
            print(json.dumps(analyze(spec, args.pin), indent=2))
        if args.export:
            export(spec, args.export)
    except (ArithmeticError, ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
