"""Compile a relation into one signed sum for an ideal projected polyene.

An exact-cover input uses universe and sets, with one output site per
candidate in input order (E = selected). Alternatively give width and
constraints. Each constraint has distinct zero-based columns and allowed
binary strings, in that order. Repeated words multiply the number of lifts.
The optional --columns Q uses a rectangular table for a single complete
list of distinct words. Column zero of the word is the low bit. A third
input format uses edges [u,v,f] with integer or string endpoints. Each
edge reads bit[u] XOR bit[v] XOR f. At least two edges are required.

Returned arm pairs (a,b) contribute a*r+b*l, with r,l = +/-1, to a
single zero sum. Signs agree for Z. After the output sites all sites
are forced Z by the sum itself. The geometry renderer takes the original
problem and uses the same compile_ring function.
"""

import argparse
import json
from math import gcd
from pathlib import Path

import exact_cover


class Closure:
    """Represent a bit at site j by a sign at arm 2*j+1, relative to arm 0."""

    def __init__(self, width, *, independent=False):
        self.sites = max(2, width)
        self.weights = [0] * (2 * self.sites)
        self.place = 1
        if independent:
            return
        # All right signs on the outputs (and any padding) must agree.
        self.require((2 * i, 1) for i in range(1, self.sites))
        self.require((2 * i + 1, 1) for i in range(width, self.sites))

    def require(self, terms, target=0):
        """Pack sum(c * bit[k]) = target. All coefficients are integers."""
        row = {0: -2 * target}
        for k, c in terms:
            row[0] += c
            row[k] = row.get(k, 0) - c
        norm = sum(map(abs, row.values()))
        for k, c in row.items():
            self.weights[k] += self.place * c
        # Each sign residual is even. Divide the final equation by two
        # before reducing it modulo these successive radices.
        self.place *= norm // 2 + 1

    def bits(self, count):
        start = self.sites
        self.sites += count
        self.weights.extend([0] * (2 * count))
        return range(2 * start + 1, 2 * self.sites, 2)

    def selector(self, count):
        """Two one-hot selections with the same index force auxiliary Z."""
        block = self.bits(count)
        for offset in (0, 1):
            self.require(((k - offset, 1) for k in block), 1)
        self.require(
            (k - offset, i * sign)
            for i, k in enumerate(block)
            for offset, sign in ((0, 1), (1, -1))
        )
        return block

    def finish(self):
        factor = gcd(*self.weights) or 1
        return [
            (a // factor, b // factor)
            for a, b in zip(self.weights[::2], self.weights[1::2], strict=True)
        ]


def column_terms(cols):
    return [(2 * i + 1, 1 << j) for j, i in enumerate(cols)]


def rectangular(out, width, values, q):
    """Select row i and column j. Base-three digits equal B_i - e_j."""
    p = ((1 << width) + q - 1) // q
    table = [0] * p
    for v in values:
        i, j = divmod(v, q)
        table[i] += 3**j
    x = out.selector(p)
    c = out.selector(q)
    y = out.bits(q)
    out.require(
        (k - offset, sign << j)
        for j, k in enumerate(y)
        for offset, sign in ((0, 1), (1, -1))
    )
    out.require(
        column_terms(range(width))
        + [(k, -q * i) for i, k in enumerate(x)]
        + [(k, -j) for j, k in enumerate(c)]
    )
    out.require(
        list(zip(x, table, strict=True))
        + [(k, -(3**j)) for block in (c, y) for j, k in enumerate(block)]
    )


def cut_ring(edges):
    if type(edges) is not list or len(edges) < 2:
        raise ValueError("expected at least two signed edges")
    groups = {}
    for i, edge in enumerate(edges):
        if (
            type(edge) is not list
            or len(edge) != 3
            or any(type(v) not in (int, str) for v in edge[:2])
            or type(edge[2]) is not int
            or edge[2] not in (0, 1)
        ):
            raise ValueError("expected [u,v,flip] with a binary flip")
        u, v, f = edge
        groups.setdefault(u, []).append((2 * i, 1))
        groups.setdefault(v, []).append((2 * i + 1, 1 - 2 * f))
    out = Closure(len(edges), independent=True)
    for incidence in groups.values():
        # Make the signed incidences all equal to their first member.
        k, s = incidence[0]
        terms = [(k, (1 - len(incidence)) * s), *incidence[1:]]
        out.require(terms, sum(c for _, c in terms) // 2)
    return len(edges), out.finish()


def compile_ring(data, columns=None):
    if type(data) is not dict:
        raise ValueError("JSON object expected")
    if set(data) == {"edges"}:
        if columns is not None:
            raise ValueError("rectangular encoding requires a table")
        return cut_ring(data["edges"])
    if set(data) == {"universe", "sets"}:
        if columns is not None:
            raise ValueError("rectangular encoding requires a table")
        n, rows = exact_cover.masks(data)
        out = Closure(len(rows))
        # Distinct universe items can impose exactly the same equation.
        # Identical candidate sets, in contrast, remain distinct sites.
        seen = set()
        for j in range(n):
            indices = tuple(i for i, row in enumerate(rows) if row >> j & 1)
            if indices not in seen:
                seen.add(indices)
                out.require(((2 * i + 1, 1) for i in indices), 1)
        return len(rows), out.finish()
    if set(data) != {"width", "constraints"}:
        raise ValueError("expected edges, width and constraints, or universe and sets")
    width, tables = data["width"], data["constraints"]
    if type(width) is not int or width < 0 or type(tables) is not list:
        raise ValueError("nonnegative width and array of constraints required")
    if columns is not None and (
        type(columns) is not int
        or columns < 1
        or len(tables) != 1
        or columns > 1 << width
    ):
        raise ValueError("expected one full table and 1 <= Q <= 2^width")
    out = Closure(width)
    for table in tables:
        if type(table) is not dict or set(table) != {"columns", "allowed"}:
            raise ValueError("expected columns and allowed")
        cols, words = table["columns"], table["allowed"]
        if (
            type(cols) is not list
            or any(type(j) is not int or not 0 <= j < width for j in cols)
            or len(set(cols)) != len(cols)
            or type(words) is not list
            or any(
                type(w) is not str or len(w) != len(cols) or set(w) - {"0", "1"}
                for w in words
            )
        ):
            raise ValueError("invalid columns or binary words")
        values = [int(w[::-1] or "0", 2) for w in words]
        if columns is None:
            block = out.selector(len(values))
            out.require(
                column_terms(cols)
                + [(k, -v) for k, v in zip(block, values, strict=True)]
            )
        else:
            if cols != list(range(width)) or len(set(values)) != len(values):
                raise ValueError(
                    "rectangular table needs columns in order and distinct rows"
                )
            rectangular(out, width, values, columns)
    return width, out.finish()


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--columns", type=int, metavar="Q")
    args = parser.parse_args()
    return compile_ring(exact_cover.read_json(args.problem), args.columns)


if __name__ == "__main__":
    width, arms = arguments(__doc__)
    print(json.dumps({"width": width, "arms": arms}, indent=2))
