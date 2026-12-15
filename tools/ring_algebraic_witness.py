"""Construct and check exact real witnesses on explicitly constrained atoms.

Input JSON has keys atoms (nonnegative count) and constraints (array).
Each row gives a kind, 0-based atom indices and, except for disjoint, data.

    ["bond",i,j,band] or ["nonbond",i,j,band]     ordinary length
    ["dot",i,center,j,band] or ["bend",i,center,j,band]   dot or cosine
    ["hand",origin,a,b,c,"positive" or "negative"]       determinant
    ["alkene",left,a,b,right,"E" or "Z"]                  ordered ligands
    ["disjoint",a,b,c,d]                                 closed segments

A band is an integer, a rational string such as "1/3" for an exact value,
or an object with optional lower, upper, openLeft and openRight as in Lean.
Every pair of different atom indices must occupy distinct points. There
are no inferred bonds, energies, priority assignments or contact radii.

Run with --input FILE or omit to use built-in controls. Search requires
z3-solver (tested with 5.5.0.0). A positive answer includes a polynomial
in ascending order (integer or rational string coefficients), 0-based distinct real root index and half-open dyadic
cell [floor/2^bits, (floor+1)/2^bits) per coordinate. --verify REPORT
rechecks these data against the original request using Python rational
arithmetic only. Solver refutations require re-solving and are not proof
certificates. An unresolved search is never interpreted as a refutation.
"""

import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from importlib import import_module
from itertools import combinations, pairwise
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from typing import Any, TypeAlias

Json: TypeAlias = dict[str, Any]
Vec: TypeAlias = tuple[Any, Any, Any]
Pair: TypeAlias = tuple[int, int]
Poly: TypeAlias = tuple[Q, ...]
Code: TypeAlias = tuple[tuple[int, ...], int]


def check(ok: bool, error: str) -> None:
    if not ok:
        raise ValueError(error)


@dataclass(frozen=True)
class Band:
    low: Q | None
    high: Q | None
    left: bool
    right: bool

    def cuts(self):
        if self.low is not None:
            yield self.low, True, self.left
        if self.high is not None:
            yield self.high, False, self.right


@dataclass(frozen=True)
class Row:
    kind: str
    sites: tuple[int, ...]
    data: Band | str | None


def rational(x: Any) -> Q:
    check(type(x) in (int, str), "use integers or rational strings")
    return Q(x)


def band(x: Any) -> Band:
    if not isinstance(x, dict):
        return Band(rational(x), rational(x), False, False)
    check(not (x.keys() - {"lower", "upper", "openLeft", "openRight"}), "unknown bound")
    left = x.get("openLeft", False)
    right = x.get("openRight", False)
    check(type(left) is bool and type(right) is bool, "expected Boolean openness")
    return Band(
        None if x.get("lower") is None else rational(x["lower"]),
        None if x.get("upper") is None else rational(x["upper"]),
        left,
        right,
    )


def parse(raw: Json) -> tuple[int, list[Row]]:
    check(
        type(raw) is dict and set(raw) == {"atoms", "constraints"},
        "expected atoms and constraints",
    )
    n = raw["atoms"]
    check(
        type(n) is int and n >= 0 and type(raw["constraints"]) is list,
        "bad molecular input",
    )
    arity = {
        "bond": 2,
        "nonbond": 2,
        "dot": 3,
        "bend": 3,
        "hand": 4,
        "alkene": 4,
        "disjoint": 4,
    }
    rows = []
    for r in raw["constraints"]:
        check(
            type(r) is list and len(r) > 0 and type(r[0]) is str and r[0] in arity,
            "unknown row",
        )
        k = r[0]
        check(len(r) == arity[k] + 1 + (k != "disjoint"), f"wrong row length for {k}")
        sites = tuple(r[1 : 1 + arity[k]])
        check(all(type(i) is int and 0 <= i < n for i in sites), "bad atom index")
        data: Band | str | None = None
        if k in ("hand", "alkene"):
            options = ("positive", "negative") if k == "hand" else ("E", "Z")
            check(r[-1] in options, "invalid orientation")
            data = r[-1]
        elif k != "disjoint":
            data = band(r[-1])
        rows.append(Row(k, sites, data))
    return n, rows


def sub(a: Vec, b: Vec) -> Vec:
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def dot(a: Vec, b: Vec) -> Any:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a: Vec, b: Vec) -> Vec:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


# Univariate arithmetic. Sturm variations at a simple root include
# that root in the count through t, so subtract it to count roots < t.
def remainder(x: Poly, y: Poly) -> Poly:
    r = list(x)
    while len(r) >= len(y):
        q = r[-1] / y[-1]
        for i, c in enumerate(y):
            r[len(r) - len(y) + i] -= q * c
        while r and r[-1] == 0:
            r.pop()
    return tuple(-a for a in r)


def evaluate(p: Poly, x: Q) -> Q:
    t = Q(0)
    for a in reversed(p):
        t = t * x + a
    return t


def variations(signs: list[int]) -> int:
    nonzero = [x for x in signs if x]
    return sum(a != b for a, b in pairwise(nonzero))


@cache
def sturm(coeffs: tuple[int, ...]) -> tuple[list[Poly], int]:
    check(
        len(coeffs) >= 2 and coeffs[-1] > 0 and gcd(*coeffs) == 1,
        "noncanonical polynomial",
    )
    seq = [
        tuple(Q(x) for x in coeffs),
        tuple(Q(i * a) for i, a in enumerate(coeffs) if i),
    ]
    while len(seq[-1]) > 1:
        r = remainder(seq[-2], seq[-1])
        check(bool(r), "expected a square-free polynomial")
        seq.append(r)
    left = variations([1 if (p[-1] > 0) == (len(p) % 2 == 1) else -1 for p in seq])
    return seq, left


@cache
def primitive_square_free(p: Poly) -> tuple[int, ...]:
    """Keep the distinct real roots of a rational polynomial in their original order.

    Lean root codes also allow trailing zeros, rational rescalings and
    repeated factors. Divide out gcd(p,p') exactly before Sturm counting.
    """
    while p and not p[-1]:
        p = p[:-1]
    check(len(p) >= 2, "zero and constant polynomials have no root code")
    a, b = p, tuple(i * c for i, c in enumerate(p) if i)
    while b:
        a, b = b, remainder(a, b)
    if len(a) > 1:
        r = list(p)
        quotient = [Q(0)] * (len(p) - len(a) + 1)
        for j in reversed(range(len(quotient))):
            q = r[j + len(a) - 1] / a[-1]
            quotient[j] = q
            for i, c in enumerate(a):
                r[i + j] -= q * c
        check(not any(r), "inexact square-free division")
        p = tuple(quotient)
    scale = lcm(*(c.denominator for c in p))
    values = tuple(int(scale * c) for c in p)
    content = gcd(*values) * (1 if values[-1] > 0 else -1)
    return tuple(c // content for c in values)


def below(coeffs: tuple[int, ...], t: Q) -> int:
    seq, left = sturm(coeffs)
    v = [evaluate(p, t) for p in seq]
    return left - variations([(z > 0) - (z < 0) for z in v]) - int(v[0] == 0)


@dataclass
class Root:
    coeffs: tuple[int, ...]
    rank: int
    lo: Q
    hi: Q

    def refine(self) -> None:
        t = (self.lo + self.hi) / 2
        if below(self.coeffs, t) > self.rank:
            self.hi = t
        else:
            self.lo = t


# Arithmetic on exact algebraic values. Products of real roots are
# stored as sparse monomials on the small set used in each predicate.
# Equal square-root fields share one generator even across rescalings.
Monomial: TypeAlias = tuple[int, ...]
Terms: TypeAlias = dict[Monomial, Q]


class Field:
    def __init__(self):
        self.roots: list[Root] = []
        self.pool: dict[Code, Real] = {}
        self.surds: dict[int, Q] = {}

    def read(self, raw: Json, bits: int) -> "Real":
        check(
            type(raw) is dict and set(raw) == {"poly", "rank", "floor"},
            "invalid coordinate",
        )
        poly, rank, k = raw["poly"], raw["rank"], raw["floor"]
        check(type(poly) is list, "expected list of rational coefficients")
        check(
            type(rank) is int and rank >= 0 and type(k) is int,
            "invalid root rank or cell",
        )
        coeffs = primitive_square_free(tuple(rational(i) for i in poly))
        lo, hi = Q(k, 1 << bits), Q(k + 1, 1 << bits)
        check(
            below(coeffs, lo) <= rank < below(coeffs, hi), "root index is outside cell"
        )
        code = (coeffs, rank)
        if code not in self.pool:
            self.pool[code] = self.generator(Root(coeffs, rank, lo, hi))
        return self.pool[code]

    def generator(self, r: Root) -> "Real":
        c = r.coeffs
        if len(c) == 2:
            return Real.constant(self, Q(-c[0], c[1]))
        i = len(self.roots)
        if len(c) == 3 and c[1] == 0:
            q = Q(-c[0], c[2])
            for j, s in self.surds.items():
                ratio = q / s
                m, n = isqrt(ratio.numerator), isqrt(ratio.denominator)
                if Q(m * m, n * n) == ratio:
                    return Real(
                        self, {(j,): Q(m if r.rank == self.roots[j].rank else -m, n)}
                    )
            self.surds[i] = q
        self.roots.append(r)
        return Real(self, {(i,): Q(1)})

    def combine(self, left: Monomial, right: Monomial) -> tuple[Monomial, Q]:
        result = list(left)
        factor = Q(1)
        for i in right:
            if i in self.surds and i in result:
                result.remove(i)
                factor *= self.surds[i]
            else:
                result.append(i)
        return tuple(sorted(result)), factor


@dataclass
class Real:
    field: Field
    terms: Terms

    @classmethod
    def constant(cls, f: Field, x: Q) -> "Real":
        return cls(f, {(): x} if x else {})

    def __add__(self, other: "Real") -> "Real":
        t = self.terms.copy()
        for k, v in other.terms.items():
            t[k] = t.get(k, Q(0)) + v
        return Real(self.field, {k: v for k, v in t.items() if v})

    def __neg__(self) -> "Real":
        return Real(self.field, {k: -v for k, v in self.terms.items()})

    def __sub__(self, other: "Real") -> "Real":
        return self + -other

    def __mul__(self, other: "Real") -> "Real":
        t: Terms = defaultdict(Q)
        for a, v in self.terms.items():
            for b, w in other.terms.items():
                k, s = self.field.combine(a, b)
                t[k] += s * v * w
        return Real(self.field, {k: v for k, v in t.items() if v})

    def interval(self) -> tuple[Q, Q]:
        lo = hi = Q(0)
        for k, v in self.terms.items():
            a = b = v
            for i in k:
                r = self.field.roots[i]
                p = (a * r.lo, a * r.hi, b * r.lo, b * r.hi)
                a, b = min(p), max(p)
            lo += a
            hi += b
        return lo, hi

    def separation(self, used: set[int]) -> int:
        """If nonzero, absolute value is at least 2^(-returned exponent).

        For an integer polynomial with leading coefficient d, d times
        each root is an algebraic integer, bounded together with all its
        conjugates by d+max(abs(lower coefficients)) by Cauchy's bound.
        Clear denominators of the entire expression by D, and bound all
        conjugates of the result by M. Its nonzero field norm has modulus
        at least one, also when the generators are algebraically dependent.
        The field degree is at most the product of input degrees e. Thus
        the expression has modulus >= 1/(D*M^(e-1)).
        """
        c = {i: self.field.roots[i].coeffs for i in used}
        degree = prod(len(v) - 1 for v in c.values())
        common = 1
        bound = Q(0)
        for k, v in self.terms.items():
            common = lcm(common, v.denominator * prod(c[i][-1] for i in k))
            bound += abs(v) * prod(1 + Q(max(map(abs, c[i][:-1])), c[i][-1]) for i in k)
        height = bound * common
        check(height.denominator == 1 and height > 0, "bad conjugate bound")
        return common.bit_length() + (degree - 1) * height.numerator.bit_length()

    def sign(self) -> int:
        if not self.terms:
            return 0
        used = {i for key in self.terms for i in key}
        exponent = None
        while True:
            lo, hi = self.interval()
            if lo > 0:
                return 1
            if hi < 0:
                return -1
            if lo == hi:
                return 0
            if exponent is None:
                exponent = self.separation(used)
            t = max(-lo, hi)
            if t.numerator.bit_length() + exponent < t.denominator.bit_length():
                return 0
            for i in sorted(used):
                self.field.roots[i].refine()


def on_segment(a: Vec, b: Vec, x: Vec) -> bool:
    # Endpoint vectors from x are antiparallel when x lies in the closed segment.
    u, v = sub(a, x), sub(b, x)
    return dot(u, v).sign() <= 0 and all(t.sign() == 0 for t in cross(u, v))


def meets(a: Vec, b: Vec, c: Vec, d: Vec) -> bool:
    u, v, w = sub(b, a), sub(d, c), sub(c, a)
    normal = cross(u, v)
    if dot(normal, w).sign() != 0:
        return False
    square = dot(normal, normal)
    if square.sign() == 0:
        # Parallel, possibly degenerate. Includes point segments.
        return any(
            (
                on_segment(a, b, c),
                on_segment(a, b, d),
                on_segment(c, d, a),
                on_segment(c, d, b),
            )
        )
    # s*u-t*v=w. Cross once with v and once with u and project onto the normal.
    for e in (v, u):
        k = dot(cross(w, e), normal)
        if k.sign() < 0 or (k - square).sign() > 0:
            return False
    return True


def holds(row: Row, points: list[Vec]) -> bool:
    vs = [points[i] for i in row.sites]
    if row.kind == "disjoint":
        return not meets(vs[0], vs[1], vs[2], vs[3])
    if row.kind == "hand":
        o, a, b, c = vs
        triple = dot(sub(a, o), cross(sub(b, o), sub(c, o)))
        return triple.sign() == (1 if row.data == "positive" else -1)
    if row.kind == "alkene":
        left, a, b, right = vs
        axis = sub(b, a)
        l = cross(axis, sub(left, a))
        r = cross(axis, sub(right, b))
        return all(v.sign() == 0 for v in cross(l, r)) and dot(l, r).sign() == (
            1 if row.data == "Z" else -1
        )
    if not isinstance(row.data, Band):
        raise TypeError("missing band")
    if row.kind in ("bond", "nonbond"):
        v = sub(vs[0], vs[1])
        value = dot(v, v)
        norm = None
    else:
        a, o, b = vs
        u, v = sub(a, o), sub(b, o)
        value = dot(u, v)
        norm = dot(u, u) * dot(v, v) if row.kind == "bend" else None
        if norm is not None and norm.sign() <= 0:
            return False
    for q, lower, strict in row.data.cuts():

        def scalar(t: Q) -> Real:
            return Real.constant(value.field, t)

        if row.kind in ("bond", "nonbond"):
            diff = 1 if q < 0 else (value - scalar(q * q)).sign()
        elif norm is None:
            diff = (value - scalar(q)).sign()
        else:
            # Compare signs before squaring. Reverse order if both are negative.
            sx, sq = value.sign(), (q > 0) - (q < 0)
            diff = (
                (sx > sq) - (sx < sq)
                if sx != sq
                else sx * (value * value - scalar(q * q) * norm).sign()
            )
        if (diff if lower else -diff) < int(strict):
            return False
    return True


def verify_points(
    n: int, rows: list[Row], coordinates: list[list[Json]], bits: int
) -> None:
    check(type(bits) is int and bits >= 0, "invalid precision")
    check(type(coordinates) is list and len(coordinates) == n, "wrong coordinate count")
    field = Field()
    points: list[Vec] = []
    for r in coordinates:
        check(type(r) is list and len(r) == 3, "expected xyz row")
        points.append(
            (field.read(r[0], bits), field.read(r[1], bits), field.read(r[2], bits))
        )
    for i, j in combinations(range(n), 2):
        check(
            any(t.sign() != 0 for t in sub(points[i], points[j])),
            f"coincident atoms {i},{j}",
        )
    for k, r in enumerate(rows):
        check(holds(r, points), f"constraint {k} ({r.kind}) failed")


Lengths: TypeAlias = dict[int, dict[int, Q]]


def squared_lengths(rows: list[Row]) -> Lengths:
    """Only exact nonnegative lengths and exact squared lengths are used."""
    neighbors: Lengths = defaultdict(dict)
    for row in rows:
        b = row.data
        if (
            not isinstance(b, Band)
            or b.low is None
            or b.low != b.high
            or b.left
            or b.right
            or b.low < 0
        ):
            continue
        if row.kind in ("bond", "nonbond"):
            i, j = row.sites
            q = b.low * b.low
        elif row.kind == "dot" and row.sites[0] == row.sites[-1]:
            i, j, _ = row.sites
            q = b.low
        else:
            continue
        if i != j:
            neighbors[i][j] = neighbors[j][i] = q
    return neighbors


def stress(rows: list[Row], lengths: Lengths) -> dict[int, dict[int, Q]]:
    """Use a PSD stress to eliminate sites in *any* locally constrained graph.

    Write B for the measured bonds and C for chords derived from exact
    cosines or dots. Set Ω = λ L_B − L_C, with λ the ratio of total squared
    lengths C/B. Any realization p satisfies tr(pᵀΩp)=0. If rational Schur
    elimination succeeds with nonnegative pivots, the trace is a sum of
    positive multiples of squared norms, each of which must vanish.
    """
    bonds: dict[Pair, Q] = {}
    chords: dict[Pair, Q] = {}
    for r in rows:
        b = r.data
        if (
            r.kind == "bond"
            and isinstance(b, Band)
            and b.low is not None
            and b.low == b.high
            and b.low > 0
            and not (b.left or b.right)
        ):
            i, j = sorted(r.sites)
            bonds[i, j] = b.low
    if not bonds:
        return {}
    for r in rows:
        b = r.data
        if (
            r.kind not in ("bend", "dot")
            or not isinstance(b, Band)
            or b.low is None
            or b.low != b.high
            or b.left
            or b.right
        ):
            continue
        i, j, k = r.sites
        u = bonds.get((min(i, j), max(i, j)))
        v = bonds.get((min(k, j), max(k, j)))
        if u and v and i != k:
            q = u * u + v * v - 2 * b.low * (u * v if r.kind == "bend" else 1)
            chords[min(i, k), max(i, k)] = q
            lengths[i][k] = lengths[k][i] = q
    if not chords:
        return {}
    scale = sum(chords.values(), Q(0)) / sum((v * v for v in bonds.values()), Q(0))
    omega: Lengths = defaultdict(lambda: defaultdict(Q))
    for edges, w in [(bonds, scale), (chords, Q(-1))]:
        for a, b_site in edges:
            omega[a][a] += w
            omega[b_site][b_site] += w
            omega[a][b_site] -= w
            omega[b_site][a] -= w
    identities = {}
    for i in sorted(omega, reverse=True):
        d = omega[i][i]
        row = {j: v for j, v in omega[i].items() if j < i and v}
        if d < 0 or (not d and row):
            return {}  # Indefinite. Even previously found pivots are discarded.
        if d:
            identities[i] = {j: -a / d for j, a in row.items()}
            for j, a in row.items():
                for k, b_entry in row.items():
                    omega[j][k] -= a * b_entry / d
    return identities


def frame(lengths: Lengths) -> tuple[Q, Q, Q, Q, set[int]] | None:
    """Resolve in-plane components from a noncollinear 0,1,2 frame.

    Coordinates are rational multiples of x₁,y₂ and an independent
    signed height. This does not choose a side of the plane.
    """
    if not (1 in lengths[0] and 2 in lengths[0] and 2 in lengths[1]):
        return None
    u, w = lengths[0][1], lengths[0][2]
    m = (u + w - lengths[1][2]) / 2
    if u <= 0 or u * w <= m * m:
        return None
    y2 = w - m * m / u
    return u, w, m, y2, lengths[0].keys() & lengths[1].keys() & lengths[2].keys()


def project(z: Any, solver: Any, v: list[Vec], lengths: Lengths) -> int:
    data = frame(lengths)
    if data is None:
        return 0
    u, w, m, y2, sites = data
    v[2] = (z.RealVal(str(m / u)) * v[1][0], v[2][1], v[2][2])
    solver.add(v[2][1] * v[2][1] == z.RealVal(str(y2)))
    for i in sorted(sites):
        r = lengths[0][i]
        h = (u + r - lengths[1][i]) / (2 * u)
        k = (w + r - lengths[2][i] - 2 * h * m) / (2 * y2)
        v[i] = (z.RealVal(str(h)) * v[1][0], z.RealVal(str(k)) * v[2][1], v[i][2])
        solver.add(v[i][2] * v[i][2] == z.RealVal(str(r - h * h * u - k * k * y2)))
    return len(sites)


def reflections(neighbors: Lengths):
    """Infer linear identities from repeated trilateration data.

    If distinct x,y have the same distances to noncollinear a,b,c,
    their midpoint is their common projection to the triangle plane.
    The squared-distance differences fix its barycentric weights.
    """

    # One triangle per pair is enough. Skip collinear triples and sparse stars.
    done = set()
    for a in sorted(neighbors):
        star = neighbors[a]
        for b, c in combinations(sorted(i for i in star if i > a), 2):
            if c not in neighbors[b]:
                continue
            u, v = star[b], star[c]
            m = (u + v - neighbors[b][c]) / 2
            det = u * v - m * m
            if det <= 0:
                continue
            groups: dict[tuple[Q, Q, Q], list[int]] = defaultdict(list)
            for i in sorted(star.keys() & neighbors[b].keys() & neighbors[c].keys()):
                groups[star[i], neighbors[b][i], neighbors[c][i]].append(i)
            for (r, t, s), ids in groups.items():
                for x, y in combinations(ids, 2):
                    if y <= c or y in done:
                        continue
                    done.add(y)
                    h = u + r - t
                    k = v + r - s
                    yield (x, y, a, b, c, (v * h - m * k) / det, (u * k - m * h) / det)


def compile_row(z: Any, s: Any, v: list[Vec], j: int, r: Row) -> None:
    p = [v[i] for i in r.sites]
    if r.kind == "disjoint":
        # Two compact closed segments are disjoint exactly when they
        # admit a strict separating plane. This includes degenerate ones.
        normal = tuple(z.Real(f"plane_{j}_{t}") for t in range(3))
        offset = z.Real(f"offset_{j}")
        for t, a in enumerate(p):
            s.add(dot(normal, a) > offset if t < 2 else dot(normal, a) < offset)
        return
    if r.kind == "hand":
        o, a, b, c = p
        h = dot(cross(sub(a, o), sub(b, o)), sub(c, o))
        s.add(h > 0 if r.data == "positive" else h < 0)
        return
    if r.kind == "alkene":
        left, a, b, right = p
        u, l, rgt = sub(b, a), sub(left, a), sub(right, b)
        h = dot(cross(u, l), cross(u, rgt))
        s.add(dot(cross(u, l), rgt) == 0, h > 0 if r.data == "Z" else h < 0)
        return
    if not isinstance(r.data, Band):
        raise TypeError("missing band")
    denominator = z.RealVal(1)
    if r.kind in ("bond", "nonbond"):
        u = sub(p[0], p[1])
        numerator = dot(u, u)
    else:
        u, w = sub(p[0], p[1]), sub(p[2], p[1])
        numerator = dot(u, w)
        if r.kind == "bend":
            denominator = dot(u, u) * dot(w, w)
            s.add(denominator > 0)
            numerator = z.If(
                numerator >= 0, numerator * numerator, -numerator * numerator
            )
    if (
        r.data.low is not None
        and r.data.low == r.data.high
        and not (r.data.left or r.data.right)
    ):
        q = r.data.low
        s.add(
            numerator
            == z.RealVal(str(q if r.kind == "dot" else q * abs(q))) * denominator
        )
        return
    for q, lower, strict in r.data.cuts():
        target = z.RealVal(str(q if r.kind == "dot" else q * abs(q))) * denominator
        x, y = (target, numerator) if lower else (numerator, target)
        s.add(x < y if strict else x <= y)


def pack(z: Any, v: Any, bits: int) -> Json:
    factor = 1 << bits
    if z.is_rational_value(v):
        x = v.as_fraction()
        return {
            "poly": [-x.numerator, x.denominator],
            "rank": 0,
            "floor": int(x * factor // 1),
        }
    check(z.is_algebraic_value(v), "nonalgebraic solver value")
    coeffs = tuple(a.as_long() for a in v.poly())
    common = gcd(*coeffs) * (1 if coeffs[-1] > 0 else -1)
    coeffs = tuple(c // common for c in coeffs)
    # Z3's rational upper bound is used only as a seed. Both endpoints
    # are compared exactly to the solver value before emission.
    k = int(v.approx(bits // 4 + 5).as_fraction() * factor // 1)
    if z.is_true(z.simplify(v * factor < k)):
        k -= 1
    check(
        z.is_true(z.simplify(v * factor >= k))
        and z.is_true(z.simplify(v * factor < k + 1)),
        "invalid solver enclosure",
    )
    rank = v.index() - 1
    return {"poly": list(coeffs), "rank": rank, "floor": k}


def reduction(n: int, rows: list[Row]):
    # Prefer highly constrained atoms as anchors. Relabel just for
    # elimination, then restore the original labels before compiling.
    degree = [0] * n
    for row in rows:
        bnd = row.data
        if (
            row.kind == "bond"
            and isinstance(bnd, Band)
            and bnd.low is not None
            and bnd.low == bnd.high
        ):
            for i in row.sites:
                degree[i] += 1
    index = {i: j for j, i in enumerate(sorted(range(n), key=lambda i: -degree[i]))}
    ordered = [Row(r.kind, tuple(index[i] for i in r.sites), r.data) for r in rows]
    lengths = squared_lengths(ordered)
    pivots = stress(ordered, lengths)
    mirrors = {
        y: {a: 2 - h - k, b: h, c: k, x: Q(-1)}
        for x, y, a, b, c, h, k in reflections(lengths)
    }
    return index, lengths, pivots, mirrors


def check_reduction(n: int, rows: list[Row], case: Json) -> None:
    """Recompute any reported plan sizes without invoking the solver."""
    keys = ("stress", "reflections", "projected")
    if not any(key in case for key in keys):
        return
    _, lengths, pivots, mirrors = reduction(n, rows)
    plan = frame(lengths)
    sizes = (
        sum(y >= 3 for y in pivots),
        sum(y >= 3 and y not in pivots for y in mirrors),
        len(plan[-1]) if plan else 0,
    )
    for key, expected in zip(keys, sizes, strict=True):
        check(
            type(case.get(key)) is int and case[key] == expected, f"invalid {key} count"
        )


def solve(raw: Json, bits: int, timeout: int, accelerate: bool = True) -> Json:
    check(type(bits) is int and bits >= 0, "invalid precision")
    check(type(timeout) is int and 0 < timeout < 2**32, "invalid timeout")
    n, rows = parse(raw)
    z = import_module("z3")
    solver = z.SolverFor("QF_NRA")
    solver.set(timeout=timeout)
    # Proper rotations and translations preserve all supplied predicates.
    # Origin, positive x-axis, and upper xy half-plane remove rigid freedom.
    v: list[Vec] = []
    for i in range(n):
        x, y, t = (z.Real(f"a_{i}_{k}") if k < i else z.RealVal(0) for k in range(3))
        v.append((x, y, t))
    if n > 1:
        solver.add(v[1][0] > 0)
    if n > 2:
        solver.add(v[2][1] >= 0)
    count = projected = eliminated = 0
    if accelerate:
        index, lengths, pivots, mirrors = reduction(n, rows)
        projected = project(z, solver, v, lengths)
        for y, formula in sorted((mirrors | pivots).items()):
            if y < 3:
                continue  # Keep the gauge intact.
            values = [
                z.simplify(
                    z.Sum([z.RealVal(str(q)) * v[i][t] for i, q in formula.items()]),
                    som=True,
                )
                for t in range(3)
            ]
            v[y] = (values[0], values[1], values[2])
            eliminated += int(y in pivots)
            count += int(y not in pivots)
        v = [v[index[i]] for i in range(n)]
    for i, j in combinations(range(n), 2):
        u = sub(v[i], v[j])
        solver.add(dot(u, u) > 0)
    for j, r in enumerate(rows):
        compile_row(z, solver, v, j, r)
    status = solver.check()
    answer: Json = {"status": str(status)}
    if accelerate:
        answer.update(reflections=count, projected=projected, stress=eliminated)
    if status == z.sat:
        model = solver.model()
        output = [
            [pack(z, model.eval(t, model_completion=True), bits) for t in p] for p in v
        ]
        verify_points(n, rows, output, bits)
        answer.update(bits=bits, coordinates=output)
    elif status == z.unknown:
        answer["reason"] = solver.reason_unknown()
    return answer


Rows: TypeAlias = list[list[Any]]
Cases: TypeAlias = dict[str, tuple[Json, str | None]]


def plane_cases():
    """Independent translation of UniversalPlaneReplay.examples, in order."""
    table = [[0, 1, 1, 1, 2], [1, 0, 2, 2, 3], [1, 2, 0, 2, 3]]
    measured = [
        ["dot", i, j, i, q] for i, row in enumerate(table) for j, q in enumerate(row)
    ]
    short = ["dot", 3, 4, 3, {"upper": 3, "openRight": True}]
    long = ["dot", 3, 4, 3, {"lower": 3, "openLeft": True}]
    close = ["bond", 3, 4, {"lower": 0, "upper": 1}]
    far = ["nonbond", 3, 4, {"lower": 2, "upper": 3}]
    tests: list[tuple[Rows, bool]] = [
        ([], True),
        ([short], True),
        ([long], True),
        ([["dot", 3, 4, 3, 3]], False),
        ([short, long], False),
        ([close], True),
        ([far], True),
        ([close, far], False),
    ]
    pos, neg = "positive", "negative"
    for a, b in [(pos, pos), (neg, neg), (pos, neg), (neg, pos)]:
        for request, expected in [(short, a == b), (long, a != b)]:
            tests.append(
                ([request, ["hand", 0, 1, 2, 3, a], ["hand", 0, 1, 2, 4, b]], expected)
            )
    for request in [close, far]:
        for b in (pos, neg):
            tests.append(
                (
                    [request, ["hand", 0, 1, 2, 3, pos], ["hand", 0, 1, 2, 4, b]],
                    (request == close) == (b == pos),
                )
            )
    for i, (rows, sat) in enumerate(tests):
        yield f"plane_{i + 1:02}", measured + rows, sat


def subdivision(d: int) -> Rows:
    """K_(d+1) with each edge subdivided once, only local bonds and bends.

    For d=3 this is the idealized adamantane carbon graph. Bridgeheads
    are 0..3. Methylene indices 4..9 follow lexicographic edge order.
    """
    neighbors: dict[int, list[int]] = defaultdict(list)
    rows: Rows = []
    for k, pair in enumerate(combinations(range(d + 1), 2), d + 1):
        for i in pair:
            rows.append(["bond", i, k, 1])
            neighbors[i].append(k)
            neighbors[k].append(i)
    for j, sites in neighbors.items():
        for i, k in combinations(sites, 2):
            rows.append(["bend", i, j, k, str(Q(-1, d))])
    return rows


def disjoint_bonds(rows: Rows) -> Rows:
    bonds = [(r[1], r[2]) for r in rows if r[0] == "bond"]
    return [
        ["disjoint", i, j, k, m]
        for (i, j), (k, m) in combinations(bonds, 2)
        if len({i, j, k, m}) == 4
    ]


def tetrahelix(n: int) -> Rows:
    # A geometric test scaffold. Interior degree six is not carbon valence.
    return [
        ["bond", i, j, 1] for i in range(n) for j in range(i + 1, min(i + 4, n))
    ] + [["hand", 0, 1, 2, 3, "positive"]]


def six_site_probe(eps: Q) -> Rows:
    """O,Z,A,B,C,D. All 12 prescribed values are squared distances.

    A dot row with the first and last site equal measures a squared
    distance. These are metric observations, with no valence assumption.
    Choose opposite endpoints of the allowed squared-distance windows.
    """

    def square(i: int, j: int, value: Q) -> list[Any]:
        return ["dot", i, j, i, str(value)]

    return (
        [square(0, j, 1 - eps if j == 1 else 1 + eps) for j in range(1, 6)]
        + [square(1, j, 2 + eps if j in (2, 4) else 2 - eps) for j in range(2, 6)]
        + [square(i, j, 2 - eps) for i, j in [(2, 3), (3, 4), (2, 5)]]
    )


def fixtures() -> Cases:
    out: Cases = {}

    def add(name: str, n: int, rows: Rows, sat: bool = True):
        out[name] = ({"atoms": n, "constraints": rows}, "sat" if sat else "unsat")

    add("empty", 0, [])
    add("tetrahedron", 4, tetrahelix(4) + disjoint_bonds(tetrahelix(4)))
    add("tetrahelix_72", 72, tetrahelix(72))
    for sign in ("positive", "negative"):
        add(
            "bipyramid_" + sign,
            5,
            tetrahelix(5) + [["hand", 1, 2, 3, 4, sign]],
            sign == "positive",
        )
    for strict in (False, True):
        add(
            "bipyramid_gap_" + str(int(strict)),
            5,
            tetrahelix(5) + [["dot", 0, 4, 0, {"lower": "8/3", "openLeft": strict}]],
            not strict,
        )
    ring: Rows = [
        [
            "bond",
            i,
            (i + 1) % 4,
            {"lower": 1, "upper": 2, "openLeft": True, "openRight": True},
        ]
        for i in range(4)
    ]
    add("strict_ring", 4, ring + disjoint_bonds(ring))
    chain: Rows = [["bond", i, i + 1, 1] for i in range(3)] + [
        ["bend", 0, 1, 2, 0],
        ["bend", 1, 2, 3, 0],
    ]
    square = chain + [["bond", 0, 3, 1]]
    for g in ("E", "Z"):
        add("square_" + g, 4, square + [["alkene", 0, 1, 2, 3, g]], g == "Z")
    add("open_E", 4, chain + [["alkene", 0, 1, 2, 3, "E"], ["dot", 0, 3, 0, 5]])
    add("crossing", 4, square + [["disjoint", 0, 2, 1, 3]], False)
    add(
        "point_on_segment",
        3,
        [
            ["bond", 0, 1, 1],
            ["bond", 1, 2, 1],
            ["bond", 0, 2, 2],
            ["disjoint", 0, 2, 1, 1],
        ],
        False,
    )
    add("planar_hexagon", 6, subdivision(2))
    chair: Rows = [
        ["dot", i, j, i, (1, "8/3", "11/3")[min(j - i, 6 - j + i) - 1]]
        for i, j in combinations(range(6), 2)
    ]
    add(
        "chair",
        6,
        chair + [["bend", (i - 1) % 6, i, (i + 1) % 6, "-1/3"] for i in range(6)],
    )
    cage = subdivision(3)
    add("adamantane", 10, cage + disjoint_bonds(cage))
    add("adamantane_contact", 10, cage + [["nonbond", 0, 7, {"lower": 2}]], False)
    add(
        "adamantane_chord",
        10,
        cage + [["dot", 0, 7, 0, "11/3"], ["dot", 4, 9, 4, "16/3"]],
    )
    add("dimension_four", 15, subdivision(4), False)
    add("six_site_nominal", 6, six_site_probe(Q(0)) + [["dot", 4, 5, 4, 2]])
    add("six_site_lift", 6, six_site_probe(Q(0)) + [["dot", 4, 5, 4, 4]], False)
    for denominator in (100, 1000, 10000):
        eps = Q(1, denominator)
        add(
            f"six_site_strict_{denominator}",
            6,
            six_site_probe(eps)
            + [["dot", 4, 5, 4, {"lower": str(2 + 11 * eps), "openLeft": True}]],
        )
    for name, rows, expected in plane_cases():
        add(name, 5, rows, expected)
    return out


def check_arithmetic() -> None:
    # Different roots of the same cubic are dependent. This sum vanishes
    # exactly even though no monomial in the sparse representation cancels.
    f = Field()
    a, b, c = [
        f.read({"poly": [1, -3, 0, 1], "rank": r, "floor": k}, 0)
        for r, k in enumerate((-2, 0, 1))
    ]
    check(
        (a + b + c).sign() == 0 and (a * b * c + Real.constant(f, Q(1))).sign() == 0,
        "dependent cubic roots",
    )
    # Dyadic cells need not isolate a single root. Trust the index only
    # after checking both boundaries, including a root at the left one.
    p = [0, -1, 2]
    lo = f.read({"poly": p, "rank": 0, "floor": 0}, 0)
    hi = f.read({"poly": p, "rank": 1, "floor": 0}, 0)
    check(lo.sign() == 0 and (hi - lo).sign() > 0, "root selection")
    for poly, rank, k in [
        (p, 0, -1),
        (p, 2, 0),
        (p, -1, 0),
        (p, True, 0),
        ([1, -2, 1], 1, 1),
        ([1, 0, 1], 0, 0),
        ([0, 1], 0, 1),
        ([0, 0], 0, 0),
    ]:
        try:
            f.read({"poly": poly, "rank": rank, "floor": k}, 0)
        except ValueError:
            continue
        raise ValueError("invalid root accepted")
    for poly, rank, k in [
        ([0, 0, "-1/2", 0], 0, 0),
        ([1, -2, 1], 0, 1),
        ([0, 1, -2, 1, 0], 1, 1),
    ]:
        value = f.read({"poly": poly, "rank": rank, "floor": k}, 0)
        check(
            (value - Real.constant(f, Q(k))).sign() == 0, "multiple-root normalization"
        )
    # The sign at every coordinate matters. Reflecting a positive tetrahedron
    # violates only its hand, despite satisfying every metric observation.
    zero = {"poly": [0, 1], "rank": 0, "floor": 0}
    one = {"poly": [-1, 1], "rank": 0, "floor": 1}
    points = [
        [zero, zero, zero],
        [one, zero, zero],
        [zero, one, zero],
        [zero, zero, one],
    ]
    row = Row("hand", (0, 1, 2, 3), "positive")
    verify_points(4, [row], points, 0)
    points[3][2] = {"poly": [1, 1], "rank": 0, "floor": -1}
    try:
        verify_points(4, [row], points, 0)
    except ValueError:
        return
    raise ValueError("wrong orientation accepted")


def verify_report(cases: Cases, report: Json, timeout: int) -> Json:
    check(
        type(report) is dict
        and type(report.get("cases")) is dict
        and report["cases"].keys() == cases.keys(),
        "case list mismatch",
    )
    verified = rerun = 0
    for name, (raw, expected) in cases.items():
        case = report["cases"][name]
        check(
            type(case) is dict
            and json.dumps(case.get("input"), sort_keys=True)
            == json.dumps(raw, sort_keys=True),
            f"{name}: request mismatch",
        )
        status = case.get("status")
        check(
            status in ("sat", "unsat") and (expected is None or status == expected),
            f"{name}: invalid or unresolved answer",
        )
        n, rows = parse(raw)
        check_reduction(n, rows, case)
        if status == "sat":
            verify_points(n, rows, case.get("coordinates"), case.get("bits"))
            verified += 1
        else:
            check(
                "coordinates" not in case and "bits" not in case, "unexpected witness"
            )
            check(
                solve(raw, 0, timeout)["status"] == "unsat",
                f"{name}: refutation not reproduced",
            )
            rerun += 1
    return {"witnesses_checked": verified, "solver_refutations_repeated": rerun}


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--input", type=Path, help="single JSON request, required also on replay"
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", type=Path, help="check a saved JSON report")
    mode.add_argument(
        "--self-test",
        action="store_true",
        help="run arithmetic tests and a JSON round trip",
    )
    parser.add_argument(
        "--bits", type=int, default=40, help="dyadic fractional bits, default 40"
    )
    parser.add_argument(
        "--timeout-ms",
        type=int,
        default=5000,
        help="per solver check, excludes witness replay",
    )
    args = parser.parse_args()
    try:
        cases: Cases = (
            fixtures()
            if args.input is None
            else {"request": (json.loads(args.input.read_text()), None)}
        )
        if args.verify is not None:
            print(
                json.dumps(
                    verify_report(
                        cases, json.loads(args.verify.read_text()), args.timeout_ms
                    )
                )
            )
            return 0
        answers = {}
        unresolved = False
        for name, (raw, expected) in cases.items():
            result = solve(raw, args.bits, args.timeout_ms)
            status = result["status"]
            if status == "unknown":
                unresolved = True
            else:
                check(
                    expected is None or status == expected,
                    f"{name}: unexpected status {status}",
                )
            answers[name] = {"input": raw, **result}
        report = json.dumps(
            {
                "solver": "z3 " + import_module("z3").get_version_string(),
                "cases": answers,
            },
            sort_keys=True,
        )
        if args.self_test and not unresolved:
            check_arithmetic()
            print(json.dumps(verify_report(cases, json.loads(report), args.timeout_ms)))
        else:
            print(report)
        return 2 if unresolved else 0
    except (ImportError, OSError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
