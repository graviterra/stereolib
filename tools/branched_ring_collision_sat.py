"""Decide whether an admitted C/O/S ring has inequivalent hands with equal CIP arrays.

Use decide(sites, solver=..., timeout=...) or pass JSON sites on the command line.
The SAT solver time limit applies after compilation. UNKNOWN is never an
injectivity verdict. SAT witnesses use the caller's original pendant order.
"""

import argparse
import json
import subprocess
from dataclasses import dataclass
from math import isfinite
from pathlib import Path
from shutil import which

from affine_ring_inverse import _walks
from heterocycle_ring_recovery import _letter, _sites, assignments


class Circuit:
    """DIMACS literals; variable one is always true."""

    def __init__(self):
        self.n = 1
        self.clauses = [(1,)]

    def variable(self):
        self.n += 1
        return self.n

    def xor(self, a, b):
        if abs(a) == 1:
            return -b if a == 1 else b
        if abs(b) == 1:
            return -a if b == 1 else a
        if abs(a) == abs(b):
            return 1 if a == -b else -1
        v = self.variable()
        self.clauses.extend(((a, b, -v), (-a, -b, -v), (a, -b, v), (-a, b, v)))
        return v

    def mux(self, c, yes, no):
        if c == 1 or yes == no:
            return yes
        if c == -1:
            return no
        v = self.variable()
        self.clauses.extend(((-c, -yes, v), (-c, yes, -v), (c, -no, v), (c, no, -v)))
        return v

    def dimacs(self):
        header = f"p cnf {self.n} {len(self.clauses)}\n"
        return header + "".join(" ".join(map(str, c)) + " 0\n" for c in self.clauses)


def _roots(zs, sides, active):
    n = len(zs)
    for i in active:
        l, r = (_walks(zs, sides, i, s) for s in (1, -1))
        a, b = sides[i]
        if l[0] != r[0]:
            yield i, _letter((l[0], r[0], a, b), False) == "R", None
            continue
        offset = (
            _letter(((l[0], True), (r[0], False), (a, False), (b, False)), False) == "R"
        )
        donors = []
        for d in range(1, n):
            j, k = (i + d) % n, (i - d) % n
            if j not in active:
                continue
            donors.append(
                (
                    j,
                    _letter((l[d], r[d], *sides[j]), False) == "R",
                    k,
                    _letter((l[-d], r[-d], *sides[k]), False) == "R",
                )
            )
        yield i, offset, donors


def _output(c, hand, root):
    i, offset, donors = root
    focus = -hand[i] if offset else hand[i]
    if donors is None:
        return 1, 1, focus  # present, uppercase, numerical R
    if not donors:
        return -1, -1, -1
    pairs = [
        (-hand[j] if a else hand[j], -hand[k] if b else hand[k])
        for j, a, k, b in donors
    ]
    p, m = pairs[0]
    # Fold backwards: each earlier decisive 4b comparison overrides its successors.
    upper, winner = -1, p
    for x, y in reversed(pairs[1:]):
        plus_match = -c.xor(x, p)
        differs = c.xor(plus_match, -c.xor(y, m))
        winner = c.mux(differs, plus_match, winner)
        upper = c.mux(differs, 1, upper)
    present = c.mux(upper, 1, c.xor(p, m))
    return present, upper, c.xor(focus, winner)


def _motions(zs, sides, active):
    n = len(zs)
    colours = [(z, tuple(sorted(pair))) for z, pair in zip(zs, sides, strict=True)]
    for step in (1, -1):
        for shift in range(n):
            perm = [(shift + step * i) % n for i in range(n)]
            if all(colours[i] == colours[j] for i, j in enumerate(perm)):
                yield [
                    (i, perm[i], (step < 0) != (sides[i] != sides[perm[i]]))
                    for i in active
                ]


def _encode(sites):
    zs, sides = _sites(sites)
    c = Circuit()
    active = {i: None for i, p in enumerate(sides) if p and p[0] != p[1]}
    x, y = ({i: c.variable() for i in active} for _ in range(2))
    for root in _roots(zs, sides, active):
        p, u, s = _output(c, x, root)
        q, v, t = _output(c, y, root)
        c.clauses.extend(((-c.xor(p, q),), (-c.xor(u, v),), (-p, -c.xor(s, t))))
    motions = list(_motions(zs, sides, active))
    for motion in motions:
        c.clauses.append(
            tuple(c.xor(x[i], -y[j] if flip else y[j]) for i, j, flip in motion)
        )
    return c, x, y, motions


@dataclass(frozen=True)
class Verdict:
    """SAT means collision, UNSAT means injective, UNKNOWN gives no conclusion."""

    status: str
    witnesses: tuple[str, str] | None = None
    descriptors: str | None = None
    detail: str = ""


def _solver():
    path = which("cadical")
    if path:
        return path
    return next(
        (
            str(p)
            for p in sorted((Path.home() / ".elan/toolchains").glob("*/bin/cadical"))
            if p.is_file()
        ),
        None,
    )


def decide(sites, *, solver=None, timeout=None):
    """Decide using a trusted DIMACS solver with CaDiCaL-compatible stdin/stdout."""
    if timeout is not None and (not isfinite(timeout) or timeout <= 0):
        raise ValueError("Expected a positive finite solver timeout")
    sites = tuple(sites)
    c, x, y, motions = _encode(sites)
    cmd = solver or _solver()
    if not cmd:
        return Verdict("UNKNOWN", detail="CaDiCaL was not found")
    try:
        run = subprocess.run(
            [str(cmd)],
            input=c.dimacs(),
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as e:
        return Verdict("UNKNOWN", detail=str(e))
    lines = run.stdout.splitlines()
    statuses = [l.split() for l in lines if l.startswith("s ")]
    if run.returncode == 20 and statuses == [["s", "UNSATISFIABLE"]]:
        return Verdict("UNSAT")
    if run.returncode != 10 or statuses != [["s", "SATISFIABLE"]]:
        return Verdict(
            "UNKNOWN", detail=f"Unexpected solver status or exit {run.returncode}"
        )
    try:
        literals = {
            int(v) for l in lines if l.startswith("v ") for v in l.split()[1:]
        } - {0}
        if any(-v in literals or abs(v) > c.n for v in literals):
            raise ValueError("Conflicting or out-of-range solver literals")
        if not all(any(v in literals for v in clause) for clause in c.clauses):
            raise ValueError("Model does not certify every DIMACS clause")
        if not all(v in literals or -v in literals for v in (*x.values(), *y.values())):
            raise ValueError("Missing hand variables in solver model")
        hands = [
            [
                mapping[i] in literals if i in mapping else None
                for i in range(len(sites))
            ]
            for mapping in (x, y)
        ]
        words = tuple(
            "".join("." if h is None else str(int(h)) for h in row) for row in hands
        )
        labels = [
            "".join(r.descriptor or "." for r in assignments(sites, row))
            for row in hands
        ]
        if labels[0] != labels[1] or any(
            all((hands[0][i] != hands[1][j]) == flip for i, j, flip in m)
            for m in motions
        ):
            raise ValueError("Witness failed forward or molecular equivalence check")
    except ValueError as e:
        return Verdict("UNKNOWN", detail=str(e))
    return Verdict("SAT", words, labels[0])


def _freeze(v):
    return tuple(map(_freeze, v)) if isinstance(v, list) else v


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sites", help="JSON cycle, e.g. [[17,1],[17,1],[17,1]]")
    p.add_argument("--solver")
    p.add_argument("--timeout", type=float)
    p.add_argument(
        "--dimacs", action="store_true", help="Write CNF to stdout without solving"
    )
    args = p.parse_args()
    sites = _freeze(json.loads(args.sites))
    if args.dimacs:
        print(_encode(sites)[0].dimacs(), end="")
    else:
        print(json.dumps(vars(decide(sites, solver=args.solver, timeout=args.timeout))))
