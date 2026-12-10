"""Check a bounded ASCII LRAT proof using ordered, positive RUP hints only.

Each addition must reach a contradiction by hinted unit propagation under the
negation of the proposed clause. No SAT solver or molecular code is imported.
Unsupported syntax, invalid hints, missing final empty clause and exceeded
resource limits are errors. This checker targets the deposited C9 proof.
"""

import argparse
import gzip
from dataclasses import dataclass
from pathlib import Path


class ProofError(ValueError):
    """The input was unsupported or did not justify the claimed contradiction."""


@dataclass(frozen=True)
class Result:
    variables: int
    original_clauses: int
    additions: int
    deletions: int


MAX_BYTES = 5_000_000
MAX_LINES = 25_000
MAX_LINE = 8192
MAX_VAR = 2048
MAX_ID = 25_000
MAX_INSPECTIONS = 30_000_000


def _lines(data):
    if not isinstance(data, bytes) or len(data) > MAX_BYTES:
        raise ProofError("Input size limit exceeded")
    if not data.endswith(b"\n") or not data.isascii():
        raise ProofError("Expected newline-terminated ASCII")
    raw = data[:-1].split(b"\n")
    if len(raw) > MAX_LINES:
        raise ProofError("Too many lines")
    for i, line in enumerate(raw, 1):
        if not line or len(line) > MAX_LINE:
            raise ProofError(f"Invalid length at line {i}")
        yield line.split()


def _num(token):
    if len(token) > 6 or not token.lstrip(b"-").isdigit():
        raise ProofError("Invalid decimal integer")
    try:
        value = int(token)
    except ValueError as exc:
        raise ProofError("Invalid decimal integer") from exc
    if str(value).encode("ascii") != token or abs(value) > MAX_ID:
        raise ProofError("Integer outside the supported format or bounds")
    return value


def _clause(literals, n):
    if any(not 1 <= abs(x) <= n for x in literals):
        raise ProofError("Clause uses a zero or out-of-range literal")
    return tuple(dict.fromkeys(literals))


def _input(data):
    lines = iter(_lines(data))
    head = next(lines, [])
    if len(head) != 4 or head[:2] != [b"p", b"cnf"]:
        raise ProofError("Missing DIMACS header")
    n, m = map(_num, head[2:])
    if not 0 < n <= MAX_VAR or not 0 < m <= MAX_ID:
        raise ProofError("Unsupported DIMACS dimensions")
    db = {}
    for i, line in enumerate(lines, 1):
        if not line or line[-1] != b"0" or i > m:
            raise ProofError("Malformed clause or excess DIMACS rows")
        db[i] = _clause([_num(v) for v in line[:-1]], n)
    if len(db) != m:
        raise ProofError("DIMACS clause count mismatch")
    return n, m, db


def _rup(db, clause, hints, budget):
    # 'false' contains the literals already known false. Assuming every
    # proposed literal false tests implication by contradiction.
    false = set(clause)
    if any(-v in false for v in false):
        raise ProofError("Tautological proof additions are outside this subset")
    if not hints:
        raise ProofError("Missing RUP hints")
    for k, ident in enumerate(hints):
        if ident not in db:
            raise ProofError("Deleted, negative or unknown RUP hint")
        row = db[ident]
        budget -= len(row) + 1
        if budget < 0:
            raise ProofError("Propagation budget exceeded")
        unit = 0
        for v in row:
            if v in false:
                continue
            if -v in false:
                raise ProofError("Hint references a satisfied clause")
            if unit:
                raise ProofError("Hint is neither unit nor conflicting")
            unit = v
        if not unit:
            if k != len(hints) - 1:
                raise ProofError("Hints continue after conflict")
            return budget
        false.add(-unit)
    raise ProofError("No conflict after the final hint")


def verify(cnf: bytes, proof: bytes) -> Result:
    """Verify the exact supplied DIMACS and ASCII proof bytes or raise ProofError."""
    n, m, db = _input(cnf)
    last = m
    budget = MAX_INSPECTIONS
    deletes = 0
    finished = False
    for line in _lines(proof):
        if finished or len(line) < 3 or line[-1] != b"0":
            raise ProofError("Unexpected proof row or data after the empty clause")
        i = _num(line[0])
        if line[1] == b"d":
            if i != last or len(line) < 4:
                raise ProofError("Invalid deletion record")
            for token in line[2:-1]:
                d = _num(token)
                if d not in db:
                    raise ProofError("Deletion of unknown clause")
                del db[d]
                deletes += 1
            continue
        if i != last + 1:
            raise ProofError("Expected consecutive addition identifiers")
        nums = list(map(_num, line[1:-1]))
        try:
            sep = nums.index(0)
        except ValueError as exc:
            raise ProofError("Missing clause/hint separator") from exc
        clause = _clause(nums[:sep], n)
        budget = _rup(db, clause, nums[sep + 1 :], budget)
        db[i] = clause
        last = i
        finished = not clause
    if not finished:
        raise ProofError("Proof did not finish by deriving the empty clause")
    return Result(n, m, last - m, deletes)


def read_bounded(path: Path) -> bytes:
    """Read a plain or gzip input with bounds on source and decompressed bytes."""
    if not path.is_file() or path.stat().st_size > MAX_BYTES:
        raise ProofError("Input file exceeds compressed or raw size limit")
    opening = gzip.open if path.suffix == ".gz" else open
    with opening(path, "rb") as stream:
        data = stream.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ProofError("Input exceeds decompressed size limit")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    try:
        result = verify(read_bounded(args.cnf), read_bounded(args.proof))
    except (ProofError, OSError, EOFError) as error:
        parser.exit(1, f"Rejected: {error}\n")
    print(
        f"Verified UNSAT by {result.additions} RUP additions from {result.original_clauses} input clauses."
    )
