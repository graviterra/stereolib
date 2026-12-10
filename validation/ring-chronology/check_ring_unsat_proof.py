#!/usr/bin/env python3
"""Regenerate the C9 collision CNF and independently check its deposited UNSAT proof."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

from branched_ring_collision_sat import _encode
from check_ring_rup import MAX_BYTES, ProofError, read_bounded, verify

PACKET = ROOT / "docs/papers/data/branched-ring-identification/sat-certificate"
CNF_HASH = "7a4ee10e57318fc8d0bc8efddf92fbcf1af4e32ea53d6e2944d42326ccfbbc43"
PROOF_HASH = "44f5e3cb665db5c6b964b96f01195793caa9f42599baf222e0bad98fbb2a46ef"
GZIP_HASH = "7f1614bd46fbfc97e18dad222ed517c7cbd6829da781153922600213eed3aec6"


def exact_cnf():
    tree = 1
    for _ in range(7):
        tree = (1, tree, tree)
    return _encode([(1, tree)] * 9)[0].dimacs().encode("ascii")


def require(test, msg):
    if not test:
        raise ValueError(msg)


def rejection(cnf, proof):
    try:
        verify(cnf, proof)
    except ProofError:
        return
    raise AssertionError("Corrupt or unsupported derivation accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--emit-cnf",
        action="store_true",
        help="write regenerated DIMACS to stdout instead of checking",
    )
    args = parser.parse_args()
    regenerated = exact_cnf()
    if args.emit_cnf:
        sys.stdout.buffer.write(regenerated)
        return
    cnf = read_bounded(PACKET / "c9-b7.cnf")
    gz = PACKET / "c9-b7.lrat.gz"
    require(gz.is_file() and gz.stat().st_size <= MAX_BYTES, "Invalid packet size")
    proof = read_bounded(gz)

    def digest(s):
        return hashlib.sha256(s).hexdigest()

    manifest = json.loads((PACKET / "manifest.json").read_text())
    require(
        regenerated == cnf,
        "Exact current C9 encoding differs from the deposited predecessor",
    )
    require(
        digest(cnf) == CNF_HASH == manifest["cnf_sha256"], "C9 DIMACS digest mismatch"
    )
    require(
        digest(proof) == PROOF_HASH == manifest["proof_sha256"],
        "ASCII LRAT digest mismatch",
    )
    require(
        digest(gz.read_bytes()) == GZIP_HASH == manifest["gzip_sha256"],
        "Compressed LRAT digest mismatch",
    )
    result = verify(cnf, proof)
    require(
        (result.variables, result.original_clauses, result.additions, result.deletions)
        == (892, 3538, 14291, 10556),
        "Unexpected proof inventory",
    )

    # Mutations below are sent directly to the semantic verifier without a hash check.
    rejection(cnf.replace(b"\n1 0\n", b"\n-1 0\n", 1), proof)
    first = b"3539 -22 24 0 1 18 0"
    require(proof.startswith(first + b"\n"), "Unexpected first addition")
    rejection(cnf, proof.replace(first, b"3539 -22 24 0 1 -18 0", 1))
    rejection(cnf, proof.replace(first, b"3539 -22 24 0 1 0", 1))
    rejection(cnf, proof.replace(b"3540 22 -24 0 1 21 0", b"3540 22 -24 0 1 18 0", 1))
    rejection(cnf, proof[: proof.rfind(b"\n", 0, len(proof) - 1) + 1])
    rejection(cnf, proof + b"17830 0 1 0\n")
    # Satisfiable predecessor and non-unit hint must never certify UNSAT.
    rejection(b"p cnf 2 1\n1 2 0\n", b"2 0 1 0\n")
    print(
        "Exact C9 DIMACS verified; 14,291 RUP additions derive the empty clause. Seven corrupted or invalid inputs rejected."
    )


if __name__ == "__main__":
    main()
