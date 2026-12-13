"""Solve indexed exact cover with the proved free-torsion six-ring relation.

Each linked record constrains four readings (x,y,z,x), measured jointly at
any H-H cutoff from 212 through 216 pm. Count assignments, not coordinates.
"""

import argparse
import json
from functools import lru_cache
from pathlib import Path

import diamond_logic
import exact_cover
import flexible_six


@lru_cache(maxsize=1)
def relation():
    """Verify the bijection to the row indices used by the existing join."""
    proof = flexible_six.certificate()
    words = proof["gate"]["words"]
    rows = [
        s[0] + s[1] + s[3] + s[0] for s, _ in diamond_logic.library() if s[0] == s[2]
    ]
    if sorted(rows) != words:
        raise ArithmeticError("free ring and normalized chair tables differ")
    return frozenset(words)


def solve(problem, export=None):
    words = relation()
    variables, gates = diamond_logic.circuit(problem)
    ways, example, peak = diamond_logic.join(gates)
    cover = None
    witness = None
    if example is not None:
        cover = [i for i in range(len(problem["sets"])) if (example >> (i + 2)) & 1]
        exact_cover.verify(problem, {"cover": cover})
        witness = []
        for a, b, c in gates:
            row = "".join(
                str(((example >> abs(lit)) & 1) ^ (lit < 0)) for lit in (a, b, c, a)
            )
            if row not in words:
                raise ArithmeticError("missing free-ring placement")
            witness.append(row)
    answer = {
        "count": ways,
        "cover": cover,
        "rings": len(gates),
        "variables": variables,
        "peak_states": peak,
    }
    if export is not None:
        payload = {
            "answer": answer,
            "fixed_bits": {"1": 0},
            "four_sites": [[a, b, c, a] for a, b, c in gates],
            "admissible": sorted(words),
            "witness_words": witness,
            "bits": None
            if example is None
            else [(example >> i) & 1 for i in range(1, variables + 1)],
        }
        with export.open("x", encoding="ascii") as f:
            json.dump(payload, f, indent=2)
            f.write("\n")
    return answer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument(
        "--export",
        type=Path,
        help="fresh file for the four-site records and one witness, if any",
    )
    args = parser.parse_args()
    try:
        print(
            json.dumps(
                solve(exact_cover.read_cli_problem(args.problem), args.export), indent=2
            )
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
