"""Isolated high-precision replay of a 64-site ring with missing labels.

The higher grid resolution applies only to this process. Importing this
file does not change the regular 160-bit verifier or its constants.
"""

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from balanced_ring_closure import compile_table as prior
from contact_codes import bits, transpose
from sparse_ring_closure import compile_table, short_basis, witness


def projected(coefficients, models, out):
    if "check_independent_polyene_arms" in sys.modules:
        raise RuntimeError("run the high-precision check in a separate process")
    import check_tether_existence as grid

    # Initialize the interval scale before the arm modules precompute
    # reference vectors. Only these three globals and Interval are used.
    grid.SCALE = 1 << 640
    grid.ZERO = grid.Interval.enclose(0)
    grid.ONE = grid.Interval.enclose(1)
    from check_hamming_projection import ONE, ZERO, Projection, iv

    class SixtyFour(Projection):
        def cosine(self):
            # cos(pi/2) = 0, five positive half angles give cos(pi/64).
            x = ZERO
            for _ in range(5):
                x = ((ONE + x) * iv("0.5")).sqrt()
            return x

    return SixtyFour(64, 10**55, 10**130, Fraction(1, 10**163), 10**42).verify(
        coefficients, models, out
    )


def run(out):
    labels = [x for x in range(1, 128, 2) if x not in (1, 5, 9)] + [2, 4, 6]
    table = {
        "offset": "0" * 64,
        "generators": [bits(r, 64) for r in transpose(labels, 7)],
    }
    old = prior(table)
    result = compile_table(table)
    assert old["forced_Z"] == 103
    assert result["method"] == "virtual" and result["forced_Z"] == 0
    assert len(result["added"]) == 3
    defect = 64 - 7 - len(short_basis(labels, 3))
    assert defect == 11
    models = {}
    for a in range(128):
        word = "".join("ZE"[(a & x).bit_count() % 2] for x in labels)
        models[word] = witness(result, word)
    assert len(models) == 128
    data = projected(result["coefficients"], models, out)
    if out is not None:
        import rdkit

        data.update(rdkit=rdkit.__version__)
        for name, obj in (
            ("generators", table),
            ("compiled", result),
            ("lifts", models),
        ):
            (out / f"{name}.json").write_text(
                json.dumps(obj, indent=2) + "\n", encoding="ascii"
            )
    return {
        **data,
        "defect": defect,
        "temporary_labels_in_reduced_basis": result["added"],
        "previous_extra_Z": old["forced_Z"],
        "extra_Z": result["forced_Z"],
        "maximum_absolute_coefficient": max(
            abs(x) for pair in result["coefficients"] for x in pair
        ),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="save projection and replay every word through RDKit"
    )
    print(json.dumps(run(parser.parse_args().out), indent=2))
