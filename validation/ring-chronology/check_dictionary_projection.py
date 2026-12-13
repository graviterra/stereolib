"""One 4 by 4 by 2 binary table on a 32-alkene indexed perimeter."""

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from contact_codes import bits, transpose
from dictionary_ring_closure import compile_table, witness
from sparse_ring_closure import compile_table as prior


def example():
    units = [1, 2, 4, 8]
    side = units + [x ^ 1 for x in units]
    labels = [
        x + 16 * y for x in side for y in side if (x + 16 * y).bit_count() == 3
    ] + [1 << j for j in reversed(range(8))]
    assert len(set(labels)) == len(labels) == 32
    return labels, {
        "offset": "0" * 32,
        "generators": [bits(r, 32) for r in transpose(labels, 8)],
    }


def projected(coefficients, models, out):
    if "check_independent_polyene_arms" in sys.modules:
        raise RuntimeError("run this projection check in a separate process")
    import check_tether_existence as grid

    grid.SCALE = 1 << 448
    grid.ZERO = grid.Interval.enclose(0)
    grid.ONE = grid.Interval.enclose(1)
    from check_hamming_projection import ONE, ZERO, Projection, iv

    class ThirtyTwo(Projection):
        def cosine(self):
            # Starting at cos(pi/2), four halvings give cos(pi/32).
            x = ZERO
            for _ in range(4):
                x = ((ONE + x) * iv("0.5")).sqrt()
            return x

    return ThirtyTwo(32, 10**34, 10**85, Fraction(1, 10**107), 10**24).verify(
        coefficients, models, out
    )


def run(out):
    labels, table = example()
    old = prior(table)
    result = compile_table(table)
    assert result["labels"] == tuple(labels)
    assert old["forced_Z"] == 48 and result["forced_Z"] == 0
    assert len(result["gates"]) == 6
    models = {}
    for u in range(256):
        word = "".join("ZE"[(u & x).bit_count() % 2] for x in labels)
        models[word] = witness(result, word)
    assert len(models) == 256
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
        "gates": len(result["gates"]),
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
    parser.add_argument("--out", type=Path, help="save and read back all RDKit models")
    print(json.dumps(run(parser.parse_args().out), indent=2))
