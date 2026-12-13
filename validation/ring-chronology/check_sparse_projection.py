"""Certify the 15-row feedback example, with optional 3D export and readback."""

import argparse
import json
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import null_basis
from balanced_ring_closure import compile_table as previous
from check_hamming_projection import verify
from contact_codes import bits, transpose
from sparse_ring_closure import compile_checks, compile_table, witness

READ = (1, 0, 2, 0, 7, 0, 2, 4, 0, 3, 0, 1, 6, 0, 5)


def feedback(out=None):
    rows = [
        (1 << i) | (1 << ((i + 1) % 15)) | (1 << (15 + j)) for i, j in enumerate(READ)
    ]
    checks = {"columns": list(transpose(rows, 23)), "rows": 15, "syndrome": 1}
    result = compile_checks(checks, private_only=True)
    assert [row["private"] for row in result["equations"]] == [[i] for i in range(15)]
    generators = null_basis(rows, 23)
    labels = set(transpose(generators, 23))
    assert len(generators) == 8 and len(labels) == 23 and 0 not in labels
    table = {
        "generators": [bits(x, 23) for x in generators],
        "offset": result["offset"],
    }
    old = previous(table)
    assert old["forced_Z"] == 28 and len(old["coefficients"]) == 51
    rediscovered = compile_table(table, private_only=True)
    # Independent enumeration by walking once around the cycle.
    models = {}
    for values in product(range(2), repeat=9):
        start, *y = values
        x = [start]
        for i, j in enumerate(READ):
            x.append(x[-1] ^ y[j] ^ (i == 0))
        assert (x[-1] == start) == (sum(y[3:]) % 2 == 1)
        if x[-1] != start:
            continue
        word = "".join("ZE"[b] for b in x[:-1] + y)
        models[word] = witness(result, word)
        signs = witness(rediscovered, word)
        assert (
            sum(
                a * s + b * t
                for (a, b), (s, t) in zip(
                    rediscovered["coefficients"], signs, strict=True
                )
            )
            == 0
        )
    assert len(models) == 256
    assert all(
        len({(w[i], w[j]) for w in models}) == 4 for i in range(23) for j in range(i)
    )
    data = verify(result["coefficients"], models, out)
    if out is not None:
        for name, obj in (
            ("checks", checks),
            ("generators", table),
            ("compiled", result),
            ("lifts", models),
        ):
            (out / f"{name}.json").write_text(
                json.dumps(obj, indent=2) + "\n", encoding="ascii"
            )
        import rdkit

        data.update(rdkit=rdkit.__version__)
    return {
        **data,
        "distinct_nonzero_labels": len(labels),
        "pair_marginals_full": 253,
        "previous_extra_Z": old["forced_Z"],
        "extra_Z": result["forced_Z"],
        "maximum_absolute_coefficient": max(
            abs(c) for pair in result["coefficients"] for c in pair
        ),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="save projection, witnesses and RDKit V3000 readbacks"
    )
    print(json.dumps(feedback(parser.parse_args().out), indent=2))
