"""Check one 32-site closure with a provably minimum frequency set."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_dictionary_projection import projected
from contact_codes import bits, transpose
from dictionary_ring_closure import NoCertificate
from dictionary_ring_closure import compile_table as dictionary
from sparse_ring_closure import compile_table as prior
from walsh_ring_closure import compile_table, witness


def example():
    a = [0, 1, 2, 4, 8, 16]
    b = [256, 257, 320, 322, 384, 288]
    labels = sorted({x ^ y for x in a for y in b})
    assert len(labels) == 32 and all(x >> 8 == 1 for x in labels)
    return labels, {
        "offset": "0" * 32,
        "generators": [bits(r, 32) for r in transpose(labels, 9)],
        "frequencies": sorted(a + b),
    }


def run(out):
    labels, table = example()
    bare = {key: table[key] for key in ["offset", "generators"]}
    old = prior(bare)
    assert old["forced_Z"] == 46
    try:
        dictionary(bare)
    except NoCertificate:
        pass
    else:
        raise AssertionError("previous search now succeeded")
    result = compile_table(table)
    assert result["matched"] == 2 and result["forced_Z"] == 0
    assert len(result["frequencies"]) == 12 and 11**2 // 4 < 32
    models = {}
    for u in range(512):
        word = "".join("ZE"[(u & x).bit_count() % 2] for x in labels)
        models[word] = witness(result, u)
    assert len(models) == 512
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
        "frequencies": len(result["frequencies"]),
        "matched": result["matched"],
        "old_extra_Z": old["forced_Z"],
        "extra_Z": result["forced_Z"],
        "maximum_absolute_coefficient": max(
            abs(x) for row in result["coefficients"] for x in row
        ),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write and re-read all coordinates with RDKit"
    )
    print(json.dumps(run(parser.parse_args().out), indent=2))
