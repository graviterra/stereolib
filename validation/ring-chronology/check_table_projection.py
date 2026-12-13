"""Project a nonaffine 39-word relation on 32 indexed alkene sites."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import for_json
from check_dictionary_projection import projected
from table_ring_closure import compile_table


def example():
    return {"words": [format(z, "032b") for z in [*range(38), 2**32 - 1]]}


def run(out):
    table = example()
    result = compile_table(table)
    assert result["method"] == "cluster"
    assert result["exception_rows"] == [38]
    assert result["active_sites"] == list(range(26, 32))
    models = result["lifts"]
    assert set(models) == {
        w.translate(str.maketrans("01", "ZE")) for w in table["words"]
    }
    assert len(models) == 39 and all(
        len(set(site)) == 2 for site in zip(*models, strict=True)
    )
    data = projected(result["coefficients"], models, out)
    if out is not None:
        import rdkit

        data.update(rdkit=rdkit.__version__)
        for name, obj in (("table", table), ("compiled", for_json(result))):
            (out / f"{name}.json").write_text(
                json.dumps(obj, indent=2) + "\n", encoding="ascii"
            )
    return {
        **data,
        "words": len(models),
        "equations": result["equations"],
        "maximum_absolute_coefficient": max(
            abs(x) for row in result["coefficients"] for x in row
        ),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="save and read back all RDKit models")
    print(json.dumps(run(parser.parse_args().out), indent=2))
