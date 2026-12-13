"""Replay both eight-site projections with one parity rule on all sites."""

import argparse
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))

from check_hamming_projection import ONE, ZERO, Projection, iv
from check_shadow_closure import project, saturated_basis
from contact_codes import basis, span
from parity_ring_closure import compile_table, witness


class Eight(Projection):
    def cosine(self):
        x = ZERO
        for _ in range(2):
            x = ((ONE + x) * iv("0.5")).sqrt()
        return x


def solve(mode):
    if mode not in ("exact", "full"):
        raise ValueError("unknown mode")
    data = {"lengths": [8], "parity": "0", "release": ["1"] if mode == "full" else []}
    result = compile_table(data)
    coeffs = result["coefficients"]
    arms = [x for pair in coeffs for x in pair]
    all_lifts = defaultdict(list)
    kept = []
    for signs in product((-1, 1), repeat=16):
        if sum(a * b for a, b in zip(signs, arms, strict=True)):
            continue
        if signs[0] < 0:
            continue
        pairs = list(zip(signs[::2], signs[1::2], strict=True))
        word = "".join("ZE"[a != b] for a, b in pairs)
        all_lifts[word].append(pairs)
        kept.append(signs)
    assert set(all_lifts) == {
        "".join(w) for w in product("ZE", repeat=8) if w.count("E") % 2 == 0
    }
    assert all(witness(result, w) in lifts for w, lifts in all_lifts.items())
    sat = saturated_basis(kept)
    image = basis(project(x, 8) for x in sat)
    assert set(span(image)) == {
        x for x in range(256) if mode == "full" or x.bit_count() % 2 == 0
    }
    assert len(sat) == (14 if mode == "full" else 8)
    assert len(kept) == (161 if mode == "full" else 128)
    assert result["projected_saturation_rank"] == len(image)
    point = None
    if mode == "full":
        point = [a for v in (3, 0, 1, 0, 0, 0, 0, 1) for a in (v, 0)]
        assert len(saturated_basis([*kept, point])) == len(sat)
        assert sum(a * b for a, b in zip(point, arms, strict=True)) == 0
        assert sum(point) % 2
    return data, result, dict(all_lifts), point, len(sat)


def run(mode, out=None):
    data, result, models, point, rank = solve(mode)
    # The geometry verifier takes one map entry per word. Separate passes
    # retain additional lifts of the same words without altering their labels.
    histogram = Counter(map(len, models.values()))
    layers = []
    projection = Eight(8, 10**12, 10**32, Fraction(1, 10**37), 10**5)
    for i in range(max(histogram)):
        lifts = {w: ls[i] for w, ls in models.items() if len(ls) > i}
        dest = out / f"layer-{i + 1}" if out is not None else None
        layers.append(projection.verify(result["coefficients"], lifts, dest))
    report = {
        "mode": mode,
        "words": len(models),
        "lifts_up_to_reversal": sum(map(len, models.values())),
        "multiplicity_histogram": dict(sorted(histogram.items())),
        "sign_rank": rank,
        "projected_saturation_rank": result["projected_saturation_rank"],
        "integer_point": point,
        "coordinate_readbacks": sum(layer["coordinate_readbacks"] for layer in layers),
        "layers": layers,
    }
    if out is not None:
        import rdkit

        report["rdkit"] = rdkit.__version__
        for name, content in (("table", data), ("compiled", result), ("lifts", models)):
            (out / f"{name}.json").write_text(
                json.dumps(content, indent=2) + "\n", encoding="ascii"
            )
    return report


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=["exact", "full"], required=True)
    parser.add_argument(
        "--out", type=Path, help="export and read back every lift up to reversal"
    )
    args = parser.parse_args()
    print(json.dumps(run(args.mode, args.out), indent=2))
