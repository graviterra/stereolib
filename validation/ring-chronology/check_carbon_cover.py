"""Independent checks for the uncoloured carbon construction and cover counts."""

import argparse
import json
import sys
from itertools import product
from pathlib import Path
from random import Random

import igraph
from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import carbon_cover as cc
import exact_cover
from frame_orbit import action, analyze, basis_of, reduce_mask
from parity_trellis import minimum_xor
from stereo_frame_key import molecular_key


def matrices():
    """Check full unmarked skeleton group sizes and all terminal actions."""
    text = cc.render((0,))
    for bad in (text + "\nC", "[65536CH]" + text[1:], "[C@SP1H]" + text[1:]):
        try:
            cc.read(bad)
        except ValueError:
            continue
        raise AssertionError("accepted a malformed carbon record")
    count = 0
    for size in range(1, 4):
        for rows in product(range(8), repeat=size):
            text = cc.render(rows)
            atoms, sites, basis = cc.read(text)
            assert sites == size
            assert basis == basis_of(cc.columns(rows))
            m = Chem.MolFromSmiles(text, sanitize=False)
            g = igraph.Graph(
                n=atoms,
                edges=[(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in m.GetBonds()],
            )
            assert not g.articulation_points()
            # Zero rows consume two different occurrences of input zero.
            active = set().union(*cc._occurrences(rows))
            assert g.count_automorphisms() == 1 << len(active)
            count += 1
    print("Matrices checked", count)
    assert count == 584
    for rows in ((3,), (0,), (1, 1), (5, 6, 3), (0, 7, 2)):
        basis = basis_of(cc.columns(rows))
        origin = molecular_key(cc.render(rows), stated_tetrahedra=True)
        for mask in range(1 << len(rows)):
            m = cc.render(rows, mask)
            same = molecular_key(m, stated_tetrahedra=True) == origin
            assert same == (reduce_mask(mask, basis) == 0)
    print("All tag patterns on five controls matched the column spaces")


def brute(instance):
    covers = []
    for subset in range(1 << len(instance["sets"])):
        occurrences = [
            item
            for i, row in enumerate(instance["sets"])
            if subset >> i & 1
            for item in row
        ]
        if sorted(occurrences) == instance["universe"]:
            covers.append(subset)
    return covers


def algebra():
    rng = Random(7304)
    for test in range(2000):
        n = rng.randrange(9)
        a = {
            "universe": list(range(n)),
            "sets": [
                [i for i in range(n) if rng.getrandbits(1)]
                for _ in range(rng.randrange(10))
            ],
        }
        covers = brute(a)
        model = cc.encode(a)
        answer = minimum_xor([2 * x + 1 for x in model.rows], 1)
        if answer:
            assert answer.cost >= model.threshold
        count = answer.count if answer and answer.cost == model.threshold else 0
        assert count == len(covers)
        if test < 50:
            assert cc.solve(a)["count"] == len(covers)
    print("Seeded enumerations 2000 including 50 graph comparisons")


def ladder(n):
    edges = []
    for i in range(n):
        edges.append([2 * i, 2 * i + 1])
        if i + 1 < n:
            edges.extend([[2 * i, 2 * i + 2], [2 * i + 1, 2 * i + 3]])
    return {"universe": list(range(2 * n)), "sets": edges}


def packet(folder, write):
    for name in (
        "empty",
        "membership",
        "sizes",
        "yes",
        "late",
        "multiple",
        "no",
        "same-yes",
        "same-no",
        "ladder101",
    ):
        data = folder / "examples" / (name + ".json")
        proof = data.with_name(name + "-proof.json")
        if name == "ladder101" and write:
            data.write_text(json.dumps(ladder(101)) + "\n", encoding="ascii")
            proof.write_text(
                json.dumps(exact_cover.solve(ladder(101)), indent=2) + "\n",
                encoding="ascii",
            )
        a = exact_cover.read_json(data)
        certified = exact_cover.read_json(proof)
        assert exact_cover.verify(a, certified)
        large = name == "ladder101"
        for paired in (False,) if large else (False, True):
            key = name + ("-paired" if paired else "")
            target = folder / "chemistry" / "carbon" / key
            res = cc.solve(
                a,
                paired=paired,
                export=target if write and not target.exists() else None,
            )
            assert certified["count"] == res["count"]
            if res["cover"] is not None:
                assert exact_cover.verify(a, {"cover": res["cover"]})
            raw = cc.encode(a).rows
            rows = tuple(r for r in raw for _ in range(res["copies"]))
            for f, hands in (("record", 0), ("mirror", (1 << len(rows)) - 1)):
                text = (target / (f + ".smi")).read_text(encoding="ascii").strip()
                assert cc.render(rows, hands) == text
                if f == "record":
                    record = text
            if large:
                x, y = 1, 1
                for _ in range(101):
                    x, y = y, x + y
                assert a == ladder(101) and x == res["count"] == 927372692193078999176
                assert res["minimum_odd"] == 101 and res["rank"] == 200
                assert "%(" in record
                assert len(certified["states"]) == 201
            else:
                # This second reader gets no spine decoder or colour hints.
                graph = analyze(action(record, stated_tetrahedra=True))
                assert not graph["site_permutations"]
                assert (
                    graph["sites"],
                    graph["fixed_site_rank"],
                    graph["first_odd_moment"],
                    graph["minimum_count"],
                ) == (
                    res["sites"],
                    res["rank"],
                    res["minimum_odd"],
                    res["minimum_count"],
                )
                assert (
                    molecular_key(record, stated_tetrahedra=True)
                    == molecular_key(text, stated_tetrahedra=True)
                ) == graph["mirror_matches"]
                if paired:
                    assert not any(
                        reduce_mask(1 << i, basis_of(cc.columns(rows))) == 0
                        for i in range(len(rows))
                    )
            report = folder / "reports" / ("carbon-" + key + ".json")
            if write:
                report.write_text(json.dumps(res, indent=2) + "\n", encoding="ascii")
            assert json.loads(report.read_text()) == res
            print(
                key,
                *(
                    res[k]
                    for k in (
                        "carbons",
                        "sites",
                        "rank",
                        "threshold",
                        "minimum_odd",
                        "minimum_count",
                        "count",
                    )
                ),
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion, "igraph", igraph.__version__)
    matrices()
    algebra()
    packet(args.folder, args.write)
