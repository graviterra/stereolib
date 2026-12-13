"""Replay the nine small moving-site examples as compressed diamond routes."""

import argparse
import json
import sys
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import diamond_cover
import exact_cover
import moving_cover
from diamond_cycle import STEPS, orientation
from diamond_route import compile_route, uniform_length


def chirality():
    """Check all carbon-neighbour orders with the fourth direction left to H."""
    mol = Chem.MolFromSmiles("FC(Cl)Br")
    center = mol.GetAtomWithIdx(1)
    coords = Chem.Conformer(mol.GetNumAtoms())
    coords.Set3D(True)
    coords.SetAtomPosition(1, (0, 0, 0))
    mol.AddConformer(coords)
    seen = set()
    for order in permutations(STEPS[:3]):
        for atom, point in zip(center.GetNeighbors(), order, strict=True):
            mol.GetConformer().SetAtomPosition(atom.GetIdx(), point)
        Chem.AssignAtomChiralTagsFromStructure(mol, replaceExistingTags=True)
        det = orientation((0, 0, 0), [*order, STEPS[3]])
        tag = center.GetChiralTag()
        if det > 0:
            assert tag == Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        else:
            assert tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW
        seen.add(det)
    assert seen == {-16, 16}


def rejected(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError("accepted invalid input")


def controls(record, problem, result):
    adj, hands = diamond_cover.decode(record)
    length, marked = record["length"], record["marked"]
    edge, *rest = record["edges"]
    u, v, runs = edge
    assert u == 0
    # Numeric type confusion, altered interior runs, false endpoint and chart.
    for change in (
        {"word": "-" * len(adj)},
        {"ports": adj},
        {"format": "diamond-route-v1"},
        {"length": length + 2},
        {"length": length - 2},
        {"length": length + 1},
        {"length": float(length)},
        {"hubs": [[False, 0, 0, 0], *record["hubs"][1:]]},
        {"edges": [[False, v, runs], *rest]},
        {"edges": [[u, v, []], *rest]},
        {"edges": [[u, v, [*runs[:1], *runs[2:]]], *rest]},
        {"edges": [[u, v, [*runs[:-1], [3, 4, 2]]], *rest]},
        {"edges": [[u, v, [runs[0], *reversed(runs[1:-1]), runs[-1]]], *rest]},
        {"marked": [*marked, marked[-1]]},
        {"marked": marked[1:]},
        {"marked": [next(i for i, row in enumerate(adj) if len(row) == 2)]},
    ):
        rejected(diamond_cover.replay, record | change)

    # Recompile one true geometric inversion. The measured projection must
    # ignore an unassigned hand and detect a changed assigned hand.
    def inverted(i):
        word = [
            "-" if len(row) == 2 else str(hands.get(k, 0))
            for k, row in enumerate(adj)
        ]
        word[i] = str(1 - int(word[i]))
        route = compile_route(adj, "".join(word), length)
        assert route["edges"] != record["edges"]
        return record | {"edges": route["edges"]}

    unmarked = next(i for i, row in enumerate(adj) if len(row) == 3 and i not in hands)
    assert diamond_cover.replay(inverted(unmarked), problem) == result
    altered = inverted(marked[0])
    changed = hands | {marked[0]: 1 - hands[marked[0]]}
    assert diamond_cover.decode(altered) == (adj, changed)
    rejected(diamond_cover.replay, altered, problem)
    rejected(diamond_cover.replay, record, {"universe": [], "sets": []})


def run(examples, export):
    reports = {}
    names = ["empty", "late", "membership", "multiple", "no", "same-no", "same-yes", "sizes", "yes"]
    for name in names:
        problem = exact_cover.read_json(examples / f"{name}.json")
        proof = exact_cover.read_json(examples / f"{name}-proof.json")
        exact_cover.verify(problem, proof)
        independent = exact_cover.solve(problem)
        exact_cover.verify(problem, independent)
        original = moving_cover.solve(problem)
        result = diamond_cover.solve(problem, export=export / name)
        record = exact_cover.read_json(export / name / "record.json")
        assert result["count"] == proof["count"] == independent["count"]
        if result["count"]:
            exact_cover.verify(problem, {"cover": result["cover"]})
        assert result["squared_distance_at_threshold"] == 12 * proof["count"]
        assert result["hubs"] == original.pop("carbons")
        assert all(result[key] == value for key, value in original.items())
        n, m, length = result["hubs"], result["edges"], result["length"]
        assert length == uniform_length(n, m)
        assert result["carbons"] == n + (length - 1) * m
        assert result["hydrogens"] == 4 * n - 2 * m + 2 * (length - 1) * m
        assert result["cc_bonds"] == length * m
        assert diamond_cover.replay(record, problem) == result
        alone = diamond_cover.replay(record)
        assert "cover" not in alone and "count" not in alone
        assert all(result[key] == value for key, value in alone.items())
        if name == "empty":
            controls(record, problem, result)
            longer = diamond_cover.solve(problem, length=length + 2)
            assert longer["carbons"] == result["carbons"] + 2 * m
            assert longer["count"] == result["count"]
        reports[name] = result
    assert reports["yes"]["cover"] == [3, 4]
    assert reports["multiple"]["count"] == 3
    assert reports["no"]["minimum_odd"] == 5 and reports["no"]["count"] == 0
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("--export", type=Path, help="write records to a new directory")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    chirality()
    for problem in (
        {"universe": [], "sets": []},
        {"universe": [0], "sets": []},
        {"universe": [0], "sets": [[0], [0], [], []]},
    ):
        result = diamond_cover.solve(problem, copies=5)
        assert result["count"] == exact_cover.solve(problem)["count"]
        assert result["squared_distance_at_threshold"] == 20 * result["count"]
    if args.export:
        args.export.mkdir(parents=True)
        reports = run(args.examples, args.export)
    else:
        with TemporaryDirectory() as folder:
            reports = run(args.examples, Path(folder))
    print(json.dumps({"rdkit": rdBase.rdkitVersion, "examples": reports}, indent=2))


if __name__ == "__main__":
    main()
