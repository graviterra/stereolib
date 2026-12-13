"""Cross-check odd dependencies, indexed covers and coordination records."""

import argparse
import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import exact_cover
from coordination_code import encode
from coordination_cover import render, solve
from frame_orbit import action, analyze, bits
from stereo_frame_key import molecular_key


def independent_covers(data):
    choices = data["sets"]
    target = Counter(data["universe"])
    return [
        i
        for i in range(1 << len(choices))
        if Counter(x for j in bits(i) for x in choices[j]) == target
    ]


def random_tests():
    rng = Random(62606)
    for _ in range(500):
        universe = list(range(rng.randrange(6)))
        data = {
            "universe": universe,
            "sets": [
                [u for u in universe if rng.randrange(2)]
                for _ in range(rng.randrange(8))
            ],
        }
        _, answer = solve(data)
        covers = independent_covers(data)
        assert answer["count"] == len(covers)
        if covers:
            assert sum(1 << j for j in answer["cover"]) in covers
        else:
            assert answer["cover"] is None
    print("Random indexed instances compared with brute force", 500)


def shuffled(text, rng):
    m = Chem.MolFromSmiles(text)
    assert len(Chem.GetMolFrags(m)) == 1
    perm = list(range(m.GetNumAtoms()))
    rng.shuffle(perm)
    return Chem.MolToSmiles(Chem.RenumberAtoms(m, perm), canonical=False)


def examples(root):
    rng = Random(26061)
    deletions = 0
    proofs = sorted((root / "examples").glob("*-proof.json"))
    assert [p.name.removesuffix("-proof.json") for p in proofs] == [
        "empty",
        "late",
        "membership",
        "multiple",
        "no",
        "same-no",
        "same-yes",
        "sizes",
        "yes",
    ]
    for path in proofs:
        label = path.name.removesuffix("-proof.json")
        instance = exact_cover.read_cli_problem(path.with_name(label + ".json"))
        proof = json.loads(path.read_text())
        assert exact_cover.verify(instance, proof)
        net, result = solve(instance, label not in ("membership", "empty", "sizes"))
        assert result["count"] == proof["count"] == len(independent_covers(instance))
        if result["cover"] is not None:
            assert exact_cover.verify(instance, {"cover": result["cover"]})
        rows = net.rows
        full = (1 << len(rows)) - 1
        pair = []
        for filename, hand in [("record", 0), ("mirror", full)]:
            text = (
                (root / "chemistry" / label / (filename + ".smi")).read_text().strip()
            )
            assert text == render(rows, hand)
            key = molecular_key(text)
            assert key == molecular_key(shuffled(text, rng))
            pair.append(key)
            report = analyze(action(text))
            assert not report["site_permutations"]
            assert report["first_odd_moment"] == result["minimum_odd"]
            assert report["minimum_count"] == result["minimum_count"]
            assert report["affine"] and report["cosets"] == 1
            if not hand:
                saved = {**result, "molecular_readback": report}
                assert json.loads(
                    (root / "reports" / (label + ".json")).read_text()
                ) == json.loads(json.dumps(saved))
        assert (pair[0] == pair[1]) == (result["minimum_odd"] is None)
        null = []
        for mask in range(1, full + 1):
            if mask.bit_count() % 2:
                residue = 0
                for i in bits(mask):
                    residue ^= rows[i]
                if residue == 0:
                    null.append(mask)
        best = min(d.bit_count() for d in null)
        assert result["minimum_odd"] == best
        minima = [m for m in null if m.bit_count() == best]
        assert len(minima) == result["minimum_count"]
        for mask in minima:

            def match(keep, rows=rows, full=full):
                return molecular_key(render(rows, 0, keep)) == molecular_key(
                    render(rows, full, keep)
                )

            assert not match(mask)
            for j in bits(mask):
                assert match(mask ^ (1 << j))
                deletions += 1
        print(
            label,
            "sites",
            len(rows),
            "covers",
            proof["count"],
            "threshold",
            net.threshold,
            "first",
            best,
            "multiplicity",
            len(minima),
        )
    control, result = solve({"universe": [0, 1], "sets": [[0]]})
    assert result["minimum_odd"] is None
    text = render(control.rows)
    assert analyze(action(text))["mirror_matches"]
    assert molecular_key(text) == molecular_key(
        render(control.rows, (1 << len(control.rows)) - 1)
    )
    print(
        "Mirror matches after single deletions", deletions, "plus a full mirror control"
    )


def cycles(folder, write):
    for n in (30, 31):
        route = folder / f"cycle-{n}"
        if write:
            route.mkdir(parents=True, exist_ok=True)
        rows = [(1 << i) | (1 << ((i + 1) % n)) for i in range(n)]
        texts = []
        for name, hand in (("record", 0), ("mirror", (1 << n) - 1)):
            path = route / (name + ".smi")
            text = render(rows, hand)
            if write:
                path.write_text(text + "\n", encoding="ascii")
            assert path.read_text() == text + "\n"
            texts.append(text)
        same = molecular_key(texts[0]) == molecular_key(texts[1])
        report = analyze(action(texts[0]))
        assert report["mirror_matches"] == same == (n % 2 == 0)
        assert report["orientations"] == 1 << (n - 1)
        assert report["first_odd_moment"] == (None if same else n)
        assert report["minimum_count"] == int(not same)
        print(
            "Coordination cycle",
            n,
            "registrations",
            report["orientations"],
            "first",
            report["first_odd_moment"],
        )


def codes(folder, write):
    rng = Random(249)
    for width, masks in [
        (1, []),
        (2, []),
        (3, [7]),
        (3, [7, 3, 3, 0]),
        (4, [3, 12]),
        (5, [31, 15]),
        (6, [63, 52, 13]),
    ]:
        for mode in ["hands", "order", "arms"]:
            if mode == "arms" and masks != [7]:
                continue
            forward = {}
            inverse = {}
            sizes = Counter()
            records = []
            for choice in product("012-" if mode == "arms" else "01", repeat=width):
                word = "".join(choice)
                s = encode(word, masks, mode)
                key = molecular_key(s)
                assert key == molecular_key(shuffled(s, rng))
                if mode == "arms":
                    syndrome = tuple(c == "-" for c in word)
                else:
                    value = int(word[::-1], 2)
                    syndrome = tuple((value & check).bit_count() % 2 for check in masks)
                assert forward.setdefault(syndrome, key) == key
                assert inverse.setdefault(key, syndrome) == syndrome
                sizes[key] += 1
                if masks == [7]:
                    records.append(word + "\t" + s + "\n")
            if masks == [7]:
                if write:
                    folder.mkdir(parents=True, exist_ok=True)
                path = folder / (mode + ".tsv")
                if write:
                    path.write_text("".join(records), encoding="ascii")
                assert path.read_text() == "".join(records)
                assert sorted(sizes.values()) == (
                    [1, 3, 3, 3, 9, 9, 9, 27] if mode == "arms" else [4, 4]
                )
            print(
                mode, width, masks, "words", sum(sizes.values()), "classes", len(sizes)
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if not __debug__:
        p.error("enable assertions")
    print("RDKit", rdBase.rdkitVersion)
    random_tests()
    examples(args.root)
    cycles(args.root / "chemistry", args.write)
    codes(args.root / "chemistry" / "triene-code", args.write)
