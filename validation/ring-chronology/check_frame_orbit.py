"""Independent mirror and odd-moment checks on localized configurations."""

import argparse
import itertools
import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from random import Random

from check_coordination_observation_fibres import LIGANDS, smiles
from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from frame_orbit import _explicit, _fast_probe, action, analyze, mean, quotient
from odd_correlations import compare, example_seven, ring_smiles
from signed_ring import canonical, complement, read_word, write_word
from stereo_frame_key import molecular_key


def mirror_one(s):
    """For permutation-1 controls only. OH2 and TB2 invert their respective 1."""
    return re.sub(
        r"@@|@OH1|@TB1|@SP1|@",
        lambda m: {
            "@@": "@",
            "@": "@@",
            "@OH1": "@OH2",
            "@TB1": "@TB2",
            "@SP1": "@SP1",
        }[m[0]],
        s,
    )


def partitions(n, p=()):
    if len(p) == n:
        yield p
    else:
        for i in range(max(p, default=-1) + 2):
            yield from partitions(n, p + (i,))


def small():
    counts = Counter()

    def test(s, label):
        equivalent = molecular_key(s) == molecular_key(mirror_one(s))
        a = action(s)
        res = analyze(a)
        assert res["mirror_matches"] == equivalent
        counts[label, equivalent] += 1
        cosets = quotient(a)
        assert len(_explicit(a, cosets)) == res["orientations"]
        if not equivalent:
            k, witness, energy = _fast_probe(a, cosets)
            assert (k, mean(witness, a, cosets) > 0) == (res["first_odd_moment"], True)
            probes = [
                d
                for d in range(1 << len(a.frames))
                if d.bit_count() == k and (d & a.mirror).bit_count() % 2
            ]
            values = [mean(d, a, cosets) for d in probes]
            assert sum(bool(v) for v in values) == res["minimum_count"]
            assert sum(v * v for v in values) == energy
        return res

    for kind, ligands in LIGANDS.items():
        for pattern in partitions(len(ligands)):
            test(smiles(kind, pattern), kind)
    for p in permutations(range(6)):
        tracks = [f"<-NCCN{i + 1}" for i in p]
        s = (
            "[Co@OH1+3]<-1<-2<-3<-4<-5<-6.[Rh@OH1+3]"
            + "".join(f"({s})" for s in tracks[:-1])
            + tracks[-1]
        )
        test(s, "six bridges")
    for n in range(3, 10):
        for word in map("".join, product("01", repeat=n)):
            result = test(ring_smiles(word), "ring")
            direct = compare(word, word[::-1])
            assert result["first_odd_moment"] == direct["first_difference"]
    for s in (
        "C[S@](=O)CC",
        "C/C=N/O",
        "C/N=N/C",
        "F/C=C/F",
        "C/C=C/C=C/F",
        r"C1=C(/CCCCCCC/C2=C/CCCCCC2)CCCCCC/1",
        "C[C@H](F)/C=C/[C@@H](F)C",
        "C[C@H](F)/C=C/[C@H](F)C",
        "[2H][C@](F)(Cl)Br",
        "[Na+].[Cl-]",
        "C[S@](=O)CC.C[S@@](=O)CC",
        "F[C@H](Cl)Br.F[C@@H](Cl)Br",
        "C[C@H](F)/C=N/O",
        "C[C@H](F)/N=N/[C@H](F)C",
    ):
        test(s, "other")
    for p in sorted(set(permutations("aAbb"))):
        ligs = {"a": "<-N[C@H](C)F", "A": "<-N[C@@H](C)F", "b": "<-[Cl-]"}
        test(
            "[Pt@SP1+2]" + "".join("(" + ligs[i] + ")" for i in p[:-1]) + ligs[p[-1]],
            "SP/TH",
        )
    for s in (
        "[Pt@SP1+2](<-N[C@H](C)F)(<-N[C@@H](C)F)(<-[Cl-])<-[F-]",
        "[Pt@SP1+2](<-N[C@H](C)F)(<-[Cl-])(<-N[C@@H](C)F)<-[F-]",
    ):
        test(s, "SP/TH")
    mixed = test("C/C=C(/[C@H](F)Cl)[C@@H](F)Cl", "TH/DB")
    assert mixed["first_odd_moment"] == 2
    print("Molecular mirror comparisons", sum(counts.values()), sorted(counts.items()))
    assert sum(counts.values()) == 2035
    mixture = [f"F[C@H](Cl)[{i}Br]" for i in range(70, 92)]
    mixture.extend(f"F[C@@H](Cl)[{i}Br]" for i in range(70, 81))
    result = analyze(action(".".join(mixture)))
    assert result["affine"] and result["minimum_sum_of_squares"] == "11"
    assert result["minimum_count"] == 11


def large(folder, write):
    rng = Random(17037)
    for word, expected in (("000000010000010101000101", 5), (example_seven(), 7)):
        n = len(word)
        route = folder / f"ring-{n}"
        if write:
            route.mkdir(parents=True, exist_ok=True)
        for name, pattern in (
            ("record", word),
            ("mirror", word.translate(str.maketrans("01", "10"))),
        ):
            path = route / f"{name}.smi"
            text = ring_smiles(pattern)
            if write:
                path.write_text(text + "\n", encoding="ascii")
            assert path.read_text() == text + "\n"
            m = Chem.MolFromSmiles(text)
            assert m.GetNumAtoms() == 2 * n
            order = list(range(2 * n))
            rng.shuffle(order)
            copy = Chem.RenumberAtoms(m, order)
            shuffled = Chem.MolToSmiles(copy, canonical=False)
            matched = molecular_key(text) == molecular_key(shuffled)
            if not matched:
                assert molecular_key(shuffled) == molecular_key(
                    ring_smiles(complement(pattern))
                )
            print(n, name, "legacy shuffle", "same" if matched else "mirror")
            # RenumberAtoms invalidates perception. Otherwise the writer can
            # regenerate the very relative table removed in this control.
            Chem.AssignStereochemistry(copy, cleanIt=True, force=True)
            for atom in copy.GetAtoms():
                atom.ClearProp("_ringStereoAtoms")
            restored = Chem.MolToSmiles(copy, canonical=False)
            assert (
                molecular_key(text)
                == molecular_key(restored)
                == molecular_key(write_word(pattern))
            )
            assert canonical(read_word(restored)) == canonical(pattern)
        s = (route / "record.smi").read_text().strip()
        assert molecular_key(s) != molecular_key(
            (route / "mirror.smi").read_text().strip()
        )
        a = action(s)
        out = analyze(a)
        assert out["orientations"] == 2 * n and out["first_odd_moment"] == expected
        assert not out["constant_odd_product_exists"]
        k, _witness, total = _fast_probe(a, quotient(a))
        raw = compare(word, word[::-1])
        assert k == expected and 4 * total == Fraction(
            raw["squared_distances"][expected]
        )
        if n == 24:
            assert out["minimum_count"] == 2304
            labels = _explicit(a, quotient(a))
            for size in (1, 3, 5):
                h = Counter(
                    sum((-1) ** ((row & mask).bit_count()) for row in labels)
                    for subset in itertools.combinations(range(n), size)
                    for mask in (sum(1 << i for i in subset),)
                )
                if size < 5:
                    assert set(h) == {0}
                else:
                    assert h[0] == 40200 and set(h) == {-16, 0, 16}
        print(
            "CHF",
            n,
            "orientation count",
            out["orientations"],
            "affine rank",
            out["affine_rank"],
            "first",
            k,
            "sum of squares",
            total,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chemistry", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion)
    mode = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(True)
        small()
        large(args.chemistry, args.write)
    finally:
        Chem.SetUseLegacyStereoPerception(mode)
