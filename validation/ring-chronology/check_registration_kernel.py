"""Compare bridge factorization against signed orbits and perfect binary trees."""

import argparse
import sys
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path
from random import Random

from check_coordination_observation_fibres import LIGANDS, smiles
from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import fork_correlations as forks
from frame_orbit import action, mean, quotient
from odd_correlations import ring_smiles
from registration_kernel import compare


def partitions(n, row=()):
    if len(row) == n:
        yield row
    else:
        for i in range(max(row, default=-1) + 2):
            yield from partitions(n, row + (i,))


def records():
    """The 2,035 small inputs of check_frame_orbit.small, without its solver."""
    for kind, ligands in LIGANDS.items():
        for pattern in partitions(len(ligands)):
            yield smiles(kind, pattern)
    for p in permutations(range(1, 7)):
        tracks = [f"<-NCCN{i}" for i in p]
        yield (
            "[Co@OH1+3]<-1<-2<-3<-4<-5<-6.[Rh@OH1+3]"
            + "".join(f"({s})" for s in tracks[:-1])
            + tracks[-1]
        )
    for n in range(3, 10):
        for word in product("01", repeat=n):
            yield ring_smiles("".join(word))
    yield from (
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
        "[Pt@SP1+2](<-N[C@H](C)F)(<-N[C@@H](C)F)(<-[Cl-])<-[F-]",
        "[Pt@SP1+2](<-N[C@H](C)F)(<-[Cl-])(<-N[C@@H](C)F)<-[F-]",
        "C/C=C(/[C@H](F)Cl)[C@@H](F)Cl",
    )
    ligs = {"a": "<-N[C@H](C)F", "A": "<-N[C@@H](C)F", "b": "<-[Cl-]"}
    for p in sorted(set(permutations("aAbb"))):
        yield "[Pt@SP1+2]" + "".join("(" + ligs[i] + ")" for i in p[:-1]) + ligs[p[-1]]


def check_distances(result, expected):
    first = next((k for k, v in expected.items() if v), None)
    assert result["common_unsigned_shape"] and result["order_decided"]
    assert result["first_difference"] == first
    assert result["equivalent"] == (first is None)
    through = result["through"]
    assert result["squared_distances"] == {
        k: str(expected[k]) for k in range(1, through + 1)
    }


def check_mirrors():
    count = equivalent = 0
    for text in records():
        a = action(text)
        cosets = quotient(a)
        n = len(a.frames)
        expected = dict.fromkeys(range(1, n + 1), Fraction())
        # Reflection negates exactly the products containing an odd number
        # of mirror-sensitive sites. Sum their squared changes directly.
        for mask in range(1, 1 << n):
            if (mask & a.mirror).bit_count() % 2:
                expected[mask.bit_count()] += (2 * mean(mask, a, cosets)) ** 2
        result = compare(text)
        assert result["sites"] == n
        check_distances(result, expected)
        orbit = len(cosets) << len(a.fixed_basis)
        assert result["unsigned_maps"] % orbit == 0
        assert result["matching_maps"] * orbit == (
            result["unsigned_maps"] if result["equivalent"] else 0
        )
        count += 1
        equivalent += result["equivalent"]
    assert count == 2035
    print("Explicit mirror checks", count, "equivalent", equivalent)


def check_pairs():
    assert compare("C" * 1000)["equivalent"]
    assert compare(".".join(["[Na+]"] * 50))["matching_maps"] == factorial(50)
    assert compare("[Co]" + "(<-[F-])" * 12)["matching_maps"] == factorial(12)
    for x, y in (
        ("F[C@H](Cl)Br", "Cl[C@@H](F)Br"),
        ("[Co]->[Rh]", "[Rh]<-[Co]"),
        ("F/C=C/Cl", "Cl/C=C/F"),
    ):
        assert compare(x, y)["equivalent"]
    for x, y in (
        ("F[C@H](Cl)Br", "Cl[C@H](F)Br"),
        ("F/C=C/F", r"F/C=C\F"),
        ("C/C=N/O", r"C/C=N\O"),
        ("C/N=N/C", r"C/N=N\C"),
        (smiles("TB", range(5)), smiles("TB", range(5), 2)),
        (smiles("OH", range(6)), smiles("OH", range(6), 2)),
    ):
        check_distances(compare(x, y), {1: 4})
    for x, y in (
        ("[Co]->[Rh]", "[Co]<-[Rh]"),
        ("[2H][C@](F)(Cl)Br", "[H][C@](F)(Cl)Br"),
        ("CCCC", "CC(C)C"),
        ("F/C=C/F", "FC=CF"),
        (smiles("SP", range(4)), smiles("SP", range(4), 2)),
        (smiles("TB", range(5)), smiles("TB", range(5), 3)),
        (smiles("OH", range(6)), smiles("OH", range(6), 3)),
    ):
        out = compare(x, y)
        assert not out["common_unsigned_shape"] and not out["equivalent"]
        assert "squared_distances" not in out
    result = compare("F[C@H](Cl)Br.F[C@@H](Cl)Br", "F[C@H](Cl)Br.F[C@H](Cl)Br")
    assert result["unsigned_maps"] == 2
    check_distances(result, {1: 2, 2: 4})
    mixed = "C/C=C(/[C@H](F)Cl)[C@@H](F)Cl"
    for limit in (0, 1):
        out = compare(mixed, max_degree=limit)
        assert not out["equivalent"] and not out["order_decided"]
        assert out["first_difference"] is None and out["through"] == limit
    try:
        compare("C1CC1C1CC1C1CC1", budget=1)
    except ValueError as exc:
        assert "budget exceeded" in str(exc)
    else:
        raise AssertionError("map budget ignored")
    print("Pair, shape, degree and budget checks passed")


def check_forks():
    rng = Random(17037)
    count = 0
    for h in range(6):
        for i in range(12):
            x, y = ("".join(rng.choices("01", k=1 << h)) for _ in range(2))
            if i == 0:
                y = x
            elif i == 1:
                x = forks.parity_word(h)
                y = forks.mirror(x)
            model = forks.compare_trees(x, y)
            ring = bool(i % 2)
            result = compare(
                forks.smiles(x, ring),
                forks.smiles(y, ring),
                stated=True,
                max_degree=h + 1,
            )
            assert result["sites"] == model["configured_sites"]
            assert result["first_difference"] == model["first_difference"]
            check_distances(
                result, {k: Fraction(v) for k, v in model["squared_distances"].items()}
            )
            count += 1
    print("Perfect tree pair checks", count)


def check_controls(folder):
    for name, first, energy in (
        ("fork-10", 11, "4096"),
        ("fork-10-br", 11, "4096"),
        ("ring-24", 5, "1024"),
        ("yes", 7, "4"),
        ("no", 9, "4"),
    ):
        result = compare((folder / (name + ".smi")).read_text(encoding="ascii").strip())
        assert result["first_difference"] == first
        assert result["squared_distances"][first] == energy
        print(
            name, "sites", result["sites"], "first", first, "squared distance", energy
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("controls", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion)
    mode = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(True)
        check_pairs()
        check_forks()
        check_mirrors()
        check_controls(args.controls)
    finally:
        Chem.SetUseLegacyStereoPerception(mode)
