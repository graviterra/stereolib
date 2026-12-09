"""At least 49 E and 49 Z configurations of one isotope-labelled C64H124 graph.

This is a polygonal embedding bound, without bond-angle, length, thickness,
energy or molecular-stability constraints. Only the two Whitehead signatures
added to the explicitly constructed family come from the optimized Whitehead
fixture and its reflection. Not a claim of experimentally isolable molecules.

A pair of monotone polygonal braid strands is closed on the two sides. In 26
steps the strands wind k times, -12 <= k <= 12. A local change in the right
closure exchanges the alkene matching while preserving the ring link. The
labelled neighbour at either hub determines its ring's orientation. We verify
that each E and each Z occurs with the same 49 distinct values of the oriented
Jones polynomial (A = 2, q = A^-4). Distinct values certify inequivalence.
"""

import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_polynomial import bracket
from alkene_ring_linking import crossing_sum, edges, embedded, rings, same_side
from check_alkene_link_types import VIEWS
from check_alkene_ring_linking import mirror
from check_link_type_cip_collisions import KEYS, loaded, signature
from ring_link_diagram import exact_diagram

# First half of a 26-gon, in cyclic order. All geometric tests use the integers
# themselves, so no assumption of trigonometric exactness is required.
H = 10000
HALF = (
    (10000, 0),
    (9709, 2393),
    (8855, 4647),
    (7485, 6631),
    (5681, 8230),
    (3546, 9350),
    (1205, 9927),
    (-1205, 9927),
    (-3546, 9350),
    (-5681, 8230),
    (-7485, 6631),
    (-8855, 4647),
    (-9709, 2393),
)
GRID = HALF + tuple((-x, -y) for x, y in HALF)
CYCLES = (tuple(range(32)), tuple(range(32, 64)))
VALUE = Fraction(2)


def strand(k, side, swapped):
    def outside(x, z):
        return (side * x * H, 0, z * H)

    braid = []
    for i in range(27):
        x, y = GRID[(1 + k * i) % 26]
        braid.append((side * x, side * y, i * H))
    return [
        outside(1, -3),
        outside(2, -4 if swapped else -2),
        *braid,
        outside(3, 27),
        (side * 3 * H, H, -5 * H),
        outside(2, -2 if swapped else -4),
    ]


def diagram_check(xyz, k, swapped):
    """Check a standard two-braid closure, modulo one explicit removable curl."""
    left, right = exact_diagram(xyz, CYCLES, (1, 10000, 1))
    if swapped:
        # The two consecutive appearances bound a crossing-free monogon. Its
        # removal is Reidemeister I and preserves the writhe-corrected bracket.
        for i in range(len(right)):
            row = right[i:] + right[:i]
            if row[0][0] == row[1][0]:
                assert row[0][1] != row[1][1] and row[0][2] == row[1][2]
                right = row[2:]
                break
        else:
            raise AssertionError("missing removable curl")
    assert len(left) == len(right) == 2 * abs(k)
    if k:
        expected = 1 if k > 0 else -1
        assert len({e[0] for e in left}) == len(left)
        index = next(i for i, e in enumerate(right) if e[0] == left[0][0])
        right = right[index:] + right[:index]
        for i, (a, b) in enumerate(zip(left, right, strict=True)):
            assert a[0] == b[0] and a[1] != b[1] and a[2] == b[2] == expected
            assert a[1] != left[i - 1][1]
    return left, right


def two_braid_bracket(k):
    """Trace of the explicit two-strand Kauffman skein recurrence at A=2.

    Let e be the cup-cap connection and I two parallel arcs. Stacking gives
    e²=d e, d=-A²-A⁻². A positive crossing is A I + A⁻¹ e. After closure I
    has bracket d and e has bracket 1. Negative crossings exchange A and A⁻¹.
    Straight braid crossings are all mixed, so no self-writhe remains.
    """
    a = VALUE if k >= 0 else 1 / VALUE
    d = -(a * a + a**-2)
    u, v = Fraction(1), Fraction(0)
    for _ in range(2 * abs(k)):
        u, v = u * a, u / a + v * (a + d / a)
    return u * d + v


def evaluate(poly):
    return sum(c * VALUE**power for power, c in dict(poly).items())


def whitehead():
    source = loaded("whitehead-32", False)
    name, view, _ = VIEWS["whitehead-32"]
    signatures = {"E": set(), "Z": set()}
    ids = {}
    for ref in (False, True):
        m = mirror(source) if ref else source
        l, r = rings(m)
        for j in (1, -1):
            tracer = Chem.Mol(m)
            for i in (l[1], r[j]):
                tracer.GetAtomWithIdx(i).SetIsotope(13)
            ez, (lk, _), poly, identifiers = signature(
                tracer, (-view[0], *view[1:]) if ref else view, name, ref
            )
            assert lk == 0
            signatures[ez].add(evaluate(poly))
            assert ids.setdefault(ez, identifiers) == identifiers
    assert signatures["E"] == signatures["Z"] and len(signatures["E"]) == 2
    return signatures, ids


def main():
    extra, identifiers = whitehead()
    source = loaded("free-32", False)
    source_cycles = rings(source)
    seen = {"E": set(), "Z": set()}
    for k, swapped in product(range(-12, 13), (False, True)):
        xyz = strand(k, 1, False) + strand(k, -1, swapped)
        l, r = CYCLES
        embedded(xyz, [*edges(l), *edges(r), (l[0], r[0])])
        assert same_side(xyz, l, r) == (not swapped)
        if k == 0:
            # Even when the projection is disconnected, the plane x = 0
            # separates the actual cycles. Each has at most one self crossing.
            assert min(v[0] for v in xyz[:32]) > 0 > max(v[0] for v in xyz[32:])
        twice = crossing_sum(xyz[:32], xyz[32:], (1, 2))
        assert twice == 2 * k
        words = diagram_check(xyz, k, swapped)
        unoriented = two_braid_bracket(k)
        if abs(k) <= 3:
            # Independent generic state sum across both crossing conventions.
            assert evaluate(bracket(words)) == unoriented
        for right_label in (1, -1):
            priority_link = k * right_label
            label = "Z" if (right_label == 1) != swapped else "E"
            # Signed mixed writhe of a 2-component diagram equals 2*L.
            # Multiplying by (-A³)^(-2L) restores total-writhe normalization.
            value = unoriented * VALUE ** (-6 * priority_link)
            seen[label].add(value)
            m = Chem.Mol(source)
            conf = m.GetConformer()
            for cycle, coords, j in zip(
                source_cycles, (xyz[:32], xyz[32:]), (1, right_label), strict=True
            ):
                m.GetAtomWithIdx(cycle[j]).SetIsotope(13)
                for i, pt in zip(cycle, coords, strict=True):
                    conf.SetAtomPosition(i, tuple(v / H for v in pt))
            Chem.RemoveStereochemistry(m)
            Chem.AssignStereochemistryFrom3D(m)
            rdCIPLabeler.AssignCIPLabels(m)
            b = m.GetBondBetweenAtoms(source_cycles[0][0], source_cycles[1][0])
            assert b.GetProp("_CIPCode") == label
            ids = Chem.MolToSmiles(m), Chem.MolToInchi(m)
            assert (
                ids == identifiers[label]
                and Chem.InchiToInchiKey(ids[1]) == KEYS[label]
            )
    assert seen["E"] == seen["Z"] and len(seen["E"]) == 47
    for label in ("E", "Z"):
        assert not seen[label].intersection(extra[label])
        assert len(seen[label] | extra[label]) == 49
    print(
        "50 embedded integer-coordinate drawings; 100 labelled cases; all CIP and identifier checks passed."
    )
    print(
        "47 braid Jones values plus 2 Whitehead values, independently realized in E and Z."
    )
    print(
        "One labelled C64H124 graph, at least 98 polygonal configurations. No energy or thickness bound imposed."
    )


if __name__ == "__main__":
    main()
