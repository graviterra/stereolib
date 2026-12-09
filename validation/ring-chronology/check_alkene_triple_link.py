"""Replay triple-link distinctions, the path between them and the carbon-13 CIP tests."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm
from pathlib import Path
import random
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import dot, sub
from borromean_carbon_rings import (
    chemical_frames,
    chemical_triple,
    classify,
    ether_graph_triple,
    polygons,
    simplify,
)
from brunnian_braid import diagram_mu123
from check_alkene_ring_linking import mirror, quantum
from check_whitehead_cleavage_embedding import cycle_edges, verify
from ring_link_diagram import conway, exact_diagram

DATA = ROOT / "docs/papers/data/alkene-triple-link"
CASES = {
    "negative-24": -1,
    "positive-24": 1,
    "unlink-24": 0,
    "unlink-refined-24": 0,
    "unlink-refined-alt-24": 0,
    "negative-20": -1,
    "unlink-20": 0,
    "separate-molecules-16": None,
    "ketones-24": None,
    "ketones-20": None,
    "diether-positive-24": 1,
    "diether-negative-24": -1,
    "diether-unlink-24": 0,
}
# Noncovalent intercomponent C...O contacts. Geometry-derived connectivity
# remains required, independently of this pin on the quantum output.
CONTACTS = {
    "ketones-20": (27, 172, 0.112535648277011, 2.0931784358506222),
    "ketones-24": (32, 208, 0.151713902112594, 2.0145997495674415),
}
NONPOSITIVE = {"unlink-24": (((7, -6.67),), 0)}
KEYS = {
    "EE": "DRWJRHUIZRDFEN-HRZQGWFMSA-N",
    "ZZ": "DRWJRHUIZRDFEN-MUQKHUJHSA-N",
    "EZ": "DRWJRHUIZRDFEN-ORZDJVNSSA-N",
}


def exact_carbon(path, form):
    if form == "xyz":
        lines = path.with_suffix(".xyz").read_text().splitlines()[2:]
        return [
            tuple(map(Fraction, line.split()[1:]))
            for line in lines
            if line.split()[0] == "C"
        ]
    lines = path.with_suffix(".sdf").read_text().splitlines()
    return [
        tuple(Fraction(s) for s in (line[:10], line[10:20], line[20:30]))
        for line in lines[4 : 4 + int(lines[3][:3])]
        if line[31:34].strip() == "C"
    ]


def matching_roots(start, end, ids):
    """Isolate every sign change of a projected carrier dot product, by exact Bernstein bounds."""
    a, b, u, v = ids

    def vectors(frame):
        axis = sub(frame[b], frame[a])
        return sub(frame[u], frame[a]), sub(frame[v], frame[b]), axis, axis

    left, right = vectors(start), vectors(end)
    coeff = [0] * 5
    for choice in product(range(2), repeat=4):
        U, V, S, T = [(right if flag else left)[i] for i, flag in enumerate(choice)]
        coeff[sum(choice)] += dot(U, V) * dot(S, T) - dot(U, S) * dot(V, T)
    roots = []

    def isolate(c, l, r):
        if min(c) > 0 or max(c) < 0:
            return
        if r - l <= Fraction(1, 8192):
            diff = [y - x for x, y in zip(c, c[1:])]
            assert c[0] * c[-1] < 0 and (min(diff) > 0 or max(diff) < 0)
            roots.append((l, r))
            return
        levels = [c]
        while len(levels[-1]) > 1:
            levels.append([(x + y) / 2 for x, y in zip(levels[-1], levels[-1][1:])])
        mid = (l + r) / 2
        isolate([v[0] for v in levels], l, mid)
        isolate([v[-1] for v in reversed(levels)], mid, r)

    isolate(
        [Fraction(z, comb(4, i)) for i, z in enumerate(coeff)], Fraction(0), Fraction(1)
    )
    return roots


def check_path(first, second, changing, form):
    paths = [DATA / name for name in (first, second)]
    exact = [exact_carbon(p, form) for p in paths]
    den = lcm(*(q.denominator for row in exact for pt in row for q in pt))
    frames = [[tuple(int(q * den) for q in pt) for pt in row] for row in exact]
    mols = [
        Chem.SDMolSupplier(str(p.with_suffix(".sdf")), removeHs=False)[0] for p in paths
    ]
    shapes = [polygons(m) for m in mols]
    _, rings, bridges = shapes[0]
    edges = cycle_edges(rings)
    assert edges == cycle_edges(shapes[1][1])
    if changing:
        assert set(bridges) == set(shapes[1][2])
        edges.update(bridges)
        roots = []
        for a, b in bridges:

            def arms(h):
                return [
                    v.GetIdx()
                    for v in mols[0].GetAtomWithIdx(h).GetNeighbors()
                    if v.GetIdx() not in (a, b)
                ]

            roots.append(
                [
                    matching_roots(*frames, (a, b, u, v))
                    for u, v in product(arms(a), arms(b))
                ]
            )
        assert [list(map(len, r)) for r in roots] == [[1] * 4, [0] * 4]
        assert all(
            Fraction(46, 100) < l < r < Fraction(52, 100)
            for entry in roots[0]
            for l, r in entry
        )
    else:
        carbonyls = {
            a.GetNeighbors()[0].GetIdx()
            for a in mols[1].GetAtoms()
            if a.GetAtomicNum() == 8
        }
        assert not shapes[1][2] and carbonyls == {q for pair in bridges for q in pair}
    assert verify(*frames, edges) == len(edges) * (len(edges) - 1) // 2
    return len(edges) * (len(edges) - 1) // 2


def local_codes(m):
    mol = Chem.RemoveHs(m)
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    xyz, rings, bridges = polygons(mol)
    assert all(
        not mol.GetBondBetweenAtoms(*axis).HasProp("_CIPCode") for axis in bridges
    )
    result = {"parent": (Chem.MolToSmiles(mol), Chem.MolToInchi(mol))}
    f = chemical_frames(xyz, rings, bridges)
    for marks in product((1, -1), repeat=2):
        t = Chem.Mol(mol)
        for side, ring in zip(marks, (f[0], f[-1])):
            t.GetAtomWithIdx(ring[side]).SetIsotope(13)
        Chem.RemoveStereochemistry(t)
        Chem.AssignStereochemistryFrom3D(t)
        rdCIPLabeler.AssignCIPLabels(t)
        codes = "".join(
            sorted(t.GetBondBetweenAtoms(*axis).GetProp("_CIPCode") for axis in bridges)
        )
        ids = Chem.MolToSmiles(t), Chem.MolToInchi(t)
        assert result.setdefault(codes, ids) == ids
        if len(rings[0]) == 24:
            assert Chem.InchiToInchiKey(ids[1]) == KEYS[codes]
    assert len(result) == 4
    return result


def graph_checks(tag, mol, signed):
    xyz, rings, bridges = polygons(mol)
    n = len(rings[0])
    assert len(set(map(len, rings))) == 1
    want = "unlink" if signed == 0 else "Borromean"
    expected_formula = (
        f"C{3 * n}H{6 * n - 8}"
        if bridges
        else (
            f"C{3 * n}H{6 * n - 8}O4"
            if tag.startswith("ketones")
            else f"C{3 * n}H{6 * n}"
        )
    )
    if tag.startswith("diether"):
        expected_formula = "C70H132O2"
    assert rdMolDescriptors.CalcMolFormula(mol) == expected_formula
    assert len(Chem.GetMolFrags(mol)) == (1 if bridges else 3)
    for cycles in combinations(rings, 2):
        # Delete a component in 3D, then certify that the remaining pair is the full unlink.
        words = exact_diagram(xyz, cycles, (-1, -1, 1))
        cert = simplify(words)
        if cert is None:
            from borromean_carbon_rings import certify

            assert certify(xyz, cycles)[0] == "unlink"
        else:
            assert classify(cert[0]) == "unlink"
    if bridges:
        assert chemical_triple(xyz, rings, bridges)[0] == signed
        for reflect in (False, True):
            coords = [(-x, y, z) for x, y, z in xyz] if reflect else xyz
            for axes in (bridges, tuple(reversed(bridges))):
                frame = chemical_frames(coords, rings, axes)
                for d in ((1, 1, 1), (-1, -1, 1), (2, 1, 3)):
                    assert diagram_mu123(exact_diagram(coords, frame, d)) == signed
    from borromean_carbon_rings import certify

    name, _, words = certify(xyz, rings)
    assert name == want
    assert conway(simplify(words)[0]) == ((0,) if want == "unlink" else (0, 0, 0, 0, 1))


def lean_examples():
    lines = [
        "namespace AlkeneTripleLink",
        "",
        "-- Raw signed diagrams recomputed from the deposited SDF coordinates.",
        "set_option maxRecDepth 5000",
        "",
    ]
    for tag, label, value in (
        ("negative-24", "minus", -1),
        ("positive-24", "plus", 1),
        ("unlink-24", "zero", 0),
    ):
        file = DATA / (tag + ".sdf")
        mol = Chem.SDMolSupplier(str(file), removeHs=False)[0]
        xyz, rings, br = polygons(mol)
        words = exact_diagram(xyz, chemical_frames(xyz, rings, br), (1, 1, 1))
        signs = {k: s for row in words for k, o, s in row}
        arr = [0] + [signs[i] for i in range(1, len(signs) + 1)]
        for row, component in zip(words, "ABC"):
            val = ", ".join(f"({k},{str(o).lower()})" for k, o, s in row)
            lines.append(f"def {label}{component} : Row := [{val}]")
        lines.append(f"def {label}S (i : Nat) : Int := (({arr} : List Int)[i]?).getD 0")
        lines.append(
            f"example : triple {label}A {label}B {label}C {label}S = {value} := by decide"
        )
        lines.append("")
    return "\n".join([*lines, "end AlkeneTripleLink", ""])


def diether_codes(mol):
    m = Chem.RemoveHs(mol)
    Chem.RemoveStereochemistry(m)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    assert not any(a.GetIsotope() or a.HasProp("_CIPCode") for a in m.GetAtoms())
    assert [b.GetProp("_CIPCode") for b in m.GetBonds() if b.HasProp("_CIPCode")] == [
        "E",
        "E",
    ]
    sm, inc = Chem.MolToSmiles(m), Chem.MolToInchi(m)
    assert Chem.InchiToInchiKey(inc) == "OKIFMTSXKPOSKD-CFNSWOJGSA-N"
    pts, cycles, bridges = polygons(m)
    atomic_numbers = [a.GetAtomicNum() for a in m.GetAtoms()]
    edges = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in m.GetBonds()]
    # Discard every bond order and stereochemical annotation and rediscover
    # the two bridges directly from the element-labelled graph.
    sign = chemical_triple(pts, cycles, bridges)[0]
    for other_end in (False, True):
        assert (
            ether_graph_triple(pts, atomic_numbers, edges, reverse_ends=other_end)
            == sign
        )
    for parsed in (Chem.MolFromSmiles(sm), Chem.MolFromInchi(inc)):
        rdCIPLabeler.AssignCIPLabels(parsed)
        assert [
            b.GetProp("_CIPCode") for b in parsed.GetBonds() if b.HasProp("_CIPCode")
        ] == ["E", "E"]
    return sm, inc


def main():
    assert (
        Path(__file__)
        .with_name("AlkeneTripleLink.lean")
        .read_text()
        .endswith(lean_examples())
    )
    ids = {}
    for tag, signed in CASES.items():
        path = DATA / (tag + ".sdf")
        negatives, reported = NONPOSITIVE.get(tag, ((), 0))
        m = quantum(
            path,
            extra_contact=CONTACTS.get(tag),
            nonpositive_modes=negatives,
            reported_imaginary=reported,
        )
        graph_checks(tag, m, signed)
        if signed is not None:
            codes = diether_codes if tag.startswith("diether") else local_codes
            ref = codes(m)
            assert codes(mirror(m)) == ref
            order = list(range(m.GetNumAtoms()))
            random.Random(7823).shuffle(order)
            shuffled = Chem.RenumberAtoms(m, order)
            assert (
                chemical_triple(*polygons(shuffled))[0] == signed
                and codes(shuffled) == ref
            )
            n = len(polygons(m)[1][0])
            assert ids.setdefault((n, codes), ref) == ref
        print(tag, "passed", signed)
    for form in ("sdf", "xyz"):
        assert check_path("negative-24", "positive-24", True, form) == 2701
        for n in (20, 24):
            assert (
                check_path(f"negative-{n}", f"ketones-{n}", False, form)
                == 3 * n * (3 * n - 1) // 2
            )
    print(
        "Both coordinate precisions certify one alkene switch and two carbon-ring cleavage paths."
    )


if __name__ == "__main__":
    main()
