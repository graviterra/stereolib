"""Replay central alkene descriptors selected by one or two donor-bearing rings."""

import argparse
import sys
from itertools import product
from pathlib import Path
from random import Random

from check_alkene_auxiliaries import pairing
from check_bond_orientation import neighbors, prepared, samples
from check_donor_geometry import volume
from check_mixed_rule_ring_switch import CCW, CW, DOUBLE, SINGLE, word_prediction
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read

ST = Chem.BondStereo


def molecule(sides, spacers, cis):
    mol = Chem.RWMol()

    def append(v, z=6):
        w = mol.AddAtom(Chem.Atom(z))
        mol.AddBond(v, w, SINGLE)
        return w

    u, v = (mol.AddAtom(Chem.Atom(6)) for _ in range(2))
    mol.AddBond(u, v, DOUBLE)
    references = []
    for root, side in zip((u, v), sides, strict=True):
        if side is None:
            references.append(append(root, 9))
            append(root, 17)
            continue
        donors, geoms = side
        middle = mol.AddAtom(Chem.Atom(6))
        for i, geometric in enumerate(geoms):
            near = append(root)
            if i == 0:
                references.append(near)
            far = append(near)
            previous = far
            for _ in range(spacers):
                previous = append(previous)
            if geometric is None:
                mol.AddBond(previous, middle, SINGLE)
            else:
                a = append(previous)
                b = mol.AddAtom(Chem.Atom(6))
                mol.AddBond(a, b, DOUBLE)
                mol.AddBond(b, middle, SINGLE)
                bond = mol.GetBondBetweenAtoms(a, b)
                bond.SetStereoAtoms(previous, middle)
                bond.SetStereo(ST.STEREOCIS if geometric else ST.STEREOTRANS)
            for j, (donor, z) in enumerate(((near, 9), (far, 35))):
                append(donor, z)
                mol.GetAtomWithIdx(donor).SetChiralTag(CW if donors[2 * i + j] else CCW)
    main = mol.GetBondBetweenAtoms(u, v)
    if cis is not None:
        main.SetStereoAtoms(*references)
        main.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(mol)
    return mol


def side_order(side):
    """Return deciding rule and whether the first physical carrier wins.

    The inward neighbor of CH(F) is a carbon of the central double bond.
    Its carbon children still lose to Br on the outward neighbor. CH(Br)
    compares the inward carbon carrying F against an outward carbon with
    no halogen. The two local hand permutations thus match word_prediction.
    """
    if side is None:
        return "1a", False
    donors, geoms = side
    rule, code = word_prediction(
        (donors[:2], donors[2:]), ((bool(geoms[0]),), (bool(geoms[1]),)), True
    )
    return rule, code in ("S", "s")


def observed(m, index):
    mol = Chem.Mol(m)
    for obj in (*mol.GetAtoms(), *mol.GetBonds()):
        obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    b = mol.GetBondWithIdx(index)
    return b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None


def stock_row(stream, name, mol, axis, expected):
    if stream is None:
        return
    graph = Chem.AddHs(mol)

    def pack(rows, separator):
        return separator.join(":".join(map(str, row)) for row in rows)

    configurations = []
    for b in graph.GetBonds():
        if b.GetBondType() == DOUBLE and b.GetStereo() in (
            ST.STEREOCIS,
            ST.STEREOTRANS,
        ):
            configurations.append(
                (
                    b.GetBeginAtomIdx(),
                    b.GetEndAtomIdx(),
                    *b.GetStereoAtoms(),
                    int(b.GetStereo() == ST.STEREOCIS),
                )
            )
    atoms = pack(((a.GetAtomicNum(), a.GetIsotope()) for a in graph.GetAtoms()), ",")
    bonds = pack(
        (
            (b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble()))
            for b in graph.GetBonds()
        ),
        ",",
    )
    tetra = pack(
        (
            (
                a.GetIdx(),
                *(j.GetIdx() for j in a.GetNeighbors()),
                int(a.GetChiralTag() == CW),
            )
            for a in graph.GetAtoms()
            if a.GetChiralTag() in (CW, CCW)
        ),
        ";",
    )
    print(
        name,
        atoms,
        bonds,
        pack(configurations, ";"),
        tetra,
        pack((axis,), ","),
        expected or "-",
        sep="\t",
        file=stream,
    )


def check_case(sides, n, cis, rng, name, stream, public, exchange=(False, False)):
    mol = molecule(sides, n, cis)
    if any(exchange):
        bond = mol.GetBondBetweenAtoms(0, 1)
        refs = list(bond.GetStereoAtoms())
        for i, switch in enumerate(exchange):
            if switch:
                (refs[i],) = (
                    a.GetIdx()
                    for a in mol.GetAtomWithIdx(i).GetNeighbors()
                    if a.GetIdx() not in (1 - i, refs[i])
                )
        bond.SetStereoAtoms(*refs)
        bond.SetStereo(
            ST.STEREOCIS if cis ^ exchange[0] ^ exchange[1] else ST.STEREOTRANS
        )
    orders = [side_order(side) for side in sides]
    expected = None
    if cis is not None and all(rule != "tie" for rule, _ in orders):
        same = cis ^ orders[0][1] ^ orders[1][1]
        expected = "Z" if same else "E"
        if sum(rule == "5" for rule, _ in orders) == 1:
            expected = expected.lower()
    permutation = list(range(mol.GetNumAtoms()))
    rng.shuffle(permutation)
    for rep, ids in enumerate((list(range(len(permutation))), permutation)):
        g = Chem.RenumberAtoms(mol, ids)
        axis = ids.index(0), ids.index(1)
        idx = g.GetBondBetweenAtoms(*axis).GetIdx()
        # Fresh property assignment on the exact entered physical frames.
        oracle = observed(g, idx)
        assert oracle == expected, (name, axis, oracle, expected)
        if public:
            result = read(g, bond_index=idx)
            assert result.descriptor == {"e": "seqTrans", "z": "seqCis"}.get(
                expected, expected
            ), (name, axis, expected, result)
            for end, (rule, first) in zip(result.ends, orders, strict=True):
                expected_rule = {"3": "Centres-3", "tie": None}.get(rule, rule)
                assert end.rule == expected_rule, (name, end, expected_rule)
                if rule == "tie":
                    assert end.senior is None
                else:
                    assert end.senior == end.ligands[0 if first else 1], (name, end)
        stock_row(stream, f"{name}-rep{rep}", g, axis, expected)
    return expected


def bromomethylidene():
    # P-93.5.1.4.2.2 example 2, P9gif/P93514t.gif. View with +z toward
    # reader: Br lies below the C=C line; call the lower ring arm C4.
    # The published independent 3S label selects the tetrahedral frame.
    m = Chem.RWMol()
    for z in (6, 6, 6, 6, 6, 35, 6, 6, 6):
        m.AddAtom(Chem.Atom(z))
    for u, v in ((0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (2, 6), (6, 7), (7, 8)):
        m.AddBond(u, v, SINGLE)
    m.AddBond(0, 4, DOUBLE)
    Chem.SanitizeMol(m)
    m = Chem.AddHs(m)
    bond = m.GetBondBetweenAtoms(0, 4)
    bond.SetStereoAtoms(3, 5)
    bond.SetStereo(ST.STEREOCIS)
    choices = {}
    for tag in (CW, CCW):
        trial = Chem.Mol(m)
        trial.GetAtomWithIdx(2).SetChiralTag(tag)
        rdCIPLabeler.AssignCIPLabels(trial)
        choices[trial.GetAtomWithIdx(2).GetProp("_CIPCode")] = tag
    assert set(choices) == {"R", "S"}
    m.GetAtomWithIdx(2).SetChiralTag(choices["S"])
    return m, (0, 4), (2,)


def bicyclohexylidene():
    # P-93.5.1.4.2.2 example 4. The archived coordinate conformer satisfies
    # the independent published-face predicate in AlkeneDonors.lean (seed
    # 76192). Recover the two physical tetrahedra by their signed volumes,
    # including their written hydrogens. No donor or bond label is an input.
    _, _, case = next(row for row in samples() if row[:2] == ("bluebook", 76192))
    m = prepared(case, False)
    ns = neighbors(m)
    for i in (4, 9):
        det = volume(case["points"], ns[i])
        assert det != 0
        m.GetAtomWithIdx(i).SetChiralTag(CCW if det > 0 else CW)
    (bond,) = [b for b in m.GetBonds() if b.GetBondType() == DOUBLE]
    u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
    a, b = (j for j in ns[u] if j != v)
    c, d = (j for j in ns[v] if j != u)
    cis = pairing(case["points"], u, v, a, b, c, d)
    bond.SetStereoAtoms(a, c)
    bond.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    m.RemoveAllConformers()
    return m, (u, v), (4, 9)


def published_controls(stream, public, rng):
    counts = {}
    for make, name in (
        (bromomethylidene, "bluebook-ex2"),
        (bicyclohexylidene, "bluebook-ex4"),
    ):
        original, original_axis, original_donors = make()
        for flips in product((False, True), repeat=len(original_donors)):
            m = Chem.Mol(original)
            for i, flip in zip(original_donors, flips, strict=True):
                if flip:
                    m.GetAtomWithIdx(i).InvertChirality()
            if len(flips) == 1:
                expected, hands = ("e", "R") if flips[0] else ("z", "S")
            else:
                expected, hands = ("Z", "rr") if flips[0] != flips[1] else ("E", "ss")
            ids = list(range(m.GetNumAtoms()))
            perm = ids.copy()
            rng.shuffle(perm)
            for rep, order in enumerate((ids, perm)):
                g = Chem.RenumberAtoms(m, order)
                axis = tuple(order.index(i) for i in original_axis)
                donors = [order.index(i) for i in original_donors]
                idx = g.GetBondBetweenAtoms(*axis).GetIdx()
                oracle = Chem.Mol(g)
                for obj in (*oracle.GetAtoms(), *oracle.GetBonds()):
                    obj.ClearProp("_CIPCode")
                rdCIPLabeler.AssignCIPLabels(oracle)
                assert oracle.GetBondWithIdx(idx).GetProp("_CIPCode") == expected
                assert (
                    "".join(
                        oracle.GetAtomWithIdx(i).GetProp("_CIPCode") for i in donors
                    )
                    == hands
                )
                if public:
                    result = read(g, bond_index=idx)
                    assert result.descriptor == {"z": "seqCis", "e": "seqTrans"}.get(
                        expected, expected
                    )
                bits = "".join(str(int(bit)) for bit in flips)
                stock_row(stream, f"{name}-{bits}-rep{rep}", g, axis, expected)
                counts[expected] = counts.get(expected, 0) + 1
    return counts


def main(stream=None, public=True):
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rng = Random(456127)
    # Representatives of strict constitutional, Rule 3, 4b, 5 and tied ends.
    prototypes = [
        None,
        ((0, 0, 0, 0), (False, True)),
        ((0, 0, 0, 1), (None, None)),
        ((0, 0, 1, 1), (None, None)),
        ((0, 0, 0, 0), (None, None)),
    ]
    panels = []
    for i, left in enumerate(prototypes):
        for j, right in enumerate(prototypes):
            if left is None and right is None:
                continue
            for cis in (False, True, None):
                panels.append(((left, right), 1, cis, f"matrix-{i}-{j}-{cis}"))
    for k in range(100):
        sides = []
        for side in range(2):
            if side == 1 and k % 4 == 0:
                sides.append(None)
                continue
            donors = tuple(rng.randrange(2) for _ in range(4))
            geoms = (
                tuple(rng.randrange(2) for _ in range(2))
                if rng.randrange(2)
                else (None, None)
            )
            sides.append((donors, geoms))
        panels.append(
            (
                sides,
                rng.choice((0, 1, 3, 8)),
                rng.choice((True, False, None)),
                f"seed-{k}",
            )
        )
    totals = {}
    for sides, n, cis, name in panels:
        code = check_case(sides, n, cis, rng, name, stream, public)
        totals[code] = totals.get(code, 0) + 2
    for cis, a, b in product((False, True), repeat=3):
        for right in (None, prototypes[3]):
            code = check_case(
                (prototypes[3], right),
                2,
                cis,
                rng,
                f"carrier-{right is None}-{int(cis)}-{int(a)}{int(b)}",
                stream,
                public,
                (a, b),
            )
            totals[code] = totals.get(code, 0) + 2
    for code, count in published_controls(stream, public, rng).items():
        totals[code] += count
    assert set(totals) == {"E", "Z", "e", "z", None}
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "passed",
        sum(totals.values()),
        "central bond readings",
        totals,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    args = parser.parse_args()
    if args.export_centres:
        with args.export_centres.open("w") as stream:
            main(stream)
    else:
        main()
