"""Classify equal-rank paired donor chains on a cyclic alkene, at any chain length."""

import argparse
import csv
import sys
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read


def profile(arm, ref):
    """Earlier Rule 4b differences order the two constitutionally equal chains."""
    chains = sorted((tuple(c == ref for c in word) for word in arm), reverse=True)
    return tuple(bit for column in zip(*chains, strict=True) for bit in column)


def refs(arm):
    a, b = (word[0] for word in arm)
    return (a,) if a == b else ("R", "S")


def classify(left, right):
    """Return the rule, deciding sphere and senior arm, or an exact tie."""
    a, b = refs(left), refs(right)
    if len(a) != len(b):
        return "4b", 3, int(len(b) == 1)

    def first(x, y, rule):
        for i, (p, q) in enumerate(zip(x, y, strict=True)):
            if p != q:
                return rule, 3 + 2 * (i // 2), int(q)
        return None

    trials = [
        sorted((profile(arm, r) for r in rs), reverse=True)
        for arm, rs in ((left, a), (right, b))
    ]
    for x, y in zip(*trials, strict=True):
        difference = first(x, y, "4b")
        if difference:
            return difference
    return first(profile(left, "R"), profile(right, "R"), "5") or ("tie", None, None)


def molecule(left, right):
    """Each hub bears two copies of the same signed amine, keeping it achiral."""
    rw = Chem.RWMol()
    tags = {}
    single = Chem.BondType.SINGLE

    def attach(parent, number, bond=single):
        child = rw.AddAtom(Chem.Atom(number))
        rw.AddBond(parent, child, bond)
        return child

    p = rw.AddAtom(Chem.Atom(6))
    cl = attach(p, 17)
    attach(p, 9)
    focus = attach(p, 6, Chem.BondType.DOUBLE)
    hubs = []
    for arm in (left, right):
        hub = attach(focus, 6)
        hubs.append(hub)
        for _ in range(2):
            amine = attach(hub, 7)
            for word in arm:
                prev = amine
                for i, hand in enumerate(word):
                    v = attach(prev, 6)
                    tags[v] = hand
                    attach(v, 9)
                    prev = attach(v, 35 if i + 1 == len(word) else (8, 16)[i % 2])
    rw.AddBond(attach(hubs[0], 6), hubs[1], single)
    Chem.SanitizeMol(rw)
    explicit = Chem.AddHs(rw)
    for v, hand in tags.items():
        numbers = [a.GetAtomicNum() for a in explicit.GetAtomWithIdx(v).GetNeighbors()]
        assert len(set(numbers)) == 4
        odd = sum(a < b for a, b in combinations(numbers, 2)) % 2
        cw = (hand == "R") != odd
        rw.GetAtomWithIdx(v).SetChiralTag(
            Chem.ChiralType.CHI_TETRAHEDRAL_CW
            if cw
            else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        )
    bond = rw.GetBondBetweenAtoms(p, focus)
    bond.SetStereoAtoms(cl, hubs[0])
    bond.SetStereo(Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(rw)
    return rw.GetMol(), focus, hubs, bond.GetIdx()


def cases():
    for n in (1, 2, 3):
        words = ["".join(bits) for bits in product("RS", repeat=n)]
        arms = list(combinations_with_replacement(words, 2))
        yield from product(arms, repeat=2)
    for n in (8, 16):
        u = ("RS" * n)[:n]
        v = u.translate(str.maketrans("RS", "SR"))
        for pair in ((u, v), (u, u), (u, u[:-1] + v[-1])):
            for other in (
                pair,
                tuple(w.translate(str.maketrans("RS", "SR")) for w in pair),
                (pair[0], pair[1][:-1] + ("R" if pair[1][-1] == "S" else "S")),
            ):
                yield pair, other


def run(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as file:
        table = csv.writer(file, delimiter="\t", lineterminator="\n")
        table.writerow(
            ("length", "left", "right", "rule", "sphere", "senior", "public", "RDKit")
        )
        for left, right in cases():
            rule, sphere, side = classify(left, right)
            mol, focus, hubs, index = molecule(left, right)
            result = read(mol, bond_index=index)
            end = next(e for e in result.ends if e.atom == focus)
            assert end.rule == rule and end.sphere == sphere, (
                left,
                right,
                end,
                rule,
                sphere,
            )
            assert end.senior == (None if side is None else hubs[side])
            expected = (
                None
                if side is None
                else (("seqCis", "seqTrans") if rule == "5" else ("Z", "E"))[side]
            )
            assert result.descriptor == expected
            rdCIPLabeler.AssignCIPLabels(mol)
            axis = mol.GetBondWithIdx(index)
            observed = axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
            assert observed == {"seqCis": "z", "seqTrans": "e"}.get(expected, expected)
            table.writerow(
                (
                    len(left[0]),
                    "/".join(left),
                    "/".join(right),
                    rule,
                    sphere,
                    side,
                    expected,
                    observed,
                )
            )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    run(parser.parse_args().output)
