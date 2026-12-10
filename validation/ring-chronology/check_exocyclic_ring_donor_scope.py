"""Stress exocyclic stereochemical comparisons on decorated rings outside the regular families."""

import sys
from collections import Counter
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import StateLimitError, read

SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
CW, CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW
CIS, TRANS = Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS
# Omitted bonds at saturated ring carbons are to implicit ordinary hydrogen.
PATTERNS = (
    (),
    ("F",),
    ("Br",),
    ("C",),
    ("CC",),
    ("CCC",),
    ("C(C)C",),
    ("CC(C)(C)C",),
    ("C(F)F",),
    ("C", "CC"),
    ("C", "C(C)C"),
    ("C", "C"),
    ("CC", "CC"),
    ("Cl", "I"),
    ("F", "F"),
)


def pendant(m, root, fragment):
    chain = Chem.MolFromSmiles(fragment)
    ids = [m.AddAtom(Chem.Atom(a.GetAtomicNum())) for a in chain.GetAtoms()]
    m.AddBond(root, ids[0], SINGLE)
    for bond in chain.GetBonds():
        m.AddBond(
            ids[bond.GetBeginAtomIdx()], ids[bond.GetEndAtomIdx()], bond.GetBondType()
        )


def add_ring(m, n, rng, single_donor, alternate):
    vertices = [m.AddAtom(Chem.Atom(6)) for _ in range(n)]
    indices = list(range(n))
    rng.shuffle(indices)
    unsat = {}
    if alternate and n >= 7:
        i = 1
        unsat[i] = unsat[n - 1 - i] = rng.choice((CIS, TRANS))
    for i in indices:
        a, b = vertices[i], vertices[(i + 1) % n]
        if rng.randrange(2):
            a, b = b, a
        m.AddBond(a, b, DOUBLE if i in unsat else SINGLE)
    occupied = {k for i in unsat for k in (i, i + 1)}
    patterns = {}
    for i in range(1, n // 2 + 1):
        if single_donor:
            pattern = ("CC(C)C",) if i == n // 2 and n % 2 == 0 else ()
        else:
            pattern = rng.choice(PATTERNS)
        patterns[i] = patterns[-i % n] = pattern
    for i in range(1, n):
        if i in occupied:
            continue
        pattern = patterns[i]
        for fragment in pattern:
            pendant(m, vertices[i], fragment)
        if len(pattern) == 1 or len(set(pattern)) == 2:
            m.GetAtomWithIdx(vertices[i]).SetChiralTag(rng.choice((CW, CCW)))
    for i, stereo in unsat.items():
        a, b = vertices[i], vertices[i + 1]
        bond = m.GetBondBetweenAtoms(a, b)
        refs = (vertices[i - 1], vertices[(i + 2) % n])
        bond.SetStereoAtoms(*(refs if bond.GetBeginAtomIdx() == a else refs[::-1]))
        bond.SetStereo(stereo)
    return vertices


def model(rng, n, p=None, *, antipodal=False, alternate=False, reverse=False):
    m = Chem.RWMol()
    ring = add_ring(m, n, rng, antipodal, alternate)
    u = ring[0]
    if p is None:
        v = m.AddAtom(Chem.Atom(6))
        for z in (9, 17):
            ray = m.AddAtom(Chem.Atom(z))
            m.AddBond(v, ray, SINGLE)
    else:
        second = add_ring(m, p, rng, antipodal, alternate)
        v, ray = second[:2]
    a, b = (v, u) if reverse else (u, v)
    m.AddBond(a, b, DOUBLE)
    bond = m.GetBondBetweenAtoms(a, b)
    refs = (ring[1], ray)
    bond.SetStereoAtoms(*(refs[::-1] if reverse else refs))
    bond.SetStereo(rng.choice((CIS, TRANS)))
    idx = bond.GetIdx()
    m = m.GetMol()
    Chem.SanitizeMol(m)
    return m, idx, ring


def verify(m, axis, key):
    independent = Chem.Mol(m)
    for b in independent.GetBonds():
        b.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(independent)
    b = independent.GetBondWithIdx(axis)
    expected = b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None
    # RDKit prints the two pseudoasymmetric alkene descriptors as lowercase z/e.
    expected = {"z": "seqCis", "e": "seqTrans"}.get(expected, expected)
    result = read(m, bond_index=axis)
    assert result.descriptor == expected, (key, result, expected, Chem.MolToSmiles(m))
    return result


def check_scope():
    # Each test uses the same mapped bond, ring donor and carrier frame.
    # At the quaternary donor four real carbon neighbours begin with [C,H,H].
    m = Chem.MolFromSmiles("FC(Cl)=C1CC(CC)(CCC)C1")
    m.GetAtomWithIdx(5).SetChiralTag(CW)
    b = m.GetBondBetweenAtoms(1, 3)
    b.SetStereoAtoms(2, 4)
    b.SetStereo(CIS)
    result = verify(m, b.GetIdx(), "ethyl vs propyl")
    assert result.descriptor == "seqTrans"
    assert (result.ends[1].rule, result.ends[1].sphere) == ("5", 2)
    b.SetStereo(Chem.BondStereo.STEREOANY)
    unknown = verify(m, b.GetIdx(), "axis unspecified")
    assert unknown.descriptor is None and unknown.ends[1].rule == "5"

    # Rooted pendant cycles, potentially stereogenic side trees and isotopes
    # lie outside the donor certificate. RDKit can assign these exact controls.
    for side in ("C2CC2", "C(F)Cl", "[13CH2]C"):
        m = Chem.MolFromSmiles(f"FC(Cl)=C1CC({side})C1")
        m.GetAtomWithIdx(5).SetChiralTag(CW)
        b = m.GetBondBetweenAtoms(1, 3)
        b.SetStereoAtoms(2, 4)
        b.SetStereo(CIS)
        rdCIPLabeler.AssignCIPLabels(m)
        assert b.GetProp("_CIPCode") in ("e", "z")
        b.ClearProp("_CIPCode")
        withheld = read(m, bond_index=b.GetIdx())
        assert withheld.descriptor is None
        assert (
            withheld.ends[1].senior is None
            and withheld.ends[1].retained_occurrences == 0
        )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_scope()
    rng = Random(688713)
    counts = Counter()
    for n in range(4, 14):
        for j in range(16):
            antipodal = j in (0, 1) and n % 2 == 0
            p = None if j % 3 == 0 or j == 1 else rng.randint(4, 12)
            m, axis, ring = model(
                rng, n, p, antipodal=antipodal, alternate=j % 4 == 3, reverse=j % 2
            )
            result = verify(m, axis, (n, j, p))
            counts[result.descriptor] += 1
            if antipodal:
                end = next(e for e in result.ends if e.atom == ring[0])
                assert (end.rule, end.sphere) == ("5", n // 2)
                if p is None:
                    changed = Chem.Mol(m)
                    changed.GetAtomWithIdx(ring[n // 2]).InvertChirality()
                    inverse = verify(changed, axis, (n, j, "invert"))
                    assert {result.descriptor, inverse.descriptor} == {
                        "seqCis",
                        "seqTrans",
                    }
                    changed.GetAtomWithIdx(ring[n // 2]).SetChiralTag(
                        Chem.ChiralType.CHI_UNSPECIFIED
                    )
                    assert verify(changed, axis, (n, j, "missing")).descriptor is None
            if j % 5 == 0:
                ids = list(range(m.GetNumAtoms()))
                rng.shuffle(ids)
                shuffled = verify(Chem.RenumberAtoms(m, ids), axis, (n, j, "shuffle"))
                assert [(e.rule, e.sphere) for e in result.ends] == [
                    (e.rule, e.sphere) for e in shuffled.ends
                ]
                if n == 8 and antipodal:
                    limit = max(
                        max(e.retained_occurrences, e.states) for e in result.ends
                    )
                    assert (
                        read(m, bond_index=axis, max_states=limit).descriptor
                        == result.descriptor
                    )
                    try:
                        read(m, bond_index=axis, max_states=limit - 1)
                    except StateLimitError:
                        pass
                    else:
                        raise AssertionError(
                            "Insufficient occurrence budget should raise"
                        )
    print(
        f"RDKit {rdBase.rdkitVersion}: {sum(counts.values())} general exocyclic cases {dict(counts)}"
    )


if __name__ == "__main__":
    main()
