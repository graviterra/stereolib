"""Compare the branched-ring calculator with atom-renumbered RDKit molecular graphs."""

import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))

from branched_cycloalkane_stereo import assign_ring_descriptors, assignments

ME = (1, 1, 1)
ET = (1, ME, 1)
ISO = (ME, 1, ME)
TERT = (ME, ME, ME)
CF3 = (9, 9, 9)
PENDANTS = (
    1,
    9,
    17,
    35,
    53,
    ME,
    ET,
    ISO,
    TERT,
    CF3,
    (1, CF3, 1),
    (17, ET, 17),
    (ET, ISO, ET),
    (1, (1, ISO, 1), 1),
    (CF3, ME, CF3),
)


def tree_key(side):
    if isinstance(side, int):
        return (side,)
    return (6, *sorted(map(tree_key, side)))


def build_graph(pairs, hands):
    mol = Chem.RWMol()
    n = len(pairs)
    for _ in pairs:
        mol.AddAtom(Chem.Atom(6))
    for i in range(n):
        mol.AddBond(i, (i + 1) % n, Chem.BondType.SINGLE)

    def attach(parent, side):
        carbon = isinstance(side, tuple)
        j = mol.AddAtom(Chem.Atom(6 if carbon else side))
        mol.AddBond(parent, j, Chem.BondType.SINGLE)
        if carbon:
            for child in side:
                attach(j, child)
        return j

    for i, ((left, right), hand) in enumerate(zip(pairs, hands, strict=True)):
        frame = [(i - 1) % n, (i + 1) % n, attach(i, left), attach(i, right)]
        if hand is None:
            continue
        atom = mol.GetAtomWithIdx(i)
        perm = [frame.index(v.GetIdx()) for v in atom.GetNeighbors()]
        odd = sum(a > b for a, b in combinations(perm, 2)) % 2
        atom.SetChiralTag(
            Chem.ChiralType.CHI_TETRAHEDRAL_CW
            if hand != odd
            else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        )
    result = mol.GetMol()
    Chem.SanitizeMol(result)
    return result


def molecular_letters(mol, n, order):
    shuffled = Chem.RenumberAtoms(mol, order)
    graph_result = assign_ring_descriptors(shuffled)
    rdCIPLabeler.AssignCIPLabels(shuffled)
    inverse = {old: new for new, old in enumerate(order)}
    atoms = [shuffled.GetAtomWithIdx(inverse[i]) for i in range(n)]
    expected = [a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else None for a in atoms]
    assert graph_result == {inverse[i]: label for i, label in enumerate(expected)}
    return expected


def main():
    rng = Random(150319)
    counts = Counter()
    trials = 0

    def check(pairs, hands):
        nonlocal trials
        answer = assignments(pairs, hands)
        predicted = [site.descriptor for site in answer]
        mol = build_graph(pairs, hands)
        order = list(range(mol.GetNumAtoms()))
        for _ in range(2):
            expected = molecular_letters(mol, len(pairs), order)
            if predicted != expected:
                raise AssertionError((pairs, hands, answer, expected))
            rng.shuffle(order)
        trials += 1
        counts.update(site.rule for site in answer)
        return answer

    # CF3 outranks both adjacent ring carbons. In the asymmetric control at
    # site zero the ring neighbour bearing iodine outranks CF3 while the
    # neighbouring CH2 ranks below CF3.
    for uniform in [(CF3, ME), (ISO, CF3), (ET, 1), ((1, TERT, 1), TERT)]:
        for hands in product((False, True), repeat=4):
            check([uniform] * 4, hands)
        hard = check([uniform] * 4, [False, False, False, True])
        assert {site.rule for site in hard} == {"4b", "5"}
    check([(CF3, 1), (53, 17), (ME, CF3), (1, 1)], [True, False, True, None])
    check([(ET, (ME, 1, 1)), (1, ME), (CF3, ET)], [None, False, True])

    # At sites 1 and 5 the CF3 branch ranks between the real ring
    # neighbour bearing iodine and the CH2 neighbour. These occurrences
    # contribute the nearest reference letters at focus 0.
    interleaved = [(53, 17), (CF3, 1), (1, 1), (ME, 1), (1, 1), (CF3, 1)]
    for last, rule, label in [(False, "5", "r"), (True, "4b", "S")]:
        focus = check(interleaved, [False, False, None, False, None, last])[0]
        assert (focus.rule, focus.descriptor) == (rule, label)

    for n in range(3, 11):
        for trial in range(30):
            word = [tuple(rng.choices(PENDANTS, k=2)) for _ in range(n)]
            if trial % 3 == 0:
                word = [word[0]] * n
            elif trial % 3 == 1:
                for i in range(1, (n + 1) // 2):
                    word[-i] = tuple(reversed(word[i]))
            hands = [
                None if tree_key(a) == tree_key(b) else rng.choice((True, False))
                for a, b in word
            ]
            check(word, hands)

    for side in [(1, 9, 17), (1, (1, 9, ME), 1), 6, 8, (1, 1)]:
        try:
            assignments([(1, side)] * 3, [True] * 3)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid pendant {side!r}")
    for sm in (
        "C1CC1.C",
        "C1=CCC1",
        "O1CC1",
        "[13CH2]1CC1",
        "C12CCC1CC2",
        "CC1CC1",
        "FC(Cl)C1CC1",
    ):
        try:
            assign_ring_descriptors(Chem.MolFromSmiles(sm))
        except ValueError:
            continue
        raise AssertionError(f"accepted graph outside the domain {sm!r}")
    sm = "F[C@H]1CCC[C@H]1Cl"
    plain = Chem.MolFromSmiles(sm)
    absolute = Chem.MolFromSmiles(sm + " |a:1,5|")
    assert len(absolute.GetStereoGroups()) == 1
    assert assign_ring_descriptors(absolute) == assign_ring_descriptors(plain)
    special = [Chem.MolFromSmiles(sm + suffix) for suffix in (" |o1:1,5|", " |&1:1,5|")]
    assert all(len(m.GetStereoGroups()) == 1 for m in special)
    equal = Chem.MolFromSmiles("C1CC1")
    equal.GetAtomWithIdx(0).SetChiralTag(Chem.ChiralType.CHI_SQUAREPLANAR)
    special.append(equal)
    axial = Chem.Mol(plain)
    axial.GetBondWithIdx(0).SetStereo(Chem.BondStereo.STEREOATROPCW)
    special.append(axial)
    for m in special:
        try:
            assign_ring_descriptors(m)
        except ValueError:
            continue
        raise AssertionError("accepted stereo outside the absolute tetrahedral domain")
    print(
        f"RDKit {rdBase.rdkitVersion} matched {sum(counts.values())} ring sites "
        f"on {trials} graphs under two numberings each. Rule counts {dict(counts)}"
    )


if __name__ == "__main__":
    main()
