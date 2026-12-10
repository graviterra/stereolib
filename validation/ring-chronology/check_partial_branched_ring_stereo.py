"""Compare attainable ring descriptors with all compatible complete RDKit assignments."""

from collections import Counter
from itertools import product
from random import Random

from check_branched_cycloalkane_stereo import (
    CF3,
    ET,
    ME,
    PENDANTS,
    build_graph,
    tree_key,
)
from partial_branched_ring_stereo import (
    attainable_descriptors,
    count_ring_descriptors,
    descriptor_counts,
)
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def molecular_word(pairs, hands, rng):
    mol = build_graph(pairs, hands)
    order = list(range(mol.GetNumAtoms()))
    rng.shuffle(order)
    shuffled = Chem.RenumberAtoms(mol, order)
    rdCIPLabeler.AssignCIPLabels(shuffled)
    inverse = {old: new for new, old in enumerate(order)}
    atoms = [shuffled.GetAtomWithIdx(inverse[i]) for i in range(len(pairs))]
    return tuple(
        a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else None for a in atoms
    )


def oracle(pairs, rng):
    active = [i for i, (a, b) in enumerate(pairs) if tree_key(a) != tree_key(b)]
    words = {}
    for bits in product((False, True), repeat=len(active)):
        hands = [None] * len(pairs)
        for j, bit in zip(active, bits, strict=True):
            hands[j] = bit
        words[tuple(hands)] = molecular_word(pairs, hands, rng)
    return active, words


def check_graph_reader():
    rng = Random(71871)
    pairs = [(53, 17), (CF3, 1), (1, 1), (ME, 1), (1, 1), (CF3, 1)]
    partial = (False, None, None, True, None, None)
    _, words = oracle(pairs, rng)
    matches = [
        word
        for hands, word in words.items()
        if all(
            wanted is None or wanted == bit
            for wanted, bit in zip(partial, hands, strict=True)
        )
    ]
    assert len(matches) == 4
    expected = [dict(Counter(column)) for column in zip(*matches, strict=True)]
    base = build_graph(pairs, partial)
    # RemoveHs keeps the original ring atoms first and adjusts stored tetrahedral parity.
    for original in [base, Chem.RemoveHs(base)]:
        original.SetProp("user_note", "leave this property intact")
        original.GetAtomWithIdx(0).SetProp("_CIPCode", "sentinel")
        order = list(range(original.GetNumAtoms()))
        for _ in range(3):
            mol = Chem.RenumberAtoms(original, order)
            mol.SetProp("user_note", "leave this property intact")
            before = mol.ToBinary(Chem.PropertyPickleOptions.AllProps)
            indices = {old: new for new, old in enumerate(order)}
            assert count_ring_descriptors(mol) == {
                indices[i]: row for i, row in enumerate(expected)
            }
            assert mol.ToBinary(Chem.PropertyPickleOptions.AllProps) == before
            rng.shuffle(order)

    smiles = "F[C@H]1CCC[C@H]1Cl"
    plain = Chem.MolFromSmiles(smiles)
    absolute = Chem.MolFromSmiles(smiles + " |a:1,5|")
    assert len(absolute.GetStereoGroups()) == 1
    assert count_ring_descriptors(absolute) == count_ring_descriptors(plain)
    for suffix in (" |o1:1,5|", " |&1:1,5|"):
        mol = Chem.MolFromSmiles(smiles + suffix)
        assert len(mol.GetStereoGroups()) == 1
        try:
            count_ring_descriptors(mol)
        except ValueError:
            continue
        raise AssertionError(f"accepted enhanced stereo group {suffix!r}")


def main():
    check_graph_reader()
    rng = Random(41871)
    totals = [0, 0]
    observed = set()

    def check(pairs, exhaustive=False, controls=()):
        active, words = oracle(pairs, rng)
        totals[0] += len(words)
        partials = set(words) if exhaustive else set()
        if exhaustive:
            for bits in product((False, True, None), repeat=len(active)):
                partial = [None] * len(pairs)
                for i, bit in zip(active, bits, strict=True):
                    partial[i] = bit
                partials.add(tuple(partial))
        else:
            partials.add((None,) * len(pairs))
            for _ in range(10):
                partial = [None] * len(pairs)
                for i in active:
                    partial[i] = rng.choice((True, False, None))
                partials.add(tuple(partial))
        partials.update(tuple(partial) for partial, _, _ in controls)
        for partial in sorted(partials, key=repr):
            compatible = [
                word
                for hands, word in words.items()
                if all(h is None or h == x for h, x in zip(partial, hands))
            ]
            expected = [frozenset(col) for col in zip(*compatible, strict=True)]
            counts = descriptor_counts(pairs, partial)
            histogram = [dict(Counter(col)) for col in zip(*compatible, strict=True)]
            assert counts == histogram, (pairs, partial, counts, histogram)
            assert all(
                set(row) == allowed
                for row, allowed in zip(counts, expected, strict=True)
            )
            actual = attainable_descriptors(pairs, partial)
            assert actual == expected, (pairs, partial, actual, expected)
            for control, focus, values in controls:
                if partial == tuple(control):
                    assert actual[focus] == values, (partial, focus, actual)
            observed.update(actual)
        totals[1] += len(partials)

    # An unknown hand at a unique substituted site can never distinguish its arms.
    check([(9, 1), (1, 1), (1, 1)], True, [([None] * 3, 0, {None})])
    # The other fluorinated site is the same physical antipode on both walks.
    check(
        [(9, 1), (1, 1), (1, 1)] * 2,
        True,
        [([False, None, None, None, None, None], 0, {"r", "s"})],
    )
    # A remote unspecified hand leaves the first site's constitutional result forced.
    asym = [(9, 1), (17, 1), (1, 1), (35, 1)]
    fixed = molecular_word(asym, (False, False, None, False), rng)[0]
    assert fixed in {"R", "S"}
    check(asym, True, [([False, None, None, None], 0, {fixed})])
    # These pendants are the same tree even though their tuple order differs.
    check([(ET, (ME, 1, 1)), (1, ME), (CF3, ET)], True)
    for n in range(3, 8):
        check([(CF3, ME)] * n, n <= 5)
        for trial in range(6):
            pairs = [tuple(rng.choices(PENDANTS, k=2)) for _ in range(n)]
            if trial % 2 == 0:
                for i in range(1, (n + 1) // 2):
                    pairs[-i] = tuple(reversed(pairs[i]))
            check(pairs)
    assert {
        frozenset((None,)),
        frozenset(("R", "S")),
        frozenset(("r", "s")),
        frozenset(("R", "S", "r", "s", None)),
    } <= observed

    # Five completions attain the whole descriptor alphabet at site zero.
    # Rotations give the same marginal at every site without listing 2**33 frames.
    n = 33
    pairs = [(9, 1)] * n
    witnesses = [(), (0,), (1,), (0, 1), range(1, (n + 1) // 2)]
    alphabet = frozenset(
        molecular_word(pairs, [i in indices for i in range(n)], rng)[0]
        for indices in witnesses
    )
    assert alphabet == {"R", "S", "r", "s", None}
    assert attainable_descriptors(pairs, [None] * n) == [alphabet] * n
    counts = descriptor_counts(pairs, [None] * n)
    assert len(counts) == n
    assert all(
        set(row) == alphabet and min(row.values()) > 0 and sum(row.values()) == 2**n
        for row in counts
    )
    assert all(row == counts[0] for row in counts)
    print(
        f"RDKit {rdBase.rdkitVersion}: {totals[0]} complete graphs checked against "
        f"{totals[1]} partial inputs on rings of size 3 to 7. Five additional "
        f"witnesses establish every marginal on the {n}-site unknown ring."
    )


if __name__ == "__main__":
    main()
