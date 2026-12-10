"""Check competition between alkene geometry and donor hands in a single ring."""

import argparse
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read_tetrahedral

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
SINGLE = Chem.BondType.SINGLE
DOUBLE = Chem.BondType.DOUBLE


def word_ring(spacers, donor_words, cis_words, focus_cw, pair_spacer=True):
    """Join two ordered donor and alkene chains at Q and at a distal CH2."""
    mol = Chem.RWMol()

    def atom(z):
        return mol.AddAtom(Chem.Atom(z))

    def link(u, v):
        mol.AddBond(u, v, SINGLE)

    def extend(previous):
        new = atom(6)
        link(previous, new)
        return new

    focus, fluorine, chlorine, middle = (atom(z) for z in (6, 9, 17, 6))
    heads = []
    for donors, geometry in zip(donor_words, cis_words, strict=True):
        previous = focus
        tagged = []
        for i, bit in enumerate(donors):
            previous = extend(previous)
            if i == 0:
                heads.append(previous)
            tagged.append((previous, 35 if i % 2 else 9, bit))
            if pair_spacer and i % 2:
                previous = extend(previous)
        for _ in range(spacers):
            previous = extend(previous)
        for i, cis in enumerate(geometry):
            near, far = extend(previous), atom(6)
            mol.AddBond(near, far, DOUBLE)
            after = middle if i == len(geometry) - 1 else atom(6)
            link(far, after)
            bond = mol.GetBondBetweenAtoms(near, far)
            bond.SetStereoAtoms(previous, after)
            bond.SetStereo(
                Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS
            )
            previous = after
        for donor, z, bit in tagged:
            # The inward and outward bonds are already present.
            link(donor, atom(z))
            mol.GetAtomWithIdx(donor).SetChiralTag(CW if bit else CCW)
    link(focus, fluorine)
    link(focus, chlorine)
    assert [a.GetIdx() for a in mol.GetAtomWithIdx(focus).GetNeighbors()] == [
        *heads,
        fluorine,
        chlorine,
    ]
    mol.GetAtomWithIdx(focus).SetChiralTag(CW if focus_cw else CCW)
    Chem.SanitizeMol(mol)
    return mol, focus


def ring_molecule(spacers, donor_bits, cis_bits, focus_cw):
    """Original one-pair family, including no spacer after CH(Br)."""
    return word_ring(
        spacers,
        (donor_bits[:2], donor_bits[2:]),
        ((cis_bits[0],), (cis_bits[1],)),
        focus_cw,
        False,
    )


def word_prediction(donor_words, cis_words, focus_cw):
    keys = []
    for donors, geometries in zip(donor_words, cis_words, strict=True):
        # Oriented (inward, outward, X, H) gives priority permutations
        # (X, outward, inward, H) at CH(F), (X, inward, outward, H) at CH(Br).
        # Br on the next atom wins at CH(F); F on the preceding atom wins at CH(Br).
        is_r = tuple(bool(bit) if i % 2 else not bit for i, bit in enumerate(donors))
        keys.append(
            (tuple(geometries), tuple(hand == is_r[0] for hand in is_r[1:]), is_r[0])
        )
    if keys[0] == keys[1]:
        return "tie", None
    rule = next(
        rule for i, rule in enumerate(("3", "4b", "5")) if keys[0][i] != keys[1][i]
    )
    left_wins = keys[0] > keys[1]
    code = "R" if bool(focus_cw) != left_wins else "S"
    return rule, code.lower() if rule == "5" else code


def export(stream, name, mol, focus, expected):
    if stream is None:
        return
    m = Chem.AddHs(mol)
    frames = []
    for bond in m.GetBonds():
        if bond.GetBondType() == DOUBLE:
            frames.append(
                (
                    bond.GetBeginAtomIdx(),
                    bond.GetEndAtomIdx(),
                    *bond.GetStereoAtoms(),
                    int(bond.GetStereo() == Chem.BondStereo.STEREOCIS),
                )
            )
    donors = [
        (
            a.GetIdx(),
            *(x.GetIdx() for x in a.GetNeighbors()),
            int(a.GetChiralTag() == CW),
        )
        for a in m.GetAtoms()
        if a.GetChiralTag() in (CW, CCW)
    ]

    def pack(rows, sep):
        return sep.join(":".join(map(str, row)) for row in rows)

    atoms = pack(((a.GetAtomicNum(), a.GetIsotope()) for a in m.GetAtoms()), ",")
    bonds = pack(
        (
            (b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble()))
            for b in m.GetBonds()
        ),
        ",",
    )
    print(
        name,
        atoms,
        bonds,
        pack(frames, ";"),
        pack(donors, ";"),
        focus,
        expected or "-",
        sep="\t",
        file=stream,
    )


def deciding_sphere(rule, ds, gs, n, pair_spacer):
    if rule == "tie":
        return None, None
    if rule == "5":
        return "5", 1
    if rule == "3":
        k = next(i for i, (x, y) in enumerate(zip(*gs, strict=True)) if x != y)
        h = len(ds[0]) // 2
        return "Centres-3", (2 + int(pair_spacer)) * h + n + 1 + 3 * k
    matches = [[bit == word[0] for bit in word] for word in ds]
    k = next(i for i, (x, y) in enumerate(zip(*matches, strict=True)) if x != y)
    return "4b", 1 + k + (k // 2 if pair_spacer else 0)


def check_readers(mol, focus, expected, geometries, public, deciding):
    if public:
        reading = read_tetrahedral(mol, focus)
        assert (reading.ring_rule, reading.ring_sphere) == deciding, (reading, deciding)
        actual = reading.descriptor
        assert actual == expected, ("public", focus, actual, expected)
    rdCIPLabeler.AssignCIPLabels(mol)
    center = mol.GetAtomWithIdx(focus)
    observed = center.GetProp("_CIPCode") if center.HasProp("_CIPCode") else None
    assert observed == expected, ("RDKit", focus, observed, expected)
    assert [
        b.GetProp("_CIPCode") for b in mol.GetBonds() if b.GetBondType() == DOUBLE
    ] == ["Z" if cis else "E" for cis in geometries]


def sampled_words(stream, public):
    rng = Random(21831)
    count = 0
    for h, p, n in ((1, 1, 0), (2, 2, 0), (3, 4, 2), (6, 5, 12), (9, 8, 32)):
        for kind in ("tie", "rule5", "last-donor", "last-alkene", "random"):
            left_d = tuple(rng.choice((False, True)) for _ in range(2 * h))
            left_g = tuple(rng.choice((False, True)) for _ in range(p))
            right_d, right_g = list(left_d), list(left_g)
            if kind == "rule5":
                right_d = [not b for b in left_d]
            if kind in ("last-donor", "last-alkene"):
                right_d[-1] = not right_d[-1]
            if kind == "last-alkene":
                right_g[-1] = not right_g[-1]
            if kind == "random":
                right_d = [rng.choice((False, True)) for _ in right_d]
                right_g = [rng.choice((False, True)) for _ in right_g]
            for swap, cw in product((False, True), repeat=2):
                ds = (left_d, right_d) if not swap else (right_d, left_d)
                gs = (left_g, right_g) if not swap else (right_g, left_g)
                rule, expected = word_prediction(ds, gs, cw)
                mol, focus = word_ring(n, ds, gs, cw)
                order = list(range(mol.GetNumAtoms()))
                rng.shuffle(order)
                for rep, (structure, root) in enumerate(
                    ((mol, focus), (Chem.RenumberAtoms(mol, order), order.index(focus)))
                ):
                    export(
                        stream,
                        f"word-h{h}-p{p}-n{n}-{kind}-{int(swap)}{int(cw)}-{rep}",
                        structure,
                        root,
                        expected,
                    )
                    check_readers(
                        structure,
                        root,
                        expected,
                        (*gs[0], *gs[1]),
                        public,
                        deciding_sphere(rule, ds, gs, n, True),
                    )
                    count += 1
    return count


def main(stream=None, public=True):
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    lengths = (0, 1, 2, 4, 8, 16, 32)
    for n in lengths:
        outcomes = Counter()
        for donors in product((False, True), repeat=4):
            for geometry in product((False, True), repeat=2):
                for focus_cw in (False, True):
                    mol, focus = ring_molecule(n, donors, geometry, focus_cw)
                    rule, expected = word_prediction(
                        (donors[:2], donors[2:]),
                        ((geometry[0],), (geometry[1],)),
                        focus_cw,
                    )
                    check_readers(
                        mol,
                        focus,
                        expected,
                        geometry,
                        public,
                        deciding_sphere(
                            rule,
                            (donors[:2], donors[2:]),
                            ((geometry[0],), (geometry[1],)),
                            n,
                            False,
                        ),
                    )
                    outcomes[rule, expected] += 1
        assert outcomes == {
            ("3", "R"): 32,
            ("3", "S"): 32,
            ("4b", "R"): 16,
            ("4b", "S"): 16,
            ("5", "r"): 8,
            ("5", "s"): 8,
            ("tie", None): 16,
        }
    extra = sampled_words(stream, public)
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "passed 896 one-pair cases and",
        extra,
        "word cases including renumberings",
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
