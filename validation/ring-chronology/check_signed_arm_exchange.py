"""Check signed alkene arm exchanges against the two-fluoromethine boron cages."""

import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_repeated_reference_sites import molecule
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read, read_tetrahedral
from signed_arm_exchange import find_signed_arm_exchange, verify_signed_arm_exchange

MODES = ("full", "suppressed", "consensus")
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
UNSPEC = Chem.ChiralType.CHI_UNSPECIFIED


def endpoint(mol):
    (axis,) = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
    ends = [axis.GetBeginAtom(), axis.GetEndAtom()]
    # The endpoint carrying Cl is the fixed partner in every acyclic test.
    partner, root = sorted(
        ends, key=lambda a: not any(n.GetAtomicNum() == 17 for n in a.GetNeighbors())
    )
    starts = tuple(
        n.GetIdx() for n in root.GetNeighbors() if n.GetIdx() != partner.GetIdx()
    )
    return root.GetIdx(), partner.GetIdx(), starts


def oracle_label(mol):
    oracle = Chem.Mol(mol)
    for atom in oracle.GetAtoms():
        atom.SetAtomMapNum(0)
    root, partner, _ = endpoint(oracle)
    axis = oracle.GetBondBetweenAtoms(root, partner)
    if axis.HasProp("_CIPCode"):
        axis.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(oracle)
    return axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None


def inspect_image(mol, root, partner, starts, image):
    """Read the proposed permutation in the input atom and incident-bond orders."""
    assert sorted(image) == list(range(mol.GetNumAtoms()))
    assert image[root] == root and image[partner] == partner
    assert tuple(image[i] for i in starts) == starts[::-1]
    for atom in mol.GetAtoms():
        target = mol.GetAtomWithIdx(image[atom.GetIdx()])
        assert (atom.GetAtomicNum(), atom.GetIsotope(), atom.GetFormalCharge()) == (
            target.GetAtomicNum(),
            target.GetIsotope(),
            target.GetFormalCharge(),
        )
        transported = [image[n.GetIdx()] for n in atom.GetNeighbors()]
        ordered = [n.GetIdx() for n in target.GetNeighbors()]
        assert set(transported) == set(ordered)
        if atom.GetChiralTag() == UNSPEC:
            assert target.GetChiralTag() == UNSPEC
            continue
        assert atom.GetDegree() == 4 and target.GetChiralTag() != UNSPEC
        positions = [ordered.index(v) for v in transported]
        parity = sum(i > j for i, j in combinations(positions, 2)) % 2
        assert (atom.GetChiralTag() == CW) ^ parity == (target.GetChiralTag() == CW)
    for bond in mol.GetBonds():
        other = mol.GetBondBetweenAtoms(
            image[bond.GetBeginAtomIdx()], image[bond.GetEndAtomIdx()]
        )
        assert other.GetBondType() == bond.GetBondType()


def check_exchange(mol, expected, *, withheld=False):
    expanded = Chem.AddHs(mol)
    root, partner, starts = endpoint(expanded)
    image = find_signed_arm_exchange(expanded, root, partner, starts)
    assert (image is not None) == expected
    if expected:
        inspect_image(expanded, root, partner, starts, image)
        assert verify_signed_arm_exchange(expanded, root, partner, starts, image)
        broken = list(image)
        broken[root] = broken[partner]
        assert not verify_signed_arm_exchange(expanded, root, partner, starts, broken)
    for mode in MODES:
        result = read(mol, core_copies=mode)
        end = next(e for e in result.ends if e.atom == root)
        if expected:
            assert (end.rule, end.senior, end.sphere, result.descriptor) == (
                "tie",
                None,
                None,
                None,
            )
            inspect_image(expanded, root, partner, starts, end.signed_exchange)
            assert end.physical_exchange_atoms == expanded.GetNumAtoms()
            assert end.unfolded_occurrences is None and end.retained_occurrences == 0
        else:
            assert end.rule != "tie" and end.signed_exchange is None
            if withheld:
                assert (end.rule, end.senior, result.descriptor) == (None, None, None)
    return image


def check_false_bonds():
    # The eight historical false bonds vary slope, whole-molecule reflection,
    # and which arm contains both written presentations of the same cage.
    for swapped, mirror, cis in product((False, True), repeat=3):
        a, b = ((mirror, not mirror), (not mirror, mirror))
        arms = ((a, a), (a, b))
        mol = molecule(arms[::-1] if swapped else arms, cis)
        order = list(range(mol.GetNumAtoms()))
        Random(139).shuffle(order)
        shuffled = Chem.RenumberAtoms(mol, order)
        for atom in shuffled.GetAtoms():
            atom.SetAtomMapNum(100 + atom.GetIdx())
        # SMILES rewriting can clear the redundant geometry; the drawn axis
        # and its absent descriptor still have the same graph certificate.
        redrawn = Chem.MolFromSmiles(Chem.MolToSmiles(mol, rootedAtAtom=11))
        for drawing in (mol, shuffled, redrawn, Chem.AddHs(mol)):
            assert oracle_label(drawing) is None
            check_exchange(drawing, True)


def check_single_cages():
    words = tuple(product((False, True), repeat=2))
    for left, right, cis in product(words, words, (False, True)):
        mol = molecule(((left,), (right,)), cis)
        equal = (left[0] ^ left[1]) == (right[0] ^ right[1])
        expected = None if equal else "Z" if (left[0] ^ left[1]) == cis else "E"
        order = list(range(mol.GetNumAtoms()))
        Random(5305).shuffle(order)
        for drawing in (mol, Chem.RenumberAtoms(mol, order)):
            assert oracle_label(drawing) == expected
            check_exchange(drawing, equal, withheld=not equal)


def check_perturbations():
    # The boron extension belongs to the alkene reader.
    try:
        read_tetrahedral(Chem.MolFromSmiles("B[C@](F)(Cl)Br"), 1)
    except ValueError as error:
        assert "Unsupported element" in str(error)
    else:
        raise AssertionError("unexpected boron admission at a tetrahedral focus")

    word = (False, True)
    original = molecule(((word,), (word,)), True)
    expanded = Chem.AddHs(original)
    root, partner, starts = endpoint(expanded)
    image = check_exchange(original, True)
    for idx, mass, senior in (
        (4, 10, starts[1]),
        (4, 11, starts[0]),
        (5, 13, starts[0]),
        (8, 13, starts[0]),
    ):
        isotope = Chem.Mol(expanded)
        atom = isotope.GetAtomWithIdx(idx)
        atom.SetIsotope(mass)
        assert not verify_signed_arm_exchange(isotope, root, partner, starts, image)
        check_exchange(isotope, False)
        for mode in MODES:
            result = read(isotope, core_copies=mode)
            end = next(e for e in result.ends if e.atom == root)
            assert end.rule == "Centres-2" and end.senior == senior
            assert result.descriptor == oracle_label(isotope)
        isotope.GetAtomWithIdx(image[idx]).SetIsotope(mass)
        check_exchange(isotope, True)
    # Removing one tag and inverting it are distinct from an odd local-port
    # permutation under renumbering. Both destroy every signed arm exchange.
    for removal in (False, True):
        changed = Chem.Mol(expanded)
        site = changed.GetAtomWithIdx(8)
        if removal:
            site.SetChiralTag(UNSPEC)
        else:
            site.InvertChirality()
        assert not verify_signed_arm_exchange(changed, root, partner, starts, image)
        check_exchange(changed, False)

    # Equivalent missing tags on two movable centres represent independent
    # completions, so a match of their unconfigured graphs is insufficient.
    missing = Chem.Mol(expanded)
    for idx in (8, image[8]):
        missing.GetAtomWithIdx(idx).SetChiralTag(UNSPEC)
    check_exchange(missing, False)

    charged = Chem.MolFromSmiles("ClC(F)=C([B-](F)(F)F)[B-](F)(F)F")
    radical = Chem.MolFromSmiles("ClC(F)=C([B]F)[B]F")
    tagged_b = Chem.Mol(original)
    tagged_b.GetAtomWithIdx(4).SetChiralTag(CW)
    for mol in (charged, radical, tagged_b):
        try:
            read(mol)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted boron outside the neutral trigonal scope")

    # Three single bonds include H after expansion. An isotopic H is a
    # distinct ligand even though the two B atoms retain identical mass.
    borane = Chem.MolFromSmiles("ClC(F)=C(BF)BF")
    check_exchange(borane, True)
    hmol = Chem.AddHs(borane)
    hydrogen = next(
        n for n in hmol.GetAtomWithIdx(4).GetNeighbors() if n.GetAtomicNum() == 1
    )
    hydrogen.SetIsotope(2)
    check_exchange(hmol, False)
    assert read(hmol).ends[1].rule == "Centres-2"

    # The two equal return paths also exchange the partner's ports, so a
    # whole-molecule automorphism here cannot certify a single-end tie.
    ring = Chem.AddHs(Chem.MolFromSmiles("C12=C(CC1)CC2"))
    root, partner = 0, 1
    starts = tuple(
        n.GetIdx()
        for n in ring.GetAtomWithIdx(root).GetNeighbors()
        if n.GetIdx() != partner
    )
    assert ring.GetBondBetweenAtoms(root, partner).IsInRing()
    assert find_signed_arm_exchange(ring, root, partner, starts) is None


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_false_bonds()
    check_single_cages()
    check_perturbations()
    print(
        f"Signed cage exchanges and admission controls passed with RDKit {rdBase.rdkitVersion}"
    )
