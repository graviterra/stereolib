"""Direct acyclic control for a lowercase fork with nonmirror daughter trees."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_nested_tree_identity import mirror
from check_nested_twin_forks import CCW, CW, SINGLE, fork_kind, label, labelled, term
from check_two_ring_alkene_hands import stock_row
from rdkit import Chem
from rdkit.Chem import rdMolDescriptors


def capped(tree, spacer_levels=0, alkyl_length=None):
    mol = Chem.RWMol()
    cap = mol.AddAtom(Chem.Atom(9 if alkyl_length is None else 8))

    def append(parent, z=6):
        node = mol.AddAtom(Chem.Atom(z))
        mol.AddBond(parent, node, SINGLE)
        return node

    def branch(parent, subtree, level):
        root = append(parent)
        if isinstance(subtree, int):
            append(root, 9)
            append(root, 17)
            hand = subtree
        else:
            left, right, hand = subtree
            for child in (left, right):
                inward = append(root) if spacer_levels & (1 << level) else root
                branch(inward, child, level + 1)
        if hand is not None:
            mol.GetAtomWithIdx(root).SetChiralTag(CW if hand else CCW)
        return root

    focus = branch(cap, tree, 0)
    if alkyl_length is not None:
        tail = cap
        for _ in range(alkyl_length):
            tail = append(tail)
    Chem.SanitizeMol(mol)
    assert mol.GetRingInfo().NumRings() == 0
    return mol.GetMol(), focus


def reflect(mol):
    other = Chem.Mol(mol)
    for atom in other.GetAtoms():
        if atom.GetChiralTag() in (CW, CCW):
            atom.InvertChirality()
    return other


def canonical(mol):
    smiles = Chem.MolToSmiles(mol)
    assert Chem.MolToSmiles(Chem.MolFromSmiles(smiles)) == smiles
    return smiles


def check(stream, structures):
    u = tuple(map(int, "00011000"))
    v = tuple(map(int, "00100100"))
    keys = {}
    for name, word in (
        ("u", u),
        ("v", v),
        ("mirror-u", mirror(u)),
        ("mirror-v", mirror(v)),
    ):
        ligand, _ = capped(term(word))
        keys[name] = canonical(ligand)
        if structures:
            print(
                name,
                rdMolDescriptors.CalcMolFormula(ligand),
                "-",
                keys[name],
                sep="\t",
                file=structures,
            )
    assert len(set(keys.values())) == 4
    for name, word in (("u", u), ("v", v)):
        ligand, _ = capped(term(word))
        assert canonical(reflect(ligand)) == keys["mirror-" + name]

    # Exhaust every smaller nontrivial perfect tree in the same F-capped family.
    for leaves in (2, 4, 8):
        for bits in product((0, 1), repeat=leaves):
            mol, focus = capped(term(bits))
            letter = label(labelled(mol).GetAtomWithIdx(focus))
            actual = 0 if letter is None else 1 if letter.islower() else 2
            assert actual == fork_kind(bits), (bits, letter)
    count = 0
    for mask in range(16):
        for name, a, b, expected in (
            ("uv", u, v, "r"),
            ("vu", v, u, "s"),
            ("uu", u, u, None),
            ("u-mirror-u", u, mirror(u), "r"),
        ):
            mol, focus = capped((term(a), term(b), 0), mask)
            for reflected, graph in enumerate((mol, reflect(mol))):
                atom = labelled(graph).GetAtomWithIdx(focus)
                assert label(atom) == expected, (mask, name, reflected, label(atom))
                stock_row(
                    stream,
                    f"acyclic-{mask}-{name}-mirror{reflected}",
                    graph,
                    (focus,),
                    expected,
                )
                count += 1
                if structures and not mask and name in ("uv", "vu"):
                    print(
                        f"{name}-mirror{reflected}",
                        rdMolDescriptors.CalcMolFormula(graph),
                        expected,
                        canonical(graph),
                        sep="\t",
                        file=structures,
                    )
    for length in (0, 1, 2, 4, 8, 16, 64, 128):
        for name, a, b, expected in (("uv", u, v, "r"), ("vu", v, u, "s")):
            mol, focus = capped((term(a), term(b), 0), alkyl_length=length)
            for reflected, graph in enumerate((mol, reflect(mol))):
                atom = labelled(graph).GetAtomWithIdx(focus)
                assert label(atom) == expected, (length, name, reflected)
                stock_row(
                    stream,
                    f"alkoxy-{length}-{name}-mirror{reflected}",
                    graph,
                    (focus,),
                    expected,
                )
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--structures", type=Path)
    args = parser.parse_args()
    with (
        (
            args.export_centres.open("w") if args.export_centres else nullcontext()
        ) as stream,
        args.structures.open("w") if args.structures else nullcontext() as structures,
    ):
        if structures:
            print(
                "structure",
                "formula",
                "central_label",
                "isomeric_smiles",
                sep="\t",
                file=structures,
            )
        count = check(stream, structures)
    print(
        f"Four distinct capped daughter stereoisomers and {count} acyclic focus readings matched."
    )
