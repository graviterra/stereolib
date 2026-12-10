"""Invert one tagged leaf with all other tetrahedral and double-bond frames fixed."""

import argparse
from contextlib import nullcontext
from io import StringIO
from pathlib import Path

from check_nested_twin_forks import label, labelled, molecule, term
from check_two_ring_alkene_hands import CCW, CW, read, stock_row
from rdkit import Chem


def canonical_keys(g, dormant):
    # Exclude redundant entered fork tags from the molecular identity keys.
    clean = Chem.Mol(g)
    for site in dormant:
        clean.GetAtomWithIdx(site).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    Chem.SetDoubleBondNeighborDirections(clean)
    orig = Chem.MolToSmiles(clean)
    for atom in clean.GetAtoms():
        if atom.GetChiralTag() in (CW, CCW):
            atom.InvertChirality()
    return orig, Chem.MolToSmiles(clean)


def check(stream, public):
    bonds = atoms = 0
    for h in (1, 2, 3, 4, 5):
        template = term((0,) * 2**h)
        baseline, ends, sites = molecule(template, template)
        forks = {p: v for p, v in sites.items() if len(p) <= h}
        for v in forks.values():
            baseline.GetAtomWithIdx(v).SetChiralTag(CW)
        original, mirrors = set(), set()
        addresses = list(range(2**h)) if h < 5 else [0, 21]
        for address in [None, *addresses]:
            mol = Chem.Mol(baseline)
            path = None if address is None else "L" + format(address, f"0{h}b")
            if path is not None:
                mol.GetAtomWithIdx(sites[path]).InvertChirality()
            g = labelled(mol)
            expected = "Z" if path else None
            axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
            assert label(g.GetBondWithIdx(axis)) == expected, (h, path)
            if public:
                result = read(mol, bond_index=axis)
                end = result.ends[1]
                assert (result.descriptor, end.rule, end.sphere) == (
                    expected,
                    "4a" if path else "tie",
                    2 if path else None,
                ), (h, path, result)
            dormant = []
            atom_letters = []
            for p, node in forks.items():
                letter = label(g.GetAtomWithIdx(node))
                if path is None or not path.startswith(p):
                    assert letter is None, (h, path, p, letter)
                    dormant.append(node)
                elif len(p) == h:
                    assert letter in ("s", "r"), (h, path, p, letter)
                else:
                    assert letter in ("S", "R"), (h, path, p, letter)
                atom_letters.append(f"{node}:{letter or '-'}")
            assert len(forks) - len(dormant) == (h if path else 0)
            if path:
                key, mirror = canonical_keys(g, dormant)
                original.add(key)
                mirrors.add(mirror)
            if stream is not None:
                out = StringIO()
                stock_row(out, f"h{h}-leaf{address}", mol, ends, expected)
                print(
                    out.getvalue().rstrip("\n"),
                    ",".join(atom_letters),
                    sep="\t",
                    file=stream,
                )
            bonds += 1
            atoms += len(atom_letters)
        assert len(original) == len(mirrors) == len(addresses), (
            h,
            len(original),
            len(mirrors),
        )
        if h >= 2:
            assert original.isdisjoint(mirrors), h
    return bonds, atoms


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--oracle-only", action="store_true")
    args = parser.parse_args()
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        bonds, atoms = check(stream, not args.oracle_only)
    print(
        f"Matched {bonds} fixed-frame bond readings and {atoms} active or dormant fork readings."
    )
