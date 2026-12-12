"""Replay an exact two-record V3000 cover of indexed cyclododecatriene even parity."""

import argparse
import io
from importlib.metadata import version
from itertools import product
from pathlib import Path

import chython
from chython.core import STEREO_ABS, STEREO_OR
from rdkit import Chem, rdBase

from check_triene_stereo_formats import annotated
from check_triene_v3000_symmetry import SITES, read_sdf


OUTPUT = Path(__file__).resolve().parents[2] / "docs/papers/data/triene-paired-cover"
NATURAL = tuple(range(12))
SHUFFLED = (6, 2, 10, 3, 0, 8, 1, 9, 11, 7, 4, 5)
RECORDS = {"ZZZ": {"ZZZ", "EEZ"}, "EZE": {"EZE", "ZEE"}}
WORDS = {"".join(letters) for letters in product("EZ", repeat=3)}
INVERT = {"E": "Z", "Z": "E"}


def source(word, marked, order):
    mol = annotated(word)
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    if marked:
        mol.GetAtomWithIdx(0).SetIsotope(13)
    mol = Chem.RenumberAtoms(mol, order)
    return read_sdf(Chem.MolToV3KMolBlock(mol) + "$$$$\n")


def frame(mol, ids, marked):
    """Use the registered cycle and transported external carbon at each end."""
    atoms = {atom.n: (atom.element, atom.isotope, atom.charge) for atom in mol.atoms()}
    assert set(atoms) == set(ids.values())
    for old, new in ids.items():
        element, isotope, charge = atoms[new]
        assert (element, isotope or 0, charge) == (6, 13 if marked and old == 1 else 0, 0)
    bonds = {frozenset((b.n, b.m)): b.order for b in mol.bonds()}
    assert bonds == {
        frozenset((ids[i], ids[i % 12 + 1])): 2 if (i, i + 1) in SITES else 1
        for i in ids
    }
    units = mol.chiral_bonds()
    sites = [tuple(sorted((ids[left], ids[right]))) for left, right in SITES]
    assert set(units) == set(sites)
    for site, (left, right) in zip(sites, SITES, strict=True):
        ligands = (ids[left - 1], ids[right + 1])
        if site[0] != ids[left]:
            ligands = ligands[::-1]
        assert units[site]["refs"] == (ligands[0], None, ligands[1], None)
    return sites, tuple(units[site]["parity"] for site in sites)


def write_grouped(mol, sites):
    for site in sites[:2]:
        mol.set_bond_stereo_group(*site, STEREO_OR, 1)
    mol.set_bond_stereo_group(*sites[2], STEREO_ABS)
    stream = io.StringIO()
    assert not chython.ESDFWrite(stream).write(mol)
    return stream.getvalue()


def decode(text, ids, marked, calibration):
    assert "MDLV30/STEBREL1" in text and "MDLV30/STEBABS" in text
    mol = read_sdf(text)
    sites, parities = frame(mol, ids, marked)
    groups = {k: set(v) for k, v in mol.bond_stereo_groups().items()}
    assert groups == {(STEREO_OR, 1): set(sites[:2]), (STEREO_ABS, 0): {sites[2]}}
    base = calibration[parities]
    flipped = "".join(INVERT[ch] if site in groups[STEREO_OR, 1] else ch
                      for site, ch in zip(sites, base, strict=True))
    return base, {base, flipped}


def replay(marked, order, export):
    ids = {original + 1: new + 1 for new, original in enumerate(order)}
    calibration = {frame(source(w, marked, order), ids, marked)[1]: w for w in WORDS}
    assert len(calibration) == len(WORDS)
    included = set()
    for base, expected in RECORDS.items():
        mol = source(base, marked, order)
        sites, _ = frame(mol, ids, marked)
        text = write_grouped(mol, sites)
        assert decode(text, ids, marked, calibration) == (base, expected)
        if not marked and order == NATURAL:
            path = OUTPUT / f"reference-{base}.sdf"
            if export:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            assert decode(path.read_text(), ids, marked, calibration) == (base, expected)
        assert included.isdisjoint(expected)
        included.update(expected)
    assert included == {word for word in WORDS if word.count("E") % 2 == 0}
    assert WORDS - included == {"ZZE", "ZEZ", "EZZ", "EEE"}
    print(f"13C={marked}, {'original' if order == NATURAL else 'permuted'} atom order: "
          f"included {','.join(sorted(included))}; excluded {','.join(sorted(WORDS - included))}")


def check_cosets():
    """Identify each pair-flip coset by its adjacent XORs and final unpaired bit."""
    for n in range(1, 11):
        sizes = {}
        for bits in product((0, 1), repeat=n):
            if sum(bits) % 2:
                continue
            pair_xors = tuple(bits[i] ^ bits[i + 1] for i in range(0, n - 1, 2))
            key = pair_xors + (bits[-1:] if n % 2 else ())
            sizes[key] = sizes.get(key, 0) + 1
        assert len(sizes) == 2 ** ((n + 1) // 2 - 1)
        assert set(sizes.values()) == {2 ** (n // 2)}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate the two example SDFs")
    args = parser.parse_args()
    print(f"Chython {version('chython')}, RDKit {rdBase.rdkitVersion}")
    for isotope, atom_order in product((False, True), (NATURAL, SHUFFLED)):
        replay(isotope, atom_order, args.export)
    check_cosets()
    print("Pair-flip coset sizes and sharp counts verified for n = 1 through 10.")
