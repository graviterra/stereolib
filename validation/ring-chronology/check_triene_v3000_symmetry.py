"""Replay V3000 bond OR membership at fixed site indices and after atom relabelling.

Requires Chython 3.8 and RDKit. The alternative words are decoded from the
reparsed collection membership and each unit's local stereo, using one
simultaneous inversion of the OR group. No custom stereo data fields.
"""
import argparse
import io
from itertools import product
from pathlib import Path

import chython
from chython.core import STEREO_ABS, STEREO_OR
from rdkit import Chem

from check_triene_stereo_formats import annotated, triene_graph


SITES = ((2, 3), (6, 7), (10, 11))


def read_sdf(text):
    records = list(chython.SDFRead(io.StringIO(text)))
    assert len(records) == 1
    return records[0]


def unmarked_source(word):
    mol = annotated(word)
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    return read_sdf(Chem.MolToV3KMolBlock(mol) + "$$$$\n")


def parities(mol):
    units = mol.chiral_bonds()
    assert set(units) == set(SITES)
    for l, r in SITES:
        assert units[l, r]["refs"] == (l-1, None, r+1, None)
    return tuple(units[s]["parity"] for s in SITES)


def check(export):
    tables = {parities(unmarked_source(w)): "".join(w) for w in product("EZ", repeat=3)}
    assert len(tables) == 8
    mol = unmarked_source("ZZZ")
    for site in SITES[:2]:
        mol.set_bond_stereo_group(*site, STEREO_OR, 1)
    mol.set_bond_stereo_group(*SITES[2], STEREO_ABS)
    buf = io.StringIO()
    assert not chython.ESDFWrite(buf).write(mol)
    raw = buf.getvalue()
    assert "MDLV30/STEBREL" in raw and "MDLV30/STEBABS" in raw
    if export:
        export.write_text(raw)
    again = read_sdf(raw)
    base = tables[parities(again)]
    groups = again.bond_stereo_groups()
    assert base == "ZZZ"
    assert groups == {(STEREO_OR, 1): list(SITES[:2]), (STEREO_ABS, 0): [SITES[2]]}
    free = groups[STEREO_OR, 1]
    other = "".join(("E" if b == "Z" else "Z") if s in free else b for s, b in zip(SITES, base))
    indexed = {base, other}
    assert indexed == {"ZZZ", "EEZ"}

    graph = triene_graph()
    axes = [frozenset((a-1, b-1)) for a, b in SITES]
    permutations = {tuple(axes.index(frozenset(p[i] for i in pair)) for pair in axes)
                    for p in graph.GetSubstructMatches(graph, uniquify=False)}
    assert len(permutations) == 6
    orbit = {"".join(w[i] for i in p) for w in indexed for p in permutations}
    assert orbit == {"ZZZ", "EEZ", "EZE", "ZEE"}
    print("Chython V3000 group and reference parities survive writing and reading. "
          "Fixed sites: EEZ, ZZZ. Allowing constitution automorphisms: EEZ, EZE, ZEE, ZZZ.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write the native grouped V3000 SD record")
    check(parser.parse_args().export)
