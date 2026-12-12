"""Compare grouped stereo records for two spacer readings on the same C24 ring."""

import argparse
import io
from importlib.metadata import version
from itertools import product

from chython.core import STEREO_OR
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from check_polyene_dihedral_records import declare, read_sdf, read_word
from check_polyene_spacer_depth import AXES, COUNT, OUTPUT, WORDS, lifts, projection
from check_polyene_spacer_depth import read_pose, scaffold, untagged_sdf
from check_triene_group_controls import transported


SITES = [(a + 1, a + 2) for a in AXES]
GROUPS = ((0, 1), (2, 3))
ENDS = (22, 1)  # Directed from the last R to the first L, in SD atom numbers.


def grouped_from_pose(raw, word, drift):
    assert read_pose(raw, projection(), drift)[0] == word
    mol, = Chem.ForwardSDMolSupplier(io.BytesIO(raw.encode("ascii")), removeHs=False)
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    assert "".join(mol.GetBondBetweenAtoms(i, i + 1).GetProp("_CIPCode") for i in AXES) == word
    mol.RemoveAllConformers()
    Chem.SetDoubleBondNeighborDirections(mol)
    chython_mol = read_sdf(Chem.MolToV3KMolBlock(mol) + "$$$$\n")
    assert read_word(chython_mol, SITES) == word
    return declare(chython_mol, SITES, GROUPS)


def supplement():
    xy, graph = projection(), scaffold()
    for z in lifts(0):
        if all((z[a] - z[a - 1] == z[a + 2] - z[a + 1]) == (letter == "E")
               for a, letter in zip(AXES, "EZEZ", strict=True)):
            return untagged_sdf(graph, xy, z)
    raise AssertionError("Missing geometric EZEZ supplement")


def frame_actions(mol):
    atoms = {a.n: (a.element, a.isotope or 0, a.charge, a.total_h) for a in mol.atoms()}
    edges = {tuple(sorted((b.n, b.m))): b.order for b in mol.bonds()}
    assert atoms == {i: (6, 0, 0, 1 if i % 6 in (2, 3) else 2) for i in range(1, COUNT + 1)}
    assert edges == {tuple(sorted((i, i % COUNT + 1))): 2 if i % 6 == 2 else 1 for i in atoms}
    units = mol.chiral_bonds()
    actions = {kind: set() for kind in ("unmarked", "unordered", "ordered")}
    # A connected simple cycle automorphism is determined by one vertex and direction.
    for shift, step in product(range(COUNT), (-1, 1)):
        image = {i: (shift + step * (i - 1)) % COUNT + 1 for i in atoms}
        if any(atoms[i] != atoms[image[i]] for i in atoms):
            continue
        if any(edges[tuple(sorted((image[i], image[j])))] != v for (i, j), v in edges.items()):
            continue
        action = []
        for l, r in SITES:
            mapped = (image[l], image[r])
            target = tuple(sorted(mapped))
            refs = tuple(image.get(i) for i in units[l, r]["refs"])
            if mapped != target:
                refs = refs[2:] + refs[:2]
            expected = units[target]["refs"]
            # Each external carbon and implicit hydrogen occupies its original
            # ligand slot after transport and possible exchange of the alkene ends.
            assert refs == expected
            action.append((SITES.index(target), False))
        action = tuple(action)
        actions["unmarked"].add(action)
        transported_ends = tuple(image[i] for i in ENDS)
        if set(transported_ends) == set(ENDS):
            actions["unordered"].add(action)
        if transported_ends == ENDS:
            actions["ordered"].add(action)
    assert [len(actions[k]) for k in ("unmarked", "unordered", "ordered")] == [8, 2, 1]
    assert {tuple(i for i, _ in a) for a in actions["unordered"]} == {(0, 1, 2, 3), (3, 2, 1, 0)}
    return actions


def support(raw, word):
    mol = read_sdf(raw)
    base = read_word(mol, SITES)
    assert base == word
    groups = {key: set(v) for key, v in mol.bond_stereo_groups().items()}
    assert groups == {(STEREO_OR, i): {SITES[j] for j in pair} for i, pair in enumerate(GROUPS, 1)}
    indexed = set()
    for flips in product((False, True), repeat=2):
        inverse = set().union(*(groups[STEREO_OR, i] for i, flip in enumerate(flips, 1) if flip))
        indexed.add("".join(("Z" if ch == "E" else "E") if site in inverse else ch
                            for ch, site in zip(base, SITES, strict=True)))
    actions = frame_actions(mol)
    result = {kind: {transported(row, act) for row in indexed for act in acts}
              for kind, acts in actions.items()}
    assert result["ordered"] == indexed
    return result


def check(export):
    result = {}
    for word, label, drift, pose in (
        ("ZZZZ", "short", 0, (OUTPUT / "spacer-zero.sdf").read_text()),
        ("EZEZ", "short-supplement", 0, supplement()),
        ("EZZZ", "long", 4, (OUTPUT / "spacer-plus-2h.sdf").read_text()),
    ):
        raw = grouped_from_pose(pose, word, drift)
        path = OUTPUT / f"c24-record-{label}.sdf"
        if export:
            path.write_text(raw)
        result[word] = support(path.read_text(), word)
        assert result[word] == support(raw, word)
        print(f"{label}: " + "; ".join(f"{kind} {','.join(sorted(rows))}"
                                        for kind, rows in result[word].items()))
    even = {w for w in WORDS if w.count("E") % 2 == 0}
    odd = WORDS - even
    short, extra, long = (result[w] for w in ("ZZZZ", "EZEZ", "EZZZ"))
    indexed_short = {"ZZZZ", "EEZZ", "ZZEE", "EEEE"}
    assert short["ordered"] == short["unordered"] == indexed_short
    assert short["unmarked"] == even - {"EZEZ", "ZEZE"}
    assert long["ordered"] == {"EZZZ", "ZEZZ", "EZEE", "ZEEE"}
    assert long["unmarked"] == long["unordered"] == odd
    assert all(short[k] | extra[k] == even for k in short)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate the three grouped C24 SDFs")
    print(f"Chython {version('chython')}, RDKit {rdBase.rdkitVersion}")
    check(parser.parse_args().export)
