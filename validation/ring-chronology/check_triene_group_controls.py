"""Check parity and isotope controls for Chython 3.8 native V3000 bond groups.

Fixed-index support comes from the reread relative group and its local bond
frames. The expanded support transports those completed configurations through
the automorphisms of the reread isotope-coloured constitution, disregarding
collection addresses. This distinction matters when the third bond is fixed.
"""

import io
from importlib.metadata import version
from itertools import combinations, permutations, product

import chython
from check_triene_stereo_formats import annotated
from check_triene_v3000_symmetry import SITES, read_sdf
from chython.core import STEREO_ABS, STEREO_OR
from rdkit import Chem

WORDS = {"".join(bits) for bits in product("ZE", repeat=3)}
INVERT = {"E": "Z", "Z": "E"}


# SD atom numbers are one-based. Marking both carbons of a spacer exchanges
# its neighbouring alkene sites. Only the first spacer listed moves site 3.
IDENTITY = (0, 1, 2)
CONTROLS = (
    ("S3", (), set(permutations(range(3))), {"EEZ", "EZE", "ZEE"}),
    ("C3", (1, 5, 9), {IDENTITY, (1, 2, 0), (2, 0, 1)}, {"EEZ", "EZE", "ZEE"}),
    ("C2 moves site 3", (8, 9), {IDENTITY, (0, 2, 1)}, {"EEZ", "EZE"}),
    ("C2 fixes site 3", (4, 5), {IDENTITY, (1, 0, 2)}, {"EEZ"}),
    ("identity", (1,), {IDENTITY}, {"EEZ"}),
)


def source(word, marked):
    mol = annotated(word)
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    for idx in marked:
        mol.GetAtomWithIdx(idx - 1).SetIsotope(13)
    return read_sdf(Chem.MolToV3KMolBlock(mol) + "$$$$\n")


def roundtrip(word, marked):
    mol = source(word, marked)
    for site in SITES[:2]:
        mol.set_bond_stereo_group(*site, STEREO_OR, 1)
    if word[-1] != "?":
        mol.set_bond_stereo_group(*SITES[2], STEREO_ABS)
    buf = io.StringIO()
    assert not chython.ESDFWrite(buf).write(mol)
    raw = buf.getvalue()
    assert "MDLV30/STEBREL1" in raw
    assert ("MDLV30/STEBABS" in raw) == (word[-1] != "?")
    return read_sdf(raw)


def indexed_support(mol, calibration):
    units = mol.chiral_bonds()
    groups = mol.bond_stereo_groups()
    free = set(groups[STEREO_OR, 1])
    assert free == set(SITES[:2])
    actual = [calibration[site][units[site]["parity"]] for site in SITES]
    fixed = SITES[2]
    expected = {(STEREO_OR, 1): list(SITES[:2])}
    if actual[-1] != "?":
        expected[STEREO_ABS, 0] = [fixed]
    assert groups == expected
    rows = set()
    for flip in (False, True):
        letters = [INVERT[ch] if flip and site in free else ch for site, ch in zip(SITES, actual)]
        rows.update("".join(w) for w in product(*(ch if ch != "?" else "EZ" for ch in letters)))
    return rows


def signed_actions(mol, marked):
    atoms = {a.n: (a.element, a.isotope, a.charge, a.total_h) for a in mol.atoms()}
    bonds = {frozenset((b.n, b.m)): b.order for b in mol.bonds()}
    units = mol.chiral_bonds()
    n = len(atoms)
    assert n == 12 and set(atoms) == set(range(1, n + 1))
    assert {i for i, (_, iso, _, _) in atoms.items() if iso} == set(marked)
    assert all(atoms[i] == (6, 13, 0, 2) for i in marked)
    # These exact cycle edges certify that the 24 dihedral maps exhaust the
    # graph automorphisms before bond order, isotope, and port checks.
    assert set(bonds) == {frozenset((i, i % n + 1)) for i in atoms}
    assert {e for e, order in bonds.items() if order == 2} == set(map(frozenset, SITES))
    assert set(units) == set(SITES)
    actions = set()
    for direction, shift in product((-1, 1), range(n)):
        image = {i: (direction * (i - 1) + shift) % n + 1 for i in atoms}
        if any(atoms[i] != atoms[j] for i, j in image.items()):
            continue
        if any(bonds[frozenset(image[i] for i in edge)] != order for edge, order in bonds.items()):
            continue
        action = []
        for u, v in SITES:
            mapped = (image[u], image[v])
            target = tuple(sorted(mapped))
            source_refs = units[u, v]["refs"]
            refs = tuple(image.get(i) for i in source_refs)
            if mapped != target:
                refs = refs[2:] + refs[:2]
            target_refs = units[target]["refs"]
            flips = []
            for j in (0, 2):
                assert set(refs[j:j + 2]) == set(target_refs[j:j + 2])
                flips.append(refs[j] != target_refs[j])
            action.append((SITES.index(target), flips[0] ^ flips[1]))
        actions.add(tuple(action))
    assert all(not flip for action in actions for _, flip in action)
    return actions


def transported(word, action):
    result = [""] * len(word)
    for letter, (target, flip) in zip(word, action, strict=True):
        result[target] = INVERT[letter] if flip else letter
    return "".join(result)


def check(group, marked, permutations_expected, two_e_expected):
    calibration = {s: {0: "?"} for s in SITES}
    for word in WORDS:
        units = source(word, marked).chiral_bonds()
        for site, ch in zip(SITES, word, strict=True):
            assert units[site]["refs"] == (site[0]-1, None, site[1]+1, None)
            parity = units[site]["parity"]
            assert calibration[site].setdefault(parity, ch) == ch
    assert all(set(row.values()) == set("EZ?") for row in calibration.values())
    for fixed in "ZE?":
        mol = roundtrip("ZZ" + fixed, marked)
        assert all(row["refs"] == (s[0]-1, None, s[1]+1, None)
                   for s, row in mol.chiral_bonds().items())
        indexed = indexed_support(mol, calibration)
        thirds = "EZ" if fixed == "?" else fixed
        expected = {pair + ch for pair in ("ZZ", "EE") for ch in thirds}
        assert indexed == expected
        actions = signed_actions(mol, marked)
        expanded = {transported(w, a) for w in indexed for a in actions}
        assert {tuple(i for i, _ in action) for action in actions} == permutations_expected
        even = {"ZZZ"} | two_e_expected
        odd = {"".join(INVERT[ch] for ch in w) for w in even}
        assert expanded == {"Z": even, "E": odd, "?": even | odd}[fixed]
        if fixed == "Z":
            # Each pair may appear in a different placement of the reference.
            # A three-site observation requires a single placement throughout.
            pairs = tuple(combinations(range(3), 2))
            pair_support = {w for w in WORDS if all(
                any((v[i], v[j]) == (w[i], w[j]) for v in expanded)
                for i, j in pairs)}
            expected_join = {
                "identity": expanded, "C2 fixes site 3": expanded,
                "C2 moves site 3": expanded | {"EZZ"}, "C3": WORDS, "S3": WORDS,
            }
            assert pair_support == expected_join[group]
        print(f"{group}, carbon-13 SD atoms {marked}, third {fixed}, "
              f"site actions {len(actions)}: indexed {','.join(sorted(indexed))}; "
              f"expanded {','.join(sorted(expanded))}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    print(f"Chython {version('chython')}")
    for control in CONTROLS:
        check(*control)
