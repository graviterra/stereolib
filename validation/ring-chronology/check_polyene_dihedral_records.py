"""Read Chython V3000 bond groups on C16 and C20 macrocycles, then forget registration."""

import argparse
import io
from importlib.metadata import version
from itertools import combinations, product
from pathlib import Path

import chython
from chython.core import STEREO_ABS, STEREO_OR
from rdkit import Chem, rdBase

from check_triene_group_controls import transported
from check_triene_v3000_symmetry import read_sdf


OUTPUT = Path(__file__).resolve().parents[2] / "docs/papers/data/polyene-symmetry-records"


def source(word, marked):
    count = 4 * len(word)
    mol = Chem.RWMol()
    for _ in range(count):
        mol.AddAtom(Chem.Atom(6))
    for i in range(count):
        bond = Chem.BondType.DOUBLE if i % 4 == 1 else Chem.BondType.SINGLE
        mol.AddBond(i, (i + 1) % count, bond)
    if marked:
        mol.GetAtomWithIdx(0).SetIsotope(13)
    Chem.SanitizeMol(mol)
    for i, ch in zip(range(1, count, 4), word, strict=True):
        bond = mol.GetBondBetweenAtoms(i, i + 1)
        bond.SetStereoAtoms(i - 1, i + 2)
        bond.SetStereo(Chem.BondStereo.STEREOTRANS if ch == "E" else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return read_sdf(Chem.MolToV3KMolBlock(mol) + "$$$$\n")


def read_word(mol, sites):
    units = mol.chiral_bonds()
    assert set(units) == set(sites)
    for left, right in sites:
        assert units[left, right]["refs"] == (left - 1, None, right + 1, None)
    return "".join({1: "E", 2: "Z"}[units[site]["parity"]] for site in sites)


def actions_on_frames(mol, sites, marked):
    """Enumerate all maps of the reread cycle preserving atom/bond colours and reference ports."""
    count = 4 * len(sites)
    atoms = {a.n: (a.element, a.isotope or 0, a.charge, a.total_h) for a in mol.atoms()}
    bonds = {tuple(sorted((b.n, b.m))): b.order for b in mol.bonds()}
    assert atoms == {i: (6, 13 if marked and i == 1 else 0, 0, 1 if i % 4 in (2, 3) else 2)
                     for i in range(1, count + 1)}
    assert bonds == {tuple(sorted((i, i % count + 1))): 2 if i % 4 == 2 else 1 for i in atoms}
    units = mol.chiral_bonds()
    actions = set()
    for step, shift in product((-1, 1), range(count)):
        image = {i: (step * (i - 1) + shift) % count + 1 for i in atoms}
        if any(atoms[i] != atoms[j] for i, j in image.items()):
            continue
        if any(bonds[tuple(sorted((image[i], image[j])))] != order for (i, j), order in bonds.items()):
            continue
        action = []
        for site in sites:
            mapped = tuple(image[i] for i in site)
            target = tuple(sorted(mapped))
            refs = tuple(image.get(i) for i in units[site]["refs"])
            if mapped != target:
                refs = refs[2:] + refs[:2]
            target_refs = units[target]["refs"]
            for start in (0, 2):
                assert set(refs[start:start + 2]) == set(target_refs[start:start + 2])
            flip = (refs[0] != target_refs[0]) ^ (refs[2] != target_refs[2])
            action.append((sites.index(target), flip))
        actions.add(tuple(action))
    assert len(actions) == (1 if marked else 2 * len(sites))
    assert all(not flip for action in actions for _, flip in action)
    return actions


def declare(mol, sites, groups):
    assigned = set()
    for number, group in enumerate(groups, 1):
        for index in group:
            assert index not in assigned
            assigned.add(index)
            mol.set_bond_stereo_group(*sites[index], STEREO_OR, number)
    for i, site in enumerate(sites):
        if i not in assigned:
            mol.set_bond_stereo_group(*site, STEREO_ABS)
    stream = io.StringIO()
    assert not chython.ESDFWrite(stream).write(mol)
    return stream.getvalue()


def decode(text, word, groups, sites, marked):
    mol = read_sdf(text)
    assert read_word(mol, sites) == word
    read_groups = {k: set(v) for k, v in mol.bond_stereo_groups().items()}
    fixed = set(sites)
    for number, group in enumerate(groups, 1):
        relative = {sites[i] for i in group}
        assert read_groups[STEREO_OR, number] == relative
        fixed -= relative
    assert read_groups.get((STEREO_ABS, 0), set()) == fixed
    assert len(read_groups) == len(groups) + bool(fixed)
    relative = [group for (kind, _), group in read_groups.items() if kind == STEREO_OR]
    rows = set()
    for toggles in product((False, True), repeat=len(relative)):
        inverted = set().union(*(group for toggle, group in zip(toggles, relative, strict=True) if toggle))
        rows.add("".join(("Z" if ch == "E" else "E") if site in inverted else ch
                         for ch, site in zip(word, sites, strict=True)))
    actions = actions_on_frames(mol, sites, marked)
    expanded = {transported(row, action) for action in actions for row in rows}
    return rows, expanded


def possible_groups(sites):
    """All disjoint families of nonempty even site sets, including the empty family."""
    if not sites:
        yield ()
        return
    first, *rest = sites
    yield from possible_groups(rest)
    for size in range(1, len(rest) + 1, 2):
        for chosen in combinations(rest, size):
            for others in possible_groups([i for i in rest if i not in chosen]):
                yield ((first, *chosen), *others)


def archived_case(path, base, groups, sites, marked, export):
    text = declare(source(base, marked), sites, groups)
    if export:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    decoded = decode(text, base, groups, sites, marked)
    assert decode(path.read_text(), base, groups, sites, marked) == decoded
    return decoded


def check(n, marked, export):
    sites = [(4 * i + 2, 4 * i + 3) for i in range(n)]
    words = {"".join(w) for w in product("ZE", repeat=n)}
    even = {w for w in words if w.count("E") % 2 == 0}
    for w in sorted(words):
        assert read_word(source(w, marked), sites) == w
    groups = ((0, 1), (2, 4)) if n == 5 else ((0, 1), (2, 3))
    base = "Z" * n
    path = OUTPUT / f"c{4 * n}-{'13C' if marked else 'unmarked'}.sdf"
    rows, expanded = archived_case(path, base, groups, sites, marked, export)
    assert len(rows) == 4 and expanded <= even
    if n == 5:
        assert expanded == (rows if marked else even)
    else:
        assert even - expanded == {"EZEZ", "ZEZE"}
        odd_path = OUTPUT / "c16-unmarked-odd.sdf"
        odd_rows, odd_expanded = archived_case(odd_path, "EZZZ", groups, sites, False, export)
        assert odd_rows == {"EZZZ", "ZEZZ", "EZEE", "ZEEE"} and odd_expanded == words - even
        print(f"{odd_path.name}: indexed {','.join(sorted(odd_rows))}; "
              f"unregistered {len(odd_expanded)}/8 odd and 0/8 even")
        # Every exact cover contains only even roots and even groups, since its
        # identity action already includes each reference and each one-group flip.
        choices = list(possible_groups(range(n)))
        assert len(choices) == len(set(choices)) == 11
        sizes = []
        for word, group in product(sorted(even), choices):
            raw = declare(source(word, marked), sites, group)
            _, result = decode(raw, word, group, sites, marked)
            assert result <= even
            sizes.append(len(result))
        assert len(sizes) == 88 and max(sizes) == 6
        print("C16: 88 even-root/group records re-read; maximum 6/8")
    print(f"{path.name}: indexed {','.join(sorted(rows))}; "
          f"unregistered {len(expanded)}/{len(even)} even and 0/{len(words - even)} odd")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate the four SDF examples")
    args = parser.parse_args()
    print(f"Chython {version('chython')}, RDKit {rdBase.rdkitVersion}")
    for site_count, isotope in ((5, False), (5, True), (4, False)):
        check(site_count, isotope, args.export)
