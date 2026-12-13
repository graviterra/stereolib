"""Verify indexed twin branches and their common maps on asymmetric rings.

V2000 records are 2D stereochemical graphs with fixed atom order, no atom
maps and implicit hydrogens. They make no conformational or stability claim.
Ring sites alternate alkenyl and tetrahedral branch pairs. In the indexed
word, 0 denotes EZ or RS, 1 denotes ZE or SR, and - denotes ZZ or RR.
At an active site the central tetrahedral tag inverts on exchanging arms.
At an inactive site the two complete branches are identical.

Run with --write-dir to save and replay the eleven SDF and TSV pairs, or
--read-dir to replay them without writing. RDKit is the only dependency.
"""

import argparse
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ALKENES = ("C/C=C/F", "C/C=C\\F")
TETRAHEDRA = ("[C@H](F)Cl", "[C@@H](F)Cl")
FORMULAS = {4: "C25H30Cl4F8OS", 10: "C61H72Cl10F20OS"}
MANDATORY = ("127", "378", "489", "569")
TRIPLES = {
    "yes": MANDATORY + ("123", "125", "134", "156", "234"),
    "late": MANDATORY + ("123", "124", "135", "145", "236"),
    "no": MANDATORY + ("123", "126", "135", "145", "234"),
}


def _rows(triples, side):
    """Three active positions in one-based notation. The tenth stays inactive."""
    rows = []
    for triple in triples:
        odd = side == "b" and triple == "127"
        for bits in product("01", repeat=3):
            if bits.count("1") % 2 == odd:
                word = ["-"] * 10
                for site, bit in zip(triple, bits, strict=True):
                    word[int(site) - 1] = bit
                rows.append("".join(word))
    assert len(set(rows)) == len(rows) == 36
    return rows


def _path(r, final):
    words = ["0" + "-" * (r - 1)]
    for i in range(1, r):
        words.extend("-" * (i - 1) + bit * 2 + "-" * (r - i - 1) for bit in "01")
    words.append("-" * (r - 1) + final)
    assert len(set(words)) == len(words) == 2 * r
    return words


def _molecule(word, wrong_center=None):
    sites = []
    for i, digit in enumerate(word):
        arms = ALKENES if i % 2 == 0 else TETRAHEDRA
        if digit == "-":
            center = "C"
            left = right = arms[1 if i % 2 == 0 else 0]
        else:
            flip = digit == "1"
            center = "[C@@]" if flip != (i == wrong_center) else "[C@]"
            left, right = arms[::-1] if flip else arms
        sites.append(f"{center}({left})({right})")
    # O and S distinguish the short O-CH2-S arc from the long decorated arc.
    return Chem.MolFromSmiles("O1" + "C".join(sites) + "CSC1")


def _sites(r):
    """Zero-based center index and size of each consecutive arm in the SDF."""
    center = 1
    for i in range(r):
        width = 4 if i % 2 == 0 else 3
        yield center, width
        center += 2 * width + 2


def _maps(reference, r):
    """Match every constitutional automorphism with its exact subset of swaps."""
    result = {}
    for mask in range(1 << r):
        indices = list(range(reference.GetNumAtoms()))
        for i, (center, width) in enumerate(_sites(r)):
            if mask >> i & 1:
                for a in range(center + 1, center + width + 1):
                    indices[a], indices[a + width] = indices[a + width], indices[a]
        result[tuple(indices)] = mask
    matches = reference.GetSubstructMatches(
        reference, uniquify=False, useChirality=False, maxMatches=(1 << r) + 1
    )
    assert len(matches) == len(result) == 1 << r and set(matches) == result.keys()
    return result


def _graph(mol):
    """Preserve atom numbering, elements, hydrogen counts and bond orders."""
    atoms, bonds = [], []
    for a in mol.GetAtoms():
        assert not (a.HasQuery() or a.GetAtomMapNum() or a.GetIsotope())
        assert not (a.GetFormalCharge() or a.GetNumRadicalElectrons())
        atoms.append((a.GetAtomicNum(), a.GetTotalNumHs()))
    for b in mol.GetBonds():
        assert not b.HasQuery()
        ends = sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))
        bonds.append((*ends, b.GetBondTypeAsDouble()))
    return atoms, sorted(bonds)


def _labels(mol, r):
    """Recover the states from fresh CIP labels and verify central assignments."""
    for item in (*mol.GetAtoms(), *mol.GetBonds()):
        item.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    digits, centers, first, second = [], [], [], []
    for i, (center, width) in enumerate(_sites(r)):
        atom = mol.GetAtomWithIdx(center)
        if width == 4:
            arms = [mol.GetBondBetweenAtoms(j, j + 1) for j in (center + 2, center + 6)]
            decoding = {"ZZ": "-", "EZ": "0", "ZE": "1"}
            active_label = "R" if 2 * i < r else "S"
        else:
            arms = [mol.GetAtomWithIdx(j) for j in (center + 1, center + 4)]
            decoding = {"RR": "-", "RS": "0", "SR": "1"}
            active_label = "s" if 2 * i < r else "r"
        a, b = (arm.GetProp("_CIPCode") for arm in arms)
        state = decoding[a + b]
        label = atom.GetProp("_CIPCode") if atom.HasProp("_CIPCode") else "-"
        assert label == ("-" if state == "-" else active_label)
        assert (atom.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED) == (
            state == "-"
        )
        digits.append(state)
        centers.append(label)
        first.append(a)
        second.append(b)
    return tuple("".join(column) for column in (digits, centers, first, second))


def _records(folder, name, words, write):
    r = len(words[0])
    path = folder / f"{name}.sdf"
    if write:
        with Chem.SDWriter(str(path)) as writer:
            for word in words:
                writer.write(_molecule(word))
    text = path.read_text(encoding="ascii")
    assert text.count("$$$$") == text.count("V2000") == len(words)
    # SD fields with private names evade the public property list in RDKit.
    assert not any(line.lstrip().startswith(">") for line in text.splitlines())
    reference = _graph(_molecule("-" * r))
    records = {}
    rows = ["record\tword\tcentral_CIP\tfirst_CIP\tsecond_CIP"]
    with Chem.SDMolSupplier(str(path), removeHs=False) as supplier:
        for index, (word, mol) in enumerate(zip(words, supplier, strict=True), 1):
            assert mol is not None and _graph(mol) == reference
            assert not mol.GetConformer().Is3D() and not mol.GetStereoGroups()
            assert not mol.GetPropNames() and not mol.GetProp("_Name")
            labels = _labels(mol, r)
            assert labels[0] == word and word not in records
            records[word] = mol
            rows.append("\t".join([str(index), *labels]))
    table = folder / f"{name}.tsv"
    report = "\n".join(rows) + "\n"
    if write:
        table.write_text(report, encoding="ascii")
    assert table.read_text(encoding="ascii") == report
    return records


def _active(word):
    return sum((digit != "-") << i for i, digit in enumerate(word))


def _matches(query, target, maps):
    actual = target.GetSubstructMatches(
        query, useChirality=True, uniquify=False, maxMatches=len(maps) + 1
    )
    masks = {maps[p] for p in actual}
    assert len(masks) == len(actual)
    return masks


def _pairs(maps, *populations, cross_only=False):
    """Inactive exchanges are free. Active bits specify the unique local map."""
    records = [entry for population in populations for entry in population.items()]
    words = {w for w, _ in records}
    r = len(records[0][0])
    total = 0
    table = {}
    left, right = (
        (populations[0].items(), populations[1].items())
        if cross_only
        else (records, records)
    )
    for (a, query), (b, target) in product(left, right):
        found = _matches(query, target, maps)
        active = _active(a)
        if active != _active(b):
            assert not found
        else:
            delta = sum(
                (x != y) << i for i, (x, y) in enumerate(zip(a, b, strict=True))
            )
            assert len(found) == 1 << (r - active.bit_count())
            assert all(mask & active == delta for mask in found)
        total += len(found)
        assert table.setdefault((a, b), found) == found
    print(
        f"r={r}: {FORMULAS[r]}, {len(maps)} graph maps, {len(words)} states, "
        f"active patterns={len(set(map(_active, words)))}, {len(left) * len(right)} ordered comparisons, "
        f"{total} stereo matches."
    )
    return table


def _negative(r, maps):
    # A bare exchange of unequal branches without the central inversion changes
    # the marked tetrahedron, including at sites with a lowercase descriptor.
    original = _molecule("0" * r)
    for i in range(r):
        word = "0" * i + "1" + "0" * (r - i - 1)
        assert _matches(original, _molecule(word), maps) == {1 << i}
        assert not _matches(original, _molecule(word, wrong_center=i), maps)


def _constraints(a, b, table):
    """Intersect the observed correspondence sets by active-site pattern."""
    assert Counter(map(_active, a)) == Counter(map(_active, b))
    constraints = {}
    for pattern in sorted(set(map(_active, a))):
        rows = [word for word in a if _active(word) == pattern]
        # Each atom map must take every row of this type into the second
        # population. Distinct words with equal weights map injectively.
        constraints[pattern] = set.intersection(
            *(set().union(*(table[x, y] for y in b)) for x in rows)
        )
    return constraints


def _path_test(a, b, table):
    constraints = list(_constraints(a, b, table).values())
    assert len(constraints) == 11 and not set.intersection(*constraints)
    for i in range(len(constraints)):
        assert len(set.intersection(*(constraints[:i] + constraints[i + 1 :]))) == 1
    print("No common map for the 11 path patterns. Each deletion leaves exactly one.")


def _triple_test(folder, write, maps, path_reference):
    """Test all A-to-B correspondences and find the first empty intersection."""
    for name, triples in TRIPLES.items():
        a, b = (
            _records(folder, f"{name}-{side}", _rows(triples, side), write)
            for side in ("a", "b")
        )
        for records in (a, b):
            assert _graph(next(iter(records.values()))) == _graph(path_reference)
        table = _pairs(maps, a, b, cross_only=True)
        observed = _constraints(a, b, table)
        allowed = {}
        for triple in triples:
            mask = sum(1 << (int(site) - 1) for site in triple)
            allowed[triple] = observed[mask]
            assert allowed[triple] == {
                g
                for g in maps.values()
                if (mask & g).bit_count() % 2 == (triple == "127")
            }
        witness = next(
            subset
            for k in range(1, len(triples) + 1)
            for subset in combinations(triples, k)
            if not set.intersection(*(allowed[t] for t in subset))
        )
        assert len(witness) == {"yes": 6, "no": 8, "late": 6}[name]
        # Count ordered incompatible tuples from support intersections.
        # Each fixed support of size j has j! S(t,j) onto sequences.
        onto = [1] + [0] * len(triples)
        bad = Counter(
            k
            for k in range(1, len(triples) + 1)
            for support in combinations(triples, k)
            if not set.intersection(*(allowed[t] for t in support))
        )
        gaps = []
        for _ in range(8):
            onto = [0] + [j * (onto[j - 1] + onto[j]) for j in range(1, len(onto))]
            gaps.append(sum(onto[k] * count for k, count in bad.items()))
        assert gaps[:5] == [0] * 5
        base = 0 if name == "no" else 1
        # Inclusion-exclusion counts all tuples containing a given six-set.
        assert gaps[5:7] == [720 * base, 30240 * base]
        expected = sum((-1) ** i * comb(6, i) * (9 - i) ** 8 for i in range(7))
        assert gaps[7] == base * expected + (name != "yes") * 40320
        print(
            name,
            "shortest incompatible set of triples:",
            *witness,
            "separating tuples at 6,7,8:",
            *gaps[5:],
        )


def _active_orbit(records, maps, path_reference):
    """Match the all-zero record to each fully active state on the path graph."""
    origin = records["0" * 10]
    assert _graph(origin) == _graph(path_reference)
    used = set()
    for word, target in records.items():
        # Atom swap i is bit i, so the leftmost letter is least significant.
        expected = int(word[::-1], 2)
        assert _matches(origin, target, maps) == {expected}, word
        used.add(expected)
    # The reference has trivial stabilizer. Compose the inverse reference
    # map for x with the forward map for y to obtain the unique x-to-y map.
    assert len(records) == len(used) == len(maps) == 1024
    print("active10: one isomer, 1024 reference matches, each graph map used once.")


def main() -> None:
    """Verify the four-site inventory and the ten-site populations."""
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-dir", type=Path)
    mode.add_argument("--read-dir", type=Path)
    args = parser.parse_args()
    folder = args.write_dir or args.read_dir
    write = args.write_dir is not None
    if write:
        folder.mkdir(parents=True, exist_ok=True)
    for r in (4, 10):
        reference = _molecule("-" * r)
        assert rdMolDescriptors.CalcMolFormula(reference) == FORMULAS[r]
        maps = _maps(reference, r)
        _negative(r, maps)
        if r == 4:
            for name, alphabet in (("twin4", "-01"), ("active4", "01")):
                words = ["".join(row) for row in product(alphabet, repeat=r)]
                _pairs(maps, _records(folder, name, words, write))
        else:
            a = _records(folder, "APATH", _path(r, "0"), write)
            b = _records(folder, "BPATH", _path(r, "1"), write)
            table = _pairs(maps, a, b)
            _path_test(a, b, table)
            _triple_test(folder, write, maps, next(iter(a.values())))
            words = ["".join(row) for row in product("01", repeat=r)]
            active = _records(folder, "active10", words, write)
            _active_orbit(active, maps, next(iter(a.values())))
    print(f"RDKit {rdBase.rdkitVersion}.")


if __name__ == "__main__":
    main()
