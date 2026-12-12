"""Write and resolve a synthetic coreCIF positional-disorder model of E/Z parity.

Requires Gemmi and RDKit. Chemical connectivity numbers register the 4n ring
carbons. The two saturated carbons of each tether occupy one disorder group
together, while different disorder assemblies are independently selectable.
coreCIF 2.4.5 defines the assembly, group and chemical-connection pointer at
https://www.iucr.org/__data/iucr/cifdic_html/1/cif_core.dic/index.html .
"""

import argparse
from collections import Counter, defaultdict
from itertools import product
from math import cos, dist, pi, sin, sqrt
from pathlib import Path

import gemmi
from check_triene_coordinate_record import signs, source_coordinates, test_reports
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolTransforms

H = 0.75 * sqrt(3)


def projection(n):
    # Equiangular polygon with alternating long and short sides. The C=C
    # occupies the central 1.34 Å of each long side.
    xy = []
    x = y = 0.0
    for side in range(2 * n):
        heading = side * pi / n
        for length in (0.75, 1.34, 0.75) if side % 2 == 0 else (1.50,):
            xy.append((x, y))
            x += length * cos(heading)
            y += length * sin(heading)
    assert dist((0, 0), (x, y)) < 1e-8
    return xy


def header(n, mode, *, stride=4):
    assert stride >= 4 and stride % 2 == 0
    size = stride * n
    cell = 3 * size
    first = stride // 2 - 1
    lines = [
        f"data_polyene_{n}_{mode}",
        "# Synthetic coordinate model. Cell and occupancies are illustrative.",
        "_audit_creation_method 'Calculated idealized coordinates'",
        f"_chemical_formula_sum 'C{size} H{2 * (size - n)}'",
        "_space_group_name_H-M_alt 'P 1'",
        "_space_group_symop_operation_xyz x,y,z",
        *(f"_cell_length_{axis} {cell}" for axis in "abc"),
        *(f"_cell_angle_{angle} 90" for angle in ("alpha", "beta", "gamma")),
        "loop_",
        "_atom_type_symbol",
        "C",
        "loop_",
        "_chemical_conn_atom_number",
        "_chemical_conn_atom_type_symbol",
        "_chemical_conn_atom_NH",
    ]
    for i in range(size):
        lines.append(f"{i + 1} C {1 if i % stride in (first, first + 1) else 2}")
    lines.extend(
        [
            "loop_",
            "_chemical_conn_bond_atom_1",
            "_chemical_conn_bond_atom_2",
            "_chemical_conn_bond_type",
        ]
    )
    for i in range(size):
        lines.append(
            f"{i + 1} {(i + 1) % size + 1} {'doub' if i % stride == first else 'sing'}"
        )
    lines.extend(
        [
            "loop_",
            "_atom_site_label",
            "_atom_site_type_symbol",
            "_atom_site_chemical_conn_number",
            "_atom_site_fract_x",
            "_atom_site_fract_y",
            "_atom_site_fract_z",
            "_atom_site_occupancy",
            "_atom_site_disorder_assembly",
            "_atom_site_disorder_group",
        ]
    )
    return lines


def site_row(i, label, xyz, cell, occupancy, assembly, group):
    point = " ".join(f"{0.5 + v / cell:.10f}" for v in xyz)
    return f"{label} C {i + 1} {point} {occupancy:.12g} {assembly} {group}"


def cif_text(n, mode):
    if n < 3 or mode not in {"paired", "pinned", "split"}:
        raise ValueError(
            "Expected at least three alkene sites and a supported disorder model"
        )
    xy = projection(n)
    lines = header(n, mode)
    for i, (x, y) in enumerate(xy):
        tether = ((i + 1) // 4) % n
        if i % 4 in (1, 2):
            states = [(0, ".", ".")]
        elif mode == "pinned" and tether == 0:
            states = [(1, ".", ".")]
        else:
            assembly = "Separated" if mode == "split" and i == 0 else f"T{tether + 1}"
            states = [(1, assembly, "1"), (-1, assembly, "2")]
        for sign, assembly, group in states:
            suffix = "" if len(states) == 1 else ("A" if sign == 1 else "B")
            lines.append(
                site_row(
                    i,
                    f"C{i + 1}{suffix}",
                    (x, y, sign * H),
                    12 * n,
                    1 / len(states),
                    assembly,
                    group,
                )
            )
    return "\n".join(lines) + "\n"


def archive_cif(poses):
    lines = header(3, "archive")
    for i, positions in enumerate(zip(*poses, strict=True)):
        if len(set(positions)) == 1:
            lines.append(site_row(i, f"C{i + 1}", positions[0], 36, 1, ".", "."))
        else:
            for j, point in enumerate(positions, 1):
                lines.append(
                    site_row(i, f"C{i + 1}P{j}", point, 36, 1 / len(poses), "P", j)
                )
    return "\n".join(lines) + "\n"


def chemistry(block, *, stride=4):
    atom_rows = block.find("_chemical_conn_atom_", ["number", "type_symbol", "NH"])
    atoms = {int(number): (element, int(h)) for number, element, h in atom_rows}
    size = len(atom_rows)
    assert stride >= 4 and stride % 2 == 0
    assert size >= 2 * stride and size % stride == 0
    first = stride // 2 - 1
    assert atoms == {
        i + 1: ("C", 1 if i % stride in (first, first + 1) else 2) for i in range(size)
    }, "wrong registered atom table"
    bond_rows = block.find("_chemical_conn_bond_", ["atom_1", "atom_2", "type"])
    expected_bonds = {
        (
            frozenset((i + 1, (i + 1) % size + 1)),
            "doub" if i % stride == first else "sing",
        )
        for i in range(size)
    }
    assert (
        len(bond_rows) == size
        and {(frozenset((int(i), int(j))), order) for i, j, order in bond_rows}
        == expected_bonds
    ), "wrong registered bond table"
    site_rows = block.find(
        "_atom_site_", ["label", "type_symbol", "chemical_conn_number"]
    )
    assert len(site_rows) >= size, "missing atom-site registration"
    for _, element, number in site_rows:
        assert element == atoms[int(number)][0], (
            "site element disagrees with connectivity"
        )

    mol = Chem.RWMol()
    for i in sorted(atoms):
        assert mol.AddAtom(Chem.Atom(atoms[i][0])) == i - 1
    for i, j, order in bond_rows:
        mol.AddBond(
            int(i) - 1,
            int(j) - 1,
            {"sing": Chem.BondType.SINGLE, "doub": Chem.BondType.DOUBLE}[order],
        )
    graph = mol.GetMol()
    Chem.SanitizeMol(graph)
    assert all(
        graph.GetAtomWithIdx(i - 1).GetTotalNumHs() == h for i, (_, h) in atoms.items()
    )
    return graph


def identifier(token, *, fixed=False):
    """Unquote a CIF identifier. Only a bare period can indicate a fixed site."""
    if fixed and token == ".":
        return token
    name = gemmi.cif.as_string(token)
    assert name not in ("", ".", "?"), "unresolved CIF identifier"
    return name


def coordinate_choices(block, synchronize_group_ids=False):
    cell = gemmi.UnitCell(
        *(
            float(block.find_value("_cell_" + tag))
            for tag in (
                "length_a",
                "length_b",
                "length_c",
                "angle_alpha",
                "angle_beta",
                "angle_gamma",
            )
        )
    )
    fixed = {}
    groups = defaultdict(lambda: defaultdict(dict))
    occupancy = {}
    labels = set()
    table = block.find(
        "_atom_site_",
        [
            "label",
            "chemical_conn_number",
            "fract_x",
            "fract_y",
            "fract_z",
            "occupancy",
            "disorder_assembly",
            "disorder_group",
        ],
    )
    for label, number, x, y, z, occ, assembly, group in table:
        label = identifier(label)
        assembly = identifier(assembly, fixed=True)
        group = identifier(group, fixed=True)
        assert label not in labels
        labels.add(label)
        point = cell.orthogonalize(gemmi.Fractional(float(x), float(y), float(z)))
        if assembly == ".":
            assert group == "." and float(occ) == 1
            sites = fixed
        else:
            assert group != "." and 0 < float(occ) <= 1
            assert occupancy.setdefault((assembly, group), float(occ)) == float(occ)
            sites = groups[assembly][group]
        i = int(number) - 1
        assert i not in sites
        sites[i] = (point.x, point.y, point.z)
    for name, assembly in groups.items():
        assert (
            len(assembly) >= 2 and len({frozenset(s) for s in assembly.values()}) == 1
        )
        assert abs(sum(occupancy[name, g] for g in assembly) - 1) < 1e-8
    for choices in product(*(assembly.items() for assembly in groups.values())):
        # Deliberately incorrect reader control: interpret local IDs as global.
        if synchronize_group_ids and len({group for group, _ in choices}) != 1:
            continue
        coords = fixed.copy()
        for _, choice in choices:
            assert coords.keys().isdisjoint(choice)
            coords.update(choice)
        yield coords


def decoded(block, angle_tolerance=1e-5, *, synchronize_group_ids=False, stride=4):
    graph = chemistry(block, stride=stride)
    size = graph.GetNumAtoms()
    assert graph.GetNumBonds() == size
    for coords in coordinate_choices(block, synchronize_group_ids):
        assert set(coords) == set(range(size))
        mol = Chem.Mol(graph)
        conf = Chem.Conformer(size)
        conf.Set3D(True)
        for i, point in coords.items():
            conf.SetAtomPosition(i, point)
        mol.AddConformer(conf)
        Chem.AssignStereochemistryFrom3D(mol)
        rdCIPLabeler.AssignCIPLabels(mol)
        letters = []
        for i in range(stride // 2 - 1, size, stride):
            bond = mol.GetBondBetweenAtoms(i, i + 1)
            assert bond.GetBondType() == Chem.BondType.DOUBLE
            angle = abs(rdMolTransforms.GetDihedralDeg(conf, i - 1, i, i + 1, i + 2))
            letter = bond.GetProp("_CIPCode")
            assert abs(angle - {"E": 180, "Z": 0}[letter]) < angle_tolerance
            letters.append(letter)
        yield tuple(coords[i] for i in range(size)), "".join(letters)


def read_configurations(block):
    words = Counter()
    choices = {}
    distances = defaultdict(list)
    for coords, word in decoded(block):
        size = len(coords)
        words[word] += 1
        # Register each tether end by its height relative to that C=C plane.
        # Group identifiers are opaque local names and may be interchanged.
        flanks = []
        for i in range(0, size, 4):
            axis_z = coords[i + 1][2]
            assert abs(coords[i + 2][2] - axis_z) < 1e-6
            pair = tuple(coords[j][2] - axis_z for j in (i, i + 3))
            assert all(abs(abs(z) - H) < 1e-6 for z in pair)
            flanks.append(tuple(z < 0 for z in pair))
        key = tuple(flanks)
        assert key not in choices
        choices[key] = word
        for i in range(size):
            j = (i + 1) % size
            # Only splitting one saturated tether can break an ideal bond length.
            length = dist(coords[i], coords[j])
            if i == size - 1:
                distances[word].append(length)
            else:
                assert abs(length - (1.34 if i % 4 == 1 else 1.50)) < 1e-6
    return words, distances, choices


def check(block, n, mode):
    words, distances, choices = read_configurations(block)
    predicted = {}
    for heights in product((False, True), repeat=n):
        if mode == "pinned" and heights[0]:
            continue
        # In the split control only the first left flank is independent.
        for first in (False, True) if mode == "split" else (heights[0],):
            left = (first, *heights[1:])
            right = (*heights[1:], heights[0])
            key = tuple(zip(left, right, strict=True))
            predicted[key] = "".join("E" if a != b else "Z" for a, b in key)
    assert choices == predicted, (
        "wrong correspondence of tether choices to indexed words"
    )
    expected = {
        "".join(w)
        for w in product("EZ", repeat=n)
        if mode == "split" or w.count("E") % 2 == 0
    }
    assert set(words) == expected
    assert set(words.values()) == {1 if mode == "pinned" else 2}
    for word, lengths in distances.items():
        ideal = 3.00 if word.count("E") % 2 else 1.50
        assert all(abs(length - ideal) < 1e-6 for length in lengths)
    return words


def check_registration_corruptions(block):
    # Rerouting all three saturated bonds retains valence, cycle length and
    # the alkene ligand pairs, yet no longer follows the registered C1–C12 walk.
    rewired = gemmi.cif.read_string(block.as_string()).sole_block()
    replacements = {4: 9, 8: 1, 12: 5}
    for row in rewired.find("_chemical_conn_bond_", ["atom_1", "atom_2"]):
        a, b = int(row[0]), int(row[1])
        if a in replacements and b == a % 12 + 1:
            row[1] = str(replacements[a])
        elif b in replacements and a == b % 12 + 1:
            row[0] = str(replacements[b])
    element_changed = gemmi.cif.read_string(block.as_string()).sole_block()
    element_changed.find_values("_atom_site_type_symbol")[0] = "N"
    for invalid, reason in (
        (rewired, "wrong registered bond table"),
        (element_changed, "site element disagrees with connectivity"),
    ):
        try:
            chemistry(invalid)
        except AssertionError as error:
            assert str(error) == reason
        else:
            raise AssertionError(f"accepted invalid CIF: {reason}")


def anchored(coords):
    return tuple(
        tuple(round(v - start, 4) for v, start in zip(point, coords[0], strict=True))
        for point in coords
    )


def check_archive(block, poses, paired):
    recovered = [(anchored(coords), word) for coords, word in decoded(block, 0.01)]
    assert len(recovered) == len(poses) == len(set(poses)) == 20
    answer = dict(recovered)
    assert set(answer) == set(poses)
    # Compare all 729 signed shoulder conjunctions with independent ring closure.
    test_reports(answer)
    smaller = {(anchored(coords), word) for coords, word in decoded(paired)}
    assert len(smaller) == 8 and smaller < set(recovered)

    def rising_shoulders_two_and_three(rows):
        return Counter(w for coords, w in rows if signs(coords)[1:3] == (1, 1))

    assert rising_shoulders_two_and_three(smaller) == {}
    assert rising_shoulders_two_and_three(recovered) == {"ZZZ": 2, "EZE": 1, "ZEE": 1}

    # Cartesian-independent assemblies have Cartesian pair projections on any
    # two sites in different assemblies. Each internal plateau is duplicated
    # at two atoms, and adjacent plateaus have a non-Cartesian joint support.
    # These pair dependencies connect every varying atom in the archived set.
    assert [i for i in range(12) if len({p[i] for p in poses}) == 1] == [0, 11]
    heights = [tuple(round(p[i][2] / H) for i in range(1, 11, 2)) for p in poses]
    assert len(set(heights)) == 20
    for p, steps in zip(poses, heights, strict=True):
        assert len(signs(p)) == 6
        assert all(round(p[2 * j + 2][2] / H) == h for j, h in enumerate(steps))
    for j, (actual, crossed) in enumerate(((4, 6), (6, 12), (6, 12), (4, 6))):
        pairs = {(h[j], h[j + 1]) for h in heights}
        product_size = len({a for a, _ in pairs}) * len({b for _, b in pairs})
        assert len(pairs) == actual < crossed == product_size
    assert len(block.find_values("_atom_site_label")) == 202
    print(
        "20-group assembly: all 20 archived poses match at four decimal places, "
        "all 729 signed queries agree, and the eight paired-tether poses form an exact anchored subset."
    )
    print(
        "Rising shoulders 2 and 3: no paired-tether pose; archive gives two ZZZ, one EZE and one ZEE."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--export", type=Path, help="write the triene CIF records in this directory"
    )
    parser.add_argument(
        "--read", type=Path, help="recheck the deposited three-assembly triene CIF"
    )
    parser.add_argument(
        "--read-archive", type=Path, help="recheck a deposited 20-group triene CIF"
    )
    parser.add_argument(
        "--read-dir", type=Path, help="read and verify all four deposited triene CIFs"
    )
    args = parser.parse_args()
    if args.read_dir and (args.export or args.read or args.read_archive):
        parser.error("--read-dir selects all four files and must be used on its own")

    def record(mode, contents, override=None):
        filename = f"triene-disorder-{mode}.cif"
        if args.read_dir:
            return gemmi.cif.read_file(str(args.read_dir / filename)).sole_block()
        if args.export:
            args.export.mkdir(parents=True, exist_ok=True)
            path = args.export / filename
            path.write_text(contents, encoding="ascii")
            override = override or path
        if override:
            return gemmi.cif.read_file(str(override)).sole_block()
        return gemmi.cif.read_string(contents).sole_block()

    poses = source_coordinates()
    archive = record("archive", archive_cif(poses), args.read_archive)
    for n in (3, 4, 5, 6):
        counts = {}
        for mode in ("paired", "pinned", "split"):
            text = cif_text(n, mode)
            block = (
                record(mode, text, args.read if mode == "paired" else None)
                if n == 3
                else gemmi.cif.read_string(text).sole_block()
            )
            if n == 3 and mode == "paired":
                check_registration_corruptions(block)
                check_archive(archive, poses, block)
                synchronized = list(decoded(block, synchronize_group_ids=True))
                assert len({coords for coords, _ in synchronized}) == 2
                assert Counter(w for _, w in synchronized) == {"ZZZ": 2}
                print(
                    "Synchronizing local group IDs across assemblies leaves two ZZZ poses."
                )
            counts[mode] = check(block, n, mode)
        print(
            f"{n} alkenes: {len(counts['paired'])} even words, each twice; "
            f"pinned tether gives each once; split tether gives all {len(counts['split'])} words."
        )
    print(f"Gemmi {gemmi.__version__}; RDKit {rdBase.rdkitVersion}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    main()
