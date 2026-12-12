"""Replay odd-parity polyenes with prescribed tetrahedral methylene angles.

Every atom position depends on at most one binary tether. Pair minima are
therefore computed over all compatible local choices, each of which extends to
a whole ring. The hydrogen model uses ideal angles and fixed 1.08 Å vinyl,
1.09 Å methylene C–H distances. Its cutoffs are illustrative geometric tests.

Requires Gemmi and RDKit. See check_triene_cif_disorder for the coreCIF fields.
"""

import argparse
import csv
import io
from collections import Counter, defaultdict
from itertools import combinations, product
from math import acos, cos, degrees, dist, pi, sqrt
from pathlib import Path
from typing import NamedTuple

import gemmi
from check_closed_tether_angle import add, dot, scale, sub
from check_triene_cif_disorder import (
    H,
    chemistry,
    coordinate_choices,
    decoded,
    header,
    identifier,
    site_row,
)
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
FRAMES = ROOT / "docs/papers/data/tetrahedral-tethers/frames.tsv"
SIZES = (10, 11, 12, 14, 16, 20)
TOL = 2e-7
SIGNS = (1, -1)


class Site(NamedTuple):
    """A location controlled by a tether, or fixed (tether -1, sign 0)."""

    tether: int
    sign: int
    xyz: tuple[float, float, float]


def read_frames(path):
    rows = defaultdict(list)
    with path.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            n = int(row["alkenes"])
            assert int(row["axis"]) == len(rows[n]) + 1
            rows[n].append(
                tuple(tuple(float(row[k + s]) for s in "xyz") for k in "uvD")
            )
    assert set(rows) == set(SIZES)
    for n, items in sorted(rows.items()):
        assert len(items) == n
        yield n, tuple(zip(*items, strict=True))


def frame_sites(u, v, d):
    """Integrate three n-by-3 arrays (axes, normals, midpoint displacements)."""
    n = len(u)
    origin = (0.0, 0.0, 0.0)
    sites = []
    for i, (axis, normal, shift) in enumerate(zip(u, v, d, strict=True)):
        assert abs(dot(axis, axis) - 1) < 1e-10
        assert abs(dot(normal, normal) - 1) < 1e-10
        assert abs(dot(axis, normal)) < 1e-10
        for k, offset in enumerate((0, 0.75, 2.09, 2.84)):
            base = add(origin, scale(axis, offset))
            if k in (1, 2):
                sites.append((Site(-1, 0, base),))
            else:
                tether = (i - 1) % n if k == 0 else i
                # Antiperiodic closure reverses the normal at the final junction.
                height = -H if i == k == 0 else H
                sites.append(
                    tuple(
                        Site(tether, s, add(base, scale(normal, s * height)))
                        for s in SIGNS
                    )
                )
        origin = add(add(origin, scale(axis, 2.84)), shift)
    assert dist(origin, (0, 0, 0)) < 1e-10
    return sites


def cif_text(u, v, d):
    n = len(u)
    lines = header(n, "tetrahedral")
    lines.insert(2, "# Numerical carbon geometry. H counts are implicit.")
    for i, options in enumerate(frame_sites(u, v, d)):
        for tether, sign, xyz in options:
            suffix = {0: "", 1: "A", -1: "B"}[sign]
            group = {0: ".", 1: "1", -1: "2"}[sign]
            assembly = "." if tether < 0 else f"T{tether + 1}"
            lines.append(
                site_row(
                    i,
                    f"C{i + 1}{suffix}",
                    xyz,
                    n * 12,
                    1 / len(options),
                    assembly,
                    group,
                )
            )
    return "\n".join(lines) + "\n"


def read_sites(block, frames):
    """Recover the sign of each alternate site geometrically, allowing local renaming."""
    n = len(frames[0])
    source = frame_sites(*frames)
    cell = gemmi.make_small_structure_from_block(block).cell
    entries = [[] for _ in source]
    groups = {}
    assemblies = {}
    labels = set()
    for label, number, x, y, z, occupancy, assembly, group in block.find(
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
    ):
        label = identifier(label)
        assembly = identifier(assembly, fixed=True)
        group = identifier(group, fixed=True)
        assert label not in labels
        labels.add(label)
        i = int(number) - 1
        assert 0 <= i < 4 * n
        point = cell.orthogonalize(gemmi.Fractional(float(x), float(y), float(z)))
        xyz = tuple(point)
        (match,) = [s for s in source[i] if dist(add(s.xyz, (6 * n,) * 3), xyz) < TOL]
        assert float(occupancy) == 1 / len(source[i])
        if match.sign:
            assert group not in (".", "?") and assembly not in (".", "?")
            assert assemblies.setdefault(match.tether, assembly) == assembly
            assert groups.setdefault((match.tether, match.sign), group) == group, (
                "mismatched tether ends"
            )
        else:
            assert assembly == group == "."
        entries[i].append(Site(match.tether, match.sign, xyz))
    assert len(set(assemblies.values())) == n, "shared tether assembly"
    assert all(groups[i, 1] != groups[i, -1] for i in range(n))
    for actual, expected in zip(entries, source, strict=True):
        assert sorted(s.sign for s in actual) == sorted(s.sign for s in expected)
    return entries


def check_group_registration(block, frames):
    """Whole-group renaming is harmless. Swapping just one end breaks a tether."""
    copy = gemmi.cif.read_string(block.as_string()).sole_block()
    table = copy.find("_atom_site_", ["chemical_conn_number", "disorder_group"])
    names = {identifier(row[1]) for row in table if int(row[0]) == 4}
    a, b = names
    swapped = {a: b, b: a}
    for row in table:
        if int(row[0]) in (4, 5):
            row[1] = gemmi.cif.quote(swapped[identifier(row[1])])
    assert read_sites(copy, frames) == read_sites(block, frames)
    for row in table:
        if int(row[0]) == 5:
            row[1] = gemmi.cif.quote(swapped[identifier(row[1])])
    try:
        read_sites(copy, frames)
    except AssertionError as error:
        assert str(error) == "mismatched tether ends"
    else:
        raise AssertionError("One-ended group swap accepted")
    # Quoting a name does not create a new assembly.
    merged = gemmi.cif.read_string(block.as_string()).sole_block()
    table = merged.find("_atom_site_", ["chemical_conn_number", "disorder_assembly"])
    first = next(identifier(row[1]) for row in table if int(row[0]) == 4)
    for row in table:
        if int(row[0]) in (8, 9):
            row[1] = f"'{first}'"
    assert sum(1 for _ in coordinate_choices(merged)) == 2 ** (len(frames[0]) - 1)
    try:
        read_sites(merged, frames)
    except AssertionError as error:
        assert str(error) == "shared tether assembly"
    else:
        raise AssertionError("Quoted duplicate assembly accepted")


def unit(v):
    return scale(v, 1 / sqrt(dot(v, v)))


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def local_geometry(sites):
    """Check every local setting and explicitly complete the C–H directions."""
    hydrogens = []
    size = len(sites)
    for i, center in enumerate(sites):
        trigonal = i % 4 in (1, 2)
        options = [[] for _ in range(1 if trigonal else 2)]
        for left, here, right in product(sites[i - 1], center, sites[(i + 1) % size]):
            active = {(s.tether, s.sign) for s in (left, here, right) if s.sign}
            if len(active) != 1:
                continue
            ((tether, sign),) = active
            assert abs(dist(here.xyz, right.xyz) - (1.34 if i % 4 == 1 else 1.5)) < TOL
            a = unit(sub(left.xyz, here.xyz))
            b = unit(sub(right.xyz, here.xyz))
            assert abs(dot(a, b) + (1 / 2 if trigonal else 1 / 3)) < TOL
            if trigonal:
                directions = [scale(add(a, b), -1)]
                length = 1.08
            else:
                perpendicular = unit(cross(a, b))
                directions = [
                    add(scale(add(a, b), -0.5), scale(perpendicular, s * sqrt(2 / 3)))
                    for s in SIGNS
                ]
                length = 1.09
            for vec in directions:
                assert abs(dot(vec, vec) - 1) < TOL
            for x, y in combinations([a, b, *directions], 2):
                assert abs(dot(x, y) + (1 / 2 if trigonal else 1 / 3)) < TOL
            for choices, vec in zip(options, directions, strict=True):
                choices.append(Site(tether, sign, add(here.xyz, scale(vec, length))))
        for choices in options:
            assert sorted(s.sign for s in choices) == [-1, 1]
            assert choices[0].tether == choices[1].tether
            hydrogens.append((i, choices))
    assert len(hydrogens) == 6 * (size // 4)
    return hydrogens


def predicted(signs):
    return "".join(
        "E" if right != (-signs[-1] if i == 0 else signs[i - 1]) else "Z"
        for i, right in enumerate(signs)
    )


def sign_string(signs):
    return "".join("+" if s == 1 else "-" for s in signs)


def check_words(block, sites, graph):
    n = len(sites) // 4
    # At every alkene both flanks vary independently. Check the four local
    # combinations directly against perpendicular components in its own plane.
    for i in range(n):
        left, (a,), (b,), right = sites[4 * i : 4 * i + 4]
        axis = unit(sub(b.xyz, a.xyz))
        for p, q in product(left, right):
            dl, dr = sub(p.xyz, a.xyz), sub(q.xyz, b.xyz)
            x, y = (
                sub(dl, scale(axis, dot(dl, axis))),
                sub(dr, scale(axis, dot(dr, axis))),
            )
            orientation = p.sign * q.sign * (-1 if i == 0 else 1)
            assert abs(dot(x, y) / H**2 - orientation) < TOL

    if n <= 12:
        lookup = {
            (i, s.xyz): s.sign for i, options in enumerate(sites) for s in options
        }
        reads = {}
        for points, word in decoded(block):
            signs = tuple(lookup[i, points[i]] for i in range(3, 4 * n, 4))
            assert signs not in reads and word == predicted(signs)
            reads[signs] = word
        counts = Counter(reads.values())
        assert len(reads) == 2**n and len(counts) == 2 ** (n - 1)
        assert set(counts.values()) == {2} and all(w.count("E") % 2 for w in counts)
        return reads

    # Four whole-ring controls cover every local two-tether state for even n.
    assert n % 2 == 0
    reads = {}
    for pair in product(SIGNS, repeat=2):
        signs = pair * (n // 2)
        mol = Chem.Mol(graph)
        pose = Chem.Conformer(4 * n)
        pose.Set3D(True)
        for i, options in enumerate(sites):
            (point,) = [
                s.xyz for s in options if not s.sign or signs[s.tether] == s.sign
            ]
            pose.SetAtomPosition(i, point)
        mol.AddConformer(pose)
        Chem.AssignStereochemistryFrom3D(mol)
        rdCIPLabeler.AssignCIPLabels(mol)
        word = "".join(
            mol.GetBondBetweenAtoms(i, i + 1).GetProp("_CIPCode")
            for i in range(1, 4 * n, 4)
        )
        assert word == predicted(signs)
        reads[signs] = word
    return reads


def compatible(a, b):
    return a.tether != b.tether or a.sign == b.sign


def separation(i, j, size):
    return min(abs(i - j), size - abs(i - j))


def carbon_contacts(sites):
    contacts = []
    size = len(sites)
    for i, j in combinations(range(size), 2):
        k = separation(i, j, size)
        if k >= 3:
            for p, q in product(sites[i], sites[j]):
                if compatible(p, q):
                    contacts.append((dist(p.xyz, q.xyz), i, j, k))
    minimum, i, j, k = min(contacts)
    assert k == 3 and i % 4 in (1, 2) and j % 4 in (1, 2)
    start = i if j == i + 3 else j
    assert start % 4 == 2
    # This is the dihedral about the saturated tether bond B–P–Q–A.
    # Both signs give the same cosine because the fixed endpoints coincide.
    for s in SIGNS:
        points = []
        for r in range(start, start + 4):
            (p,) = [x.xyz for x in sites[r % size] if x.sign in (0, s)]
            points.append(p)
        b, p, q, a = points
        axis = unit(sub(q, p))
        x, y = sub(b, p), sub(a, q)
        cosine = dot(
            unit(sub(x, scale(axis, dot(x, axis)))),
            unit(sub(y, scale(axis, dot(y, axis)))),
        )
        assert abs(minimum**2 - (41 / 4 - 4 * cosine)) < 2e-6
    return (
        minimum,
        i + 1,
        j + 1,
        degrees(acos(cosine)),
        min(d for d, _, _, k in contacts if k >= 4),
    )


def hydrogen_contacts(sites, hydrogens):
    """Every candidate pair depends on at most two bits, including H···H pairs."""
    minima = {}
    for (i, left), (j, right) in combinations(hydrogens, 2):
        # Each H is one graph edge beyond the attached carbon.
        if separation(i, j, len(sites)) + 2 < 4:
            continue
        for p, q in product(left, right):
            if compatible(p, q):
                key = tuple(sorted(((p.tether, p.sign), (q.tether, q.sign))))
                row = dist(p.xyz, q.xyz), i + 1, j + 1
                if key not in minima or row < minima[key]:
                    minima[key] = row
    return minima


def vinyl_ceiling(sites, hydrogens):
    """A pair of vinyl hydrogens five bonds apart obstructs both tether signs."""
    vinyl = {i: options for i, options in hydrogens if i % 4 in (1, 2)}
    bound = sqrt(2.6784 + 0.0784 * (0.75 + sqrt(4.3125)) ** 2)
    contacts = []
    turns = []
    for i in range(2, len(sites), 4):
        j = (i + 3) % len(sites)
        r = dist(sites[i][0].xyz, sites[j][0].xyz)
        direction = unit(sub(sites[j][0].xyz, sites[i][0].xyz))
        for u, v in ((i - 1, i), (j, j + 1)):
            axis = unit(sub(sites[v][0].xyz, sites[u][0].xyz))
            cosine = dot(direction, axis)
            assert abs(cosine - (r * r - 3.75) / (1.5 * r)) < TOL
            turns.append(acos(min(1.0, max(-1.0, cosine))))
        ceiling = sqrt(2.6784 + 0.0784 * r * r)
        for sign in SIGNS:
            (a,) = [s for s in vinyl[i] if s.sign == sign]
            (b,) = [s for s in vinyl[j] if s.sign == sign]
            assert compatible(a, b)
            assert abs(dist(a.xyz, b.xyz) - ceiling) < TOL
        assert ceiling <= bound + TOL
        contacts.append((ceiling, i + 1, j + 1))
    assert sum(turns) >= 2 * pi - TOL
    projected = 0.75 * cos(pi / len(contacts))
    limit = projected + sqrt(projected**2 + 3.75)
    assert min(contacts)[0] <= sqrt(2.6784 + 0.0784 * limit**2) + TOL
    return min(contacts), sum(hh < 1.8 for hh, _, _ in contacts)


def z_flanks(n, hydrogens):
    """Four H pairs across the two CH2 groups flanking each Z alkene."""
    groups = defaultdict(list)
    for i, options in hydrogens:
        if i % 4 in (0, 3):
            for site in options:
                groups[i, site.sign].append(site)
    contacts = {}
    for i in range(n):
        for right in SIGNS:
            left = -right if i == 0 else right
            a, b = 4 * i, 4 * i + 3
            pairs = list(product(groups[a, left], groups[b, right]))
            assert len(pairs) == 4
            distance = min(dist(p.xyz, q.xyz) for p, q in pairs)
            key = tuple(sorted((((i - 1) % n, left), (i, right))))
            contacts[key] = distance, a + 1, b + 1
    assert len(contacts) == 2 * n
    return contacts


def assignment_masks(n):
    # Bit r represents one complete assignment r, with tether i negative
    # precisely when digit i of r is set. Build columns by periodic doubling.
    full = (1 << (1 << n)) - 1
    columns = {}
    for i in range(n):
        step = 1 << i
        positive = (1 << step) - 1
        while 2 * step < (1 << n):
            positive |= positive << (2 * step)
            step *= 2
        columns[i, 1] = positive
        columns[i, -1] = full ^ positive
    return full, columns


def filtered_words(n, minima, reads, ceiling=None):
    full, cols = assignment_masks(n)
    allowed = reflected = full
    events = sorted((row[0], key) for key, row in minima.items())
    position = 0
    # Check that the universal-per-tether obstruction is attained for each
    # snapshot to the precision of the rounded CIF, with a surviving lift.
    cutoffs = [1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0, 2.2, 2.4]
    if ceiling is not None:
        cutoffs.extend([ceiling - TOL, ceiling + TOL])
    for cutoff in sorted(cutoffs):
        while position < len(events) and events[position][0] < cutoff:
            _, ((i, s), (j, t)) = events[position]
            allowed &= ~(cols[i, s] & cols[j, t])
            reflected &= ~(cols[i, -s] & cols[j, -t])
            position += 1
        # A word has two complementary lifts. Its shadow in the union has
        # exactly two assignments, even if only one passes the distance test.
        count = (allowed | reflected).bit_count() // 2
        if n <= 12:
            accepted = {
                word
                for signs, word in reads.items()
                if all(
                    signs[i] != s or signs[j] != t
                    for _, ((i, s), (j, t)) in events[:position]
                )
            }
            assert len(accepted) == count
        if ceiling is not None and cutoff == ceiling - TOL:
            assert allowed
        elif ceiling is not None and cutoff == ceiling + TOL:
            assert not allowed
        else:
            yield n, f"{cutoff:.1f}", allowed.bit_count(), count


def full_projections(allowed, tests, width, start=0):
    """Check each E/Z input on every subset of this width using bit sets."""
    checked = 0
    for i in range(start, len(tests) - width + 1):
        for matching in tests[i]:
            selected = allowed & matching
            assert selected
            if width == 1:
                checked += 1
            else:
                checked += full_projections(selected, tests, width - 1, i + 1)
    return checked


def contact_obstruction(n, minima, reads, cutoff):
    """Two disjoint contact events lose exactly 1/8 of the odd word space."""
    full, columns = assignment_masks(n)
    events = sorted((row[0], key) for key, row in minima.items())
    assert events[1][0] < cutoff < events[2][0]
    forbidden = [key for _, key in events[:2]]
    assert len({i for key in forbidden for i, _ in key}) == 4
    allowed = reflected = full
    endpoints = []
    for (i, a), (j, b) in forbidden:
        # None of the selected examples uses the reversed junction.
        assert j == i + 1 and a == b
        endpoints.append(j)
        allowed &= ~(columns[i, a] & columns[j, b])
        reflected &= ~(columns[i, -a] & columns[j, -b])
    missed = full & ~(allowed | reflected)
    assert allowed.bit_count() == 9 * 2 ** (n - 4)
    assert missed.bit_count() == 2 ** (n - 3)
    if n <= 12:
        observed = {
            w
            for signs, w in reads.items()
            if all(signs[i] != a or signs[j] != b for (i, a), (j, b) in forbidden)
        }
        assert len(observed) == 7 * 2 ** (n - 4)

    # Each position partitions all sign assignments into Z and E readings.
    tests = []
    for i in range(n):
        e = columns[(i - 1) % n, 1] ^ columns[i, 1]
        if i == 0:
            e ^= full
        tests.append((e ^ full, e))
    a, b = sorted(endpoints)
    arc = list(range(a, b + 1))
    other = list(range(b, n)) + list(range(a + 1))
    measured = min((arc, other), key=len)
    width = len(measured)
    checked = full_projections(allowed, tests, width - 1)

    # Take the first excluded lift and restrict it to the shorter arc.
    bit = missed & -missed
    pattern = ["?"] * n
    compatible_lifts = full
    for i in measured:
        e = bool(tests[i][1] & bit)
        compatible_lifts &= tests[i][e]
        pattern[i] = "E" if e else "Z"
    assert compatible_lifts & bit and not compatible_lifts & allowed

    # The three independent parity tests are the two endpoint Z readings
    # and the relative orientation that makes the two forbidden lifts opposite.
    cross = columns[a, 1] ^ columns[b, 1]
    condition = cross if cross & bit else full ^ cross
    assert missed == tests[a][0] & tests[b][0] & condition
    return (
        n,
        f"{cutoff:.3f}",
        a + 1,
        b + 1,
        allowed.bit_count(),
        (allowed | reflected).bit_count() // 2,
        width,
        checked,
        "".join(pattern),
    )


def table(path, rows, write):
    stream = io.StringIO()
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(rows)
    if write:
        path.write_text(stream.getvalue(), encoding="utf-8")
    assert path.read_text(encoding="utf-8") == stream.getvalue(), path


def replay(directory, write):
    if write:
        directory.mkdir(parents=True, exist_ok=True)
    summary = [
        (
            "alkenes",
            "RDKit_poses",
            "implied_odd_words",
            "min_CC_3plus_A",
            "carbon_i",
            "carbon_j",
            "abs_torsion_deg",
            "min_CC_4plus_A",
            "min_HH_4plus_A",
            "max_of_min_HH_4plus_A",
            "tethers_below_1.8_A",
        )
    ]
    pairs = [
        (
            "alkenes",
            "tether_i",
            "sign_i",
            "tether_j",
            "sign_j",
            "min_HH_4plus_A",
            "attached_carbon_1",
            "attached_carbon_2",
        )
    ]
    thresholds = [
        ("alkenes", "min_HH_4plus_A", "accepted_poses", "accepted_indexed_words")
    ]
    z_thresholds = [
        ("alkenes", "min_HH_across_Z_A", "accepted_poses", "accepted_indexed_words")
    ]
    z_pairs = [("alkenes", "alkene", "right_tether_sign", "min_HH_across_Z_A")]
    cutoffs = {10: 1.550, 11: 1.427, 12: 1.439, 14: 1.437, 16: 1.458}
    obstructions = [
        (
            "alkenes",
            "min_HH_4plus_A",
            "Z_endpoint_a",
            "Z_endpoint_b",
            "accepted_poses",
            "accepted_indexed_words",
            "minimum_width",
            "accepted_patterns_one_site_shorter",
            "excluded_pattern",
        )
    ]
    for n, frames in read_frames(FRAMES):
        path = directory / f"tetrahedral-{n}.cif"
        if write:
            path.write_text(cif_text(*frames), encoding="ascii")
        block = gemmi.cif.read_file(str(path)).sole_block()
        graph = chemistry(block)
        assert graph.GetNumAtoms() == 4 * n
        sites = read_sites(block, frames)
        if n == 10:
            original = gemmi.cif.read_string(cif_text(*frames)).sole_block()
            check_group_registration(original, frames)
        hydrogens = local_geometry(sites)
        reads = check_words(block, sites, graph)
        if n <= 12:
            records = [("tether_signs", "indexed_EZ")]
            records.extend(
                (sign_string(signs), w) for signs, w in sorted(reads.items())
            )
            table(directory / f"readback-{n}.tsv", records, write)
        cc, i, j, torsion, cc4 = carbon_contacts(sites)
        minima = hydrogen_contacts(sites, hydrogens)
        for ((x, s), (y, t)), (distance, a, b) in sorted(minima.items()):
            pairs.append((n, x + 1, s, y + 1, t, f"{distance:.7f}", a, b))
        if n in cutoffs:
            obstructions.append(contact_obstruction(n, minima, reads, cutoffs[n]))
        (ceiling, a, b), blocked = vinyl_ceiling(sites, hydrogens)
        assert {a, b} == {i, j} and 1.7 + TOL < ceiling < 1.8 - TOL
        if n == 11:
            all_e = [signs for signs, word in reads.items() if set(word) == {"E"}]
            assert len(all_e) == 2
            for signs in all_e:
                closest = min(
                    row
                    for ((x, s), (y, t)), row in minima.items()
                    if signs[x] == s and signs[y] == t
                )
                assert abs(closest[0] - ceiling) < TOL and closest[1:] == (39, 42)
        thresholds.extend(filtered_words(n, minima, reads, ceiling))
        across_z = z_flanks(n, hydrogens)
        z_thresholds.extend(filtered_words(n, across_z, reads))
        for pair, (distance, a, _) in sorted(across_z.items()):
            axis = (a - 1) // 4
            z_pairs.append((n, axis + 1, dict(pair)[axis], f"{distance:.7f}"))
        hh = min(minima.values())[0]
        summary.append(
            (
                n,
                len(reads),
                2 ** (n - 1),
                f"{cc:.7f}",
                i,
                j,
                f"{torsion:.6f}",
                f"{cc4:.7f}",
                f"{hh:.7f}",
                f"{ceiling:.7f}",
                blocked,
            )
        )
        print(
            f"{n} axes, {len(reads)} RDKit poses; C···C minima {cc:.6f} / {cc4:.6f} Å; "
            f"nearest H···H (≥4 bonds) {hh:.6f} Å.",
            flush=True,
        )
    table(directory / "contact-obstructions.tsv", obstructions, write)
    table(directory / "contacts.tsv", summary, write)
    table(directory / "hydrogen-pairs.tsv", pairs, write)
    table(directory / "hydrogen-cutoffs.tsv", thresholds, write)
    table(directory / "across-z-cutoffs.tsv", z_thresholds, write)
    table(directory / "across-z-pairs.tsv", z_pairs, write)
    print(f"Gemmi {gemmi.__version__}, RDKit {rdBase.rdkitVersion}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path, help="write the CIFs and readback tables")
    mode.add_argument("--read-dir", type=Path, help="verify all saved files")
    args = parser.parse_args()
    replay(args.export or args.read_dir, args.export is not None)
