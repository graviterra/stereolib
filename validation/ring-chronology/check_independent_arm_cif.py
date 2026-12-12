"""Exchange idealized independent polyene arms and constrained E/Z ensembles.

Gemmi resolves atom positions; we enumerate the declared assembly product,
then RDKit assigns the indexed alkene descriptors from each geometry. For
the unrestricted records we additionally validate each local sign and test
every compatible atom pair with independently reconstructed hydrogens.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import cos, dist, pi, sin, sqrt
from pathlib import Path

import gemmi
from check_closed_tether_angle import add, dot, scale, sub
from check_independent_polyene_arms import (
    ONE,
    SCALE,
    ZERO,
    bracket,
    extend,
    iv,
    sector,
)
from check_short_polyene_arms import small_sector
from check_tetrahedral_tether_cif import cross, unit
from check_triene_cif_disorder import decoded, header, identifier, site_row
from rdkit import rdBase

TOL = 3e-7
STRIDE = 12
FORMS = (1, 2, 4, 3, 5, 6, 7)


def template(n):
    if n < 7:
        return small_sector(n)
    x = Fraction(sin(pi / n))
    m = ((ONE - iv(x) * iv(x)).sqrt(), iv(x), ZERO)
    steps = []
    for i in range(2):
        lo, hi = bracket(i, x)
        assert extend(i, m, iv(lo))[0].hi < 0 < extend(i, m, iv(hi))[0].lo
        for _ in range(55):
            mid = (lo + hi) / 2
            value, _ = extend(i, m, iv(mid))
            assert value.lo > 0 or value.hi < 0
            if value.lo > 0:
                hi = mid
            else:
                lo = mid
        steps.append(extend(i, m, iv((lo + hi) / 2))[1])
    return sector(m, steps)


def base_positions(n):
    """Positions for all arms facing up, relative to the first alkene centre."""

    def middle(p):
        return tuple((x.lo + x.hi) / (2 * SCALE) for x in p)

    here, _, delta = template(n)
    step = middle(delta)
    c, s = cos(2 * pi / n), sin(2 * pi / n)

    def advance(p):
        x, y, z = p
        return add(step, (c * x - s * y, s * x + c * y, z))

    points = [None] * 12
    for j, h, p in here:
        if h == 0:
            points[j] = middle(p)
    for _ in range(n - 1):
        points.extend([advance(p) for p in points[-12:]])
    assert all(
        dist(p, advance(q)) < 1e-10
        for p, q in zip(points[:12], points[-12:], strict=True)
    )
    return points


def parity(x):
    return x.bit_count() % 2


def controls(n, name):
    """One list per arm, each (assembly, signs indexed by local group)."""
    fixed = (None, (0,))
    binary = (0, 1)
    if name == "free":
        return [(i, binary) for i in range(2 * n)]
    if name in ("even", "odd"):
        pairs = []
        for j in range(n):
            pairs.append(((j - 1) % n, (1, 0) if name == "odd" and j == 0 else binary))
            pairs.append((j, binary))
        return pairs
    if name == "uniform":
        assert n == 9
        # Two independent four-way choices are the two differences.
        return [
            (j, tuple(parity(t & mask) for t in range(4))) if group in (j, 2) else fixed
            for group in range(3)
            for mask in (1, 2, 3)
            for j in range(2)
        ]
    if name == "grid":
        assert n == 9
        return [
            (assembly, tuple(parity(t & bit) for t in range(3)))
            for i in range(3)
            for bit in (1, 2, 3)
            for assembly in (i, (i + 1) % 3)
        ]
    assert n == 7
    if name == "simplex":
        return [
            side
            for mask in FORMS
            for side in (
                (0, tuple(parity(t & mask) for t in range(4))) if mask & 3 else fixed,
                (1, binary) if mask & 4 else fixed,
            )
        ]
    if name == "single":
        return [
            side
            for j in range(1, 8)
            for side in ((0, tuple(int(t == j) for t in range(8))), fixed)
        ]
    # Delete one form. Complete it to a dual basis whose sum is the missing
    # form. All remaining forms are singles or pair sums in that basis.
    dropped = int(name.removeprefix("omit")) - 1
    basis = next(
        b for b in combinations(FORMS, 3) if b[0] ^ b[1] ^ b[2] == FORMS[dropped]
    )
    choices = []
    for j, form in enumerate(FORMS):
        if j == dropped:
            choices.extend([fixed, fixed])
        elif form in basis:
            choices.extend([(basis.index(form), binary), fixed])
        else:
            a, b = next(
                (a, b)
                for a, b in combinations(range(3), 2)
                if basis[a] ^ basis[b] == form
            )
            choices.extend([(a, binary), (b, binary)])
    return choices


def variants(entries):
    sizes = {}
    for key, states in entries:
        if key is not None:
            assert sizes.setdefault(key, len(states)) == len(states)
    for settings in product(*(range(size) for size in sizes.values())):
        pick = dict(zip(sizes, settings, strict=True))
        yield tuple(states[pick.get(key, 0)] for key, states in entries)


def word(bits):
    return "".join(
        "E" if x != y else "Z" for x, y in zip(bits[::2], bits[1::2], strict=True)
    )


def target(n, name):
    words = ["".join(w) for w in product("ZE", repeat=n)]
    if name == "free":
        return Counter(dict.fromkeys(words, 2**n))
    if name in ("even", "odd"):
        return Counter({w: 2 for w in words if w.count("E") % 2 == (name == "odd")})
    if name == "single":
        return Counter(w for w in words if w.count("E") <= 1)
    if name == "uniform":
        return Counter(dict.fromkeys(target(n, "grid"), 1))
    if name == "grid":
        result = Counter()
        for a, b in product(range(4), repeat=2):
            labels = (a, b, a ^ b)
            w = "".join("ZE"[parity(v & h)] for v in labels for h in (1, 2, 3))
            result[w] = 4 - len({0, a, b})
        assert sorted(result.values()) == [1] * 6 + [2] * 9 + [3]
        return result
    missing = None if name == "simplex" else int(name.removeprefix("omit")) - 1
    return Counter(
        "".join(
            "Z" if i == missing else "ZE"[parity(t & f)] for i, f in enumerate(FORMS)
        )
        for t in range(8)
    )


def cif(n, name, entries=None):
    lines = header(n, name, stride=STRIDE)
    positions = base_positions(n)
    if entries is None:
        entries = controls(n, name)
    for i, (x, y, z) in enumerate(positions):
        key, states = entries[i // 6] if abs(z) > 1e-10 else (None, (0,))
        for j, bit in enumerate(states, 1):
            label = f"C{i + 1}" if key is None else f"C{i + 1}G{j}"
            assembly = "." if key is None else f"A{key + 1}"
            group = "." if key is None else j
            lines.append(
                site_row(
                    i,
                    label,
                    (x, y, -z if bit else z),
                    36 * n,
                    1 / len(states),
                    assembly,
                    group,
                )
            )
    return "\n".join(lines) + "\n"


def check_partition(block, n, entries):
    """Compare the actual arm partition and local states up to renaming.

    The expanded list alone cannot tell three ternary controls apart from
    one control with 27 states. A shoulder site identifies each arm.
    """
    reference = defaultdict(list)
    fixed = {}
    for i, (key, states) in enumerate(entries):
        if key is None:
            fixed[i] = states[0]
        else:
            reference[key].append(i)
    expected = {
        tuple(indices): sorted(zip(*(entries[i][1] for i in indices), strict=True))
        for indices in reference.values()
    }
    grouped = defaultdict(lambda: defaultdict(dict))
    actual_fixed = {}
    for number, z, a, g, occ in block.find(
        "_atom_site_",
        [
            "chemical_conn_number",
            "fract_z",
            "disorder_assembly",
            "disorder_group",
            "occupancy",
        ],
    ):
        j = int(number) - 1
        assert 0 <= j < STRIDE * n
        if j % 12 in (0, 5, 6, 11):
            assert a == g == "." and float(occ) == 1, "variable joining or vinyl site"
        if j % 12 not in (4, 7):
            continue
        i = j // 6
        assert abs(1.0 / len(entries[i][1]) - float(occ)) < 1e-10, (
            "wrong assembly arity"
        )
        key, state = identifier(a, fixed=True), identifier(g, fixed=True)
        assert (key == ".") == (state == ".")
        record = actual_fixed if key == "." else grouped[key][state]
        assert i not in record
        record[i] = int(float(z) < 0.5)
    assert actual_fixed == fixed and len(grouped) == len(expected), (
        "wrong assembly count or fixed arms"
    )
    seen = set()
    for states in grouped.values():
        indices = tuple(sorted(next(iter(states.values()))))
        assert indices in expected and indices not in seen, "wrong assembly partition"
        seen.add(indices)
        assert all(tuple(sorted(record)) == indices for record in states.values())
        assert (
            sorted(tuple(a[i] for i in indices) for a in states.values())
            == expected[indices]
        )


def negative_control():
    rows = list(variants(controls(9, "grid")))
    flattened = [(0, column) for column in zip(*rows, strict=True)]
    block = gemmi.cif.read_string(cif(9, "flattened", flattened)).sole_block()
    assert Counter(
        w for _, w in decoded(block, angle_tolerance=1e-4, stride=STRIDE)
    ) == target(9, "grid")
    try:
        check_partition(block, 9, controls(9, "grid"))
    except AssertionError as error:
        assert str(error) == "wrong assembly arity"
        return
    raise AssertionError("A 27-state assembly passed as three ternary assemblies")


def contacts(n, examples):
    """Reconstruct H atoms for both uniform signs. At each arm boundary
    the two carbons are fixed, so each H depends on at most one sign."""
    atoms = []
    for sign, points in enumerate(examples):
        for i, p in enumerate(points):
            a, b = sub(points[i - 1], p), sub(points[(i + 1) % len(points)], p)
            vinyl = i % 12 in (5, 6)
            assert abs(sqrt(dot(b, b)) - (1.34 if i % 12 == 5 else 1.50)) < TOL
            a, b = unit(a), unit(b)
            atoms.append((i, sign, 0, p))
            if vinyl:
                directions = [scale(add(a, b), -1)]
            else:
                c = unit(cross(a, b))
                directions = [
                    add(scale(add(a, b), -0.5), scale(c, t * sqrt(2 / 3)))
                    for t in (1, -1)
                ]
            for v, w in combinations([a, b, *directions], 2):
                assert abs(dot(v, w) + (0.5 if vinyl else 1 / 3)) < TOL
            for v in directions:
                assert abs(dot(v, v) - 1) < TOL
                atoms.append((i, sign, 1, add(p, scale(v, 1.08 if vinyl else 1.09))))
    assert len(atoms) == 2 * 34 * n
    minima = [100.0] * 3
    for (i, s, h, p), (j, t, g, q) in combinations(atoms, 2):
        if i // 6 == j // 6 and s != t:
            continue
        if min(abs(i - j), 12 * n - abs(i - j)) + h + g >= 4:
            minima[h + g] = min(minima[h + g], dist(p, q))
    assert all(a > b for a, b in zip(minima, (3.4, 2.4, 2.0), strict=True))
    return minima


def verify_geometry(block, n, entries):
    check_partition(block, n, entries)
    base = base_positions(n)
    pool = Counter(variants(entries))
    observed = Counter()
    examples = {}
    for coordinates, w in decoded(block, angle_tolerance=1e-4, stride=STRIDE):
        bits = tuple(
            int(coordinates[i][2] < 18 * n)
            for j in range(n)
            for i in (12 * j + 4, 12 * j + 7)
        )
        assert pool[bits] > 0 and word(bits) == w
        pool[bits] -= 1
        for j, ((x, y, z), p) in enumerate(zip(base, coordinates, strict=True)):
            assert (
                dist(
                    p,
                    (18 * n + x, 18 * n + y, 18 * n + (-z if bits[j // 6] else z)),
                )
                < TOL
            ), "wrong arm coordinates"
        if len(set(bits)) == 1:
            examples[bits[0]] = coordinates
        observed[w] += 1
    assert not any(pool.values())
    return observed, examples


def replay(folder, write):
    negative_control()
    jobs = [(n, "free") for n in range(2, 8)]
    jobs.extend(
        (7, name)
        for name in (
            "odd",
            "even",
            "simplex",
            "single",
            *(f"omit{i}" for i in range(1, 8)),
        )
    )
    jobs.extend(((9, "grid"), (9, "uniform")))
    summary = ["alkenes\tmodel\tsettings\twords\tmin_CC\tmin_CH\tmin_HH"]
    for n, name in jobs:
        path = folder / f"arms-{n}-{name}.cif"
        if write:
            path.write_text(cif(n, name))
        block = gemmi.cif.read_file(str(path)).sole_block()
        observed, examples = verify_geometry(block, n, controls(n, name))
        assert observed == target(n, name)
        distances = ["-"] * 3
        if name == "free":
            distances = [f"{d:.6f}" for d in contacts(n, [examples[0], examples[1]])]
        row = "\t".join(
            map(str, (n, name, observed.total(), len(observed), *distances))
        )
        print(row, flush=True)
        summary.append(row)
    path = folder / "independent-arms.tsv"
    if write:
        path.write_text("\n".join(summary) + "\n")
    else:
        assert path.read_text().splitlines() == summary
    print(f"Gemmi {gemmi.__version__}, RDKit {rdBase.rdkitVersion}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path)
    mode.add_argument("--read-dir", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    replay(args.export or args.read_dir, bool(args.export))
