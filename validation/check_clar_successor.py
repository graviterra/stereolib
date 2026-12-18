"""Independent exact checks for the 28-, 38- and 50-site Clar examples.

Run with Python 3.10+ from a checkout or from the extracted source package.
Only the standard library is needed. The inputs are the literal adjacency
lists, named permutations, site masks and X locations in the Lean sources.
The program neither runs Lean nor uses cached drawings, ranks or pivots.
"""

import argparse
import re
from ast import literal_eval
from collections import Counter
from itertools import product
from pathlib import Path


PREFIX = "UniversalMolClar"
# sites: (source, edges, drawings, doubles, Z partitions, nonsingleton histogram)
CASES = {
    28: ("Examples", 35, 34, 398, 398, {}),
    38: ("Patch38", 49, 136, 4839, 4838, {2: 1}),
    50: ("Circle", 66, 680, 90086, 90047, {2: 33, 3: 3}),
}


def source_directory():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path,
                        help="Lean project root or directory containing the Clar modules")
    root = parser.parse_args().lean_dir
    here = Path(__file__).resolve().parent
    roots = [root] if root else [here / "lean", here.parent / "lean", here.parent]
    for base in roots:
        for path in (base / "TetraStereo" / "Combinatorics", base):
            if (path / f"{PREFIX}Circle.lean").is_file():
                return path
    parser.error("Clar sources not found. Supply --lean-dir PATH.")


def source(path, module):
    return (path / f"{PREFIX}{module}.lean").read_text(encoding="utf-8")


def adjacency(text, n):
    start = "def neighbors : Site → List Site := !" if n == 25 else "right := !"
    body = text.split(start, 1)[1].split("]]", 1)[0] + "]]"
    assert re.fullmatch(r"[\s0-9,\[\]]+", body)
    rows = literal_eval(body)
    assert len(rows) == n
    assert all(sorted(set(row)) == row and 0 <= row[0] <= row[-1] < n for row in rows)
    return rows


def named(text, letters):
    drawings = []
    for name in letters:
        match = re.search(rf"^def {name} : (?:Row|Perm Idx where\s+toFun)"
                          r" := !\[([0-9, ]+)\]", text, re.MULTILINE)
        assert match, f"missing drawing {name}"
        drawings.append(tuple(map(int, match[1].split(","))))
    return drawings


def enumerate_drawings(rows):
    """Assign R vertices in increasing order, never reusing an L vertex."""
    chosen = []

    def extend(used):
        if len(chosen) == len(rows):
            yield tuple(chosen)
            return
        for j in rows[len(chosen)]:
            if not used & (1 << j):
                chosen.append(j)
                yield from extend(used | (1 << j))
                chosen.pop()

    return list(extend(0))


def partition(p, q):
    """Canonical labels on ALL sites of the overlaid perfect matchings.

    Follow a q edge from right to left, then return along p in reverse.
    The first right index in each component labels both sides of it.
    """
    n = len(p)
    inverse = [0] * n
    for i, j in enumerate(p):
        inverse[j] = i
    labels = bytearray([255]) * (2 * n)
    for start in range(n):
        i = start
        while labels[i] == 255:
            labels[i] = labels[n + q[i]] = start
            i = inverse[q[i]]
    return bytes(labels)


def census(drawings):
    """Count each edge union once, but test every ordered anchored pair."""
    n = len(drawings[0])
    # The union determines multiplicities. A sole edge at R_i is doubled.
    edges = [sum(1 << (i*n + j) for i, j in enumerate(p)) for p in drawings]
    unions, classes = {}, Counter()
    representatives, collisions = [], []
    for a, p in enumerate(drawings):
        seen = {}
        for b, q in enumerate(drawings):
            key = edges[a] | edges[b]
            if key not in unions:
                labels = partition(p, q)
                unions[key] = labels
                classes[labels] += 1
                representatives.append((a, b))
            labels = unions[key]
            if labels in seen:
                collisions.append((a, seen[labels], b))
            else:
                seen[labels] = b
    return representatives, classes, collisions


def rank28(drawings, columns):
    """Enumerate Z rows modulo simultaneous complementation, reduce over F2."""
    n = len(drawings[0])
    rows = set()
    for z in product((0, 1), repeat=n - 1):
        left = z + (0,)
        groups = {}
        for i, p in enumerate(drawings):
            right = bytes(left[j] for j in p)
            groups[right] = groups.get(right, 0) | (1 << i)
        rows.update(groups.values())
    pivots = {}
    for row in rows:
        vector = sum(1 << k for k, (a, b) in enumerate(columns)
                     if (row >> a) & (row >> b) & 1)
        while vector:
            lead = vector.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = vector
                break
            vector ^= pivots[lead]
    # Full rank modulo 2 exhibits a nonzero integer minor over the reals.
    assert len(rows) == 473 and len(pivots) == len(columns)
    print(f"  Z: {len(rows)} distinct nonzero rows, rank {len(pivots)} mod 2 and over the reals")


def read_masks(path, module, n, width):
    text = source(path, module)
    test = re.search(r"^def \w+ : Tests (\d+) := ⟨(\d+),\s*"
                     r"!\[([^\]]*)\],\s*!\[([^\]]*)\]⟩", text, re.MULTILINE)
    assert test and (int(test[1]), int(test[2])) == (n, width), module
    sides = []
    for side in (test[3], test[4]):
        tokens = [v.strip() for v in side.split(",")]
        assert len(tokens) == n and all(re.fullmatch(r"0x[\da-fA-F]+", v) for v in tokens)
        masks = [int(v, 16) for v in tokens]
        assert all(v.bit_length() <= width for v in masks)
        sides.append(masks)
    return sides


def fixed_sites(path, n):
    text = source(path, "Fixed38" if n == 19 else "SweepExtra")
    match = re.search(rf"^def bothX : Holes {n} := fun i => i == (\d+) \|\| i == (\d+)$",
                      text, re.MULTILINE)
    assert match
    sites = tuple(map(int, match.groups()))
    assert sites == ((0, 2) if n == 19 else (12, 19))
    return sites


def check_rank(path, module, drawings, columns, width, holes=()):
    """Recompute a triangular minor from site masks, one column at a time.

    Bit k of a site mask gives that site's stored bit in trial k. A drawing
    contributes precisely when its Z edges agree. Each right X+ projection
    removes its equality constraint, up to a common normalization. A double
    contributes where both drawings contribute. Distinct leading positions
    give independent columns over the reals, with no numerical tolerance.
    """
    n = len(drawings[0])
    left, right = read_masks(path, module, n, width)
    all_rows = (1 << width) - 1
    masks = []
    for p in drawings:
        mask = all_rows
        for i, j in enumerate(p):
            if i not in holes:
                mask &= all_rows ^ left[j] ^ right[i]
        masks.append(mask)
    high = module == "Packed38"
    pivots = set()
    for a, b in columns:
        vector = masks[a] & masks[b]
        assert vector, (module, a, b)
        lead = vector if high else vector & -vector
        pivots.add(lead.bit_length() - 1)
    # Upper bounds are the number of partitions (Z) or doubles (fixed X).
    assert pivots == set(range(width)), (module, len(pivots), width)
    setting = "X+ at " + " and ".join(f"R{i}" for i in holes) if holes else "Z"
    direction = "high" if high else "low"
    print(f"  {module}: {setting}, {len(pivots)} distinct {direction} pivots, rank {width}")


def signed_events(drawings):
    """Physical oriented singlets, with Z spectators all L=1 and R=0."""
    p, q, r, s = drawings
    # PQ and RS each overlap by 2^(1-19), so the two states (P+Q+i(R-S))/2
    # and (R+S+i(P-Q))/2 have norm one. On every Z string the PQ and RS
    # cross terms cancel because both partitions have just one block.
    assert partition(p, q) == partition(r, s) == bytes(38)
    assert len(set(drawings)) == 4

    def projected(drawing, left_sign):
        total = 0
        for a, b in product((0, 1), repeat=2):
            left, right = [1]*19, [0]*19
            left[4], right[3] = a, b
            if all(left[j] != right[i] for i, j in enumerate(drawing)):
                total += (-1)**sum(left) * left_sign**a  # R3 is X+
        return total

    # The singlets contribute 2^(-19/2), the two X bras 1/2 and the
    # coefficients another 1/2. Square integer real and imaginary parts.
    for sign, expected, numerators in [(-1, (2, 1, 1, 1), (9, 5)),
                                       (1, (0, -1, -1, -1), (1, 5))]:
        sums = tuple(projected(d, sign) for d in drawings)
        assert sums == expected
        a, b, c, d = sums
        probs = ((a+b)**2 + (c-d)**2, (c+d)**2 + (a-b)**2)
        assert probs == numerators and probs[0] - probs[1] == -4*sign
        label = "-" if sign < 0 else "+"
        print(f"  physical L4{label} R3+ (Z spectators L=1 R=0): sums {sums},"
              f" (psi, phi) = {probs}/2^23, difference {-sign:+d}/2^21")


def inspect(path, sites):
    module, edges, count, doubles, z_count, repeated = CASES[sites]
    text = source(path, module)
    rows = adjacency(text, sites // 2)
    assert sum(map(len, rows)) == edges
    drawings = enumerate_drawings(rows)
    assert len(drawings) == count
    columns, classes, collisions = census(drawings)
    histogram = Counter(k for k in classes.values() if k > 1)
    assert (len(columns), len(classes), histogram) == (doubles, z_count, repeated)
    print(f"{sites} sites: {edges} edges, {len(drawings)} drawings, {len(columns)} doubles,"
          f" {len(classes)} Z partitions, nonsingletons (size: count) {dict(sorted(histogram.items()))}")
    if sites == 50:
        p, q, r = named(text, "PQR")
        i, j, k = (drawings.index(d) for d in (p, q, r))
        assert collisions == [(i, min(j, k), max(j, k))]
        assert partition(p, q) == partition(p, r) == bytes(50)
        print(f"  unique fixed-anchor collision P with Q,R (zero-based indices {i}, {j}, {k})")
    else:
        assert not collisions
        print("  no fixed-anchor collision")
    if sites == 28:
        rank28(drawings, columns)
        return
    if sites == 38:
        quartet = named(text, "PQRS")
        assert set(quartet) <= set(drawings) and classes[bytes(38)] == 2
        signed_events(quartet)
    check_rank(path, "Packed38" if sites == 38 else "Sweep50", drawings, columns, z_count)
    check_rank(path, f"Fixed{sites}", drawings, columns, doubles, fixed_sites(path, sites // 2))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (omit -O and -OO).")
    path = source_directory()
    for sites in CASES:
        inspect(path, sites)
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
