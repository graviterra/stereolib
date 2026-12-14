"""Exact closure of the five-label case for a single active internal sign.

The input reductions are in collapse-five.tex. Bits 0..3 give the phases
on the plane. Label 4 has their parity. Fix z=-1, so at each word exactly
two label orientations must sum to c. Variables are positive real link
magnitudes, with coordinate zero equal to c/2. All elimination is integral.
No precomputed data, floating-point decisions or resource cutoffs are used.
"""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import gcd, lcm
from typing import NamedTuple


# A homogeneous row is a tuple of integers. A basis is a tuple of
# (pivot, row) pairs. Pivots are positive and clear in every other row.
def primitive(row):
    factor = gcd(*row)
    return row if factor <= 1 else tuple(x // factor for x in row)


def eliminate(row, pivot, other):
    return primitive(
        tuple(x * other[pivot] - y * row[pivot] for x, y in zip(row, other))
    )


def remainder(row, basis):
    for pivot, other in basis:
        if row[pivot]:
            row = eliminate(row, pivot, other)
    return row


def adjoin(basis, rows):
    """Return None only if a one-sided nonzero equation rules out positivity."""
    for row in rows:
        row = remainder(row, basis)
        if not any(row):
            continue
        pivot = next(j for j, x in enumerate(row) if x)
        if row[pivot] < 0:
            row = tuple(-x for x in row)
        if min(row) >= 0:
            return None
        new = []
        for j, old in basis:
            if old[pivot]:
                old = eliminate(old, pivot, row)
                if min(old) >= 0:
                    return None
            new.append((j, old))
        basis = tuple(sorted(new + [(pivot, row)]))
    return basis


@lru_cache(maxsize=32768)
def positive(basis):
    """Fourier--Motzkin elimination for a strictly positive null vector."""
    if not basis:
        return True
    n = len(basis[0][1])
    # The solved pivot coordinates must be positive. Unsolved variables
    # are positive by convention at every stage.
    rows = {tuple(0 if i == j else -x for i, x in enumerate(v)) for j, v in basis}
    while rows:
        if any(max(v) <= 0 for v in rows):
            return False
        rows = {v for v in rows if min(v) < 0}
        if not rows:
            return True

        # Choose the variable with fewest lower/upper bound comparisons.
        def cost(j, current=rows):
            return (1 + sum(v[j] > 0 for v in current)) * sum(v[j] < 0 for v in current)

        j = min((j for j in range(n) if any(v[j] < 0 for v in rows)), key=cost)
        lower = [v for v in rows if v[j] > 0] + [tuple(int(k == j) for k in range(n))]
        upper = [v for v in rows if v[j] < 0]
        rows = {v for v in rows if not v[j]} | {
            eliminate(u, j, v) for u in upper for v in lower
        }
    return True


def sparse(rows):
    return tuple(
        (v, tuple((j, x) for j, x in enumerate(v) if x)) for v in sorted(set(rows))
    )


def sample(basis, n):
    """One exact null vector, only for a fast non-membership check."""
    free = set(range(n)) - {j for j, _ in basis}
    den = lcm(*(v[j] for j, v in basis))
    point = [den * 101**j if j in free else 0 for j in range(n)]
    for j, v in basis:
        point[j] = -sum(v[k] * point[k] for k in free) // v[j]
    return point


def contradicted(basis, point, forbidden):
    """Reject a disequality only if its row reduces exactly to zero."""
    for row, terms in forbidden:
        if sum(point[j] * x for j, x in terms) == 0 and not any(remainder(row, basis)):
            return True
    return False


def parity(n):
    return n.bit_count() % 2


def dot(a, b):
    return parity(a & b)


def xor(numbers):
    result = 0
    for x in numbers:
        result ^= x
    return result


# A link is (ratio-change form, permanent). A form is a four-bit mask.
# Its response is its parity. The four good charges are indexed by o,
# with phase vector 1<<o or its plane complement.
EVEN = (3, 5, 6, 9, 10, 12, 15)
SUPPORTED = tuple(product(EVEN, (False, True)))


def plane_profiles():
    """Add the unique odd form after choosing up to two supported links."""
    yield ()
    for link in SUPPORTED:
        yield (link,)
    for a, b in combinations_with_replacement(SUPPORTED, 2):
        # Simultaneous changes force both magnitudes to c/2. If neither
        # is exceptional, two distinct links share an endpoint magnitude.
        if a[0] & b[0] and (15, True) not in (a, b):
            continue
        yield a, b


def extra_profiles(root):
    for permanent in (False, True):
        if permanent or root == 4:
            yield ((15, permanent),)
    for d in range(1, 8):
        # Forms on the two links sum to 1111. Odd forms are permanent.
        for a, b in product((False, True), repeat=2):
            if parity(d) and not (a and b):
                continue
            if root != 4 and not parity(d) and a == b:
                # Two 0's or two c's at zero phases allow an exterior zero.
                continue
            yield (d, a), (15 ^ d, b)


def good_extra_types(links, outsider):
    return {
        dot(mask, 1 << outsider)
        for mask, permanent in links
        if permanent or dot(mask, 1 << outsider)
    }


def plane_tuples(prefix=()):
    i = len(prefix)
    if i == 4:
        yield prefix
        return
    for option in plane_profiles():
        if all(
            good_extra_types(old, o).isdisjoint(good_extra_types(option, o))
            for j, old in enumerate(prefix)
            for o in range(4)
            if o not in (j, i)
        ):
            yield from plane_tuples(prefix + (option,))


def rename(shape, perm):
    out = [None] * 5
    for i, label in enumerate(shape):
        out[perm[i]] = tuple(
            sorted(
                (sum(1 << perm[j] for j in range(4) if d >> j & 1), flag)
                for d, flag in label
            )
        )
    return tuple(out)


def representatives(root, planes):
    """Orbit representatives for permutations fixing the reference label."""
    group = [p + (4,) for p in permutations(range(4)) if root == 4 or p[root] == root]
    todo = {a + (b,) for a in planes for b in extra_profiles(root)}
    while todo:
        # One member suffices. Sorting the representatives later is optional.
        shape = todo.pop()
        orbit = [rename(shape, g) for g in group]
        todo.difference_update(orbit)
        yield min(orbit)


class Link(NamedTuple):
    label: int
    mask: int
    before: int
    after: int


def make_links(shape):
    # A magnitude is stored as an index into a variable vector. Two
    # additional codes, -1 and -2, mean zero and c. Index 0 means c/2.
    links = []
    next_index = 1

    def fresh():
        nonlocal next_index
        next_index += 1
        return next_index - 1

    for i, chosen in enumerate(shape):
        if i < 4:
            primary = (1 << i) ^ xor(d for d, _ in chosen)
            links.append(Link(i, primary, fresh(), fresh()))
        for d, permanent in chosen:
            if parity(d) or d == 15:
                before = fresh() if permanent else -1
            else:
                before = -2 if permanent else -1
            together = len(chosen) == 2 and chosen[0][0] & chosen[1][0]
            after = 0 if together and not parity(d) else fresh()
            links.append(Link(i, d, before, after))
    return links, next_index


def coefficient(index):
    if index == -1:
        return 0, 0
    if index == -2:
        return 0, 2
    return index, 1


def row_of(terms, n):
    out = [0] * n
    for sign, index in terms:
        j, scale = coefficient(index)
        out[j] += sign * scale
    return tuple(out)


def phase_value(link, p):
    return link.after if dot(link.mask, p) else link.before


def exclusions(links, n, root):
    """Forbidden equalities among link magnitudes and signed local scores."""
    forbidden = []
    for link in links:
        forbidden.append(row_of(((1, link.before), (-1, link.after)), n))
    for i in range(5):
        local = [link for link in links if link.label == i]
        spectra = {}
        for p in range(16):
            pattern = tuple(phase_value(link, p) for link in local)
            if pattern in spectra:
                continue
            values = [
                row_of(zip((1,) + signs, pattern), n)
                for signs in product((1, -1), repeat=len(local) - 1)
            ]
            if i != 4 or root != 4 or parity(p):
                forbidden.extend(values)
            for previous in spectra.values():
                for v, w, s in product(values, previous, (1, -1)):
                    forbidden.append(tuple(a + s * b for a, b in zip(v, w)))
            spectra[pattern] = values
    return sparse(forbidden)


# An entry of a local phase table is (response, change, magnitude kind).
# Kinds 0,1,2,3 denote 0,c/2,c,free positive, respectively. Put the
# reference label first. The other four labels can be permuted freely
# for purposes of this single table, as can the links within a label.
def phase_table(links, p, root):
    groups = []
    for i in range(5):
        group = []
        for link in links:
            if link.label != i:
                continue
            index = phase_value(link, p)
            kind = {-1: 0, 0: 1, -2: 2}.get(index, 3)
            if kind:
                group.append(((parity(link.mask), dot(link.mask, p), kind), index))
        # An inactive link has response and change both zero. Keep one
        # orientation bit even on a completely inactive root label.
        groups.append(tuple(sorted(group)) or (((0, 0, 0), -1),))
    ordered = [groups[root]] + sorted(groups[:root] + groups[root + 1 :])
    table = tuple(tuple(desc for desc, _ in group) for group in ordered)
    columns = (0,) + tuple(
        index for group in ordered for _, index in group if index > 0
    )
    return table, columns


def orientation_rows(table, all_words):
    """For each relative word list all 32 equations at z=-1 and their two bits."""
    extras = sum(len(group) - 1 for group in table)
    n = 1 + sum(kind == 3 for group in table for _, _, kind in group)
    for word in range(1 << extras if all_words else 1):
        rows = []
        for orientation in range(32):
            eq = [-2] + [0] * (n - 1)
            j, e, pi, phi = 1, 0, 0, 0
            for i, group in enumerate(table):
                for k, (rho, delta, kind) in enumerate(group):
                    negative = (orientation >> i) & 1
                    if k:
                        negative ^= (word >> e) & 1
                        e += 1
                    pi ^= negative * rho
                    phi ^= negative * delta
                    sign = 1 - 2 * negative
                    if kind == 3:
                        eq[j] = sign
                        j += 1
                    else:
                        eq[0] += sign * kind
            rows.append(((pi, phi), tuple(eq)))
        yield rows


@lru_cache(None)
def phase_faces(table, all_words=True):
    """Choose the two successful orientations consistently over local words."""
    tests = list(orientation_rows(table, all_words))
    faces = []

    def visit(index, bits, basis, forbidden):
        if index == len(tests):
            faces.append((bits, basis, forbidden))
            return
        rows = tests[index]
        for a in range(0, 32, 2):
            key, u = rows[a]
            if bits is not None and key != bits:
                continue
            for b in range(1, 32, 2):
                other, v = rows[b]
                if key != other:
                    continue
                enlarged = adjoin(basis, (u, v))
                if enlarged is None or not positive(enlarged):
                    continue
                new = tuple(w for k, (_, w) in enumerate(rows) if k != a and k != b)
                if any(not any(remainder(w, enlarged)) for w in new):
                    continue
                if enlarged != basis and any(
                    not any(remainder(w, enlarged)) for w in forbidden
                ):
                    continue
                visit(index + 1, key, enlarged, forbidden + new)

    visit(0, None, (), ())
    return tuple(faces)


def check_majority():
    """Two majority labels cannot both have an active extra of the same change."""
    for change in (0, 1):
        varying = ((1, change, 3), (0, change, 3))
        labels = (varying, varying, ((1, 0, 3),), ((1, 1, 3),), ((0, 1, 3),))
        for root in (0, 2, 3, 4):
            ordered = (labels[root],) + labels[:root] + labels[root + 1 :]
            if phase_faces(ordered):
                raise AssertionError("Shared majority change not excluded")
    # A realizable single phase. The first two plane terms differ by c,
    # and the last two plane terms cancel the fifth label together.
    example = (((0, 1, 3),),) + (((1, 0, 3),),) * 3 + (((1, 1, 3),),)
    point = (1, 132, 4, 6, 32, 100)

    def vanishes(row):
        return not sum(a * b for a, b in zip(point, row))

    if not any(
        all(vanishes(row) for _, row in basis) and not any(map(vanishes, bad))
        for _, basis, bad in phase_faces(example)
    ):
        raise AssertionError("Single-phase positive control lost")


@lru_cache(None)
def compatible(p, first, second):
    """Bitset of pairs of four-bit forms for the two adjusted product bits."""
    return sum(
        1 << (16 * a + b)
        for a in range(16)
        for b in range(16)
        if (dot(a, p) ^ parity(a ^ b)) == first and dot(b, p) == second
    )


def search(links, n, root, visits):
    """Join by simultaneous real equations and simultaneous binary forms."""
    phases = {p: phase_table(links, p, root) for p in range(16)}
    counts = {
        p: len(phase_faces(table)) for p, (table, _) in phases.items() if parity(p)
    }
    if not all(counts.values()):
        return False

    # Use the most restrictive complementary pairs first. Interleave the
    # even-weight patterns once the binary forms there are determined.
    order = sorted((1, 2, 4, 8), key=counts.get)
    sequence = []
    for j, p in enumerate(order):
        sequence.extend((p, p ^ 15))
        for q in order[:j]:
            for t in (p ^ q, p ^ q ^ 15):
                if t not in sequence:
                    sequence.append(t)
        if j == 2:
            sequence.extend((0, 15))
    if sorted(sequence) != list(range(16)):
        raise AssertionError("Phase schedule")

    offsets = [(sum(dot(link.mask, p) for link in links) // 2) % 2 for p in range(16)]
    fixed = exclusions(links, n, root)
    prepared = {}

    def options(p):
        if p in prepared:
            return prepared[p]
        table, columns = phases[p]

        def embed(row):
            full = [0] * n
            for j, x in zip(columns, row, strict=True):
                full[j] = x
            return tuple(full)

        choices = []
        # The good patterns use every local word. At the other patterns
        # retain just the word with all signs aligned within each label.
        for (pi, phi), basis, bad in phase_faces(table, bool(parity(p))):
            mask = compatible(p, pi ^ offsets[15], phi ^ offsets[p])
            rows = tuple(embed(row) for _, row in basis)
            choices.append((mask, rows, sparse(map(embed, bad))))
        prepared[p] = choices
        return choices

    def visit(index, basis, codes, forbidden, point):
        visits[index] += 1
        if index == len(sequence):
            return True
        for mask, rows, bad in options(sequence[index]):
            if not mask & codes:
                continue
            enlarged = adjoin(basis, rows)
            if enlarged is None:
                continue
            if enlarged == basis:
                test = point
            else:
                if not positive(enlarged):
                    continue
                test = sample(enlarged, n)
                if any(contradicted(enlarged, test, block) for block in forbidden):
                    continue
            if contradicted(enlarged, test, bad):
                continue
            if visit(index + 1, enlarged, codes & mask, forbidden + (bad,), test):
                return True
        return False

    if visit(0, (), (1 << 256) - 1, (fixed,), (1,) * n):
        raise AssertionError(f"Unexcluded shape, root {root}, links {links}")
    return True


def main():
    check_majority()
    planes = list(plane_tuples())
    report = {"majority_tests": 8, "plane_tuples": len(planes)}
    for root in (4, 0):
        visits = Counter()
        reps = sorted(representatives(root, planes))
        after_phase_checks = 0
        for shape in reps:
            links, n = make_links(shape)
            after_phase_checks += search(links, n, root, visits)
        report["off_plane_root" if root == 4 else "plane_root"] = {
            "representatives": len(reps),
            "joined": after_phase_checks,
            "nodes": sum(visits.values()),
            "deepest": max(visits),
            "survivors": visits[16],
        }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
