"""Detect mirror information in one ordinary molecular frame record.

Site numbers index the --details frame list in frame-1 order, omitting SP.
The reference chart puts the input at zero. Compare signs of means only
within one chart. Independently canonicalized mirrors can both report +1.
Preserve the unsigned shape at every site and average registered orientation
signs over all compatible constitutional atom correspondences. Equivalent
reports up to a common map have identical averages. A mirror-odd product
with nonzero average distinguishes the two mirror laws.

Requires RDKit and python-igraph. Basis operations are binary. The search
can be exponential in the number of sites. No energy or CIP model.
"""

import argparse
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import igraph
from coordination_frames import proper_site_permutations
from odd_correlations import localize
from parity_trellis import minimum_xor
from stereo_frame_key import AXIS, EVEN4, molecular_key

# One improper permutation of the template. For double bonds this changes
# the two-ended relation, while a spatial mirror preserves that relation.
_REVERSE = {
    "TH": (1, 0, 2, 3),
    "OH": (5, 1, 2, 3, 4, 0),
    "TB": (4, 1, 2, 3, 0),
    "DB": (0, 1, 3, 2, 4, 5),
}
_GROUPS = {
    "TH": EVEN4,
    "DB": AXIS,
    **{k: proper_site_permutations(k) for k in ("OH", "TB", "SP")},
}


def bits(mask):
    if type(mask) is not int or mask < 0:
        raise ValueError("expected a nonnegative mask")
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def reduce_mask(value, basis):
    for row in basis:
        value = min(value, value ^ row)
    return value


def basis_of(rows):
    basis = []
    for row in rows:
        value = reduce_mask(row, basis)
        if value:
            basis = [min(b, b ^ value) for b in basis]
            basis.append(value)
            basis.sort(reverse=True)
    return tuple(basis)


def permute(mask, p):
    return sum(1 << p[i] for i in bits(mask))


def _words(row, group):
    return {tuple(row[i] for i in p) for p in group}


def _relative_ports(kind, ports):
    proper = _words(ports, _GROUPS[kind])
    result = dict.fromkeys(proper, 0)
    if kind in _REVERSE:
        flipped = tuple(ports[i] for i in _REVERSE[kind])
        opposite = _words(flipped, _GROUPS[kind])
        if not proper.isdisjoint(opposite):
            raise ValueError("frame has ambiguous orientation")
        result.update(dict.fromkeys(opposite, 1))
    return result


@dataclass(frozen=True)
class FrameAction:
    frames: tuple
    # (permutation of sites, flips expressed in target coordinates)
    generators: tuple
    fixed_basis: tuple
    mirror: int


def action(smiles, *, stated_tetrahedra=False):
    """Compute the signed action and its pointwise-site stabilizer.

    Bond vertices distinguish directions and configured bonds. A rigid
    template retains just its unordered opposite pairs or axial pair.
    All canonical row indices are local to this input record.
    """
    version, atoms, bonds, frames = json.loads(
        molecular_key(smiles, stated_tetrahedra=stated_tetrahedra)
    )
    if version != "frame-1":
        raise ValueError("unexpected molecular key format")
    colors = [("atom", *a) for a in atoms]
    edges = []

    def vertex(color, *neighbors):
        i = len(colors)
        colors.append(color)
        edges.extend((i, j) for j in neighbors)
        return i

    owners = {}
    for kind, u, v in bonds:
        if kind == "DATIVE":
            u = vertex(("donor",), u)
        owner = vertex(("bond", kind), u, v)
        if kind == "DOUBLE":
            owners[tuple(sorted((u, v)))] = owner

    labels = []
    sites = []
    mirror = 0
    for kind, atom, slots in frames:
        owner = owners[tuple(sorted(slots[:2]))] if kind == "DB" else atom
        site = vertex(("site", kind), owner)
        if kind in ("TH", "OH", "TB"):
            mirror |= 1 << len(sites)
        for i, port in enumerate(slots):
            if port < 0:
                attach = slots[(i - 2) // 2] if kind == "DB" else atom
                slots[i] = vertex(("vacancy",), attach, site)
        pairs = {
            "SP": ((0, 2), (1, 3)),
            "TB": ((0, 4),),
            "OH": ((0, 5), (1, 3), (2, 4)),
        }
        for a, b in pairs.get(kind, ()):
            vertex(("opposite", kind), site, slots[a], slots[b])
        if kind == "SP":
            continue
        ports = tuple(slots)
        labels.append((kind, tuple(slots[:2]) if kind == "DB" else atom))
        sites.append((site, ports, _relative_ports(kind, ports)))
    graph = igraph.Graph(n=len(colors), edges=edges)
    indices = {row[0]: i for i, row in enumerate(sites)}

    def generators(fixed):
        types = colors.copy()
        if fixed:
            for s in indices:
                types[s] = ("fixed", s)
        palette = {k: i for i, k in enumerate(sorted(set(types)))}
        for g in graph.automorphism_group(color=[palette[k] for k in types], sh="fl"):
            perm = tuple(indices[g[s]] for s in indices)
            mask = 0
            for i, (_, ports, _) in enumerate(sites):
                j = perm[i]
                image = tuple(g[k] for k in ports)
                if image not in sites[j][2]:
                    raise ArithmeticError("map violates an unsigned frame")
                mask |= sites[j][2][image] << j
            if mask or perm != tuple(range(len(sites))):
                yield perm, mask

    gens = tuple(sorted(set(generators(False))))
    identity = tuple(range(len(sites)))
    fixed = gens if all(p == identity for p, _ in gens) else generators(True)
    return FrameAction(tuple(labels), gens, basis_of(v for _, v in fixed), mirror)


def quotient(a):
    """Orbit as distinct cosets of pure translations, including zero."""
    reached = {0}
    queue = [0]
    for word in queue:
        for p, v in a.generators:
            new = reduce_mask(permute(word, p) ^ v, a.fixed_basis)
            if new not in reached:
                reached.add(new)
                queue.append(new)
    return tuple(sorted(reached))


def _odd(c):
    return c.bit_count() & 1


def mean(support, a, cosets):
    if any(_odd(support & row) for row in a.fixed_basis):
        return Fraction()
    return Fraction(sum(1 - 2 * _odd(support & t) for t in cosets), len(cosets))


def _explicit(a, cosets):
    out = list(cosets)
    for b in a.fixed_basis:
        out += [x ^ b for x in out]
    return out


def _fast_probe(a, cosets):
    n = len(a.frames)
    words = _explicit(a, cosets)
    distances = Counter(x.bit_count() for x in words)
    distances.subtract((x ^ a.mirror).bit_count() for x in words)
    u, v = Counter(), Counter({j: 1 for j in distances})
    for k in range(1, n + 1):
        nxt = {j: ((n - 2 * j) * v[j] - (n - k + 2) * u[j]) // k for j in distances}
        u, v = v, nxt
        total = sum(weight * v[j] for j, weight in distances.items())
        if total < 0:
            raise ArithmeticError("negative sum of squares")
        if total:
            support = localize(words, [w ^ a.mirror for w in words], n, k)
            if (
                support.bit_count() != k
                or not _odd(support & a.mirror)
                or mean(support, a, cosets) <= 0
            ):
                raise ArithmeticError("failed to localize an odd moment")
            return k, support, Fraction(total, 2 * len(words))
    raise ArithmeticError("missing odd moment for distinct orbits")


def _probe(a, cosets):
    """Least number of coordinates carrying a mirror-odd nonzero moment.

    Cosets lie in the quotient by the pointwise-site sign group. Grouping
    characters by their values on a basis avoids enumerating the group.
    Switch to increasing support size for a wide quotient.
    """
    n = len(a.frames)
    q = basis_of(cosets)
    if len(q) > 10:
        for size in range(1, n + 1):
            count = 0
            for subset in combinations(range(n), size):
                s = sum(1 << i for i in subset)
                if _odd(a.mirror & s) and mean(s, a, cosets):
                    count += 1
                    witness = s
            if count:
                return size, count, witness
        raise ArithmeticError("no odd probe for distinct orbits")
    checks = (a.mirror, *a.fixed_basis, *q)
    columns = [
        sum(((row >> i) & 1) << j for j, row in enumerate(checks)) for i in range(n)
    ]
    best = n + 1
    count = witness = 0
    for signature in range(1 << len(q)):
        target = 1 | (signature << (1 + len(a.fixed_basis)))
        candidate = minimum_xor(columns, target)
        if candidate is None or candidate.cost > best:
            continue
        s = sum(1 << i for i in candidate.selected)
        if not mean(s, a, cosets):
            continue
        if candidate.cost < best:
            best, count, witness = candidate.cost, 0, s
        count += candidate.count
    if not count:
        raise ArithmeticError("no odd probe for distinct orbits")
    return best, count, witness


def analyze(a):
    cosets = quotient(a)
    hull = basis_of((*a.fixed_basis, *cosets))
    size = len(cosets) << len(a.fixed_basis)
    equivalent = reduce_mask(a.mirror, a.fixed_basis) in cosets
    energy = None
    if equivalent:
        order, count, witness = None, 0, 0
    elif len(a.frames) > 32 and len(hull) - len(a.fixed_basis) > 10 and size <= 262144:
        order, witness, energy = _fast_probe(a, cosets)
        count = None
    else:
        order, count, witness = _probe(a, cosets)
    if size == 1 << len(hull):
        # On an affine orbit every nonvanishing coefficient has magnitude one.
        if count is None:
            if energy.denominator != 1:
                raise ArithmeticError("nonintegral affine energy")
            count = int(energy)
        energy = count
    return {
        "sites": len(a.frames),
        "kinds": dict(sorted(Counter(k for k, _ in a.frames).items())),
        "site_permutations": any(p != tuple(range(len(p))) for p, _ in a.generators),
        "fixed_site_rank": len(a.fixed_basis),
        "cosets": len(cosets),
        "orientations": size,
        "affine_rank": len(hull),
        "affine": size == 1 << len(hull),
        "mirror_matches": equivalent,
        "constant_odd_product_exists": bool(reduce_mask(a.mirror, hull)),
        "first_odd_moment": order,
        "minimum_count": count,
        "minimum_sum_of_squares": None if energy is None else str(energy),
        "example": list(bits(witness)) if witness else None,
        "mean": str(mean(witness, a, cosets)) if witness else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--smiles")
    source.add_argument("--file", type=Path)
    parser.add_argument("--details", action="store_true")
    parser.add_argument(
        "--stated-tetrahedra",
        action="store_true",
        help="retain stated four-port tags even when perception regards them as redundant",
    )
    args = parser.parse_args()
    try:
        text = args.file.read_text().strip() if args.file else args.smiles
        a = action(text, stated_tetrahedra=args.stated_tetrahedra)
        report = analyze(a)
        if args.details:
            report.update(
                frames=a.frames,
                mirror=hex(a.mirror),
                fixed_generators=list(map(hex, a.fixed_basis)),
                coset_representatives=list(map(hex, quotient(a))),
            )
        print(json.dumps(report, indent=2))
    except (ValueError, RuntimeError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
