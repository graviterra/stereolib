"""Compare tetrahedral donor sequences on two matched carbon-ring arms.

The input is the explicit-H neutral molecule already checked by the prefix reader.
Only isolated endocyclic CH=CH and H/halogen satellites are admitted here.
"""

from itertools import combinations

from rdkit import Chem

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
HALO_H = (1, 9, 17, 35, 53)


def _donor_r(rows, distance, frames):
    """Auxiliary R bit at a signed position on the single retained backbone."""
    n = len(rows)
    # Both candidates start with C. Only one carbon per lane continues.
    # Equal rows leave exactly those two continuations to compare next.
    offset = 1
    while True:
        left, right = distance - offset, distance + offset
        left_key = () if left == -n else rows[left % n]
        right_key = () if right == n else rows[right % n]
        if left_key != right_key:
            break
        offset += 1
    clockwise, keys, before, after = frames[distance % n]
    order = list(keys)
    # The two ring carbons alone are tied by atomic number. Resolve them
    # with the first unequal row, retaining the actual RDKit neighbour order.
    order[before] = (6, left_key > right_key)
    order[after] = (6, right_key > left_key)
    odd = sum(a < b for a, b in combinations(order, 2)) % 2
    return clockwise != odd


def compare_donor_pairs(pairs):
    """Apply Rules 4b and 5 to two streams of strict auxiliary R/S hands."""
    pairs = iter(pairs)
    reference = next(pairs, None)
    if reference is not None:
        for left, right, sphere in pairs:
            if (left == reference[0]) != (right == reference[1]):
                return "4b", 1 if left == reference[0] else -1, sphere
        if reference[0] != reference[1]:
            return "5", 1 if reference[0] else -1, reference[2]
    return None, 0, None


def ring_donor_comparison(mol, z, adj, root, first, second, sites):
    """Return (rule, sign for first, sphere) on fully specified reflected arms."""
    undecided = (None, 0, None)
    rings = mol.GetRingInfo().AtomRings()
    if len(rings) != 1 or root not in rings[0] or sites is None:
        return undecided
    if any(a.GetIsotope() for a in mol.GetAtoms()):
        return undecided
    cycle = rings[0]
    if any(z[v] != 6 for v in cycle) or sum(a == 6 for a in z) != len(cycle):
        return undecided
    n = len(cycle)
    start = cycle.index(root)
    step = 1 if cycle[(start + 1) % n] == first else -1
    ring = tuple(cycle[(start + i * step) % n] for i in range(n))
    if (ring[1], ring[-1]) != (first, second):
        return undecided

    rows, frames, bonds = [], [], []
    for i, v in enumerate(ring):
        previous, following = ring[i - 1], ring[(i + 1) % n]
        exterior = [z[u] for u in adj[v] if u not in (previous, following)]
        if any(a not in HALO_H for a in exterior):
            return undecided
        bond = mol.GetBondBetweenAtoms(v, following)
        if bond.GetBondType() == Chem.BondType.DOUBLE:
            reporter = sites.get((v, following))
            if reporter is None or reporter.fixed not in (1, 2):
                return undecided
            bonds.append(reporter.fixed)
        elif bond.GetBondType() == Chem.BondType.SINGLE:
            if bond.GetStereo() != Chem.BondStereo.STEREONONE:
                return undecided
            bonds.append(0)
        else:
            return undecided
        tag = mol.GetAtomWithIdx(v).GetChiralTag()
        if tag not in (Chem.ChiralType.CHI_UNSPECIFIED, CW, CCW):
            return undecided
        frame = None
        if exterior == [1]:
            # The multiple-bond duplicate is a terminal carbon on either lane.
            exterior = [6, 1]
        elif len(exterior) == 2:
            if i and exterior[0] != exterior[1]:
                if tag not in (CW, CCW):
                    return undecided
                frame = (
                    tag == CW,
                    [(z[u], False) for u in adj[v]],
                    adj[v].index(previous),
                    adj[v].index(following),
                )
        else:
            return undecided
        rows.append(tuple(sorted((6, *exterior), reverse=True)))
        frames.append(frame)

    if any(rows[i] != rows[-i] or bonds[i] != bonds[-1 - i] for i in range(n)):
        return undecided
    pairs = (
        (_donor_r(rows, d, frames), _donor_r(rows, -d, frames), d)
        for d in range(1, n)
        if frames[d] is not None
    )
    return compare_donor_pairs(pairs)
