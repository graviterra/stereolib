"""Compare paired donor occurrences when ring closures can reverse local hands."""

from collections import deque
from itertools import combinations

from physical_donor_order import port_row_bounds
from rdkit import Chem


def _ordinary_ports(mol, z, adj, root, partner, v, ports):
    """Return all-real port keys if no pair can tie, allowing order reversals."""
    keys = []
    seen_rows = {}
    for w in ports:
        number = z[w]
        if not any(u != w and z[u] == number for u in ports):
            keys.append((number, ()))
            continue
        bounds = port_row_bounds(mol, z, adj, root, partner, v, w)
        if bounds is None:
            return None
        # A single-bond carrier is either a real node or a terminal copy.
        # All three physical children of a real tetravalent carbon contribute
        # their atomic numbers even when some of those children are copies.
        possible = set(bounds)
        earlier = seen_rows.setdefault(number, set())
        if earlier & possible:
            return None
        earlier.update(possible)
        keys.append((number, bounds[1]))
    return keys


def _ordered_ray(mol, z, adj, root, partner, start):
    """Visit first arrivals in constitutional order without carrying path histories."""
    depth = {start: 1}
    pending = deque([start])
    while pending:
        v = pending.popleft()
        ports = [w for w in adj[v] if len(adj[w]) > 1]
        if len(ports) > 2:
            keys = _ordinary_ports(mol, z, adj, root, partner, v, ports)
            if keys is None:
                return None
            ports = [w for _, w in sorted(zip(keys, ports, strict=True), reverse=True)]
        # With two nonterminal ports at most one remains after arrival.
        for w in ports:
            if w != root and w not in depth:
                depth[w] = depth[v] + 1
                pending.append(w)
    return depth


def compare_transported_hands(mol, z, adj, root, partner, starts, tags, image):
    """Use tag parity under the supplied arm exchange, with strict local rows.

    The caller has established the single-bond, isotope-free donor domain and
    the constitutional and tag-occupancy bijection fixing the far side.
    """
    hands = {}
    for v, tag in tags.items():
        keys = _ordinary_ports(mol, z, adj, root, partner, v, adj[v])
        if keys is None:
            return None
        odd = sum(a < b for a, b in combinations(keys, 2)) % 2
        hands[v] = (tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW) != odd

    # This bit is the parity of the tag permutation across the physical map.
    # Any reordering of carriers on a path reorders the mapped carriers in
    # exactly the same way. The individual hands can change; their XOR cannot.
    flipped = {v: hand != hands[image[v]] for v, hand in hands.items()}
    if not any(flipped.values()):
        return None, 0, None

    depth = _ordered_ray(mol, z, adj, root, partner, starts[0])
    if depth is None:
        return None
    # A shortest path in the root-deleted graph is chordless. An outgoing
    # closure to an earlier nonparent would give a shorter arrival via that
    # edge. Tied ports at the deleted root were excluded. At shortest paths
    # both the donor hand and the order of continuing ports are all-real.
    # Dict insertion order records the earliest path within each sphere.
    ref = next((v for v in depth if v in hands), None)
    if ref is None or image[ref] == ref:
        return None
    if all(flipped.values()):
        return "5", 1 if hands[ref] else -1, depth[ref]

    for v, sphere in depth.items():
        if v in hands and flipped[v] != flipped[ref]:
            like = hands[v] == hands[ref]
            return "4b", 1 if like else -1, sphere
    return None
