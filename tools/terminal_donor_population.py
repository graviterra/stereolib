"""Compare equal terminal donor twigs beyond matched, possibly cyclic access paths."""

from collections import Counter, deque
from itertools import combinations

from rdkit import Chem


def interchangeable_corridors(z, adj, tags, focus, partner, cap):
    """Three disjoint equal corridors leave two interchangeable on every arrival.

    The alkene is external to each corridor. Interior atoms are untagged with
    two backbone ports and only terminal substituents. Degree-two interiors
    make paths from different cap ports disjoint up to their common endpoint.
    """
    nonterminal = [w for w in adj[cap] if len(adj[w]) > 1]
    if len(nonterminal) < 3:
        return False
    routes = Counter()
    for first in nonterminal:
        prev, cur = cap, first
        path = []
        while cur not in (cap, focus, partner) and cur not in tags:
            onward = [u for u in adj[cur] if u != prev and len(adj[u]) > 1]
            if len(onward) != 1:
                break
            leaves = tuple(sorted(z[u] for u in adj[cur] if len(adj[u]) == 1))
            path.append((z[cur], leaves))
            prev, cur = cur, onward[0]
        if path and cur not in (cap, focus, partner) and cur not in tags:
            routes[cur, tuple(path)] += 1
    return any(count >= 3 for count in routes.values())


def _ray_depths(adj, root, start):
    depths = {start: 1}
    pending = deque([start])
    while pending:
        v = pending.popleft()
        for w in adj[v]:
            if w != root and w not in depths:
                depths[w] = depths[v] + 1
                pending.append(w)
    return depths


def _terminal_group(z, adj, tags, sites):
    if len(sites) < 2:
        return None
    hubs = set()
    frames = set()
    count_r = 0
    for v in sites:
        attached = [w for w in adj[v] if len(adj[w]) > 1]
        numbers = tuple(z[w] for w in adj[v])
        if len(attached) != 1 or len(set(numbers)) != 4:
            return None
        hubs.add(attached[0])
        frames.add(tuple(sorted(numbers)))
        odd = sum(a < b for a, b in combinations(numbers, 2)) % 2
        count_r += (tags[v] == Chem.ChiralType.CHI_TETRAHEDRAL_CW) != odd
    return (hubs.pop(), count_r) if len(hubs) == len(frames) == 1 else None


def compare_terminal_groups(mol, z, adj, root, starts, tags):
    """Certify terminal R/S populations without unfolding the paths to their hub."""
    if len(tags) < 4:
        return None
    left = _ray_depths(adj, root, starts[0])
    if starts[1] in left:
        return None
    right = _ray_depths(adj, root, starts[1])
    groups = [tags.keys() & depths.keys() for depths in (left, right)]
    a, b = groups
    if len(a) != len(b) or len(a) + len(b) != len(tags):
        return None
    counts = [_terminal_group(z, adj, tags, sites) for sites in groups]
    if any(group is None for group in counts):
        return None
    # Mark the roots, hubs and tag occupancy, and erase user atom maps and
    # stereochemistry. Equal rooted SMILES specify an unsigned isomorphism.
    # Each occurrence of a hub has every donor child real: these twigs have
    # no second connection to a ring. Its full donor population is repeated.
    unsigned = Chem.Mol(mol)
    labels = []
    for atom in unsigned.GetAtoms():
        atom.SetAtomMapNum(0)
        atom.SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    for depths, sites, start, (hub, _) in zip(
        (left, right), groups, starts, counts, strict=True
    ):
        if hub not in depths or start in sites:
            return None
        for v in sites:
            unsigned.GetAtomWithIdx(v).SetAtomMapNum(1)
        unsigned.GetAtomWithIdx(hub).SetAtomMapNum(2)
        unsigned.GetAtomWithIdx(start).SetAtomMapNum(4 if start == hub else 3)
        labels.append(
            Chem.MolFragmentToSmiles(
                unsigned, atomsToUse=list(depths), isomericSmiles=False
            )
        )
    if labels[0] != labels[1]:
        return None
    (hub, lcount), (_, rcount) = counts
    if lcount == rcount:
        return None, 0, None
    sphere = left[hub] + 1
    lmargin, rmargin = (abs(2 * count - len(a)) for count in (lcount, rcount))
    if lmargin != rmargin:
        return "4b", 1 if lmargin > rmargin else -1, sphere
    return "5", 1 if lcount > rcount else -1, sphere
