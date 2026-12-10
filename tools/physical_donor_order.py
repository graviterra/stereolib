"""Compare ordinary donor pairs under a verified constitutional arm exchange."""

from collections import deque


def port_row_bounds(mol, z, adj, root, partner, v, w):
    """Bound the second-sphere row at port v→w over real occurrences of v.

    Returns (lower, upper), or None when the focus-bond copies can matter.
    Trailing zero padding is implicit because all atomic numbers are positive.
    """
    if v in (root, partner) or w in (root, partner):
        return None
    children = [u for u in adj[w] if u != v]
    real = tuple(sorted((z[u] for u in children), reverse=True))
    # A prior visit to w on a simple path requires distinct entrance
    # and exit through nonterminal neighbors other than v (w != root).
    closure = mol.GetBondBetweenAtoms(v, w).IsInRing() and sum(
        len(adj[u]) > 1 for u in children
    ) >= 2
    return (() if closure else real), real


def compare_paired_hands(root, starts, hands, image, left, right, heavy_order):
    """Read Rule 4b when each ray has one first reference and fixed sibling order.

    The caller certifies the arm exchange and occurrence-invariant donor
    hands. heavy_order certifies the order at each visited heavy junction.
    """
    if len(left[2]) != 1 or len(right[2]) != 1:
        return None
    seen = {root, starts[0]}
    pending = deque([(starts[0], 1)])
    while pending:
        v, depth = pending.popleft()
        if v in hands:
            like_left = hands[v] == left[1]
            like_right = hands[image[v]] == right[1]
            if like_left != like_right:
                return "4b", 1 if like_left else -1, depth
        # The first arrival is the hierarchically first shortest path.
        # Returning to a seen atom on a longer path cannot expose a new
        # mismatch: the comparison at that atom depends only on its tag.
        order = heavy_order(v)
        if order is None:
            return None
        for w in order:
            if w not in seen:
                seen.add(w)
                pending.append((w, depth + 1))
    return None
