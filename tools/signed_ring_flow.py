"""Incidence vectors and integral orientation for signed closure equations."""


def endpoints(mask):
    return tuple(j for j in range(mask.bit_length()) if mask >> j & 1)


def boundary(indices):
    """An integer vector of sum zero supported exactly on an even subset."""
    return tuple(zip(indices, (1, -1) * (len(indices) // 2), strict=True))


def alternatives(support, v):
    if len(support) == 2:
        a, b = support
        # Embed in the next odd cycle if necessary. Reassign dummy midpoints.
        size = v if v % 2 else v + 1
        p = ((a + b) * ((size + 1) // 2)) % size
        if p == v:
            p = next(j for j in range(v) if j not in support)
        return boundary((p, a)), boundary((p, b))
    if len(support) == 4:
        a, b, c, d = support
        return boundary((a, c)), boundary((b, d))
    cut = 2 * ((len(support) + 2) // 4)
    return boundary(support[:cut]), boundary(support[cut:])


def orient(edges, demand):
    """Flip a directed path from excessive to deficient net outflow."""
    n = len(demand)
    incident = [[] for _ in range(n)]
    excess = [-x for x in demand]
    signs = [1] * len(edges)
    for i, (a, b) in enumerate(edges):
        incident[a].append((i, 1, b))
        incident[b].append((i, -1, a))
        excess[a] += 1
        excess[b] -= 1
    if sum(excess) or any(x % 2 for x in excess):
        raise ValueError("incompatible incidence parity or total")
    while max(excess) > 0:
        start = excess.index(max(excess))
        queue = [start]
        seen = {start: None}
        for u in queue:
            if excess[u] < 0:
                break
            for i, s, b in incident[u]:
                if signs[i] == s and b not in seen:
                    seen[b] = (u, i)
                    queue.append(b)
        else:
            raise ValueError("insufficient capacity across a cut")
        excess[start] -= 2
        excess[u] += 2
        while u != start:
            u, i = seen[u]
            signs[i] *= -1
    return signs
