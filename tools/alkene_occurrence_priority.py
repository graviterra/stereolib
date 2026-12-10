"""Auxiliary alkene geometries in a retained, single-focus CIP occurrence tree."""

from dataclasses import dataclass
from itertools import groupby

from alkene_pendant_exchange import interchangeable_pendants
from rdkit import Chem

ST = Chem.BondStereo
ASSIGNED = (ST.STEREOCIS, ST.STEREOTRANS, ST.STEREOZ, ST.STEREOE)


@dataclass(frozen=True)
class Reporter:
    # Carriers follow the order of the two directed keys in the lookup table.
    carriers: tuple[int, int] | None
    together: bool
    fixed: int | None


def reporters(mol, z, adj, target=None, *, protected=()):
    """Return both orientations. None disables Rule 3 on unsupported stereo units."""
    result = {}
    for bond in mol.GetBonds():
        if bond.GetBondType() != Chem.BondType.DOUBLE or bond.GetIdx() == target:
            continue
        u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        sides = [[i for i in adj[a] if i != b] for a, b in ((u, v), (v, u))]
        # A terminal neutral oxo group has no geometric pairing.
        if any(z[a] == 8 and not ns for a, ns in zip((u, v), sides)):
            continue
        if z[u] != 6 or z[v] != 6 or any(len(ns) != 2 for ns in sides):
            return None
        stereo = bond.GetStereo()
        if stereo not in (*ASSIGNED, ST.STEREONONE, ST.STEREOANY):
            return None
        refs = tuple(bond.GetStereoAtoms()) if stereo in ASSIGNED else None
        if refs is not None and (
            len(refs) != 2 or any(i not in ns for i, ns in zip(refs, sides))
        ):
            raise ValueError("Bad remote alkene geometry carrier")
        together = stereo in (ST.STEREOCIS, ST.STEREOZ)
        fixed = None
        if any(
            len(adj[a]) == len(adj[b]) == 1
            and z[a] == z[b]
            and mol.GetAtomWithIdx(a).GetIsotope() == mol.GetAtomWithIdx(b).GetIsotope()
            for a, b in sides
        ):
            fixed = 0
        elif refs is not None and all(z[a] != z[b] for a, b in sides):
            senior = [max(ns, key=z.__getitem__) for ns in sides]
            fixed = 1 + (together ^ (refs[0] != senior[0]) ^ (refs[1] != senior[1]))
        elif protected and any(
            z[ns[0]] == z[ns[1]] and interchangeable_pendants(mol, at, ns, protected)
            for at, ns in zip((u, v), sides)
        ):
            fixed = 0
        result[u, v] = Reporter(refs, together, fixed)
        result[v, u] = Reporter(
            refs[::-1] if refs is not None else None, together, fixed
        )
    return result


def retained_tree(
    root, z, adj, extra, offsets, sites, limit, limit_error, *, core_partner=None
):
    """Build the original tree with real and duplicate occurrences distinguished.

    Tree node IDs and physical atom IDs are distinct. Original duplicate origins
    survive every change of comparison focus. The tree is grown iteratively.
    Supplying the alkene partner retains both multiple-bond copies at the core
    for an independent rerooting of each auxiliary hand.
    """
    atoms = [root]
    marks = [0]
    masses = [offsets[root]]
    tree = [[]]
    parent = [-1]
    depth = [0]
    real = [True]
    sites_seen = []

    def add(p, v, is_real, origin=None):
        i = len(atoms)
        if i >= limit:
            raise limit_error(
                "Retained tree exceeds the per-focus occurrence budget"
            )
        atoms.append(v)
        # Positive marks outrank zero. Earlier original ancestors rank higher.
        marks.append(0 if origin is None else len(z) - origin)
        masses.append(offsets[v] if is_real else 0)
        tree.append([p])
        tree[p].append(i)
        parent.append(p)
        depth.append(depth[p] + 1)
        real.append(is_real)
        return i

    # The active path map is shared during DFS; a pending exit restores it.
    active = {}
    stack = [(0, False)]
    while stack:
        q, leaving = stack.pop()
        v = atoms[q]
        if leaving:
            del active[v]
            continue
        active[v] = depth[q]
        stack.append((q, True))
        previous = atoms[parent[q]] if parent[q] >= 0 else None
        for w in adj[v]:
            copies = extra.get((v, w), 0)
            core_edge = core_partner is not None and (
                (q == 0 and w == core_partner)
                or (v == core_partner and w == previous == root)
            )
            if core_edge or (q != 0 and not (w == previous == root)):
                for _ in range(copies):
                    add(q, w, False)
            if w == previous:
                continue
            if w in active:
                add(q, w, False, active[w])
            else:
                child = add(q, w, True)
                if (v, w) in sites:
                    sites_seen.append((q, child, sites[v, w]))
                stack.append((child, False))

    return atoms, tree, real, marks, masses, depth, sites_seen


def directed_components(atoms, tree, marks, masses, z):
    # State (p,q) represents the component facing q after cutting pq.
    facing = {
        (p, q): i
        for i, (p, q) in enumerate((p, q) for p, ns in enumerate(tree) for q in ns)
    }
    ends = [q for _, q in facing]
    branches = [tuple(facing[q, u] for u in tree[q] if u != p) for p, q in facing]
    labels = [z[atoms[q]] for q in ends]
    origins = [marks[q] for q in ends]
    weights = [masses[q] for q in ends]
    return facing, ends, branches, labels, origins, weights


def retained_observations(
    root, z, adj, extra, offsets, sites, limit, limit_error, rank_components
):
    atoms, tree, real, marks, masses, depth, sites_seen = retained_tree(
        root, z, adj, extra, offsets, sites, limit, limit_error
    )
    facing, ends, branches, labels, origins, weights = directed_components(
        atoms, tree, marks, masses, z
    )
    height = 2 * max(depth)
    ranks = rank_components(labels, origins, branches, None, height, weights)
    obs = [0] * len(tree)
    for near, _, _ in sites_seen:
        obs[near] = None

    # Stock Centres installs subsidiary labels in batches of equal original
    # depth, deepest first. Preserve unknowns at not-yet-installed sites.
    sites_seen.sort(key=lambda item: depth[item[0]], reverse=True)
    for _, group in groupby(sites_seen, key=lambda item: depth[item[0]]):
        known = None
        installs = {}
        for near, far, site in group:
            if site.fixed is not None or site.carriers is None:
                installs[near] = site.fixed
                continue
            selected = []
            for q, opposite in ((near, far), (far, near)):
                # Remove the internal real edge and its multiple-bond copies.
                ns = [i for i in tree[q] if atoms[i] != atoms[opposite]]
                if len(ns) != 2:
                    raise ValueError("Invalid alkene exterior in retained tree")
                i, j = ns
                left, right = facing[q, i], facing[q, j]
                if ranks[left] == ranks[right]:
                    if known is None:
                        known = [obs[v] for v in ends]
                    _, sign, _ = rank_components(
                        labels, origins, branches, (left, right), height, weights, known
                    )
                    if sign == 0:
                        break
                    selected.append(atoms[i if sign > 0 else j])
                else:
                    selected.append(atoms[i if ranks[left] > ranks[right] else j])
            if len(selected) == 2:
                flipped = (selected[0] != site.carriers[0]) ^ (
                    selected[1] != site.carriers[1]
                )
                installs[near] = 1 + (site.together ^ flipped)
        for near, value in installs.items():
            obs[near] = value

    roots = {atoms[q]: facing[0, q] for q in tree[0] if real[q]}
    return (
        labels,
        origins,
        branches,
        roots,
        height,
        weights,
        [obs[q] for q in ends],
        len(tree),
    )
