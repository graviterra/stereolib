"""Certify cyclic arm exchanges and compare ordinary tetrahedral donors."""

from collections import deque
from itertools import combinations, pairwise

from alkene_occurrence_priority import directed_components, retained_tree
from cyclic_donor_transport import compare_transported_hands
from physical_donor_order import compare_paired_hands, port_row_bounds
from rdkit import Chem
from reference_donor_order import compare_reference_populations
from terminal_donor_population import compare_terminal_groups, interchangeable_corridors

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def _matching_pendants(z, adj, tags, root, partner):
    """Find sites with two interchangeable signed pendant trees."""
    # Peel towards the axis and the ring, keeping both axis atoms in place.
    # Each peeled subtree has exactly one edge back to the remaining graph.
    degree = [len(ns) for ns in adj]
    children = [[] for _ in adj]
    pending = deque(
        v for v, d in enumerate(degree) if d == 1 and v not in (root, partner)
    )
    shapes = {}
    while pending:
        v = pending.popleft()
        parent = next(w for w in adj[v] if degree[w])
        degree[v] = 0
        twigs = children[v]
        codes = [code for _, code in twigs]
        code = None
        if None not in codes and (v not in tags or len(set(codes)) == 3):
            hand = 0
            if v in tags:
                # Transport the tag to [parent, children in shared code order].
                slots = [parent] + [w for w, _ in sorted(twigs, key=lambda t: t[1])]
                indices = [adj[v].index(w) for w in slots]
                odd = sum(a > b for a, b in combinations(indices, 2)) % 2
                hand = 1 + ((tags[v] == CW) != odd)
            key = (z[v], hand, tuple(sorted(codes)))
            code = shapes.setdefault(key, len(shapes))
        children[parent].append((v, code))
        degree[parent] -= 1
        if degree[parent] == 1 and parent not in (root, partner):
            pending.append(parent)

    matching = set()
    for v, twigs in enumerate(children):
        codes = [code for _, code in twigs if code is not None]
        if len(codes) != len(set(codes)):
            matching.add(v)
    return matching


def _fixed_side(adj, root, partner):
    """Return the axis atoms and the partner component after cutting the axis."""
    fixed = {root, partner}
    queue = [partner]
    for v in queue:
        for w in adj[v]:
            if w not in fixed:
                fixed.add(w)
                queue.append(w)
    return fixed


def _donors(mol, z, adj, root, partner, *, physical=False, trialkylamines=False):
    """Exclude any further stereogenic unit that the mirror test would overlook."""
    if any(a.GetIsotope() for a in mol.GetAtoms()):
        return None
    polycyclic = mol.GetNumBonds() - mol.GetNumAtoms() + 1 > 1
    axis = mol.GetBondBetweenAtoms(root, partner)
    if axis.IsInRing() or any(
        b.GetBondType() != Chem.BondType.SINGLE
        or b.GetStereo() != Chem.BondStereo.STEREONONE
        for b in mol.GetBonds()
        if b.GetIdx() != axis.GetIdx()
    ):
        return None
    tags = {}
    for v, atom in enumerate(mol.GetAtoms()):
        tag = atom.GetChiralTag()
        if tag != Chem.ChiralType.CHI_UNSPECIFIED:
            if tag not in (CW, CCW) or z[v] != 6 or len(adj[v]) != 4:
                return None
            # In a polycycle a physical centre can occur along many paths.
            # Four different elements fix its hand at every real occurrence.
            if polycyclic and not physical and len({z[w] for w in adj[v]}) != 4:
                return None
            tags[v] = tag
        elif z[v] == 7 and trialkylamines:
            # Unmarked, acyclic trialkylamine as in P-92.5.2.2 Example 6.
            # Exclude ring-constrained N and unsaturated or heteroatom carriers.
            if atom.IsInRing() or len(adj[v]) != 3 or any(
                z[w] != 6 or len(adj[w]) != 4 for w in adj[v]
            ):
                return None
        elif z[v] not in (1, 6, 8, 9, 16, 17, 35, 53):
            return None
    if len(tags) < 2 or not _fixed_side(adj, root, partner).isdisjoint(tags):
        return None
    matching = _matching_pendants(z, adj, tags, root, partner)
    if any(
        v not in tags and v not in matching
        and not interchangeable_corridors(z, adj, tags, root, partner, v)
        for v, number in enumerate(z)
        if number == 6 and v not in (root, partner)
    ):
        return None
    return tags


def _arm_exchange(z, adj, fixed, starts):
    """Construct a whole-graph bijection using only forced nonterminal matches."""
    colors = [
        (z[v], len(ns), tuple(sorted(z[w] for w in ns))) for v, ns in enumerate(adj)
    ]
    image = {}
    inverse = {}
    pending = deque()

    def match(a, b):
        if a in image or b in inverse:
            return image.get(a) == b
        if colors[a] != colors[b]:
            return False
        image[a], inverse[b] = b, a
        pending.append(a)
        # Previously ambiguous neighbor classes may just have become singletons.
        pending.extend(w for w in adj[a] if w in image)
        return True

    def unmatched(ns, used):
        groups = {}
        for w in ns:
            if w not in used:
                groups.setdefault(colors[w], []).append(w)
        return groups

    for v in fixed:
        if not match(v, v):
            return None
    left, right = starts
    if not match(left, right) or not match(right, left):
        return None
    while pending:
        a = pending.popleft()
        b = image[a]
        if any(image[w] not in adj[b] for w in adj[a] if w in image):
            return None
        sources = unmatched(adj[a], image)
        targets = unmatched(adj[b], inverse)
        if sources.keys() != targets.keys():
            return None
        for key, group in sources.items():
            other = targets[key]
            if len(group) != len(other):
                return None
            if len(group) == 1 or key[1] == 1:
                for w, u in zip(group, other, strict=True):
                    if not match(w, u):
                        return None

    # A complete adjacency-preserving bijection fixing the only double bond
    # preserves bond orders, every simple path and its closure duplicates.
    if len(image) != len(z) or any(
        {image[w] for w in adj[a]} != set(adj[b]) for a, b in image.items()
    ):
        return None
    return image


def _nearest_physical(adj, root, start, hands):
    """Read the first donor level and reject repeated shortest-path occurrences."""
    level = {start: 1}
    seen = {root, start}
    depth = 1
    while level:
        donors = level.keys() & hands.keys()
        if donors:
            values = {hands[v] for v in donors}
            if len(values) != 1 or any(level[v] != 1 for v in donors):
                return None
            return depth, values.pop(), donors
        following = {}
        for v, count in level.items():
            for w in adj[v]:
                if w not in seen:
                    following[w] = min(2, following.get(w, 0) + count)
        seen.update(following)
        level = following
        depth += 1
    return None


def _fixed_port_order(mol, z, adj, root, partner, v, ports):
    """Return descending Rule 1a order certified at every real occurrence."""
    groups = {}
    for w in ports:
        groups.setdefault(z[w], []).append(w)
    order = []
    for number in sorted(groups, reverse=True):
        tied = groups[number]
        if len(tied) == 1:
            order.extend(tied)
            continue
        bounds = []
        for w in tied:
            rows = port_row_bounds(mol, z, adj, root, partner, v, w)
            if rows is None:
                return None
            lower, upper = rows
            bounds.append((upper, lower, w))
        bounds.sort(reverse=True)
        if any(high[1] <= low[0] for high, low in pairwise(bounds)):
            return None
        order.extend(w for _, _, w in bounds)
    return order


def compare_physical_exchange(mol, z, adj, root, partner, starts, limit):
    """Compare cyclic arms under a verified exchange of their constitutional graphs."""
    rank = mol.GetNumBonds() - len(z) + 1
    if rank == 0 or len(z) > limit or z[starts[0]] != z[starts[1]]:
        return None
    tags = _donors(mol, z, adj, root, partner, physical=True, trialkylamines=True)
    if tags is None:
        return None
    terminal = compare_terminal_groups(mol, z, adj, root, starts, tags)
    if terminal is not None or 7 in z:
        return terminal
    if rank == 1 and 16 not in z and all(
        len({z[w] for w in adj[v]}) == 4 for v in tags
    ):
        return None
    # Fix the entire partner side. Connectedness and the bridge axis imply
    # that every remaining tag belongs to at least one of the two root rays.
    fixed = _fixed_side(adj, root, partner)
    image = _arm_exchange(z, adj, fixed, starts)
    if image is None or any(image[v] not in tags for v in tags):
        return None
    hands = {}
    for v, tag in tags.items():
        order = _fixed_port_order(mol, z, adj, root, partner, v, adj[v])
        if order is None:
            return compare_transported_hands(
                mol, z, adj, root, partner, starts, tags, image
            )
        slots = [adj[v].index(w) for w in order]
        odd = sum(a > b for a, b in combinations(slots, 2)) % 2
        hands[v] = (tag == CW) != odd
    left, right = (_nearest_physical(adj, root, start, hands) for start in starts)
    if left is None or right is None or left[0] != right[0] or left[2] & right[2]:
        return compare_transported_hands(mol, z, adj, root, partner, starts, tags, image)
    # Exchange lifts to both retained trees and the local hands agree with
    # every occurrence. Preserving all hands thus certifies an exact tie.
    preserved = {hands[v] == hands[image[v]] for v in hands}
    if preserved == {True}:
        return None, 0, None
    if preserved == {False}:
        # Global inversion preserves all Rule 4b like/unlike pairings.
        return "5", 1 if left[1] else -1, left[0]

    def heavy_order(v):
        # Terminal atoms cannot contain or lead to another donor.
        heavy = [w for w in adj[v] if len(adj[w]) > 1]
        if len(heavy) <= 2:
            return heavy  # At most one onward heavy child after arrival.
        return _fixed_port_order(mol, z, adj, root, partner, v, heavy)

    result = compare_paired_hands(root, starts, hands, image, left, right, heavy_order)
    if result is not None:
        return result
    return compare_transported_hands(mol, z, adj, root, partner, starts, tags, image)


def compare_single_donors(
    mol,
    z,
    adj,
    extra,
    offsets,
    root,
    partner,
    starts,
    limit,
    limit_error,
    rank_components,
    core_mode,
):
    """Compare retained strict-donor arms by reflection or tied reference populations.

    For an eligible consensus disagreement return an explicit undecided result,
    so another single-convention comparison cannot replace it.
    """
    tags = _donors(mol, z, adj, root, partner, physical=True, trialkylamines=True)
    if tags is None:
        return None

    # Preserve the original mirror shortcut's sphere-one gate in polycycles.
    # Only the new population comparison checks the full marked constitution.
    restricted_mirror = mol.GetNumBonds() - len(z) + 1 > 1 and any(
        len({z[w] for w in adj[v]}) != 4 for v in tags
    )
    if restricted_mirror:
        # The population comparison needs multiple first donor occurrences.
        # An ordered ladder with one nearest donor needs no retained expansion.
        for start in starts:
            frontier, seen = {start: 1}, {root, start}
            while frontier and tags.keys().isdisjoint(frontier):
                following = {}
                for v, count in frontier.items():
                    for w in adj[v]:
                        if w not in seen:
                            following[w] = min(2, following.get(w, 0) + count)
                seen.update(following)
                frontier = following
            if sum(frontier.get(v, 0) for v in tags) < 2:
                return None

    def evaluate(full):
        atoms, tree, real, marks, masses, depths, _ = retained_tree(
            root,
            z,
            adj,
            extra,
            offsets,
            {},
            limit,
            limit_error,
            core_partner=partner if full else None,
        )
        facing, _, branches, labels, origins, _ = directed_components(
            atoms, tree, marks, masses, z
        )
        # Only a strict Rule 1a hand qualifies. All orientations here belong
        # to this same retained tree, including inward-facing components.
        ranks = rank_components(
            labels, [0] * len(labels), branches, None, 2 * max(depths)
        )
        tops = {atoms[i]: i for i in tree[0] if real[i]}
        shapes = {}
        arm_codes = []
        first = []
        nearest_widths = []
        seen_tags = set()
        nearest_atoms = set()
        repeated = False
        occurrence_hands = {}
        for side, v in enumerate(starts):
            top = tops[v]
            nodes = [top]
            for i in nodes:
                nodes.extend(tree[i][1:])
            codes = {}
            donors = []
            for i in reversed(nodes):
                atom = atoms[i]
                hand = 0
                if real[i] and atom in tags:
                    neighbors = {atoms[j]: j for j in tree[i]}
                    order = [ranks[facing[i, neighbors[w]]] for w in adj[atom]]
                    if len(set(order)) != 4:
                        return None
                    odd = sum(a < b for a, b in combinations(order, 2)) % 2
                    is_r = (tags[atom] == CW) != odd
                    occurrence_hands[i] = is_r
                    donors.append((depths[i], is_r, atom))
                    seen_tags.add(atom)
                    # Reflect the entire second ligand for the isomorphism.
                    hand = 1 + (is_r != bool(side))
                key = (
                    z[atom],
                    real[i],
                    marks[i],
                    hand,
                    tuple(sorted(codes[j] for j in tree[i][1:])),
                )
                codes[i] = shapes.setdefault(key, len(shapes))
            if not donors:
                return None
            depth = min(d for d, _, _ in donors)
            hands = set()
            for d, hand, atom in donors:
                if d != depth:
                    continue
                # Two paths to one physical site cannot supply independent
                # nearest references, even across opposite ring directions.
                repeated |= atom in nearest_atoms
                nearest_atoms.add(atom)
                hands.add(hand)
            nearest_widths.append(sum(d == depth for d, _, _ in donors))
            first.append((depth, hands.pop() if len(hands) == 1 else None))
            arm_codes.append(codes[top])
        if seen_tags != tags.keys():
            return None
        if (
            not restricted_mirror
            and not repeated
            and arm_codes[0] == arm_codes[1]
            and all(hand is not None for _, hand in first)
        ):
            # Reflection preserves every like/unlike pairing and all nearest
            # hands on a ray agree under every earlier branch order.
            return "5", 1 if first[0][1] else -1, first[0][0], len(tree)
        if min(nearest_widths) < 2:
            return None
        # Order reference branches by the retained Rule 1a/1b hierarchy.
        full_ranks = rank_components(labels, origins, branches, None, 2 * max(depths))
        outward = {i: full_ranks[facing[tree[i][0], i]] for i in range(1, len(tree))}
        result = compare_reference_populations(
            tuple(tops[v] for v in starts), atoms, tree, real, marks, z,
            depths, outward, occurrence_hands,
        )
        return (*result, len(tree)) if result is not None else None

    if core_mode != "consensus":
        return evaluate(core_mode == "full")
    full, suppressed = evaluate(True), evaluate(False)
    if full is None and suppressed is None:
        return None
    count = max(r[3] for r in (full, suppressed) if r is not None)
    if full is not None and suppressed is not None and full[:3] == suppressed[:3]:
        return (*full[:3], count)
    return None, 0, None, count
