"""Retained auxiliary hands for exocyclic alkenes and tetrahedral ring centres."""

from collections import deque
from functools import cmp_to_key
from itertools import combinations, permutations

from alkene_occurrence_priority import directed_components, retained_tree
from mixed_ring_priority import CCW, CW, HALO_H, compare_donor_pairs
from rdkit import Chem

SINGLE = Chem.BondType.SINGLE
DOUBLE = Chem.BondType.DOUBLE
UNMARKED = Chem.ChiralType.CHI_UNSPECIFIED


def _ordered_auxiliary_rows(
    pair,
    children,
    depths,
    shallow_prior,
    prior_sign,
    classes,
    hands,
    kind,
    references,
    *,
    pair_list=False,
):
    """Compare fully signed rows of two retained subtrees with fixed references.

    For Rule 4b the two references may differ. Each lane sorts children in
    its own reference frame, then comparePairs visits parents breadth first.
    Rule 4c itself uses the shallow and deep rows of recursiveCompare.
    In Centres 1.0 the default Rule4b.compare returns zero away from the
    current root. Every child sort here is below that root. Only Rule 4b's
    own getRefSorter installs a fixed reference for those internal edges.
    """
    values, shallow, deep = {}, {}, {}

    # getRefSorter installs a fresh fixed-reference rule. When the outer
    # sorter reaches that rule on tied siblings, its own recursive sorter
    # contains only itself. The inherited edge order may have been changed
    # by earlier comparisons. Certify its sign across admitted initial
    # permutations, rather than sorting those descendants by constitution.
    raw = {}
    pure_shallow = {}
    pure_deep = {}
    profile = {}
    profile_ids = {}
    pure_cache = {}
    ambiguous = False

    def direct(a, b):
        va, vb = raw[a], raw[b]
        return 0 if va is None or vb is None else (va > vb) - (va < vb)

    def first_direct(xs, ys):
        return next((c for a, b in zip(xs, ys) if (c := direct(a, b))), 0)

    def insert_sort(order, cmp):
        out = list(order)
        for i in range(1, len(out)):
            while i:
                sign = cmp(out[i - 1], out[i])
                if sign is None:
                    return None
                if sign >= 0:
                    break
                out[i - 1], out[i] = out[i], out[i - 1]
                i -= 1
        return tuple(out)

    def pure_compare(a, b):
        immediate = direct(a, b)
        if immediate or (not children[a] and not children[b]):
            return immediate
        if (a, b) in pure_cache:
            return pure_cache[a, b]
        signs = {direct(a, b)}
        queue = deque([(a, b)])
        while 0 in signs and queue:
            x, y = queue.popleft()
            signs.remove(0)
            signs.update(
                first_direct(xs, ys) for xs in pure_shallow[x] for ys in pure_shallow[y]
            )
            if 0 not in signs:
                break
            signs.remove(0)
            nx, ny = len(children[x]), len(children[y])
            if nx != ny:
                signs.add(1 if nx > ny else -1)
                break
            xs, ys = pure_deep[x], pure_deep[y]
            if xs is None or ys is None:
                return None
            signs.add(first_direct(xs, ys))
            queue.extend(zip(xs, ys, strict=True))
        sign = signs.pop() if len(signs) == 1 else None
        pure_cache[a, b] = sign
        return sign

    def prepare_pure(node):
        orders = tuple(permutations(children[node]))
        pure_shallow[node] = {insert_sort(order, direct) for order in orders}
        selected = None
        key = None
        for order in orders:
            out = insert_sort(order, pure_compare)
            if out is None or any(profile[q] is None for q in out):
                break
            shape = tuple(profile[q] for q in out)
            if selected is None:
                selected, key = out, shape
            elif key != shape:
                break
        else:
            pure_deep[node] = selected
            profile[node] = profile_ids.setdefault((raw[node], key), len(profile_ids))
            return
        pure_deep[node] = profile[node] = None

    def ensure_pure(top):
        if top in pure_deep:
            return
        pending = [top]
        nodes = []
        while pending:
            node = pending.pop()
            nodes.append(node)
            pending.extend(q for q in children[node] if q not in pure_deep)
        for node in reversed(nodes):
            prepare_pure(node)

    def compare_nodes(a, b):
        if values[a] != values[b]:
            return (1 if values[a] > values[b] else -1), depths[a]
        queue = deque([(a, b)])
        while queue:
            left, right = queue.popleft()
            for order in (shallow, deep):
                lv = tuple(values[q] for q in order[left])
                rv = tuple(values[q] for q in order[right])
                if lv != rv:
                    return (1 if lv > rv else -1), depths[left] + 1
            queue.extend(zip(deep[left], deep[right], strict=True))
        return 0, None

    for top, ref in zip(pair, references, strict=True):
        nodes = []
        pending = [top]
        while pending:
            node = pending.pop()
            nodes.append(node)
            pending.extend(children[node])
        for node in reversed(nodes):
            value = 0
            if classes[node] == kind:
                if node not in hands:
                    return None
                # PairList scores like/unlike as 1/0. Rule 4c scores r/s
                # as 2/1 so both precede the zero for all other units.
                value = int(hands[node] == ref) + int(kind == 1)
            values[node] = value
            if kind == 2:
                raw[node] = value if classes[node] else None
            outgoing = children[node]
            shallow[node] = sorted(
                outgoing, key=lambda q: (shallow_prior(q), values[q]), reverse=True
            )

            def compare_children(a, b, parent=node):
                nonlocal ambiguous
                prior = prior_sign(parent, a, b)
                if prior:
                    return prior
                if kind == 1:
                    return compare_nodes(a, b)[0]
                immediate = direct(a, b)
                if immediate:
                    return immediate
                # The order of equal outward rows does not change the lane.
                if not compare_nodes(a, b)[0]:
                    return 0
                ensure_pure(a)
                ensure_pure(b)
                sign = pure_compare(a, b)
                if sign is None:
                    ambiguous = True
                    return 0
                return sign

            deep[node] = sorted(
                outgoing, key=cmp_to_key(compare_children), reverse=True
            )

    if ambiguous:
        return None
    if kind == 1:
        return compare_nodes(*pair)
    if pair_list:
        # Rule5New.fillPairs stores strict descriptors only.
        def strict_list(top):
            queue = deque([top])
            while queue:
                node = queue.popleft()
                if classes[node] == 2:
                    yield node
                queue.extend(deep[node])

        for a, b in zip(strict_list(pair[0]), strict_list(pair[1]), strict=True):
            if values[a] != values[b]:
                return (1 if values[a] else -1), depths[a]
        return 0, None
    queue = deque([pair])
    while queue:
        left, right = queue.popleft()
        if values[left] != values[right]:
            return (1 if values[left] else -1), depths[left]
        queue.extend(zip(deep[left], deep[right], strict=True))
    return 0, None


def _prefix_like_pairs(pair, children, depths, prior_sign, classes, hands, refs):
    """Rank tied sibling subtrees against one reference, retaining Rules 1–4a."""
    order = {}
    like = {}

    def compare(a, b):
        queue = deque([(a, b)])
        while queue:
            x, y = queue.popleft()
            if like[x] != like[y]:
                return (1 if like[x] else -1), depths[x]
            queue.extend(zip(order[x], order[y], strict=True))
        return 0, None

    for top, ref in zip(pair, refs, strict=True):
        pending = [top]
        nodes = []
        while pending:
            node = pending.pop()
            nodes.append(node)
            pending.extend(children[node])
        for node in reversed(nodes):
            if classes[node] == 2 and node not in hands:
                return None
            like[node] = classes[node] == 2 and hands[node] == ref

            def compare_children(a, b, parent=node):
                return prior_sign(parent, a, b) or compare(a, b)[0]

            order[node] = sorted(
                children[node], key=cmp_to_key(compare_children), reverse=True
            )
    return compare(*pair)


def _ring_donors(mol, z, adj, root, partner, first, second, sites):
    """Certify mirrored constitutional decoration and identify marked donor atoms."""
    cycles = [r for r in mol.GetRingInfo().AtomRings() if root in r]
    if len(cycles) != 1 or sites is None:
        return None
    cycle = cycles[0]
    n = len(cycle)
    start = cycle.index(root)
    step = 1 if cycle[(start + 1) % n] == first else -1
    ring = tuple(cycle[(start + step * i) % n] for i in range(n))
    if (ring[1], ring[-1]) != (first, second) or partner in ring:
        return None
    if any(z[v] != 6 for v in ring):
        return None

    seen = set(ring)
    if partner is not None:
        seen.add(partner)
    types = {}
    branches = {}
    donors = set()
    has_donor = set()
    forks = {}
    has_fork = set()
    nested = set()
    stereo_types = {}
    stereo = {}
    mirror = {}
    without_pseudo = {}
    stereo_sides = ([], [])

    def parity_bit(tag, frame):
        odd = sum(x > y for x, y in combinations(frame, 2)) % 2
        return 1 + ((tag == CW) ^ odd)

    def classify_twins(v, children, tag):
        for u in children:
            if u not in has_donor:
                continue
            twins = [q for q in children if branches[q] == branches[u]]
            if len(twins) == 1:
                continue
            if len(twins) != 2:
                return False
            a, b = twins
            if a in has_fork or b in has_fork:
                nested.add(v)
            if stereo[a] == stereo[b]:
                kind = 0
            elif stereo[a] == mirror[b]:
                kind = 1
            else:
                kind = 2
            if tag not in (CW, CCW, UNMARKED) or (kind and tag == UNMARKED):
                return False
            forks[v] = (a, b, kind)
            break
        return True

    edges = []
    sides = []
    for i, v in enumerate(ring):
        prev, nxt = ring[i - 1], ring[(i + 1) % n]
        bond = mol.GetBondBetweenAtoms(v, nxt)
        if (
            bond.GetBondType() == SINGLE
            and bond.GetStereo() == Chem.BondStereo.STEREONONE
        ):
            edges.append(0)
        elif bond.GetBondType() == DOUBLE and (v, nxt) in sites:
            geometry = sites[v, nxt].fixed
            if geometry not in (1, 2):
                return None
            edges.append(geometry)
        else:
            return None
        if mol.GetAtomWithIdx(v).GetIsotope():
            return None
        if v == root:
            sides.append(())
            for rows in stereo_sides:
                rows.append(((), 0))
            continue
        satellites = [a for a in adj[v] if a not in (prev, nxt)]
        stack = [(a, v, False) for a in satellites]
        while stack:
            u, parent, exiting = stack.pop()
            children = [a for a in adj[u] if a != parent]
            if not exiting:
                if u in seen:
                    return None
                seen.add(u)
                atom = mol.GetAtomWithIdx(u)
                link = mol.GetBondBetweenAtoms(u, parent)
                if (
                    atom.GetIsotope()
                    or link.GetBondType() != SINGLE
                    or link.GetStereo() != Chem.BondStereo.STEREONONE
                ):
                    return None
                stack.append((u, parent, True))
                stack.extend((a, u, False) for a in children)
            else:
                shape = tuple(sorted(branches[a] for a in children))
                tag = mol.GetAtomWithIdx(u).GetChiralTag()
                if z[u] == 6:
                    if len(shape) != 3 or not classify_twins(u, children, tag):
                        return None
                    if len(set(shape)) == 3:
                        if tag not in (CW, CCW):
                            return None
                        donors.add(u)
                    elif u not in forks and tag != UNMARKED:
                        return None
                elif z[u] not in HALO_H or children or tag != UNMARKED:
                    return None
                if u in donors or any(a in has_donor for a in children):
                    has_donor.add(u)
                branches[u] = types.setdefault((z[u], shape), len(types))
                if u in forks or any(a in has_fork for a in children):
                    has_fork.add(u)
                # A fixed rooted frame transports the tag between isomorphic
                # twigs. Reflection inverts each local tag before the children
                # are sorted in their own reflected frame.
                configured = u in donors or (u in forks and forks[u][2] != 0)
                for codes in (stereo, mirror, without_pseudo):
                    bit = 0
                    erased = codes is without_pseudo and u in forks and forks[u][2] == 1
                    if configured and not erased:
                        frame = [-1 if q == parent else codes[q] for q in adj[u]]
                        bit = parity_bit(tag, frame)
                        if codes is mirror:
                            bit = 3 - bit
                    key = (branches[u], bit, tuple(sorted(codes[q] for q in children)))
                    codes[u] = stereo_types.setdefault(key, len(stereo_types))
        key = tuple(sorted(branches[a] for a in satellites))
        sides.append(key)
        tag = mol.GetAtomWithIdx(v).GetChiralTag()
        if not classify_twins(v, satellites, tag):
            return None
        if len(key) == 1 and z[satellites[0]] == 1 and tag == UNMARKED:
            for rows, codes in zip(stereo_sides, (stereo, without_pseudo), strict=True):
                rows.append((tuple(codes[q] for q in satellites), 0))
            continue
        if len(key) != 2 or tag not in (UNMARKED, CW, CCW):
            return None
        if key[0] != key[1]:
            if tag == UNMARKED:
                return None
            donors.add(v)
        for rows, codes in zip(stereo_sides, (stereo, without_pseudo), strict=True):
            ring_bit = 0
            fork_kind = forks[v][2] if v in forks else 0
            if v in donors or (
                fork_kind and not (codes is without_pseudo and fork_kind == 1)
            ):
                frame = [
                    -2 if q == prev else -1 if q == nxt else codes[q] for q in adj[v]
                ]
                ring_bit = parity_bit(tag, frame)
            rows.append((tuple(sorted(codes[q] for q in satellites)), ring_bit))
    if not donors or any(
        sides[i] != sides[-i] or edges[i] != edges[-1 - i] for i in range(n)
    ):
        return None
    # A ring alkene can contribute its own Rule 4a unit kind. The paired-twig
    # certificate currently accounts only for tetrahedral units on these arms.
    if forks and any(edges):
        return None
    # Reversing the ring exchanges the two direction slots of the local
    # frame. At an absent unit a redundant input tag has no effect.
    reflection = tuple(
        all(
            rows[-i] == (codes, 3 - bit if bit else 0)
            for i, (codes, bit) in enumerate(rows)
        )
        for rows in stereo_sides
    )
    return donors, forks, nested, without_pseudo, reflection


def _is_fluorinated_ring_return(mol, z, adj, root, starts):
    """Recognize the H/F focus with two adjacent CH(CH(F)Cl) ring donors."""
    cycles = mol.GetRingInfo().AtomRings()
    if len(cycles) != 1 or root not in cycles[0]:
        return False
    ring = set(cycles[0])
    if any(z[v] != 6 for v in ring) or any(a.GetIsotope() for a in mol.GetAtoms()):
        return False
    for v in ring:
        satellites = [q for q in adj[v] if q not in ring]
        numbers = sorted(z[q] for q in satellites)
        if v == root:
            if numbers != [1, 9] or set(starts) != ring.intersection(adj[root]):
                return False
        elif v in starts:
            if numbers != [1, 6]:
                return False
            twig = next(q for q in satellites if z[q] == 6)
            if sorted(z[q] for q in adj[twig] if q != v) != [1, 9, 17]:
                return False
        elif numbers != [1, 1]:
            return False
    return True


def _branched_tetrahedral_return(mol, z, adj, root, certified):
    """Certify two achiral exterior trees at a saturated flat-fork ring focus."""
    rings = mol.GetRingInfo().AtomRings()
    if len(rings) != 1 or root not in rings[0]:
        return False
    ring = set(rings[0])
    _, forks, nested, _, _ = certified
    if (
        nested or not forks or any(kind != 2 for _, _, kind in forks.values())
        or any(a.GetIsotope() for a in mol.GetAtoms())
        or any(b.GetBondType() != SINGLE for b in mol.GetBonds())
    ):
        return False

    # Each exterior component is a saturated tree because this molecule
    # contains exactly one ring. Equal child subtrees exclude a stereogenic
    # carbon at that vertex, inductively from the leaves. Distinct root
    # shapes exclude constitutionally interchangeable exterior slots.
    types = {}
    shapes = {}
    caps = set(adj[root]) - ring
    if len(caps) != 2:
        return False
    for cap in caps:
        stack = [(cap, root, False)]
        while stack:
            v, parent, exiting = stack.pop()
            children = [w for w in adj[v] if w != parent]
            if not exiting:
                if mol.GetAtomWithIdx(v).GetChiralTag() != UNMARKED:
                    return False
                stack.append((v, parent, True))
                stack.extend((w, v, False) for w in children)
                continue
            daughters = tuple(sorted(shapes[w] for w in children))
            if z[v] == 6:
                if len(daughters) != 3 or len(set(daughters)) == 3:
                    return False
            elif children or z[v] not in HALO_H:
                return False
            key = (z[v], daughters)
            shapes[v] = types.setdefault(key, len(types))
    return len({shapes[v] for v in caps}) == 2


def compare_retained_ring_donors(
    mol,
    z,
    adj,
    extra,
    offsets,
    root,
    partner,
    starts,
    sites,
    limit,
    limit_error,
    rank_components,
):
    """Compare two ring directions, retaining the full root for auxiliary hands.

    An alkene supplies its opposite endpoint as partner. A tetrahedral focus
    supplies None and retains both exterior ligands for rerooted comparisons.
    """
    unresolved = (None, 0, None, 0)
    if partner is not None and mol.GetBondBetweenAtoms(root, partner).IsInRing():
        return unresolved
    certified = _ring_donors(mol, z, adj, root, partner, *starts, sites)
    if certified is None:
        return unresolved

    def evaluate(*, prefix=False, core_partner=None):
        retained = retained_tree(
            root, z, adj, extra, offsets, {}, limit, limit_error,
            core_partner=core_partner,
        )
        return _compare_donor_tree(
            mol, z, adj, partner, starts, certified, retained, rank_components, prefix
        )

    if partner is None and not _is_fluorinated_ring_return(mol, z, adj, root, starts):
        if not _branched_tetrahedral_return(mol, z, adj, root, certified):
            return unresolved
        # A single-bonded focus has no alternative core duplication convention.
        # Assign the occurrence hands and sort tied junctions on its full tree.
        result = evaluate(prefix=True)
        return result if result[0] == "4b" else (None, 0, None, result[3])

    result = evaluate()
    _, forks, nested, _, _ = certified
    if (
        result[0] not in ("4b", "ambiguous-4b")
        or partner is None
        or not forks
        or nested
    ):
        return result

    # A determinate legacy comparison can still have sorted descendants
    # without the earlier rules. Recompute every flat-fork Rule 4b decision
    # with the complete prefix, including the hands used as auxiliary labels.
    first = evaluate(prefix=True)
    if first[0] != "4b":
        return None, 0, None, first[3]
    second = evaluate(prefix=True, core_partner=partner)
    if first[:3] != second[:3]:
        return None, 0, None, max(first[3], second[3])
    return second


def _compare_donor_tree(
    mol, z, adj, partner, starts, certified, retained, rank_components, prefix
):
    donors, forks, nested, without_pseudo, reflection = certified
    atoms, tree, real, marks, masses, depths, _ = retained
    if partner is None and reflection[0]:
        return "tie", 0, None, len(tree)
    full_ranks = None
    facing = None

    def branch_rank(node, child):
        nonlocal facing, full_ranks
        if full_ranks is None:
            facing, _, branches, labels, origins, weights = directed_components(
                atoms, tree, marks, masses, z
            )
            full_ranks = rank_components(
                labels, origins, branches, None, 2 * max(depths), weights
            )
        return full_ranks[facing[node, child]]

    def hand(node):
        v = atoms[node]
        by_atom = {atoms[q]: q for q in tree[node]}
        ns = [by_atom[u] for u in adj[v]]
        local = [
            (
                z[atoms[q]],
                tuple(
                    sorted((z[atoms[a]] for a in tree[q] if a != node), reverse=True)
                ),
            )
            for q in ns
        ]
        if len(set(local)) < 4:
            local = [branch_rank(node, q) for q in ns]
            if len(set(local)) < 4:
                return None
        odd = sum(a < b for a, b in combinations(local, 2)) % 2
        return (mol.GetAtomWithIdx(v).GetChiralTag() == CW) != odd

    if forks:
        # Only the two outward arms enter the comparison. Material beyond the
        # opposite axis end remains available for rerooted carrier rankings.
        tops = tuple(
            next(q for q in tree[0] if real[q] and atoms[q] == v) for v in starts
        )
        classes = [0] * len(tree)
        hands = {}
        fork_nodes = []
        stack = list(tops)
        while stack:
            node = stack.pop()
            v = atoms[node]
            if not real[node]:
                continue
            if v in donors:
                hands[node] = hand(node)
                if hands[node] is None:
                    return None, 0, None, len(tree)
                classes[node] = 2
            if v in forks:
                a, b, kind = forks[v]
                ranks = {atoms[q]: branch_rank(node, q) for q in tree[node]}
                if ranks[a] != ranks[b] or len(set(ranks.values())) != 3:
                    return None, 0, None, len(tree)
                classes[node] = kind
                fork_nodes.append(node)
            stack.extend(tree[node][1:])
        if reflection[0]:
            # A configuration-preserving atom permutation exchanges the two
            # ligands, independently of any rule used inside their subtrees.
            return "tie", 0, None, len(tree)

        # On saturated matched arms the post-constitutional sequence comparison
        # can be applied to the Rule 4a ordinals at every occurrence.
        children = [tuple(ns[1:]) if i else tuple(ns) for i, ns in enumerate(tree)]
        labels = [z[v] for v in atoms]
        height = max(depths)

        def class_order(pair):
            return rank_components(
                labels, marks, children, pair, height, masses, classes
            )

        def spheres(first):
            level = [first]
            while level:
                yield level
                level = [q for node in level for q in children[node]]

        def nested_class_order(left, right):
            # The two twigs have identical constitutional shape. Uniform
            # earlier spheres tie. Disjoint ordered ranges in the first
            # nonuniform sphere certify the sign under every sibling order.
            for ls, rs in zip(spheres(left), spheres(right), strict=True):
                lv, rv = [classes[q] for q in ls], [classes[q] for q in rs]
                if min(lv) == max(lv) == min(rv) == max(rv):
                    continue
                if min(lv) >= max(rv):
                    return 1
                if max(lv) <= min(rv):
                    return -1
                break
            else:
                return 0
            rule, sign, _ = class_order((left, right))
            return sign if rule == "Centres-3" else 0

        def first_hand(top):
            for level in spheres(top):
                observed = {hands.get(q) for q in level if classes[q] == 2}
                if observed:
                    return observed.pop() if len(observed) == 1 else None
            return None

        def uniform_rows(left, right, kind):
            # If each occupied sphere has a uniform hand, its contribution
            # is independent of any ordering among its occupied positions.
            for ls, rs in zip(spheres(left), spheres(right), strict=True):
                lv = [hands.get(q) for q in ls if classes[q] == kind]
                rv = [hands.get(q) for q in rs if classes[q] == kind]
                if len(lv) != len(rv):
                    return
                if lv:
                    if (
                        None in lv
                        or None in rv
                        or len(set(lv)) != 1
                        or len(set(rv)) != 1
                    ):
                        return
                    yield depths[ls[0]], lv[0], rv[0]

        def relative_order(left, right):
            rows = uniform_rows(left, right, 2)
            reference = next(rows, None)
            if reference is not None:
                for sphere, a, b in rows:
                    if (a == reference[1]) != (b == reference[2]):
                        return 1 if a == reference[1] else -1, sphere
            return 0, None

        prior_cache = {}

        def prior_sign(node, a, b):
            if (a, b) not in prior_cache:
                la, lb = branch_rank(node, a), branch_rank(node, b)
                sign = (la > lb) - (la < lb)
                if not sign:
                    sign = nested_class_order(a, b)
                prior_cache[a, b] = sign
                prior_cache[b, a] = -sign
            return prior_cache[a, b]

        def ordered(pair, kind, refs):
            return _ordered_auxiliary_rows(
                pair,
                children,
                depths,
                lambda q: (labels[q], marks[q], masses[q], classes[q]),
                prior_sign,
                classes,
                hands,
                kind,
                refs,
            )

        def like_pairs(pair):
            result = relative_order(*pair)
            if result[0]:
                return result
            refs = tuple(first_hand(top) for top in pair)
            if None in refs:
                return None
            if prefix:
                return _prefix_like_pairs(
                    pair, children, depths, prior_sign, classes, hands, refs
                )
            return ordered(pair, 2, refs)

        def pseudo_order(pair):
            # The caller certifies that Rule 4b ties.
            for sphere, a, b in uniform_rows(*pair, 1):
                if a != b:
                    return 1 if a else -1, sphere
            return ordered(pair, 1, (True, True))

        def fixed_reference_order(pair):
            # Rule5New compares the R-reference lists and S-reference lists.
            # Its branch sorter includes Rule 4c before the fixed reference.
            for top in pair:
                if any(
                    classes[q] == 1 and q not in hands
                    for level in spheres(top)
                    for q in level
                ):
                    return None

            def through_pseudo(parent, a, b):
                prior = prior_sign(parent, a, b)
                if prior:
                    return prior
                result = pseudo_order((a, b))
                return result[0]

            def shallow(q):
                pseudo = 1 + int(hands[q]) if classes[q] == 1 else 0
                return labels[q], marks[q], masses[q], classes[q], pseudo

            results = []
            for ref in (True, False):
                result = _ordered_auxiliary_rows(
                    pair,
                    children,
                    depths,
                    shallow,
                    through_pseudo,
                    classes,
                    hands,
                    2,
                    (ref, ref),
                    pair_list=True,
                )
                if result is None:
                    return None
                results.append(result)
            (r_sign, sphere), (s_sign, _) = results
            if not r_sign:
                return None
            return r_sign, sphere, 2 if r_sign == s_sign else 1

        def fork_hand(node, a, b, sign):
            ns = {atoms[q]: q for q in tree[node]}
            order = [
                (branch_rank(node, ns[v]), v == (a if sign > 0 else b))
                for v in adj[atoms[node]]
            ]
            odd = sum(x < y for x, y in combinations(order, 2)) % 2
            return (mol.GetAtomWithIdx(atoms[node]).GetChiralTag() == CW) != odd

        for node in reversed(fork_nodes):
            v = atoms[node]
            a, b, kind = forks[v]
            if not kind:
                continue
            ns = {atoms[q]: q for q in tree[node]}
            pair = ns[a], ns[b]
            sign = 0
            if kind == 1:
                # Configured mirror twigs tie under like/unlike pairing and
                # under r/s. Opposite uniform first hands settle Rule 5.
                left, right = (first_hand(q) for q in pair)
                if left is not None and right is not None and left != right:
                    sign = 1 if left else -1
            elif v in nested:
                sign = nested_class_order(*pair)
                if not sign:
                    like = like_pairs(pair)
                    sign = like[0] if like is not None else 0
                    # Erasing pseudo tags preserves all strict hands, provided
                    # no ordinary fork in these twigs itself depended on them.
                    if not sign and (
                        like is not None
                        or (
                            without_pseudo[a] == without_pseudo[b]
                            and not any(
                                atoms[q] in forks and classes[q] == 2
                                for top in pair
                                for level in spheres(top)
                                for q in level
                            )
                        )
                    ):
                        pseudo = pseudo_order(pair)
                        sign = pseudo[0] if pseudo is not None else 0
                        if pseudo is not None and not sign:
                            last = fixed_reference_order(pair)
                            if last is not None:
                                sign, _, classes[node] = last
            else:
                # Flat mixed twins have the same strict-donor positions.
                # Their absolute order can contribute to an enclosing
                # comparison, including the central bond's Rule 4b reading.
                like = like_pairs(pair)
                sign = like[0] if like is not None else 0
            if sign:
                hands[node] = fork_hand(node, a, b, sign)
            elif v in nested:
                # Nonmirror graph configurations can still be distinguished
                # only by a pseudoasymmetric Rule 5 comparison.
                return None, 0, None, len(tree)

        rule, sign, sphere = class_order(tops)
        if rule == "Centres-3":
            return "4a", sign, sphere, len(tree)
        if rule is not None:
            return None, 0, None, len(tree)

        # An unsigned fork still has a certified kind. uniform_rows stops
        # before using any missing hand, and accepts a decision only from a
        # completely known uniform prefix through the decisive sphere.
        signed = all(q in hands for q, kind in enumerate(classes) if kind == 2)
        if prefix and not signed:
            if partner is None:
                return None, 0, None, len(tree)
            # A known uniform prefix suffices even if later forks are unsigned.
            sign, sphere = relative_order(*tops)
            if sign:
                return "4b", sign, sphere, len(tree)
            return None, 0, None, len(tree)
        like = like_pairs(tops)
        if like is not None and like[0]:
            return "4b", *like, len(tree)
        if like is not None or (
            reflection[1] and all(kind < 2 for _, _, kind in forks.values())
        ):
            pseudo = pseudo_order(tops)
            if pseudo is not None and pseudo[0]:
                return "4c", *pseudo, len(tree)
            if pseudo is not None:
                last = fixed_reference_order(tops)
                if last is not None and last[2] == 1:
                    sign, sphere, _ = last
                    return "5", sign, sphere, len(tree)
        # Retry only a fully signed, flat alkene comparison whose fixed-reference
        # child sorting was ambiguous. All other refusals keep their meaning.
        if (
            not prefix
            and partner is not None
            and not nested
            and like is None
            and signed
            and all(first_hand(top) is not None for top in tops)
        ):
            return "ambiguous-4b", 0, None, len(tree)
        return None, 0, None, len(tree)

    def occurrences(start):
        first = next(q for q in tree[0] if real[q] and atoms[q] == start)
        stack = [first]
        visited = []
        by_sphere = {}
        while stack:
            node = stack.pop()
            visited.append(node)
            if atoms[node] in donors and real[node]:
                by_sphere.setdefault(depths[node], []).append(node)
            # The incoming edge is first for every nonroot tree node.
            stack.extend(tree[node][1:])
        if all(len(group) == 1 for group in by_sphere.values()):
            return by_sphere

        # At equal depth the first divergent pair of sibling edges sets
        # precedence. Prune donor-free branches, then visit the remaining
        # children in constitutional order within each parent. Rule 4b's
        # reference-dependent sorter cannot reverse a strict earlier rule.
        occupied = {node for group in by_sphere.values() for node in group}
        ordered_children = {}
        for node in reversed(visited):
            children = [q for q in tree[node][1:] if q in occupied]
            if len(children) > 1:
                ranks = {q: branch_rank(node, q) for q in children}
                if len(set(ranks.values())) < len(children):
                    return None
                children.sort(key=ranks.__getitem__, reverse=True)
            if children:
                occupied.add(node)
                ordered_children[node] = children
        by_sphere.clear()
        stack = [first]
        while stack:
            node = stack.pop()
            if atoms[node] in donors and real[node]:
                by_sphere.setdefault(depths[node], []).append(node)
            stack.extend(reversed(ordered_children.get(node, ())))
        return by_sphere

    left, right = (occurrences(v) for v in starts)
    if left is None or right is None or left.keys() != right.keys():
        return None, 0, None, len(tree)
    # Rule 4a needs the complete list of unit kinds. Establish that all
    # donor occurrences are constitutionally strict before using Rule 4b.
    pairs = []
    for sphere in sorted(left):
        if len(left[sphere]) != len(right[sphere]):
            return None, 0, None, len(tree)
        for u, v in zip(left[sphere], right[sphere], strict=True):
            a, b = hand(u), hand(v)
            if a is None or b is None:
                return None, 0, None, len(tree)
            pairs.append((a, b, sphere))
    rule, sign, sphere = compare_donor_pairs(pairs)
    return rule, sign, sphere, len(tree)


# Historical API for the exocyclic double-bond reader.
compare_exocyclic_donors = compare_retained_ring_donors
