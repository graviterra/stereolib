"""Canonical, pair-independent priority keys for finite occurrence trees.

Each occurrence has one totally ordered local label per stage. At stage s,
the key begins with the root's local label s. For each parent popped from a
FIFO queue, append two rows of its children's labels s. The shallow row uses
descending local label tuples through s. The deep row uses descending tuples
of complete child keys through s. Enqueue in deep order. Lexicographic tuple
comparison checks the shallow common prefix, then its length, before the
deep row, exactly as the recursive pair comparison does.

Proof by induction on the maximum height of the trees compared. For leaves
the root label decides. For internal nodes the induction hypothesis identifies
every recursive child sort with sorting by child key prefixes. Shallow ties
have identical local labels. Deep ties have identical stage-s words. Each
word splits uniquely into its BFS levels: the number of parents in the next
level is the sum of the current row lengths. Swapping deeply tied children
therefore exchanges identical blocks of records at each subsequent level.
Neither sort's tie breaks affect the word. In a paired traversal, equal rows
give equal lengths and aligned queues. The first unequal row or root gives
precisely the sign of the word comparison, and exhaustion on equality is
simultaneous. Applying this argument to each stage proves that comparing
the tuple of stage keys implements the staged comparator for every height.
Thus ordering is a total preorder and independent of sibling insertion order.

The molecular adapter uses one fixed connection table and fresh root, the
native reader's occurrence generator and isotope table. It supplies keys
only for the two scalar mass policies. To see why effective mass is scalar
despite the shortcut on two unspecified masses, observe that a tied first
stage word decodes the rank-labelled tree in deep order. Split each level
among the children using their row lengths to recover the child words. All
later deep passes refine those first-stage child-key classes. They therefore
pair children of equal first-stage key and inductively preserve this property
at every queued parent. All later shallow passes keep the same rank blocks
and enqueue nothing. Consequently equality of the complete first stage alone
suffices to align ranks, including in the mass-stage subtree comparisons that
sort siblings. Local sibling comparisons compare mass only on a local prefix
tie. At integer rank all unspecified
effective weights agree; at strictly fractional rank every occurrence is an
unspecified bond duplicate. Zero duplicate mass is scalar directly. Fully
materializing keys can cost much more than a single shallow pair comparison.
"""
from collections import deque

from alkene_rule1a_reporter import ReporterLimit
from fresh_isotope_priority import NATURAL, occurrence_forest


def priority_keys(roots, children, local_labels, *, max_rows=5_000_000):
    """Return one tuple of stage words per root, under an aggregate row budget.

    children(node) enumerates finite immediate occurrences, including repeated
    slots. local_labels(node) supplies a nonempty tuple of consistent length.
    max_rows bounds the number of (shallow, deep) row pairs across all words
    of all subtrees, including leaf rows.
    """
    if max_rows < 1:
        raise ValueError("Expected a positive priority-key row limit")
    roots = tuple(roots)
    nodes = list(roots)
    depths = [0] * len(roots)
    labels, outgoing = [], []
    row_count = 0
    for i, node in enumerate(nodes):
        values = tuple(local_labels(node))
        if not values or (labels and len(values) != len(labels[0])):
            raise ValueError("Expected one local label per stage at every occurrence")
        # This occurrence contributes one record to every ancestor's word.
        row_count += (depths[i] + 1) * len(values)
        if row_count > max_rows:
            raise ReporterLimit("Canonical priority keys exceed the row limit")
        labels.append(values)
        start = len(nodes)
        nodes.extend(children(node))
        outgoing.append(range(start, len(nodes)))
        depths.extend([depths[i] + 1] * len(outgoing[-1]))

    if not nodes:
        return ()
    keys = [() for _ in nodes]
    for stage in range(len(labels[0])):
        deep_orders = [None] * len(nodes)
        records = [None] * len(nodes)
        for i in reversed(range(len(nodes))):
            shallow = sorted(outgoing[i], key=lambda j: labels[j][:stage + 1], reverse=True)
            deep = sorted(outgoing[i], key=keys.__getitem__, reverse=True)
            deep_orders[i] = deep
            records[i] = (tuple(labels[j][stage] for j in shallow),
                          tuple(labels[j][stage] for j in deep))
            queue = deque([i])
            word = []
            while queue:
                parent = queue.popleft()
                word.append(records[parent])
                queue.extend(deep_orders[parent])
            keys[i] += ((labels[i][stage], tuple(word)),)
    return tuple(keys[:len(roots)])


def carrier_keys(mol, focus, ports, *, policy="effective", max_nodes=100_000,
                 max_rows=5_000_000):
    """Key each singly attached molecular port under 'effective' or 'zero' mass."""
    if policy not in ("effective", "zero"):
        raise ValueError("Choose the 'effective' or 'zero' duplicate mass policy")
    roots, children = occurrence_forest(mol, focus, ports, max_nodes=max_nodes)

    def labels(node):
        atom = node.label
        depth = atom.target_depth
        origin = (depth is not None, -depth if depth is not None else 0)
        if policy == "zero" and atom.kind != "real":
            mass = 0
        elif atom.kind == "bond":
            # A strictly fractional rank is confined to unspecified duplicates.
            # All tied occurrences of that rank therefore share a sentinel.
            mass = NATURAL.get(atom.rank, 0)
        else:
            mass = atom.weight()
        return atom.rank, origin, mass

    return priority_keys(roots, children, labels, max_rows=max_rows)


def first_difference(left_key, right_key):
    """Return (sign, zero-based deciding stage), with (0, None) for a tie."""
    if len(left_key) != len(right_key):
        raise ValueError("Priority keys must have the same number of stages")
    for stage, (left, right) in enumerate(zip(left_key, right_key)):
        if left != right:
            return (1 if left > right else -1), stage
    return 0, None
