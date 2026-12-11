"""Staged ligand priorities on saturated C/N/O backbones with H and halogen ports.

Store each real backbone atom's monovalent neighbours once as two lists of
local labels. In every occurrence's shallow AND deep row the halogens precede
all backbone children and hydrogens follow them (Rule 1a atomic number).
Within each terminal group the local and recursive orders coincide because
all entries are leaves. Their labels still occur in the parent row, one
sphere beyond the parent. A ring return has neither list.

Only backbone occurrences, including returns, enter the FIFO queue. To see
that suppressing terminal records preserves comparisons, consider stage 1a
until the first unequal record. Earlier equal rows fix the numbers of high
and low terminals and of intervening backbone children. Hence the omitted
empty records would have occurred in exactly the same positions in the two
queues. The first difference, or exhaustion, is preserved. At later stages
a tied complete 1a key aligns the 1a subtree classes in every deep child
order (each later stage refines them). Corresponding parents therefore have
the same high/low terminal counts; shallow order never enqueues a child.
At each height the same argument applies to sorting shorter child branches,
establishing the result by induction. The input's original return targets
and labels survive redirection to any real backbone occurrence. The focus's
own terminal ports are ordinary one-node candidates.

This is an order embedding on the *tuple of staged words*. A compact word
need not equal the expanded word, and a later stage viewed in isolation has
no such guarantee. Use a consistent duplicate mass convention. The backbone simple-path
tree may still be exponential.
"""
from collections import deque

from rdkit import Chem

from alkene_occurrence_priority import retained_tree
from alkene_rule1a_reporter import ReporterLimit
from fresh_isotope_priority import true_weight
from neutral_mancude import _localized


BACKBONE = {6, 7, 8}


class PendantPriority:
    """One original rooted tree, reusable for auxiliary comparisons at its real sites."""

    def __init__(self, mol, root, *, max_nodes=100_000, zero_duplicate_mass=False):
        explicit = Chem.AddHs(_localized(mol))
        if any(b.GetBondType() != Chem.BondType.SINGLE for b in explicit.GetBonds()):
            raise ValueError("Expected only single bonds")
        atoms = list(explicit.GetAtoms())
        z = [a.GetAtomicNum() for a in atoms]
        if type(root) is not int or not 0 <= root < len(z) or z[root] not in BACKBONE:
            raise ValueError("Expected a C, N or O root")
        if max_nodes < 1:
            raise ValueError("Expected a positive backbone occurrence limit")
        isotopes = [a.GetIsotope() for a in atoms]
        labels = [(v, (False, 0), true_weight(v, mass)) for v, mass in zip(z, isotopes)]
        adj = []
        self.terminals = []
        self.blocks = []
        for atom in atoms:
            neighbours = [a.GetIdx() for a in atom.GetNeighbors()]
            adj.append([v for v in neighbours if z[v] in BACKBONE])
            ports = {v: labels[v] for v in neighbours if z[v] not in BACKBONE}
            self.terminals.append(ports)
            # Full descending order refines every stage prefix among leaves.
            high = sorted((label for label in ports.values() if label[0] > 8), reverse=True)
            low = sorted((label for label in ports.values() if label[0] == 1), reverse=True)
            self.blocks.append(tuple((tuple(row[s] for row in high),
                                      tuple(row[s] for row in low)) for s in range(3)))
        physical, self.tree, self.real, origins, _, _, _ = retained_tree(
            root, z, adj, {}, isotopes, {}, max_nodes, ReporterLimit)
        self.physical = physical
        self.labels = [
            (z[v], (bool(origin), origin - len(z) if origin else 0), labels[v][2] if real else
             (0 if zero_duplicate_mass else true_weight(z[v], 0)))
            for v, origin, real in zip(physical, origins, self.real)
        ]

    def occurrence(self, path):
        """Locate a real occurrence by its original, simple physical atom path."""
        path = tuple(path)
        if not path or path[0] != self.physical[0] or len(set(path)) != len(path):
            raise ValueError("Expected a simple path starting at the original focus")
        q = 0
        for v in path[1:]:
            q = next((w for w in self.tree[q] if self.real[w] and self.physical[w] == v), None)
            if q is None:
                raise ValueError("Path does not reach a real backbone occurrence")
        return q

    def carrier_keys(self, path, *, max_rows=5_000_000):
        """Key every physical port after redirecting the retained tree to path's tip."""
        if max_rows < 1:
            raise ValueError("Expected a positive compact row limit")
        focus = self.occurrence(path)
        # Orient the entire retained skeleton away from this focus. The
        # original focus may now lie strictly inside a parent-facing branch.
        order = [focus]
        outgoing = {}
        parent = {focus: None}
        depth = {focus: 0}
        count = 0
        for q in order:
            children = [w for w in self.tree[q] if w != parent[q]]
            outgoing[q] = children
            for w in children:
                parent[w] = q
                depth[w] = depth[q] + 1
                count += 3 * depth[w]
                if count > max_rows:
                    raise ReporterLimit("Compact priority keys exceed the row limit")
            order.extend(children)

        keys = {q: () for q in order}
        for stage in range(3):
            records, deep_order = {}, {}
            for q in reversed(order[1:]):
                children = outgoing[q]
                shallow = sorted(children, key=lambda w: self.labels[w][:stage+1], reverse=True)
                deep = sorted(children, key=keys.__getitem__, reverse=True)
                deep_order[q] = deep
                high, low = self.blocks[self.physical[q]][stage] if self.real[q] else ((), ())
                records[q] = tuple(high + tuple(self.labels[w][stage] for w in row) + low
                                   for row in (shallow, deep))
                queue, word = deque([q]), []
                while queue:
                    w = queue.popleft()
                    word.append(records[w])
                    queue.extend(deep_order[w])
                keys[q] += ((self.labels[q][stage], tuple(word)),)

        result = {self.physical[q]: keys[q] for q in outgoing[focus]}
        for v, labels in self.terminals[self.physical[focus]].items():
            # A terminal port at the focus is a root candidate. Its incoming
            # label suffices; its own suppressed subtree contributes no rows.
            result[v] = tuple((label, ()) for label in labels)
        return result
