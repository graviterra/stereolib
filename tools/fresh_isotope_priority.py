"""Read fresh-root Centres 1.0 Rules 1a, 1b and 2 from a neutral connection table.

Retains both the physical atom behind a duplicate and the constitutional rank
assigned to it. The result describes the supplied bond table, with explicit H
and an explicitly localized form of any aromatic bonds. Positive sign selects
the first singly attached port. The witness records the first decisive row.
"""
import argparse
from collections import deque
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import permutations
import json

from rdkit import Chem

from alkene_rule1a_reporter import ReporterLimit, _carrier_atoms, from_smiles
from neutral_mancude import _fractions, _localized

# Blue Obelisk values in the pinned Centres Isotope table. Rule 2 uses the
# integer mass number for an explicitly specified nuclide absent from that table.
NATURAL = {1: 1.007941, 6: 12.010736, 7: 14.006703, 8: 15.999405,
           9: 18.998403, 17: 35.452938, 35: 79.903528, 53: 126.904473}
EXPLICIT = {(1, 1): 1.007825, (1, 2): 2.014102, (6, 12): 12.0, (6, 13): 13.003355,
            (7, 14): 14.003074, (7, 15): 15.000109, (8, 16): 15.994915,
            (8, 17): 16.999132, (8, 18): 17.999161, (9, 19): 18.998403,
            (17, 35): 34.968853, (17, 37): 36.965903, (35, 79): 78.918337,
            (35, 81): 80.916291, (53, 127): 126.904473}


def true_weight(element, isotope):
    """Genuine-atom mass under the pinned table, including its integer fallback."""
    return EXPLICIT.get((element, isotope), isotope) if isotope else NATURAL[element]


@dataclass(frozen=True)
class Occurrence:
    atom: int
    emitter: int
    kind: str
    element: int
    rank: Fraction
    isotope: int
    sphere: int
    target_depth: int | None = None

    def weight(self):
        return true_weight(self.element, self.isotope)


@dataclass(eq=False)
class _Branch:
    label: Occurrence
    path: tuple[int, ...] = ()
    children: list | None = None


@dataclass(frozen=True)
class Order:
    sign: int
    rule: str | None
    phase: str | None
    first: Occurrence | None
    second: Occurrence | None


def _sign(a, b):
    return int(a > b) - int(a < b)


def _compare(a, b, rule, effective_mass, zero_duplicate_mass=False):
    if rule == 0:
        return _sign(a.rank, b.rank)
    if rule == 1:
        # Ring returns outrank all other nodes. Within returns the earlier
        # target wins. Absolute target depths share a root for every query.
        if a.target_depth is None or b.target_depth is None:
            return _sign(a.target_depth is not None, b.target_depth is not None)
        return _sign(b.target_depth, a.target_depth)
    if zero_duplicate_mass:
        return _sign(a.weight() if a.kind == "real" else 0,
                     b.weight() if b.kind == "real" else 0)
    if a.isotope == b.isotope == 0:
        return 0
    if effective_mass:
        # Experimental alternative. In a tied constitutional rank block
        # containing a specified atom the rank is an actual integer element.
        def weight(node):
            if node.kind == "bond" and node.rank in NATURAL:
                return NATURAL[node.rank]
            return node.weight()
        return _sign(weight(a), weight(b))
    return _sign(a.weight(), b.weight())


def occurrence_forest(mol, focus, ports, *, max_nodes=100_000):
    """Build lazy single-entry branches with a common root and shared size limit."""
    if max_nodes < 1:
        raise ValueError("Expected a positive node limit")
    localized = _localized(mol)
    fractions = _fractions(localized)
    m = Chem.AddHs(localized)
    ports = tuple(ports)
    if len(ports) < 2 or len(set(ports)) != len(ports):
        raise ValueError("Choose at least two distinct ports")
    for port in ports[1:]:
        _carrier_atoms(m, focus, (ports[0], port), carbon_root=False)
    atoms = list(m.GetAtoms())
    count = 0

    def occurrence(v, parent, kind, depth, target=None):
        nonlocal count
        count += 1
        if count > max_nodes:
            raise ReporterLimit("Source path tree exceeds the node limit")
        z = atoms[v].GetAtomicNum()
        rank = Fraction(z)
        if kind == "bond" and parent < len(fractions):
            n, d = fractions[parent]
            if d > 1:
                rank = Fraction(n, d)
        mass = atoms[v].GetIsotope() if kind == "real" else 0
        return _Branch(Occurrence(v, parent, kind, z, rank, mass, depth, target))

    def children(node):
        if node.children is not None:
            return node.children
        row = []
        path = node.path
        if path:
            v = path[-1]
            for bond in sorted(atoms[v].GetBonds(), key=lambda b: b.GetIdx()):
                w = bond.GetOtherAtomIdx(v)
                if w != path[-2]:
                    if w in path:
                        child = occurrence(w, v, "ring", len(path), path.index(w))
                    else:
                        child = occurrence(w, v, "real", len(path))
                        child.path = (*path, w)
                    row.append(child)
                if w == path[-2] == focus:
                    continue
                for _ in range(int(bond.GetBondTypeAsDouble()) - 1):
                    row.append(occurrence(w, v, "bond", len(path)))
        node.children = row
        return row

    roots = tuple(occurrence(v, focus, "real", 1) for v in ports)
    for node, port in zip(roots, ports):
        node.path = (focus, port)
    return roots, children


def compare_carriers(mol, focus, ports, *, max_nodes=100_000, max_steps=5_000_000,
                     effective_mass=False, zero_duplicate_mass=False):
    """Compare a pair under the stock prefix or a specified duplicate-mass convention.

    zero_duplicate_mass uses the duplicate assignment proposed by Hanson et al.
    (2018), holding the earlier subrules and the genuine-atom weight table fixed.
    """
    if max_steps < 1 or (effective_mass and zero_duplicate_mass):
        raise ValueError("Expected a positive comparison limit and at most one mass convention")
    ports = tuple(ports)
    if len(ports) != 2:
        raise ValueError("Choose exactly two ports for a pair comparison")
    (a, b), children = occurrence_forest(mol, focus, ports, max_nodes=max_nodes)
    steps = 0

    def direct(a, b, rule):
        nonlocal steps
        steps += 1
        if steps > max_steps:
            raise ReporterLimit("Source comparison exceeds the comparison limit")
        return _compare(a.label, b.label, rule, effective_mass, zero_duplicate_mass)

    def prioritise(children, last_rule, deep):
        # Equal entries keep their current position. The same lists are reused
        # after each stage, as in the source digraph. A scalar key or immutable
        # memoised sort would impose additional order on mass-unspecified ties.
        for i in range(1, len(children)):
            j = i
            while j > 0:
                a, b = children[j - 1], children[j]
                sign = 0
                for rule in range(last_rule + 1):
                    sign = recursive(a, b, rule)[0] if deep else direct(a, b, rule)
                    if sign:
                        break
                if sign >= 0:
                    break
                children[j - 1], children[j] = b, a
                j -= 1

    def recursive(a, b, rule):
        sign = direct(a, b, rule)
        if sign:
            return sign, "node", a.label, b.label
        queue = deque([(a, b)])
        while queue:
            u, v = queue.popleft()
            us, vs = children(u), children(v)
            for deep in (False, True):
                prioritise(us, rule, deep)
                prioritise(vs, rule, deep)
                for p, q in zip(us, vs):
                    sign = direct(p, q, rule)
                    if sign:
                        return sign, "recursive sort" if deep else "shallow sort", p.label, q.label
                    if deep:
                        queue.append((p, q))
                if not deep and len(us) != len(vs):
                    return _sign(len(us), len(vs)), "child count", u.label, v.label
        return 0, None, None, None

    for stage, name in enumerate(("1a", "1b", "2")):
        sign, phase, u, v = recursive(a, b, stage)
        if sign:
            return Order(sign, name, phase, u, v)
    return Order(0, None, None, None, None)


@dataclass(frozen=True)
class PriorityAudit:
    ports: tuple[int, ...]
    signs: tuple[tuple[int, ...], ...]
    classes: tuple[tuple[int, ...], ...] | None
    failure: str | None
    witness: tuple[int, ...]


def audit_carriers(mol, focus, ports, **options):
    """Return the descending priority classes or a two- or three-port obstruction."""
    ports = tuple(ports)
    if len(ports) < 2 or len(set(ports)) != len(ports):
        raise ValueError("Choose at least two distinct ports")
    signs = tuple(tuple(0 if a == b else compare_carriers(mol, focus, (a, b), **options).sign
                        for b in ports) for a in ports)
    indices = range(len(ports))
    for i, j in permutations(indices, 2):
        if signs[i][j] != -signs[j][i]:
            return PriorityAudit(ports, signs, None, "asymmetry", (ports[i], ports[j]))
    for i, j, k in permutations(indices, 3):
        if signs[i][j] >= 0 and signs[j][k] >= 0 and signs[k][i] > 0:
            reason = "strict cycle" if min(signs[i][j], signs[j][k]) > 0 else "inconsistent tie"
            return PriorityAudit(ports, signs, None, reason, (ports[i], ports[j], ports[k]))
    # In a total preorder the number of strictly lower ports is constant on
    # each tie class and strictly increases from one class to the next.
    levels = {}
    for p, row in zip(ports, signs):
        levels.setdefault(row.count(1), []).append(p)
    classes = tuple(tuple(levels[s]) for s in sorted(levels, reverse=True))
    return PriorityAudit(ports, signs, classes, None, ())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--end", required=True, type=int)
    parser.add_argument("--ports", required=True, type=int, nargs="+")
    mass = parser.add_mutually_exclusive_group()
    mass.add_argument("--zero-duplicate-mass", action="store_true",
                      help="give all terminal duplicates zero mass under Rule 2")
    mass.add_argument("--effective-mass", action="store_true",
                        help="study the alternative natural mass of the effective element")
    args = parser.parse_args()
    try:
        reader = compare_carriers if len(args.ports) == 2 else audit_carriers
        reading = reader(from_smiles(args.smiles), args.end, args.ports,
                         effective_mass=args.effective_mass, zero_duplicate_mass=args.zero_duplicate_mass)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(reading), default=str))
