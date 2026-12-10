"""Read a fresh carbon-rooted ligand comparison through Centres Rules 1a, 1b and 2.

The two physical carriers attach to the reporter's central carbon in the order
in which they attach to the source alkene end. With the reporter's clockwise
frame, R selects the first carrier and S the second. The returned molecule can
also be read or drawn independently. The no_mixed_child_row flag checks whether
any source parent has both a ring duplicate and an isotopically specified real child.
It is diagnostic. Sorting a common multiset of natural-mass duplicates preserves
the order of the genuine isotope lists, including for mixed rows. A tie covers
the three named sequence stages. Later stereochemical rules are outside this readout.
Stock mancude bond-copy ranks are used unless localized=True. Where a normalized
copy could change a mass comparison, verify this pair against the physical
occurrence tree. If the two signs differ, the CLI reports the source witness.
"""

import argparse
from dataclasses import asdict, dataclass
import json

from alkene_rule1a_reporter import (
    ReporterLimit,
    _alkene_ports,
    _carrier_atoms,
    _carrier_domain,
    _copy_overrides,
    _expanded,
    _origin_layout,
    _origins_determined_by_sphere,
    _hand,
    _probe,
    _validate_domain,
    from_smiles,
)
from rdkit import Chem
from fresh_isotope_priority import compare_carriers as physical_order
from neutral_mancude import _localized


# Preserve the source order relative to each element's natural atomic weight.
# These labels describe computational reporters; several fluorine isotopes decay.
# No source mass is copied onto a duplicate occurrence.
MASS_PROXY = {(1, 1): 18, (1, 2): 20, (1, 3): 21,
              (6, 12): 28, (6, 13): 29, (6, 14): 30,
              (7, 14): 30, (7, 15): 32,
              (8, 16): 72, (8, 17): 73, (8, 18): 74}

class PhysicalMassComparison(ValueError):
    """The ordinary acyclic reporter and the physical source give different signs."""

    def __init__(self, reading):
        self.reading = reading
        super().__init__("Physical duplicate mass changes this pair; see the source comparison")


@dataclass(frozen=True)
class MolecularReporter:
    molecule: Chem.Mol
    ports: tuple[int, int]
    source_height: int
    spacer_length: int
    duplicates: int
    no_mixed_child_row: bool
    grafted_duplicates: int

    def clockwise(self):
        return _hand(self.molecule)


def build(mol, bond_index, focus, *, max_depth=128, max_atoms=100_000, compact=False, localized=False,
          zero_duplicate_mass=False):
    """Encode ring-closure spans in terminal constitution and genuine isotope ranks by mass."""
    m = Chem.AddHs(_localized(mol)) if zero_duplicate_mass else _expanded(mol)
    domain = range(m.GetNumAtoms())
    _validate_domain(m, domain)
    ports = _alkene_ports(m, bond_index, focus)
    return _build(m, focus, ports, domain, max_depth, max_atoms, compact, localized, zero_duplicate_mass)


def build_carriers(mol, focus, ports, *, max_depth=128, max_atoms=100_000, compact=False, localized=False,
          zero_duplicate_mass=False):
    """Encode a specified pair of singly attached H/C/N/O ligands at a neutral carbon."""
    m = Chem.AddHs(_localized(mol)) if zero_duplicate_mass else _expanded(mol)
    ports = tuple(ports)
    domain = _carrier_domain(m, focus, ports)
    return _build(m, focus, ports, domain, max_depth, max_atoms, compact, localized, zero_duplicate_mass)


def _build(m, focus, ports, domain, max_depth, max_atoms, compact, localized, zero_duplicate_mass):
    if min(max_depth, max_atoms) < 1:
        raise ValueError("Expected positive depth and atom budgets")
    for idx in domain:
        atom = m.GetAtomWithIdx(idx)
        if atom.GetIsotope() and (atom.GetAtomicNum(), atom.GetIsotope()) not in MASS_PROXY:
            raise ValueError("Expected natural H/C/N/O or a supported H, C, N or O isotope")
    selected = _carrier_atoms(m, focus, ports)
    copies = _copy_overrides(m, focus, selected, localized)
    mass_elements = {m.GetAtomWithIdx(i).GetAtomicNum() for i in selected if i != focus
                     and m.GetAtomWithIdx(i).GetIsotope()}
    check_physical = any(label in mass_elements for label in copies.values())
    options = {"copy_labels": copies} if copies else {}
    occurrences, real = {}, {}
    base, complete = _probe(m, focus, ports, max_depth, max_atoms, occurrences, real, **options)
    if not complete:
        raise ReporterLimit("Source tree exceeds the depth budget")

    # _probe numbers every child after its parent in its rooted single-bond tree.
    distance = [0] * base.GetNumAtoms()
    parents = [0] * base.GetNumAtoms()
    for bond in base.GetBonds():
        parent, child = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        distance[child] = 1 + distance[parent]
        parents[child] = parent
    height = max(distance)
    # A full isotope read can omit all grafts if the complete Rule 1a tree
    # already determines the ring marks. Keep the expanded form on request.
    grafts = {} if compact and _origins_determined_by_sphere(base, occurrences) else occurrences
    spacer = 0 if compact and not grafts else height + 1
    ranks, leaves = _origin_layout(grafts)
    if base.GetNumAtoms() + len(grafts) * (spacer + 2 * leaves - 1) > max_atoms:
        raise ReporterLimit("Structural origin code exceeds the reporter atom budget")

    rw = Chem.RWMol(base)
    ring_parents = {parents[node] for node, (_, span) in occurrences.items() if span}
    enriched_parents = set()
    masses = MASS_PROXY
    if copies:
        # The expanded alphabet represents N with As+ and O with Se.
        masses = {**MASS_PROXY, (7, 14): 74, (7, 15): 76,
                  (8, 16): 78, (8, 17): 80, (8, 18): 82}
    for node, physical in real.items():
        source = m.GetAtomWithIdx(physical)
        if source.GetIsotope():
            rw.GetAtomWithIdx(node).SetIsotope(masses[source.GetAtomicNum(), source.GetIsotope()])
            enriched_parents.add(parents[node])
    no_mixed_child_row = ring_parents.isdisjoint(enriched_parents)

    def attach(parent, element):
        idx = rw.AddAtom(Chem.Atom(element))
        rw.AddBond(parent, idx, Chem.BondType.SINGLE)
        return idx

    # All duplicate proxies (including ordinary bond copies) get the same spacer and
    # balanced carbon tree. Its left-packed terminal Si atoms encode the rank.
    # Terminal C and Si both complete their valences with three natural H.
    for duplicate, (sphere, span) in grafts.items():
        parent = duplicate
        for _ in range(spacer):
            parent = attach(parent, 6)
        todo = [(parent, leaves, ranks[sphere][span] if span else 0)]
        while todo:
            parent, width, marked = todo.pop()
            idx = attach(parent, 14 if width == 1 and marked else 6)
            if width > 1:
                half = width // 2
                todo.extend(
                    ((idx, half, max(0, marked - half)), (idx, half, min(half, marked)))
                )
    reporter = rw.GetMol()
    Chem.SanitizeMol(reporter)
    reporter.GetAtomWithIdx(0).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    result = MolecularReporter(
        reporter, ports, height, spacer, len(occurrences), no_mixed_child_row, len(grafts)
    )
    if check_physical and not zero_duplicate_mass:
        reading = physical_order(m, focus, ports, max_nodes=max_atoms)
        if result.clockwise() != {0: None, 1: "R", -1: "S"}[reading.sign]:
            raise PhysicalMassComparison(reading)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--bond", type=int)
    mode.add_argument("--ports", nargs=2, type=int, metavar=("A", "B"))
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--max-depth", type=int, default=128)
    parser.add_argument("--max-atoms", type=int, default=100_000)
    parser.add_argument("--compact", action="store_true",
                        help="omit origin grafts when element and sphere determine every duplicate mark")
    parser.add_argument("--localized", action="store_true", help="use literal bond-copy elements")
    parser.add_argument("--zero-duplicate-mass", action="store_true",
                        help="encode the Hanson duplicate-mass proposal with earlier stages fixed")
    args = parser.parse_args()
    try:
        mol = from_smiles(args.smiles)
        options = dict(max_depth=args.max_depth, max_atoms=args.max_atoms, compact=args.compact,
                       localized=args.localized, zero_duplicate_mass=args.zero_duplicate_mass)
        if args.ports is None:
            result = build(mol, args.bond, args.end, **options)
        else:
            result = build_carriers(mol, args.end, args.ports, **options)
    except PhysicalMassComparison as exc:
        print(json.dumps({"method": "physical source comparison", **asdict(exc.reading)}, default=str))
        raise SystemExit(0)
    except ValueError as exc:
        parser.error(str(exc))
    hand = result.clockwise()
    print(
        "ports",
        *result.ports,
        "clockwise",
        hand or "tie",
        "atoms",
        result.molecule.GetNumAtoms(),
        "no_mixed_child_row",
        result.no_mixed_child_row,
    )
    print(Chem.MolToSmiles(result.molecule))
