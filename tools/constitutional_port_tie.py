"""Decide complete fresh-root 1a/1b equality by a finite graph isomorphism test.

The comparison uses the Centres 1.0 ring-origin convention; each localized
multiple bond contributes terminal copies without a ring-origin mark. By default
their ranks include the neutral Centres mancude calculation. With --localized
use the explicit bond partner element for each copy. All
nonroot atoms carry their inventory of such copies grouped by element. With
--isotopes the label also retains the true atom's supported Rule 2 isotope.
The two singly attached ports are indexed in the hydrogen-expanded input.
"""
import argparse
from dataclasses import asdict, dataclass
import json

from rdkit import Chem

from alkene_isotope_order_reporter import MASS_PROXY
from alkene_rule1a_reporter import _carrier_atoms, _copy_overrides, _expanded, from_smiles
from cactus_port_equivalence import VALENCES
from fresh_isotope_priority import compare_carriers as physical_order, true_weight
from neutral_mancude import _localized, effective_copy_labels


@dataclass(frozen=True)
class PortEquality:
    tie: bool
    bond_order_exchange: bool
    atoms: tuple[int, ...]
    image: tuple[int, ...] | None
    bond_order_image: tuple[int, ...] | None
    physical_mass_replay: bool = False


def _marked_graph(mol, atoms, focus, mark, isotopes, inventories, scalar_mass):
    """Make all bonds single, retaining the actual order as a separate property."""
    graph = Chem.RWMol()
    index = {a: i for i, a in enumerate(atoms)}
    for idx in atoms:
        src = mol.GetAtomWithIdx(idx)
        mass = src.GetIsotope() if isotopes and idx != focus else 0
        if scalar_mass and idx != focus:
            mass = true_weight(src.GetAtomicNum(), mass)
        elif mass and (src.GetAtomicNum(), mass) not in MASS_PROXY:
            raise ValueError("Isotope lies outside the supported Rule 2 mass table")
        atom = Chem.Atom(6)
        atom.SetNoImplicit(True)
        atom.SetProp("label", str((src.GetAtomicNum(), mass, idx == focus, idx == mark,
                                   inventories.get(idx, ()))))
        graph.AddAtom(atom)
    for bond in mol.GetBonds():
        a, b = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if a in index and b in index:
            i, j = index[a], index[b]
            graph.AddBond(i, j, Chem.BondType.SINGLE)
            graph.GetBondBetweenAtoms(i, j).SetIntProp("order", int(bond.GetBondTypeAsDouble()))
    return graph.GetMol()


def port_equality(mol, focus, ports, *, isotopes=False, localized=False, zero_duplicate_mass=False):
    """Return equality and an explicit atom map of the selected components plus root.

    The companion bond_order_exchange flag asks if a map also preserves each
    localized bond order. On saturated inputs the two answers coincide.
    For isotope comparisons with an integer-normalized bond copy, tie may
    require a physical-mass replay. The image fields always describe graph maps.
    zero_duplicate_mass includes isotope priority, uses the effective-rank
    inventories and genuine-atom weights, and decides the pair by isomorphism
    without enumerating paths. The resulting map preserves weights, including
    the tie between an unspecified monoisotopic element and its explicit nuclide.
    """
    m = Chem.AddHs(_localized(mol)) if zero_duplicate_mass else _expanded(mol)
    ports = tuple(ports)
    atoms = tuple(sorted(_carrier_atoms(m, focus, ports, carbon_root=False)))
    retained = set(atoms)
    copy_partners = {}
    for i in atoms:
        a = m.GetAtomWithIdx(i)
        if (a.HasQuery() or a.GetFormalCharge() or a.GetNumRadicalElectrons()
                or a.GetIsAromatic() or a.GetTotalValence() not in VALENCES.get(a.GetAtomicNum(), ())):
            raise ValueError("Expected neutral fixed-valence atoms and localized bonds")
        copies = []
        for bond in a.GetBonds():
            if bond.GetOtherAtomIdx(i) not in retained:
                continue
            if bond.HasQuery() or bond.GetBondType() not in (Chem.BondType.SINGLE,
                    Chem.BondType.DOUBLE, Chem.BondType.TRIPLE):
                raise ValueError("Expected localized single, double or triple bonds")
            if i != focus:
                copies.extend([bond.GetOtherAtomIdx(i)] * (int(bond.GetBondTypeAsDouble()) - 1))
        if copies:
            copy_partners[i] = copies
    overrides = (_copy_overrides(m, focus, atoms, localized)
                 if copy_partners and not zero_duplicate_mass else {})
    check_physical = False
    if isotopes and overrides:
        labelled = {m.GetAtomWithIdx(i).GetAtomicNum() for i in atoms
                    if i != focus and m.GetAtomWithIdx(i).GetIsotope()}
        check_physical = any(q in labelled for q in overrides.values())
    inventories = {}
    for i, partners in copy_partners.items():
        ranks = (overrides.get((i, j), m.GetAtomWithIdx(j).GetAtomicNum()) for j in partners)
        inventories[i] = tuple(sorted((q.numerator, q.denominator) for q in ranks))
    if zero_duplicate_mass and copy_partners and not localized:
        effective = effective_copy_labels(m)
        for i in copy_partners:
            inventories[i] = tuple(sorted((q.numerator, q.denominator) for q in effective[i]))
    lhs, rhs = (_marked_graph(m, atoms, focus, p, isotopes or zero_duplicate_mass, inventories,
                              zero_duplicate_mass) for p in ports)
    params = Chem.SubstructMatchParameters()
    params.atomProperties = ["label"]
    # Match two copies of the same finite skeleton. An injective match exhausts
    # every vertex and edge, so it is an isomorphism (also for a disconnected input's
    # selected components). The order of query vertices indexes the returned map.
    def get_image():
        image = rhs.GetSubstructMatch(lhs, params)
        return tuple(atoms[i] for i in image) if image else None

    image = get_image()
    exact = image
    if image is not None and any(b.GetIntProp("order") != 1 for b in lhs.GetBonds()):
        params.bondProperties = ["order"]
        exact = get_image()
    tie = physical_order(m, focus, ports).sign == 0 if check_physical else image is not None
    return PortEquality(tie, exact is not None, atoms, image, exact, check_physical)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--ports", type=int, nargs=2, required=True, metavar=("A", "B"))
    parser.add_argument("--isotopes", action="store_true", help="also compare through Rule 2")
    parser.add_argument("--localized", action="store_true", help="use unaveraged explicit bond partners")
    parser.add_argument("--zero-duplicate-mass", action="store_true",
                        help="include genuine isotope weights and use zero mass for all duplicates")
    args = parser.parse_args()
    try:
        value = port_equality(from_smiles(args.smiles), args.end, args.ports, isotopes=args.isotopes,
                              localized=args.localized, zero_duplicate_mass=args.zero_duplicate_mass)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(value)))
