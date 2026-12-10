"""Bond-shift derivatives on a fixed methyl-substituted alkene, in both geometries."""
import argparse
import csv
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_bond_order_fibres import ring
from check_crossed_origin_isotopes import query
from alkene_rule1a_reporter import compare_carriers
from constitutional_port_tie import port_equality
from localized_bond_recovery import measuring_edges, recover_orders
from neutral_mancude import atom_fractions, effective_copy_labels


def frame(n, marks, flipped):
    m = Chem.RWMol(Chem.MolFromSmiles("CC=C"))
    ports = []
    for phase in (0, 1):
        frag = ring(8, phase, (0, 3), nitrogen=n)
        if marks == "matched-ring":
            for a in frag.GetAtoms():
                if a.GetIdx() < 8 and a.GetAtomicNum() == 6:
                    a.SetIsotope(13)
        if marks == "both" or marks == ("A" if phase == 0 else "B"):
            frag.GetAtomWithIdx(8).SetIsotope(13)
        port = m.GetNumAtoms() + 8
        m.InsertMol(frag)
        m.AddBond(2, port, Chem.BondType.SINGLE)
        ports.append(port)
    Chem.SanitizeMol(m)
    axis = m.GetBondWithIdx(1)
    axis.SetStereoAtoms(0, ports[0])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if flipped else Chem.BondStereo.STEREOTRANS)
    Chem.SetDoubleBondNeighborDirections(m)
    return m, tuple(ports)


def bond_readbacks():
    from collections import Counter
    for n in (None, 1, 2, 4, 5, 6, 7):
        for phase in (0, 1):
            m = ring(8, phase, (0, 3), nitrogen=n)
            z = [a.GetAtomicNum() for a in m.GetAtoms()]
            orders = {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))):
                      int(b.GetBondTypeAsDouble()) for b in m.GetBonds()}
            for norm in (False, True):
                counts = [Counter() for _ in z]
                merged = set()
                if norm:
                    counts = list(map(Counter, effective_copy_labels(m)))
                    merged = {i for i, (_, d) in enumerate(atom_fractions(m)) if d > 1}
                else:
                    for (a, b), k in orders.items():
                        counts[a][z[b]] += k-1
                        counts[b][z[a]] += k-1
                required = measuring_edges(z, sorted(orders), merged=merged)
                assert len(required) == (1 if norm or n is None else 0)
                read = {e: orders[e] for e in required}
                assert recover_orders(z, sorted(orders), counts, read, merged=merged) == orders


def run(table, queries):
    writer = csv.writer(table, delimiter="\t", lineterminator="\n")
    writer.writerow(("aza_site_zero_based", "opposite_methyl", "label", "localized_stage",
                     "localized_sphere", "localized_senior", "normalized_through_1b",
                     "normalized_through_2", "intact_EZ", "isomeric_SMILES"))
    count = 0
    for n in (None, 1, 2, 4, 5, 6, 7):
        for flipped in (False, True):
            for marks in ("none", "matched-ring", "A", "B", "both"):
                m, ports = frame(n, marks, flipped)
                norm = compare_carriers(m, 2, ports, origins=True)
                loc = compare_carriers(m, 2, ports, origins=True, localized=True)
                d = port_equality(m, 2, ports, isotopes=True)
                weight = port_equality(m, 2, ports, localized=True)
                assert norm.status == "through_centres_1b_tie"
                assert (loc.senior is None) == (n is None) == weight.tie
                assert not weight.bond_order_exchange and not d.bond_order_exchange
                hand = None if marks not in ("A", "B") else "Z" if ((marks == "B") ^ flipped) else "E"
                assert d.tie == (hand is None)
                smiles = Chem.MolToSmiles(m)
                probe = Chem.MolFromSmiles(smiles)
                rdCIPLabeler.AssignCIPLabels(probe)
                labels = [b.GetProp("_CIPCode") for b in probe.GetBonds() if b.HasProp("_CIPCode")]
                assert labels == ([] if hand is None else [hand])
                q = 1 if marks == "A" else -1 if marks == "B" else 0
                query(queries, f"{n}-{flipped}-{marks}", m, 2, *ports, 0, q)
                senior = "A" if loc.senior == ports[0] else "B" if loc.senior == ports[1] else "tie"
                writer.writerow((n, "B" if flipped else "A", marks, loc.status, loc.sphere, senior,
                                 "tie", {0:"tie", 1:"A", -1:"B"}[q], hand or "unassigned", smiles))
                count += 1
    print(f"{count} configured alkene inputs and 28 indexed bond-order recoveries passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, required=True)
    parser.add_argument("--queries", type=Path, required=True)
    args = parser.parse_args()
    bond_readbacks()
    with args.table.open("w", newline="") as out, args.queries.open("w") as q:
        run(out, q)
