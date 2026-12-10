"""Test the two ring priorities using a real tetrahedral atom at the focus."""

import argparse
from collections import Counter
from io import StringIO
from itertools import combinations, product
from pathlib import Path

from check_branched_priority_invariance import LEFT, RIGHT, mapped_key, stock_labels
from check_branched_reference_series import scaffold
from check_branched_twin_forks import CCW, CW, SINGLE, molecule, stock_row
from polycyclic_alkene_priority import read_tetrahedral
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def analogue(family, size, terminals, opposite, clockwise):
    if family == "original":
        mol, _, _ = molecule(LEFT, RIGHT, opposite, (), True, ring_size=size)
    else:
        mol, _ = scaffold(size, family, opposite, True)
    graph = Chem.RWMol(mol)
    # Remove C(F)Cl. Only its bond to the former ring focus changes.
    for atom in (2, 1, 0):
        graph.RemoveAtom(atom)
    root = graph.GetAtomWithIdx(0)
    assert [a.GetIdx() for a in root.GetNeighbors()] == [1, size - 1]

    def attach(parent, element):
        child = graph.AddAtom(Chem.Atom(element))
        graph.AddBond(parent, child, SINGLE)
        return child

    attach(0, 9 if terminals == "F-H" else 6)
    if terminals == "Me-Et":
        attach(attach(0, 6), 6)
    root.SetChiralTag(CW if clockwise else CCW)
    Chem.SanitizeMol(graph)
    assert root.GetTotalNumHs() == int(terminals != "Me-Et")
    return graph.GetMol(), 0


def prediction(family, size, terminals, opposite, clockwise):
    """Read the near reference, ranked fork words and physical root permutation."""
    if family == "threshold":
        reference = "R" if size == 3 else "S"
    elif family == "fork-F" or terminals == "Me-H":
        reference = "R"
    else:
        reference = "S"
    fork = "S" if family == "fork-F" else "R"
    if opposite:
        right_wins = fork != reference
    else:
        # Within each junction, heavy precedes light. The junction hands tie.
        def word(pairs):
            return sorted((tuple(h == reference for h in p) for p in pairs), reverse=True)

        right_wins = word(("SR", "RS")) > word(("SS", "RS"))
    ring = [1, 0] if right_wins else [0, 1]
    order = {
        "Me-Et": ring + [3, 2],
        "Me-H": ring + [2, 3],
        "F-H": [2] + ring + [3],
    }[terminals]
    odd = sum(a > b for a, b in combinations(order, 2)) % 2
    return reference, right_wins, "R" if clockwise != odd else "S"


def redrawings(mol):
    identity = list(range(mol.GetNumAtoms()))
    key = mapped_key(mol, identity)
    for name, order in (("input", identity), ("reverse", identity[::-1])):
        graph = Chem.RenumberAtoms(mol, order)
        assert mapped_key(graph, order) == key
        yield name, graph, order.index(0), order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Directory for TSV readings and stock frames")
    parser.add_argument("--classpath", required=True, help="Stock Centres 1.0 core and Guava")
    args = parser.parse_args()
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise ValueError("Use RDKit 2025.09.6 with assertions enabled")
    args.output.mkdir(parents=True, exist_ok=True)
    rows = {}
    frames = []
    for family, sizes in (("original", (4, 10)), ("fork-F", (4, 10)), ("threshold", (3, 4, 5, 10))):
        for size, ends, opposite, cw in product(sizes, ("Me-Et", "Me-H", "F-H"), (False, True), (True, False)):
            mol, _ = analogue(family, size, ends, opposite, cw)
            ref, right, expected = prediction(family, size, ends, opposite, cw)
            for style, graph, focus, order in redrawings(mol):
                result = read_tetrahedral(graph, focus)
                rays = (order.index(1), order.index(size - 1))
                ranked = tuple(a for a in result.priority if a in rays)
                assert ranked == (rays[::-1] if right else rays)
                assert (result.descriptor, result.ring_rule, result.ring_sphere) == (
                    expected, "4b", 2 if opposite else 4,
                )
                atom = graph.GetAtomWithIdx(focus)
                atom.ClearProp("_CIPCode")
                rdCIPLabeler.AssignCIPLabels(graph)
                observed = atom.GetProp("_CIPCode")
                name = f"{family}.{size}.{ends}.{int(opposite)}.{int(cw)}.{style}"
                out = StringIO()
                stock_row(out, name, graph, (focus,), expected)
                fields = out.getvalue().rstrip("\n").split("\t")
                for records in ("input", "tetra-reverse"):
                    if records == "tetra-reverse":
                        fields[4] = ";".join(reversed(fields[4].split(";")))
                    fields[0] = name + "." + records
                    frames.append("\t".join(fields))
                    rows[fields[0]] = (ref, "right" if right else "left", expected, observed)
    packet = "\n".join(frames) + "\n"
    stock = stock_labels(packet, args.classpath)
    assert stock.keys() == rows.keys()
    with (args.output / "readings.tsv").open("w") as stream:
        print("case", "reference", "ray", "prediction", "RDKit", "stock", sep="\t", file=stream)
        for name, row in rows.items():
            print(name, *row, stock[name], sep="\t", file=stream)
    # Retain stock's actual observations for replay in the unmodified adapter.
    replay = []
    for frame in frames:
        fields = frame.split("\t")
        fields[6] = stock[fields[0]]
        replay.append("\t".join(fields))
    (args.output / "stock.tsv").write_text("\n".join(replay) + "\n")
    counts = Counter((row[2] == row[3], row[2] == stock[name]) for name, row in rows.items())
    print(f"{len(rows)} presentations. Agreement with prediction (RDKit, Centres): {dict(counts)}")


if __name__ == "__main__":
    main()
