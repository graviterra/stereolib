"""Test the two ring priorities using a real tetrahedral atom at the focus.

From the repository root, set CP to the compiled stock Centres 1.0 core,
CentresProbe, MixedRingOrderOracle and Guava 13.0. Use RDKit 2025.09.6.

    python3 validation/ring-chronology/check_tetrahedral_fork_transport.py \
        tmp/tetra-fork/assay --classpath "$CP"
    java -cp "$CP" MixedRingOrderOracle < tmp/tetra-fork/assay/stock.tsv

The first command verifies 280 strict public readings and 36 ties. It writes
independent predictions and physical engine observations in readings.tsv.
The second verifies all 560 exported stock readings on the unchanged adapter.
"""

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


def analogue(family, size, terminals, opposite, clockwise, *, right=RIGHT):
    if family == "original":
        mol, _, _ = molecule(LEFT, right, opposite, (), True, ring_size=size)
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
            return sorted(
                (tuple(h == reference for h in p) for p in pairs), reverse=True
            )

        right_wins = word(("SR", "RS")) > word(("SS", "RS"))
    ring = [1, 0] if right_wins else [0, 1]
    order = {
        "Me-Et": ring + [3, 2],
        "Me-H": ring + [2, 3],
        "F-H": [2] + ring + [3],
    }[terminals]
    odd = sum(a > b for a, b in combinations(order, 2)) % 2
    return reference, right_wins, "R" if clockwise != odd else "S"


def bromide_analogue(spacers, opposite, clockwise, preserve_near):
    """Insert the same methylene chain between each near donor and its fork."""
    mol, focus = analogue("threshold", 3, "F-H", opposite, clockwise)
    graph = Chem.RWMol(mol)
    for atom in graph.GetAtoms():
        if atom.GetAtomicNum() == 17:
            atom.SetAtomicNum(35)
    if spacers:
        for near in (1, 2):
            (fork,) = [
                a.GetIdx()
                for a in graph.GetAtomWithIdx(near).GetNeighbors()
                if a.GetAtomicNum() == 6 and a.GetIdx() > 2
            ]
            graph.RemoveBond(near, fork)
            tail = near
            for _ in range(spacers):
                child = graph.AddAtom(Chem.Atom(6))
                graph.AddBond(tail, child, SINGLE)
                tail = child
            graph.AddBond(tail, fork, SINGLE)
            # The first fork carrier has moved to last. Keep its physical hand.
            # At each near donor use the entered order [...,F,spacer].
            graph.GetAtomWithIdx(fork).InvertChirality()
            if preserve_near:
                graph.GetAtomWithIdx(near).InvertChirality()
    Chem.SanitizeMol(graph)
    return graph.GetMol(), focus


def cases():
    for family, sizes in (
        ("original", (4, 10)),
        ("fork-F", (4, 10)),
        ("threshold", (3, 4, 5, 10)),
    ):
        for size, ends, opposite, cw in product(
            sizes, ("Me-Et", "Me-H", "F-H"), (False, True), (True, False)
        ):
            mol, _ = analogue(family, size, ends, opposite, cw)
            ref, right, expected = prediction(family, size, ends, opposite, cw)
            name = f"{family}.{size}.{ends}.{int(opposite)}.{int(cw)}"
            yield name, mol, size, ref, right, expected, 2 if opposite else 4
    for spacers, opposite, cw in product(
        (0, 1, 2, 4, 8, 16), (False, True), (True, False)
    ):
        for preserve in (False, True) if spacers else (True,):
            mol, _ = bromide_analogue(spacers, opposite, cw, preserve)
            ref = "R" if preserve else "S"
            right = (ref == "R") != opposite
            # F, high ray, low ray, H against left, right, F, H.
            expected = "R" if cw != right else "S"
            frame = "retained" if preserve else "inverted"
            name = f"bromide-{spacers}-{frame}.3.F-H.{int(opposite)}.{int(cw)}"
            yield name, mol, 3, ref, right, expected, spacers + (2 if opposite else 4)


def redrawings(mol):
    identity = list(range(mol.GetNumAtoms()))
    key = mapped_key(mol, identity)
    for name, order in (("input", identity), ("reverse", identity[::-1])):
        graph = Chem.RenumberAtoms(mol, order)
        assert mapped_key(graph, order) == key
        yield name, graph, order.index(0), order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "output", type=Path, help="Directory for TSV readings and stock frames"
    )
    parser.add_argument(
        "--classpath", required=True, help="Stock Centres 1.0 core and Guava"
    )
    args = parser.parse_args()
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise ValueError("Use RDKit 2025.09.6 with assertions enabled")
    args.output.mkdir(parents=True, exist_ok=True)
    ties = 0
    for size, ends, cw in product((3, 4, 10), ("Me-Et", "Me-H", "F-H"), (True, False)):
        mol, _ = analogue("original", size, ends, False, cw, right=LEFT)
        for _, graph, focus, _ in redrawings(mol):
            result = read_tetrahedral(graph, focus)
            assert (
                result.ring_rule,
                result.ring_sphere,
                result.priority,
                result.descriptor,
            ) == (
                "tie",
                None,
                None,
                None,
            ), (size, ends, result)
            ties += 1
    print(f"{ties} exact exchange ties.")
    rows = {}
    frames = []
    for case, mol, size, ref, right, expected, sphere in cases():
        for style, graph, focus, order in redrawings(mol):
            result = read_tetrahedral(graph, focus)
            rays = (order.index(1), order.index(size - 1))
            ranked = tuple(a for a in result.priority if a in rays)
            assert ranked == (rays[::-1] if right else rays), (case, result, right)
            assert (result.descriptor, result.ring_rule, result.ring_sphere) == (
                expected,
                "4b",
                sphere,
            )
            high, low = ranked
            end1, end2 = result.frame[2:]
            if ".Me-Et." in case:
                priorities = (high, low, end2, end1)
            elif ".Me-H." in case:
                priorities = (high, low, end1, end2)
            else:
                priorities = (end1, high, low, end2)
            assert result.priority == priorities, (case, result, priorities)
            atom = graph.GetAtomWithIdx(focus)
            atom.ClearProp("_CIPCode")
            rdCIPLabeler.AssignCIPLabels(graph)
            observed = atom.GetProp("_CIPCode")
            name = f"{case}.{style}"
            out = StringIO()
            stock_row(out, name, graph, (focus,), expected)
            fields = out.getvalue().rstrip("\n").split("\t")
            for records in ("input", "tetra-reverse"):
                if records == "tetra-reverse":
                    fields[4] = ";".join(reversed(fields[4].split(";")))
                fields[0] = name + "." + records
                frames.append("\t".join(fields))
                rows[fields[0]] = (
                    ref,
                    "right" if right else "left",
                    expected,
                    observed,
                    sphere,
                )
    packet = "\n".join(frames) + "\n"
    stock = stock_labels(packet, args.classpath)
    assert stock.keys() == rows.keys()
    with (args.output / "readings.tsv").open("w") as stream:
        print(
            "case",
            "reference",
            "ray",
            "prediction",
            "RDKit",
            "sphere",
            "stock",
            sep="\t",
            file=stream,
        )
        for name, row in rows.items():
            print(name, *row, stock[name], sep="\t", file=stream)
    # Retain stock's actual observations for replay in the unmodified adapter.
    replay = []
    for frame in frames:
        fields = frame.split("\t")
        fields[6] = stock[fields[0]]
        replay.append("\t".join(fields))
    (args.output / "stock.tsv").write_text("\n".join(replay) + "\n")
    counts = Counter(
        (row[2] == row[3], row[2] == stock[name]) for name, row in rows.items()
    )
    print(
        f"{len(rows)} presentations. Agreement with prediction (RDKit, Centres): {dict(counts)}"
    )


if __name__ == "__main__":
    main()
