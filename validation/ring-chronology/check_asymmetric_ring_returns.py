"""Independent three-sphere Rule 1a certificates for nine isotope-cover disagreements.

The input numbers and single bonds are those of check_alkene_pairing_search.census
before conversion to SMILES. 0=1 is implicit. All other bonds are single, H
completes neutral carbon valence, and the sole shared port carries carbon-13.
The isotope never enters the atomic-number comparison. Only the two literal
carrier pairings are considered. The optional census is read after ranking.
"""
import argparse
import csv
import json
from dataclasses import dataclass
from pathlib import Path

# One-based skeleton ordinal, unmarked skeleton, and sorted original single bonds.
CASES = (
    (40, "C1C2=C3C1C23", "03 04 12 13 23 24"),
    (56, "CCC1=C(C)C1", "04 05 12 14 23"),
    (68, "CC1=C2C(C)C12", "03 05 12 13 23 24"),
    (144, "CC1C2=C3C2C31", "03 04 12 14 23 25 34"),
    (147, "C1C2=C3C1CC23", "04 05 12 14 23 25 34"),
    (150, "C1CC2C3=C1C32", "04 05 13 14 23 25 34"),
    (172, "CC12C3=C4C1C432", "03 04 12 13 23 24 25 34"),
    (174, "C1C2=C3C14CC234", "03 05 12 13 23 24 25 34"),
    (220, "C12=C3C14C1C2C314", "04 05 12 14 23 24 25 34 35"),
)


@dataclass(frozen=True)
class Occurrence:
    path: tuple
    kind: str = "real"

    @property
    def z(self):
        return 1 if self.kind == "H" else 6

    def display(self):
        prefix = "-".join(map(str, self.path))
        return prefix if self.kind == "real" else f"{prefix}[{self.kind}]"


def children(neighbors, node):
    if node.kind != "real":
        return ()
    path = node.path
    previous, current = path[-2:]
    result = []
    for other in neighbors[current]:
        child = (*path, other)
        if other != previous:
            kind = "closure" if other in path else "real"
            result.append(Occurrence(child, kind))
        # The multiple-bond duplicate is additional to the real/closure edge.
        if {other, current} == {0, 1}:
            result.append(Occurrence(child, "double"))
    hydrogen_count = 4 - len(neighbors[current]) - int(current in (0, 1))
    assert 0 <= hydrogen_count <= 3
    result.extend(Occurrence((*path, "H"), "H") for _ in range(hydrogen_count))
    return tuple(result)


def row(group):
    return tuple(node.z for node in group)


def port_layers(neighbors, focus, port):
    """Return parent-preserving layers; tied siblings get the senior child row first."""
    root = Occurrence((focus, port))
    branches = []
    for child in children(neighbors, root):
        grandchildren = sorted(children(neighbors, child), key=lambda n: n.z, reverse=True)
        branches.append((child, grandchildren))
    branches.sort(key=lambda branch: (branch[0].z, row(branch[1])), reverse=True)
    return (
        ((str(focus), (root,)),),
        ((root.display(), tuple(child for child, _ in branches)),),
        tuple((child.display(), offspring) for child, offspring in branches),
    )


def end_certificate(neighbors, focus, ports):
    layers = [port_layers(neighbors, focus, port) for port in ports]
    preceding = []
    for sphere, (first, second) in enumerate(zip(*layers, strict=True), start=1):
        assert len(first) == len(second)  # All parents in preceding spheres tied.
        for group, ((parent_a, a), (parent_b, b)) in enumerate(zip(first, second, strict=True), start=1):
            ar, br = row(a), row(b)
            if ar != br:
                return dict(focus=focus, ports=ports, senior=ports[0 if ar > br else 1],
                            rule="1a", sphere=sphere, group=group, parents=(parent_a, parent_b),
                            rows=(ar, br), occurrences=([v.display() for v in a], [v.display() for v in b]),
                            equal_preceding_rows=preceding)
            preceding.append(dict(sphere=sphere, group=group, parents=(parent_a, parent_b), row=ar))
    raise AssertionError(f"Three Rule 1a spheres did not decide end {focus}, ports {ports}")


def certificates():
    ends, drawings = [], []
    for ordinal, skeleton, single_bonds in CASES:
        neighbors = {}
        for edge in ("01", *single_bonds.split()):
            a, b = map(int, edge)
            neighbors.setdefault(a, []).append(b)
            neighbors.setdefault(b, []).append(a)
        ports = [tuple(n for n in neighbors[e] if n != 1-e) for e in (0, 1)]
        assert all(len(p) == 2 for p in ports)
        shared, = set(ports[0]).intersection(ports[1])
        reference = next((a, b) for a in ports[0] for b in ports[1] if a != b)
        pair = []
        for end, pair_of_ports in enumerate(ports):
            decision = end_certificate(neighbors, end, pair_of_ports)
            pair.append(decision["senior"])
            ends.append(dict(ordinal=ordinal, skeleton=skeleton, single_bonds=single_bonds,
                             carbon_13=shared, **decision))
        assert pair == [shared, shared]
        for cis in (True, False):
            same = cis ^ (pair[0] != reference[0]) ^ (pair[1] != reference[1])
            drawings.append(dict(ordinal=ordinal, skeleton=skeleton, carbon_13=shared,
                                 left_reference=reference[0], right_reference=reference[1],
                                 references_cis=cis, left_senior=pair[0], right_senior=pair[1],
                                 descriptor="Z" if same else "E"))
    return ends, drawings


def check_census(path, drawings):
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    assert len(rows) == 452
    target_rows = [i for i, row in enumerate(rows)
                   if row["reader"] != row["RDKit"] and not row["symmetry_forced"]]
    indices = [2 * (drawing["ordinal"] - 1) + int(not drawing["references_cis"]) for drawing in drawings]
    assert indices == target_rows
    for idx, drawing in zip(indices, drawings, strict=True):
        observed = rows[idx]
        assert observed["skeleton"] == drawing["skeleton"] and observed["direct_marks"] == "1"
        assert observed["references_cis"] == str(drawing["references_cis"])
        assert observed["reader"] == drawing["descriptor"]
        assert observed["RDKit"] == ("E" if drawing["descriptor"] == "Z" else "Z")


def print_ends(ends):
    print("ordinal\tend\tports\tsphere\tgroup\tfirst_row\tsecond_row\tsenior")
    for end in ends:
        a, b = end["rows"]
        print(end["ordinal"], end["focus"], ",".join(map(str, end["ports"])),
              end["sphere"], end["group"], ",".join(map(str, a)), ",".join(map(str, b)),
              end["senior"], sep="\t")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, help="cross-check the pre-existing 452-drawing TSV")
    parser.add_argument("--export", type=Path, help="directory for per-end JSON and per-drawing TSV")
    args = parser.parse_args()
    ends, drawings = certificates()
    if args.census:
        check_census(args.census, drawings)
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        (args.export / "end-certificates.json").write_text(json.dumps(ends, indent=2) + "\n")
        with (args.export / "drawing-verdicts.tsv").open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=drawings[0], delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(drawings)
    print_ends(ends)
    print("Nine isotope-marked skeletons, eighteen end orders and eighteen formal drawings passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
