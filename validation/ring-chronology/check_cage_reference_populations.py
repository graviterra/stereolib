"""Count the visits and replay all hand populations behind chains of matched carbon cages."""

import argparse
import csv
import sys
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import directed_components, retained_tree
from check_rule5_ladders import stock_labels, stock_row
from core_copy_priority import compare_physical_exchange
from polycyclic_alkene_priority import (
    StateLimitError,
    _compare,
    _graph,
    _isotope_offsets,
    read,
)
from terminal_donor_population import interchangeable_corridors


def cage_molecule(lengths, words, cis, spacer=False):
    graph = Chem.RWMol()
    p = graph.AddAtom(Chem.Atom(6))

    def attach(v, z=6, bond=Chem.BondType.SINGLE):
        w = graph.AddAtom(Chem.Atom(z))
        graph.AddBond(v, w, bond)
        return w

    cl = attach(p, 17)
    attach(p, 9)
    root = attach(p, bond=Chem.BondType.DOUBLE)
    sites = []
    starts = []
    for word in words:
        v = root
        for j, k in enumerate(lengths):
            a = attach(v)
            if j == 0:
                starts.append(a)
            b = graph.AddAtom(Chem.Atom(6))
            for _ in range(3):
                w = a
                for _ in range(k):
                    w = attach(w)
                graph.AddBond(w, b, Chem.BondType.SINGLE)
            v = b
        if spacer:
            v = attach(v)
        hub = attach(v, 7 if len(word) == 2 else 6)
        for hand in word:
            w = attach(hub)
            attach(w, 9)
            attach(w, 35)
            sites.append((w, hand))
    Chem.SanitizeMol(graph)
    explicit = Chem.AddHs(graph)
    for site, hand in sites:
        frame = [a.GetAtomicNum() for a in explicit.GetAtomWithIdx(site).GetNeighbors()]
        odd = sum(x < y for x, y in combinations(frame, 2)) % 2
        graph.GetAtomWithIdx(site).SetChiralTag(
            Chem.ChiralType.CHI_TETRAHEDRAL_CW
            if (hand == "R") != odd
            else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        )
    bond = graph.GetBondBetweenAtoms(p, root)
    bond.SetStereoAtoms(cl, starts[0])
    bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SetDoubleBondNeighborDirections(graph)
    return graph.GetMol(), root, starts, sites


def visits(mol, root, sites, depth, count):
    m, z, adj, extra = _graph(mol)
    for partner in (None, 0):
        atoms, tree, real, marks, masses, depths, _ = retained_tree(
            root,
            z,
            adj,
            extra,
            _isotope_offsets(m),
            {},
            200000,
            StateLimitError,
            core_partner=partner,
        )
        facing, _, edges, labels, origins, _ = directed_components(
            atoms, tree, marks, masses, z
        )
        ranks = _compare(labels, origins, edges, None, 2 * max(depths))
        words = {0: ()}
        for i in range(1, len(tree)):
            parent = tree[i][0]
            words[i] = words[parent] + (ranks[facing[parent, i]],)
        site_ids = {v for v, _ in sites}
        assert (
            len({words[i] for i, v in enumerate(atoms) if real[i] and v in site_ids})
            == 1
        )
        for v, _ in sites:
            arrival = [
                d
                for a, flag, d in zip(atoms, real, depths, strict=True)
                if flag and a == v
            ]
            assert len(arrival) == count and set(arrival) == {depth}, (v, arrival)


def check(path, cp):
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    path.parent.mkdir(parents=True, exist_ok=True)
    frames, reference = StringIO(), {}
    rows = []
    for lengths, size in (((1,), 2), ((2,), 3), ((1, 2), 2), ((1,) * 64, 2)):
        # Unordered terminal sets are determined by their R count.
        for l, r, cis in product(range(size + 1), range(size + 1), (True, False)):
            words = tuple("R" * x + "S" * (size - x) for x in (l, r))
            mol, root, starts, sites = cage_molecule(lengths, words, cis)
            count = Chem.AddHs(mol).GetNumAtoms()
            sphere = sum(lengths) + 2 * len(lengths) + 2
            x, y = (max(w.count("R"), w.count("S")) for w in words)
            if l == r:
                rule, side, expected = None, None, None
            else:
                rule = "5" if x == y else "4b"
                side = int(r > l) if rule == "5" else int(y > x)
                same = cis == (side == 0)
                expected = (
                    ("seqCis" if same else "seqTrans")
                    if rule == "5"
                    else ("Z" if same else "E")
                )
            # Different order of input atoms and molecule-specific atom maps must
            # preserve the result. Check only the source-drawing frame in stock.
            for seed in (None, 193):
                order = list(range(mol.GetNumAtoms()))
                if seed is not None:
                    Random(seed).shuffle(order)
                drawing = Chem.RenumberAtoms(mol, order)
                if seed is not None:
                    for i, atom in enumerate(drawing.GetAtoms()):
                        atom.SetAtomMapNum(10 + i)
                result = read(drawing, max_states=count)
                end = next(e for e in result.ends if e.atom == order.index(root))
                assert (end.rule, end.sphere, end.senior, result.descriptor) == (
                    rule,
                    sphere if rule else None,
                    order.index(starts[side]) if side is not None else None,
                    expected,
                )
                assert (
                    end.physical_exchange_atoms,
                    end.unfolded_occurrences,
                    end.retained_occurrences,
                ) == (count, None, 0)
            label = None
            if len(lengths) <= 2:
                axis = mol.GetBondBetweenAtoms(0, root)
                rdCIPLabeler.AssignCIPLabels(mol)
                label = axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
                assert label == {"seqCis": "z", "seqTrans": "e"}.get(expected, expected)
                if (l, r, cis) == (size, 1, True):
                    visits(mol, root, sites, sphere, 3 ** len(lengths))
                    if len(lengths) == 1:
                        expanded, z0, adj0, _ = _graph(mol)
                        head = starts[0]
                        remote = head + 1
                        tagged = dict(sites)
                        assert interchangeable_corridors(
                            z0, adj0, tagged, root, 0, head
                        )
                        assert not interchangeable_corridors(
                            z0, adj0, tagged, head + 2, 0, head
                        )
                        # Swapping two unused lanes would also permute a
                        # marked frame at the far head.
                        bad_head = Chem.Mol(expanded)
                        bad_head.GetAtomWithIdx(remote).SetChiralTag(
                            Chem.ChiralType.CHI_TETRAHEDRAL_CW
                        )
                        assert (
                            compare_physical_exchange(
                                bad_head, z0, adj0, root, 0, starts, count
                            )
                            is None
                        )
                        # A single asymmetric bridge decoration destroys the
                        # signed-path exchange and the physical certificate.
                        bad = Chem.RWMol(mol)
                        j = bad.AddAtom(Chem.Atom(9))
                        bad.AddBond(starts[0] + 2, j, Chem.BondType.SINGLE)
                        Chem.SanitizeMol(bad)
                        m, z, adj, _ = _graph(bad)
                        assert (
                            compare_physical_exchange(
                                m, z, adj, root, 0, starts, len(z)
                            )
                            is None
                        )
                if cp:
                    key = f"{lengths}-{l}-{r}-{int(cis)}"
                    stock_row(frames, key, mol, (0, root), label)
                    reference[key] = label or "-"
            rows.append(
                (
                    len(lengths),
                    sum(lengths),
                    *words,
                    cis,
                    rule or "tie",
                    sphere if rule else None,
                    expected,
                    label,
                    count,
                    3 ** len(lengths),
                )
            )
    if cp:
        assert stock_labels(frames.getvalue(), cp) == reference
    with path.open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(
            (
                "cages_per_arm",
                "sum_lane_lengths",
                "left",
                "right",
                "cis",
                "rule",
                "sphere",
                "public",
                "RDKit_small",
                "explicit_atoms",
                "real_arrivals_per_donor",
            )
        )
        out.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classpath")
    args = parser.parse_args()
    check(args.output, args.classpath)
