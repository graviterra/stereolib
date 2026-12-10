"""Replay carbon ladders whose ring closures reverse individual auxiliary hands."""

import argparse
import csv
import sys
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_rule5_ladder_words import prediction
from check_rule5_ladders import read, stock_labels, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import directed_components, retained_tree
from core_copy_priority import _fixed_port_order, compare_physical_exchange
from polycyclic_alkene_priority import (
    StateLimitError,
    _compare,
    _graph,
    _isotope_offsets,
)

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
SINGLE = Chem.BondType.SINGLE


def ladder(left, right, cis):
    graph = Chem.RWMol()
    partner = graph.AddAtom(Chem.Atom(6))

    def attach(parent, z=6, bond=SINGLE):
        child = graph.AddAtom(Chem.Atom(z))
        graph.AddBond(parent, child, bond)
        return child

    def spacer(parent, element, count):
        child = attach(parent)
        for _ in range(count):
            attach(child, element)
        return child

    chlorine = attach(partner, 17)
    attach(partner, 9)
    root = attach(partner, bond=Chem.BondType.DOUBLE)
    rails = []
    starts = []
    for word in (left, right):
        v = spacer(root, 35, 2)
        starts.append(v)
        rail = []
        for i in range(len(word)):
            if i % 2:
                v = spacer(v, 9, 2)
            v = attach(v)
            rail.append(v)
        spacer(v, 9 if len(word) % 2 else 35, 3)
        rails.append(rail)
    for a, b in zip(*rails, strict=True):
        graph.AddBond(attach(a), b, SINGLE)
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, starts[0])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SanitizeMol(graph)
    Chem.SetDoubleBondNeighborDirections(graph)
    expanded = Chem.AddHs(graph)
    for rail, word in zip(rails, (left, right), strict=True):
        for site, hand in zip(rail, word, strict=True):
            keys = []
            for w in expanded.GetAtomWithIdx(site).GetNeighbors():
                row = sorted(
                    (a.GetAtomicNum() for a in w.GetNeighbors() if a.GetIdx() != site),
                    reverse=True,
                )
                keys.append((w.GetAtomicNum(), tuple(row)))
            assert len(set(keys)) == 4
            odd = sum(a < b for a, b in combinations(keys, 2)) % 2
            graph.GetAtomWithIdx(site).SetChiralTag(CW if (hand == "R") != odd else CCW)
    return graph.GetMol(), (partner, root), starts, rails


def verify(left, right, cis, seed=None, oracle=True):
    mol, axis, starts, _ = ladder(left, right, cis)
    if seed is not None:
        order = list(range(mol.GetNumAtoms()))
        Random(seed).shuffle(order)
        mol = Chem.RenumberAtoms(mol, order)
        axis = tuple(order.index(v) for v in axis)
        starts = [order.index(v) for v in starts]
    index = mol.GetBondBetweenAtoms(*axis).GetIdx()
    rule, sphere, side, desc = prediction(left, right, cis)
    if sphere is not None:
        sphere += 1
    budget = Chem.AddHs(mol).GetNumAtoms()
    result = read(mol, bond_index=index, max_states=budget)
    end = next(e for e in result.ends if e.atom == axis[1])
    actual = (end.rule, end.sphere, end.senior, result.descriptor)
    expected = (
        None if rule == "tie" else rule,
        sphere,
        starts[side] if side is not None else None,
        desc,
    )
    assert actual == expected, (left, right, actual, expected)
    assert (
        end.physical_exchange_atoms,
        end.retained_occurrences,
        end.unfolded_occurrences,
    ) == (budget, 0, None)
    wire = {"seqCis": "z", "seqTrans": "e"}.get(desc, desc)
    rdkit = None
    if oracle:
        copy = Chem.Mol(mol)
        rdCIPLabeler.AssignCIPLabels(copy)
        bond = copy.GetBondWithIdx(index)
        rdkit = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else None
        assert rdkit == wire, (left, right, wire, rdkit)
    return (rule, sphere, side, desc, rdkit, budget), mol, axis


def occurrences(output):
    mol, (partner, root), _, rails = ladder("RRR", "SSS", True)
    m, z, adj, extra = _graph(mol)
    site = rails[0][2]
    assert _fixed_port_order(m, z, adj, root, partner, site, adj[site]) is None
    with output.open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(
            (
                "core",
                "site",
                "node",
                "physical_path",
                "carriers",
                "Rule1a_ranks",
                "hand",
            )
        )
        for core in (None, partner):
            atoms, tree, real, marks, masses, depths, _ = retained_tree(
                root,
                z,
                adj,
                extra,
                _isotope_offsets(m),
                {},
                100000,
                StateLimitError,
                core_partner=core,
            )
            facing, _, branches, labels, _, _ = directed_components(
                atoms, tree, marks, masses, z
            )
            ranks = _compare(labels, [0] * len(labels), branches, None, 2 * max(depths))
            hands = set()
            for i, atom in enumerate(atoms):
                if atom != site or not real[i]:
                    continue
                ns = {atoms[j]: j for j in tree[i]}
                ports = [ns[w] for w in adj[site]]
                keys = [ranks[facing[i, j]] for j in ports]
                assert len(set(keys)) == 4
                odd = sum(a < b for a, b in combinations(keys, 2)) % 2
                tag = m.GetAtomWithIdx(site).GetChiralTag()
                hand = "R" if (tag == CW) != odd else "S"
                hands.add(hand)
                path = [i]
                while path[-1]:
                    path.append(tree[path[-1]][0])
                carriers = [
                    f"{atoms[j]}:{'inward' if j == tree[i][0] else 'real' if real[j] else 'closure'}"
                    for j in ports
                ]
                out.writerow(
                    (
                        "full" if core is not None else "suppressed",
                        site,
                        i,
                        ",".join(str(atoms[j]) for j in reversed(path)),
                        ",".join(carriers),
                        ",".join(map(str, keys)),
                        hand,
                    )
                )
            assert hands == {"R", "S"}, hands


def controls(output):
    mol, (partner, root), starts, _ = ladder("RRR", "SSS", True)
    original, z, adj, _ = _graph(mol)
    count = len(z)
    assert (
        compare_physical_exchange(original, z, adj, root, partner, starts, count - 1)
        is None
    )
    try:
        read(mol, max_states=count - 1)
    except StateLimitError:
        pass
    else:
        raise AssertionError("Atom budget below the physical certificate size")
    # Replace the two bromines on each entry spacer by ordinary hydrogens.
    # Its second-sphere row now coincides with that of the methylene rung.
    changed = Chem.RWMol(mol)
    for entry in starts:
        for atom in changed.GetAtomWithIdx(entry).GetNeighbors():
            if atom.GetAtomicNum() == 35:
                atom.SetAtomicNum(1)
    Chem.SanitizeMol(changed)
    m, z, adj, _ = _graph(changed)
    assert compare_physical_exchange(m, z, adj, root, partner, starts, len(z)) is None
    output.write_text(
        "rank\tcontrol\tresult\n"
        "3\tphysical atom budget minus one\tStateLimitError\n"
        "3\tentry CH2 row equals rung CH2 row\tphysical comparison declined\n"
    )


def main(folder, classpath):
    folder.mkdir(parents=True, exist_ok=True)
    occurrences(folder / "occurrences.tsv")
    controls(folder / "controls.tsv")
    frames = StringIO()
    expected_stock = {}
    with (folder / "words.tsv").open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(
            (
                "left",
                "right",
                "cis",
                "rule",
                "sphere",
                "senior_side",
                "public",
                "RDKit",
                "atoms",
            )
        )
        for n in range(1, 5):
            words = ["".join(x) for x in product("RS", repeat=n)]
            groups = set()
            for left, right, cis in product(words, words, (False, True)):
                row, mol, axis = verify(left, right, cis)
                out.writerow((left, right, cis, *row))
                group = (*row[:3], cis)
                if classpath and group not in groups:
                    groups.add(group)
                    name = f"{left}-{right}-{cis}"
                    stock_row(frames, name, mol, axis, row[4])
                    expected_stock[name] = row[4] or "-"
    if classpath:
        (folder / "stock-input.tsv").write_text(frames.getvalue())
        actual = stock_labels(frames.getvalue(), classpath)
        assert actual == expected_stock
        (folder / "stock-observed.tsv").write_text(
            "case\tstock_Centres\n" + "".join(f"{k}\t{v}\n" for k, v in actual.items())
        )
    with (folder / "large.tsv").open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(
            (
                "left",
                "right",
                "cis",
                "seed",
                "rule",
                "sphere",
                "senior_side",
                "public",
                "RDKit",
                "atoms",
            )
        )
        left = "RSSR" * 64
        for same in (left, left.translate(str.maketrans("RS", "SR"))):
            for right in (same, same[:-1] + ("R" if same[-1] == "S" else "S")):
                for cis, seed in product((True, False), (None, 1717)):
                    row, _, _ = verify(left, right, cis, seed, oracle=False)
                    out.writerow((left, right, cis, seed, *row))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--classpath")
    args = parser.parse_args()
    main(args.folder, args.classpath)
