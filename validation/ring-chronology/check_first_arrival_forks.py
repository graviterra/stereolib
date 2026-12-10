"""Check conflicting Rule 4b comparisons at constitutionally ordered ring forks."""

import argparse
import csv
import sys
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import directed_components, retained_tree
from check_rule5_ladders import stock_labels, stock_row
from core_copy_priority import _fixed_port_order, compare_physical_exchange
from polycyclic_alkene_priority import (
    StateLimitError,
    _compare,
    _graph,
    _isotope_offsets,
    read,
)

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
SINGLE = Chem.BondType.SINGLE


def fork(words, cis, bridged):
    graph = Chem.RWMol()
    partner = graph.AddAtom(Chem.Atom(6))

    def attach(v, z=6, bond=SINGLE):
        w = graph.AddAtom(Chem.Atom(z))
        graph.AddBond(v, w, bond)
        return w

    def spacer(v, z, count):
        w = attach(v)
        for _ in range(count):
            attach(w, z)
        return w

    chlorine = attach(partner, 17)
    attach(partner, 9)
    root = attach(partner, bond=Chem.BondType.DOUBLE)
    starts, rails, methyls = [], [], []
    for _ in words:
        entry = spacer(root, 35, 2)
        x = attach(entry)
        # Insert the CH2 branch first so iteration by input order gives the wrong winner.
        yh = attach(attach(x))
        spacer(yh, 9, 3)
        yf = attach(spacer(x, 9, 2))
        methyls.append(attach(yf))
        starts.append(entry)
        rails.append((x, yf, yh))
    for left, right in zip(rails[0][1:], rails[1][1:], strict=True):
        graph.AddBond(left, right, SINGLE)
    if bridged:
        graph.AddBond(*methyls, SINGLE)
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, starts[0])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SanitizeMol(graph)
    Chem.SetDoubleBondNeighborDirections(graph)
    explicit = Chem.AddHs(graph)
    for sites, word in zip(rails, words, strict=True):
        for v, hand in zip(sites, word, strict=True):
            rows = []
            for w in explicit.GetAtomWithIdx(v).GetNeighbors():
                children = [
                    a.GetAtomicNum() for a in w.GetNeighbors() if a.GetIdx() != v
                ]
                rows.append((w.GetAtomicNum(), tuple(sorted(children, reverse=True))))
            assert len(set(rows)) == 4
            odd = sum(a < b for a, b in combinations(rows, 2)) % 2
            graph.GetAtomWithIdx(v).SetChiralTag(CW if (hand == "R") != odd else CCW)
    return graph.GetMol(), (partner, root), starts, rails


def occurrence_hands(mol, axis, site):
    """Read full Rule 1a port ranks on the retained tree under each core convention."""
    m, z, adj, extra = _graph(mol)
    partner, root = axis
    assert _fixed_port_order(m, z, adj, root, partner, site, adj[site]) is None
    for core in (None, partner):
        atoms, tree, real, marks, masses, depth, _ = retained_tree(
            root,
            z,
            adj,
            extra,
            _isotope_offsets(m),
            {},
            10000,
            StateLimitError,
            core_partner=core,
        )
        facing, _, branches, labels, _, _ = directed_components(
            atoms, tree, marks, masses, z
        )
        ranks = _compare(labels, [0] * len(labels), branches, None, 2 * max(depth))
        hands = set()
        for i, v in enumerate(atoms):
            if v == site and real[i]:
                ports = {atoms[j]: j for j in tree[i]}
                keys = [ranks[facing[i, ports[w]]] for w in adj[v]]
                assert len(set(keys)) == 4
                odd = sum(a < b for a, b in combinations(keys, 2)) % 2
                hands.add(
                    "R" if (m.GetAtomWithIdx(v).GetChiralTag() == CW) != odd else "S"
                )
        yield hands


def check_tied_fork():
    mol, (partner, root), starts, rails = fork(("RRS", "RSR"), True, True)
    # Equalize the two onward second-sphere rows at X. Deeper environments
    # still differ, so this local row certificate must leave the case open.
    changed = Chem.RWMol(mol)
    for x, yf, _ in rails:
        (cf2,) = {a.GetIdx() for a in changed.GetAtomWithIdx(x).GetNeighbors()} & {
            a.GetIdx() for a in changed.GetAtomWithIdx(yf).GetNeighbors()
        }
        for a in changed.GetAtomWithIdx(cf2).GetNeighbors():
            if a.GetAtomicNum() == 9:
                a.SetAtomicNum(1)
    Chem.SanitizeMol(changed)
    m, z, adj, _ = _graph(changed)
    assert compare_physical_exchange(m, z, adj, root, partner, starts, len(z)) is None


def check(output, classpath=None):
    check_tied_fork()
    frames = StringIO()
    stock_expected = {}
    output.parent.mkdir(exist_ok=True, parents=True)
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "ethylene_bridge",
                "left_X_F_H",
                "right_X_F_H",
                "cis",
                "redraw",
                "senior_side",
                "sphere",
                "public",
                "RDKit",
                "SMILES",
            )
        )
        for bridged, left_ref, right_ref, left_wins, cis in product(
            (False, True), "RS", "RS", (True, False), (True, False)
        ):

            def word(ref, wins):
                other = "S" if ref == "R" else "R"
                return ref + (ref + other if wins else other + ref)

            words = (word(left_ref, left_wins), word(right_ref, not left_wins))
            mol, axis, starts, rails = fork(words, cis, bridged)
            if words == ("RRS", "RSR") and cis:
                hands = {"R", "S"} if bridged else {"R"}
                assert list(occurrence_hands(mol, axis, rails[0][1])) == [hands, hands]
            for seed in (None, 1717):
                order = list(range(mol.GetNumAtoms()))
                if seed is not None:
                    Random(seed).shuffle(order)
                draw = Chem.RenumberAtoms(mol, order)
                partner, root = map(order.index, axis)
                entries = list(map(order.index, starts))
                m, z, adj, _ = _graph(draw)
                direct = compare_physical_exchange(
                    m, z, adj, root, partner, entries, len(z)
                )
                assert direct == ("4b", 1 if left_wins else -1, 4), (words, direct)
                index = draw.GetBondBetweenAtoms(partner, root).GetIdx()
                result = read(draw, bond_index=index, max_states=len(z))
                end = next(e for e in result.ends if e.atom == root)
                expected = "Z" if cis == left_wins else "E"
                assert (
                    end.rule,
                    end.sphere,
                    end.senior,
                    end.physical_exchange_atoms,
                    result.descriptor,
                ) == ("4b", 4, entries[int(not left_wins)], len(z), expected)
                rdCIPLabeler.AssignCIPLabels(draw)
                oracle = draw.GetBondWithIdx(index).GetProp("_CIPCode")
                assert oracle == expected, (words, expected, oracle)
                if classpath:
                    name = f"bridge{int(bridged)}-{words[0]}-{words[1]}-cis{int(cis)}-{seed}"
                    stock_row(frames, name, draw, (partner, root), expected)
                    stock_expected[name] = expected
                writer.writerow(
                    (
                        bridged,
                        *words,
                        cis,
                        seed,
                        "left" if left_wins else "right",
                        end.sphere,
                        result.descriptor,
                        oracle,
                        Chem.MolToSmiles(draw),
                    )
                )
    if classpath:
        output.with_suffix(".stock-input.tsv").write_text(frames.getvalue())
        actual = stock_labels(frames.getvalue(), classpath)
        with output.with_suffix(".stock-observed.tsv").open("w") as stream:
            out = csv.writer(stream, delimiter="\t", lineterminator="\n")
            out.writerow(("case", "public", "stock_Centres"))
            for name, expected in stock_expected.items():
                out.writerow((name, expected, actual.get(name)))
        assert len(stock_expected) == 64 and actual == stock_expected
    print(
        f"64 fork readings and one tied-row refusal passed under RDKit {rdBase.rdkitVersion}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classpath", help="Centres jar and compiled oracle classes")
    args = parser.parse_args()
    check(args.output, args.classpath)
