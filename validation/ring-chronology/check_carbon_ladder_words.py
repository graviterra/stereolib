"""Replay two-sphere carbon frames on halogen-decorated alkene ladders."""

import argparse
import csv
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_rule5_ladders import StateLimitError, read, stock_labels, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

FLIP = str.maketrans("RS", "SR")


def ladder(left, right, cis):
    if not left or len(left) != len(right) or set(left + right) - set("RS"):
        raise ValueError("Expected nonempty R/S words of equal length")
    graph = Chem.RWMol()
    partner = graph.AddAtom(Chem.Atom(6))

    def add(parent, element=6, bond=Chem.BondType.SINGLE):
        i = graph.AddAtom(Chem.Atom(element))
        graph.AddBond(parent, i, bond)
        return i

    chlorine = add(partner, 17)
    add(partner, 9)
    root = add(partner, bond=Chem.BondType.DOUBLE)
    rails = []
    starts = []
    for word in (left, right):
        rail = []
        incoming = add(root)
        starts.append(incoming)
        for level in range(len(word)):
            site = add(incoming)
            outgoing = add(site)
            if level % 2 == 0:
                for _ in range(2 + (level == len(word) - 1)):
                    add(outgoing, 9)
            rail.append(site)
            incoming = outgoing
        rails.append(rail)
    for lsite, rsite in zip(*rails, strict=True):
        rung = add(lsite)
        graph.AddBond(rung, rsite, Chem.BondType.SINGLE)
        add(rung, 17)
        add(rung, 17)
    for rail, word in zip(rails, (left, right), strict=True):
        for site, hand in zip(rail, word, strict=True):
            atom = graph.GetAtomWithIdx(site)
            assert [a.GetAtomicNum() for a in atom.GetNeighbors()] == [6, 6, 6]
            frame = [
                max(x.GetAtomicNum() for x in a.GetNeighbors())
                for a in atom.GetNeighbors()
            ] + [1]
            assert sorted(frame) == [1, 6, 9, 17]
            odd = sum(a < b for a, b in combinations(frame, 2)) % 2
            atom.SetChiralTag(
                Chem.ChiralType.CHI_TETRAHEDRAL_CW
                if (hand == "R") != odd
                else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
            )
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, starts[0])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SanitizeMol(graph)
    Chem.SetDoubleBondNeighborDirections(graph)
    assert graph.GetNumBonds() - graph.GetNumAtoms() + 1 == len(left)
    return graph.GetMol(), (partner, root), starts, rails, axis.GetIdx()


def expected(left, right, cis):
    for k, (a, b) in enumerate(zip(left, right, strict=True), 1):
        if (a == left[0]) != (b == right[0]):
            return (
                "4b",
                2 * k,
                int(b == right[0]),
                "Z" if cis == (a == left[0]) else "E",
            )
    if left == right:
        return None, None, None, None
    return (
        "5",
        2,
        int(left[0] == "S"),
        "seqCis" if cis == (left[0] == "R") else "seqTrans",
    )


def run(args):
    cases = []
    if args.large:
        a = ("RSSR" * args.large)[: args.large]
        for left in (a, a.translate(FLIP)):
            for b in (left, left.translate(FLIP)):
                for right, cis, seed in product(
                    (b, b[:-1] + b[-1].translate(FLIP)), (True, False), (None, 1717)
                ):
                    cases.append((left, right, cis, seed))
    else:
        for rank in range(1, args.max_rank + 1):
            words = ["".join(bits) for bits in product("RS", repeat=rank)]
            cases.extend((*row, None) for row in product(words, words, (True, False)))
    frames = StringIO()
    groups = set()
    stock = {}
    with args.output.open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(
            [
                "rank",
                "left",
                "right",
                "cis",
                "seed",
                "expected_rule",
                "expected_sphere",
                "expected_side",
                "expected_descriptor",
                "rdkit",
                "reader_rule",
                "reader_sphere",
                "reader_side",
                "descriptor",
                "retained",
                "unfolded",
                "physical",
                "smiles",
            ]
        )
        for left, right, cis, seed in cases:
            mol, ends, starts, rails, idx = ladder(left, right, cis)
            if seed is not None:
                order = list(range(mol.GetNumAtoms()))
                Random(seed).shuffle(order)
                mol = Chem.RenumberAtoms(mol, order)
                where = {old: new for new, old in enumerate(order)}
                ends = tuple(where[x] for x in ends)
                starts = [where[x] for x in starts]
                idx = mol.GetBondBetweenAtoms(*ends).GetIdx()
            prediction = expected(left, right, cis)
            rule, sphere, side, desc = prediction
            wire = None
            if not args.large:
                oracle = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(oracle)
                for rail, word in zip(rails, (left, right), strict=True):
                    assert (
                        "".join(
                            oracle.GetAtomWithIdx(i).GetProp("_CIPCode") for i in rail
                        )
                        == word
                    )
                axis = oracle.GetBondWithIdx(idx)
                wire = axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
                assert wire == {"seqCis": "z", "seqTrans": "e"}.get(desc, desc), (
                    left,
                    right,
                    cis,
                    wire,
                )
                group = (len(left), rule, sphere, side, cis)
                if args.classpath and group not in groups:
                    groups.add(group)
                    name = f"{left}-{right}-{int(cis)}"
                    stock_row(frames, name, mol, ends, wire)
                    stock[name] = wire or "-"
            reading = (None,) * 7
            if not args.oracle_only:
                try:
                    result = read(mol, max_states=args.budget, bond_index=idx)
                except StateLimitError:
                    if not args.baseline:
                        raise
                    reading = ("budget",) + (None,) * 6
                else:
                    end = next(e for e in result.ends if e.atom == ends[1])
                    actual_side = (
                        starts.index(end.senior) if end.senior is not None else None
                    )
                    reading = (
                        end.rule,
                        end.sphere,
                        actual_side,
                        result.descriptor,
                        end.retained_occurrences,
                        end.unfolded_occurrences,
                        end.physical_exchange_atoms,
                    )
                    if not args.baseline:
                        assert reading[:4] == prediction, (
                            left,
                            right,
                            cis,
                            prediction,
                            reading,
                        )
                        assert (
                            end.retained_occurrences == 0
                            and end.unfolded_occurrences is None
                            and end.physical_exchange_atoms > 0
                        )
            out.writerow(
                (
                    len(left),
                    left,
                    right,
                    cis,
                    seed,
                    *prediction,
                    wire,
                    *reading,
                    Chem.MolToSmiles(mol) if not args.large else None,
                )
            )
    if stock:
        args.output.with_suffix(".stock-input.tsv").write_text(frames.getvalue())
        actual = stock_labels(frames.getvalue(), args.classpath)
        args.output.with_suffix(".stock-observed.tsv").write_text(
            "case\tstock_Centres\n" + "".join(f"{k}\t{v}\n" for k, v in actual.items())
        )
        assert actual == stock


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-rank", default=4, type=int)
    parser.add_argument("--large", type=int)
    parser.add_argument("--budget", type=int, default=8192)
    parser.add_argument("--oracle-only", action="store_true")
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--classpath")
    run(parser.parse_args())
