"""Check Rule 5 in polycyclic ladders with S/O/C/H tetrahedral frames."""

import argparse
import csv
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_branched_priority_invariance import stock_labels
from check_two_ring_alkene_hands import stock_row
from polycyclic_alkene_priority import StateLimitError, read
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def ladder(word, cis, mismatch=False, *, right_word=None):
    if right_word is None:
        right_word = word.translate(str.maketrans("RS", "SR"))
    if len(right_word) != len(word) or not word or set(word + right_word) - set("RS"):
        raise ValueError("Expected two nonempty R/S words of equal length")
    graph = Chem.RWMol()
    partner = graph.AddAtom(Chem.Atom(6))

    def append(parent, element, bond=Chem.BondType.SINGLE):
        child = graph.AddAtom(Chem.Atom(element))
        graph.AddBond(parent, child, bond)
        return child

    chlorine = append(partner, 17)
    append(partner, 9)
    root = append(partner, 6, Chem.BondType.DOUBLE)
    rails = []
    for _ in range(2):
        site = root
        rail = []
        for level in range(len(word)):
            if level % 2:
                site = append(site, 8)
            site = append(site, 6)
            rail.append(site)
        append(site, 8 if len(word) % 2 else 6)
        rails.append(rail)
    for left, right in zip(*rails, strict=True):
        sulfur = append(left, 16)
        graph.AddBond(sulfur, right, Chem.BondType.SINGLE)
    for side, rail in enumerate(rails):
        for level, site in enumerate(rail):
            is_r = (right_word if side else word)[level] == "R"
            if mismatch and side and level == len(word) - 1:
                is_r = not is_r
            atom = graph.GetAtomWithIdx(site)
            frame = [a.GetAtomicNum() for a in atom.GetNeighbors()] + [1]
            assert sorted(frame) == [1, 6, 8, 16]
            odd = sum(a < b for a, b in combinations(frame, 2)) % 2
            atom.SetChiralTag(
                Chem.ChiralType.CHI_TETRAHEDRAL_CW
                if is_r != odd
                else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
            )
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, rails[0][0])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SanitizeMol(graph)
    Chem.SetDoubleBondNeighborDirections(graph)
    mol = graph.GetMol()
    assert mol.GetNumBonds() - mol.GetNumAtoms() + 1 == len(word)
    return mol, (partner, root), rails, axis.GetIdx()


def words(rank):
    if rank <= 3:
        return ["".join(bits) for bits in product("RS", repeat=rank)]
    templates = ("R" * rank, ("RS" * rank)[:rank], ("RSSRRS" * rank)[:rank])
    return sorted(
        {w for t in templates for w in (t, t.translate(str.maketrans("RS", "SR")))}
    )


def check(output, baseline, classpath):
    frames = StringIO()
    expected_stock = {}
    stock_file = output.with_suffix(".stock.tsv")
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "rank",
                "word",
                "cis",
                "mismatch",
                "smiles",
                "RDKit",
                "full",
                "suppressed",
                "consensus",
                "max_retained",
            )
        )
        for rank in range(1, 7):
            for word, cis, mismatch in product(
                words(rank), (True, False), (False, True)
            ):
                mol, ends, rails, index = ladder(word, cis, mismatch)
                oracle = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(oracle)
                for side, rail in enumerate(rails):
                    for level, site in enumerate(rail):
                        opposite = bool(side) ^ (
                            mismatch and side and level == rank - 1
                        )
                        is_r = (word[level] == "R") != opposite
                        assert oracle.GetAtomWithIdx(site).GetProp("_CIPCode") == (
                            "R" if is_r else "S"
                        )
                axis = oracle.GetBondWithIdx(index)
                wire = axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
                expected = "seqCis" if cis == (word[0] == "R") else "seqTrans"
                results = [
                    read(mol, bond_index=index, core_copies=mode)
                    for mode in ("full", "suppressed", "consensus")
                ]
                descriptors = [result.descriptor for result in results]
                ends_read = [
                    next(e for e in r.ends if e.atom == ends[1]) for r in results
                ]
                writer.writerow(
                    (
                        rank,
                        word,
                        cis,
                        mismatch,
                        Chem.MolToSmiles(mol),
                        wire,
                        *descriptors,
                        max(e.retained_occurrences for e in ends_read),
                    )
                )
                if mismatch:
                    assert all(e.rule != "5" for e in ends_read)
                else:
                    assert wire == {"seqCis": "z", "seqTrans": "e"}[expected]
                    if baseline:
                        assert descriptors == [None] * 3
                    else:
                        assert descriptors == [expected] * 3, (word, results)
                        assert all(
                            (e.senior, e.rule, e.sphere)
                            == (rails[word[0] == "S"][0], "5", 1)
                            for e in ends_read
                        )
                    if classpath and rank in (1, 3, 6) and word in words(rank)[:2]:
                        name = f"n{rank}-{word}-cis{int(cis)}"
                        stock_row(frames, name, mol, ends, wire)
                        expected_stock[name] = wire
    if not baseline:
        mol, _, _, index = ladder("RSS", True)
        direct = read(mol, bond_index=index, max_states=100)
        assert direct.descriptor == "seqCis"
        end = next(e for e in direct.ends if e.rule == "5")
        assert end.unfolded_occurrences is None and end.retained_occurrences == 0
        assert end.physical_exchange_atoms == Chem.AddHs(mol).GetNumAtoms()
        try:
            read(mol, bond_index=index, max_states=1)
        except StateLimitError:
            pass
        else:
            raise AssertionError("Ladder escaped its one-state budget")
    if classpath:
        stock_file.write_text(frames.getvalue())
        assert stock_labels(frames.getvalue(), classpath) == expected_stock


def large_panel(output):
    """Check physical winners on large ladders without enumerating CIP digraphs."""
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "rank",
                "word",
                "cis",
                "shuffle_seed",
                "limit",
                "descriptor",
                "senior_atom",
                "physical_exchange_atoms",
                "states",
                "unfolded",
                "retained",
            )
        )
        for rank in (12, 32, 64, 128, 256):
            limit = 24 * rank + 100
            pattern = ("RSS" * rank)[:rank]
            mirror = pattern.translate(str.maketrans("RS", "SR"))
            for word, cis in product((pattern, mirror), (True, False)):
                mol, ends, rails, _ = ladder(word, cis)
                expected = "seqCis" if cis == (word[0] == "R") else "seqTrans"
                for seed in (None, 1009 + rank):
                    order = list(range(mol.GetNumAtoms()))
                    if seed is not None:
                        Random(seed).shuffle(order)
                    drawing = (
                        Chem.RenumberAtoms(mol, order) if seed is not None else mol
                    )
                    partner, root = (order.index(v) for v in ends)
                    index = drawing.GetBondBetweenAtoms(partner, root).GetIdx()
                    senior = order.index(rails[word[0] == "S"][0])
                    result = read(drawing, bond_index=index, max_states=limit)
                    end = next(e for e in result.ends if e.atom == root)
                    assert (result.descriptor, end.rule, end.sphere, end.senior) == (
                        expected,
                        "5",
                        1,
                        senior,
                    )
                    assert (
                        end.unfolded_occurrences is None
                        and end.retained_occurrences == 0
                    )
                    assert end.physical_exchange_atoms == Chem.AddHs(mol).GetNumAtoms()
                    writer.writerow(
                        (
                            rank,
                            word,
                            cis,
                            seed,
                            limit,
                            result.descriptor,
                            senior,
                            end.physical_exchange_atoms,
                            end.states,
                            end.unfolded_occurrences,
                            end.retained_occurrences,
                        )
                    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--classpath")
    parser.add_argument(
        "--large", type=Path, help="Write the large direct-certificate panel"
    )
    args = parser.parse_args()
    check(args.output, args.baseline, args.classpath)
    if args.large:
        large_panel(args.large)
