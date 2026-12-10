"""Check a sphere-two 13C alkene reporter whose sibling order requires Rule 1b.

Run this script with RDKit. Supply --table for the results TSV and --queries for
explicit connection tables and signs readable by IsotopeStageOracle.java.
"""

import argparse
import csv
import sys
from contextlib import ExitStack
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_isotope_order_reporter import build
from alkene_rule1a_reporter import ReporterLimit, _hand, from_smiles
from polycyclic_alkene_priority import read

# Each tuple records the sites enriched with 13C on U and V and their expected
# signed priority. Every other atom has natural isotopic composition.
DIRECT = (("-", "-", 1), ("cage", "-", 1), ("-", "pendant", 1), ("cage", "pendant", 1))
FORK = (
    ("-", "-", 0),
    ("cage", "pendant", 1),
    ("pendant", "cage", -1),
    ("cage", "cage", 0),
    ("pendant", "pendant", 0),
)


def specimen(k, fork, mark_u, mark_v, hydrocarbon):
    chain = "C" * (k - 1)
    cage = f"C12{chain}C({chain}1){chain}2"
    ring_branch = f"{chain}C1{chain}1"
    pendant = f"C({ring_branch})({ring_branch}){ring_branch}"

    def arm(mark, direct):
        c = "[13C]" + cage[1:] if mark == "cage" else cage
        p = "[13C]" + pendant[1:] if mark == "pendant" else pendant
        if fork:
            return f"C({c}){p}"
        return c if direct == "cage" else p

    # Atom zero is the senior reference carrier (methyl or chlorine); atom
    # one is the opposing alkene carbon. The queried carbon bears U and V.
    prefix = "CC=" if hydrocarbon else "ClC(F)="
    mol = Chem.MolFromSmiles(
        f"{prefix}C({arm(mark_u, 'cage')}){arm(mark_v, 'pendant')}"
    )
    focus = 2 if hydrocarbon else 3
    u, v = [
        n.GetIdx() for n in mol.GetAtomWithIdx(focus).GetNeighbors() if n.GetIdx() != 1
    ]
    if fork:
        # At sphere two, each marked fork has exactly one labelled carbon and
        # one unlabelled carbon, independent of which physical child is marked.
        m = Chem.AddHs(mol)
        for ray, mark in ((u, mark_u), (v, mark_v)):
            shell = sorted(
                (n.GetAtomicNum(), n.GetIsotope())
                for n in m.GetAtomWithIdx(ray).GetNeighbors()
                if n.GetIdx() != focus
            )
            assert shell == [(1, 0), (6, 0), (6, 13 if mark != "-" else 0)]
    return mol, focus, u, v


def frame_ball(spec, radius):
    """Canonical heavy-atom subgraph with the two physical carriers held fixed."""
    mol, focus, u, v = spec
    d = Chem.GetDistanceMatrix(mol)[focus]
    graph = Chem.RWMol(mol)
    for number, idx in enumerate((focus, u, v), 1):
        graph.GetAtomWithIdx(idx).SetAtomMapNum(number)
    for i in reversed(range(mol.GetNumAtoms())):
        if d[i] > radius:
            graph.RemoveAtom(i)
    graph.UpdatePropertyCache(strict=False)
    return Chem.MolToSmiles(graph)


def check_radius(k, hydrocarbon):
    base = specimen(k, True, "cage", "pendant", hydrocarbon)
    swapped = specimen(k, True, "pendant", "cage", hydrocarbon)
    for r in (k + 1, k + 2):
        same = frame_ball(base, r) == frame_ball(swapped, r)
        assert same == (r == k + 1), (k, hydrocarbon, r)


def query(handle, name, mol, focus, u, v, before, after):
    explicit = Chem.AddHs(mol)
    atoms = ",".join(
        f"{a.GetAtomicNum()}:{a.GetIsotope()}" for a in explicit.GetAtoms()
    )
    bonds = ",".join(
        f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:{int(b.GetBondTypeAsDouble())}"
        for b in explicit.GetBonds()
    )
    print(
        name, atoms, bonds, f"{focus}:{u}:{v}:{before}:{after}", sep="\t", file=handle
    )


def tetrahedral_reporters(output, oracle):
    writer = csv.writer(output, delimiter="\t", lineterminator="\n") if output else None
    if writer:
        writer.writerow(
            (
                "k",
                "ligands",
                "13C_on_U",
                "13C_on_V",
                "source_height",
                "spacer",
                "duplicates",
                "no_mixed_child_row",
                "atoms",
                "CW",
                "without_mass",
                "without_origin",
                "SMILES",
            )
        )
    total = strict = 0
    for k in (3, 4, 6, 9, 12):
        for fork, cases in ((False, DIRECT), (True, FORK)):
            for mark_u, mark_v, sign in cases:
                source, focus, u, v = specimen(k, fork, mark_u, mark_v, True)
                axis = source.GetBondBetweenAtoms(1, focus).GetIdx()
                probe = build(source, axis, focus)
                mol = probe.molecule
                assert probe.no_mixed_child_row
                assert probe.ports == (u, v)
                assert probe.source_height == (2 if fork else 1) + 2 * k
                assert probe.spacer_length == probe.source_height + 1
                assert probe.duplicates == (24 if fork else 12)
                assert (
                    mol.GetNumBonds() == mol.GetNumAtoms() - 1
                    and mol.GetRingInfo().NumRings() == 0
                )
                assert all(
                    b.GetBondType() == Chem.BondType.SINGLE for b in mol.GetBonds()
                )
                hand = probe.clockwise()
                assert hand == {1: "R", -1: "S", 0: None}[sign]
                smiles = Chem.MolToSmiles(mol)
                if hand:
                    # Reparse the actual connection table with its stereo frame.
                    # Locate the new index of the focus via its unique Br substituent.
                    parsed = from_smiles(smiles)
                    (bromine,) = (
                        a for a in parsed.GetAtoms() if a.GetAtomicNum() == 35
                    )
                    (root,) = bromine.GetNeighbors()
                    rdCIPLabeler.AssignCIPLabels(parsed, atomsToLabel=[root.GetIdx()])
                    assert root.GetProp("_CIPCode") == hand
                    strict += 1
                natural = Chem.Mol(mol)
                for a in natural.GetAtoms():
                    a.SetIsotope(0)
                no_mass = _hand(natural)
                assert no_mass == (None if fork else "R")
                neutral = Chem.Mol(mol)
                for a in neutral.GetAtoms():
                    # A real Si has four explicit neighbours. Every duplicate Si
                    # has its incoming bond and its outgoing spacer. Only the
                    # terminal rank-code silicons are singly connected.
                    if a.GetAtomicNum() == 14 and a.GetDegree() == 1:
                        a.SetAtomicNum(6)
                Chem.SanitizeMol(neutral)
                no_origin = _hand(neutral)
                mass_alone = int(mark_u != "-") - int(mark_v != "-")
                assert no_origin == {1: "R", -1: "S", 0: None}[mass_alone]
                if writer:
                    writer.writerow(
                        (
                            k,
                            "fork" if fork else "direct",
                            mark_u,
                            mark_v,
                            probe.source_height,
                            probe.spacer_length,
                            probe.duplicates,
                            probe.no_mixed_child_row,
                            mol.GetNumAtoms(),
                            hand or "-",
                            no_mass or "-",
                            no_origin or "-",
                            smiles,
                        )
                    )
                if oracle:
                    first, second = tuple(
                        n.GetIdx() for n in mol.GetAtomWithIdx(0).GetNeighbors()
                    )[2:]
                    name = f"reporter-{k}-{fork}-{mark_u}-{mark_v}"
                    query(oracle, name, mol, 0, first, second, 0 if fork else 1, sign)
                total += 1
    # The final ring carbon can simultaneously close onto the entry and have
    # an enriched methyl as its other child. An enriched ring entry is real
    # on first visit and unlabelled upon duplication; it passes the condition.
    for smiles, expected in (
        ("CC=C(C1CC1[13CH3])C", False),
        ("CC=C([13CH]1CC1)C", True),
    ):
        subject = Chem.MolFromSmiles(smiles)
        reporter = build(subject, subject.GetBondBetweenAtoms(1, 2).GetIdx(), 2)
        assert reporter.no_mixed_child_row == expected
    # The complete reporter is necessary even though the first isotope
    # difference is in sphere two. Check both independent refusal limits.
    size = mol.GetNumAtoms()
    assert build(source, axis, focus, max_atoms=size).molecule.GetNumAtoms() == size
    for limits in ({"max_atoms": size - 1}, {"max_depth": 2}):
        try:
            build(source, axis, focus, **limits)
        except ReporterLimit:
            pass
        else:
            raise AssertionError(limits)
    print(
        f"{total} molecular reporters passed isotope/origin erasure controls; {strict} strict tetrahedral hands survived SMILES readback."
    )


def run(table, queries):
    headings = (
        "k",
        "opposite_end",
        "ligands",
        "13C_on_U",
        "13C_on_V",
        "U_to_reference",
        "numbering",
        "winner",
        "rule",
        "sphere",
        "reader_EZ",
        "RDKit_EZ",
    )
    writer = csv.writer(table, delimiter="\t", lineterminator="\n") if table else None
    if writer:
        writer.writerow(headings)
    rng = Random(32301)
    count = isotope_decisions = 0
    for k in (3, 4, 6, 9, 12):
        for hydrocarbon in (True, False):
            check_radius(k, hydrocarbon)
            other = "Me/H" if hydrocarbon else "Cl/F"
            for fork, cases in ((False, DIRECT), (True, FORK)):
                for mark_u, mark_v, sign in cases:
                    mol, focus, u, v = specimen(k, fork, mark_u, mark_v, hydrocarbon)
                    axis = mol.GetBondBetweenAtoms(1, focus)
                    axis.SetStereoAtoms(0, u)
                    rule = ("Centres-2" if fork else "Centres-1b") if sign else None
                    sphere = (2 if fork else 1 + 2 * k) if sign else None
                    winner = {1: u, -1: v, 0: None}[sign]
                    for cis in (True, False):
                        axis.SetStereo(
                            Chem.BondStereo.STEREOCIS
                            if cis
                            else Chem.BondStereo.STEREOTRANS
                        )
                        expected_ez = (
                            ("Z" if (sign > 0) == cis else "E") if sign else None
                        )
                        for shuffled in (False, True):
                            order = list(range(mol.GetNumAtoms()))
                            if shuffled:
                                rng.shuffle(order)
                            sample = Chem.RenumberAtoms(mol, order)
                            f, a, b = map(order.index, (focus, u, v))
                            result = read(sample)
                            end = next(e for e in result.ends if e.atom == f)
                            observed = (
                                None if end.senior is None else order[end.senior],
                                end.rule,
                                end.sphere,
                                result.descriptor,
                            )
                            settings = (
                                k,
                                other,
                                "fork" if fork else "direct",
                                mark_u,
                                mark_v,
                                "cis" if cis else "trans",
                                "shuffled" if shuffled else "input",
                            )
                            assert observed == (winner, rule, sphere, expected_ez), (
                                settings,
                                observed,
                            )
                            target = sample.GetBondBetweenAtoms(order.index(1), f)
                            rdCIPLabeler.AssignCIPLabels(
                                sample, bondsToLabel=[target.GetIdx()]
                            )
                            ez = (
                                target.GetProp("_CIPCode")
                                if target.HasProp("_CIPCode")
                                else None
                            )
                            assert ez == expected_ez, (settings, ez, expected_ez)
                            if writer:
                                writer.writerow(
                                    (
                                        *settings,
                                        {1: "U", -1: "V", 0: "tie"}[sign],
                                        rule or "-",
                                        sphere or "-",
                                        result.descriptor or "-",
                                        ez or "-",
                                    )
                                )
                            if queries:
                                query(
                                    queries,
                                    ":".join(map(str, settings)),
                                    sample,
                                    f,
                                    a,
                                    b,
                                    0 if fork else 1,
                                    sign,
                                )
                            count += 1
                            isotope_decisions += rule == "Centres-2"
    print(
        f"{count} priority and geometry readings passed with RDKit {rdBase.rdkitVersion}; "
        f"{isotope_decisions} were decided by Rule 2."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="write the results as a headed TSV")
    parser.add_argument(
        "--queries", type=Path, help="write the stock Centres oracle input"
    )
    parser.add_argument(
        "--reporters",
        type=Path,
        help="write tetrahedral reporter SMILES and both erasure controls as a TSV",
    )
    parser.add_argument(
        "--reporter-queries",
        type=Path,
        help="write explicit tetrahedral reporter queries for the stock oracle",
    )
    args = parser.parse_args()
    outputs = [
        path.resolve()
        for path in (args.table, args.queries, args.reporters, args.reporter_queries)
        if path
    ]
    if len(outputs) != len(set(outputs)):
        parser.error("use distinct output files")
    with ExitStack() as files:
        table, queries, reporters, reporter_queries = (
            files.enter_context(path.open("w", newline="")) if path else None
            for path in (
                args.table,
                args.queries,
                args.reporters,
                args.reporter_queries,
            )
        )
        run(table, queries)
        tetrahedral_reporters(reporters, reporter_queries)
