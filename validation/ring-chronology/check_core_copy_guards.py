"""Check the core-copy reader's domain, order invariance and reference controls."""

from itertools import product
from pathlib import Path

from check_branched_priority_invariance import LEFT, RIGHT, depictions
from check_branched_priority_invariance import molecule as branched
from check_core_copy_diagonal import molecule, prediction
from core_copy_priority import compare_single_donors
from polycyclic_alkene_priority import (
    StateLimitError,
    _compare,
    _graph,
    _isotope_offsets,
    read,
)
from rdkit import Chem

MODES = ("consensus", "full", "suppressed")
DESCRIPTOR = {"z": "seqCis", "e": "seqTrans"}


def certificate(graph, ends, rays, mode):
    mol, z, adj, extra = _graph(graph)
    partner, root = ends
    return compare_single_donors(
        mol,
        z,
        adj,
        extra,
        _isotope_offsets(mol),
        root,
        partner,
        rays,
        100_000,
        StateLimitError,
        _compare,
        mode,
    )


def guard_controls():
    graph, ends, rays = molecule(0, 1, 0)
    equal = Chem.Mol(graph)
    equal.GetAtomWithIdx(rays[0]).InvertChirality()
    missing = Chem.Mol(graph)
    missing.GetAtomWithIdx(rays[0]).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    isotope = Chem.Mol(graph)
    methyl = next(a for a in isotope.GetAtoms() if a.GetTotalNumHs() == 3)
    methyl.SetIsotope(13)

    # Replace the F attached to the opposite endpoint by unconfigured CH(F)Cl.
    remote = Chem.RWMol(graph)
    carbon = next(
        a
        for a in remote.GetAtomWithIdx(ends[0]).GetNeighbors()
        if a.GetAtomicNum() == 9
    )
    carbon.SetAtomicNum(6)
    for number in (9, 17):
        remote.AddBond(
            carbon.GetIdx(), remote.AddAtom(Chem.Atom(number)), Chem.BondType.SINGLE
        )
    Chem.SanitizeMol(remote)

    for mode in MODES:
        assert certificate(graph, ends, rays, mode)[0] == "5"
        for name, control in (
            ("equal", equal),
            ("missing", missing),
            ("isotope", isotope),
            ("remote", remote),
        ):
            assert certificate(control, ends, rays, mode) is None, (mode, name)


def public(graph, mode):
    (axis,) = (b for b in graph.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
    return read(graph, bond_index=axis.GetIdx(), core_copies=mode)


def redraw_controls():
    for p, q, bridge in ((0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)):
        for mirror, cis in product((False, True), repeat=2):
            graph, _, _ = molecule(p, q, bridge, mirror, cis)
            full, suppressed = (
                DESCRIPTOR[prediction(p, q, mirror, cis, copy)[1]]
                for copy in (True, False)
            )
            for name, drawing in depictions(graph):
                for mode, expected in zip(
                    MODES,
                    (full if full == suppressed else None, full, suppressed),
                    strict=True,
                ):
                    result = public(drawing, mode)
                    assert result.descriptor == expected, (
                        p,
                        q,
                        bridge,
                        mirror,
                        cis,
                        name,
                        mode,
                        result,
                    )


def branched_controls():
    for opposite, cis in product((False, True), repeat=2):
        graph, _, _ = branched(LEFT, RIGHT, opposite, (), cis)
        full = "Z" if cis != opposite else "E"
        suppressed = "E" if full == "Z" else "Z"
        for mode, expected in zip(MODES, (None, full, suppressed), strict=True):
            result = public(graph, mode)
            assert result.descriptor == expected, (opposite, cis, mode, result)
            if expected:
                (end,) = (end for end in result.ends if end.rule == "4b")
                assert end.sphere == (2 if opposite else 4), (opposite, mode, end)


def published_control():
    suite = Path(__file__).resolve().parents[1] / "compounds.smi"
    (row,) = (
        line.split("\t")
        for line in suite.read_text().splitlines()
        if "\tVS229\t" in line
    )
    assert row[2] == "2e 3e 4R 7S"
    graph = Chem.MolFromSmiles(row[0])
    Chem.SetBondStereoFromDirections(graph)
    for mode in MODES:
        result = public(graph, mode)
        assert result.descriptor == "seqTrans", (mode, result)
        assert [(end.rule, end.sphere) for end in result.ends if end.rule == "5"] == [
            ("5", 1)
        ]


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    guard_controls()
    redraw_controls()
    branched_controls()
    published_control()
    print("Core-copy guard, redraw, branched and published controls passed.")
