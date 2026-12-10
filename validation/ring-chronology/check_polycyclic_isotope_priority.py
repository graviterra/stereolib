"""Regression checks for the physical Rule 2 reader on shared and repeated paths."""

import sys
from pathlib import Path
from random import Random

from check_shared_isotope_paths import CCW, CW, A, B, U, V, W, cage, diether, make_graph
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import (
    _blocks,
    _compare,
    _dag,
    _graph,
    read,
    read_tetrahedral,
)

SINGLE = Chem.BondType.SINGLE
RULE = "Centres-2"


def exocyclic(mol):
    graph = Chem.RWMol(mol)
    partner = graph.AddAtom(Chem.Atom(6))
    for atom in mol.GetAtomWithIdx(W).GetNeighbors():
        if atom.GetAtomicNum() in (9, 17):
            i = atom.GetIdx()
            graph.RemoveBond(W, i)
            graph.AddBond(partner, i, SINGLE)
    graph.AddBond(W, partner, Chem.BondType.DOUBLE)
    Chem.SanitizeMol(graph)
    return graph.GetMol(), partner


def shared_probe(mol, sphere, a_prefers_u):
    alkene, partner = exocyclic(mol)
    fluorine, chlorine = [
        a.GetIdx()
        for a in mol.GetAtomWithIdx(W).GetNeighbors()
        if a.GetAtomicNum() in (9, 17)
    ]
    rng = Random(1945)
    for labels in ((), (A,), (B,), (A, B)):
        winner = None
        if len(labels) == 1:
            winner = U if (labels == (A,)) == a_prefers_u else V
        for cw in (True, False):
            tet, ene = Chem.Mol(mol), Chem.Mol(alkene)
            for atom in labels:
                tet.GetAtomWithIdx(atom).SetIsotope(13)
                ene.GetAtomWithIdx(atom).SetIsotope(13)
            tet.GetAtomWithIdx(W).SetChiralTag(CW if cw else CCW)
            bond = ene.GetBondBetweenAtoms(W, partner)
            bond.SetStereoAtoms(U, chlorine)
            bond.SetStereo(
                Chem.BondStereo.STEREOCIS if cw else Chem.BondStereo.STEREOTRANS
            )
            for shuffled in (False, True):
                to = list(range(tet.GetNumAtoms()))
                eo = list(range(ene.GetNumAtoms()))
                if shuffled:
                    rng.shuffle(to)
                    rng.shuffle(eo)
                t = read_tetrahedral(Chem.RenumberAtoms(tet, to), to.index(W))
                e = read(Chem.RenumberAtoms(ene, eo))
                end = next(x for x in e.ends if eo[x.atom] == W)
                if winner is None:
                    assert (
                        t.priority,
                        t.descriptor,
                        end.senior,
                        end.rule,
                        end.sphere,
                        e.descriptor,
                    ) == (None,) * 6
                else:
                    other = V if winner == U else U
                    assert tuple(to[i] for i in t.priority) == (
                        chlorine,
                        fluorine,
                        winner,
                        other,
                    )
                    assert t.descriptor == ("S" if (winner == U) == cw else "R")
                    assert (eo[end.senior], end.rule, end.sphere) == (
                        winner,
                        RULE,
                        sphere,
                    )
                    assert e.descriptor == ("Z" if (winner == U) == cw else "E")


def direct():
    # Natural carbon's standard atomic weight lies strictly between 12C and 13C.
    for smi, winner in (
        ("[11CH3]C(C)=C(F)Cl", 2),
        ("[12CH3]C(C)=C(F)Cl", 2),
        ("[13CH3]C(C)=C(F)Cl", 0),
        ("[2H]C([3H])=C(F)Cl", 2),
    ):
        end = read(Chem.MolFromSmiles(smi)).ends[0]
        assert (end.senior, end.rule, end.sphere) == (winner, RULE, 1), (smi, end)
    for smi in (
        "FC([19F])=C(C)Cl",
        "IC([127I])=C(C)Cl",
        "[13CH3]C([13CH3])=C(F)Cl",
        "FC(Cl)=C(C([13CH3])C)C(C)[13CH3]",
    ):
        assert any(e.senior is None for e in read(Chem.MolFromSmiles(smi)).ends)
    m = Chem.MolFromSmiles("FC(Cl)=C(C([13CH3])C)C(C)C")
    end = read(m).ends[1]
    assert (end.senior, end.rule, end.sphere) == (4, RULE, 2)


def repeated_paths(k):
    # Each arm passes through k cyclobutane blocks before its isotope probe.
    # Each block doubles the number of paths and contributes three bonds
    # (one entry bond and two ring bonds) along each shortest route.
    m = Chem.MolFromSmiles("FC(Cl)=C([13CH3])C")
    g = Chem.RWMol(m)
    tops = []
    for target in (4, 5):
        g.RemoveBond(3, target)
        last = 3
        for step in range(k):
            a, b, c, d = [g.AddAtom(Chem.Atom(6)) for _ in range(4)]
            if step == 0:
                tops.append(a)
            for x, y in ((last, a), (a, b), (a, c), (b, d), (c, d)):
                g.AddBond(x, y, SINGLE)
            last = d
        g.AddBond(last, target, SINGLE)
    Chem.SanitizeMol(g)
    end = read(g).ends[1]
    assert (end.senior, end.rule, end.sphere) == (tops[0], RULE, 3 * k + 1)
    assert end.unfolded_occurrences > 2**k
    assert end.states < 50 * k
    return end


def remote_caps(length, swapped, background):
    # Four carbon linkers P,Q,R,S follow F and Cl in the atom list.
    elements = [6] * 5 + [9, 17] + [6] * 4
    p, q, r, s = range(7, 11)
    edges = [
        (W, U),
        (W, V),
        (W, 5),
        (W, 6),
        (U, p),
        (p, A),
        (A, q),
        (q, V),
        (U, r),
        (r, B),
        (B, s),
        (s, V),
    ]
    for linker in (p, q, r, s):
        last = linker
        oxygen = (linker in (p, s)) != swapped
        cap = [8 if oxygen else 6] + ([6] if linker in (p, s) else [])
        for z in [6] * length + cap:
            current = len(elements)
            elements.append(z)
            edges.append((last, current))
            last = current
    tetra = make_graph(elements, edges)
    for atom in tetra.GetAtoms():
        if atom.GetAtomicNum() == 6:
            atom.SetIsotope(13 if atom.GetIdx() == A else background)
    tetra.GetAtomWithIdx(W).SetChiralTag(CW)
    rdCIPLabeler.AssignCIPLabels(tetra)
    tetra_code = "R" if swapped else "S"
    assert tetra.GetAtomWithIdx(W).GetProp("_CIPCode") == tetra_code
    tetra.GetAtomWithIdx(W).ClearProp("_CIPCode")
    assert read_tetrahedral(tetra, W).descriptor == tetra_code
    tetra.GetAtomWithIdx(W).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    mol, partner = exocyclic(tetra)
    mol.GetAtomWithIdx(partner).SetIsotope(background)
    bond = mol.GetBondBetweenAtoms(W, partner)
    bond.SetStereoAtoms(U, 6)
    bond.SetStereo(Chem.BondStereo.STEREOCIS)
    rdCIPLabeler.AssignCIPLabels(mol)
    expected = "E" if swapped else "Z"
    assert bond.GetProp("_CIPCode") == expected
    bond.ClearProp("_CIPCode")
    result = read(mol)
    end = next(x for x in result.ends if x.atom == W)
    assert result.descriptor == expected
    assert (end.senior, end.rule, end.sphere) == (V if swapped else U, RULE, 3)
    return rdMolDescriptors.CalcMolFormula(tetra, separateIsotopes=True)


def middle_swap_graph(n, swapped):
    # Both pairings use the same IDs for the two strands at every position.
    # Only the two bonds crossing the middle cut change endpoints.
    elements = [6] * 5 + [9, 17] + [6] * (2 * (n - 1))
    edges = [(W, U), (W, V), (W, 5), (W, 6), (U, A), (U, B), (V, A), (V, B)]
    layers = [(U, V)]
    layers.extend((7 + 2 * i, 8 + 2 * i) for i in range(n - 1))
    layers.append((A, B))
    for i, pair in enumerate(layers[:-1]):
        onward = layers[i + 1]
        if swapped and i == (n + 1) // 2:
            onward = onward[::-1]
        edges.extend(zip(pair, onward, strict=True))
    mol = make_graph(elements, edges)
    mol.GetAtomWithIdx(A).SetIsotope(13)
    return mol


def rooted_ball(mol, radius):
    distances = Chem.GetDistanceMatrix(mol)
    atoms = {
        a.GetIdx(): (
            a.GetAtomicNum(),
            a.GetIsotope(),
            a.GetTotalNumHs(),
            a.GetChiralTag(),
        )
        for a in mol.GetAtoms()
        if distances[W, a.GetIdx()] <= radius
    }
    edges = {
        (
            min(u, v),
            max(u, v),
            b.GetBondType(),
            b.GetStereo(),
            tuple(b.GetStereoAtoms()),
        )
        for b in mol.GetBonds()
        for u, v in [(b.GetBeginAtomIdx(), b.GetEndAtomIdx())]
        if u in atoms and v in atoms
    }
    return atoms, edges


def middle_swap(n, swapped):
    tetra = middle_swap_graph(n, swapped)
    tetra.GetAtomWithIdx(W).SetChiralTag(CW)
    expected_tetra = "S" if swapped else "R"
    rdCIPLabeler.AssignCIPLabels(tetra)
    assert tetra.GetAtomWithIdx(W).GetProp("_CIPCode") == expected_tetra
    tetra.GetAtomWithIdx(W).ClearProp("_CIPCode")
    assert read_tetrahedral(tetra, W).descriptor == expected_tetra
    tetra.GetAtomWithIdx(W).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    mol, partner = exocyclic(tetra)
    bond = mol.GetBondBetweenAtoms(W, partner)
    bond.SetStereoAtoms(U, 6)
    bond.SetStereo(Chem.BondStereo.STEREOCIS)
    expected = "Z" if swapped else "E"
    rdCIPLabeler.AssignCIPLabels(mol)
    assert bond.GetProp("_CIPCode") == expected
    bond.ClearProp("_CIPCode")
    reading = read(mol)
    left = next(end for end in reading.ends if end.atom == W)
    assert (left.senior, left.rule, left.sphere, reading.descriptor) == (
        U if swapped else V,
        RULE,
        2,
        expected,
    )
    _, z, adj, extra = _graph(mol)
    labels, marks, edges, tops, _, height = _dag(
        z, adj, _blocks(adj), extra, W, (U, V), 10000
    )
    assert _compare(labels, marks, edges, tops, height) == (None, 0, None)
    for arm, top in zip((U, V), tops, strict=True):
        outward = [i for i in adj[arm] if i != W]
        children = tuple(edges[top][outward.index(i)] for i in (A, B))
        sign = 1 if (arm == U) == swapped else -1
        assert _compare(labels, marks, edges, children, height) == ("1a", sign, n + 2)
    for isotope in (0, 13):
        control = Chem.Mol(mol)
        for i in (A, B):
            control.GetAtomWithIdx(i).SetIsotope(isotope)
        assert read(control).descriptor is None
        control_bond = control.GetBondBetweenAtoms(W, partner)
        rdCIPLabeler.AssignCIPLabels(control)
        assert not control_bond.HasProp("_CIPCode")
    return tuple(rooted_ball(mol, r) for r in ((n + 1) // 2, (n + 3) // 2))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    direct()
    shared_probe(cage(), 3, False)
    for g in (0, 1, 2, 4):
        shared_probe(diether(g), 3 + g, True)
    for length in (1, 3, 12):
        for background in (0, 12):
            assert remote_caps(length, False, background) == remote_caps(
                length, True, background
            )
    for n in (*range(2, 13), 32):
        small_i, full_i = middle_swap(n, False)
        small_ii, full_ii = middle_swap(n, True)
        assert small_i == small_ii and full_i != full_ii
    end = repeated_paths(24)
    print("RDKit", rdBase.rdkitVersion, "shared probes and direct masses passed")
    print(
        "24 blocks per arm:",
        end.sphere,
        "spheres,",
        end.states,
        "states,",
        end.unfolded_occurrences,
        "unfolded occurrences",
    )


if __name__ == "__main__":
    main()
