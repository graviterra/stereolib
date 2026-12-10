#!/usr/bin/env python3
"""Check rooted strict-occurrence certificates using independent expanded molecular graphs."""

import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_halocycloalkane_priority import molecule
from rooted_occurrence_certificate import (
    CCW,
    CW,
    compile_certificate,
    compile_cover,
    encode,
    encode_cover,
)


def labels(m, atoms):
    for a in m.GetAtoms():
        a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return tuple(
        m.GetAtomWithIdx(i).GetProp("_CIPCode")
        if m.GetAtomWithIdx(i).HasProp("_CIPCode")
        else None
        for i in atoms
    )


def explicit_tree(m, root):
    """Build each simple walk separately; record its exact physical neighbour permutation."""
    source = Chem.AddHs(m)
    tree = Chem.RWMol()
    walks = {}
    pending = []

    def visit(v, ancestors, parent_node):
        duplicate = v in ancestors
        path = ancestors + (v,)
        j = tree.AddAtom(Chem.Atom(source.GetAtomWithIdx(v).GetAtomicNum()))
        if parent_node is not None:
            tree.AddBond(parent_node, j, Chem.BondType.SINGLE)
        if duplicate:
            for _ in range(3):
                tree.AddBond(j, tree.AddAtom(Chem.Atom(0)), Chem.BondType.SINGLE)
            return j
        walks[path] = j
        ordered = []
        atom = source.GetAtomWithIdx(v)
        for neighbour in atom.GetNeighbors():
            u = neighbour.GetIdx()
            ordered.append(
                parent_node if ancestors and u == ancestors[-1] else visit(u, path, j)
            )
        if atom.GetChiralTag() in (CW, CCW):
            pending.append((v, j, ordered))
        return j

    visit(root, (), None)
    for v, j, neighbours in pending:
        at = tree.GetAtomWithIdx(j)
        perm = [neighbours.index(n.GetIdx()) for n in at.GetNeighbors()]
        odd = sum(a > b for a, b in combinations(perm, 2)) % 2
        at.SetChiralTag(
            CW if (source.GetAtomWithIdx(v).GetChiralTag() == CW) != odd else CCW
        )
    result = tree.GetMol()
    Chem.SanitizeMol(result)
    return result, walks


def check(m, root):
    cert, actual = encode(m, root)
    assert cert == compile_certificate(m, root)
    expanded = Chem.AddHs(m)
    frame = {
        a.GetIdx(): a.GetChiralTag() == CW
        for a in expanded.GetAtoms()
        if a.GetChiralTag() in (CW, CCW)
    }
    assert cert.decode(actual) == frame
    tree, paths = explicit_tree(m, root)
    physical = labels(m, [root])[0]
    if root in cert.centers:
        assert physical == actual[cert.centers.index(root)]
    assert labels(tree, [paths[w.walk] for w in cert.witnesses]) == tuple(actual)
    for w in cert.witnesses:
        assert (
            w.walk[0] == root
            and w.walk[-1] == w.atom
            and len(set(w.walk)) == len(w.walk)
        )
        assert len(w.frame) == len(set(w.decreasing_priority)) == 4 and set(
            w.frame
        ) == set(w.decreasing_priority)
        assert w.frame == tuple(
            a.GetIdx() for a in expanded.GetAtomWithIdx(w.atom).GetNeighbors()
        )
    # Invert a tag on the actual graph. Only its own witness may change.
    for k, i in enumerate(cert.centers):
        flipped = Chem.Mol(m)
        flipped.GetAtomWithIdx(i).InvertChirality()
        new, letters = encode(flipped, root)
        assert new == cert
        assert (
            letters[:k] == actual[:k]
            and letters[k + 1 :] == actual[k + 1 :]
            and letters[k] != actual[k]
        )
    # Exhaustive local bijection and independence in this fixed indexed frame.
    for bits in product((False, True), repeat=len(frame)):
        h = dict(zip(cert.centers, bits, strict=True))
        assert cert.decode(cert.encode_hands(h)) == h
    return len(frame)


def rejects(thunk):
    try:
        thunk()
    except ValueError:
        return
    raise AssertionError("Out-of-domain input was accepted")


def two_roots():
    statuses = set()
    count = 0
    for n in (5, 8):
        outputs = set()
        for h in product((False, True), repeat=n):
            m = molecule([17] * n, h)
            cert, raw = encode_cover(m, 0)
            assert cert.roots == (0, 1)
            assert [w.atom for w in cert.witnesses if w.walk[0] != 0] == [0]
            assert cert.decode(raw) == {
                i: m.GetAtomWithIdx(i).GetChiralTag() == CW for i in range(n)
            }
            outputs.add(raw)
            statuses.add(labels(m, [0])[0])
            count += 1
        assert len(outputs) == 2**n
    assert statuses == {"S", "R", "s", "r", None}
    ring = Chem.MolFromSmiles(
        "[C@H]1([C@H](O)F)[C@H]([C@H](O)F)[C@H]1[C@H](O)F", sanitize=False
    )
    Chem.SanitizeMol(ring)
    cert = compile_cover(ring)
    assert len(cert.centers) == 6 and len(cert.roots) == 2
    seen = set()
    for bits in product((False, True), repeat=6):
        m = Chem.Mol(ring)
        for i, b in zip(cert.centers, bits, strict=True):
            m.GetAtomWithIdx(i).SetChiralTag(CW if b else CCW)
        new, raw = encode_cover(m)
        assert new == cert and cert.decode(raw) == dict(
            zip(cert.centers, bits, strict=True)
        )
        seen.add(raw)
        for root in cert.roots:
            tree, paths = explicit_tree(m, root)
            selected = [
                (k, w.walk) for k, w in enumerate(cert.witnesses) if w.walk[0] == root
            ]
            assert labels(tree, [paths[p] for _, p in selected]) == tuple(
                raw[k] for k, _ in selected
            )
        count += 1
    assert len(seen) == 64
    sparse = Chem.MolFromSmiles("C[C@H](O)[C@H]1CC[C@@H](F)C1")
    single = compile_cover(sparse)
    assert len(single.roots) == 1 and single.root not in single.centers
    return count


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    rng = Random(19257)
    trials = 0
    witnesses = 0
    # Two independent tagged side chains, a menthol skeleton, a carbohydrate,
    # and an acyclic two-centre molecule exercise different rooted environments.
    for smiles, root in (
        ("C[C@H](O)[C@H]1CC[C@@H](F)C1", 3),
        ("O[C@H](F)[C@@H]1C[C@H]([C@@H](O)F)CC1", 3),
        ("CC(C)[C@@H]1CC[C@@H](C)C[C@H]1O", 3),
        ("C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O", 1),
        ("C[C@H](O)[C@H](F)Cl", 0),
        ("C1CC1", 0),
    ):
        m = Chem.MolFromSmiles(smiles)
        order = list(range(m.GetNumAtoms()))
        for _ in range(4):
            renamed = Chem.RenumberAtoms(m, order)
            witnesses += check(renamed, order.index(root))
            trials += 1
            rng.shuffle(order)
    # A chemically tied tagged root must not get a made-up strict order.
    raw = Chem.MolFromSmiles("F[C@H]1CC1", sanitize=False)
    Chem.SanitizeMol(raw)
    rejects(lambda: compile_certificate(raw, 1))
    for smi, r in (
        ("CC1CC1", 0),
        ("C1CCC2CCCCC2C1", 0),
        ("O1CC1", 0),
        ("CC.O", 0),
        ("[13CH3]C", 0),
        ("C=C", 0),
        ("[CH3]", 0),
        ("CN", 0),
    ):
        rejects(lambda smi=smi, r=r: compile_certificate(Chem.MolFromSmiles(smi), r))
    cert, _ = encode(Chem.MolFromSmiles("F[C@](Cl)(Br)I"), 1)
    rejects(lambda: cert.decode("?"))
    rejects(lambda: cert.decode(""))
    rejects(lambda: cert.encode_hands({1: 1}))
    fallback = two_roots()
    print(
        f"{fallback} two-root hand assignments, {trials} rooted graph presentations, {witnesses} independent RDKit occurrence letters and all single-tag locality checks passed."
    )


if __name__ == "__main__":
    main()
