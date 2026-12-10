"""Compare the exact multiset of all rooted, stereo-decorated heavy-atom balls."""

from collections import Counter

from check_core_copy_diagonal import CCW, CW, ST, molecule, read
from rdkit import Chem
from rdkit.Chem import rdMolDescriptors


def ball_multiset(mol, radius):
    """Canonical rooted-tree tuples, with bond order and oriented incidence slots."""
    distances = Chem.GetDistanceMatrix(mol)
    atoms = list(mol.GetAtoms())
    labels = []
    slots = {}
    for atom in atoms:
        i = atom.GetIdx()
        tag = atom.GetChiralTag()
        parity = 0
        if tag in (CCW, CW):
            # Normalize RDKit's incident-bond order to [inward ring C, outward
            # C, O, H]. The single implicit H is last in both frames.
            assert atom.GetDegree() == 3 and atom.GetTotalNumHs() == 1
            roles = []
            for bond in atom.GetBonds():
                neighbor = bond.GetOtherAtom(atom)
                if neighbor.GetAtomicNum() == 8:
                    role = 3
                else:
                    assert neighbor.GetAtomicNum() == 6
                    role = 1 if bond.IsInRing() else 2
                slots[i, neighbor.GetIdx()] = role
                roles.append(role)
            assert sorted(roles) == [1, 2, 3]
            inversions = sum(
                u > v for pos, u in enumerate(roles) for v in roles[pos + 1 :]
            )
            parity = 1 if (tag == CW) ^ bool(inversions % 2) else -1
        labels.append(
            (atom.GetAtomicNum(), atom.GetTotalNumHs(), atom.IsInRing(), parity)
        )

    (axis,) = (b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
    stereo = axis.GetStereo()
    assert stereo in (ST.STEREOCIS, ST.STEREOZ, ST.STEREOTRANS, ST.STEREOE)
    endpoints = (axis.GetBeginAtom(), axis.GetEndAtom())
    carriers = tuple(axis.GetStereoAtoms())
    (halogen_end,) = (
        k
        for k, i in enumerate(carriers)
        if mol.GetAtomWithIdx(i).GetAtomicNum() in (9, 17)
    )
    halogen_is_cl = mol.GetAtomWithIdx(carriers[halogen_end]).GetAtomicNum() == 17
    for k, endpoint in enumerate(endpoints):
        i = endpoint.GetIdx()
        # Cis/Z means both selected carriers occupy the same physical side.
        carrier_on_cl_side = halogen_is_cl
        if k != halogen_end and stereo in (ST.STEREOTRANS, ST.STEREOE):
            carrier_on_cl_side = not carrier_on_cl_side
        for neighbor in endpoint.GetNeighbors():
            j = neighbor.GetIdx()
            if j != axis.GetOtherAtomIdx(i):
                slots[i, j] = 1 if (j == carriers[k]) == carrier_on_cl_side else 2

    adjacency = [
        [
            (b.GetOtherAtomIdx(i), (int(b.GetBondType()), b.IsInRing()))
            for b in atom.GetBonds()
        ]
        for i, atom in enumerate(atoms)
    ]

    def encode(i, parent, vertices):
        children = [
            (order, slots.get((i, j), 0), slots.get((j, i), 0), encode(j, i, vertices))
            for j, order in adjacency[i]
            if j != parent and j in vertices
        ]
        return labels[i], tuple(sorted(children))

    result = Counter()
    for root, row in enumerate(distances):
        vertices = {i for i, d in enumerate(row) if d <= radius}
        # Balls are connected. Verify the induced subgraph is a tree before
        # encoding it, so a ring-closing edge cannot silently disappear.
        assert sum(j in vertices for i in vertices for j, _ in adjacency[i]) == (
            2 * (len(vertices) - 1)
        )

        result[encode(root, None, vertices)] += 1
    return result


def check(radius):
    p, t = 2 * radius + 3, 2 * radius + 2
    decks = []
    molecules = []
    constitutions = set()
    formulas = set()
    for shift in (-1, 0, 1):
        mol, ends, rays = molecule(p, p + 2 * shift, 1, tail=t - shift)
        molecules.append(mol)
        decks.append(ball_multiset(mol, radius))
        constitutions.add(Chem.MolToSmiles(mol, isomericSmiles=False))
        formulas.add(rdMolDescriptors.CalcMolFormula(mol))
        axis = mol.GetBondBetweenAtoms(*ends)
        chlorine = axis.GetStereoAtoms()[0]
        assert mol.GetAtomWithIdx(chlorine).GetAtomicNum() == 17
        for mode in ("full", "suppressed"):
            cis = shift > 0 or (shift == 0 and mode == "full")
            reading = read(mol, bond_index=axis.GetIdx(), core_copies=mode)
            partner, ring = (next(e for e in reading.ends if e.atom == i) for i in ends)
            assert (partner.senior, partner.rule, partner.sphere) == (chlorine, "1a", 1)
            assert (ring.senior, ring.rule, ring.sphere) == (
                rays[0 if cis else 1],
                "5",
                p + 1,
            )
            assert reading.descriptor == ("seqCis" if cis else "seqTrans")
    assert len(formulas) == 1 and len(constitutions) == 3
    assert decks[0] == decks[1] == decks[2]
    flipped, ends, rays = molecule(p, p - 2, 1, tail=t + 1, cis=False)
    assert Chem.MolToSmiles(flipped, isomericSmiles=False) == Chem.MolToSmiles(
        molecules[0], isomericSmiles=False
    )
    assert ball_multiset(flipped, radius) == decks[0]
    axis = flipped.GetBondBetweenAtoms(*ends)
    for mode in ("full", "suppressed"):
        result = read(flipped, bond_index=axis.GetIdx(), core_copies=mode)
        assert result.descriptor == "seqCis"
        ring = next(e for e in result.ends if e.atom == ends[1])
        assert (ring.senior, ring.rule, ring.sphere) == (rays[1], "5", p + 1)

    # Lower-radius equality follows by truncating each rooted ball. Scan
    # successively beyond the requested radius until each pair separates.
    pairs = ((0, 1), (0, 2), (1, 2))
    first = {}
    flip_depth = None
    for depth in range(radius + 1, p + 1):
        larger = [ball_multiset(m, depth) for m in molecules]
        for i, j in pairs:
            if larger[i] != larger[j]:
                first.setdefault((i, j), depth)
        if flip_depth is None and ball_multiset(flipped, depth) != larger[0]:
            flip_depth = depth
        if len(first) == 3 and flip_depth is not None:
            break
    # Check the radius where all three connectivities and the physical
    # geometry control have already become distinguishable. Reparse both
    # RDKit's assigned E/Z form and its raw directional carrier frame.
    for mol in [*molecules, flipped]:
        marked = Chem.Mol(mol)
        Chem.SetDoubleBondNeighborDirections(marked)
        smiles = Chem.MolToSmiles(marked)
        canonical = Chem.MolFromSmiles(smiles)
        directional = Chem.MolFromSmiles(smiles, sanitize=False)
        Chem.SanitizeMol(directional)
        Chem.SetBondStereoFromDirections(directional)
        expected = ball_multiset(mol, depth)
        assert ball_multiset(canonical, depth) == expected
        assert ball_multiset(directional, depth) == expected

    lengths = [(p + 2 * shift + 1, t - shift) for shift in (-1, 0, 1)]
    for i, j in pairs:
        shortest = min(*lengths[i], *lengths[j])
        assert first[i, j] == (shortest + 1) // 2
    assert flip_depth == radius + 2
    print(
        radius,
        p,
        t,
        formulas.pop(),
        sum(decks[0].values()),
        len(decks[0]),
        *(first[pair] for pair in pairs),
        flip_depth,
        sep="\t",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(
        "radius",
        "p",
        "t",
        "formula",
        "heavy-roots",
        "ball-types",
        "short/middle",
        "short/long",
        "middle/long",
        "geometry-flip",
        sep="\t",
    )
    for r in (1, 2, 3, 4, 6):
        check(r)
