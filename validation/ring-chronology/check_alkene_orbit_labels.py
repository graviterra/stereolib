"""RDKit 2025.09.6 and 2026.09.3 C=C replay on all-ring-cis dimers and necklaces.

Automorphisms are of the physical stereo graph, with no specified tetrahedral
stereochemistry. Actual atom permutations preserve every bond and each
ring-neighbour side pairing. Endpoint order is a serialization choice.
"""

from itertools import product

from check_alkene_bond_order_cube import identity, labels
from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors

SINGLE = Chem.BondType.SINGLE
DOUBLE = Chem.BondType.DOUBLE


def dimer(m):
    mol = Chem.RWMol()
    addresses = []
    axes = []
    for site in range(2):
        ring = []
        for j in range(8):
            ring.append(mol.AddAtom(Chem.Atom("C")))
            addresses.append((site, j))
        for j in range(8):
            mol.AddBond(ring[j], ring[(j+1) % 8], DOUBLE if j == 0 else SINGLE)
        axes.append((ring[0], ring[1], ring[7], ring[2]))
    last = axes[0][0]
    for j in range(m):
        atom = mol.AddAtom(Chem.Atom("C"))
        addresses.append((2, j))
        mol.AddBond(last, atom, SINGLE)
        last = atom
    mol.AddBond(last, axes[1][0], SINGLE)
    Chem.SanitizeMol(mol)
    for p, q, left, right in axes:
        b = mol.GetBondBetweenAtoms(p, q)
        b.SetStereoAtoms(left, right)
        b.SetStereo(Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    permutation = [addresses.index((1-i, j) if i != 2 else (2, m-1-j)) for i, j in addresses]
    return mol, axes, permutation


def reverse_v3000(block, axes, mask):
    lines = block.splitlines()
    selected = {(p+1, q+1) for (p, q, _, _), bit in zip(axes, mask, strict=True) if bit}
    for i in range(lines.index("M  V30 BEGIN BOND")+1, lines.index("M  V30 END BOND")):
        fields = lines[i].split()
        u, v = map(int, fields[4:6])
        if fields[3] == "2" and (u, v) in selected:
            fields[4], fields[5] = fields[5], fields[4]
            lines[i] = "M  V30 " + " ".join(fields[2:])
            selected.remove((u, v))
    assert not selected
    result = Chem.MolFromMolBlock("\n".join(lines)+"\n")
    assert result is not None
    return result


def necklace(mask):
    # Each ring closure digit 1 is local to its pendant. The backbone closes
    # on digit 2. Putting '=' on the second '1' reverses exactly that C=C.
    pieces = []
    addresses = []
    axes = []
    for i, bit in enumerate(mask):
        first, last = ("1", "=1") if bit else ("=1", "1")
        pieces.append("N" + ("2" if not i else "") + "(CCCCCCCC/C" + first + "CCCCCC\\C" + last + ")CC")
        start = len(addresses)
        addresses += [(i, j) for j in range(19)]
        axes.append((start+9, start+16, start+10, start+15))
    mol = Chem.MolFromSmiles("".join(pieces)+"2")
    assert mol is not None and mol.GetNumAtoms() == len(addresses)
    k = len(mask)
    rotation = [((i+1) % k)*19+j for i, j in addresses]
    reflection = [(-i % k)*19+j if j < 17 else ((-i-1) % k)*19+(35-j) for i, j in addresses]
    return mol, axes, rotation, reflection


def physical_bits(mol, axes):
    bits = []
    mask = []
    for p, q, left, right in axes:
        bond = mol.GetBondBetweenAtoms(p, q)
        assert bond.IsInRingSize(8) and mol.GetAtomWithIdx(p).GetTotalNumHs() == 0
        assert mol.GetAtomWithIdx(q).GetTotalNumHs() == 1
        reverse = bond.GetBeginAtomIdx() == q
        refs = tuple(bond.GetStereoAtoms())
        lref, rref = refs[::-1] if reverse else refs
        assert mol.GetBondBetweenAtoms(p, lref) and mol.GetBondBetweenAtoms(q, rref)
        tag = bond.GetStereo()
        assert tag in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ,
                       Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        trans = tag in (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        bits.append(trans ^ (left != lref) ^ (right != rref))
        mask.append(reverse)
    return bits, tuple(mask)


def verify_map(mol, axes, permutation, action, bits):
    n = mol.GetNumAtoms()
    assert sorted(permutation) == list(range(n))
    for i, j in enumerate(permutation):
        a, b = mol.GetAtomWithIdx(i), mol.GetAtomWithIdx(j)
        assert (a.GetAtomicNum(), a.GetTotalNumHs()) == (b.GetAtomicNum(), b.GetTotalNumHs())
        assert a.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED
        assert a.GetFormalCharge() == a.GetIsotope() == a.GetNumRadicalElectrons() == 0
    for edge in mol.GetBonds():
        u, v = edge.GetBeginAtomIdx(), edge.GetEndAtomIdx()
        mapped = mol.GetBondBetweenAtoms(permutation[u], permutation[v])
        assert mapped is not None and mapped.GetBondType() == edge.GetBondType()
    for i, j in enumerate(action):
        assert tuple(permutation[u] for u in axes[i]) == axes[j]
        assert bits[i] == bits[j]


def orbit(word):
    return {w[i:] + w[:i] for w in (word, word[::-1]) for i in range(len(word))}


def canonical_exchange(m, reference):
    text, inchi = reference
    mol = Chem.MolFromSmiles(text)
    assert mol is not None and identity(mol) == (text, inchi)
    axes = []
    for bond in mol.GetBonds():
        if bond.GetBondType() == DOUBLE:
            p, q = sorted((bond.GetBeginAtom(), bond.GetEndAtom()), key=lambda a: a.GetTotalNumHs())
            pi, qi = p.GetIdx(), q.GetIdx()
            left, = [a.GetIdx() for a in p.GetNeighbors() if a.IsInRing() and a.GetIdx() != qi]
            right, = [a.GetIdx() for a in q.GetNeighbors() if a.GetIdx() != pi]
            axes.append((pi, qi, left, right))
    bits, _ = physical_bits(mol, axes)
    assert len(bits) == 2 and not any(bits)
    exchange, = [p for p in mol.GetSubstructMatches(mol, uniquify=False, useChirality=True)
                 if p[axes[0][0]] == axes[1][0]]
    verify_map(mol, axes, exchange, [1, 0], bits)
    word = labels(mol, axes)
    assert word == ("EE" if m == 6 else "EZ")
    print(f"Canonical reread m={m}: {text}, {rdMolDescriptors.CalcMolFormula(mol)}, "
          f"{Chem.MolToInchiKey(mol)}, C=C labels in parsed bond order {word}; exchange verified.")


def check_dimers():
    sensitive = []
    for m in range(10):
        original, axes, exchange = dimer(m)
        block = Chem.MolToV3KMolBlock(original)
        reference = identity(original)
        readings = []
        for mask in product((0, 1), repeat=2):
            mol = reverse_v3000(block, axes, mask)
            assert identity(mol) == reference
            bits, stored = physical_bits(mol, axes)
            assert not any(bits) and stored == mask
            verify_map(mol, axes, exchange, [1, 0], bits)
            readings.append(labels(mol, axes))
        if any(w[0] != w[1] for w in readings):
            sensitive.append(m)
        assert readings == (["EE"]*4 if m < 7 else ["ZZ", "ZE", "EZ", "EE"])
        if m == 7:
            print("m=7 exchange (zero-based atom images): " + " ".join(map(str, exchange)))
        if m in (6, 7):
            canonical_exchange(m, reference)
        print(f"dimer m={m}, masks 00,01,10,11: {' '.join(readings)}")
    assert sensitive == [7, 8, 9], sensitive


def check_necklaces():
    for k, wanted in zip(range(3, 9), (4, 6, 8, 13, 18, 30), strict=True):
        reference = None
        words = set()
        for mask in product((0, 1), repeat=k):
            mol, axes, rot, refl = necklace(mask)
            ids = identity(mol)
            assert ids[0] and ids[1]
            if reference is None:
                reference = ids
                # Every automorphism preserves element type and graph distances.
                # Each p has a unique nearest N. The pairs of N at distance 3
                # form the indexed backbone cycle, so no site permutation outside
                # its dihedral group is possible.
                ns = [a.GetIdx() for a in mol.GetAtoms() if a.GetSymbol() == "N"]
                assert len(ns) == k
                distances = Chem.GetDistanceMatrix(mol)
                for i, (p, _, _, _) in enumerate(axes):
                    assert [j for j, v in enumerate(ns) if distances[p, v] == 9] == [i]
                    assert min(distances[p, v] for v in ns) == 9
                    assert {j for j, v in enumerate(ns) if distances[ns[i], v] == 3} == {
                        (i-1) % k, (i+1) % k}
            assert ids == reference
            bits, stored = physical_bits(mol, axes)
            assert not any(bits) and stored == mask
            verify_map(mol, axes, rot, [(i+1) % k for i in range(k)], bits)
            verify_map(mol, axes, refl, [-i % k for i in range(k)], bits)
            word = labels(mol, axes)
            assert word == "".join("E" if b else "Z" for b in mask)
            words.add(word)
        bracelets = {min(orbit(word)) for word in words}
        assert len(words) == 2**k and len(bracelets) == wanted
        print(f"necklace k={k}: {len(words)} indexed label words, {len(bracelets)} bracelets, "
              "one all-ring-cis structural identity; both physical-stereo automorphisms checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    if rdBase.rdkitVersion not in ("2025.09.6", "2026.09.3"):
        raise SystemExit(f"This regression covers RDKit 2025.09.6 and 2026.09.3, found {rdBase.rdkitVersion}")
    print(f"RDKit {rdBase.rdkitVersion}")
    check_dimers()
    check_necklaces()
