"""Read RDKit E/Z assignments on one endocyclic 4k-carbon ring with matched pendants.

Physical 0 means the two ring neighbours are cis. Mask 0 writes the substituted
carbon p first; mask 1 writes its CH partner q first and reverses the reference
atom list. Pendant stereochemistry is unspecified unless stated explicitly.
"""
import argparse
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def arms(k, base="CCC"):
    full, modified = "CCC=C", base
    for _ in range(1, k):
        full, modified = f"CCC=C({full}){full}", f"CCC=C({modified}){full}"
    return modified


def skeleton(k, mask, base="CCC"):
    n = 4*k
    m = Chem.RWMol()
    for _ in range(n):
        m.AddAtom(Chem.Atom(6))
    for i in range(n):
        j = (i+1) % n
        if i % 4:
            m.AddBond(i, j, Chem.BondType.SINGLE)
        else:
            a, b = (j, i) if mask[i//4] else (i, j)
            m.AddBond(a, b, Chem.BondType.DOUBLE)
    frag = Chem.MolFromSmiles(arms(k, base))
    for i in range(0, n, 4):
        attachment = m.GetNumAtoms()
        m.InsertMol(frag)
        m.AddBond(i, attachment, Chem.BondType.SINGLE)
    Chem.SanitizeMol(m)
    assert len(Chem.GetMolFrags(m)) == 1 and m.GetNumBonds() == m.GetNumAtoms()
    assert len(m.GetRingInfo().AtomRings()) == 1 and set(m.GetRingInfo().AtomRings()[0]) == set(range(n))
    assert all(a.GetAtomicNum() == 6 for a in m.GetAtoms())
    return m.GetMol()


def configure(template, k, word, mask):
    mol = Chem.Mol(template)
    for j, (t, bit) in enumerate(zip(word, mask, strict=True)):
        p, q = 4*j, 4*j+1
        b = mol.GetBondBetweenAtoms(p, q)
        assert (b.GetBeginAtomIdx(), b.GetEndAtomIdx()) == ((q, p) if bit else (p, q))
        refs = ((p-1) % (4*k), q+1)
        b.SetStereoAtoms(*(refs[::-1] if bit else refs))
        b.SetStereo(Chem.BondStereo.STEREOTRANS if t else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def read(mol, k):
    rdCIPLabeler.AssignCIPLabels(mol)
    return "".join(mol.GetBondBetweenAtoms(4*j, 4*j+1).GetProp("_CIPCode") for j in range(k))


def compare_prefixes(mol, k):
    # Atomic-number layers rooted at each candidate arm. Unroll each path
    # separately. A second visit becomes a terminal carbon copy; a double
    # bond contributes another terminal copy at each end, including its back edge.
    def children(node):
        kind, path = node
        if kind != "real":
            return []
        atom = mol.GetAtomWithIdx(path[-1])
        out = [("H", ())]*atom.GetTotalNumHs()
        for b in atom.GetBonds():
            j = b.GetOtherAtomIdx(path[-1])
            if j != path[-2]:
                out.append(("copy", (*path, j)) if j in path else ("real", (*path, j)))
            if b.GetBondType() == Chem.BondType.DOUBLE:
                out.append(("copy", ()))
        return out

    def tree(node, remaining, target=None):
        kind, path = node
        atoms = children(node) if remaining else []
        if remaining and path == target:
            atoms = [("H", ())]*3
        return (1 if kind == "H" else 6, tuple(sorted(tree(c, remaining-1, target) for c in atoms)))

    n = 4*k
    for prefix in ((0,), (1, 0)):
        r = ("real", (*prefix, n-1))
        p = ("real", (*prefix, n))
        # The first atom of either arm lies at sphere 1. Identical truncated
        # rooted nuclear-charge trees imply equality at all earlier spheres.
        assert tree(r, n-2) == tree(p, n-2)
        target = (*prefix, *range(n-1, 0, -1))
        # Only q at the end of the backwards walk differs. Substituting the
        # three H terminal children of the pendant reproduces its whole tree.
        assert tree(r, n-1) != tree(p, n-1)
        assert tree(r, n-1, target) == tree(p, n-1)
        node = r
        for site in range(n-2, 0, -1):
            node, = [c for c in children(node) if c[1] and c[1][-1] == site]
        block = sorted((1 if c[0] == "H" else 6 for c in children(node)), reverse=True)
        assert block == ([6, 6, 1] if prefix == (0,) else [])
    print(f"k={k}: charge trees agree through sphere {n-1}; first split at {n}, "
          "fresh [6,6,1] and entered [] against pendant [1,1,1].")


def pendant_stereo(template, k):
    mol = Chem.Mol(template)
    sites = [s.centeredOn for s in Chem.FindPotentialStereo(mol)
             if s.type == Chem.StereoType.Bond_Double and not mol.GetBondWithIdx(s.centeredOn).IsInRing()]
    assert len(sites) == k*(k-1)
    for idx in sites:
        b = mol.GetBondWithIdx(idx)
        a, c = b.GetBeginAtom(), b.GetEndAtom()
        left = min(n.GetIdx() for n in a.GetNeighbors() if n.GetIdx() != c.GetIdx())
        right = min(n.GetIdx() for n in c.GetNeighbors() if n.GetIdx() != a.GetIdx())
        b.SetStereoAtoms(left, right)
        b.SetStereo(Chem.BondStereo.STEREOCIS)
    return mol


def check_rotation(mol, k):
    """Check a physical stereo-graph rotation on an order-heterogeneous all-cis file model."""
    n = 4*k
    tail = mol.GetNumAtoms()-n
    def rotated(i):
        return (i+4) % n if i < n else n+(i-n+tail//k) % tail
    for bond in mol.GetBonds():
        p, q = rotated(bond.GetBeginAtomIdx()), rotated(bond.GetEndAtomIdx())
        other = mol.GetBondBetweenAtoms(p, q)
        assert other is not None and other.GetBondType() == bond.GetBondType()
        assert other.GetStereo() == bond.GetStereo()
        refs = tuple(rotated(i) for i in bond.GetStereoAtoms())
        assert tuple(other.GetStereoAtoms()) == (refs if other.GetBeginAtomIdx() == p else refs[::-1])


def checks(k, export):
    zero = (0,)*k
    masks = list(product((0, 1), repeat=k))
    words = masks if k <= 4 else [zero, (1,)*k, tuple(j%2 for j in range(k))]
    template = skeleton(k, zero)
    assert template.GetNumAtoms() == k*(4*2**k-1)
    compare_prefixes(template, k)
    ids = {}
    for mask in masks:
        template = skeleton(k, mask)
        for specified in (False, True):
            t = pendant_stereo(template, k) if specified else template
            for word in words:
                mol = configure(t, k, word, mask)
                got = read(mol, k)
                want = "".join("E" if bit ^ rev else "Z" for bit, rev in zip(word, mask, strict=True))
                assert got == want, (k, word, mask, specified, got)
                off_ring = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE and not b.IsInRing()]
                assert sum(b.HasProp("_CIPCode") for b in off_ring) == (k*(k-1) if specified else 0)
                if k <= 4 or word == zero:
                    smi = Chem.MolToSmiles(mol)
                    assert smi == ids.setdefault((specified, word), smi)
                if word == zero and mask == tuple(i%2 for i in range(k)):
                    check_rotation(mol, k)
                if k == 2 and mask == (0, 1) and word == zero and not specified:
                    text = Chem.MolToV3KMolBlock(mol) + "$$$$\n"
                    if export:
                        export.write_text(text)
                        text = export.read_text()
                    again = Chem.MolFromMolBlock(text.split("$$$$")[0])
                    assert again is not None and read(again, k) == "ZE"
                    assert Chem.MolToSmiles(again) == smi
                    for i in (0, 1):
                        b = again.GetBondBetweenAtoms(4*i, 4*i+1)
                        assert b.GetBeginAtomIdx() == 4*i+i
                        refs = ((4*i-1)%8, 4*i+2)
                        assert tuple(b.GetStereoAtoms()) == (refs[::-1] if i else refs)
                        assert b.GetStereo() in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
                    print(f"Mixed-direction V3000, two ring-cis sites: {Chem.MolToInchiKey(again)}, ZE.")
    assert ids[False, zero] != ids[True, zero]
    print(f"k={k}: {template.GetNumAtoms()} carbons, one cycle, {len(words)} physical ring words "
          f"× {len(masks)} order masks × 2 pendant specifications; endocyclic XOR verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, help="write mixed-label two-site cis/cis V3000 SD file")
    args = parser.parse_args()
    print(f"RDKit {rdBase.rdkitVersion}")
    for k in range(2, 6):
        checks(k, args.witness)
    for base, expected in (("CC", "ZZ"), ("CC(C)C", "EE")):
        for mask in product((0, 1), repeat=2):
            m = configure(skeleton(2, mask, base), 2, (0, 0), mask)
            assert read(m, 2) == expected
        print(f"Saturated M1 control {base}, k=2 cis/cis: {expected} at all four masks.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    main()
