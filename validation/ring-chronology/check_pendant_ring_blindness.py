"""Check ring-only blindness and pendant sensitivity on independently CIP-labelled graphs."""

from itertools import combinations, product

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def constitution(hands, spacer):
    """Build a ring with ordered O-(CH2)_L-CH(F)Cl branches and known ring parity."""
    n = len(hands)
    m = Chem.RWMol()
    for _ in hands:
        m.AddAtom(Chem.Atom(6))
    for i in range(n):
        m.AddBond(i, (i + 1) % n, Chem.BondType.SINGLE)

    def append(parent, z):
        j = m.AddAtom(Chem.Atom(z))
        m.AddBond(parent, j, Chem.BondType.SINGLE)
        return j

    terminals = []
    for i, bit in enumerate(hands):
        o = append(i, 8)
        focus = m.GetAtomWithIdx(i)
        neighbors = [a.GetIdx() for a in focus.GetNeighbors()]
        order = [neighbors.index(j) for j in ((i - 1) % n, (i + 1) % n, o)]
        odd = sum(a > b for a, b in combinations(order, 2)) % 2
        focus.SetChiralTag(CW if (bit == "1") != odd else CCW)
        if spacer is not None:
            p = o
            for _ in range(spacer):
                p = append(p, 6)
            j = append(p, 6)
            append(j, 9)
            append(j, 17)
            terminals.append(j)
    graph = m.GetMol()
    Chem.SanitizeMol(graph)
    return graph, terminals


def assigned(base, terminals, bits):
    m = Chem.Mol(base)
    for j, bit in zip(terminals, bits, strict=True):
        m.GetAtomWithIdx(j).SetChiralTag(CW if bit else CCW)
    for a in m.GetAtoms():
        a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return m


def read(m, sites):
    return "".join(
        m.GetAtomWithIdx(i).GetPropsAsDict().get("_CIPCode", ".") for i in sites
    )


def eight_site_family():
    base, sites = constitution("00001001", 5)
    patterns = set()
    smiles = set()
    achiral = 0
    for bits in product((False, True), repeat=8):
        m = assigned(base, sites, bits)
        assert read(m, range(8)) == "RRSSRRSS"
        pattern = read(m, sites)
        assert set(pattern) <= {"R", "S"}
        patterns.add(pattern)
        key = Chem.MolToSmiles(m, isomericSmiles=True)
        smiles.add(key)
        mirror = Chem.Mol(m)
        for i in (*range(8), *sites):
            mirror.GetAtomWithIdx(i).InvertChirality()
        achiral += key == Chem.MolToSmiles(mirror, isomericSmiles=True)
    assert len(patterns) == len(smiles) == 256 and achiral == 16
    print(
        "C8: 256 ring-identical arrays, 256 molecular keys, 16 achiral and 120 mirror pairs."
    )


def sensitivity(hands):
    n = len(hands)
    plain, _ = constitution(hands, None)
    reference = read(assigned(plain, [], []), range(n))
    base, sites = constitution(hands, n)
    for i, letter in enumerate(reference):
        outputs = set()
        for x, y in product((False, True), repeat=2):
            bits = [False] * n
            bits[(i - 1) % n], bits[(i + 1) % n] = x, y
            outputs.add(read(assigned(base, sites, bits), [i]))
        if letter in "RS":
            assert outputs == {letter}, (hands, i, letter, outputs)
        else:
            assert {"R", "S"} <= outputs, (hands, i, letter, outputs)
    return reference


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    eight_site_family()
    for n, second in (
        (5, "01000"),
        (6, "010000"),
        (8, "00001001"),
        (16, "0100000111111100"),
    ):
        assert sensitivity("0" * n) == "s" * n
        result = sensitivity(second)
        if n == 16:
            assert result == "SSRRSSRSSSSRRRSR"
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "verified fixed and sensitive sites on eight cores.",
    )
