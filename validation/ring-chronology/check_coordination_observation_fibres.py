"""Count partially observed ideal coordination geometries and replay their SMILES.

Local observations fix individual ligand-pair angles. The molecular inputs are
formal square-planar Pt(II), trigonal-bipyramidal P(V) and octahedral Pt(IV)
complexes with distinguishable ligands. Proper rotational equivalence, pair
angles and reflection are computed independently from ideal coordination sites.
The SMILES replay exercises the OpenSMILES @SP1, @TB1 and @OH1 conventions.
"""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
from math import factorial
from operator import or_

from rdkit import Chem, rdBase

# The order in each tuple is the OpenSMILES permutation-1 ligand order.
# For TB the drawn equatorial y-coordinate has an implicit factor sqrt(3).
SITES = {
    "SP": ((1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)),
    "TB": ((0, 0, 1), (2, 0, 0), (-1, 1, 0), (-1, -1, 0), (0, 0, -1)),
    "OH": ((0, 0, 1), (1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0), (0, 0, -1)),
}
LIGANDS = {
    "SP": ("[Cl-]", "[F-]", "[NH3]", "[OH2]"),
    "TB": ("C", "F", "Cl", "Br", "I"),
    "OH": ("[F-]", "[Cl-]", "[Br-]", "[I-]", "[NH3]", "[OH2]"),
}
PROFILE_HISTOGRAMS = {
    "SP": {1: 3, 2: 3, 3: 1},
    "TB": {1: 10, 2: 45, 3: 40, 4: 15, 6: 10, 10: 1},
    "OH": {1: 15, 2: 105, 3: 375, 4: 735, 5: 837, 6: 610, 7: 270,
           8: 195, 9: 60, 10: 45, 12: 15, 15: 1},
}


def pair_angle(kind, a, b):
    if all(x == -y for x, y in zip(a, b, strict=True)):
        return 180
    return 120 if kind == "TB" and a[2] == b[2] == 0 else 90


def determinant(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1]) + a[1] * (b[2]*c[0] - b[0]*c[2])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def rotation_group(kind):
    sites = SITES[kind]
    pairs = list(combinations(range(len(sites)), 2))
    group = []
    for p in permutations(range(len(sites))):
        if any(pair_angle(kind, sites[i], sites[j]) != pair_angle(kind, sites[p[i]], sites[p[j]])
               for i, j in pairs):
            continue
        # Each symmetry of a planar square extends to a proper 3D rotation.
        if kind != "SP" and determinant(*(sites[i] for i in p[:3])) != determinant(*sites[:3]):
            continue
        group.append(p)
    assert len(group) == {"SP": 8, "TB": 6, "OH": 24}[kind]
    return group


def smiles(kind, order, descriptor=1):
    ligands = [LIGANDS[kind][i] for i in order]
    if kind == "TB":
        center = f"[P@TB{descriptor}]"
        return ligands[0] + center + "".join(f"({s})" for s in ligands[1:-1]) + ligands[-1]
    charge = 2 if kind == "SP" else 4
    center = f"[Pt@{kind}{descriptor}+{charge}]"
    return (ligands[0] + "->" + center + "".join(f"(<-{s})" for s in ligands[1:-1])
            + "<-" + ligands[-1])


def canonical(text, kind):
    mol = Chem.MolFromSmiles(text)
    assert mol is not None
    center, = [a for a in mol.GetAtoms() if a.GetDegree() > 1]
    assert center.GetDegree() == len(SITES[kind])
    tag = {"SP": Chem.ChiralType.CHI_SQUAREPLANAR, "TB": Chem.ChiralType.CHI_TRIGONALBIPYRAMIDAL,
           "OH": Chem.ChiralType.CHI_OCTAHEDRAL}[kind]
    assert center.GetChiralTag() == tag
    assert len({a.GetAtomicNum() for a in center.GetNeighbors()}) == center.GetDegree()
    assert all(not a.GetNumRadicalElectrons() for a in mol.GetAtoms())
    return Chem.MolToSmiles(mol, isomericSmiles=True)


def molecular_rows(kind):
    sites = SITES[kind]
    n = len(sites)
    group = rotation_group(kind)
    proper_orbits = {}
    rows = {}
    for order in permutations(range(n)):
        orbit = min(tuple(order[i] for i in p) for p in group)
        code = canonical(smiles(kind, order), kind)
        assert proper_orbits.setdefault(orbit, code) == code
        row = tuple(pair_angle(kind, sites[order.index(i)], sites[order.index(j)])
                    for i, j in combinations(range(n), 2))
        assert rows.setdefault(code, row) == row
    assert len(rows) == len(proper_orbits) == factorial(n) // len(group)
    assert {canonical(smiles(kind, range(n), i), kind) for i in range(1, len(rows)+1)} == set(rows)
    assert all(canonical(code, kind) == code for code in rows)
    return list(rows.values())


def matching_supports(rows):
    # A positive trans constraint can also be imposed by forbidding all
    # alternative partners at one endpoint. Thus a support contains all
    # perfect matchings of an allowed graph. Drop edges used by no matching.
    matchings = {sum(1 << i for i, angle in enumerate(row) if angle == 180) for row in rows}
    unions = {0}
    for matching in matchings:
        unions |= {allowed | matching for allowed in unions}
    def surviving(allowed):
        return sum((m & allowed) == m for m in matchings)

    if len(matchings) == 15:
        triples = Counter(surviving(reduce(or_, three)) for three in combinations(matchings, 3))
        assert triples == {3: 375, 4: 60, 6: 20}
        # Three cyclic matchings between ligand triples generate K3,3.
        edges = list(combinations(range(6), 2))
        cyclic = {sum(1 << edges.index((i, 3 + (i + t) % 3)) for i in range(3)) for t in range(3)}
        assert cyclic <= matchings
        allowed = reduce(or_, cyclic)
        assert surviving(allowed) == 6
    return Counter(surviving(allowed) for allowed in unions if allowed)


def check(kind):
    rows = molecular_rows(kind)
    multiplicity = 1 if kind == "SP" else 2
    assert set(Counter(rows).values()) == {multiplicity}
    full = (1 << len(rows)) - 1
    all_supports = {full}
    fibres = []
    for column in zip(*rows, strict=True):
        values = {value: sum(1 << i for i, v in enumerate(column) if v == value)
                  for value in set(column)}
        all_supports |= {s & f for s in all_supports for f in values.values()}
        fibres.append(values)
    assert 0 in all_supports
    counts = Counter()
    seen = set()
    for i, row in enumerate(rows):
        local = {full}
        for value, options in zip(row, fibres, strict=True):
            local |= {s & options[value] for s in local}
        assert all(s & (1 << i) for s in local)
        assert len(local) == {"SP": 4, "TB": 35, "OH": 1118}[kind]
        counts.update(s.bit_count() for s in local)
        seen |= local
    assert seen == all_supports - {0}
    weighted = sum(Fraction(count, size) for size, count in counts.items())
    hist = Counter(s.bit_count() // multiplicity for s in seen)
    assert hist == PROFILE_HISTOGRAMS[kind] and weighted == len(seen)
    if kind in ("SP", "OH"):
        assert matching_supports(rows) == hist
    print(f"{kind}: {len(rows)} RDKit stereoisomers, {len(set(rows))} pair-angle profiles; "
          f"{weighted} nonempty supports + 1 empty. Histogram by surviving profiles: {dict(sorted(hist.items()))}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    if not Chem.GetAllowNontetrahedralChirality():
        raise SystemExit("Enable RDKit non-tetrahedral stereo perception for this replay.")
    print(f"RDKit {rdBase.rdkitVersion}")
    for geometry in SITES:
        check(geometry)
