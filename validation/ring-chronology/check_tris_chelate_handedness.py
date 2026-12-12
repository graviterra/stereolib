"""Exact handedness of three unordered cis donor pairs on an ideal octahedron."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations

from rdkit import Chem, rdBase

# SMILES @OH1 positions in a right-handed Cartesian frame. The numerical
# geometric calculation uses only donor coordinates and connectivity.
SITES = ((0, 0, 1), (1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0), (0, 0, -1))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return tuple(a[(i+1) % 3]*b[(i+2) % 3] - a[(i+2) % 3]*b[(i+1) % 3]
                 for i in range(3))


def scores(pairs):
    u = [add(a, b) for a, b in pairs]
    d = [sub(a, b) for a, b in pairs]
    n = cross(sub(u[1], u[0]), sub(u[2], u[0]))
    h = sum(dot(v, n)*dot(v, cross(n, w)) for v, w in zip(d, u, strict=True))
    t = tuple(dot(d[i], d[j])*dot(cross(d[i], d[j]), sub(u[i], u[j]))
              for i, j in combinations(range(3), 2))
    return h, t


def matching(pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


def geometry():
    classes = defaultdict(set)
    orders = defaultdict(list)
    for order in permutations(range(6)):
        edges = tuple(zip(order[::2], order[1::2], strict=True))
        pairs = tuple((SITES[i], SITES[j]) for i, j in edges)
        if any(dot(a, b) for a, b in pairs):
            continue
        h, t = scores(pairs)
        assert abs(h) == 108 and t == (h//27,) * 3 and h == 9*sum(t)
        classes[h].add(matching(edges))
        orders[h].append(edges)
    assert {h: len(m) for h, m in classes.items()} == {-108: 4, 108: 4}
    assert not classes[-108] & classes[108]
    assert all(len(records) == 192 for records in orders.values())
    # Orbit under explicit signed axis permutations, with determinant computed
    # on +z,+x,+y (a positive basis). The opposite coset exchanges the orbits.
    seed = min(classes[108])
    images = defaultdict(Counter)
    for p in permutations(range(6)):
        if any(dot(SITES[i], SITES[j]) != dot(SITES[p[i]], SITES[p[j]])
               for i, j in combinations(range(6), 2)):
            continue
        parity = dot(SITES[p[0]], cross(SITES[p[1]], SITES[p[2]]))
        images[parity][matching((p[i], p[j]) for i, j in seed)] += 1
    for sign in (-1, 1):
        assert set(images[sign]) == classes[108*sign]
        assert set(images[sign].values()) == {6}
    print("Eight cis perfect matchings, two proper-rotation orbits of four. H = +/-108; "
          "the three skew products are each +/-4 of the same sign, H = 9 sum(T).")
    return orders


def distortion():
    # Norm bounds at either ideal hand: |u|=|d|=sqrt(2), |u_i-u_j|=sqrt(6),
    # |n|=sqrt(27). With donor errors <=e, the latter changes by <=8 sqrt(6)e+16e².
    # The two dot products with one cross product are multilinear in d,d,n,n,u.
    # Expand both n's and all three u/d slots, retaining every nonempty error term.
    e = Fraction(1, 40)
    du, n = Fraction(3, 2), Fraction(21, 4)
    dn = 20*e + 16*e**2
    error = 3*((du+2*e)**3*(n+dn)**2 - du**3*n**2)
    assert error < 108
    top = SITES[1], SITES[2], SITES[0]
    left = SITES[4], SITES[5], SITES[3]
    right = SITES[5], SITES[3], SITES[4]
    values = []
    for t in (Fraction(0), Fraction(1, 2), Fraction(1)):
        bottom = [tuple((1-t)*x + t*y for x, y in zip(a, b, strict=True))
                  for a, b in zip(left, right, strict=True)]
        pairs = list(zip(top, bottom, strict=True))
        assert len(set(top + tuple(bottom))) == 6 and all(dot(a, b) == 0 for a, b in pairs)
        values.append(scores(pairs)[0])
    assert values[0] == -values[2] and abs(values[0]) == 108 and values[1] == 0
    print(f"Radius-one donor errors <=1/40 imply |change in H| <= {float(error):.8f} < 108.")
    print("Continuous full-rank control: three fixed orthogonal top donors; opposite "
          "cyclic assignments of bottom donors joined linearly, all chelate angles 90 degrees; "
          f"H at start, midpoint, end = {list(map(int, values))}.")


def code(edges):
    return '[Co@OH1+3]123456' + ''.join(f'.[NH2]->{a+1}CC[NH2]->{b+1}' for a, b in edges)


def canonical(text):
    mol = Chem.MolFromSmiles(text)
    assert mol is not None and len(Chem.GetMolFrags(mol)) == 1
    assert Counter(a.GetSymbol() for a in mol.GetAtoms()) == {'Co': 1, 'N': 6, 'C': 6}
    center, = (a for a in mol.GetAtoms() if a.GetSymbol() == 'Co')
    assert center.GetDegree() == 6 and center.GetChiralTag() == Chem.ChiralType.CHI_OCTAHEDRAL
    assert all(b.GetBondType() == Chem.BondType.DATIVE and b.GetEndAtomIdx() == center.GetIdx()
               for b in center.GetBonds())
    return Chem.MolToSmiles(mol, canonical=True, isomericSmiles=True)


def star_calibration():
    """Decode the actual parsed center through a six-distinct-isotope reference star."""
    lookup = defaultdict(list)
    for order in permutations(range(6)):
        donor = [f"[{14+i}NH3]" for i in order]
        text = (donor[0] + "->[Co@OH1+3]" +
                "".join(f"(<-{item})" for item in donor[1:-1]) + "<-" + donor[-1])
        mol = Chem.MolFromSmiles(text)
        key = Chem.MolToSmiles(mol, canonical=True, isomericSmiles=True)
        lookup[key].append(tuple(order.index(i) for i in range(6)))
    assert len(lookup) == 30 and all(len(v) == 24 for v in lookup.values())
    return lookup


def decoded(text, lookup):
    mol = Chem.MolFromSmiles(text)
    ns = [a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 7]
    cobalt, = (a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 27)
    # Walk the three N-C-C-N chelates with the metal removed algebraically.
    # Leave the original parsed metal's tag, stereo permutation and incident
    # bond order untouched while distinguishing the six donors in a star.
    edges = []
    star = Chem.RWMol(mol)
    for i, idx in enumerate(ns):
        a, = (n for n in mol.GetAtomWithIdx(idx).GetNeighbors() if n.GetIdx() != cobalt)
        b, = (n for n in a.GetNeighbors() if n.GetAtomicNum() == 6)
        other, = (n.GetIdx() for n in b.GetNeighbors() if n.GetAtomicNum() == 7)
        if idx < other:
            edges.append((i, ns.index(other)))
        donor = star.GetAtomWithIdx(idx)
        donor.SetIsotope(14+i)
        donor.SetNumExplicitHs(3)
    for idx in reversed([a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6]):
        star.RemoveAtom(idx)
    Chem.SanitizeMol(star)
    key = Chem.MolToSmiles(star, canonical=True, isomericSmiles=True)
    answers = {scores([(SITES[p[i]], SITES[p[j]]) for i, j in edges])[0] for p in lookup[key]}
    h, = answers
    return h


def branch_record(edges):
    # Alternative ordinary SMILES: the six dative bonds appear in branches
    # instead of ring closures. C-C fragments complete the en links.
    return ('[Co@OH1+3]' + ''.join(f'(<-[NH2]{i})' for i in range(1, 6))
            + '<-[NH2]6' + ''.join(f'.C{a+1}C{b+1}' for a, b in edges))


def molecular(orders):
    assert Chem.GetAllowNontetrahedralChirality()
    outputs = {h: Counter(canonical(code(edges)) for edges in rows) for h, rows in orders.items()}
    lookup = star_calibration()
    for h, counts in sorted(outputs.items()):
        assert all(decoded(s, lookup) == h for s in counts)
        alt = {canonical(branch_record(edges)) for edges in orders[h]}
        assert alt == counts.keys() and all(decoded(s, lookup) == h for s in alt)
        print(f"Independent OH1 isotope-star decode and second, branch-bond SMILES syntax: "
              f"{len(alt)} branch-syntax canonical outputs at H={h:+d}; "
              f"{len(alt & counts.keys())} shared with closure-bond syntax.")
        assert all(canonical(s) == s for s in counts)
        print(f"Geometric H={h:+d}: {len(counts)} RDKit canonical SMILES from {sum(counts.values())} "
              f"records; multiplicities {dict(Counter(counts.values()))}; "
              f"example {min(counts)}")
    assert not outputs[-108].keys() & outputs[108].keys()
    if rdBase.rdkitVersion in ('2025.09.6', '2026.09.3'):
        assert all(len(c) == 8 and set(c.values()) == {24} for c in outputs.values())
    print("The distinct geometric hands have disjoint canonical strings in this replay.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to retain validation assertions.")
    print("RDKit", rdBase.rdkitVersion)
    molecular_orders = geometry()
    distortion()
    molecular(molecular_orders)
