"""Check the indexed, two-word prism assignment against complete molecular readings."""
import argparse
import random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from check_cage_isotope_activation import cage, prism
from check_cube_isotope_descriptors import geometry, orbit_words
from isotope_priority_key import carrier_keys, first_difference
from prism_isotope_descriptors import _first_asymmetries, prism_descriptors
from itertools import product
from collections import Counter
from prism_isotope_sites import prism_isotope_sites
from tempfile import TemporaryDirectory
from pathlib import Path


def check_cube():
    mol, maps, _, _ = geometry()
    with TemporaryDirectory() as tmp:
        words, _ = orbit_words(mol, maps, Path(tmp)/"cube.sdf", None)
    for mask, word in words.items():
        binary = format(mask, "08b")[::-1]
        assert "".join(prism_descriptors(binary[:4], binary[4:])) == word


def check_pair(n, graph, words, layer=0, j=0):
    for i, bit in enumerate("".join(words)):
        graph.GetAtomWithIdx(i).SetIsotope(13 if bit == "1" else 0)
    i = layer*n+j
    ports = [layer*n+(j-1)%n, layer*n+(j+1)%n, (1-layer)*n+j, 2*n+i]
    keys = carrier_keys(graph, i, ports, policy="zero", max_nodes=500_000, max_rows=14_000_000)
    sign, _ = first_difference(keys[0],keys[1])
    assigned = prism_descriptors(*words)[layer][j]
    if sign == 0:
        assert j in prism_isotope_sites(*words).tied_columns
        assert assigned == ("r" if n == 3 else "s")
    else:
        assert len(set(keys)) == 4
        a = graph.GetAtomWithIdx(i)
        bonds = [nbr.GetIdx() for nbr in a.GetNeighbors()]
        ordered = [bonds.index(ports[k]) for k in sorted(range(4),key=keys.__getitem__,reverse=True)]
        odd = sum(x>y for k,x in enumerate(ordered) for y in ordered[k+1:])%2
        assert assigned == ("R" if bool(odd)!=(a.GetChiralTag()==Chem.ChiralType.CHI_TETRAHEDRAL_CW) else "S"), (n,words,i,assigned)


def contested(n, sphere, rng):
    # Force two opposing first isotope differences into the same shallow row
    # when both offsets exist, and vary every closer mirror-symmetric bit.
    m=(n-1)//2
    layers = []
    for level in (0,1):
        bits = [rng.randrange(2) for _ in range(n)]
        for k in range(1,m+1):
            if k+level < sphere:
                bits[-k] = bits[k]
            elif k+level == sphere:
                bits[k],bits[-k] = 1-level,level
        layers.append("".join(map(str,bits)))
    return tuple(layers)


def check_rdkit_terminal_shells():
    """Read the last two deciding shells with RDKit's molecular CIP implementation."""
    if rdBase.rdkitVersion != "2025.09.6":
        raise RuntimeError(f"The full controls require RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    rng = random.Random(57665)
    comparisons = 0
    for n in range(5, 11):
        _, geometry_mol = cage(*prism(n))
        m = (n - 1) // 2
        center = n // 2 + 1
        for sphere in (m, m + 1):
            base = contested(n, sphere, rng)
            for layer in (0, 1):
                # Exchange layers to put the same contest at an upper focus.
                layers = base if layer == 0 else base[::-1]
                for direction in (1, -1):
                    words = tuple("".join(word[direction * (j - center) % n] for j in range(n))
                                  for word in layers)
                    mol = Chem.Mol(geometry_mol)
                    for i, bit in enumerate("".join(words)):
                        if bit == "1":
                            mol.GetAtomWithIdx(i).SetIsotope(13)
                    atom = layer * n + center
                    rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[atom], maxRecursiveIterations=25_000_000)
                    observed = mol.GetAtomWithIdx(atom).GetProp("_CIPCode")
                    assert observed == prism_descriptors(*words)[layer][center], (n, sphere, words, atom, observed)
                    comparisons += 1
    print(f"RDKit {rdBase.rdkitVersion} matched {comparisons} terminal-shell assignments.")


def check_palindromes():
    for n in range(3, 14):
        for word in product((0, 1), repeat=n):
            expected = [next((k for k in range(1, (n-1)//2+1)
                              if word[(j+k)%n] != word[(j-k)%n]), 0) for j in range(n)]
            assert _first_asymmetries(word) == expected
    size = 500_000
    lower, upper = prism_descriptors("1" + "0"*(size-1), "0"*size)
    assert Counter(lower) == Counter(upper) == {"s": 2, "R": 249_999, "S": 249_999}


def main():
    check_palindromes()
    check_cube()
    rng=random.Random(791014)
    comparisons=0
    for n in (3,5,6,7,8,9,10):
        _, mol = cage(*prism(n))
        if n in (3,5):
            cases = [format(mask, f"0{2*n}b") for mask in range(1<<(2*n))]
            for bits in cases:
                check_pair(n,mol,(bits[:n],bits[n:]))
            comparisons+=len(cases)
        for d in range(1,(n-1)//2+2):
            a,b=contested(n,d,rng)
            for words,level,j in (((a,b),0,0), ((b,a),1,0), ((a[::-1],b[::-1]),0,n-1)):
                check_pair(n,mol,words,level,j)
                comparisons+=1
    assert prism_descriptors("1000","0000")==("-rsr","rs-s")
    assert prism_descriptors("1"+"0"*100,"0"*101)[0][0]=="s"
    print(f"All 256 cubane words and {comparisons} complete noncubic carrier-key comparisons passed.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-controls", action="store_true",
                        help="also check 48 terminal-shell assignments with RDKit 2025.09.6")
    args = parser.parse_args()
    main()
    if args.full_controls:
        check_rdkit_terminal_shells()
