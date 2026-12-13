"""Read and write fully specified (CHF)n rings with no isotope or charge.

Input is ordinary SMILES with explicit tetrahedral tags and one implicit
or bracket hydrogen per carbon. Atom maps do not affect identity. The
writer deliberately does not ask a toolkit to choose a relative ring hand.
"""

import argparse
import re

from odd_correlations import compare, ring_smiles
from rdkit import Chem
from stereo_frame_key import _check_ring_bonds

CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW


def complement(word):
    return word.translate(str.maketrans("01", "10"))


def read_word(text):
    """Read signs along one arbitrary orientation of the actual carbon cycle."""
    if not text or "|" in text or any(i.isspace() for i in text):
        raise ValueError("expected one ordinary SMILES")
    # Narrow integer fields can wrap in the raw reader. Check this small
    # bracket vocabulary before any toolkit conversions.
    text = re.sub(r":[0-9]+(?=\])", "", text)
    if any(
        not re.fullmatch(r"C(?:@@?|@TH[12])H1?|F", atom)
        for atom in re.findall(r"\[([^\]]*)\]", text)
    ):
        raise ValueError("expected neutral tagged CHF groups and terminal fluorines")
    _check_ring_bonds(text)
    params = Chem.SmilesParserParams()
    params.sanitize = False
    params.removeHs = False
    params.parseName = False
    params.allowCXSMILES = False
    m = Chem.MolFromSmiles(text, params)
    if m is None:
        raise ValueError("invalid SMILES")
    Chem.SanitizeMol(m)
    carbons = {}
    n = m.GetNumAtoms()
    if n < 6 or len(Chem.GetMolFrags(m)) != 1:
        raise ValueError("expected a single CHF ring")
    for bond in m.GetBonds():
        if (
            bond.GetBondType() != Chem.BondType.SINGLE
            or bond.GetBondDir() != Chem.BondDir.NONE
        ):
            raise ValueError("expected unmarked single bonds")
    for a in m.GetAtoms():
        if a.GetFormalCharge() or a.GetIsotope() or a.GetNumRadicalElectrons():
            raise ValueError("expected neutral non-isotope-labelled atoms")
        ns = list(a.GetNeighbors())
        if a.GetAtomicNum() == 9:
            if a.GetDegree() != 1 or a.GetChiralTag() or a.GetTotalNumHs():
                raise ValueError("expected terminal fluorines")
            continue
        if (
            a.GetAtomicNum() != 6
            or sorted(z.GetAtomicNum() for z in ns) != [6, 6, 9]
            or a.GetTotalNumHs() != 1
            or a.GetChiralTag() not in (CW, CCW)
        ):
            raise ValueError("expected tagged CHF groups")
        carbons[a.GetIdx()] = [z.GetIdx() for z in ns]
    if n != 2 * len(carbons):
        raise ValueError("expected one fluorine per carbon")
    start = cur = min(carbons)
    prev = next(j for j in carbons[start] if j in carbons)
    word = []
    while True:
        ns = carbons[cur]
        nxt = next(j for j in ns if j != prev and j in carbons)
        fluoro = next(j for j in ns if j not in carbons)
        p = [ns.index(i) for i in (prev, fluoro, nxt)]
        odd = sum(x > y for i, x in enumerate(p) for y in p[i + 1 :]) % 2
        word.append(str(odd ^ int(m.GetAtomWithIdx(cur).GetChiralTag() == CW)))
        prev, cur = cur, nxt
        if cur == start:
            break
    if 2 * len(word) != n:
        raise ValueError("expected one cycle")
    return "".join(word)


def canonical(word):
    """Lexicographic minimum over the signed dihedral orbit."""
    if len(word) < 3 or set(word) - set("01"):
        raise ValueError("expected at least three binary signs")
    return min(
        v[i:] + v[:i] for v in (word, complement(word[::-1])) for i in range(len(v))
    )


def write_word(word):
    expected = canonical(word)
    result = ring_smiles(expected)
    if canonical(read_word(result)) != expected:
        raise ArithmeticError("ring orientation changed during serialization")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--compare")
    args = parser.parse_args()
    try:
        word = canonical(read_word(args.smiles))
        if args.compare is None:
            print(write_word(word))
            return
        other = canonical(read_word(args.compare))
        if word == other:
            print("same")
        elif canonical(complement(word)) == other:
            print("mirror", compare(word, word[::-1])["first_difference"])
        else:
            print("different")
    except (ValueError, RuntimeError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
