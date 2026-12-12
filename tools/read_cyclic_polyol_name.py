"""Read the explicitly locanted saturated polyol names emitted by the cyclic sugar writer.

Implements its von Baeyer subset with independent secondary bridges. Restores
the graph from the printed bridge lengths and superscripts before applying
the replacement oxygens, substituents, hydroxyls and absolute descriptors.
The CIP step assumes the strict constitutional ligand rankings of this
family. The numerical terms are cross-checked against the reconstructed counts.
"""

import argparse
import re
from itertools import pairwise

from cyclic_glucan_name import numeric_term
from name_cyclic_aldose import cyclic_residue_backbone
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

GRAMMAR = re.compile(
    r"\((?P<stereo>[0-9RS,]+)\)-"
    r"(?:(?P<methyl>[0-9,]+)-(?P<methyl_mult>[a-z]*)\(hydroxymethyl\)-)?"
    r"(?P<oxa>[0-9,]+)-(?P<oxa_mult>[a-z]+)oxa(?P<rings>[a-z]+)cyclo"
    r"\[(?P<bridges>[0-9.^,]+)\](?P<alkane>[a-z]+ane)-"
    r"(?P<ol>[0-9,]+)-(?P<ol_mult>[a-z]+)ol"
)


def numbers(text):
    if not text:
        return ()
    values = tuple(map(int, text.split(",")))
    if min(values) < 1 or len(set(values)) != len(values):
        raise ValueError("Expected distinct positive locants")
    return values


def read_name(name):
    match = GRAMMAR.fullmatch(name)
    if match is None:
        raise ValueError("Outside the supported explicit polyol syntax")
    fields = match.groupdict()
    pieces = fields["bridges"].split(".")
    a, b, c = map(int, pieces[:3])
    if not (a >= b >= c >= 0) or a + b + c + 2 > 9999:
        raise ValueError("Invalid principal bridge lengths")
    end = a + 2
    size = a + b + 2
    # The locants 1..size go around the main cycle.
    edges = [(v, v % size + 1) for v in range(1, size + 1)]

    def bridge(first, last, length):
        nonlocal size
        if size + length > 9999:
            raise ValueError("Parent exceeds the supported numerical vocabulary")
        path = [first, *range(size + 1, size + length + 1), last]
        edges.extend(pairwise(path))
        size += length

    bridge(1, end, c)
    secondary = []
    main_size = size
    for piece in pieces[3:]:
        length, pair = piece.split("^")
        lo, hi = numbers(pair)
        if hi <= lo or hi > main_size:
            raise ValueError("Invalid independent bridge endpoints")
        secondary.append((hi, lo, int(length)))
    for hi, lo, length in sorted(secondary, reverse=True):
        bridge(hi, lo, length)
    if len({tuple(sorted(e)) for e in edges}) != len(edges):
        raise ValueError("Repeated ring bond")
    oxy, methyl, alcohol = (numbers(fields[k]) for k in ("oxa", "methyl", "ol"))
    m = len(methyl)
    methyl_mult = {0: None, 1: "", 2: "bis", 3: "tris"}.get(m)
    if m > 3:
        methyl_mult = numeric_term(m) + "kis"
    counts = (
        numeric_term(size)[:-1] + "ane",
        numeric_term(len(secondary) + 2),
        numeric_term(len(oxy)),
        methyl_mult,
        numeric_term(len(alcohol)).removesuffix("a"),
    )
    if counts != tuple(
        fields[k] for k in ("alkane", "rings", "oxa_mult", "methyl_mult", "ol_mult")
    ):
        raise ValueError(
            "A numerical term disagrees with its printed locants or bridge lengths"
        )
    if max((*oxy, *methyl, *alcohol)) > size:
        raise ValueError("Substituent or replacement locant exceeds the parent size")

    mol = Chem.RWMol()
    oxy_set = set(oxy)
    for i in range(1, size + 1):
        mol.AddAtom(Chem.Atom(8 if i in oxy_set else 6))
    for u, v in edges:
        mol.AddBond(u - 1, v - 1, Chem.BondType.SINGLE)
    for locant in methyl:
        carbon = mol.AddAtom(Chem.Atom(6))
        mol.AddBond(locant - 1, carbon, Chem.BondType.SINGLE)
        mol.AddBond(carbon, mol.AddAtom(Chem.Atom(8)), Chem.BondType.SINGLE)
    for locant in alcohol:
        mol.AddBond(locant - 1, mol.AddAtom(Chem.Atom(8)), Chem.BondType.SINGLE)
    out = mol.GetMol()
    Chem.SanitizeMol(out)
    chains, _ = cyclic_residue_backbone(out)
    centres = {atom for chain in chains for atom in chain[:5]}
    desired = {}
    for pair in fields["stereo"].split(","):
        if not re.fullmatch(r"[1-9][0-9]*[RS]", pair):
            raise ValueError("Invalid tetrahedral descriptor")
        i = int(pair[:-1]) - 1
        if i not in centres or i in desired:
            raise ValueError(
                "Expected a distinct tetrahedral CH locant for each descriptor"
            )
        desired[i] = pair[-1]
        out.GetAtomWithIdx(i).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    if set(desired) != centres:
        raise ValueError("Every tetrahedral CH centre requires an absolute descriptor")
    # All ligand comparisons at these centres resolve on atom constitution.
    rdCIPLabeler.AssignCIPLabels(out)
    for i, letter in desired.items():
        atom = out.GetAtomWithIdx(i)
        if not atom.HasProp("_CIPCode"):
            raise ValueError("Descriptor names an unassigned centre")
        if atom.GetProp("_CIPCode") != letter:
            atom.InvertChirality()
        atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(out)
    if any(out.GetAtomWithIdx(i).GetProp("_CIPCode") != v for i, v in desired.items()):
        raise ValueError(
            "Local inversions did not recover the printed absolute descriptors"
        )
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name")
    args = parser.parse_args()
    try:
        print(Chem.MolToSmiles(read_name(args.name)))
    except ValueError as error:
        parser.exit(2, f"{error}\n")
