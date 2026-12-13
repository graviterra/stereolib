"""Write exact-cover populations as carbon-13 perimeters on one carbon graph.

Each indexed SDF row marks a single simple cycle. The two saturated routes
in a gap are exchangeable, the unsaturated route denotes an inactive site.
The observation uses connectivity, bond order and isotope labels. Bridgehead
tetrahedral geometry is unspecified. The coordinates encode the fixed local
alkene relations only. This is a synthetic graph model, with no stability claim.
"""

import argparse
import json
from collections import Counter
from itertools import pairwise
from pathlib import Path

from rdkit import Chem

if __package__:
    from .branch_exact_cover import encode
    from .exact_cover import read_cli_problem
else:
    from branch_exact_cover import encode
    from exact_cover import read_cli_problem


def topology(r):
    """Canonical indexing. Each block starts with two hubs and three paths."""
    if type(r) is not int or r < 3:
        raise ValueError("at least three blocks required")
    positions, bonds = [], []
    for i in range(r):
        x = 12 * i
        positions += [(x, 0), (x + 7, 0)]
        u = 14 * i
        for j in range(3):
            y = (3, -3, 0)[j]
            positions.extend([(x + 1, y), (x + 3, y + 1), (x + 4, y + 1), (x + 6, y)])
            t = u + 2 + 4 * j
            for a, b in pairwise((u, t, t + 1, t + 2, t + 3, u + 1)):
                bonds.append((a, b, 2 if j == 2 and a == t + 1 else 1))
    for i in range(r):
        gap = min(i, 2)
        start = len(positions)
        if i == r - 1:
            # Route the closure outside the entire drawing.
            positions.extend([(12 * i + 9, -6), (-2, -6)])
        else:
            positions.extend((12 * i + 9 + j, 0) for j in range(gap))
        for a, b in pairwise(
            (14 * i + 1, *range(start, start + gap), 14 * ((i + 1) % r))
        ):
            bonds.append((a, b, 1))
    return positions, bonds


def _base(r):
    positions, bonds = topology(r)
    m = Chem.RWMol()
    drawing = Chem.Conformer(len(positions))
    drawing.Set3D(False)
    for x, y in positions:
        idx = m.AddAtom(Chem.Atom(6))
        drawing.SetAtomPosition(idx, (float(x), float(y), 0.0))
    for a, b, order in bonds:
        m.AddBond(a, b, Chem.BondType.DOUBLE if order == 2 else Chem.BondType.SINGLE)
    Chem.SanitizeMol(m)
    m.AddConformer(drawing)
    for i in range(r):
        a = 14 * i + 11
        bond = m.GetBondBetweenAtoms(a, a + 1)
        bond.SetStereoAtoms(a - 1, a + 2)
        bond.SetStereo(Chem.BondStereo.STEREOCIS)
    return m.GetMol()


def _mark(mol, word):
    record = Chem.Mol(mol)
    for a in record.GetAtoms():
        i, idx = divmod(a.GetIdx(), 14)
        if i >= len(word) or idx < 2 or (idx - 2) // 4 == "01-".index(word[i]):
            a.SetIsotope(13)
    return record


def _word(mol, r, edges):
    if (
        mol is None
        or mol.GetNumAtoms() != 16 * r - 3
        or mol.GetNumBonds() != len(edges)
    ):
        raise ValueError("wrong size or invalid SDF record")
    for a in mol.GetAtoms():
        if (
            a.GetAtomicNum() != 6
            or a.GetIsotope() not in (0, 13)
            or a.GetFormalCharge()
            or a.GetAtomMapNum()
            or a.GetNumRadicalElectrons()
            or a.GetChiralTag()
            or a.HasProp("molParity")
            or a.GetTotalValence() != 4
            or a.HasQuery()
        ):
            raise ValueError("invalid atom in carbon perimeter")
    for a, b, order in edges:
        bond = mol.GetBondBetweenAtoms(a, b)
        if (
            bond is None
            or bond.GetBondTypeAsDouble() != order
            or bond.HasProp("_MolFileBondStereo")
            or bond.HasProp("_MolFileBondCfg")
        ):
            raise ValueError("unexpected indexed constitution")
        if order == 2 and bond.GetStereo() not in (
            Chem.BondStereo.STEREOCIS,
            Chem.BondStereo.STEREOZ,
        ):
            raise ValueError("expected fixed cis bypasses")
    marked = [a.GetIsotope() == 13 for a in mol.GetAtoms()]
    if not all(marked[14 * r :]):
        raise ValueError("perimeter misses a connector")
    chars = []
    for i in range(r):
        u = 14 * i
        if not all(marked[u : u + 2]):
            raise ValueError("perimeter misses a hub")
        routes = [marked[u + t : u + t + 4] for t in (2, 6, 10)]
        flags = list(map(all, routes))
        if flags != list(map(any, routes)) or sum(flags) != 1:
            raise ValueError("expected one complete route per block")
        chars.append("01-"[flags.index(True)])
    return "".join(chars)


def read_population(path, r):
    """Read canonical indexed, ordered, delimiter-terminated SDF records."""
    _, edges = topology(r)
    counts = Counter()
    block = []
    with Path(path).open("rb") as stream:
        for row in stream:
            if row.rstrip(b"\r\n") != b"$$$$":
                block.append(row)
                continue
            if (
                not block
                or block[-1].rstrip() != b"M  END"
                or sum(s.rstrip() == b"M  END" for s in block) != 1
            ):
                raise ValueError("expected a single mol block")
            mol = Chem.MolFromMolBlock(
                b"".join(block), removeHs=False, strictParsing=True
            )
            counts[_word(mol, r, edges)] += 1
            block = []
    if block or not counts:
        raise ValueError("incomplete or empty SDF")
    return counts


def export(instance, folder, *, triples=False):
    """Write one record per mass unit. Read back both files before reporting."""
    left, right, _ = encode(instance, triples)
    r = max(3, len(next(iter(left))))
    base = _base(r)
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    for name, data in (("left", left), ("right", right)):
        path = folder / f"{name}.sdf"
        expected = {w.ljust(r, "-"): n for w, n in data.items()}
        with Chem.SDWriter(str(path)) as writer:
            for word, n in expected.items():
                mol = _mark(base, word)
                for _ in range(n):
                    writer.write(mol)
        if read_population(path, r) != expected:
            raise ArithmeticError("indexed population changed on SDF readback")
    return {
        "sites": r,
        "records_per_side": sum(left.values()),
        "carbons": 16 * r - 3,
        "marked_carbons": 8 * r - 3,
        "cycle_rank": 2 * r + 1,
        "perimeters": 3**r,
        "minimum_cycle_bases": 9**r,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--triples", action="store_true")
    args = parser.parse_args()
    try:
        instance = read_cli_problem(args.instance)
        print(json.dumps(export(instance, args.folder, triples=args.triples), indent=2))
    except (ValueError, RuntimeError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
