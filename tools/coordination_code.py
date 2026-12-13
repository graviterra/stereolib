"""Make a connected octahedral graph for an arbitrary binary reversal code.

Each input check is a bit mask of variables whose branch exchanges must
have even parity. Output terminals can display a binary orientation, an
isotope choice among three arms or a complete ordering of those arms.
This is a formal connection table with local configurations.
"""

import argparse
from pathlib import Path

from coordination_cover import _append, _atom, _atom_frame, _canonical, molecule
from frame_orbit import bits
from rdkit import Chem


def checks(width, masks):
    """Split long rows and connect incidence components without restricting inputs."""
    if type(width) is not int or width < 1:
        raise ValueError("expected positive width")
    rows = []
    next_bit = width
    for value in masks:
        if type(value) is not int or value < 0 or value.bit_length() > width:
            raise ValueError("invalid check mask")
        if not value:
            continue
        while value.bit_count() > 3:
            a, b = bits(value), 1 << next_bit
            next_bit += 1
            pair = (1 << next(a)) | (1 << next(a))
            rows.append(pair | b)
            value = (value ^ pair) | b
        rows.append(value)

    pending = (1 << width) - 1
    representatives = []
    while pending:
        group = pending & -pending
        representatives.append(group)
        old = 0
        while old != group:
            old = group
            for row in rows:
                if group & row:
                    group |= row
        pending &= ~group
    if len(representatives) > 1 or not rows:
        zero = 1 << next_bit
        rows.append(zero)
        for index, representative in enumerate(representatives, 1):
            rows.append(representative | zero | (zero << index))
    return tuple(rows)


def terminals(width, masks, word, mode="hands"):
    """Use one octahedron per input, in addition to the fixed checks."""
    if len(word) != width:
        raise ValueError("expected one choice per variable")
    guard = checks(width, masks)
    if mode == "hands":
        if set(word) - set("01"):
            raise ValueError("expected a binary word")
        return molecule(
            guard + tuple(1 << i for i in range(width)),
            int(word[::-1], 2) << len(guard),
        )
    if mode not in ("order", "arms") or set(word) - set(
        "01" if mode == "order" else "012-"
    ):
        raise ValueError("invalid terminal mode or word")
    m = Chem.RWMol(molecule(guard))
    # The ligand constructor emits two neutral chlorine caps per column
    # in increasing column order. Replace both at each input by tripods.
    caps = [
        a.GetIdx()
        for a in m.GetAtoms()
        if a.GetAtomicNum() == 17 and a.GetFormalCharge() == 0
    ]
    for i, ch in enumerate(word):
        center = _atom(m, 27, 3)
        m.GetAtomWithIdx(center).SetNoImplicit(True)
        groups = []
        for hub in caps[2 * i : 2 * i + 2]:
            m.GetAtomWithIdx(hub).SetAtomicNum(6)
            if ch == "-":
                m.GetAtomWithIdx(hub).SetIsotope(13)
            donors = []
            for j in range(3):
                carbon = _append(m, hub, 6)
                if mode == "order":
                    m.GetAtomWithIdx(carbon).SetIsotope(
                        ((0, 12, 13) if ch == "0" else (0, 13, 12))[j]
                    )
                elif ch == str(j):
                    m.GetAtomWithIdx(carbon).SetIsotope(13)
                donors.append(_append(m, carbon, 7))
            groups.append(donors)
        (a, c, e), (b, d, f) = groups
        ports = (a, c, e, d, f, b)
        for v in ports:
            m.AddBond(v, center, Chem.BondType.DATIVE)
        _atom_frame(m, "OH", center, _canonical("OH", ports))
    Chem.SanitizeMol(m)
    return m.GetMol()


def encode(word, masks, mode="hands"):
    mol = terminals(len(word), masks, word, mode)
    return Chem.MolToSmiles(mol, canonical=False, isomericSmiles=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "word", help="binary digits for hands/order, trits or dashes for arms"
    )
    parser.add_argument(
        "--check", action="append", type=lambda v: int(v, 0), default=[]
    )
    parser.add_argument("--mode", choices=("hands", "arms", "order"), default="hands")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        text = encode(args.word, args.check, args.mode)
        if args.output:
            args.output.write_text(text + "\n", encoding="ascii")
        else:
            print(text)
    except (ValueError, OSError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
