"""Write directional SMILES of an indexed, unsubstituted ring with alternating single and double bonds.

Each atom is CH or neutral imine-like N, with a fixed Kekulé drawing. Each character
of the frame word is c or t for the two ring continuations across a double bond.
"""

import argparse


def encode(atoms, frames):
    """Return a minimum-explicit-H string and the original index of its first double bond."""
    n = len(frames)
    if n < 2 or len(atoms) != 2*n or set(atoms) - {"C", "N"} or set(frames) - {"c", "t"}:
        raise ValueError("expected n >= 2 c/t frames and 2n C/N atoms in alternating bond order")
    odd = frames.count("c") % 2
    start = 0
    if odd:
        start = next((i for i in range(n) if atoms[2*i-1] == atoms[2*i] == "C"), None)
        if start is None:
            raise ValueError("odd cis count and no single bond with an available H at both ends")
    slash = ("/", "\\")
    # Traverse the open sequence, treating the incoming and outgoing virtual
    # ring carriers as if the ring closure had been marked in traversal order.
    sign = 0
    chunks = ["[H]" + slash[1-sign] if odd else ""]
    for j in range(n):
        i = (start + j) % n
        p, q = atoms[2*i:2*i+2]
        chunks.extend([p, "1" if j == 0 else "", "=", q])
        sign ^= frames[i] == "c"
        if j+1 < n:
            chunks.append(slash[sign])
        elif odd:
            chunks.extend(["1", slash[1-sign], "[H]"])
        else:
            chunks.extend([slash[sign], "1"])
    return "".join(chunks), start


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("atoms", help="atoms in ring order, starting on a double bond, e.g. CCCCCCCC")
    parser.add_argument("frames", help="c/t for ring continuations, e.g. ccct")
    args = parser.parse_args()
    try:
        print(encode(args.atoms, args.frames)[0])
    except ValueError as exc:
        parser.exit(1, f"{exc}\n")
