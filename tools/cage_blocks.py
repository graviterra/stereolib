"""Replace every trivalent site by r parity-coupled CH sites.

Create one of the two cage records that require six sites to distinguish.
The uncoloured atom graph is checked again after serialization. The proof of
the degree multiplication is independent of the size of the automorphism
group. Uses stated configurations and makes no geometric feasibility claim.
"""

import argparse
import json
from pathlib import Path

import igraph
from cage_hands import NEIGHBORS, actions
from frame_orbit import basis_of
from rdkit import Chem
from site_action import expand
from site_skeleton import Builder, _check_map, _parse, _shape, _transport

PAIR = ("001100010000000001110101100000", "001100010000000011011001000100")
PORTS = tuple(tuple(15 + j for j in ns) for ns in NEIGHBORS) + NEIGHBORS


def substitute(port_lists, r):
    """Simple cubic base in ordered port charts, all vertices assigned."""
    if type(r) is not int or r < 2:
        raise ValueError("at least two sites per block required")
    n = len(port_lists)
    if not n or any(
        len(row) != 3
        or len(set(row)) != 3
        or i in row
        or any(j < 0 or j >= n or i not in port_lists[j] for j in row)
        for i, row in enumerate(port_lists)
    ):
        raise ValueError("expected a simple cubic graph")
    b = Builder(["CH"] * (n * r))

    def new(k):
        return [b.atom() for _ in range(k)]

    def edge(x, y):
        b.path(x, y, 1)

    def tree(pair, start, width):
        if width == 1:
            for atom in pair:
                edge(atom, start)
            b.frames[start][1][:2] = pair
            return
        slots = [new(2), new(2), new(2)]
        for i in range(4):
            m = b.atom()
            for j, d in enumerate((i // 2, i % 2, (i // 2) ^ (i % 2))):
                edge(m, slots[j][d])
        for t in range(2):
            edge(pair[t], slots[0][t])
        tree(slots[1], start, width // 2)
        tree(slots[2], start + width // 2, width - width // 2)

    boundary = []
    for i in range(n):
        u, plus, minus = new(3), new(3), new(3)
        hubs = new(2)
        for k in range(3):
            edge(u[k], plus[k])
            edge(u[k], minus[k])
            edge(plus[k], minus[(k + 1) % 3])
            edge(plus[k], hubs[0])
            edge(minus[k], hubs[1])
        boundary.append(u)
        link = new(2)
        for hub, v in zip(hubs, link, strict=True):
            edge(hub, v)
        s = i * r
        tree(link, s, r)
        stop = s + r - (3 if r % 2 else 0)
        for j in range(s, stop, 2):
            edge(j, j + 1)
            b.frames[j][1][2] = j + 1
            b.frames[j + 1][1][2] = j
        if r % 2:
            v = b.atom()
            for j in range(stop, stop + 3):
                edge(v, j)
                b.frames[j][1][2] = v
    for i, row in enumerate(port_lists):
        for k, j in enumerate(row):
            if i < j:
                edge(boundary[i][k], boundary[j][port_lists[j].index(i)])
    return b


def base(n):
    """Unmodified cage, with one or both halves assigned."""
    if n not in (15, 30):
        raise ValueError("expected 15 or 30 signs")
    b = Builder(["CH"] * n)
    for _ in range(30 - n):
        b.atom()
    for i, row in enumerate(PORTS[:15]):
        for j in row:
            b.path(i, j, 1)
    for (_, p), ns in zip(b.frames, PORTS[:n], strict=True):
        p[:] = ns
    return b


def write_record(b, word):
    """Write, parse and check every edge and local parity against the chart."""
    if len(word) != len(b.sites) or set(word) - {"0", "1"}:
        raise ValueError("expected one sign bit per site")
    frames = [(k, c, tuple(p)) for k, (c, p) in zip(b.sites, b.frames, strict=True)]
    b.assign()
    for i, bit in enumerate(word):
        if bit == "1":
            b.mol.GetAtomWithIdx(i).InvertChirality()
    params = Chem.SmilesWriteParams()
    params.canonical = False
    params.cleanStereo = False
    text = Chem.MolToSmiles(b.mol, params)
    mol, parsed = _parse(text)
    order = json.loads(b.mol.GetProp("_smilesAtomOutputOrder"))
    if sorted(order) != list(range(mol.GetNumAtoms())):
        raise ArithmeticError("missing traversal")
    mapping = {a: i for i, a in enumerate(order)}
    _check_map(_shape(b.mol), _shape(mol), mapping)
    recovered = _transport(frames, parsed, mapping)
    indices = [abs(x) for x in recovered]
    if (
        sorted(indices) != list(range(1, len(parsed) + 1))
        or "".join(str(int(x < 0)) for x in recovered) != word
    ):
        raise ArithmeticError("stereo round trip failed")
    reference = [
        (k, (mapping[i],), tuple(mapping[v] for v in p)) for k, (i,), p in frames
    ]
    return text, indices, mol, reference


def audit(mol, reference, r, expected):
    """Recover the projected action and test the full even-flip kernel."""
    graph = igraph.Graph(
        n=mol.GetNumAtoms(),
        edges=[(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()],
    )
    if not graph.is_connected() or graph.bridges():
        raise ArithmeticError("disconnected graph or bridge")
    n = len(reference) // r
    colors = (
        None
        if r > 1 or n == 30
        else [
            int(a.GetIdx() in {i for _, (i,), _ in reference}) for a in mol.GetAtoms()
        ]
    )
    shape = _shape(mol)

    def induced(perm):
        _check_map(shape, shape, perm)
        return _transport(reference, reference, perm)

    projected = []
    for p in graph.automorphism_group(color=colors, sh="fl"):
        row = induced(p)
        image = []
        for i in range(n):
            block = row[i * r : (i + 1) * r]
            target = {(abs(j) - 1) // r for j in block}
            if len(target) != 1:
                raise ArithmeticError("site block split")
            image.append((1 + target.pop()) * (-1) ** sum(j < 0 for j in block))
        projected.append(tuple(image))
    if set(expand(n, projected, len(expected))) != set(expected):
        raise ArithmeticError("wrong induced action")
    # Individual colours only in this second pass. Restrict to maps
    # fixing all assigned carbon atoms, then take the binary sign rank.
    pointwise = [0] * graph.vcount()
    for j, (_, (a,), _) in enumerate(reference, 1):
        pointwise[a] = j
    rank = len(
        basis_of(
            sum(1 << i for i, j in enumerate(induced(p)) if j < 0)
            for p in graph.automorphism_group(color=pointwise, sh="fl")
        )
    )
    if rank != n * (r - 1):
        raise ArithmeticError("missing or extra independent flips")
    return {
        "heavy_atoms": graph.vcount(),
        "quaternary": graph.degree().count(4),
        "assigned": len(reference),
        "fixed_site_rank": rank,
        "projected_order": len(expected),
        "automorphisms": graph.count_automorphisms(color=colors),
    }


def example(r, side):
    if type(r) is not int or r <= 0 or side not in ("A", "B"):
        raise ValueError("expected a positive block width and A or B")
    word = PAIR[int(side == "B")]
    b = base(30) if r == 1 else substitute(PORTS, r)
    text, indices, mol, reference = write_record(
        b, "".join(bit + "0" * (r - 1) for bit in word)
    )
    result = audit(mol, reference, r, list(actions()))
    if r > 1 and result["heavy_atoms"] != 30 * (11 * r + 3 + r % 2):
        raise ArithmeticError("incorrect size")
    return {"block_width": r, "side": side, **result}, text, indices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("side", choices=["A", "B"])
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    report, text, indices = example(args.width, args.side)
    if args.export:
        args.export.mkdir(parents=True)
        (args.export / "record.smi").write_text(text + "\n", encoding="ascii")
        (args.export / "site-order.json").write_text(
            json.dumps(indices) + "\n", encoding="ascii"
        )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
