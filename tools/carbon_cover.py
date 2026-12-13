"""Count indexed exact covers using a single all-carbon stereograph.

Compile a binary flip matrix into a bridgeless network of CH and CH2
vertices. Recover the action from uncoloured carbon automorphisms and
count shortest odd dependencies. A uniform family of k-sets on q*k items
needs just q + [q even] readings per cover.

Records describe local tetrahedral orders, with other CH sites unspecified.
No claim about embeddings or stability. Read the tags as stated. The
construction is polynomial. The subsequent search can be exponential.
"""

import argparse
import json
import re
from dataclasses import dataclass
from math import gcd
from pathlib import Path

import igraph
from exact_cover import masks, read_cli_problem, verify
from frame_orbit import basis_of, bits
from parity_trellis import minimum_xor
from rdkit import Chem


@dataclass(frozen=True)
class Model:
    rows: tuple[int, ...]
    owners: tuple[int, ...]
    threshold: int


def columns(rows):
    """Transpose a list of bit masks, skipping unused bits."""
    matrix = {}
    for i, row in enumerate(rows):
        for j in bits(row):
            matrix[j] = matrix.get(j, 0) | (1 << i)
    return tuple(matrix[j] for j in sorted(matrix))


def encode(instance):
    n, masks_in = masks(instance)
    # An empty candidate becomes a take/skip pair on a private item.
    sets = []
    for i, mask in enumerate(masks_in):
        if mask:
            sets.append((i, mask))
        else:
            sets.extend([(i, 1 << n), (-1, 1 << n)])
            n += 1
    if n == 0:
        n, sets = 1, [(-1, 1)]
    scale = gcd(n, *(mask.bit_count() for _, mask in sets))
    q = n // scale
    rows, owners = [], []
    # Bits 0..n-2 check adjacent item parities. Bit n-1 checks
    # total weight parity versus q times the first item parity t.
    # Bit n pins the extra site, when present, to t.
    for i, mask in sets:
        weight = mask.bit_count() // scale
        check = (mask ^ (mask >> 1)) & ((1 << (n - 1)) - 1)
        check |= ((weight ^ (q & mask)) & 1) << (n - 1)
        if q % 2 == 0:
            check |= (mask & 1) << n
        start = len(rows)
        for j in range(weight):
            # Every private link forces its two endpoints to agree.
            link = n + 1 + start + j
            rows.append(
                (check if j == 0 else 1 << (link - 1))
                | (1 << link if j + 1 < weight else 0)
            )
            owners.append(i)
    if q % 2 == 0:
        rows.append(1 << n)
        owners.append(-1)
    if not rows:
        # Nonempty universe, no candidates. A freely reversible terminal.
        rows, owners = [1], [-1]
    return Model(tuple(rows), tuple(owners), q + int(q % 2 == 0))


def _occurrences(rows):
    if not rows or any(type(r) is not int or r < 0 for r in rows):
        raise ValueError("expected a nonempty list of nonnegative bit masks")
    # A zero row gets two distinct taps on the same track pair.
    return [tuple(bits(r)) or (0, 0) for r in rows]


def _smiles(adj, tags):
    """Depth-first carbon traversal. RDKit supports %(N) through five digits."""
    parent = {}
    children = [[] for _ in adj]
    stack = [(0, None)]
    while stack:
        i, p = stack.pop()
        if i in parent:
            continue
        parent[i] = p
        if p is not None:
            children[p].append(i)
        stack.extend((j, i) for j in reversed(adj[i]) if j not in parent)
    spare, opened = [], {}
    label = 0
    text = []
    todo = [0]
    while todo:
        i = todo.pop()
        if isinstance(i, str):
            text.append(i)
            continue
        rings = [j for j in adj[i] if j != parent[i] and parent[j] != i]
        if i in tags:
            # Anchor is the root, so H is the last port on every output.
            order = [parent[i], *rings, *children[i]]
            a, b, c = (adj[i].index(j) for j in order)
            flip = (a > b) ^ (b > c) ^ (a > c)
            text.append("[C@@H]" if tags[i] ^ flip else "[C@H]")
        else:
            text.append("C")
        closed = []
        for j in rings:
            if (j, i) in opened:
                k = opened.pop((j, i))
                closed.append(k)
            else:
                if not spare:
                    label += 1
                    if label > 99999:
                        raise ValueError("more than 99999 simultaneous SMILES closures")
                    spare.append(label)
                k = opened[i, j] = spare.pop()
            text.append(str(k) if k < 10 else f"%{k}" if k < 100 else f"%({k})")
        spare.extend(closed)
        if children[i]:
            todo.append(children[i][-1])
            for j in reversed(children[i][:-1]):
                todo.extend((")", j, "("))
    return "".join(text)


def render(rows, hands=0):
    """Realize the column space of any binary matrix on ordered CH sites.

    The six sockets and four internal vertices per gate form the cubic
    Cai–Fürer–Immerman parity gadget. Path lengths count single bonds.
    """
    uses = _occurrences(rows)
    if type(hands) is not int or hands < 0 or hands.bit_length() > len(rows):
        raise ValueError("invalid orientation mask")
    adj, tags = [], {}

    def carbon():
        adj.append([])
        return len(adj) - 1

    def edge(a, b):
        adj[a].append(b)
        adj[b].append(a)

    def path(u, v, length):
        for _ in range(length - 1):
            w = carbon()
            edge(u, w)
            u = w
        edge(u, v)

    def wire(pair, ends):
        for a, b in zip(pair, ends, strict=True):
            path(a, b, 4)

    def gate(left, right):
        pairs = [(carbon(), carbon()) for _ in range(3)]
        for word in (0, 3, 5, 6):
            middle = carbon()
            for k, pair in enumerate(pairs):
                path(middle, pair[(word >> k) & 1], 1)
        wire(left, pairs[0])
        wire(right, pairs[1])
        return pairs[2]

    inputs = sorted(set().union(*uses))
    anchors = [carbon() for _ in range(len(inputs) + len(rows))]
    for i, a in enumerate(anchors):
        path(anchors[i - 1], a, 8 if i == len(inputs) else 7)
    tracks = {}
    for j, a in zip(inputs, anchors[: len(inputs)], strict=True):
        hub = carbon()
        path(a, hub, 5)
        tracks[j] = hub, hub

    def tap(j):
        u, v = tracks[j]
        x, y = carbon(), carbon()
        path(u, x, 2)
        path(v, y, 2)
        tracks[j] = x, y
        return x, y

    for i, row in enumerate(uses):
        out = tap(row[0])
        for j in row[1:]:
            out = gate(out, tap(j))
        site = carbon()
        path(anchors[len(inputs) + i], site, 6)
        wire(out, (site, site))
        tags[site] = (hands >> i) & 1
    for x, y in tracks.values():
        path(x, y, 3)
    return _smiles(adj, tags)


def _terminals(g):
    """Find output order from carbon path lengths alone, including two anchors."""
    paths = {}
    for i, degree in enumerate(g.degree()):
        if degree != 3:
            continue
        paths[i] = []
        for j in g.neighbors(i):
            a, b, length = i, j, 1
            while g.degree(b) == 2:
                c, d = g.neighbors(b)
                a, b, length = b, (c if a == d else d), length + 1
            paths[i].append((length, b))

    def one(i, length):
        candidates = [b for k, b in paths[i] if k == length]
        if len(candidates) != 1:
            raise ValueError("ambiguous spine or attachment")
        return candidates[0]

    ends = [i for i, edges in paths.items() if any(k == 8 for k, _ in edges)]
    if len(ends) != 2:
        raise ValueError("missing unique oriented spine gap")
    prev, cur = sorted(ends, key=lambda i: sorted(k for k, _ in paths[i]))
    one(prev, 5)
    one(cur, 6)
    sites = []
    while any(k == 6 for k, _ in paths[cur]):
        sites.append(one(cur, 6))
        nxt = [b for k, b in paths[cur] if k == 7 and (b != prev or len(sites) == 1)]
        if len(nxt) != 1 or len(sites) > len(paths):
            raise ValueError("invalid output order")
        prev, cur = cur, nxt[0]
    return sites


def read(text):
    """Read the writer's restricted alphabet, with no vertex colours for the action."""
    if not isinstance(text, str) or not re.fullmatch(
        r"(?:C|\[C@@?H\]|[0-9%()])+", text.strip()
    ):
        raise ValueError("expected a single carbon record in the writer's notation")
    text = text.strip()
    mol = Chem.MolFromSmiles(text, sanitize=False)
    if mol is None:
        raise ValueError("invalid SMILES")
    mol.UpdatePropertyCache(strict=True)
    if any(
        a.GetAtomicNum() != 6
        or a.GetIsotope()
        or a.GetFormalCharge()
        or a.GetNumRadicalElectrons()
        or a.GetDegree() not in (2, 3)
        or a.GetTotalDegree() != 4
        for a in mol.GetAtoms()
    ) or any(b.GetBondType() != Chem.BondType.SINGLE for b in mol.GetBonds()):
        raise ValueError("expected only unlabelled CH and CH2")
    g = igraph.Graph(
        n=mol.GetNumAtoms(),
        edges=[(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()],
    )
    if not g.is_connected() or g.bridges():
        raise ValueError("carbon skeleton must be connected and bridgeless")
    sites = _terminals(g)
    tags = {
        a.GetIdx()
        for a in mol.GetAtoms()
        if a.GetChiralTag()
        in (Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
    }
    if tags != set(sites) or len(tags) != len(sites):
        raise ValueError("tetrahedral sites disagree with the spine")
    flips = []
    for perm in g.automorphism_group(sh="fl"):
        mask = 0
        for i, site in enumerate(sites):
            if perm[site] != site:
                raise ValueError("an output site moved")
            a, b, c = [perm[u] for u in g.neighbors(site)]
            if (a > b) ^ (b > c) ^ (a > c):
                mask |= 1 << i
        flips.append(mask)
    return g.vcount(), len(sites), basis_of(flips)


def probe(text):
    """Return the minimum odd product, using the serialized graph alone."""
    carbons, sites, basis = read(text)
    checks = [1] * sites
    for j, vector in enumerate(basis):
        for i in bits(vector):
            checks[i] |= 2 << j
    answer = minimum_xor(checks, 1)
    return {
        "carbons": carbons,
        "sites": sites,
        "rank": len(basis),
        "minimum_odd": answer.cost if answer else None,
        "minimum_count": answer.count if answer else 0,
        "product": list(answer.selected) if answer else None,
        "peak_states": answer.peak_states if answer else 0,
    }, basis


def solve(instance, *, paired=False, export=None, encode_only=False):
    model = encode(instance)
    copies = 2 if paired else 1
    rows = tuple(r for r in model.rows for _ in range(copies))
    text = render(rows)
    if export:
        export.mkdir(parents=True)
        (export / "record.smi").write_text(text + "\n", encoding="ascii")
        (export / "mirror.smi").write_text(
            render(rows, (1 << len(rows)) - 1) + "\n", encoding="ascii"
        )
    info = {"sites": len(rows), "threshold": model.threshold, "copies": copies}
    if encode_only:
        return info
    detected, basis = probe(text)
    if detected["sites"] != len(rows) or basis_of(columns(rows)) != basis:
        raise ArithmeticError("molecular flip space differs from supplied matrix")
    k = model.threshold
    order = detected["minimum_odd"]
    if order is not None and order < k:
        raise ArithmeticError("incidence lower bound violated")
    count, witness = 0, None
    if order == k:
        count, remainder = divmod(detected["minimum_count"], copies**k)
        if remainder:
            raise ArithmeticError("incorrect multiplicity")
        witness = sorted(
            {
                model.owners[i // copies]
                for i in detected["product"]
                if model.owners[i // copies] >= 0
            }
        )
        verify(instance, {"cover": witness})
    return {
        **info,
        **detected,
        "squared_distance_at_threshold": 4 * count * copies**k,
        "count": count,
        "cover": witness,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("problem", type=Path, nargs="?")
    src.add_argument("--record", type=Path, help="read an exported carbon record alone")
    parser.add_argument(
        "--paired",
        action="store_true",
        help="make each individual inversion observable",
    )
    parser.add_argument("--export", type=Path, help="new directory for both records")
    parser.add_argument("--encode-only", action="store_true")
    args = parser.parse_args()
    if args.encode_only and not args.export:
        parser.error("--encode-only needs --export")
    try:
        if args.record:
            if args.paired or args.export:
                parser.error("--paired and --export require an exact-cover problem")
            print(
                json.dumps(probe(args.record.read_text(encoding="ascii"))[0], indent=2)
            )
            return
        print(
            json.dumps(
                solve(
                    read_cli_problem(args.problem),
                    paired=args.paired,
                    export=args.export,
                    encode_only=args.encode_only,
                ),
                indent=2,
            )
        )
    except (OSError, ArithmeticError, RuntimeError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
