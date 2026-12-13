"""Count exact covers on a hydrocarbon ring with no fixed measured carbon.

Splice an odd number of identical anchor cycles. Recover the moving-site
action from bare carbon connectivity and the tags alone. The cost of the
binary search may still be exponential. Formal graph records only.
"""

import argparse
import json
import re
from math import gcd
from pathlib import Path

import igraph
from carbon_cover import _smiles, columns, encode, render
from exact_cover import read_cli_problem, verify
from frame_orbit import basis_of, bits, reduce_mask
from parity_trellis import minimum_xor
from rdkit import Chem


def parse(text):
    if not isinstance(text, str) or not re.fullmatch(
        r"(?:C|\[C@@?H\]|[0-9%()])+", text.strip()
    ):
        raise ValueError("expected carbon writer syntax")
    mol = Chem.MolFromSmiles(text.strip(), sanitize=False)
    if mol is None:
        raise ValueError("invalid SMILES")
    mol.UpdatePropertyCache(strict=True)
    adj = []
    tags = {}
    for i, a in enumerate(mol.GetAtoms()):
        if (
            a.GetAtomicNum() != 6
            or a.GetDegree() not in (2, 3)
            or a.GetTotalDegree() != 4
        ):
            raise ValueError("expected CH or CH2")
        adj.append([v.GetIdx() for v in a.GetNeighbors()])
        if a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED:
            if a.GetDegree() != 3 or i == 0:
                raise ValueError("expected non-root CH tags")
            tags[i] = int(a.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    if len(tags) != text.replace("@@", "@").count("@"):
        raise ValueError("missing tags")
    return adj, tags


def spine(adj, tags):
    """Walk from a gap through the ordered outputs, then the inputs."""
    links = {}
    for a, ns in enumerate(adj):
        if len(ns) != 3:
            continue
        row = []
        for x in ns:
            u, v, d = a, x, 1
            while len(adj[v]) == 2:
                s, t = adj[v]
                u, v = v, s if t == u else t
                d += 1
            row.append((d, v, x, u))
        links[a] = row
    starts = {a for a, row in links.items() if {6, 8} <= {e[0] for e in row}}
    if not starts:
        raise ValueError("missing anchor gap")
    origin = min(starts)

    def choose(u, k, prev=None):
        found = [e for e in links[u] if e[0] == k and e[2] != prev]
        if len(found) != 1:
            raise ValueError("ambiguous anchor")
        return found[0]

    prev = choose(origin, 8)[2]
    v = origin
    blocks = []
    seen = set()
    cut = None
    while v not in seen:
        seen.add(v)
        lengths = {e[0] for e in links[v]}
        if v in starts:
            blocks.append([])
        if 6 in lengths:
            blocks[-1].append(choose(v, 6)[1])
        else:
            choose(v, 5)
        if 8 in lengths and 5 in lengths:
            _, w, t, last = choose(v, 8, prev)
            cut = (v, t)
        else:
            _, w, _, last = choose(v, 7, prev)
        v, prev = w, last
    if (
        v != origin
        or not cut
        or len(blocks) != len(starts)
        or len({len(b) for b in blocks}) != 1
        or len(tags) != sum(map(len, blocks))
        or set(tags) != {u for b in blocks for u in b}
    ):
        raise ValueError("inconsistent anchor circuit or tags")
    return blocks, cut


def splice(rows, copies, words=None):
    if type(copies) is not int or copies < 3 or copies % 2 == 0:
        raise ValueError("expected an odd number of sections, at least three")
    if words is None:
        words = [0] * copies
    if len(words) != copies or any(
        type(x) is not int or x < 0 or x.bit_length() > len(rows) for x in words
    ):
        raise ValueError("wrong orientation masks")
    base, tags = parse(render(rows))
    (sites,), (u, v) = spine(base, tags)
    n = len(base)
    adj = [[x + j * n for x in ns] for j in range(copies) for ns in base]
    signs = {}
    for j, word in enumerate(words):
        a, b = j * n, (j + 1) % copies * n
        adj[a + u][base[u].index(v)] = b + v
        adj[b + v][base[v].index(u)] = a + u
        for i, s in enumerate(sites):
            signs[a + s] = tags[s] ^ ((word >> i) & 1)
    return _smiles(adj, signs)


def probe(text):
    """Prove the action on sites is cyclic with independent local flips."""
    return probe_graph(*parse(text))


def probe_graph(adj, tags):
    """As probe, given validated CH/CH2 adjacency and CH hands in row order."""
    blocks, _ = spine(adj, tags)
    n = len(blocks)
    if n < 3 or n % 2 == 0:
        raise ValueError("need an odd number of sections")
    width = len(blocks[0])
    graph = igraph.Graph(
        n=len(adj), edges=[(i, j) for i, row in enumerate(adj) for j in row if i < j]
    )
    if not graph.is_connected() or graph.bridges():
        raise ValueError("expected connected bridgeless graph")

    def masked(p, step):
        for j, block in enumerate(blocks):
            mask = 0
            for i, u in enumerate(block):
                v = blocks[(j + step) % n][i]
                if p[u] != v:
                    raise ValueError("nonrotational site permutation")
                a, b, c = [adj[v].index(p[x]) for x in adj[u]]
                if (a > b) ^ (b > c) ^ (a > c) ^ tags[u] ^ tags[v]:
                    mask |= 1 << i
            yield mask

    colors = [0] * len(adj)
    for i, v in enumerate((v for b in blocks for v in b), 1):
        colors[v] = i
    pivots = []
    projections = set()
    for p in graph.automorphism_group(color=colors, sh="fl"):
        masks = list(masked(p, 0))
        projections.update(masks)
        pivots.append(sum(x << (i * width) for i, x in enumerate(masks)))
    basis = basis_of(sorted(projections))
    if len(basis_of(pivots)) != len(basis) * n:
        raise ValueError("translations are coupled across sections")
    starts = {b[0]: j for j, b in enumerate(blocks)}
    stride = n
    identical = True
    for p in graph.automorphism_group(sh="fl"):
        step = starts.get(p[blocks[0][0]])
        if step is None:
            raise ValueError("invalid section movement")
        stride = gcd(step, stride)
        masks = list(masked(p, step))
        if any(reduce_mask(m, basis) for m in masks):
            identical = False
    if stride != 1:
        raise ValueError("missing rotations")
    checks = [1] * width
    for j, x in enumerate(basis):
        for i in bits(x):
            checks[i] |= 2 << j
    best = minimum_xor(checks, 1)
    return {
        "carbons": len(adj),
        "sites": n * width,
        "sections": n,
        "fixed_site_rank": len(basis) * n,
        "equivalent_sections": identical,
        "minimum_odd": best.cost if best else None,
        "minimum_products": n * best.count if best else 0,
        "minimum_product_orbits": best.count if best else 0,
        "example_in_section": list(best.selected) if best else None,
        "peak_states": best.peak_states if best else 0,
    }, basis


def infer(problem, model, copies, report, basis):
    """Decode a measured action in the ordered output chart of this model."""
    if (
        basis != basis_of(columns(model.rows))
        or not report["equivalent_sections"]
        or report["sections"] != copies
        or report["sites"] != copies * len(model.rows)
    ):
        raise ArithmeticError("unexpected signed action")
    k = model.threshold
    order = report["minimum_odd"]
    if order is not None and order < k:
        raise ArithmeticError("incidence lower bound violated")
    count = 0
    cover = None
    if order == k:
        count = report["minimum_product_orbits"]
        cover = sorted(
            {
                model.owners[i]
                for i in report["example_in_section"]
                if model.owners[i] >= 0
            }
        )
        verify(problem, {"cover": cover})
    return {
        **report,
        "threshold": k,
        "count": count,
        "cover": cover,
        "squared_distance_at_threshold": 4 * copies * count,
    }


def solve(problem, copies=3, export=None):
    model = encode(problem)
    text = splice(model.rows, copies)
    result = infer(problem, model, copies, *probe(text))
    if export:
        export.mkdir(parents=True)
        (export / "record.smi").write_text(text + "\n", encoding="ascii")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("problem", nargs="?", type=Path)
    choice.add_argument("--record", type=Path, help="read a spliced carbon record")
    parser.add_argument("--sections", type=int)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    try:
        if args.record:
            if args.export or args.sections is not None:
                parser.error("problem required for --sections and --export")
            result = probe(args.record.read_text(encoding="ascii"))[0]
        else:
            result = solve(
                read_cli_problem(args.problem),
                3 if args.sections is None else args.sections,
                args.export,
            )
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError, OSError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
