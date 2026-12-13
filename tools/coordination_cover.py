"""Encode indexed exact cover as one octahedral frame graph.

Each column is a pair of identical ordered polypyridyl ligands. Each
incidence uses one donor on each copy at opposite positions of a Co(III)
frame. The formal stereograph uses dative bonds. No placement, formation,
stability, counterions or CIP assignment are assumed. The graph reader
requires just the resulting SMILES. It receives no reversal permissions.
"""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

from branch_exact_cover import _chain, _prepare
from coordination_frames import proper_site_permutations
from exact_cover import read_cli_problem
from frame_orbit import action, analyze, bits
from parity_trellis import minimum_xor
from rdkit import Chem
from stereo_frame_smiles import _atom_frame


@dataclass(frozen=True)
class Network:
    rows: tuple[int, ...]
    chains: tuple[int, ...]
    threshold: int


def network(instance, triples=False):
    """Make just the target chain one vertex longer than in the even construction."""
    n, sets = _prepare(instance, triples)
    items = [1 << i for i in range(n)]
    target = items[:-2] + [items[-2] | items[-1]] if triples else [0, *items]
    rows = _chain(target, n)
    chains = [-1] * len(rows)
    offset = n + len(rows) - 1
    for i, mask in sets.items():
        path = [mask] if triples else _chain((1 << j for j in bits(mask)), offset)
        rows.extend(path)
        chains.extend([i] * len(path))
        offset += len(path) - 1
    return Network(tuple(rows), tuple(chains), len(target) + (n // 3 if triples else n))


def odd_check(rows):
    return minimum_xor([2 * mask + 1 for mask in rows], 1)


def _canonical(kind, ports):
    return min(tuple(ports[i] for i in perm) for perm in proper_site_permutations(kind))


def _atom(m, z, charge=0):
    a = Chem.Atom(z)
    a.SetFormalCharge(charge)
    return m.AddAtom(a)


def _append(m, previous, z):
    new = _atom(m, z)
    m.AddBond(previous, new, Chem.BondType.SINGLE)
    return new


def _ligand(m, serial, size):
    """F/Cl end caps fix direction. A binary ether sequence names the column."""
    last = _append(m, _atom(m, 9), 6)
    for digit in bin(serial + 1)[3:]:
        last = _append(m, last, 8 if digit == "1" else 6)
        last = _append(m, last, 6)
    donors = []
    for _ in range(size):
        # Successive 2,6-disubstituted pyridines have two-carbon linkers.
        ring = [_atom(m, z) for z in (7, 6, 6, 6, 6, 6)]
        for a, b in zip(ring, ring[1:] + ring[:1], strict=True):
            m.AddBond(a, b, Chem.BondType.AROMATIC)
        m.AddBond(last, ring[1], Chem.BondType.SINGLE)
        donors.append(ring[0])
        last = _append(m, _append(m, ring[-1], 6), 6)
    _append(m, last, 17)
    return donors


def molecule(rows, hands=0, retain=None):
    """One cobalt per row with up to three pairs of opposed donors.

    'hands' is relative to the constructed order of ligand copies, independent
    of SMILES traversal. Clearing a tag removes all geometry there.
    """
    if not rows or any(type(r) is not int or r <= 0 or r.bit_count() > 3 for r in rows):
        raise ValueError("use rows of one to three distinct columns")
    if type(hands) is not int or hands < 0 or hands.bit_length() > len(rows):
        raise ValueError("invalid hand mask")
    if retain is None:
        retain = (1 << len(rows)) - 1
    if type(retain) is not int or retain < 0 or retain.bit_length() > len(rows):
        raise ValueError("invalid frame mask")
    m = Chem.RWMol()
    centers = [_atom(m, 27, 3) for _ in rows]
    axes = [[] for _ in rows]
    for j in sorted(set().union(*(bits(r) for r in rows))):
        group = [i for i, row in enumerate(rows) if row >> j & 1]
        for i, a, b in zip(
            group, _ligand(m, j, len(group)), _ligand(m, j, len(group)), strict=True
        ):
            axes[i].append((a, b))
    for i, center in enumerate(centers):
        for z, w in ((9, 17), (35, 53))[: 3 - len(axes[i])]:
            axes[i].append((_atom(m, z, -1), _atom(m, w, -1)))
        (a, b), (c, d), (e, f) = axes[i]
        if hands >> i & 1:
            a, b = b, a
        ports = (a, c, e, d, f, b)
        for v in ports:
            m.AddBond(v, center, Chem.BondType.DATIVE)
        if retain >> i & 1:
            m.GetAtomWithIdx(center).SetNoImplicit(True)
            _atom_frame(m, "OH", center, _canonical("OH", ports))
    Chem.SanitizeMol(m)
    return m.GetMol()


def render(rows, hands=0, retain=None):
    m = molecule(rows, hands, retain)
    return Chem.MolToSmiles(m, canonical=False, isomericSmiles=True)


def solve(instance, triples=False):
    model = network(instance, triples)
    answer = odd_check(model.rows)
    count = 0
    witness = None
    if answer is not None:
        if answer.cost < model.threshold:
            raise ArithmeticError("odd coverage bound violated")
        if answer.cost == model.threshold:
            count = answer.count
            witness = sorted(
                {model.chains[i] for i in answer.selected if model.chains[i] >= 0}
            )
    return model, {
        "centers": len(model.rows),
        "threshold": model.threshold,
        "count": count,
        "cover": witness,
        "minimum_odd": None if answer is None else answer.cost,
        "minimum_count": 0 if answer is None else answer.count,
        "minimum_rows": None if answer is None else answer.selected,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--triples", action="store_true")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--encode-only", action="store_true")
    args = parser.parse_args()
    if args.encode_only and not args.export:
        parser.error("--encode-only requires --export")
    try:
        data = read_cli_problem(args.instance)
        if args.encode_only:
            model = network(data, args.triples)
            result = {"centers": len(model.rows), "threshold": model.threshold}
        else:
            model, result = solve(data, args.triples)
        text = render(model.rows)
        if args.export:
            args.export.mkdir(parents=True, exist_ok=True)
            (args.export / "record.smi").write_text(text + "\n", encoding="ascii")
            (args.export / "mirror.smi").write_text(
                render(model.rows, (1 << len(model.rows)) - 1) + "\n", encoding="ascii"
            )
        if not args.encode_only:
            detected = analyze(action(text))
            if (
                detected["sites"] != len(model.rows)
                or detected["site_permutations"]
                or detected["first_odd_moment"] != result["minimum_odd"]
                or detected["minimum_count"] != result["minimum_count"]
            ):
                raise ArithmeticError("independent molecular readback disagrees")
            result["molecular_readback"] = detected
        print(json.dumps(result, indent=2))
    except (OSError, RuntimeError, ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
