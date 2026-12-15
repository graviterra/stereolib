#!/usr/bin/env python3
"""Export one exact C14H28 placement from Universal.NoCover, without running Lean."""

import argparse
import json
import math
import re
from collections.abc import Iterable
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from typing import TypedDict

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "TetraStereo/Combinatorics/UniversalNoCover.lean"
OUTPUT = ROOT / "output/six-vertex-manuscript/universal-geometry/geometry"
# UniversalNoCoverCaps.ray14 in order qa, qb, qc, fourth.
RAYS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))

Coord = tuple[int, int, int]
Pair = tuple[str, str]


class Minimum(TypedDict):
    pm2_numerator: int
    pm2_denominator: int
    attained_by: Pair
    pairs_checked: int


def read_ring(source: Path) -> list[Coord]:
    text = source.read_text(encoding="utf-8")
    matches = re.findall(
        r"^def ring14 : Fin 14 → P := !\[([^\]]*)\]$", text, re.MULTILINE
    )
    triple = r"\((-?[0-9]+),(-?[0-9]+),(-?[0-9]+)\)"
    if len(matches) != 1 or not re.fullmatch(
        triple + r"(?:,\s*" + triple + "){13}", matches[0]
    ):
        raise ValueError("Expected one literal ring14 array with 14 integer triples")
    return [(int(x), int(y), int(z)) for x, y, z in re.findall(triple, matches[0])]


def gap3(p: Coord, q: Coord) -> int:
    """Three times the squared distance in pm², computed exactly."""
    return sum((x - y) ** 2 for x, y in zip(p, q, strict=True))


def offset(p: Coord, ray: Coord, k: int) -> Coord:
    return p[0] + k * ray[0], p[1] + k * ray[1], p[2] + k * ray[2]


def geometry() -> tuple[dict[str, Coord], list[Pair], dict[str, Minimum]]:
    ring = read_ring(SOURCE)
    carbons = [f"C{i}" for i in range(14)]
    xyz = {
        label: offset((0, 0, 0), q, 154) for label, q in zip(carbons, ring, strict=True)
    }
    cycle = list(zip(carbons, carbons[1:] + carbons[:1], strict=True))
    edges = {frozenset(pair) for pair in cycle}
    found = {
        frozenset((a, b))
        for a, b in combinations(carbons, 2)
        if gap3(xyz[a], xyz[b]) == 3 * 154**2
    }
    if len(set(ring)) != 14 or found != edges:
        raise ValueError("Carbon contacts do not give the 14-cycle")

    parents = {}
    for i, label in enumerate(carbons):
        sign = 1 if i % 2 == 0 else -1
        filled = set()
        for k, ray in enumerate(RAYS):
            target = offset(ring[i], ray, sign)
            if target in ring:
                filled.add(ring.index(target))
                continue
            h = f"H{i}.{k}"
            parents[h] = label
            xyz[h] = offset(xyz[label], ray, 109 * sign)
        if filled != {(i - 1) % 14, (i + 1) % 14}:
            raise ValueError(f"Invalid tetrahedral shell at {label}")
    if len(set(xyz.values())) != 42 or any(
        gap3(xyz[h], xyz[c]) != 3 * 109**2 for h, c in parents.items()
    ):
        raise ValueError("Invalid hydrogen placement")

    # UniversalNoCoverGaps.lower and .attained, excluding bonds and same-parent HH.
    def minimum(
        pairs: Iterable[Pair], expected: Fraction | int, witness: Pair
    ) -> Minimum:
        gaps = {pair: gap3(xyz[pair[0]], xyz[pair[1]]) for pair in pairs}
        value = Fraction(min(gaps.values()), 3)
        if value != expected or gaps.get(witness) != 3 * expected:
            raise ValueError(f"Contact certificate mismatch for {witness}")
        return {
            "pm2_numerator": value.numerator,
            "pm2_denominator": value.denominator,
            "attained_by": witness,
            "pairs_checked": len(gaps),
        }

    cc = (pair for pair in combinations(carbons, 2) if frozenset(pair) not in edges)
    ch = ((c, h) for c, h in product(carbons, parents) if c != parents[h])
    hh = ((h, k) for h, k in combinations(parents, 2) if parents[h] != parents[k])
    minima = {
        "nonbonded_CC": minimum(cc, Fraction(189728, 3), ("C0", "C2")),
        "nonparent_CH": minimum(ch, Fraction(140363, 3), ("C1", "H0.1")),
        "different_parent_HH": minimum(hh, 35656, ("H1.3", "H12.0")),
    }
    return xyz, cycle + [(c, h) for h, c in parents.items()], minima


def export(out: Path) -> None:
    xyz, bonds, minima = geometry()
    name = "Cyclotetradecane C14H28 - Universal.NoCover.ring14"
    data = {
        "name": name,
        "source": SOURCE.relative_to(ROOT).as_posix(),
        "labels": "C<i> and H<i>.<k> use the zero-based carbon i and ray k from Lean",
        "coordinate_unit": "pm / sqrt(3)",
        "angstrom_scale": "1 / (100 * sqrt(3))",
        "atoms": [{"label": a, "element": a[0], "xyz": p} for a, p in xyz.items()],
        "single_bonds": bonds,
        "contact_minima": minima,
    }
    indices = {a: i for i, a in enumerate(xyz, 1)}
    sdf = [
        name,
        "  TetraStr          3D",
        "Coordinates in angstroms, rounded to 4 decimals",
        f"{len(xyz):3d}{len(bonds):3d}  0  0  0  0            999 V2000",
    ]
    lines = [str(len(xyz)), name + " (angstroms)"]
    for a, p in xyz.items():
        q = [x / (100 * math.sqrt(3)) for x in p]
        lines.append(a[0] + " " + " ".join(f"{x:.12f}" for x in q))
        sdf.append(
            "".join(f"{x:10.4f}" for x in q)
            + f" {a[0]:<3} 0  0  0  0  0  0  0  0  0  0  0  0"
        )
    sdf.extend(f"{indices[a]:3d}{indices[b]:3d}  1  0" for a, b in bonds)
    sdf.extend(["M  END", "$$$$"])
    out.mkdir(parents=True, exist_ok=True)
    for suffix, text in (
        ("sdf", "\n".join(sdf)),
        ("xyz", "\n".join(lines)),
        ("json", json.dumps(data, indent=2)),
    ):
        (out / f"cyclotetradecane.{suffix}").write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUTPUT)
    export(parser.parse_args().out)
