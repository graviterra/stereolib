"""Construct changes of local hands by separator reflections.

The blocks classify all sign functions invariant under every common-view
comparison of algebraically generic inputs. At fixed coordinates the
sequences certify the stated flips. Special inputs can admit other moves.
Each step uses its own direction. Supply Cartesian coordinates for metric
reflections. Large integers above 2000 bits are written as signed 0x strings.
No steric or energy test is imposed.
"""

import argparse
import json
from pathlib import Path

from atom_distance_panels import adjacency, bond_graph, demands, neighbours, order
from exact_cover import read_json
from hand_distance_panels import groups, site_mask
from stereo_all_views import ZERO, Framework, bits, canonical, cross, dot, sub


class Reflections:
    def __init__(self, data):
        if type(data) is not dict:
            raise ValueError("expected framework or graph")
        graph = data.copy()
        extra = graph.pop("known", [])
        self.fw = None
        if "xyz" in graph:
            fw = Framework(graph)
            self.fw = fw
            adj = adjacency(len(fw.xyz), fw.edges)
            self.marked = fw.site_mask
        else:
            sites = graph.pop("sites", None)
            adj = bond_graph(graph)
            order(adj)
            eligible = sum(1 << i for i, a in enumerate(adj) if a.bit_count() >= 3)
            self.marked = eligible if sites is None else site_mask(sites, len(adj))
            if self.marked & ~eligible:
                raise ValueError("expected sites with at least three neighbours")
        self.n = len(adj)
        known = adjacency(self.n, extra)
        self.known = extra
        full = (1 << self.n) - 1
        # One cut for each different mask. Include the opposite reflection.
        self.moves = {}
        if self.marked:
            self.moves[self.marked] = (full, 0)
        for req in demands(adj):
            left = req.shore
            right = req.targets & ~neighbours(known, left)
            sep = full ^ left ^ right
            if not right or sep.bit_count() > 3:
                continue
            for shore in (left, right):
                changes = self.marked & (shore | neighbours(adj, shore))
                if changes:
                    self.moves.setdefault(changes, (shore, sep))
        self.blocks = groups(self.marked, self.moves)
        self.basis = {}
        for move in self.moves:
            mask = move
            steps = {move}
            while mask:
                pivot = mask.bit_length()
                if pivot not in self.basis:
                    self.basis[pivot] = (mask, steps)
                    break
                other, source = self.basis[pivot]
                mask ^= other
                steps ^= source
        if len(self.basis) != len(self.blocks):
            raise ArithmeticError("cut generators fail to span their blocks")

    def plan(self, indices):
        """Use at most two steps when possible, else a binary basis."""
        goal = site_mask(indices, self.n)
        if goal & ~self.marked:
            raise ValueError("unmarked site requested")
        if not goal:
            return []
        if goal in self.moves:
            return [goal]
        for move in self.moves:
            if move ^ goal in self.moves:
                return [move, move ^ goal]
        steps = set()
        while goal:
            item = self.basis.get(goal.bit_length())
            if item is None:
                return None
            other, source = item
            goal ^= other
            steps ^= source
        return sorted(steps)

    def execute(self, indices):
        plan = self.plan(indices)
        result = {
            "blocks": self.blocks,
            "independent_flips": len(self.blocks),
            "reachable_by_separator_reflections": plan is not None,
        }
        if plan is None:
            return result
        xyz = self.fw.xyz if self.fw is not None else None
        denom = 1
        result["steps"] = []
        for move in plan:
            side, cut = self.moves[move]
            row = {
                "shore": list(bits(side)),
                "separator": list(bits(cut)),
                "flips": list(bits(move)),
            }
            if xyz is not None:
                axis, level = plane(xyz, cut)
                row["axis"] = axis
                row["level_numerator"] = level
                row["level_denominator"] = denom
                xyz, denom = reflect(xyz, denom, side, axis, level)
            result["steps"].append(row)
        if xyz is not None:
            result["xyz_numerators"] = xyz
            result["denominator"] = denom
        return result


def plane(xyz, cut):
    points = [xyz[i] for i in bits(cut)]
    origin = points[0] if points else ZERO
    u = next((sub(p, origin) for p in points if p != origin), None)
    if u is None:
        a = (0, 0, 1)
    else:
        a = next(
            (v for v in (cross(u, sub(p, origin)) for p in points) if v != ZERO), ZERO
        )
        if a == ZERO:
            a = cross(u, (1, 0, 0) if u[1] or u[2] else (0, 1, 0))
        a = canonical(a)
    return a, dot(a, origin)


def reflect(xyz, denom, side, axis, level):
    q = dot(axis, axis)
    after = []
    for i, p in enumerate(xyz):
        step = 2 * (dot(p, axis) - level) if side >> i & 1 else 0
        after.append(tuple(q * x - step * y for x, y in zip(p, axis, strict=True)))
    return after, denom * q


def json_safe(obj):
    """Bypass decimal conversion limits without changing process settings."""
    if type(obj) is int and obj.bit_length() > 2000:
        return hex(obj)
    if isinstance(obj, (tuple, list)):
        return [json_safe(x) for x in obj]
    if isinstance(obj, dict):
        return {k: json_safe(x) for k, x in obj.items()}
    return obj


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--flip", nargs="*", type=int, default=[])
    opts = parser.parse_args()
    print(
        json.dumps(
            json_safe(Reflections(read_json(opts.input)).execute(opts.flip)), indent=2
        )
    )
