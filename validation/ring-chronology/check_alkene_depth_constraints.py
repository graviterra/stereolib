"""Exhaust finite registered depth records and verify witnesses, conflicts and pair ranges."""
import random
import sys
from itertools import combinations_with_replacement, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_depth_constraints import solve


def allowed(heights: tuple | list, edges: list) -> bool:
    return all(heights[v] - heights[u] in range(b-r, b+r+1, 2) for u, v, b, r in edges)


def certificate(edges: list, result: dict) -> None:
    cycle = result["cycle"]
    assert cycle
    path, parity, weight = [], 0, 0
    for i, sign in cycle:
        assert 0 <= i < len(edges) and sign in (-1, 1)
        u, v, b, r = edges[i]
        path.append((u, v) if sign == 1 else (v, u))
        parity += b - r
        weight += sign*b + r
    assert all(dest == following[0] for (_, dest), following in zip(path, path[1:] + path[:1]))
    assert len({u for u, _ in path}) == len(path)
    if result["conflict"] == "parity":
        assert parity % 2 == 1
    else:
        assert result["conflict"] == "bound" and weight < 0


def exhaustive_heights(n: int, edges: list) -> tuple[list, list]:
    """Anchor one vertex in each component; all others fit the path-length bound."""
    components = [{v} for v in range(n)]
    for u, v, _, _ in edges:
        merged = components[u] | components[v]
        for w in merged:
            components[w] = merged
    max_step = max((abs(b) + r for _, _, b, r in edges), default=0)
    candidates = []
    for i, component in enumerate(components):
        bound = (len(component) - 1) * max_step
        candidates.append([0] if i == min(component) else range(-bound, bound+1))
    return components, [h for h in product(*candidates) if allowed(h, edges)]


def check(n: int, edges: list) -> None:
    components, realizations = exhaustive_heights(n, edges)
    for pair in combinations_with_replacement(range(n), 2):
        u, v = pair
        for source, dest in {(u, v), (v, u)}:
            result = solve(n, edges, (source, dest))
            assert result["feasible"] == bool(realizations), (edges, pair, result)
            if not realizations:
                certificate(edges, result)
                continue
            assert allowed(result["heights"], edges)
            values = result["range"]
            if dest in components[source]:
                attainable = {h[dest] - h[source] for h in realizations}
                assert values["step"] == 2
                assert set(range(values["minimum"], values["maximum"]+1, 2)) == attainable
                assert (values["minimum"], values["maximum"]) == (min(attainable), max(attainable))
            else:
                assert values == {"minimum": None, "maximum": None, "step": 1}
                for diff in (-31, 0, 42):
                    fixed = [*edges, (source, dest, diff, 0)]
                    assert allowed(solve(n, fixed)["heights"], fixed)


def ring_closure() -> None:
    # Matched edge-on alkene shoulders and zero-depth spacers. In units of
    # twice the shoulder height a Z core contributes 0 and an E core ±1.
    for n in range(2, 9):
        for word in product("EZ", repeat=n):
            edges = [(i, (i+1) % n, 0, int(ch == "E")) for i, ch in enumerate(word)]
            result = solve(n, edges)
            feasible = word.count("E") % 2 == 0
            assert result["feasible"] == feasible
            if feasible:
                assert allowed(result["heights"], edges)
            else:
                certificate(edges, result)


def main() -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert solve(0, []) == {"feasible": True, "heights": []}
    for n, edges, query in (
        (-1, [], None), (2, [(0, 2, 0, 0)], None), (2, [(0, 1, 0, -1)], None),
        (2, [(0, 1, True, 0)], None), (2, [(0, 1, 1.0, 0)], None), (0, [], [0, 0]),
    ):
        try:
            solve(n, edges, query)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted invalid input: {(n, edges, query)}")
    huge = 10**100
    assert solve(2, [(1, 0, -huge, 3)], (0, 1))["range"] == {
        "minimum": huge-3, "maximum": huge+3, "step": 2}
    constraints = [(0, 1, 0, 0), (0, 1, 2, 2), (0, 1, 4, 0)]
    assert all(solve(2, local)["feasible"] for local in (constraints[:2], constraints[1:]))
    global_result = solve(2, constraints)
    assert global_result["conflict"] == "bound"
    certificate(constraints, global_result)
    # Every multigraph of up to three edges on two vertices from this signed
    # palette, including oriented loops, repeated edges and incompatible pins.
    palette = [(u, v, b, r) for u, v in product(range(2), repeat=2)
               for b, r in ((-1, 0), (0, 0), (0, 1), (1, 1))]
    for size in range(4):
        for edges in combinations_with_replacement(palette, size):
            check(2, list(edges))
    rng = random.Random(61029)
    for _ in range(100):
        edges = [(rng.randrange(4), rng.randrange(4), rng.randint(-2, 2), rng.randrange(3))
                 for _ in range(rng.randrange(7))]
        check(4, edges)
    ring_closure()
    print("Exact witnesses, oriented conflict cycles and remote ranges match anchored integer enumeration.")
    print("All indexed E/Z words on matched cycles of two through eight cores satisfy the closure criterion.")


if __name__ == "__main__":
    main()
