"""Derive the four transfer tables and check all rotations and axis types.

The direct orbital oracle permutes each of the 30 local frames for every gauge.
The character calculation separately uses the three real irreps of S3.
"""
from itertools import product
from math import gcd
from pathlib import Path
import sys

from check_coordination_necklace_oracle import fixed_orbits, local_maps
from check_coupled_coordination_frames import MIRROR, O, P3, P6, compose

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from coordination_necklace_counts import _indexed, _indexed_fixed_by_mirror, _reflection, counts


def character(g):
    fixed = sum(i == j for i, j in enumerate(g))
    return (1, -1 if fixed == 1 else 1, fixed-1)


def transfer():
    reduce = {p: min(compose(p, r) for r in O) for p in P6}
    frames = sorted(set(reduce.values()))
    swap = (3,4,5,0,1,2)
    for reflected, mirrored in product((False, True), repeat=2):
        matrix = [[0]*3 for _ in range(3)]
        diagonal = [0]*3
        for g,h in product(P3, repeat=2):
            p = g + tuple(3+i for i in h)
            if reflected:
                p = compose(p, swap)
            fixed = sum(reduce[compose(p, compose(f, MIRROR) if mirrored else f)] == f for f in frames)
            for i in range(3):
                diagonal[i] += fixed*character(compose(g,h))[i]
                for j in range(3):
                    matrix[i][j] += fixed*character(g)[i]*character(h)[j]
        if reflected:
            expect = [2,0,0] if mirrored else [2,2,4]
            assert diagonal == [36*x for x in expect]
        else:
            expect = [[2,-1,1],[-1,0,-1],[1,-1,0]] if mirrored else [[2,1,1],[1,2,1],[1,1,4]]
            assert matrix == [[36*x for x in row] for row in expect]


def main():
    transfer()
    maps = local_maps()
    for n in range(3, 7):
        traces = {}
        for s, step in product(range(n), (1,-1)):
            d = gcd(s,n)
            want = (_indexed(d), _indexed_fixed_by_mirror(d) if n//d % 2 else _indexed(d))
            if step < 0:
                want = _reflection(n,s)
            got = tuple(fixed_orbits(n,s,step,twist,maps) for twist in (False,True))
            assert got == want
            traces[s,step] = got
        for colors in product("AB", repeat=n):
            subgroup = [v for (s,step),v in traces.items()
                        if all(colors[i] == colors[(s+step*i)%n] for i in range(n))]
            result = counts(n, colors)
            assert result["colour_preserving_cycle_symmetries"] == len(subgroup)
            for i, field in enumerate(("classes","mirror_fixed")):
                assert result[field]*len(subgroup) == sum(t[i] for t in subgroup)
    print("All four local character tables reproduced. Every rotation, reversal and mirror twist")
    print("through six sites agrees with the direct oracle, including all 120 binary colour words.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
