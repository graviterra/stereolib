"""Direct Burnside oracle for identical-metal cycles joined by three bridges per link.

Each gauge chooses a literal permutation of three tracks on every link.
For every dihedral site permutation, count its fixed frame assignments by
multiplying the explicitly tabulated permutations on the 30 octahedral frames
around its vertex cycles. The same count with the physical mirror inserted
gives the number of self-mirror configuration classes. No character table or
closed-form necklace count enters the oracle.
"""

from functools import partial
from itertools import product

from check_coupled_coordination_frames import MIRROR, O, P3, P6, compose


def local_maps():
    rep = {p: min(compose(p, g) for g in O) for p in P6}
    frames = sorted(set(rep.values()))
    index = {p: frames.index(f) for p, f in rep.items()}
    swap = [index[compose((3, 4, 5, 0, 1, 2), f)] for f in frames]
    mirror = [index[compose(f, MIRROR)] for f in frames]
    identity = tuple(range(30))
    transformations, steps = [], {}
    for reflection, spatial_mirror, a, b in product((False, True), (False, True), range(6), range(6)):
        labels = P3[a] + tuple(v+3 for v in P3[b])
        f = tuple(index[compose(labels, frame)] for frame in frames)
        if reflection:
            f = compose(swap, f)
        if spatial_mirror:
            f = compose(mirror, f)
        steps[reflection, spatial_mirror, a, b] = len(transformations)
        transformations.append(f)
    numbered = {f: i for i, f in enumerate(transformations)}
    assert len(numbered) == 144 and identity in numbered
    multiply = [[numbered[compose(a, b)] for b in transformations] for a in transformations]
    fixed = [sum(i == j for i, j in enumerate(f)) for f in transformations]
    return steps, multiply, fixed, numbered[identity]


def cycles(permutation):
    pending = set(range(len(permutation)))
    result = []
    while pending:
        current = min(pending)
        cycle = []
        while current in pending:
            pending.remove(current)
            cycle.append(current)
            current = permutation[current]
        result.append(cycle)
    return result


def fixed_orbits(k, offset, direction, hand, maps):
    steps, multiply, fixed, identity = maps
    vertex_cycles = cycles([(offset + direction*i) % k for i in range(k)])
    action = [[steps[direction == -1, hand, a, b] for b in range(6)] for a in range(6)]
    total = 0
    for gauge in product(range(6), repeat=k):
        choices = 1
        for cycle in vertex_cycles:
            accumulated = identity
            for i in cycle:
                local = action[gauge[i-1]][gauge[i]]
                accumulated = multiply[local][accumulated]
            choices *= fixed[accumulated]
            if not choices:
                break
        total += choices
    # Averaging over lifts of one dihedral element counts its fixed gauge orbits.
    count, remainder = divmod(total, 6**k)
    assert remainder == 0
    return count


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    maps = local_maps()
    expected = {3: (45, 9), 4: (133, 35), 5: (419, 43), 6: (1559, 165)}
    for k in expected:
        print(f"k={k}")
        result = []
        for hand in (False, True):
            counts = partial(fixed_orbits, k, hand=hand, maps=maps)
            rotations = [counts(i, 1) for i in range(k)]
            reflections = [counts(i, -1) for i in range(k)]
            n, remainder = divmod(sum(rotations) + sum(reflections), 2*k)
            assert remainder == 0
            result.append(n)
            print(f"  {'mirror' if hand else 'ordinary'}: rot={rotations}, ref={reflections}, mean={n}")
        configurations, achiral = result
        assert (configurations, achiral) == expected[k]
        assert (configurations-achiral) % 2 == 0
        print(f"  {configurations} total, {achiral} mirror-fixed, {(configurations-achiral)//2} enantiomer pairs")


if __name__ == "__main__":
    main()
