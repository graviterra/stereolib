"""Directly test profile representatives and assemble the height-three lookup."""

import argparse
import gzip
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_class_first_ring_forks import inspect_case
from check_class_profile_ring_forks import profile
from check_nested_twin_forks import molecule, term


def groups():
    classes = defaultdict(list)
    for bits in product((0, 1), repeat=8):
        classes[profile(bits)].append("".join(map(str, bits)))
    return tuple(tuple(group) for group in classes.values())


def controls(classes):
    rng = Random(9013)
    for i, j in combinations(range(len(classes)), 2):
        a, b = classes[i], classes[j]
        # Choose these controls once per unordered profile pair. Interchanging
        # the same two words tests reversal without changing the physical inputs.
        for x, y in ((a[0], b[0]), (rng.choice(a[1:]), rng.choice(b[1:]))):
            yield x, y
            yield y, x


def measure(words):
    u, v = words
    a, b = (tuple(map(int, w)) for w in words)
    out = StringIO()
    name = f"w{u}-w{v}"
    rule, sphere, answer, actual, _ = inspect_case(
        name, molecule(term(a), term(b)), out
    )
    assert (rule, answer) == ("4a", actual) and actual in ("E", "Z"), (
        name,
        rule,
        sphere,
        answer,
        actual,
    )
    return out.getvalue()


def emit_frames(dest, workers):
    cases = list(controls(groups()))
    assert len(set(cases)) == len(cases) == 840
    with dest.open("w") as out:
        if workers == 1:
            out.writelines(map(measure, cases))
        else:
            with ProcessPoolExecutor(workers) as pool:
                out.writelines(pool.map(measure, cases, chunksize=4))
    print(
        "840 direct public/RDKit Rule 4a readings including 420 representative orientations."
    )


def trace_records(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as records:
        result = {}
        for row in records:
            name, ext, ring, letter = row.rstrip("\n").split("\t")
            u, v = name.split("-")
            assert len(u) == len(v) == 9 and u[0] == v[0] == "w"
            uv = (u[1:], v[1:])
            assert uv not in result and set(uv[0] + uv[1]) <= {"0", "1"}
            result[uv] = (ext, ring, letter)
        return result


def make_lookup(prop_trace, collision_trace, order_path, lookup_path):
    classes = groups()
    assert len(classes) == 21 and sum(map(len, classes)) == 256
    sampled = trace_records(prop_trace)
    assert set(sampled) == set(controls(classes))
    owner = {w: i for i, g in enumerate(classes) for w in g}
    wins = {i: set() for i in range(21)}
    for i, j in combinations(range(21), 2):
        a, b = classes[i][0], classes[j][0]
        forward = sampled[a, b]
        back = sampled[b, a]
        assert forward[:2] == back[:2] == ("1a", "4a") and {forward[2], back[2]} == {
            "Z",
            "E",
        }
        senior, junior = (i, j) if forward[2] == "Z" else (j, i)
        wins[senior].add(junior)
    order = sorted(wins, key=lambda i: len(wins[i]), reverse=True)
    for rank, i in enumerate(order):
        # The representative beats exactly, and all of, the later representatives.
        assert wins[i] == set(order[rank + 1 :]), (rank, i, wins[i])
    for (u, v), entry in sampled.items():
        assert entry == ("1a", "4a", "Z" if owner[v] in wins[owner[u]] else "E"), (
            u,
            v,
            entry,
        )
    collision = trace_records(collision_trace)
    assert len(collision) == 6944
    with order_path.open("w") as out:
        print(
            "seniority_rank",
            "representative",
            "profile_size",
            "members",
            sep="\t",
            file=out,
        )
        for rank, i in enumerate(order, 1):
            print(
                rank,
                classes[i][0],
                len(classes[i]),
                ",".join(classes[i]),
                sep="\t",
                file=out,
            )
    counts = Counter()
    direct = 0
    seen = set()
    with lookup_path.open("w") as out:
        print("left", "right", "descriptor", sep="\t", file=out)
        for u, v in product(sorted(owner), repeat=2):
            if owner[u] == owner[v]:
                ext, ring, letter = collision[u, v]
                assert ring != "4a" and (ext == "-") == (u == v)
                assert (letter == "-") == (u == v)
                seen.add((u, v))
            else:
                letter = "Z" if owner[v] in wins[owner[u]] else "E"
            direct += int((u, v) in sampled or (u, v) in collision)
            counts[letter] += 1
            print(u, v, letter, sep="\t", file=out)
    assert seen == set(collision) and sum(counts.values()) == 65536
    print(
        "21 strict profile ranks; 420 representative directions and 420 nonrepresentative controls."
    )
    print(
        f"Lookup {dict(counts)}; {direct} word pairs with direct stock observations, {65536 - direct} assigned here from profile order."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    tasks = parser.add_subparsers(dest="task", required=True)
    emit = tasks.add_parser("frames")
    emit.add_argument("output", type=Path)
    emit.add_argument("--workers", type=int, default=1, choices=range(1, 9))
    build = tasks.add_parser("lookup")
    build.add_argument("profile_trace", type=Path)
    build.add_argument("collision_trace", type=Path)
    build.add_argument("order", type=Path)
    build.add_argument("table", type=Path)
    args = parser.parse_args()
    if args.task == "frames":
        emit_frames(args.output, args.workers)
    else:
        make_lookup(args.profile_trace, args.collision_trace, args.order, args.table)
