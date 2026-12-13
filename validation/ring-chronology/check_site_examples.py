"""Check plain and parity-twisted S4 and S5 actions on stated CH frames.

Every bit word specifies a formal graph record. A 1 reverses the reference
frame at the corresponding label. The exported site_order lists the one-based
SMILES tag positions in bit order. Each class is named by its least word.
No geometric feasibility is assumed.
"""

import argparse
import json
import re
import sys
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from site_action import Action
from site_skeleton import Builder, serialize
from stereo_frame_key import molecular_key


def complement_order(n, i):
    """Order the remaining labels so that the list starting with i is even."""
    rest = [j for j in range(n) if j != i]
    if i % 2:
        rest[0], rest[1] = rest[1], rest[0]
    return rest


def layer(build, measured):
    """Five hubs Q, fifteen pair partitions M and ten unordered pairs U."""
    hubs = list(range(5)) if measured else [build.atom() for _ in range(5)]
    pair = {p: build.atom() for p in combinations(range(5), 2)}
    for i, hub in enumerate(hubs):
        a, b, c, d = complement_order(5, i)
        for j, (x, y, z) in enumerate(((b, c, d), (c, b, d), (d, b, c))):
            m = build.atom()
            build.path(m, pair[tuple(sorted((a, x)))], 1)
            build.path(m, pair[tuple(sorted((y, z)))], 1)
            if measured:
                # CH--CH2--M distinguishes the hubs on the bare graph.
                build.path((i, j), m, 2)
            else:
                build.path(hub, m, 1)
    return hubs


def arms(build, left, right):
    for i, (u, v) in enumerate(zip(left, right, strict=True)):
        (a,), ports = build.frames[i]
        b, c = build.atom(), build.atom()
        for x, y in ((u, a), (a, b), (a, c), (c, b)):
            build.path(x, y, 1)
        build.path(b, v, 2)
        ports[:] = [u, b, c]


def skeleton(n, twist, word):
    build = Builder(["CH"] * n)
    if n == 4 and twist:
        for i, j in combinations(range(4), 2):
            build.path(i, j, 1)
        for i, (_, ports) in enumerate(build.frames):
            ports[:] = complement_order(4, i)
    elif n == 4:
        arms(build, [build.atom()] * 4, [build.atom()] * 4)
    elif twist:
        layer(build, True)
    else:
        arms(build, layer(build, False), layer(build, False))
    for bit, (_, ports) in zip(word, build.frames, strict=True):
        if bit == "1":
            ports[0], ports[1] = ports[1], ports[0]
    build.assign()
    return build


def action(n, twist, word):
    """Conjugate each adjacent transposition by the chosen frame changes."""
    gens = []
    for k in range(n - 1):
        p = list(range(n))
        p[k], p[k + 1] = p[k + 1], p[k]
        gens.append(
            [
                -(j + 1) if twist ^ (word[i] != word[j]) else j + 1
                for i, j in enumerate(p)
            ]
        )
    return Action({"sites": ["CH"] * n, "generators": gens})


def orbit(word, twist):
    """Independent enumeration of the predicted orbit, including odd maps."""
    images = set()
    for p in permutations(range(len(word))):
        odd = sum(i > j for i, j in combinations(p, 2)) % 2
        flip = odd if twist else 0
        images.add("".join(str(int(word[i]) ^ flip) for i in p))
    return sorted(images)


def check(n, twist, carbons, quaternary, folder):
    if folder:
        folder.mkdir()
    classes = {}
    zero = "0" * n
    for bits in product("01", repeat=n):
        word = "".join(bits)
        # serialize checks connectedness, bridges, all bare automorphisms
        # via generators and group order, and every recovered signed row.
        report, text, indices = serialize(
            action(n, twist, word), skeleton(n, twist, word)
        )
        if (
            report["heavy_atoms"],
            report["quaternary_carbons"],
            report["maximum_degree"],
            report["uncoloured_group_order"],
            report["signed_group_order"],
        ) != (carbons, quaternary, 3 if twist else 4, factorial(n), factorial(n)):
            raise ArithmeticError((word, report))
        # Check the actual bit changes against a single SMILES traversal.
        tags = re.findall(r"@@|@", text)
        if word == zero:
            order = indices
            reference = tags
            traversal = text.replace("@@", "@")
        observed = "".join(
            "1" if tags[j - 1] != reference[j - 1] else "0" for j in order
        )
        if order != indices or traversal != text.replace("@@", "@") or observed != word:
            raise ArithmeticError(
                f"SMILES changed outside the prescribed flips for {word}"
            )
        # Retain every stated frame, even on tetrahedrane.
        key = molecular_key(text, stated_tetrahedra=True)
        classes.setdefault(key, []).append(word)
        if folder:
            (folder / f"{word}.smi").write_text(text + "\n", encoding="ascii")

    representatives = {w: group[0] for group in classes.values() for w in group}
    mirrors = {}
    for group in classes.values():
        for word in group:
            if group != orbit(word, twist):
                raise ArithmeticError(f"wrong class for {word}")
            mirror = word.translate(str.maketrans("01", "10"))
            if (
                mirrors.setdefault(group[0], representatives[mirror])
                != representatives[mirror]
            ):
                raise ArithmeticError("mirror does not descend to classes")
    fixed = sum(x == y for x, y in mirrors.items())
    if (len(classes), fixed) != (
        (n // 2 + 1, n // 2 + 1) if twist else (n + 1, int(n % 2 == 0))
    ):
        raise ArithmeticError("unexpected class or mirror count")
    if folder:
        data = {
            "site_order": order,
            "classes": list(classes.values()),
            "mirrors": mirrors,
        }
        (folder / "assignments.json").write_text(
            json.dumps(data, indent=2) + "\n", encoding="ascii"
        )
    return {
        **report,
        "assignments": len(representatives),
        "classes": len(classes),
        "self_mirror_classes": fixed,
        "mirror_pairs": (len(classes) - fixed) // 2,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="NEW_DIR")
    folder = parser.parse_args().export
    if folder:
        try:
            folder.mkdir(parents=True)
        except OSError as exc:
            parser.error(str(exc))
    results = {}
    for n, twist, carbons, quaternary in (
        (4, False, 18, 2),
        (4, True, 4, 0),
        (5, False, 80, 10),
        (5, True, 45, 0),
    ):
        name = f"s{n}-{'twist' if twist else 'plain'}"
        results[name] = check(
            n, twist, carbons, quaternary, folder / name if folder else None
        )
    summary = json.dumps(results, indent=2)
    if folder:
        (folder / "report.json").write_text(summary + "\n", encoding="ascii")
    print(summary)


if __name__ == "__main__":
    main()
