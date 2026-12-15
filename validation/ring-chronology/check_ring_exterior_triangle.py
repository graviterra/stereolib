"""Exact finite certificates for the triangle of two-position reading cells.

All arithmetic uses coefficient triples, in doubled units, in the formal
order X,Y,Z. A match of triples remains an equality for every evaluation.
No independence assumption on the numerical markers is used.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations, product

# Contributions required from the ordinary positions, pinned at the left.
# The sign of beta is + on A,U,C and - on B,V,D,J. O is the tie.
TARGET = {
    "A": (0, -2, -2),
    "B": (0, -2, 2),
    "U": (-2, 0, -2),
    "V": (-2, 0, 2),
    "C": (2, -2, 0),
    "D": (-2, -2, 0),
    "J": (-4, 0, 0),
    "O": (0, 0, 0),
}
PAIR = {"A": 0, "B": 0, "U": 2, "V": 2, "C": 1, "D": 1, "J": 3, "O": 3}
BETA = dict(zip("ABUVCDJO", (1, -1, 1, -1, 1, -1, -1, 1), strict=True))

# Left triangle. Each row of the certificate specifies two classes.
# Their negatives are the two other classes.
CLASSES = {
    "ABUV": (
        ((-2, 3, -5), (0, 5, -5), (0, 7, 1), (2, 3, -5)),
        ((-2, 3, 7), (0, 1, 7), (0, 5, 7), (0, 7, 5), (2, 3, 7)),
    ),
    "ABCD": (
        ((-2, 5, -3), (0, -1, -7), (0, 5, -5), (2, 5, -3)),
        ((-2, 7, 3), (0, 5, 7), (0, 7, 1), (0, 7, 5), (2, 7, 3)),
    ),
}


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def negate(a):
    return tuple(-x for x in a)


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def triangle_score(weights, pattern):
    return tuple(
        sum(s * x for s, x in zip(pattern, column, strict=True))
        for column in zip(*weights, strict=True)
    )


def code(pattern):
    return "".join("+" if s > 0 else "-" if s < 0 else "0" for s in pattern)


def create_rows(mixed):
    weights = (
        ((4, -1, -1), (-4, -1, -1), (0, 1, 1))
        if mixed
        else ((0, 1, -1), (0, -3, -1), (0, 1, 3))
    )
    # The three two-position cells use signs (+,-), (+,-), (+,-)
    # in cyclic order 12,23,31. Test all possible pair equations.
    proper = defaultdict(list)
    rows = defaultdict(list)
    for pattern in product((-1, 0, 1), repeat=3):
        total = triangle_score(weights, pattern)
        for label, target in TARGET.items():
            row = (label, pattern)
            remainder = subtract(target, total)
            if 0 in pattern:
                proper[remainder].append(row)
                proper[negate(remainder)].append(row)
            else:
                rows[remainder].append(row)
    equalities = set(proper[TARGET["O"]])
    require(
        equalities
        == {
            ("O", (0, 0, 0)),
            ("A", (1, 1, 0)),
            ("J" if mixed else "B", (0, 1, 1)),
            ("J" if mixed else "A", (-1, 0, -1)),
        },
        equalities,
    )
    survivors = {}
    exclusions = Counter()
    for d, items in rows.items():
        if d in proper:
            exclusions["proper_triangle"] += len(items)
            continue
        both = items + rows.get(negate(d), [])
        if len({PAIR[label] for label, _ in both}) > 1:
            exclusions["parity"] += len(items)
            continue
        require(len(both) == 1, (d, both))
        survivors[d] = items[0]
    require(len(proper) == 137 and len(survivors) == 19, exclusions)
    require(all(label != "O" for label, _ in survivors.values()), survivors)
    return proper, survivors, exclusions


def possible_maxima(rows, mixed):
    # In a maximum the two prescriptions agree at all three positions.
    # On the right only, changing beta reverses the actual signs.
    choices = []
    for (a, (x, s)), (b, (y, t)) in combinations(rows.items(), 2):
        if PAIR[x] != PAIR[y] or BETA[x] == BETA[y] or PAIR[x] == 3:
            continue
        if all(
            u == (-v if mixed and i == 2 else v)
            for i, (u, v) in enumerate(zip(s, t, strict=True))
        ):
            choices.append((a, b))
    require(len(choices) == 3, choices)
    return choices


def verify_classes(palette, proper, rows, maxima):
    positive = CLASSES[palette]
    classes = positive + tuple(tuple(negate(v) for v in block) for block in positive)
    colors = {}
    witnesses = []
    for i, block in enumerate(classes):
        for d in block:
            require(d not in colors, ("duplicate", d))
            colors[d] = i
        for a, b in combinations(block, 2):
            delta = subtract(a, b)
            require(delta in proper, (a, b))
            witnesses.append({"class": i, "a": a, "b": b, "forbidden": delta})
    directed = {d for d, (label, _) in rows.items() if label in palette}
    require(set(colors) == directed | {negate(d) for d in directed}, palette)
    require(len(directed) == 9 and len(colors) == 18, palette)
    cases = []
    for a, b in maxima:
        if a not in directed or b not in directed:
            continue
        distribution = Counter(colors[t] for t in (a, negate(a), b, negate(b)))
        labels = "".join(sorted((rows[a][0], rows[b][0])))
        # ABUV must have a singleton in every class. ABCD's CD pair
        # instead contributes twice with equal exterior sign product.
        if palette == "ABUV":
            require(len(distribution) == 4 and labels == "AB", distribution)
        else:
            require(sorted(distribution.values()) == [2, 2], distribution)
            require(colors[a] == colors[b], (a, b))
        cases.append(
            {
                "labels": labels,
                "pattern": code(rows[a][1]),
                "class_counts": [distribution[i] for i in range(4)],
            }
        )
    require(len(cases) == (1 if palette == "ABUV" else 3), cases)
    return {"sizes": list(map(len, classes)), "pair_checks": witnesses, "maxima": cases}


def report(mixed):
    proper, rows, excluded = create_rows(mixed)
    maxima = possible_maxima(rows, mixed)
    answer = {
        "excluded": dict(excluded),
        "proper_differences": len(proper),
        "surviving_rows": [
            {"label": label, "signs": code(s), "offset": d}
            for d, (label, s) in sorted(rows.items())
        ],
        "maxima": [
            [rows[a][0] + code(rows[a][1]), rows[b][0] + code(rows[b][1])]
            for a, b in maxima
        ],
    }
    if not mixed:
        answer["classes"] = {
            pal: verify_classes(pal, proper, rows, maxima) for pal in CLASSES
        }
    return answer


if __name__ == "__main__":
    print(
        json.dumps(
            {"left": report(False), "mixed": report(True)}, indent=2, sort_keys=True
        )
    )
