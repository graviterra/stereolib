"""Find and count exact covers, with a replayable certificate.

Input is JSON with a "universe" list of distinct integers or strings and a
"sets" list of subsets, each given as a list. Candidate indices are zero-based.
Equal candidates at different indices are distinct choices. Each empty candidate
can be selected or omitted independently. Use --first for a decision only,
or --verify FILE to check a saved result against the original input.

Search is exponential in the worst case. The proof records one local rule per
visited residual universe. The checker uses no search heuristic or elimination.
"""

import argparse
import json
import sys
from pathlib import Path


def masks(instance):
    """Validate and number items in input order, with item zero the low bit."""
    if not isinstance(instance, dict) or set(instance) != {"universe", "sets"}:
        raise ValueError("expected an object with universe and sets")
    universe, sets = instance["universe"], instance["sets"]
    _require(
        isinstance(universe, list) and isinstance(sets, list),
        "universe and sets must be lists",
    )
    if any(type(x) not in (str, int) for x in universe):
        raise ValueError("use string or integer labels")
    bits = {x: 1 << i for i, x in enumerate(universe)}
    if len(bits) != len(universe):
        raise ValueError("repeated universe item")
    rows = []
    for i, row in enumerate(sets):
        _require(isinstance(row, list), f"set {i} must be a list")
        mask = 0
        for x in row:
            if type(x) not in (str, int) or x not in bits:
                raise ValueError(f"unknown item in set {i}")
            if mask & bits[x]:
                raise ValueError(f"repeated item in set {i}")
            mask |= bits[x]
        rows.append(mask)
    return len(bits), rows


def _indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def _obstruction(columns, rows):
    """Track item combinations while eliminating equations over F2.

    A dependent left side with odd right side is impossible. Two singleton
    equations with odd right sides may force intersecting candidates.
    """
    basis = {}
    for item, options in columns.items():
        check = 1 << item
        while options:
            pivot = options.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (options, check)
                break
            previous, items = basis[pivot]
            options ^= previous
            check ^= items
        else:
            if check.bit_count() % 2:
                return ["xor", hex(check)]
    # Remove lower pivots so a forced candidate becomes a singleton.
    occupied = {}
    for pivot in sorted(basis):
        eq, check = basis[pivot]
        for lower in reversed(list(_indices(eq ^ (1 << pivot)))):
            if eq >> lower & 1 and lower in basis:
                other, items = basis[lower]
                eq ^= other
                check ^= items
        basis[pivot] = (eq, check)
        if eq == 1 << pivot and check.bit_count() % 2:
            for item in _indices(rows[pivot]):
                if item in occupied:
                    return ["clash", hex(occupied[item]), hex(check)]
                occupied[item] = check
    return None


def _component(item, columns, rows):
    component = pending = 1 << item
    while pending:
        new = 0
        for i in _indices(pending):
            for j in _indices(columns[i]):
                new |= rows[j]
        pending = new & ~component
        component |= pending
    return component


def _rule(state, rows, incidence):
    # Each nonempty row is still available iff all its items are uncovered.
    eligible = sum(1 << i for i, row in enumerate(rows) if row and not row & ~state)
    columns = {i: incidence[i] & eligible for i in _indices(state)}
    pivot = min(columns, key=lambda i: columns[i].bit_count())
    if not columns[pivot]:
        return ["xor", hex(1 << pivot)], []
    # A forced branch is cheap. Small systems also get explicit algebraic
    # certificates, including when singleton columns would suffice.
    forced = columns[pivot].bit_count() == 1
    if not forced or len(columns) <= 24:
        part = _component(pivot, columns, rows)
        if part != state:
            return ["split", hex(part)], [part, state ^ part]
        proof = _obstruction(columns, rows)
        if proof:
            return proof, []
    return ["item", pivot], [(state ^ rows[i], i) for i in _indices(columns[pivot])]


def solve(instance, *, first=False):
    """Return a witness or impossibility proof. By default certify the count too."""
    n, rows = masks(instance)
    root = (1 << n) - 1
    incidence = [0] * n
    for i, row in enumerate(rows):
        for item in _indices(row):
            incidence[item] |= 1 << i
    proof = {}
    counts = {0: 1}
    choices = {}

    def evaluate(state):
        rule, branches = _rule(state, rows, incidence)
        count = 0
        if rule[0] == "item":
            for child, row in branches:
                yield child
                if counts[child]:
                    if not count:
                        choices[state] = (row, [child])
                    count += counts[child]
                    if first:
                        break
        elif rule[0] == "split":
            count = 1
            for child in branches:
                yield child
                count *= counts[child]
                if not count:
                    rule = ["zero", hex(child)]
                    break
            if count:
                choices[state] = (None, branches)
        counts[state] = count
        if not first or not count:
            proof[hex(state)] = rule

    # Explicit depth-first stack also handles more than 1000 forced rows.
    stack = [] if not root else [evaluate(root)]
    while stack:
        child = next(stack[-1], None)
        if child is None:
            stack.pop()
        elif child not in counts:
            stack.append(evaluate(child))

    cover = None
    if counts[root]:
        cover = []
        todo = [root]
        while todo:
            state = todo.pop()
            if state:
                row, children = choices[state]
                if row is not None:
                    cover.append(row)
                todo.extend(children)
        cover.sort()
        if first:
            return {"cover": cover}
    return {"cover": cover, "count": counts[root] << rows.count(0), "states": proof}


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _subset(value, state):
    _require(isinstance(value, str), "expected hexadecimal item mask")
    part = int(value, 16)
    _require(value == hex(part) and 0 < part and not part & ~state, "invalid subset")
    return part


def _check_rule(state, rule, rows, counts):
    _require(isinstance(rule, list) and rule, "missing rule")
    eligible = [row for row in rows if row and row & state == row]
    kind = rule[0]

    def known(child):
        _require(child in counts, f"missing child proof for {hex(child)}")
        return counts[child]

    if kind == "item" and len(rule) == 2:
        i = rule[1]
        _require(
            type(i) is int and 0 <= i < state.bit_length() and state >> i & 1,
            "pivot outside state",
        )
        return sum(known(state ^ row) for row in eligible if row >> i & 1)
    if kind in ("split", "zero") and len(rule) == 2:
        part = _subset(rule[1], state)
        _require(
            part != state and all(row & part in (0, row) for row in eligible),
            "invalid component",
        )
        if kind == "zero":
            _require(known(part) == 0, "component has solutions")
            return 0
        return known(part) * known(state ^ part)

    def odd_rows(value):
        subset = _subset(value, state)
        _require(subset.bit_count() % 2, "even right hand side")
        return [row for row in eligible if (row & subset).bit_count() % 2]

    if kind == "xor" and len(rule) == 2:
        _require(not odd_rows(rule[1]), "parity contradiction fails")
        return 0
    if kind == "clash" and len(rule) == 3:
        a, b = map(odd_rows, rule[1:])
        _require(
            len(a) == len(b) == 1 and a != b and a[0] & b[0],
            "two overlapping candidates are not forced",
        )
        return 0
    raise ValueError("invalid proof rule")


def verify(instance, result):
    """Raise ValueError on invalid proofs, witnesses or counts. Return True on success."""
    n, rows = masks(instance)
    root = (1 << n) - 1
    _require(isinstance(result, dict) and "cover" in result, "missing cover field")
    cover = result["cover"]
    if cover is not None:
        _require(
            isinstance(cover, list)
            and all(type(i) is int and 0 <= i < len(rows) for i in cover),
            "invalid row index",
        )
        _require(len(cover) == len(set(cover)), "row reused")
        remaining = root
        for i in cover:
            _require(not rows[i] & ~remaining, "overlapping rows")
            remaining ^= rows[i]
        _require(not remaining, "incomplete cover")
        if set(result) == {"cover"}:
            return True
    _require(
        set(result) == {"cover", "count", "states"}
        and isinstance(result["states"], dict),
        "expected a count and its proof",
    )
    states = {_subset(key, root): rule for key, rule in result["states"].items()}
    counts = {0: 1}
    for state in sorted(states):
        counts[state] = _check_rule(state, states[state], rows, counts)
    _require(root in counts, "missing root proof")
    total = counts[root] << rows.count(0)
    _require(
        type(result["count"]) is int
        and total == result["count"]
        and bool(total) == (cover is not None),
        "wrong count or missing witness",
    )
    return True


def _unique_object(pairs):
    obj = dict(pairs)
    _require(len(obj) == len(pairs), "repeated JSON object key")
    return obj


def read_json(path):
    """Reject ambiguous objects, including duplicate keys in a proof."""
    return json.loads(
        path.read_text(encoding="utf-8"), object_pairs_hook=_unique_object
    )


def read_cli_problem(path):
    """CLI only. Allow enough decimal digits for every possible solution count."""
    instance = read_json(path)
    _, rows = masks(instance)
    # The number of subsets is at most 2^m, strictly less than 10^(1+m//3).
    # Keep a finite limit on parsing the proof if the interpreter sets one.
    limit = getattr(sys, "get_int_max_str_digits", lambda: 0)()
    digits = 1 + len(rows) // 3
    if limit and limit < digits:
        sys.set_int_max_str_digits(digits)
    return instance


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--first", action="store_true")
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    try:
        instance = read_cli_problem(args.problem)
        if args.verify is not None:
            result = read_json(args.verify)
            verify(instance, result)
            print("Verified.")
        else:
            result = solve(instance, first=args.first)
            verify(instance, result)
            print(json.dumps(result, indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
