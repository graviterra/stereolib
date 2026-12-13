"""Exhaust the repeated-reading gadget and replay free extensions of tables."""

import argparse
import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import for_json
from check_shadow_closure import bits, from_signs, project, saturated_basis
from check_table_closure import signed_sums
from contact_codes import basis, span
from free_ring_closure import MASKS, ROWS, _explicit_branch, compile_table, witness
from table_ring_closure import _branch


def gadget():
    assert len(MASKS) == 12 and len(ROWS) == 4
    solutions = {
        s
        for s in product((1, -1), repeat=12)
        if all(sum(a * x for a, x in zip(row, s, strict=True)) == 0 for row in ROWS)
    }
    by_port = {1: [], -1: []}
    for x in range(8):
        raw = [1 - 2 * ((mask >> x) & 1) for mask in MASKS]
        s = tuple(a * raw[0] for a in raw)
        assert tuple(int(a != b) for a, b in zip(s[:8:2], s[1:8:2], strict=True)) == (
            x & 1,
            x & 1,
            x >> 1 & 1,
            x >> 2,
        )
        solutions.remove(s)
        solutions.remove(tuple(-a for a in s))
        by_port[s[1]].append(s)
    assert not solutions

    # Differences within each fixed port. Both port signs stay fixed even
    # after taking the full integer lattice in their combined rational span.
    rows = [
        tuple((a - b) // 2 for a, b in zip(s, group[0], strict=True))
        for group in by_port.values()
        for s in group[1:]
    ]
    sat = saturated_basis(rows)
    assert len(sat) == 6 and all(x & 3 == 0 for x in sat)
    assert basis(project(bits(row), 4) for row in rows) == (8, 4)
    assert basis(project(x, 4) for x in sat) == (8, 4, 2)
    return {"signings": 16, "conditional_rank": len(sat), "projection_ranks": [2, 3]}


def reject(fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def lift(result, word):
    pairs = witness(result, word)
    assert "".join("01"[s != t] for s, t in pairs) == word
    assert all(x in {-1, 1} for pair in pairs for x in pair)
    assert (
        sum(
            a * s + b * t
            for (a, b), (s, t) in zip(result["coefficients"], pairs, strict=True)
        )
        == 0
    )
    return pairs


def export(out, name, data, result, lifts):
    compiled = json.loads(json.dumps(for_json(result)))
    for word, pairs in lifts.items():
        assert witness(compiled, word.translate(str.maketrans("01", "ZE"))) == pairs
    if out:
        folder = out / name
        folder.mkdir(parents=True, exist_ok=True)
        for key, obj in (("table", data), ("compiled", compiled), ("lifts", lifts)):
            (folder / f"{key}.json").write_text(
                json.dumps(obj) + "\n", encoding="ascii"
            )


def table_words(data):
    if "words" in data:
        return {w.translate(str.maketrans("ZE", "01")) for w in data["words"]}
    width = len(data["offset"])
    offset = int(data["offset"], 2)
    return {
        f"{x ^ offset:0{width}b}" for x in span(int(s, 2) for s in data["generators"])
    }


def expected_normals(words, data):
    units = [
        1 << i for i, col in enumerate(zip(*words, strict=True)) if len(set(col)) == 1
    ]
    checks = [int(mask[::-1], 2) for mask in data.get("preserve", [])]
    return basis(units + checks)


def small(name, data, out):
    words = table_words(data)
    n = len(min(words))
    result = compile_table(data)
    coeffs = result["coefficients"]
    total = len(coeffs)
    assert result["original"] == n and total == result["sites"] == n + result["added"]
    if "words" in data:
        assert result["gadgets"] == list(range(n))
        assert result.get("base_sites", total) == 9 * n + max(0, len(words) - n)
    else:
        assert len(result["gadgets"]) == n - len(data["generators"])
        assert result.get("base_sites", total) == max(
            2,
            n
            + 8 * len(result["gadgets"])
            + sum(width for _, _, width in result["checks"]),
        )

    # A zero coefficient lets us flip the reading by negating that arm
    # alone, bijectively. Count all zeros for one word per such orbit.
    free = [j for j in range(n, total) if 0 in coeffs[j]]
    active = [j for j in range(total) if j not in free]
    lifts = {}
    for pattern in product("01", repeat=len(active)):
        chars = ["0"] * total
        for j, bit in zip(active, pattern, strict=True):
            chars[j] = bit
        word = "".join(chars)
        weights = [
            a + (b if c == "0" else -b) for (a, b), c in zip(coeffs, word, strict=True)
        ]
        left = Counter(signed_sums(weights[: total // 2]))
        count = sum(left[-s] for s in signed_sums(weights[total // 2 :]))
        if word[:n] in words:
            assert count == 2
            lifts[word] = lift(result, word)
        else:
            assert count == 0
            reject(witness, result, word)

    # A sample reaching the rank upper bound certifies the whole section.
    # Constant old readings vanish after normalizing at the base signing.
    orbits = len(lifts)
    base = min(lifts)
    for j in free:
        word = base[:j] + "1" + base[j + 1 :]
        lifts[word] = lift(result, word)
    profile = from_signs(list(lifts.values()))
    constants = sum(len(set(column)) == 1 for column in zip(*words, strict=True))
    assert profile["projected_saturation_rank"] == total - len(
        expected_normals(words, data)
    )
    assert orbits << len(free) == len(words) << (total - n)
    export(out, name, data, result, lifts)
    return {
        "complete_words": orbits << len(free),
        "patterns_counted": 1 << len(active),
        "constant_columns": constants,
        "sample": profile,
    }


def prescribed(name, data, out):
    words = sorted(table_words(data))
    normal = [int(mask[::-1], 2) for mask in data["preserve"]]
    result = compile_table(data)
    n = len(words[0])
    total = result["sites"]
    base = result["base_sites"]
    plain = compile_table({k: v for k, v in data.items() if k != "preserve"})
    assert plain["sites"] == base
    assert result == compile_table(data, max_sites=total)
    reject(compile_table, data, max_sites=total - 1)

    # Vary each old gadget through its four local readings, all old free
    # companions separately, and each block of randomizer readings in full.
    suffixes = [0] + [1 << j for j in range(base - n)]
    suffixes.extend(3 << (8 * j) for j in range(len(result["gadgets"])))
    start = base
    for mask, (support, b, d) in zip(normal, result["preserve"], strict=True):
        assert support == [i for i in range(n) if mask >> i & 1]
        assert {sum(int(w[i]) for i in support) % 2 for w in words} == {b}
        assert d == (len(support) + 2).bit_length() + 1
        suffixes.extend(i << (start - n) for i in range(1, 1 << (d + 1)))
        start += d + 1
        suffixes.extend(1 << (start - n + j) for j in range(d))
        start += d
    assert start == total
    lifts = {}
    for word, suffix in product(words, suffixes):
        full = word + (f"{suffix:0{total - n}b}"[::-1] if total > n else "")
        pairs = lift(result, full)
        assert pairs[:base] == witness(plain, full[:base])
        z = pairs[0][0]
        start = base
        for support, b, d in result["preserve"]:
            digits = start + d + 1
            assert all(a == z for a, _ in pairs[start:digits])
            # Independently count solutions in the signed digits.
            target = sum(pairs[i][0] - pairs[i][1] for i in support) // 2 - b * z
            weights = [1, 1] + [2**j for j in range(1, d - 1)] + [1]
            target += sum(v * pairs[start + j][1] for j, v in enumerate(weights))
            assert signed_sums([2**j for j in range(d)]).count(target) == 1
            assert sum(pairs[digits + j][0] * 2**j for j in range(d)) == target
            start = digits + d
        lifts[full] = pairs

    # The rational span of raw signs differs from the normalized exponent
    # span by diagonal signs, which disappear in the binary reduction.
    sat = saturated_basis(
        [s for pair in model for s in pair] for model in lifts.values()
    )
    shadow = basis(project(x, total) for x in sat)
    normals = expected_normals(words, data)
    assert all((m & x).bit_count() % 2 == 0 for x in shadow for m in normals)
    assert len(shadow) == total - len(normals)
    export(out, name, data, result, lifts)
    return {
        "sites": total,
        "base_sites": base,
        "samples": len(lifts),
        "preserve": data["preserve"],
        "projected_saturation_rank": len(shadow),
    }


def large(out):
    rng = Random(8297)
    n, k = 192, 64
    offset = rng.getrandbits(n)
    rows = [rng.getrandbits(n) for _ in range(k)]
    assert len(basis(rows)) == k
    data = {"offset": f"{offset:0{n}b}", "generators": [f"{x:0{n}b}" for x in rows]}
    result = compile_table(data)
    assert for_json(result)["coefficient_encoding"] == "hex"
    assert len(result["gadgets"]) == len(result["checks"]) == n - k
    extra = result["added"]
    assert result["sites"] == n + extra == len(result["coefficients"])
    assert extra == 8 * (n - k) + sum(w for _, _, w in result["checks"])
    checks = []
    for support, parity, width in result["checks"]:
        mask = sum(1 << (n - 1 - i) for i in support)
        checks.append(mask)
        assert (mask & offset).bit_count() % 2 == parity
        assert all((mask & row).bit_count() % 2 == 0 for row in rows)
        assert width <= len(support).bit_length() - 1
    assert len(basis(checks)) == n - k

    examples = {}
    for i in range(32):
        x = offset
        for row in rows:
            if i and rng.getrandbits(1):
                x ^= row
        suffix = rng.getrandbits(extra) if i > 1 else i * ((1 << extra) - 1)
        word = f"{x:0{n}b}{suffix:0{extra}b}"
        pairs = lift(result, word)
        if i < 3:
            examples[word] = pairs
        j = rng.choice(result["gadgets"])
        reject(witness, result, word[:j] + str(1 - int(word[j])) + word[j + 1 :])
    export(out, "large", data, result, examples)

    # Exercise wider preserved supports and hexadecimal coefficients together.
    requested = [f"{mask:0{n}b}" for mask in checks[:3]]
    extended = compile_table({**data, "preserve": requested})
    assert extended["base_sites"] == result["sites"]
    assert all(d >= 5 for _, _, d in extended["preserve"])
    saved = json.loads(json.dumps(for_json(extended)))
    assert saved["coefficient_encoding"] == "hex"
    width = extended["sites"] - extended["base_sites"]
    for word, model in examples.items():
        full = word + f"{rng.getrandbits(width):0{width}b}"
        pairs = lift(extended, full)
        assert pairs[: result["sites"]] == model and witness(saved, full) == pairs
    return {"original": n, "rank": k, "sites": n + extra, "samples": 32}


def padded():
    rng = Random(7362)
    compared = 0
    for n in range(1, 7):
        for r in range(max(3, n + 1), (1 << n) + 1):
            words = rng.sample(list(product((0, 1), repeat=n)), r)
            dense, samples, _ = _branch([w + (0,) * (r - n) for w in words])
            rows, selectors = _explicit_branch(words)
            assert selectors == ["".join(map(str, s)) for s in samples]
            assert list(rows) == dense[:n]
            # The omitted equations vanish upon identifying padded arm pairs.
            for row in dense[n:]:
                assert not any(row[: 2 * n])
                assert all(row[p] == -row[p + 1] for p in range(2 * n, 2 * r, 2))
            compared += 1

    data = {"words": [f"{i:012b}" for i in range(4000)]}
    result = compile_table(data, max_sites=4096)
    assert result["sites"] == 4096
    for i in (0, 2048, 3999):
        lift(result, data["words"][i] + "1" * result["added"])
    return {"dense_comparisons": compared, "words": 4000, "sites": result["sites"]}


def invalid():
    cases = [
        None,
        {},
        {"words": []},
        {"words": [""]},
        {"words": ["E1"]},
        {"words": ["E", "EE"]},
        {"words": ["ZE", "01"]},
        {"offset": "ZE", "generators": []},
        {"offset": "00", "generators": ["1"]},
        {"offset": "00", "generators": ["10", "11", "01"]},
        {"offset": "00", "generators": ["00"]},
        {"words": ["ZZ"], "preserve": "11"},
        {"words": ["ZZ"], "preserve": [1]},
        {"words": ["ZZ"], "preserve": ["00"]},
        {"words": ["ZZ"], "preserve": ["11", "1"]},
        {"words": ["ZZ"], "preserve": ["EE"]},
        {"words": ["ZZ", "ZE"], "preserve": ["11"]},
        {"offset": "00", "generators": ["10"], "preserve": ["11"]},
    ]
    for data in cases:
        reject(compile_table, data)
    result = compile_table({"words": ["Z"]})
    n = result["sites"]
    for word in (None, "0" * (n - 1), "0" * (n + 1), "0" * (n - 1) + "Z", "1" * n):
        reject(witness, result, word)
    for selector in ("22", "0", "000", "ZZ", [0, 0], "01"):
        result["selectors"]["Z"] = selector
        reject(witness, result, "Z" * n)
    result = compile_table({"words": ["00", "01", "11"]})
    selector = result["selectors"]["ZZ"]
    result["selectors"]["ZZ"] = selector[:-1] + str(1 - int(selector[-1]))
    reject(witness, result, "Z" * result["sites"])

    # Reject from the input dimensions alone before even expanding words.
    with patch("free_ring_closure._bits", side_effect=AssertionError):
        reject(compile_table, {"words": ["00", "01", "11"]}, max_sites=18)
        reject(compile_table, {"offset": "00", "generators": ["11"]}, max_sites=9)
        reject(compile_table, {"words": ["00"], "preserve": ["11"]}, max_sites=24)
    # The initial affine bound fits, but its carry site does not.
    reject(compile_table, {"offset": "00", "generators": ["11"]}, max_sites=10)
    return len(cases) + 16


def run(out=None):
    tables = {
        "nonaffine": {"words": ["ZZ", "ZE", "EZ"]},
        # The last two readings coincide on every word. Saturation separates them.
        "dependent": {"words": ["000", "011", "100"]},
        "affine": {"offset": "001", "generators": ["101", "011"]},
        "constant": {"words": ["1"]},
        "preserve_constant": {"words": ["1"], "preserve": ["1"]},
        "affine_constant": {"offset": "1", "generators": [], "preserve": ["1"]},
        "unrestricted": {"offset": "0", "generators": ["1"]},
    }
    checks = {
        "preserve0": {"words": ["000", "111"], "preserve": []},
        "preserve1": {"words": ["000", "111"], "preserve": ["110"]},
        "preserve1b": {"words": ["000", "111"], "preserve": ["101"]},
        "preserve1c": {"words": ["000", "111"], "preserve": ["011"]},
        "fixed": {"words": ["00", "01"], "preserve": []},
        "no_extra": {"offset": "00", "generators": ["10", "01"], "preserve": []},
        "preserve2": {"words": ["000", "111"], "preserve": ["110", "011"]},
        "preserve_affine": {**tables["affine"], "preserve": ["111"]},
        "preserve_nonlinear": {**tables["dependent"], "preserve": ["011"]},
        "preserve_padded": {
            "words": ["000", "110", "001", "111"],
            "preserve": ["110", "110"],
        },
    }
    return {
        "gadget": gadget(),
        "small": {name: small(name, data, out) for name, data in tables.items()},
        "prescribed": {
            name: prescribed(name, data, out) for name, data in checks.items()
        },
        "padded": padded(),
        "large": large(out),
        "invalid_inputs": invalid(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write tables, coefficients and sample lifts"
    )
    print(json.dumps(run(parser.parse_args().out), indent=2))
