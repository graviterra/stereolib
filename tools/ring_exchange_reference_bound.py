"""Minimum probes using the number of optimal squared-distance masks at radius eight.

Run without options for both upper bounds, using only the standard
library. Add --exhaustive for the CPU-intensive lower bounds.
That optional mode needs NumPy and Numba (tested with 2.3.5 and 0.64.0),
uses up to eight threads and may take several minutes.

Each response is the number of optimal hydrogen exchanges relative to
a known reference word. This uses the ideal transfer law checked by
ring_ideal_exchange_audit.py. It treats words related by global sign
complement as one class. References are absolute words. The fixed panel
is chosen in advance and the adaptive strategy varies only its last query.
"""

import argparse
import json
from collections.abc import Callable
from math import comb
from typing import Any

if __package__:
    from .ring_ideal_exchange_audit import count_eight
else:
    from ring_ideal_exchange_audit import count_eight

REFERENCES = (458, 238, 2006, 483, 1976)
INITIAL = (1107, 525, 1400)
FIRST_REPLY = 85_899_345_920
CLASSES = 2048
COMPLEMENT = 4095


def check(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def adaptive_upper() -> dict[str, Any]:
    # The adaptive decision rule selects the least separating probe
    # on the full preimage of the observed three-response signature.
    buckets: dict[tuple[int, ...], list[int]] = {}
    for w in range(CLASSES):
        key = tuple(count_eight(w, v) for v in INITIAL)
        buckets.setdefault(key, []).append(w)
    choices = set()
    for group in buckets.values():
        if len(group) == 1:
            continue
        for probe in range(28):
            if len({count_eight(w, probe) for w in group}) == len(group):
                choices.add(probe)
                break
        else:
            raise ValueError("adaptive strategy failed to separate a bucket")
    return {
        "initial_references": INITIAL,
        "distinct_first_three_signatures": len(buckets),
        "maximum_bucket_size": max(map(len, buckets.values())),
        "fourth_probe_options_used": sorted(choices),
    }


def upper() -> dict[str, Any]:
    signatures = {tuple(count_eight(w, v) for v in REFERENCES) for w in range(CLASSES)}
    check(len(signatures) == CLASSES, "fixed references fail to identify all classes")
    # Even removing the distinctive response on an exact match works.
    merged = {tuple(8**12 if x == 1 else x for x in row) for row in signatures}
    check(len(merged) == CLASSES, "recovery relied on exact-match sentinel")
    return {
        "references": REFERENCES,
        "distinct_signatures": len(signatures),
        "distinct_after_merging_exact_matches_with_smallest_off_diagonal": len(merged),
        "adaptive": adaptive_upper(),
    }


def canonical(w: int) -> int:
    return min(w, w ^ COMPLEMENT)


def rotate(w: int) -> int:
    return canonical(((w << 1) & COMPLEMENT) | (w >> 11))


def reverse(w: int) -> int:
    return canonical(int(f"{w:012b}"[::-1], 2))


def orbit(w: int) -> set[int]:
    reached: set[int] = set()
    for x in (w, reverse(w)):
        for _ in range(12):
            reached.add(x)
            x = rotate(x)
    return reached


def ranking() -> tuple[list[int], list[int]]:
    """Order entire dihedral orbits consecutively, largest first."""
    parts = [sorted(orbit(w)) for w in range(CLASSES) if w == min(orbit(w))]
    parts.sort(key=lambda p: -len(p))
    order: list[int] = []
    starts = []
    for part in parts:
        starts.append(len(order))
        order.extend(part)
        check(all(orbit(x) == set(part) for x in part), "orbit not transitive")
    check(sorted(order) == list(range(CLASSES)), "not an orbit partition")
    return order, starts


def responses(np: Any) -> tuple[Any, int]:
    # Counts are below 2^64. Use the scalar transfer law for all pairs
    # and check its simultaneous generator symmetries before reducing.
    matrix = np.empty((CLASSES, CLASSES), dtype=np.uint64)
    for i in range(CLASSES):
        row = [count_eight(i, j) for j in range(i + 1)]
        matrix[i, : i + 1] = row
        matrix[: i + 1, i] = row
    # The transfer matrix is symmetric in the words. On an uncut edge
    # they have the same transition, so either word selects the same entry.
    for f in (rotate, reverse):
        p = [f(i) for i in range(CLASSES)]
        check(sorted(p) == list(range(CLASSES)), "nonpermutation")
        check(np.array_equal(matrix, matrix[np.ix_(p, p)]), "symmetry mismatch")
    values, index = np.unique(matrix, return_inverse=True)
    check(len(values) <= 256, "compressed responses exceed one byte")
    reply = list(values).index(FIRST_REPLY)
    check(bool(np.all((matrix == FIRST_REPLY).sum(axis=0) == 324)), "first reply")
    return index.reshape(matrix.shape).astype(np.uint8), reply


def adaptive_lower(np: Any, nb: Any, table: Any, firsts: list[int], reply: int) -> None:
    # Against the first probe answer FIRST_REPLY. On the remaining
    # 324 words, answer the second probe with its modal response
    # (least numerical count in case of a tie). Every possible third
    # probe must leave at least two words indistinguishable.
    @nb.njit(parallel=True)
    def adversary(matrix: Any, reps: Any, fixed: int) -> Any:
        blocked = np.zeros((len(reps), CLASSES), dtype=np.bool_)
        for row in nb.prange(len(reps)):
            possible = np.nonzero(matrix[:, reps[row]] == fixed)[0]
            for second in range(CLASSES):
                counts = np.zeros(256, dtype=np.int32)
                for w in possible:
                    counts[matrix[w, second]] += 1
                modal = np.argmax(counts)
                remaining = np.empty(len(possible), dtype=np.int32)
                length = 0
                for w in possible:
                    if matrix[w, second] == modal:
                        remaining[length] = w
                        length += 1
                # Store the last probe seeing each response. Test for
                # duplicates without clearing the array between probes.
                seen = np.full(256, -1, dtype=np.int32)
                for third in range(CLASSES):
                    for i in range(length):
                        value = matrix[remaining[i], third]
                        if seen[value] == third:
                            break
                        seen[value] = third
                    else:
                        break
                else:
                    blocked[row, second] = True
        return blocked

    check(bool(np.all(adversary(table, np.array(firsts), reply))), "adversary failed")


def kernels(np: Any, nb: Any) -> tuple[Callable[..., Any], Callable[..., Any]]:
    @nb.njit
    def masks(matrix: Any, first: int) -> Any:
        # One packed mask B[i,j] per unordered pair of possible unknowns
        # with equal responses at the first probe. Its bits indicate all
        # other probes that also give the same response to i and j.
        count = 0
        for i in range(CLASSES):
            for j in range(i):
                if matrix[i, first] == matrix[j, first]:
                    count += 1
        rows = np.zeros((count, 32), dtype=np.uint64)
        weights = np.zeros(count, dtype=np.int32)
        k = 0
        for i in range(CLASSES):
            for j in range(i):
                if matrix[i, first] != matrix[j, first]:
                    continue
                for col in range(32):
                    word = np.uint64(0)
                    weight = 0
                    for b in range(64):
                        l = col * 64 + b
                        bit = np.uint64(matrix[i, l] == matrix[j, l])
                        word |= bit << np.uint64(b)
                        weight += np.int32(bit)
                    rows[k, col] = word
                    weights[k] -= weight
                k += 1
        # Dense masks remove more candidates early. Ordering is immaterial.
        return rows[np.argsort(weights)]

    @nb.njit
    def separate(rows: Any, second: int) -> tuple[int, int]:
        # Restrict to the conflicts surviving the second probe.
        indices = np.empty(len(rows), dtype=np.int32)
        bit = np.uint64(1) << np.uint64(second % 64)
        m = 0
        for i in range(len(rows)):
            if rows[i, second // 64] & bit:
                indices[m] = i
                m += 1
        available = np.empty(32, dtype=np.uint64)
        ones = np.uint64(0xFFFFFFFFFFFFFFFF)
        for third in range(second + 1, CLASSES - 1):
            col = third // 64
            flag = np.uint64(1) << np.uint64(third % 64)
            # Set precisely the bits strictly after third.
            available[col] = ones ^ (flag | (flag - np.uint64(1)))
            for k in range(col + 1, 32):
                available[k] = ones
            for a in range(m):
                i = indices[a]
                if rows[i, col] & flag:
                    # If this tied pair also survives probe three, its
                    # entire mask consists of invalid fourth probes.
                    any_left = np.uint64(0)
                    for k in range(col, 32):
                        available[k] &= ~rows[i, k]
                        any_left |= available[k]
                    if not any_left:
                        break
            else:
                for fourth in range(third + 1, CLASSES):
                    flag4 = np.uint64(1) << np.uint64(fourth % 64)
                    if available[fourth // 64] & flag4:
                        return third, fourth
                raise ValueError("invalid residual mask")
        return -1, -1

    @nb.njit(parallel=True)
    def scan(rows: Any, first: int) -> Any:
        result = np.zeros((CLASSES, 2), dtype=np.int64)
        # Multiplication by this odd number permutes all 2,048 indices.
        # Interleaving balances the larger early subproblems across workers.
        for offset in nb.prange(CLASSES):
            second = np.int64((683 * offset) % CLASSES)
            if first < second < CLASSES - 2:
                third, fourth = separate(rows, second)
                result[second, 0] = third
                result[second, 1] = fourth
        return result

    return masks, scan


def lower() -> dict[str, Any]:
    import numba as nb
    import numpy as np

    nb.set_num_threads(min(8, nb.get_num_threads()))
    order, starts = ranking()
    matrix, reply = responses(np)
    table = np.ascontiguousarray(matrix[:, order])
    adaptive_lower(np, nb, table, starts, reply)
    masks, scan = kernels(np, nb)
    # A synthetic positive control. With exactly four probes left and
    # no conflicts the sole panel must survive the packed elimination.
    empty = np.empty((0, 32), dtype=np.uint64)
    control = scan(empty, CLASSES - 4)
    check(tuple(control[-3]) == (CLASSES - 2, CLASSES - 1), "lost positive control")
    # In each four-set, a symmetry takes a member of its earliest
    # orbit to that orbit's first probe. The other three all follow it.
    # This covers every panel, sometimes more than once.
    total = 0
    for first in starts:
        if first > CLASSES - 4:
            continue
        rows = masks(table, first)
        result = scan(rows, first)
        check(
            bool(np.all(result[first + 1 : CLASSES - 2] == -1)),
            "unchecked or separating panel",
        )
        total += comb(CLASSES - first - 1, 3)
    return {
        "symmetry_orbits": len(starts),
        "four_sets_in_reduced_search_including_orbit_duplicates": total,
        "unordered_four_sets_covered": comb(CLASSES, 4),
        "minimum_fixed_references": 5,
        "adaptive_first_reply": FIRST_REPLY,
        "classes_after_adaptive_first_reply": 324,
        "adaptive_first_second_cases": len(starts) * CLASSES,
        "minimum_adaptive_references": 4,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    result = upper()
    if args.exhaustive:
        try:
            result.update(lower())
        except ImportError as error:
            parser.error(f"--exhaustive requires NumPy and Numba ({error})")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
