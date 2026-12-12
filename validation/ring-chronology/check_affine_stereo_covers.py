"""Compare the disjoint-group cover theorem with exact set cover on up to four sites."""
from functools import cache


def subspaces(n):
    """Construct each linear subspace by adjoining vectors outside smaller subspaces."""
    pending = [frozenset({0})]
    seen = set(pending)
    for space in pending:
        for vector in range(1, 1 << n):
            if vector in space:
                continue
            larger = space.union(x ^ vector for x in space)
            if larger not in seen:
                seen.add(larger)
                pending.append(larger)
    return pending


def flip_groups(unused):
    """Every partial partition: fix the first site, or place it in one flip group."""
    if not unused:
        yield ()
        return
    first = unused & -unused
    rest = unused ^ first
    yield from flip_groups(rest)
    subset = rest
    while True:
        for other in flip_groups(rest ^ subset):
            yield (first | subset, *other)
        if not subset:
            break
        subset = (subset - 1) & rest


def mask(words):
    return sum(1 << w for w in words)


def record_supports(n):
    supports = set()
    for groups in flip_groups((1 << n) - 1):
        rows = {0}
        for group in groups:
            rows |= {w ^ group for w in rows}
        for base in range(1 << n):
            supports.add(mask(w ^ base for w in rows))
    return supports


def packing_number(space):
    # Disjoint words occupy exactly the positions in their union.
    best = {0: 0}
    for word in space - {0}:
        for occupied, count in list(best.items()):
            if occupied & word == 0:
                union = occupied | word
                best[union] = max(best.get(union, 0), count + 1)
    return max(best.values())


def minimum_cover(target, records):
    allowed = sorted((r for r in records if r & target == r),
                     key=int.bit_count, reverse=True)

    @cache
    def solve(left):
        if left == 0:
            return 0
        first = left & -left
        if any(left & r == left for r in allowed):
            return 1
        return 1 + min(solve(left & ~r) for r in allowed if r & first)

    return solve(target)


def main():
    for n in range(1, 5):
        records = record_supports(n)
        count = 0
        for space in subspaces(n):
            size = len(space) >> packing_number(space)
            translates = {mask(w ^ base for w in space) for base in range(1 << n)}
            for target in translates:
                actual = minimum_cover(target, records)
                if actual != size:
                    raise AssertionError((n, target, actual, size))
            count += len(translates)
        print(f"{n} sites: exact minimum verified on {count} nonempty affine relations")


if __name__ == "__main__":
    main()
