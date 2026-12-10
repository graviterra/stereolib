"""Exhaust panel component types for small weights, then replay the C240 fixed panels."""

from itertools import combinations
from math import comb


def partitions(n, least=1):
    if n == 0:
        yield ()
    for size in range(least, n + 1):
        for rest in partitions(n - size, size):
            yield (size, *rest)


def weight_vectors(q, k):
    for positions in combinations(range(q), k):
        yield sum(1 << i for i in positions)


def check_minima():
    for q in range(2, 11, 2):
        for k in range(q + 1):
            values = list(weight_vectors(q, k))
            smallest = q
            # Relabel the indistinguishable block variables. Every panel's row
            # space has a canonical forest with grounded bits and ungrounded paths.
            for grounded in range(q + 1):
                for sizes in partitions(q - grounded):
                    if q - len(sizes) >= smallest:
                        continue
                    rows = [1 << i for i in range(grounded)]
                    pos = grounded
                    for size in sizes:
                        rows.extend(3 << i for i in range(pos, pos + size - 1))
                        pos += size
                    signatures = {tuple((v & row).bit_count() % 2 for row in rows)
                                  for v in values}
                    if len(signatures) == len(values):
                        smallest = q - len(sizes)
            s = min(k, q-k)
            u = (q+2)//(s+2) if s % 2 else q//(s+1)
            assert smallest == q-u, (q, k, smallest, u)


def check_240():
    a = "010000100100001011100010"
    b = "010000101111011011100010"
    panel = [(9, i) for i in (33, 57, 81, 105)] + [(232, i) for i in (208, 184, 160, 136)]
    signatures = set()
    achiral = 0
    for v in weight_vectors(10, 4):
        blocks = [b if v >> i & 1 else a for i in range(10)]
        u, t = "".join(blocks[:5]), "".join(blocks[5:])
        h = u + t[::-1]
        assert h.count("1") == 96
        signature = tuple(h[i-1] == h[j-1] for i, j in panel)
        assert signature not in signatures
        signatures.add(signature)
        matching_four = all(h[i-1] == h[240-i] for i in (9, 33, 57, 81))
        assert matching_four == (u == t)
        achiral += matching_four
    assert achiral == 10 and len(signatures) == comb(10, 4) == 210


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this verification")
    check_minima()
    check_240()
    print("Exact fixed-panel formula checked through ten blocks. All 210 C240 signatures distinct.")
