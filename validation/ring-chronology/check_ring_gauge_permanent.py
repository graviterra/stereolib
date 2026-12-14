"""Check character permanents by direct multiplication over roots of unity.

Use one monomial for every multiset of columns. No partition identity or
field arithmetic is used to evaluate the permanent. All groups here are
products of cyclic groups of powers of a single prime.
"""

import json
from itertools import product
from math import comb, factorial, prod


def require(condition):
    if not condition:
        raise AssertionError("Character permanent verification failed")


def check(prime, orders):
    points = list(product(*(range(n) for n in orders)))
    size = len(points)
    period = max(orders)
    # Exponents of a primitive root of order 'period' in each table row.
    radix = size + 1
    columns = [radix**j for j in range(size)]
    terms = {0: [1] + [0] * (period - 1)}
    for row in points:
        exponents = [
            sum(x * y * (period // n) for x, y, n in zip(row, col, orders, strict=True))
            % period
            for col in points
        ]
        result = {}
        for key, counts in terms.items():
            for increment, shift in zip(columns, exponents, strict=True):
                new = key + increment
                if new not in result:
                    result[new] = [0] * period
                out = result[new]
                for k, count in enumerate(counts):
                    out[(k + shift) % period] += count
        terms = result

    require(len(terms) == comb(2 * size - 1, size))
    nonzero = 0
    for key, counts in terms.items():
        multiplicities = [key // place % radix for place in columns]
        scale = prod(factorial(n) for n in multiplicities)
        require(sum(counts) * scale == factorial(size))
        # A full coset of the subgroup of prime order sums to zero.
        # Subtract such cosets and confirm that only a constant remains.
        step = period // prime
        for j in range(step):
            common = counts[j + period - step]
            for k in range(j, period, step):
                counts[k] -= common
        require(not any(counts[1:]))
        permanent = counts[0] * scale
        trivial = all(
            sum(a * col[i] for a, col in zip(multiplicities, points, strict=True))
            % order
            == 0
            for i, order in enumerate(orders)
        )
        require(bool(permanent) == trivial)
        if trivial:
            nonzero += 1
            leading = (-1) ** (size - 1) * factorial(size)
            modulus = prime ** (1 + (size - 1) // (prime - 1))
            require((permanent - leading) % modulus == 0)
    return {"multisets": len(terms), "nonzero": nonzero}


if __name__ == "__main__":
    cases = (
        (2, (2,)),
        (3, (3,)),
        (2, (4,)),
        (2, (2, 2)),
        (5, (5,)),
        (7, (7,)),
        (2, (8,)),
        (2, (4, 2)),
        (2, (2, 2, 2)),
        (3, (9,)),
        (3, (3, 3)),
    )
    print(
        json.dumps(
            {" x ".join(map(str, group)): check(p, group) for p, group in cases},
            indent=2,
        )
    )
