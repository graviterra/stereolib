"""Fraction-free row reduction for the two six-label checks.

Each coordinate is a linear form in the remaining free variables, scaled
by the last pivot. Pack the coefficients as a single signed integer.
Rows have norm <= 5 in at most 16 columns. The scaled coefficient of
each free variable is a signed minor, at most 5**16 by Hadamard. Even
sums of 32 such entries fit strictly inside one signed radix digit.
The packed product in the pivot update is only by a scalar, and division
is exact before the new digits are read. See collapse-six.tex.
"""

from itertools import product

SHIFT = 64
BASE = 1 << SHIFT
HALF = BASE // 2
SIGNS = (1, -1)


def variables(n):
    if not 1 <= n <= 16:
        raise ValueError("Unsupported number of columns")
    return tuple(BASE**j for j in range(n))


def impose(forms, scale, expression):
    """Impose one independent row. Zero coordinates are forbidden here."""
    if not expression:
        return forms, scale
    low = abs(expression) & -abs(expression)
    shift = ((low.bit_length() - 1) // SHIFT) * SHIFT
    bias = ((1 << shift) // 2) + (HALF << shift)

    def digit(value):
        return (((value + bias) >> shift) & (BASE - 1)) - HALF

    pivot = digit(expression)
    updated = []
    for value in forms:
        numerator = pivot * value - digit(value) * expression
        if not numerator:
            return None
        quotient, rem = divmod(numerator, scale)
        if rem:
            raise ArithmeticError("Nonintegral pivot update")
        updated.append(quotient)
    return tuple(updated), pivot


def self_test():
    """Compare independence decisions with small, explicitly solved systems."""
    for a, b, c in product((-2, -1, 1, 2), repeat=3):
        forms = variables(3)
        # a*x + b*y = b*y + c*z = 0, hence a*x = c*z.
        for first, last in ((0, 2), (2, 0)):
            x, y = forms[first], forms[1]
            u, scale = impose(forms, 1, a * x + b * y)
            w, _ = impose(u, scale, b * u[1] + c * u[last])
            if a * w[first] != c * w[last] or a * w[first] != -b * w[1]:
                raise AssertionError("Bad signed pivot")
            if impose(u, scale, u[1]) is not None:
                raise AssertionError("Missed forced zero")
