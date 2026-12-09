"""Certify closed pure braids with trivial strand deletions using Milnor invariants.

The input is an Artin braid word, read from top to bottom. Positive generators
take the left strand over the right; components are numbered from 1 at the top
and oriented downward. With the meridian convention used here, a positive
crossing on an understrand transports M to O^-1 M O, where O is the overstrand
meridian. A positive full twist has linking number +1.

For a pure braid the accumulated right conjugator of strand j is a longitude.
Changing its framing adds powers of its own meridian, which drops out of the
nonrepeating coefficient mu(i1,...,ir,j). Only the closed-link certificate
below checks that Milnor's usual indeterminacy vanishes. The braid calculation
alone does not identify an arbitrary polygonal embedding with that closure.

Artin, Theory of braids (1947), https://doi.org/10.2307/1969218
Milnor, Link groups (1954), https://doi.org/10.2307/1969685
Milnor, Isotopy of links (1957), https://doi.org/10.1515/9781400879915-022
Meilhan, Linking number and Milnor invariants, https://arxiv.org/abs/1812.03319
"""

from argparse import ArgumentParser
from dataclasses import asdict, dataclass
from itertools import combinations, permutations
from json import dumps
from math import gcd


def inverse(word):
    return tuple(-g for g in reversed(word))


def commutator(a, b):
    return (*a, *b, *inverse(a), *inverse(b))


def power(word, k):
    return tuple(word) * k if k >= 0 else inverse(word) * (-k)


def free_reduce(word):
    out = []
    for g in word:
        if out and out[-1] == -g:
            out.pop()
        else:
            out.append(g)
    return tuple(out)


def _check(n, word):
    if type(n) is not int or n < 1 or any(type(g) is not int or not 0 < abs(g) < n for g in word):
        raise ValueError("invalid strand count or Artin generator")


def _crossings(n, word):
    """Yield generator, zero-based lane, left and right one-based component numbers."""
    slots = list(range(1, n + 1))
    for g in word:
        i = abs(g) - 1
        yield g, i, slots[i], slots[i + 1]
        slots[i], slots[i + 1] = slots[i + 1], slots[i]
    if slots != list(range(1, n + 1)):
        raise ValueError("closure must be presented by a pure braid")


def delete_strand(n, word, strand):
    """Forget a named strand, tracking its changing lane before each crossing."""
    word = tuple(word)
    _check(n, word)
    if type(strand) is not int or strand not in range(1, n + 1):
        raise ValueError("invalid strand to delete")
    missing = strand - 1
    out = []
    for g, i, left, right in _crossings(n, word):
        if left == strand:
            missing = i + 1
        elif right == strand:
            missing = i
        else:
            out.append((1 if g > 0 else -1) * (i + 1 - (missing < i)))
    return free_reduce(out)


def artin_identity(n, word, *, max_letters=1_000_000):
    """Use exact free words, independently of the nilpotent Milnor computation.

    A letter limit prevents exponential growth in freely reduced Artin images.
    Exceeding it is inconclusive and is reported as an error.
    """
    word = tuple(word)
    _check(n, word)
    word = free_reduce(word)
    meridians = [(i,) for i in range(1, n + 1)]
    for g in word:
        i = abs(g) - 1
        a, b = meridians[i : i + 2]
        over, under = (a, b) if g > 0 else (b, a)
        if 2 * len(over) + len(under) > max_letters:
            raise ValueError("exact Artin word limit exceeded")
        change = over if g > 0 else inverse(over)
        new = free_reduce((*inverse(change), *under, *change))
        meridians[i : i + 2] = (new, over) if g > 0 else (over, new)
    return meridians == [(i,) for i in range(1, n + 1)]


def milnor_mu(n, word, indices):
    """One nonrepeating integer coefficient of the based pure braid longitude.

    Map X_i to the elementary matrix E(k,k+1) at its position in the desired
    monomial, all others to zero. The upper-right entry is exactly the desired
    Magnus coefficient: to reach the last column from the first, a product
    must use each consecutive elementary matrix in order. A meridian remains
    a transvection I+v*w (w*v=0). Conjugation and longitude transport therefore
    need only integer vectors and scalar products.
    """
    word, indices = tuple(word), tuple(indices)
    _check(n, word)
    if (
        len(indices) < 2
        or len(set(indices)) != len(indices)
        or any(type(i) is not int or i not in range(1, n + 1) for i in indices)
    ):
        raise ValueError("need at least two distinct strand indices")
    m = len(indices)
    basis = [[int(i == j) for j in range(m)] for i in range(m)]
    vec = {i: ([0] * m, [0] * m) for i in range(1, n + 1)}
    for k, i in enumerate(indices[:-1]):
        vec[i] = basis[k], basis[k + 1]
    row = basis[0]
    for g, _, left, right in _crossings(n, word):
        sign = 1 if g > 0 else -1
        over, under = (left, right) if sign > 0 else (right, left)
        v, w = vec[over]
        if under == indices[-1]:
            c = sign * sum(x * y for x, y in zip(row, v))
            row = [a + c * b for a, b in zip(row, w)]
        u, t = vec[under]
        # (I-s v*w) (I+u*t) (I+s v*w) = I+u'*t'.
        c = sign * sum(x * y for x, y in zip(w, u))
        d = sign * sum(x * y for x, y in zip(t, v))
        vec[under] = ([a - c * b for a, b in zip(u, v)], [a + d * b for a, b in zip(t, w)])
    return row[-1]


def diagram_mu123(words):
    """Triple Milnor number directly from an oriented algebraically split closed diagram.

    Components are ordered as supplied. A crossing is (id, over, sign). This
    independent computation uses Wirtinger longitude transport through degree
    two and requires zero pairwise linking. It assumes the input is a classical
    oriented diagram. For geometric use, obtain it from exact_diagram.
    """
    if len(words) != 3:
        raise ValueError("expected three components")
    sites = {}
    for i, row in enumerate(words):
        for k, over, s in row:
            if type(over) is not bool or s not in (-1, 1):
                raise ValueError("invalid crossing visit")
            site = sites.setdefault(k, {})
            if over in site:
                raise ValueError("each crossing must have one over- and one underpass")
            site[over] = (i, s)
    if any(len(hit) != 2 or hit[True][1] != hit[False][1] for hit in sites.values()):
        raise ValueError("incomplete crossing or inconsistent signs")
    # At an overpass on component i the Wirtinger meridian is W^-1 x_i W.
    # Record exponent sums of W in the other generators; these determine the
    # degree-two coefficient of its conjugate, independent of self-framing.
    prefixes = {}
    for i, row in enumerate(words):
        exponents = [0, 0, 0]
        for k, over, s in row:
            if over:
                prefixes[k] = tuple(exponents)
            else:
                exponents[sites[k][True][0]] += s
        if any(e for j, e in enumerate(exponents) if i != j):
            raise ValueError("nonzero pairwise linking; integral triple coefficient not certified")
    # Coefficient X1 X2 in the longitude of component 3, a product of signed
    # overmeridians. It includes single-factor conjugation and cross terms.
    mu, first = 0, 0
    for k, over, s in words[2]:
        if over:
            continue
        i = sites[k][True][0]
        if i == 0:
            mu += s * prefixes[k][1]
            first += s
        elif i == 1:
            mu += s * (first - prefixes[k][0])
    return mu


def diagram_milnor(words, indices):
    """Integer nonrepeating Milnor number from a *classical*, ordered, oriented link diagram.

    Repeated Wirtinger substitutions increase the correct meridian degree by
    one per pass. The matrices extract one Magnus monomial as in milnor_mu.
    All shorter cyclic subsequences contributing to the closed-link
    indeterminacy are checked. Refuse if any is nonzero. This routine alone
    does not certify that proper sublinks are unlinks, even if their mu vanish.
    """
    words, indices = tuple(tuple(w) for w in words), tuple(indices)
    n = len(words)
    if (
        len(indices) < 2
        or len(set(indices)) != len(indices)
        or any(type(i) is not int or not 1 <= i <= n for i in indices)
    ):
        raise ValueError("expected distinct one-based component indices")
    hits = {}
    for i, row in enumerate(words, 1):
        for k, over, sign in row:
            site = hits.setdefault(k, {})
            if type(over) is not bool or sign not in (-1, 1) or over in site:
                raise ValueError("invalid crossing visit")
            site[over] = (i, sign)
    if any(len(s) != 2 or s[True][1] != s[False][1] for s in hits.values()):
        raise ValueError("incomplete crossing or inconsistent signs")

    def extract(ids):
        m = len(ids)
        basis = [tuple(int(i == j) for i in range(m)) for j in range(m)]
        zero = (0,) * m
        initial = {i: (zero, zero) for i in range(1, n + 1)}
        for j, i in enumerate(ids[:-1]):
            initial[i] = basis[j], basis[j + 1]
        arcs = {k: initial[site[True][0]] for k, site in hits.items()}
        for _ in range(m - 1):
            updated = {}
            first = basis[0]
            for i, word in enumerate(words, 1):
                u, t = initial[i]
                for k, over, s in word:
                    if over:
                        updated[k] = (u, t)
                        continue
                    v, w = arcs[k]
                    if i == ids[-1]:
                        e = s * sum(x * y for x, y in zip(first, v))
                        first = tuple(a + e * b for a, b in zip(first, w))
                    c = s * sum(x * y for x, y in zip(w, u))
                    d = s * sum(x * y for x, y in zip(t, v))
                    u, t = tuple(a - c * b for a, b in zip(u, v)), tuple(a + d * b for a, b in zip(t, w))
            arcs = updated
        return first[-1]

    for size in range(2, len(indices)):
        for sub in combinations(indices, size):
            for p in range(size):
                if extract(sub[p:] + sub[:p]):
                    raise ValueError("nonzero lower Milnor coefficient; integer not certified")
    return extract(indices)


def last_strand_twist(n, i):
    """The standard pure generator A_(i,n), a twist of the last strand about strand i."""
    if not 1 <= i < n:
        raise ValueError("expected 1 <= i < n")
    prefix = tuple(range(n - 1, i, -1))
    return (*prefix, i, i, *inverse(prefix))


def brunnian_family(n):
    """Left-nested commutator of A_(1,n), ..., A_(n-1,n); works for every n >= 2.

    Deleting the last strand kills all factors, deleting strand i kills its
    factor. Thus every proper deletion is an identity braid. With the last
    meridian killed, each factor acts trivially on the remaining free group.
    Its last longitude has linear term X_i. The leading Magnus term of the
    iterated commutator is the same iterated Lie bracket of the X_i, since
    [1+P,1+Q] begins with PQ-QP. Its X1...X(n-1) coefficient is +1.
    The kth power has k times the entire leading term. All proper-subsequence
    invariants vanish, so these are integers for the unbased closure as well.
    """
    if type(n) is not int or n < 2:
        raise ValueError("at least two strands required")
    w = last_strand_twist(n, 1)
    for i in range(2, n):
        w = free_reduce(commutator(w, last_strand_twist(n, i)))
    return w


@dataclass(frozen=True)
class ClosedCertificate:
    ordered_mu: int
    unoriented_divisor: int
    deletion_words: tuple


def certify(n, word):
    """Verify all one-strand deletions are identity braids and return closed-link invariants.

    Closing any identity deletion gives an unlink. Its sublinks are unlinks,
    so *every* proper subsequence invariant in the indeterminacy vanishes.
    Cyclic symmetry permits fixing terminal index n. Taking the gcd over the
    remaining permutations gives a relabelling- and orientation-independent
    divisor. Every full-index coefficient changes sign on reversing any single
    component. Zero does not establish that a link is trivial.
    """
    word = tuple(word)
    _check(n, word)
    if n < 2:
        raise ValueError("need at least two components")
    deletions = tuple(delete_strand(n, word, i) for i in range(1, n + 1))
    if not all(artin_identity(n - 1, w) for w in deletions):
        raise ValueError("a strand deletion is a nonidentity braid; closed-link certificate unavailable")
    if not free_reduce(word):
        return ClosedCertificate(0, 0, deletions)
    ordered = milnor_mu(n, word, tuple(range(1, n + 1)))
    divisor = abs(ordered)
    for p in permutations(range(1, n)):
        if divisor == 1:
            break
        divisor = gcd(divisor, milnor_mu(n, word, (*p, n)))
    return ClosedCertificate(ordered, divisor, deletions)


if __name__ == "__main__":
    p = ArgumentParser(description="Certify the Milnor divisor of a pure braid with trivial deletions")
    p.add_argument("strands", type=int)
    p.add_argument("word", type=int, nargs="*")
    args = p.parse_args()
    print(dumps(asdict(certify(args.strands, args.word))))
