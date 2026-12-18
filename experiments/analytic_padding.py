"""Independent finite arithmetic and a tiny exhaustive check of the average."""
from collections import Counter
from fractions import Fraction
from math import comb, prod

from support_forensics import anf, degree, tensor_rank_probe, wt


def full(n, d):
    return prod((1 << n) - (1 << i) for i in range(d))


def exact_average(n, d, s):
    # Base degree < d. Every singular tuple and every tuple in H=0
    # contributes +1. Other tuples cancel in pairs.
    return 1 - Fraction(full(n, d) - full(n-s, d), 1 << (n*d))


def check_average():
    n, d, s = 5, 3, 2
    h = (1 << s)-1
    base = [wt(x) % 2 for x in range(1 << n)]
    P = [int(not x & h and wt(x) % 3 == 0) for x in range(1 << n)]
    assert degree(P) == s+2
    top = [t for t in range(1 << n) if wt(t) == d and t & h]
    counts = Counter()
    for bits in range(1 << len(top)):
        c = anf(base, 2)
        for i, t in enumerate(top):
            c[t] ^= bits >> i & 1
        q = anf(c, 2)
        assert all(P[x]*(1-q[x]) == int(x == 0) for x in range(1 << n))
        _, a, b = tensor_rank_probe(n, d, q)
        counts[Fraction(a, b)] += 1
    mean = sum(a*b for a, b in counts.items()) / sum(counts.values())
    assert mean == exact_average(n, d, s) <= Fraction(1 << d, 1 << n)
    print("tiny top completions", sum(counts.values()), "mean", mean,
          "bias counts", [(str(a), b) for a, b in sorted(counts.items())])


def rank_bounds():
    m, p, s = 2**5, 3**3, 20
    n, d = m*p-1, s+p-1
    assert m-1 < d < n and s*d >= n
    average = exact_average(n, d, s)
    assert average <= Fraction(1 << d, 1 << n)
    # P is Boolean. Rank3(A) <= D_d even before using the coarser 2d.
    D = lambda k: sum(comb(n, i) for i in range(k+1))
    print("N d s lower_ar", n, d, s, n-d)
    for k in (2*d, d):
        upper = D(k)*D(d)
        assert upper < 1 << n
        print("D(k) D(d) product below 2^b for k, b =", k, upper.bit_length())
    # Exact number of points of P=1 and the top coefficient on s header
    # and p-1 tail positions, whose only supported subset is the empty one.
    assert n-s >= p-1
    print("support size", sum(comb(n-s, j) for j in range(0, n-s+1, p)))
    print("top coefficient mod 3", (-1)**d % 3)


if __name__ == "__main__":
    check_average()
    rank_bounds()
