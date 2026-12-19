"""Explicit constructions of binary codes with no nonzero weight divisible by M, verified by
brute force over all 2^N codewords.  Columns are given as integers (bit j = row j)."""
import sys
def simplex_cols(k, drop=()):
    return [c for c in range(1, 1 << k) if c not in set(drop)]
def direct_sum(*blocks):
    # blocks: (k, cols); returns (N, cols) with block-diagonal rows
    cols = []; off = 0
    for k, cs in blocks:
        cols += [c << off for c in cs]; off += k
    return off, cols
def weights(N, cols):
    from collections import Counter
    W = Counter()
    for x in range(1, 1 << N):
        W[sum(bin(x & c).count('1') & 1 for c in cols)] += 1
    return W
def check(name, M, N, cols):
    W = weights(N, cols)
    bad = sum(v for w, v in W.items() if w % M == 0)
    print(f"{name}: M={M} N={N} length={len(cols)} bad={bad} weights={dict(sorted(W.items()))}")
    return bad == 0
if __name__ == "__main__":
    ident = lambda a: (a, [1 << i for i in range(a)])
    # I_7 (+) S_5  (length 38)
    check("I7+S5", 12, *direct_sum(ident(7), (5, simplex_cols(5))))
    # I_7 (+) S_5 punctured at {p1, p2, p1+p2, p4}: weights 13..16  (length 34)
    check("I7+S5-{1,2,3,8}", 12, *direct_sum(ident(7), (5, simplex_cols(5, drop=(1, 2, 3, 8)))))
