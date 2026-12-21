"""Step 1: monomial collapse on the weight slice J(n,w).

For p in {2,3} and degree d, compute m_p = rank_{F_p}(A_d) where A_d has one row
per monomial x^T (|T| <= d) and one column per slice point.  Compare with the
free count sum_{j<=d} binom(n,j) and with binom(n,d).

Exactness: rank_{F_p}(A_d) <= rank_Q(A_d) = binom(n,d) (d <= min(w,n-w)), so a
random column sample reaching binom(n,d) certifies the exact value.  For slices
with at most FULL columns the whole matrix is used.

usage: python3 s1_slice_monomial_rank.py n [n ...]   (appends to s1_slice_monomial_rank.tsv)
"""
import os
import sys
import time
from math import comb

import numpy as np

import mvlib

FULL = 6000
OUT = os.path.join(mvlib.HERE, "s1_slice_monomial_rank.tsv")


def main(ns):
    rng = np.random.default_rng(20261221)
    new = not os.path.exists(OUT)
    with open(OUT, "a") as f:
        if new:
            f.write("n\tw\td\tp\tfree_monomials\tbinom_n_d\trank_Fp\tcolumns_used\tcertified\tseconds\n")
        for n in ns:
            for w in sorted({n // 2 - 2, n // 2 - 1, n // 2}):
                P = mvlib.slice_points(n, w)
                for d in (2, 3, 4):
                    if d > min(w, n - w):
                        continue
                    for p in (2, 3):
                        t = time.time()
                        if len(P) <= FULL:
                            r, _ = mvlib.fp_run(mvlib.monomial_matrix(P, n, d), p)
                            used, cert = len(P), True
                        else:
                            idx, r, cert = mvlib.certified_sample(P, n, d, p, rng)
                            used = len(idx)
                        free = sum(comb(n, j) for j in range(d + 1))
                        row = (n, w, d, p, free, comb(n, d), r, used, int(cert), round(time.time() - t, 2))
                        f.write("\t".join(map(str, row)) + "\n")
                        f.flush()
                        print(*row, flush=True)


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]])
