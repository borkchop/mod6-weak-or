"""Step 2: exact CRT factorisations on the weight slice.

For each (n, w) and each symmetric pair (g2, g3) the Z/6 Gram matrix is
    G(x, y) = CRT( g2(|x\\y|) mod 2 , g3(|x\\y|) mod 3 ),   x, y in J(n, w).
Reported per row:
  M         = |S| = binom(n, w)
  rank2     = rank_{F_2} G_2   (exact; certified sample, see mvlib.certified_sample)
  rank3     = rank_{F_3} G_3
  m         = max(rank2, rank3)  (CRT packs both factorisations into the same coordinates)
  bad       = exact number of ordered pairs (x,y) with  [x == y and G != 0]  or
              [x != y and G == 0], computed from the distance distribution
              #{(x,y): |x\\y| = s} = M binom(w,s) binom(n-w,s)  (G depends only on s).
When M <= EXPLICIT the factorisation U, V in (Z/6)^{M x m} is written to
families/n{n}_w{w}_{name}.npz for the standalone verifier (verify_mv6.py).

usage: python3 s2_crt_slice.py n [n ...]      (appends to s2_crt_slice.tsv)
"""
import os
import sys
import time
from math import comb, log

import numpy as np

import mvlib
import pairs

OUT = os.path.join(mvlib.HERE, "s2_crt_slice.tsv")
FAM = os.path.join(mvlib.HERE, "families")
FULL = 4000          # use every slice point as the column set up to this size
RANKCAP = 14000      # skip exact rank (report the bound binom(n,d)) above this
EXPLICIT = 13000     # write explicit vectors up to this family size


def candidate_pairs(w):
    out = {"bbr": pairs.bbr_pair(w), "exact3": pairs.exact3_pair(w), "search": pairs.search_pair(w)}
    return out


def rank_and_factor(P, n, w, c, p, rng, want_factor):
    d = len(c)
    N = len(P)
    if d == 0:
        return 0, True, (np.zeros((N, 0), np.uint8), np.zeros((0, N), np.uint8)) if want_factor else None
    table = mvlib.gtable(c, p, w)
    if d > min(w, n - w):
        return None, False, None
    if comb(n, d) > RANKCAP:
        return None, False, None
    if N <= FULL:
        idx, cert = np.arange(N), True
    else:
        idx, _, cert = mvlib.certified_sample(P, n, d, p, rng)
    S = P[idx]
    if not want_factor:
        r, _ = mvlib.fp_run(mvlib.gram_block(S, S, w, table), p)
        return r, cert, None
    r, piv, E = mvlib.fp_run(mvlib.gram_block(S, P, w, table), p, mode=1)
    U = mvlib.gram_block(P, P[piv], w, table)          # N x r  (columns = pivot columns of G)
    return r, cert, (U, E)


def crt(U2, U3, m):
    N = U2.shape[0]
    A = np.zeros((N, m), dtype=np.int64)
    B = np.zeros((N, m), dtype=np.int64)
    A[:, :U2.shape[1]] += 3 * U2.astype(np.int64)
    B[:, :U3.shape[1]] += 4 * U3.astype(np.int64)
    return ((A + B) % 6).astype(np.uint8)


def main(ns):
    rng = np.random.default_rng(6)
    os.makedirs(FAM, exist_ok=True)
    new = not os.path.exists(OUT)
    f = open(OUT, "a")
    if new:
        f.write("n\tw\tpair\td2\td3\tbinom_n_d2\tbinom_n_d3\trank2\trank3\tm\tM\tbad\tcertified\t"
                "c_eff\tg2_coeffs\tg3_coeffs\tseconds\n")
    for n in ns:
        for w in sorted({n // 2 - 2, n // 2 - 1, n // 2}):
            P = mvlib.slice_points(n, w)
            N = len(P)
            for name, (c2, c3) in candidate_pairs(w).items():
                t = time.time()
                assert pairs.first_common_zero(c2, c3, w) is None
                t2, t3 = mvlib.gtable(c2, 2, w), mvlib.gtable(c3, 3, w)
                bad = sum(N * comb(w, s) * comb(n - w, s) for s in range(1, w + 1) if t2[s] == 0 and t3[s] == 0)
                bad += N if (t2[0] or t3[0]) else 0
                want = N <= EXPLICIT
                r2, k2, F2 = rank_and_factor(P, n, w, c2, 2, rng, want)
                r3, k3, F3 = rank_and_factor(P, n, w, c3, 3, rng, want)
                b2, b3 = comb(n, len(c2)), comb(n, len(c3))
                m = None if (r2 is None or r3 is None) else max(r2, r3)
                mm = m if m is not None else max(b2, b3)
                ceff = log(N) * log(log(mm)) / log(mm) ** 2 if mm > 2 else float("nan")
                row = (n, w, name, len(c2), len(c3), b2, b3, r2 if r2 is not None else "bound",
                       r3 if r3 is not None else "bound", m if m is not None else f"<={mm}", N, bad,
                       int(k2 and k3), round(ceff, 4), c2, c3, round(time.time() - t, 2))
                f.write("\t".join(map(str, row)) + "\n")
                f.flush()
                print(*row[:14], flush=True)
                if want and F2 is not None and F3 is not None and bad == 0:
                    (U2, E2), (U3, E3) = F2, F3
                    U = crt(U2, U3, m)
                    V = crt(E2.T, E3.T, m)
                    np.savez_compressed(os.path.join(FAM, f"n{n}_w{w}_{name}.npz"), U=U, V=V,
                                        meta=np.array([n, w, m, N]))
    f.close()


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]])
