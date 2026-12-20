#!/usr/bin/env python3
"""b = sum x_i gate: minimum F2-degree of q with q(0)=0 and q = 1 on S\\{0},
S = {x : 3 | |x|}.  (If deg q < d_min, q must vanish somewhere on S\\{0}, so the
trivial separator Q = 1 - b^2 -- i.e. B_3 = 0 -- is unavailable.)

General (non-symmetric) exact for N <= 14 by F2 elimination, with
  primal: an ANF of degree d_min, re-evaluated on the whole cube;
  dual:   an odd set X of points of S\\{0} with every monomial of degree
          <= d_min - 1 contained in an even number of them (sum of the
          constraints gives 0 = 1), checked independently.
Symmetric exact (q = sum c_j C(w, j) mod 2) for N <= 30.
"""
from __future__ import annotations

import sys
from itertools import combinations
from math import comb


def monos(n, d):
    out = []
    for k in range(1, d + 1):
        for c in combinations(range(n), k):
            out.append(sum(1 << i for i in c))
    return out


def feasible(n, d):
    ms = monos(n, d)
    pts = [x for x in range(1, 1 << n) if bin(x).count("1") % 3 == 0]
    piv = {}  # pivot bit -> (row, rhs, combo)
    for ci, x in enumerate(pts):
        row = 0
        for i, m in enumerate(ms):
            if m & x == m:
                row |= 1 << i
        rhs, combo = 1, 1 << ci
        while row:
            b = row.bit_length() - 1
            if b not in piv:
                piv[b] = (row, rhs, combo)
                break
            r2, h2, c2 = piv[b]
            row ^= r2; rhs ^= h2; combo ^= c2
        else:
            if rhs:
                X = [pts[i] for i in range(len(pts)) if combo >> i & 1]
                return None, X, ms
    # back-substitute a solution
    sol = 0
    for b in sorted(piv):
        row, rhs, _ = piv[b]
        rest = row & ~(1 << b)
        val = rhs ^ (bin(rest & sol).count("1") & 1)
        if val:
            sol |= 1 << b
    return [ms[i] for i in range(len(ms)) if sol >> i & 1], None, ms


def check_primal(n, anf):
    for x in range(1 << n):
        v = 0
        for m in anf:
            v ^= (m & x == m)
        if x == 0 and v:
            return False
        if x and bin(x).count("1") % 3 == 0 and v != 1:
            return False
    return True


def check_dual(n, d, X):
    if len(X) % 2 == 0:
        return False
    for m in [0] + monos(n, d):  # constant term excluded from q, but include 0? q(0)=0 fixes c_0=0
        if m == 0:
            continue
        if sum(1 for x in X if m & x == m) % 2:
            return False
    return all(x and bin(x).count("1") % 3 == 0 for x in X)


def sym_min(n):
    ws = list(range(3, n + 1, 3))
    for d in range(1, n + 1):
        # solve over F2: sum_j c_j C(w,j) = 1 for w in ws, j = 1..d
        rows = [([comb(w, j) % 2 for j in range(1, d + 1)], 1) for w in ws]
        piv = {}
        ok = True
        for r, h in rows:
            r = int("".join(map(str, r[::-1])), 2)
            while r:
                b = r.bit_length() - 1
                if b not in piv:
                    piv[b] = (r, h); break
                r2, h2 = piv[b]; r ^= r2; h ^= h2
            else:
                if h:
                    ok = False; break
        if ok:
            return d
    return None


def main():
    print("N\td_min_general\tprimal_ok\tdual_ok(d_min-1)\tdual_size\tanf_terms\td_min_symmetric", flush=True)
    for n in range(3, 15):
        d = 1
        while True:
            anf, X, _ = feasible(n, d)
            if anf is not None:
                break
            lastX, lastd = X, d
            d += 1
        pok = check_primal(n, anf)
        dok = check_dual(n, d - 1, lastX) if d > 1 else "n/a"
        print(f"{n}\t{d}\t{pok}\t{dok}\t{len(lastX) if d > 1 else 0}\t{len(anf)}\t{sym_min(n)}", flush=True)
    for n in range(15, 31):
        print(f"{n}\t-\t-\t-\t-\t-\t{sym_min(n)}", flush=True)


if __name__ == "__main__":
    import signal
    signal.alarm(300)  # hard 5-minute cap for the whole script
    sys.exit(main())
