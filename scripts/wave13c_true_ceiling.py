#!/usr/bin/env python3
"""Exact symmetric ceiling via the TRUE F_3 origin degree.

A symmetric separator in span{C(w,j) : j<=K} is sufficient for
o_{F_3}(Z(q)) <= K, but it is not necessary: |S_N| is divisible by 3
for N>=3, so averaging a separator over S_N is not valid in F_3.
This script accepts a symmetric separator immediately, and otherwise
asks the bit-packed interpolator whether any degree-<=K separator exists.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from math import comb

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OD = os.environ.get("WAVE13C_OD", "/tmp/od_leq")


def binom2(n, k):
    return 1 if 0 <= k <= n and (n & k) == k else 0


def q_of_mask(mask, w, d):
    s = 0
    for j in range(1, d + 1):
        if (mask >> (j - 1)) & 1 and binom2(w, j):
            s ^= 1
    return s


def sym_P_exists(N, K, zeros):
    # c_0 = 1; variables c_1..c_K
    if K == 0:
        return all(w == 0 for w in zeros)
    rows = []
    rhs = []
    for w in zeros:
        if w == 0:
            continue
        rows.append([comb(w, j) % 3 for j in range(1, K + 1)])
        rhs.append(2)
    if not rows:
        return True
    m = K
    A = [list(r) + [b] for r, b in zip(rows, rhs)]
    n = len(A)
    row = 0
    for col in range(m):
        piv = next((i for i in range(row, n) if A[i][col] % 3), None)
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        if A[row][col] == 2:
            A[row] = [(2 * v) % 3 for v in A[row]]
        for i in range(n):
            if i != row and A[i][col]:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[row][j]) % 3 for j in range(m + 1)]
        row += 1
        if row == n:
            break
    return not any(A[i][m] % 3 for i in range(row, n))


def truth(N, mask, d):
    return "".join(str(q_of_mask(mask, bin(x).count("1"), d)) for x in range(1 << N))


def od_leq(N, K, mask, d):
    if N > 22:
        return None
    q = truth(N, mask, d)
    if q[0] != "0":
        return False
    proc = subprocess.run([OD], input=f"{N} {K} {q}\n", text=True, capture_output=True, check=True)
    return proc.stdout.strip() == "1"


def n_sym(d, K, n_cap):
    last = None
    for N in range(1, n_cap + 1):
        de = min(d, N)
        hit = None
        for mask in range(1 << de):
            zeros = [w for w in range(N + 1) if q_of_mask(mask, w, de) == 0]
            if sym_P_exists(N, K, zeros):
                hit = {"N": N, "mask": mask, "via": "symmetric_P", "zeros": zeros}
                break
            if N <= 22 and od_leq(N, K, mask, de):
                hit = {"N": N, "mask": mask, "via": "unrestricted_P", "zeros": zeros}
                break
        if hit is None:
            return {"d": d, "K": K, "N_sym": 0 if last is None else last["N"], "fail_at": N, "witness": last}
        last = hit
        print(f"ok d={d} K={K} N={N} mask={hit['mask']} via={hit['via']}", flush=True)
    return {"d": d, "K": K, "N_sym": last["N"], "fail_at": None, "witness": last, "hit_cap": True}


def main():
    # CLI: d K n_cap
    d, K, n_cap = map(int, sys.argv[1:4])
    rec = n_sym(d, K, n_cap)
    print(json.dumps(rec))


if __name__ == "__main__":
    main()
