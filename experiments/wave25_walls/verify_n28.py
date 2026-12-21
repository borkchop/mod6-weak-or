#!/usr/bin/env python3
"""Standalone verifier for d=3, N=28 F-first dual certificates (wave 25).

Usage: python3 -I verify_n28.py cert.json [cert.json ...]

A certificate for a ternary cubic F (coefficients lin/quad/cub, F(0)=0) is a
set T of points of {0,1}^28 such that
  (a) every x in T is nonzero and F(x) = 0 mod 3 (recomputed from scratch),
  (b) |T| is odd,
  (c) every monomial x_S with 1 <= |S| <= 3 is 1 on an even number of x in T.
Then no binary cubic q with q(0)=0 has q = 1 on Z(F)\\{0}: summing q over T gives
sum_S q_S * (even) = 0, but it must equal |T| = 1 mod 2.
(d) minimality: the 3682-bit monomial rows of T have F2 rank |T| - 1, so the
only dependency is all of T and every proper subset is consistent.
Tampers that must be rejected: T1 drop one point, T2 flip one bit of one point.
For status CAPTURE the stored q is checked on all 2^28 points with numpy.
"""
import json
import sys
from itertools import combinations

import numpy as np

N = 28
MONOS = [m for k in (1, 2, 3) for m in combinations(range(N), k)]


def F_at(F, x):
    bits = [i for i in range(N) if x >> i & 1]
    s = sum(F["lin"][i] for i in bits)
    for i, j in combinations(bits, 2):
        s += F["quad"].get((i, j), 0)
    for i, j, k in combinations(bits, 3):
        s += F["cub"].get((i, j, k), 0)
    return s % 3


def load(path):
    d = json.load(open(path))
    F = {"lin": d["lin"],
         "quad": {(a, b): v for a, b, v in d["quad"]},
         "cub": {(a, b, c): v for a, b, c, v in d["cub"]}}
    return d, F


def moments_even(T):
    X = np.array([[x >> i & 1 for i in range(N)] for x in T], dtype=np.int64)
    if (X.sum(0) % 2).any():
        return False
    G2 = X.T @ X
    if (G2 % 2).any():
        return False
    for i in range(N):
        G3 = X.T @ (X * X[:, i:i + 1])
        if (G3 % 2).any():
            return False
    return True


def rank_f2(T):
    rows = []
    for x in T:
        r = 0
        for idx, S in enumerate(MONOS):
            if all(x >> i & 1 for i in S):
                r |= 1 << idx
        rows.append(r)
    basis = {}
    rank = 0
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in basis:
                r ^= basis[h]
            else:
                basis[h] = r
                rank += 1
                break
    return rank


def check(F, T):
    if not T or len(set(T)) != len(T):
        return False, "empty or duplicate"
    if any(x <= 0 or x >= 1 << N for x in T):
        return False, "point out of range or zero"
    if any(F_at(F, x) != 0 for x in T):
        return False, "point not a zero of F"
    if len(T) % 2 != 1:
        return False, "|T| even"
    if not moments_even(T):
        return False, "odd monomial moment"
    return True, "ok"


def full_capture_check(F, qmasks):
    size = 1 << N
    a = np.zeros(size, dtype=np.int8)
    for i in range(N):
        a[1 << i] = F["lin"][i]
    for (i, j), v in F["quad"].items():
        a[(1 << i) | (1 << j)] = v
    for (i, j, k), v in F["cub"].items():
        a[(1 << i) | (1 << j) | (1 << k)] = v
    for i in range(N):  # zeta transform: F(x) = sum_{S subset x} f_S
        b = a.reshape(-1, 2, 1 << i)
        b[:, 1, :] += b[:, 0, :]
        b[:, 1, :] %= 3
    qa = np.zeros(size, dtype=np.uint8)
    for m in qmasks:
        qa[m] ^= 1
    for i in range(N):
        b = qa.reshape(-1, 2, 1 << i)
        b[:, 1, :] ^= b[:, 0, :]
    both = (a == 0) & (qa == 0)
    both[0] = False
    return int(both.sum())


def main():
    allok = True
    for path in sys.argv[1:]:
        d, F = load(path)
        if d["status"] == "CAPTURE":
            bad = full_capture_check(F, d["q"])
            # tamper: drop one monomial of q
            badt = full_capture_check(F, d["q"][1:]) if d["q"] else 1
            st = bad == 0 and badt > 0
            print(f"{path}: CAPTURE bad={bad} -> {'VERIFIED' if bad == 0 else 'FAILED'} "
                  f"{'TAMPER_REJECTED' if badt > 0 else 'TAMPER_ACCEPTED'}")
            allok &= st
            continue
        T = d["cert"]
        ok, why = check(F, T)
        rk = rank_f2(T) if ok else -1
        minimal = ok and rk == len(T) - 1
        t1, _ = check(F, T[1:])
        T2 = list(T)
        T2[0] ^= 1 << (T2[0].bit_length() - 1)
        t2, _ = check(F, T2)
        st = ok and minimal and not t1 and not t2
        allok &= st
        print(f"{path}: |T|={len(T)} cert={why} rank={rk} minimal={minimal} -> "
              f"{'VERIFIED' if ok and minimal else 'FAILED'} "
              f"{'TAMPER_REJECTED' if not t1 and not t2 else 'TAMPER_ACCEPTED'}")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
