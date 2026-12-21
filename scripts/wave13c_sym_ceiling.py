#!/usr/bin/env python3
"""Exact symmetric ceiling N_sym(d, K) for weak-OR mod 6.

A symmetric q in F_2[x_1,...,x_N] of degree <= d is
    q(w) = sum_{j=1}^{min(d,N)} a_j * C(w, j)  (mod 2),
with q(0) = 0 automatic.  Z(q) is a union of Hamming shells.

Because Z(q) is S_N-invariant, o_{F_3}(Z(q)) <= K iff there is a
symmetric P of F_3-degree <= K, i.e. in span{C(w,0),...,C(w,K)} mod 3,
with P(0) = 1 and P(w) = 0 for every nonzero zero-weight of q.

Feasibility is downward-closed in N: a witness at N restricts to N-1.
"""
from __future__ import annotations

import json
import os
from math import comb

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OUT = os.path.join(ROOT, "data", "wave13c", "n_sym_table.json")


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    return comb(n, k) % p


def q_eval(coeffs, w: int) -> int:
    s = 0
    for j, a in enumerate(coeffs, start=1):
        if a:
            s ^= binom_mod(w, j, 2)
    return s


def f3_rank_solve(rows, rhs) -> tuple[bool, list[int] | None]:
    """Solve A x = b over F_3. rows: list of length-m lists. Returns (ok, x)."""
    if not rows:
        return True, [0] * (len(rhs) and 0)
    m = len(rows[0])
    A = [list(r) + [b % 3] for r, b in zip(rows, rhs)]
    n = len(A)
    pivots = [-1] * m
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, n):
            if A[i][col] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        if A[row][col] == 2:
            A[row] = [(2 * v) % 3 for v in A[row]]
        for i in range(n):
            if i != row and A[i][col]:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[row][j]) % 3 for j in range(m + 1)]
        pivots[col] = row
        row += 1
        if row == n:
            break
    for i in range(row, n):
        if A[i][m] % 3:
            return False, None
    x = [0] * m
    for col in range(m):
        if pivots[col] >= 0:
            x[col] = A[pivots[col]][m] % 3
    return True, x


def symmetric_P(N: int, K: int, zero_weights: list[int]):
    """Return P coefficients c[0..K] in F_3 or None."""
    # P(w) = sum_{j=0}^K c_j C(w,j) mod 3, P(0)=1 => c_0 = 1.
    # For each nonzero zero weight: sum_{j=1}^K c_j C(w,j) = -C(w,0) = 2.
    vars_ = list(range(1, K + 1))
    if not vars_:
        # K = 0: P is constant 1, so every nonzero zero-weight is bad.
        if any(w != 0 for w in zero_weights):
            return None
        return [1]
    rows = []
    rhs = []
    for w in zero_weights:
        if w == 0:
            continue
        rows.append([binom_mod(w, j, 3) for j in vars_])
        rhs.append(2)  # -1 mod 3, since C(w,0)=1 and we need P(w)=0
    if not rows:
        return [1] + [0] * K
    ok, sol = f3_rank_solve(rows, rhs)
    if not ok:
        return None
    return [1] + sol


def origin_degree_sym(N: int, zero_weights: list[int], k_max: int | None = None) -> int:
    cap = N if k_max is None else min(N, k_max)
    for K in range(0, cap + 1):
        if symmetric_P(N, K, zero_weights) is not None:
            return K
    return cap + 1


def enumerate_sym_q(N: int, d: int):
    d_eff = min(d, N)
    for mask in range(1 << d_eff):
        coeffs = tuple((mask >> (j - 1)) & 1 for j in range(1, d_eff + 1))
        yield coeffs


def best_at_N(N: int, d: int, K: int):
    best = None
    for coeffs in enumerate_sym_q(N, d):
        zeros = [w for w in range(N + 1) if q_eval(coeffs, w) == 0]
        P = symmetric_P(N, K, zeros)
        if P is not None:
            rec = {
                "N": N,
                "d": d,
                "K": K,
                "q_coeffs": list(coeffs),
                "zero_weights": zeros,
                "P_coeffs": P,
            }
            # Prefer the q with fewest zeros? No: any witness is enough.
            # Keep the first, but also record origin degree of this q.
            rec["origin_degree"] = origin_degree_sym(N, zeros, k_max=K)
            best = rec
            break
    return best


def n_sym(d: int, K: int, n_max: int = 240) -> dict:
    last = None
    # N=0 trivial; start at 1. Downward closure => first failure ends the scan
    # only if we also know later N cannot succeed. Restriction proves that.
    for N in range(1, n_max + 1):
        wit = best_at_N(N, d, K)
        if wit is None:
            return {
                "d": d,
                "K": K,
                "N_sym": 0 if last is None else last["N"],
                "witness": last,
                "failed_at": N,
            }
        last = wit
    return {
        "d": d,
        "K": K,
        "N_sym": last["N"] if last else 0,
        "witness": last,
        "failed_at": None,
        "hit_nmax": True,
    }


def main():
    table = []
    witnesses = []
    print("d\\K", end="")
    for K in range(1, 7):
        print(f"{K:6d}", end="")
    print()
    grid = {}
    for d in range(1, 8):
        print(f"{d:3d}", end="", flush=True)
        grid[d] = {}
        for K in range(1, 7):
            rec = n_sym(d, K)
            grid[d][K] = rec["N_sym"]
            table.append(rec)
            if rec["witness"] is not None:
                witnesses.append(rec["witness"])
            print(f"{rec['N_sym']:6d}", end="", flush=True)
        print()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    payload = {
        "description": "Exact symmetric ceiling N_sym(d,K) for weak-OR mod 6",
        "basis": "C(w,j) mod 2 for q; C(w,j) mod 3 for P",
        "grid": {str(d): {str(K): grid[d][K] for K in range(1, 7)} for d in range(1, 8)},
        "records": table,
        "witnesses": witnesses,
    }
    with open(OUT, "w") as f:
        json.dump(payload, f, indent=2)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
