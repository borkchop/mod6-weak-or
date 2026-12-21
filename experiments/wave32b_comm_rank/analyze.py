#!/usr/bin/env python3
"""Independent Python checks: SVD / approximate rank, non-symmetric pairs,
unique-disjointness slices, and uniform discrepancy proxies.
"""
from __future__ import annotations

import itertools
import math
import sys
from typing import Callable

import numpy as np


def popcnt(x: int) -> int:
    return x.bit_count()


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def eval_sym(n: int, d: int, a2: list[int], a3: list[int], x: int) -> tuple[int, int]:
    w = popcnt(x)
    qv = 0
    fv = 0
    for k in range(1, d + 1):
        qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
        fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
    return qv, fv


def find_symmetric(n: int, d: int) -> tuple[list[int], list[int]] | None:
    for bits in range(1, 1 << d):
        a2 = [(bits >> (k - 1)) & 1 for k in range(1, d + 1)]
        # enumerate a3 in {0,1,2}^d
        total = 3 ** d
        for code in range(total):
            t = code
            a3 = []
            for _ in range(d):
                a3.append(t % 3)
                t //= 3
            ok = True
            saw2 = False
            for x in range(1, 1 << n):
                qv, fv = eval_sym(n, d, a2, a3, x)
                if fv == 2:
                    saw2 = True
                if qv == 0 and fv == 0:
                    ok = False
                    break
            q0, f0 = eval_sym(n, d, a2, a3, 0)
            if ok and q0 == 0 and f0 == 0:
                return a2, a3
    return None


def anf_eval(coeff: dict[int, int], x: int, mod: int) -> int:
    acc = 0
    s = x
    # sum coeff[t] over t subset of x
    t = x
    while True:
        acc += coeff.get(t, 0)
        if t == 0:
            break
        t = (t - 1) & x
    return acc % mod


def find_random(n: int, d: int, trials: int, seed: int = 1) -> tuple[dict[int, int], dict[int, int]] | None:
    rng = np.random.default_rng(seed)
    masks = [s for s in range(1, 1 << n) if popcnt(s) <= d]
    m = 1 << n
    for _ in range(trials):
        cq = {s: int(rng.integers(0, 2)) for s in masks}
        cf = {s: int(rng.integers(0, 3)) for s in masks}
        ok = True
        for x in range(1, m):
            if anf_eval(cq, x, 2) == 0 and anf_eval(cf, x, 3) == 0:
                ok = False
                break
        if ok and anf_eval(cq, 0, 2) == 0 and anf_eval(cf, 0, 3) == 0:
            return cq, cf
    return None


def matrices_from_eval(n: int, q_of: Callable[[int], int], f_of: Callable[[int], int]):
    m = 1 << n
    A = np.zeros((m, m), dtype=np.int8)
    B = np.zeros((m, m), dtype=np.int8)
    D = np.zeros((m, m), dtype=np.int8)
    for x in range(m):
        for y in range(m):
            z = x & y
            A[x, y] = 1 if q_of(z) == 0 else 0
            B[x, y] = 1 if f_of(z) == 0 else 0
            D[x, y] = 1 if z == 0 else 0
    return A, B, D


def rank_mod(M: np.ndarray, p: int) -> int:
    A = M.astype(np.int64) % p
    n, m = A.shape
    rank = 0
    row = 0
    for col in range(m):
        piv = None
        for r in range(row, n):
            if A[r, col] % p:
                piv = r
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col]), -1, p)
        A[row] = (A[row] * inv) % p
        for r in range(n):
            if r == row:
                continue
            f = int(A[r, col])
            if f:
                A[r] = (A[r] - f * A[row]) % p
        row += 1
        rank += 1
        if row == n:
            break
    return rank


def svd_report(name: str, M: np.ndarray, budget: int) -> dict:
    s = np.linalg.svd(M.astype(np.float64), compute_uv=False)
    smax = float(s[0]) if len(s) else 0.0
    exact = int(np.sum(s > 1e-8 * max(smax, 1.0)))
    # Approximate rank at Frobenius residual 1/4 of ||M||_F, a coarse proxy.
    fro2 = float(np.sum(s * s))
    acc = 0.0
    k_quarter = len(s)
    for i, sv in enumerate(s, start=1):
        acc += float(sv * sv)
        if fro2 - acc <= 0.0625 * fro2:  # residual^2 <= (1/4)^2 ||M||_F^2
            k_quarter = i
            break
    best_budget_residual = math.sqrt(max(fro2 - float(np.sum(s[:budget] ** 2)), 0.0))
    rel = best_budget_residual / math.sqrt(fro2) if fro2 else 0.0
    out = {
        "name": name,
        "exact_svd_rank": exact,
        "approx_rank_quarter": k_quarter,
        "budget": budget,
        "rel_residual_rank_budget": rel,
        "smax": smax,
        "smin_nonzero": float(s[exact - 1]) if exact else 0.0,
    }
    print(
        f"SVD {name}: exact~{exact} approx_rank_1/4={k_quarter} "
        f"rel_residual_at_budget_{budget}={rel:.4f} smax={smax:.3f}"
    )
    return out


def uniform_disc_proxy(M: np.ndarray) -> float:
    """Spectral lower-bound proxy for discrepancy: sigma_max / 2^N / 2^N * size.
    For a 0-1 matrix, |1^T (2M-J) 1| / 2^{2N} is the uniform bias, and
    sigma_max(2M-J) / 2^N is a standard spectral discrepancy stand-in.
    """
    n = M.shape[0]
    S = 2.0 * M.astype(np.float64) - 1.0
    sig = float(np.linalg.svd(S, compute_uv=False)[0])
    return sig / n


def unique_disj_slice(n: int, q_of, f_of):
    """Rows/cols of weight 1: unique-disjointness on singletons."""
    idx = [1 << i for i in range(n)]
    k = len(idx)
    A = np.zeros((k, k), dtype=np.int8)
    B = np.zeros((k, k), dtype=np.int8)
    D = np.zeros((k, k), dtype=np.int8)
    for i, x in enumerate(idx):
        for j, y in enumerate(idx):
            z = x & y
            A[i, j] = 1 if q_of(z) == 0 else 0
            B[i, j] = 1 if f_of(z) == 0 else 0
            D[i, j] = 1 if z == 0 else 0
    return A, B, D


def main() -> int:
    print("ANALYZE_START")
    # Symmetric N=8,d=2
    found = find_symmetric(8, 2)
    if not found:
        print("FAIL no symmetric n8 d2")
        return 1
    a2, a3 = found
    print(f"SYM n8 d2 a2={a2} a3={a3}")

    def q8(z: int) -> int:
        return eval_sym(8, 2, a2, a3, z)[0]

    def f8(z: int) -> int:
        return eval_sym(8, 2, a2, a3, z)[1]

    A, B, D = matrices_from_eval(8, q8, f8)
    if not np.array_equal(A * B, D):
        print("FAIL hadamard n8")
        return 1
    print("HADAMARD_OK n8")
    R2 = sum(math.comb(8, j) for j in range(0, 3))
    R3 = sum(math.comb(8, j) for j in range(0, 5))
    svd_report("A_n8", A, R2)
    svd_report("B_n8", B, R3)
    svd_report("DISJ_n8", D, 256)
    print(f"DISC_PROXY A={uniform_disc_proxy(A):.4f} B={uniform_disc_proxy(B):.4f} DISJ={uniform_disc_proxy(D):.4f}")
    print(f"LOGRANK DISJ={math.log2(rank_mod(D, 2)):.3f} A_F2={math.log2(max(rank_mod(A, 2),1)):.3f} B_F3={math.log2(max(rank_mod(B, 3),1)):.3f}")

    UA, UB, UD = unique_disj_slice(8, q8, f8)
    print(
        f"UDISJ_SINGLETON hadamard={int(np.array_equal(UA * UB, UD))} "
        f"rankD={rank_mod(UD, 2)} rankA_F2={rank_mod(UA, 2)} rankB_F3={rank_mod(UB, 3)} "
        f"rankB_F2={rank_mod(UB, 2)} rankA_Q={rank_mod(UA, 1000000007)}"
    )

    # Non-symmetric pair
    rnd = find_random(8, 2, trials=400, seed=7)
    if not rnd:
        print("UNKNOWN no random n8 d2 pair in 400 trials")
    else:
        cq, cf = rnd
        print("RANDOM n8 d2 found")

        def qr(z: int) -> int:
            return anf_eval(cq, z, 2)

        def fr(z: int) -> int:
            return anf_eval(cf, z, 3)

        Ar, Br, Dr = matrices_from_eval(8, qr, fr)
        print(f"RANDOM_HADAMARD {int(np.array_equal(Ar * Br, Dr))}")
        print(
            f"RANDOM_RANKS A_F2={rank_mod(Ar, 2)} A_F3={rank_mod(Ar, 3)} A_Q={rank_mod(Ar, 1000000007)} "
            f"B_F2={rank_mod(Br, 2)} B_F3={rank_mod(Br, 3)} B_Q={rank_mod(Br, 1000000007)} "
            f"DISJ={rank_mod(Dr, 2)}"
        )
        svd_report("A_random_n8", Ar, R2)
        svd_report("B_random_n8", Br, R3)

    # N=10 two-block witness, SVD only (exact ranks already from C)
    def q10(z: int) -> int:
        wa = popcnt(z & 31)
        wb = popcnt(z >> 5)
        return (wa & 1) | (wb & 1)

    def f10(z: int) -> int:
        wa = popcnt(z & 31)
        wb = popcnt(z >> 5)
        return (wa * wa + wb * wb) % 3

    # verify weak-OR
    ok = q10(0) == 0 and f10(0) == 0
    for x in range(1, 1 << 10):
        if q10(x) == 0 and f10(x) == 0:
            ok = False
            break
    print(f"N10_WEAKOR {int(ok)}")
    A10, B10, D10 = matrices_from_eval(10, q10, f10)
    print(f"N10_HADAMARD {int(np.array_equal(A10 * B10, D10))}")
    R2_10 = sum(math.comb(10, j) for j in range(0, 3))
    R3_10 = sum(math.comb(10, j) for j in range(0, 5))
    svd_report("A_n10", A10, R2_10)
    svd_report("B_n10", B10, R3_10)
    svd_report("DISJ_n10", D10, 1024)
    print(
        f"N10_QRANKS A={rank_mod(A10, 1000000007)} B={rank_mod(B10, 1000000007)} "
        f"DISJ={rank_mod(D10, 1000000007)}"
    )
    print(
        f"N10_CROSS A_F3={rank_mod(A10, 3)} B_F2={rank_mod(B10, 2)} "
        f"A_F2={rank_mod(A10, 2)} B_F3={rank_mod(B10, 3)}"
    )

    # Same-field asymptotic arithmetic: constructions with d = ceil(sqrt(N))
    # would contradict 2^N <= R2*R3 once N is large. Print the first N where
    # the illegal same-field inequality already fails for d=3.
    print("SAME_FIELD_ARITH")
    for d in (2, 3, 4, 5):
        hit = None
        for n in range(d, 81):
            r2 = sum(math.comb(n, j) for j in range(0, d + 1))
            r3 = sum(math.comb(n, j) for j in range(0, 2 * d + 1))
            if (1 << n) > r2 * r3:
                hit = n
                break
        print(f"  d={d} first_N_with_2N_gt_R2R3={hit}")

    print("ANALYZE_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
