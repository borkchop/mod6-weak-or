#!/usr/bin/env python3
"""Hensel / exact lifting of an F2 or F3 <2,5,5> scheme to Z.

The Brent equations are cubic. Starting from a solution modulo p (p=2 or 3),
lift modulo p, p^2, p^3, ... by solving the Jacobian linear system for the
correction. Also tries a direct {-1,0,1} sign assignment on the F2 support.
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import List, Tuple

import numpy as np

from verify_python import DIM_U, DIM_V, DIM_W, load_scheme, verify

NVAR_PER = DIM_U + DIM_V + DIM_W  # 45


def pack_vars(U, V, W) -> np.ndarray:
    r = len(U)
    x = np.zeros(r * NVAR_PER, dtype=object)
    for t in range(r):
        base = t * NVAR_PER
        for i in range(DIM_U):
            x[base + i] = int(U[t][i])
        for i in range(DIM_V):
            x[base + DIM_U + i] = int(V[t][i])
        for i in range(DIM_W):
            x[base + DIM_U + DIM_V + i] = int(W[t][i])
    return x


def unpack_vars(x, r):
    U, V, W = [], [], []
    for t in range(r):
        base = t * NVAR_PER
        U.append([int(x[base + i]) for i in range(DIM_U)])
        V.append([int(x[base + DIM_U + i]) for i in range(DIM_V)])
        W.append([int(x[base + DIM_U + DIM_V + i]) for i in range(DIM_W)])
    return U, V, W


def brent_residual(x, r) -> np.ndarray:
    U, V, W = unpack_vars(x, r)
    res = np.zeros(DIM_U * DIM_V * DIM_W, dtype=object)
    for t in range(r):
        for a in range(DIM_U):
            ua = U[t][a]
            if ua == 0:
                continue
            for b in range(DIM_V):
                vb = V[t][b]
                if vb == 0:
                    continue
                uv = ua * vb
                base = (a * DIM_V + b) * DIM_W
                for c in range(DIM_W):
                    wc = W[t][c]
                    if wc:
                        res[base + c] += uv * wc
    idx = 0
    for a in range(DIM_U):
        i, j = divmod(a, 5)
        for b in range(DIM_V):
            j2, k = divmod(b, 5)
            for c in range(DIM_W):
                k2, i2 = divmod(c, 2)
                exp = 1 if (j == j2 and k == k2 and i == i2) else 0
                res[idx] -= exp
                idx += 1
    return res


def jacobian_mod(x, r, mod) -> np.ndarray:
    """Dense Jacobian of Brent map, shape (2500, 45 r), modulo `mod`."""
    U, V, W = unpack_vars(x, r)
    nvar = r * NVAR_PER
    J = np.zeros((DIM_U * DIM_V * DIM_W, nvar), dtype=np.int64)
    for t in range(r):
        base = t * NVAR_PER
        for a in range(DIM_U):
            for b in range(DIM_V):
                for c in range(DIM_W):
                    row = (a * DIM_V + b) * DIM_W + c
                    # d/dU[t,a]
                    J[row, base + a] = (J[row, base + a] + V[t][b] * W[t][c]) % mod
                    J[row, base + DIM_U + b] = (J[row, base + DIM_U + b] + U[t][a] * W[t][c]) % mod
                    J[row, base + DIM_U + DIM_V + c] = (
                        J[row, base + DIM_U + DIM_V + c] + U[t][a] * V[t][b]
                    ) % mod
    return J % mod


def solve_mod_p(A: np.ndarray, b: np.ndarray, p: int):
    """Solve A x = b over F_p. Returns one solution or None. A is m x n."""
    A = (A.copy() % p).astype(np.int64)
    b = (b.copy() % p).astype(np.int64)
    m, n = A.shape
    M = np.concatenate([A, b.reshape(-1, 1)], axis=1)
    row = 0
    pivots = [-1] * n
    for col in range(n):
        piv = None
        for r in range(row, m):
            if M[r, col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        if piv != row:
            M[[row, piv]] = M[[piv, row]]
        inv = pow(int(M[row, col] % p), -1, p)
        M[row] = (M[row] * inv) % p
        for r in range(m):
            if r != row and M[r, col] % p != 0:
                M[r] = (M[r] - M[r, col] * M[row]) % p
        pivots[col] = row
        row += 1
        if row == m:
            break
    for r in range(row, m):
        if M[r, -1] % p != 0:
            return None
    x = np.zeros(n, dtype=np.int64)
    for col in range(n):
        if pivots[col] >= 0:
            x[col] = M[pivots[col], -1] % p
    return x


def hensel(U, V, W, p=2, max_k=12, tries=32) -> Tuple[bool, list, list, list, str]:
    r = len(U)
    x = pack_vars(U, V, W)
    # reduce mod p into 0..p-1
    for i in range(len(x)):
        x[i] = int(x[i]) % p
    mod = p
    rng = np.random.default_rng(0)
    for k in range(1, max_k):
        res = brent_residual(x, r)
        if any(int(v) % mod != 0 for v in res):
            return False, [], [], [], f"residual not 0 mod {mod} before lift"
        rhs = np.array([(-(int(v) // mod)) % p for v in res], dtype=np.int64)
        J = jacobian_mod(x, r, p)
        lifted = False
        # try particular solution plus a few kernel perturbations if needed
        sol = solve_mod_p(J, rhs, p)
        candidates = []
        if sol is not None:
            candidates.append(sol)
        for _ in range(tries):
            if sol is None:
                break
            noise = rng.integers(0, p, size=len(sol), dtype=np.int64)
            # project noise into kernel approximately by solving J y = 0 and adding
            ker = solve_mod_p(J, np.zeros(J.shape[0], dtype=np.int64), p)
            if ker is None:
                break
            candidates.append((sol + noise * 0 + ker) % p)  # at least particular
            break
        next_mod = mod * p
        for cand in candidates:
            y = np.array([int(x[i]) + mod * int(cand[i]) for i in range(len(x))], dtype=object)
            res2 = brent_residual(y, r)
            if all(int(v) % next_mod == 0 for v in res2):
                x = y
                mod = next_mod
                lifted = True
                break
        if not lifted:
            return False, [], [], [], f"lift failed mod {mod} -> {next_mod}"
        # recenter to small residues
        half = mod // 2
        for i in range(len(x)):
            v = int(x[i]) % mod
            if v > half:
                v -= mod
            x[i] = v
        U2, V2, W2 = unpack_vars(x, r)
        chk = verify(U2, V2, W2)
        if chk["ok"]:
            return True, U2, V2, W2, f"lifted to Z at modulus {mod}"
    U2, V2, W2 = unpack_vars(x, r)
    return False, U2, V2, W2, f"reached modulus {mod} without exact Z scheme"


def sign_lift_f2(U, V, W, max_flips=20000, seed=1):
    """Local search: keep F2 support, assign ±1 to nonzeros, minimise Z discrepancy."""
    rng = np.random.default_rng(seed)
    r = len(U)
    Us = [row[:] for row in U]
    Vs = [row[:] for row in V]
    Ws = [row[:] for row in W]
    nz = []
    for t in range(r):
        for i in range(DIM_U):
            if Us[t][i] % 2:
                Us[t][i] = 1
                nz.append(("U", t, i))
            else:
                Us[t][i] = 0
        for i in range(DIM_V):
            if Vs[t][i] % 2:
                Vs[t][i] = 1
                nz.append(("V", t, i))
            else:
                Vs[t][i] = 0
        for i in range(DIM_W):
            if Ws[t][i] % 2:
                Ws[t][i] = 1
                nz.append(("W", t, i))
            else:
                Ws[t][i] = 0
    chk = verify(Us, Vs, Ws)
    best = chk["discrepancy_count"]
    if chk["ok"]:
        return True, Us, Vs, Ws, best
    for step in range(max_flips):
        kind, t, i = nz[int(rng.integers(0, len(nz)))]
        arr = {"U": Us, "V": Vs, "W": Ws}[kind]
        arr[t][i] *= -1
        chk = verify(Us, Vs, Ws)
        d = chk["discrepancy_count"]
        if d <= best or rng.random() < 0.02:
            best = min(best, d)
            if chk["ok"]:
                return True, Us, Vs, Ws, 0
        else:
            arr[t][i] *= -1
    return False, Us, Vs, Ws, best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("scheme")
    ap.add_argument("--p", type=int, default=2)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    U, V, W = load_scheme(args.scheme)
    print(f"loaded rank={len(U)} from {args.scheme}")
    ok, U2, V2, W2, msg = hensel(U, V, W, p=args.p)
    print("hensel:", msg, "ok" if ok else "fail")
    if not ok:
        ok2, U3, V3, W3, best = sign_lift_f2(U, V, W)
        print("sign-lift best discrepancy", best, "ok" if ok2 else "fail")
        if ok2:
            ok, U2, V2, W2 = True, U3, V3, W3
    if ok and args.out:
        obj = {"n": [2, 5, 5], "rank": len(U2), "field": "Z", "U": U2, "V": V2, "W": W2}
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(obj, fh)
            fh.write("\n")
        print("wrote", args.out)
        print(verify(U2, V2, W2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
