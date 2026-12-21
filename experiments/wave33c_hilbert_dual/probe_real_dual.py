#!/usr/bin/env python3
"""Real-valued dual measures and coupled F checks for Wave 33C.

Prints a JSON summary to stdout. Independent of the C engines.
"""
from __future__ import annotations

import json
import math
from itertools import combinations
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent / "real_dual.json"


def popc(x: int) -> int:
    return bin(x).count("1")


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


def mons(n: int, k: int) -> list[int]:
    out = [0]
    for r in range(1, k + 1):
        for comb in combinations(range(n), r):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def zeros_parity(n: int) -> list[int]:
    return [x for x in range(1 << n) if popc(x) % 2 == 0]


def zeros_sym(n: int, d: int) -> list[int]:
    zs = []
    for x in range(1 << n):
        w = popc(x)
        s = 0
        for r in range(1, d + 1):
            s ^= choose_mod(w, r, 2)
        if s == 0:
            zs.append(x)
    return zs


def zeros_two_block(bsz: int = 5) -> list[int]:
    n = 2 * bsz
    zs = []
    for x in range(1 << n):
        wa = popc(x & ((1 << bsz) - 1))
        wb = popc(x >> bsz)
        if (wa & 1) == 0 and (wb & 1) == 0:
            zs.append(x)
    return zs


def eval_matrix(zs: list[int], n: int, k: int) -> np.ndarray:
    M = mons(n, k)
    A = np.zeros((len(zs), len(M)), dtype=float)
    for i, x in enumerate(zs):
        for j, t in enumerate(M):
            A[i, j] = 1.0 if (t & x) == t else 0.0
    return A


def real_origin_degree(zs: list[int], n: int, kmax: int) -> int:
    e0 = np.array([1.0 if x == 0 else 0.0 for x in zs])
    for k in range(kmax + 1):
        A = eval_matrix(zs, n, k)
        # least squares; residual ~0 means in real span
        coef, *_ = np.linalg.lstsq(A, e0, rcond=None)
        resid = np.linalg.norm(A @ coef - e0)
        if resid < 1e-8:
            return k
    return kmax + 1


def real_dual(zs: list[int], n: int, k: int) -> np.ndarray | None:
    """Find real w with A^T w = 0 and w_origin = 1, if origin not in span."""
    A = eval_matrix(zs, n, k)  # rows points, cols mons
    # Kernel of A^T: solve A^T w = 0. Use SVD.
    # We want w in left kernel of A, i.e. A^T w = 0.
    u, s, vt = np.linalg.svd(A, full_matrices=True)
    rank = int(np.sum(s > 1e-8))
    # left singular vectors u[:, rank:] span the left kernel
    if rank >= len(zs):
        return None
    K = u[:, rank:]  # ns x nullity
    origin = zs.index(0)
    # Find combination with K[origin] · c = 1
    row = K[origin, :]
    if np.linalg.norm(row) < 1e-10:
        return None
    c = row / np.dot(row, row)
    w = K @ c
    # normalize origin to 1
    if abs(w[origin]) < 1e-10:
        return None
    w = w / w[origin]
    # verify moments
    mom = A.T @ w
    if np.linalg.norm(mom) > 1e-6:
        return None
    return w


def face_mass(zs: list[int], w: np.ndarray, bit: int = 0) -> dict:
    l1_0 = l1_1 = 0.0
    s0 = s1 = 0.0
    supp0 = supp1 = 0
    for x, wi in zip(zs, w):
        if abs(wi) < 1e-10:
            continue
        if x & (1 << bit):
            l1_1 += abs(wi)
            s1 += wi
            supp1 += 1
        else:
            l1_0 += abs(wi)
            s0 += wi
            supp0 += 1
    mx = max(l1_0, l1_1)
    branch = (l1_0 + l1_1) / mx if mx > 0 else None
    return {
        "l1_face0": l1_0,
        "l1_face1": l1_1,
        "signed_face0": s0,
        "signed_face1": s1,
        "supp_face0": supp0,
        "supp_face1": supp1,
        "l1_branch": branch,
    }


def coupled_two_block() -> dict:
    """Two-block N=10 witness: q = OR of parities, F = wA^2 + wB^2 over F3."""
    bsz = 5
    n = 10
    zs = zeros_two_block(bsz)

    def F(x: int) -> int:
        wa = popc(x & 31)
        wb = popc(x >> 5)
        return (wa * wa + wb * wb) % 3

    # Check weak-OR
    bad = [x for x in zs if x and F(x) == 0]
    # For each coordinate direction, intersection and product values
    dirs = []
    for i in range(n):
        v = 1 << i
        inter = [x for x in zs if ((x ^ v) in set(zs))]
        # F(x) F(x+v) on intersection
        prod_zero = 0
        both_nonzero = 0
        for x in inter:
            if x == 0 or x == v:
                continue
            if F(x) != 0 and F(x ^ v) != 0:
                both_nonzero += 1
            if (F(x) * F(x ^ v)) % 3 == 0:
                prod_zero += 1
        dirs.append({
            "v": v,
            "inter": len(inter),
            "both_nonzero": both_nonzero,
            "prod_zero_off_origin": prod_zero,
        })
    # Degree of F as F3 polynomial via Möbius
    NP = 1 << n
    vals = np.zeros(NP, dtype=int)
    for x in range(NP):
        vals[x] = F(x)
    a = vals.copy()
    for b in range(n):
        bit = 1 << b
        for mask in range(NP):
            if mask & bit:
                a[mask] = (a[mask] - a[mask ^ bit]) % 3
    deg = max((popc(m) for m in range(NP) if a[m]), default=0)
    # Degree of F(x)F(x+e0)
    vals2 = np.zeros(NP, dtype=int)
    for x in range(NP):
        vals2[x] = (F(x) * F(x ^ 1)) % 3
    a2 = vals2.copy()
    for b in range(n):
        bit = 1 << b
        for mask in range(NP):
            if mask & bit:
                a2[mask] = (a2[mask] - a2[mask ^ bit]) % 3
    deg2 = max((popc(m) for m in range(NP) if a2[m]), default=0)
    return {
        "weak_or_ok": len(bad) == 0,
        "F_degree": deg,
        "product_shift_degree": deg2,
        "dirs": dirs,
        "max_inter": max(d["inter"] for d in dirs),
        "min_inter": min(d["inter"] for d in dirs),
    }


def hilbert_vs_pow(zs: list[int], n: int, k: int) -> dict:
    A = eval_matrix(zs, n, k)
    # rank over reals
    s = np.linalg.svd(A, compute_uv=False)
    rank = int(np.sum(s > 1e-8))
    m = A.shape[1]
    return {
        "k": k,
        "mons": m,
        "real_rank": rank,
        "zeros": len(zs),
        "full_cube_mons_le_k": m,
        "two_pow": 1 << k,
    }


def main() -> None:
    rows = []
    instances = [
        ("parity", 5, zeros_parity(5), 5),
        ("parity", 7, zeros_parity(7), 7),
        ("parity", 8, zeros_parity(8), 8),
        ("sym_d3", 8, zeros_sym(8, 3), 8),
        ("sym_d3", 9, zeros_sym(9, 3), 9),
        ("sym_d2", 8, zeros_sym(8, 2), 8),
        ("two_block", 10, zeros_two_block(5), 10),
        ("sym_d4", 8, zeros_sym(8, 4), 8),
    ]
    for name, n, zs, _ in instances:
        rod = real_origin_degree(zs, n, min(n, 6))
        dual_k = max(rod - 1, 0)
        w = real_dual(zs, n, dual_k) if rod > 0 else None
        rec = {
            "name": name,
            "N": n,
            "zeros": len(zs),
            "real_origin_degree": rod,
            "dual_k": dual_k,
            "dual_found": w is not None,
        }
        if w is not None:
            rec["face"] = face_mass(zs, w, 0)
            rec["dual_l1"] = float(np.sum(np.abs(w)))
            rec["dual_origin"] = float(w[zs.index(0)])
        rec["hilbert_at_real_od"] = hilbert_vs_pow(zs, n, min(rod, 6))
        rows.append(rec)

    coupled = coupled_two_block()
    # Branching summary
    branches = [r["face"]["l1_branch"] for r in rows if r.get("face") and r["face"]["l1_branch"] is not None]
    summary = {
        "instances": rows,
        "coupled_two_block": coupled,
        "max_l1_branch": max(branches) if branches else None,
        "min_l1_branch": min(branches) if branches else None,
        "parity_branches": [r["face"]["l1_branch"] for r in rows if r["name"] == "parity" and r.get("face")],
    }
    OUT.write_text(json.dumps(summary, indent=2))
    print(json.dumps({
        "n_instances": len(rows),
        "max_l1_branch": summary["max_l1_branch"],
        "min_l1_branch": summary["min_l1_branch"],
        "parity_branches": summary["parity_branches"],
        "coupled_F_degree": coupled["F_degree"],
        "coupled_product_degree": coupled["product_shift_degree"],
        "coupled_weak_or": coupled["weak_or_ok"],
        "real_ods": [(r["name"], r["N"], r["real_origin_degree"], r["dual_found"]) for r in rows],
    }, indent=2))


if __name__ == "__main__":
    main()
