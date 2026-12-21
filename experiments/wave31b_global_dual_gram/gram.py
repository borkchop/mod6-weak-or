#!/usr/bin/env python3
"""Mixed F2-F3 character Gram spectra and real-vs-F3 separator residuals.

The Gram matrices are real/complex diagnostics. The separator decision
itself is the exact F3 origin degree computed by engine.c; a small singular
value is not treated as a proof.
"""
from __future__ import annotations

import math
import subprocess
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave31b_engine")


def popcount(x: int) -> int:
    return x.bit_count()


def monomials(n: int, k: int) -> list[int]:
    return [m for m in range(1 << n) if popcount(m) <= k]


def anf_eval_f2(coeffs: dict[int, int], x: int) -> int:
    v = 0
    for m, c in coeffs.items():
        if c and (x & m) == m:
            v ^= 1
    return v


def build_q(n: int, d: int, family: str, seed: int = 0) -> dict[int, int]:
    coeffs: dict[int, int] = {}
    M = 1 << n
    if family == "sym_sum_e":
        for m in range(1, M):
            if 1 <= popcount(m) <= d:
                coeffs[m] = 1
    elif family == "sym_e1_ed":
        for m in range(1, M):
            if popcount(m) in (1, d):
                coeffs[m] = 1
    elif family == "sym_ed":
        for m in range(1, M):
            if popcount(m) == d:
                coeffs[m] = 1
    elif family == "rm_flat":
        for m in range(1, 1 << d):
            coeffs[m] = 1
    elif family == "two_block":
        a = n // 2
        for i in range(a):
            coeffs[1 << i] = 1
        for j in range(a, n):
            coeffs[1 << j] = 1
        for i in range(a):
            for j in range(a, n):
                coeffs[(1 << i) | (1 << j)] = 1
    elif family == "rand":
        rng = np.random.default_rng(seed)
        for m in range(1, M):
            if popcount(m) <= d and int(rng.integers(0, 2)) == 1:
                coeffs[m] = 1
    else:
        raise ValueError(family)
    return coeffs


def zeros(n: int, coeffs: dict[int, int]) -> np.ndarray:
    M = 1 << n
    z = np.zeros(M, dtype=np.int8)
    for x in range(M):
        z[x] = 1 if anf_eval_f2(coeffs, x) == 0 else 0
    return z


def real_residual(n: int, z: np.ndarray, k: int) -> float:
    """Least-squares residual of the origin indicator on Z(q) against
    real restrictions of monomials of degree <= k. Zero means a real
    separator of degree <= k exists on Z(q)."""
    pts = np.flatnonzero(z)
    # origin must be first for the target; flatnonzero keeps 0 first if z[0]
    mons = monomials(n, k)
    E = np.zeros((len(pts), len(mons)), dtype=np.float64)
    for j, m in enumerate(mons):
        if m == 0:
            E[:, j] = 1.0
        else:
            E[:, j] = ((pts & m) == m).astype(np.float64)
    target = np.zeros(len(pts), dtype=np.float64)
    target[0] = 1.0
    coef, *_ = np.linalg.lstsq(E, target, rcond=None)
    resid = E @ coef - target
    return float(np.linalg.norm(resid))


def mixed_gram_singular(n: int, d: int, z: np.ndarray) -> dict:
    """Cross Gram between F2 characters of weight <= d and {0,1} monomials
    of degree <= 2d, both restricted by the zero indicator A=1_{q=0}.

    C[a, S] = sum_x A(x) * (-1)^{a·x} * x^S
    Also the F3-monomial Gram on Z(q), lifted to R, and its eigenvalues.
    """
    M = 1 << n
    chars = [a for a in range(M) if popcount(a) <= d]
    mons = monomials(n, 2 * d)
    # Cap columns so the SVD stays inside the time budget.
    if len(chars) * len(mons) > 400_000:
        chars = chars[: max(1, 400_000 // max(1, len(mons)))]
    A = z.astype(np.float64)
    xs = np.arange(M)
    C = np.zeros((len(chars), len(mons)), dtype=np.float64)
    # Precompute monomial evaluations on zeros only.
    pts = np.flatnonzero(z)
    mon_eval = np.zeros((len(pts), len(mons)), dtype=np.float64)
    for j, m in enumerate(mons):
        mon_eval[:, j] = 1.0 if m == 0 else ((pts & m) == m).astype(np.float64)
    for i, a in enumerate(chars):
        signs = np.array([1.0 if (popcount(a & int(x)) % 2 == 0) else -1.0 for x in pts])
        C[i, :] = signs @ mon_eval
    # Singular values of the cross Gram.
    s = np.linalg.svd(C, compute_uv=False)
    # Monomial Gram on Z, real lift.
    G = mon_eval.T @ mon_eval
    ev = np.linalg.eigvalsh(G)
    ev = np.clip(ev, 0, None)
    # Projection energy of the origin indicator onto the real degree-2d span
    # on Z, via the Gram pseudoinverse — diagnostic only.
    return {
        "n_chars": len(chars),
        "n_mons": len(mons),
        "sigma_max": float(s[0]) if len(s) else 0.0,
        "sigma_min": float(s[-1]) if len(s) else 0.0,
        "sigma_ratio": float(s[-1] / s[0]) if len(s) and s[0] else 0.0,
        "rank_tol": int(np.sum(s > 1e-8 * (s[0] if len(s) else 1.0))),
        "gram_eig_min": float(ev[0]) if len(ev) else 0.0,
        "gram_eig_max": float(ev[-1]) if len(ev) else 0.0,
        "gram_rank": int(np.sum(ev > 1e-8 * (ev[-1] if len(ev) else 1.0))),
        "zc": int(z.sum()),
    }


def omega_cross(n: int, d: int, z: np.ndarray) -> dict:
    """Cross Gram with complex cube roots: rows are a sample of frequency
    vectors b in {0,1,2}^N of weight <= d, columns are monomials deg<=2d,
    entries sum_x A(x) omega^{b·x} x^S. N is kept small because 3^N grows.
    """
    if n > 6:
        return {"skipped": 1}
    omega = np.exp(2j * math.pi / 3)
    M = 1 << n
    pts = np.flatnonzero(z)
    mons = monomials(n, min(2 * d, n))
    # Enumerate b in {0,1,2}^n with at most d nonzero coordinates.
    freqs = []
    # recursive generation
    def rec(pos, left, vec):
        if pos == n:
            freqs.append(tuple(vec))
            return
        rec(pos + 1, left, vec + [0])
        if left:
            rec(pos + 1, left - 1, vec + [1])
            rec(pos + 1, left - 1, vec + [2])
    rec(0, d, [])
    mon_eval = np.zeros((len(pts), len(mons)), dtype=np.complex128)
    for j, m in enumerate(mons):
        mon_eval[:, j] = 1.0 if m == 0 else ((pts & m) == m).astype(np.float64)
    C = np.zeros((len(freqs), len(mons)), dtype=np.complex128)
    for i, b in enumerate(freqs):
        dots = []
        for x in pts:
            s = 0
            xx = int(x)
            for t in range(n):
                if (xx >> t) & 1:
                    s += b[t]
            dots.append(omega ** (s % 3))
        C[i, :] = np.array(dots) @ mon_eval
    s = np.linalg.svd(C, compute_uv=False)
    return {
        "skipped": 0,
        "n_freq": len(freqs),
        "sigma_max": float(s[0]),
        "sigma_min": float(s[-1]),
        "rank_tol": int(np.sum(s > 1e-8 * s[0])),
    }


def origin_degree_f3(n: int, z: np.ndarray, maxk: int) -> int:
    """Exact F3 origin degree by incremental span membership."""
    pts = [int(x) for x in np.flatnonzero(z)]
    if not pts or pts[0] != 0:
        # flatnonzero keeps 0 first when z[0]
        pts = [0] + [p for p in pts if p != 0]
    rows = len(pts)
    basis: list[list[int]] = []
    pivrow: list[int] = []
    resid = [0] * rows
    resid[0] = 1

    def mod3(v: int) -> int:
        v %= 3
        return v + 3 if v < 0 else v

    for K in range(0, maxk + 1):
        for m in range(1 << n):
            if popcount(m) != K:
                continue
            col = [1 if (m == 0 or (x & m) == m) else 0 for x in pts]
            for p, prow in enumerate(pivrow):
                f = col[prow]
                if not f:
                    continue
                bp = basis[p]
                col = [mod3(col[i] - f * bp[i]) for i in range(rows)]
            piv = next((i for i in range(rows) if col[i]), -1)
            if piv < 0:
                continue
            inv = 1 if col[piv] == 1 else 2
            col = [mod3(v * inv) for v in col]
            for p, bp in enumerate(basis):
                f = bp[piv]
                if f:
                    basis[p] = [mod3(bp[i] - f * col[i]) for i in range(rows)]
            fr = resid[piv]
            if fr:
                resid = [mod3(resid[i] - fr * col[i]) for i in range(rows)]
            basis.append(col)
            pivrow.append(piv)
        if all(v == 0 for v in resid):
            return K
    return maxk + 1


def main() -> int:
    rows = []
    families_by_d = {
        2: ["sym_sum_e", "two_block", "rm_flat", "rand"],
        3: ["sym_sum_e", "sym_ed", "rm_flat", "rand"],
        4: ["sym_e1_ed", "sym_sum_e", "rm_flat", "rand"],
    }
    print("GRAM\tN\td\tfamily\tod\tzc\treal_resid_2d\tsigma_min\tsigma_max\tsigma_ratio\tgram_rank\tomega_rank")
    for d, fams in families_by_d.items():
        for n in (6, 8, 9):
            if d == 2 and n < 6:
                continue
            for fam in fams:
                if fam == "two_block" and n % 2:
                    continue
                coeffs = build_q(n, d, fam, seed=19 * n + d)
                z = zeros(n, coeffs)
                if z[0] != 1:
                    raise SystemExit(f"q(0) != 0 for {fam} N={n} d={d}")
                od = origin_degree_f3(n, z, n)
                resid = real_residual(n, z, 2 * d)
                spec = mixed_gram_singular(n, d, z)
                om = omega_cross(n, d, z)
                omega_rank = om.get("rank_tol", -1)
                print(
                    f"GRAM\t{n}\t{d}\t{fam}\t{od}\t{int(z.sum())}\t{resid:.6e}\t"
                    f"{spec['sigma_min']:.6e}\t{spec['sigma_max']:.6e}\t{spec['sigma_ratio']:.6e}\t"
                    f"{spec['gram_rank']}\t{omega_rank}"
                )
                rows.append((n, d, fam, od, resid, spec["sigma_ratio"]))
    # Threshold diagnostic: does sigma_ratio separate od<=2d from od>2d?
    low = [r for r in rows if r[3] <= 2 * r[1]]
    high = [r for r in rows if r[3] > 2 * r[1]]
    def avg(xs):
        return sum(xs) / len(xs) if xs else float("nan")
    print(
        "GRAMSEP\t"
        f"low_count={len(low)}\thigh_count={len(high)}\t"
        f"low_sigma_ratio_avg={avg([r[5] for r in low]):.6e}\t"
        f"high_sigma_ratio_avg={avg([r[5] for r in high]):.6e}\t"
        f"low_resid_avg={avg([r[4] for r in low]):.6e}\t"
        f"high_resid_avg={avg([r[4] for r in high]):.6e}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
