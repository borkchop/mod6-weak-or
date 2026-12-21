#!/usr/bin/env python3
"""Exact asymptotic accounting for Wave 40A.

Normalization, natural logarithms:
    M = exp( (c - o(1)) * (log m)^2 / log log m ).

Finite c_eff lies above the limit and decreases toward it. A finite value
above 1/2 is not a proof that c > 1/2.
"""
from __future__ import annotations

import math
from math import comb, log


def dim_upto(n: int, d: int) -> int:
    d = min(d, n)
    return sum(comb(n, k) for k in range(d + 1))


def c_eff(M: int, m: int) -> float:
    if M <= 1 or m <= 2:
        return 0.0
    lm = log(m)
    if lm <= 1.0:
        return 0.0
    return log(M) * log(lm) / (lm * lm)


def scan_univariate(D: int, W: int) -> tuple[float, int, int, int, int]:
    best = (-1.0, 0, 0, 0, 0)
    n_lo = max(2 * W, D + 1, 2)
    n_hi = max(n_lo + 2, 4 * (D ** 3), 8 * W, 64)
    # Coarse then local refinement keeps large-D scans cheap.
    step = max(1, (n_hi - n_lo) // 80)
    candidates = list(range(n_lo, n_hi + 1, step))
    if candidates[-1] != n_hi:
        candidates.append(n_hi)
    for n in candidates:
        w = min(W, n // 2)
        m = dim_upto(n, D)
        M = comb(n, w)
        c = c_eff(M, m)
        if c > best[0]:
            best = (c, n, w, m, M)
    # local refinement around the coarse winner
    _, n0, _, _, _ = best
    for n in range(max(n_lo, n0 - step), min(n_hi, n0 + step) + 1):
        w = min(W, n // 2)
        m = dim_upto(n, D)
        M = comb(n, w)
        c = c_eff(M, m)
        if c > best[0]:
            best = (c, n, w, m, M)
    return best


def scan_additive(D: int, W: int, w_small: int) -> tuple[float, int, int, int, int, float]:
    best = (-1.0, 0, 0, 0, 0, 0.0)
    n_lo = max(2 * W, D + 1, 2)
    n_hi = max(n_lo + 2, 4 * (D ** 3), 8 * W, 64)
    ns = max(2 * max(w_small, 1), 2)
    step = max(1, (n_hi - n_lo) // 80)
    candidates = list(range(n_lo, n_hi + 1, step))
    if candidates[-1] != n_hi:
        candidates.append(n_hi)
    for nL in candidates:
        w = min(W, nL // 2)
        m = dim_upto(nL, D) + dim_upto(ns, D)
        M = comb(nL, w) * comb(ns, w_small)
        c = c_eff(M, m)
        if c > best[0]:
            # polynomial overhead relative to the large slice alone
            overhead = log(comb(ns, w_small))
            best = (c, nL, w, m, M, overhead)
    return best


def scan_nonadd(D: int, W: int) -> tuple[float, int, int, int, int]:
    best = (-1.0, 0, 0, 0, 0)
    n_lo = max(2 * W, D + 1, 2)
    n_hi = max(n_lo + 2, 4 * (D ** 3), 8 * W, 64)
    step = max(1, (n_hi - n_lo) // 60)
    candidates = list(range(n_lo, n_hi + 1, step))
    if candidates[-1] != n_hi:
        candidates.append(n_hi)
    for n in candidates:
        w = min(W, n // 2)
        block = dim_upto(n, D)
        m = block * block
        M = comb(n, w) ** 2
        c = c_eff(M, m)
        if c > best[0]:
            best = (c, n, w, m, M)
    return best


def main() -> None:
    lam = 1.75
    target = lam / 4.0
    print("ASYMPTOTICS c_eff = log(M) * log(log m) / (log m)^2")
    print(f"ray lambda={lam} target c=lambda/4={target}")
    print("UNIVARIATE")
    univ = {}
    for D in (3, 6, 9, 12, 18, 24, 30):
        W = int(lam * (D + 1) * (D + 1)) - 1
        c, n, w, m, M = scan_univariate(D, W)
        univ[D] = (c, n, w, m, M, W)
        print(
            f"  D={D} W={W} n={n} w={w} m={m} logM={log(M):.4f} "
            f"c_eff={c:.6f} gap_to_target={c - target:.6f}"
        )

    print("ADDITIVE small weight = 2D+1, the pure-ternary cap")
    gaps = []
    for D in (3, 6, 9, 12, 18, 24, 30):
        W = int(lam * (D + 1) * (D + 1)) - 1
        w_small = 2 * D + 1
        c, n, w, m, M, overhead = scan_additive(D, W, w_small)
        cu = univ[D][0]
        gaps.append(c - cu)
        print(
            f"  D={D} W={W} w_small={w_small} nL={n} m={m} logM={log(M):.4f} "
            f"c_eff={c:.6f} univ_c={cu:.6f} delta={c - cu:.6f} log_small_slice={overhead:.4f}"
        )

    print("NONADD product dimension")
    for D in (3, 6, 9, 12, 18, 24):
        W = int(lam * (D + 1) * (D + 1)) - 1
        c, n, w, m, M = scan_nonadd(D, W)
        cu = univ[D][0]
        print(
            f"  D={D} W={W} n={n} m={m} logM={log(M):.4f} "
            f"c_eff={c:.6f} half_univ={cu / 2:.6f} delta={c - cu / 2:.6f}"
        )

    print("PACKING")
    for m in (10**3, 10**6, 10**9, 10**12):
        # synthetic family with c_eff exactly 0.40 at dimension m
        M = int(math.exp(0.40 * (log(m) ** 2) / log(log(m))))
        print(f"  m={m} c_eff(m)={c_eff(M, m):.6f} c_eff(2m)={c_eff(M, 2 * m):.6f}")

    # The additive gap must shrink in absolute value along the ray, apart from
    # coarse-grid noise. Compare the last sample with the first.
    print(f"ADDITIVE_DELTA first={gaps[0]:.6f} last={gaps[-1]:.6f}")
    if abs(gaps[-1]) > abs(gaps[0]) + 0.02 and abs(gaps[-1]) > 0.03:
        print("ADDITIVE_GAP_NOT_SHRINKING")
        raise SystemExit(1)
    last_univ = univ[30][0]
    print(f"UNIV_LAST_C_EFF {last_univ:.6f} target {target:.6f}")
    if last_univ > 0.5:
        # still a finite-size value; the trend must be decreasing toward the target
        print("FINITE_C_EFF_ABOVE_HALF decreasing_trend_required")
    # monotone decrease of univariate c_eff along the sampled ray
    seq = [univ[D][0] for D in (3, 6, 9, 12, 18, 24, 30)]
    if any(seq[i] < seq[i + 1] - 1e-6 for i in range(len(seq) - 1)):
        print("UNIV_C_EFF_NOT_DECREASING", seq)
        raise SystemExit(1)
    if seq[-1] >= seq[0]:
        print("UNIV_C_EFF_DID_NOT_FALL")
        raise SystemExit(1)
    print("ASYMPTOTIC_TREND_OK")


if __name__ == "__main__":
    main()
