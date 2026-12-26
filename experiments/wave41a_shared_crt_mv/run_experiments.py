#!/usr/bin/env python3
"""Wave 41A: shared-coordinate CRT packing for Z/6Z matching vectors.

Builds explicit families, scans multi-slice unions, bivariate/trivariate
BBR-style lifts, and prime-power degree balances. Writes artifacts that
verify.py rechecks independently.
"""

from __future__ import annotations

import json
import math
import time
from itertools import combinations, product
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ART.mkdir(exist_ok=True)

STANDING = {
    17: 8228,
    18: 9844,
    20: 19114,
    21: 21679,
    22: 33649,
    23: 33925,
    24: 44853,
}

# CRT: 3*a2 + 4*a3 mod 6.
def crt(a2: int, a3: int) -> int:
    return (3 * (a2 % 2) + 4 * (a3 % 3)) % 6


def binom(n: int, k: int) -> int:
    if k < 0 or k > n or n < 0:
        return 0
    return math.comb(n, k)


def binom_mod(n: int, k: int, p: int) -> int:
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


def eval_binom_poly(coeffs: list[int], t: int, mod: int) -> int:
    s = 0
    for k, ck in enumerate(coeffs):
        if ck:
            s += ck * binom_mod(t, k, mod)
    return s % mod


def first_joint_zero(c2: list[int], c3: list[int], limit: int) -> int:
    """Smallest t>=1 with f2(t)=0 mod 2 and f3(t)=0 mod 3, else limit+1."""
    for t in range(1, limit + 1):
        if eval_binom_poly(c2, t, 2) == 0 and eval_binom_poly(c3, t, 3) == 0:
            return t
    return limit + 1


def covering_length(c2: list[int], c3: list[int], limit: int) -> int:
    """Largest W such that every t in 1..W has f2(t) != 0 or f3(t) != 0, and f(0)=0."""
    if eval_binom_poly(c2, 0, 2) != 0 or eval_binom_poly(c3, 0, 3) != 0:
        return -1
    z = first_joint_zero(c2, c3, limit)
    return z - 1


def bbr_coeffs(p: int, e: int) -> list[int]:
    """G = sum_{j=1}^{p^e - 1} (-1)^{j+1} binom(., j), reduced mod p."""
    deg = p**e - 1
    coeffs = [0] * (deg + 1)
    for j in range(1, deg + 1):
        coeffs[j] = ((-1) ** (j + 1)) % p
    return coeffs


def lambda_ratio(W: int, d2: int, d3: int) -> float:
    return (W + 1) / ((d2 + 1) * (d3 + 1))


def monomials(h: int, deg: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = [()]
    for k in range(1, deg + 1):
        out.extend(combinations(range(h), k))
    return out


def dim_upto(h: int, deg: int) -> int:
    return sum(binom(h, k) for k in range(0, deg + 1))


def interpolate_binom(values: list[int], mod: int) -> list[int]:
    """Binomial-basis coefficients of a function given on t=0..d, arithmetic mod `mod`."""
    d = len(values) - 1
    coeffs = [0] * (d + 1)
    for k in range(d + 1):
        s = values[k] % mod
        for j in range(k):
            s -= coeffs[j] * binom(k, j)
        coeffs[k] = s % mod
    return coeffs


def intersection_poly_from_or(c_or: list[int], w: int, mod: int) -> list[int]:
    """P(t) = R(w - t), same degree, binomial coefficients mod `mod`."""
    deg = len(c_or) - 1
    values = []
    for t in range(deg + 1):
        s = w - t
        if s < 0:
            # Outside the slice identity; keep a defined value via the integer binomial expansion.
            val = 0
            for k, ck in enumerate(c_or):
                val += ck * binom(s, k)
            values.append(val % mod)
        else:
            values.append(eval_binom_poly(c_or, s, mod))
    return interpolate_binom(values, mod)


def subset_mask(sub: tuple[int, ...]) -> int:
    m = 0
    for i in sub:
        m |= 1 << i
    return m


def build_side_vectors(sets: list[int], mons: list[tuple[int, ...]], coeffs: list[int], mod: int, weighted: bool):
    """Inclusion vectors. If weighted, multiply by the binomial coefficient of the monomial degree."""
    rows = []
    mon_masks = [subset_mask(A) for A in mons]
    mon_deg = [len(A) for A in mons]
    for S in sets:
        row = []
        for mask, k in zip(mon_masks, mon_deg):
            bit = 1 if (mask & ~S) == 0 else 0
            if weighted:
                ck = coeffs[k] if k < len(coeffs) else 0
                row.append((ck * bit) % mod)
            else:
                row.append(bit % mod)
        rows.append(row)
    return rows


def pack_shared(u2, v2, u3, v3):
    m2 = len(u2[0])
    m3 = len(u3[0])
    m = max(m2, m3)
    U, V = [], []
    for i in range(len(u2)):
        uu, vv = [], []
        for k in range(m):
            a2 = u2[i][k] if k < m2 else 0
            b2 = v2[i][k] if k < m2 else 0
            a3 = u3[i][k] if k < m3 else 0
            b3 = v3[i][k] if k < m3 else 0
            uu.append(crt(a2, a3))
            vv.append(crt(b2, b3))
        U.append(uu)
        V.append(vv)
    return U, V


def pack_concat(u2, v2, u3, v3):
    U, V = [], []
    for i in range(len(u2)):
        U.append([((3 * x) % 6) for x in u2[i]] + [((4 * y) % 6) for y in u3[i]])
        V.append([((3 * x) % 6) for x in v2[i]] + [((4 * y) % 6) for y in v3[i]])
    return U, V


def check_mv_numpy(U, V) -> tuple[bool, str]:
    A = np.array(U, dtype=np.int64)
    B = np.array(V, dtype=np.int64)
    G = (A @ B.T) % 6
    M = G.shape[0]
    if not np.all(np.diag(G) == 0):
        i = int(np.where(np.diag(G) != 0)[0][0])
        return False, f"diagonal {i} = {int(G[i, i])}"
    G2 = G.copy()
    np.fill_diagonal(G2, 1)
    if np.any(G2 == 0):
        idx = np.argwhere(G2 == 0)[0]
        return False, f"off-diagonal zero at {(int(idx[0]), int(idx[1]))}"
    return True, f"M={M}"


def rank_mod(mat: np.ndarray, p: int) -> int:
    a = np.array(mat, dtype=np.int64) % p
    rows, cols = a.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if a[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            a[[r, piv]] = a[[piv, r]]
        inv = pow(int(a[r, c]), -1, p)
        a[r] = (a[r] * inv) % p
        for i in range(rows):
            if i != r and a[i, c] % p != 0:
                a[i] = (a[i] - a[i, c] * a[r]) % p
        r += 1
        if r == rows:
            break
    return r


def drop_coordinates(U, V):
    """Greedy coordinate deletion that preserves the MV predicate."""
    m = len(U[0])
    keep = list(range(m))
    changed = True
    while changed and len(keep) > 1:
        changed = False
        for idx in list(keep):
            trial = [k for k in keep if k != idx]
            Ut = [[row[k] for k in trial] for row in U]
            Vt = [[row[k] for k in trial] for row in V]
            ok, _ = check_mv_numpy(Ut, Vt)
            if ok:
                keep = trial
                changed = True
                break
    Ut = [[row[k] for k in keep] for row in U]
    Vt = [[row[k] for k in keep] for row in V]
    return Ut, Vt, keep


def sets_of_weight(h: int, w: int) -> list[int]:
    out = []
    for comb in combinations(range(h), w):
        out.append(subset_mask(comb))
    return out


def build_slice_family(h: int, w: int, c2: list[int], c3: list[int], packing: str):
    """Uniform weight-w slice. Inner product realizes R(w - |S cap T|)."""
    d2 = len(c2) - 1
    d3 = len(c3) - 1
    # Intersection polynomials P(t) = R(w-t).
    p2 = intersection_poly_from_or(c2, w, 2)
    p3 = intersection_poly_from_or(c3, w, 3)
    sets = sets_of_weight(h, w)
    if packing == "shared":
        D = max(d2, d3)
        mons = monomials(h, D)
        # Pad coefficient lists.
        cc2 = p2 + [0] * (D - d2)
        cc3 = p3 + [0] * (D - d3)
        u2 = build_side_vectors(sets, mons, cc2, 2, weighted=False)
        v2 = build_side_vectors(sets, mons, cc2, 2, weighted=True)
        u3 = build_side_vectors(sets, mons, cc3, 3, weighted=False)
        v3 = build_side_vectors(sets, mons, cc3, 3, weighted=True)
        U, V = pack_shared(u2, v2, u3, v3)
    elif packing == "concat":
        mons2 = monomials(h, d2)
        mons3 = monomials(h, d3)
        u2 = build_side_vectors(sets, mons2, p2, 2, weighted=False)
        v2 = build_side_vectors(sets, mons2, p2, 2, weighted=True)
        u3 = build_side_vectors(sets, mons3, p3, 3, weighted=False)
        v3 = build_side_vectors(sets, mons3, p3, 3, weighted=True)
        U, V = pack_concat(u2, v2, u3, v3)
    else:
        raise ValueError(packing)
    return U, V, sets


def or_value(c2, c3, t: int) -> int:
    return crt(eval_binom_poly(c2, t, 2), eval_binom_poly(c3, t, 3))


def search_best_cover(d2: int, d3: int, limit: int) -> dict:
    """Exhaustive coefficient search. Feasible only for small degrees."""
    best = {"W": -1, "c2": None, "c3": None}
    # Constant term must be 0.
    ranges2 = [range(1)] + [range(2)] * d2
    ranges3 = [range(1)] + [range(3)] * d3
    for c2t in product(*ranges2):
        c2 = list(c2t)
        # Precompute f2 on 0..limit
        f2 = [eval_binom_poly(c2, t, 2) for t in range(limit + 1)]
        if f2[0] != 0:
            continue
        for c3t in product(*ranges3):
            c3 = list(c3t)
            if eval_binom_poly(c3, 0, 3) != 0:
                continue
            W = 0
            for t in range(1, limit + 1):
                if f2[t] == 0 and eval_binom_poly(c3, t, 3) == 0:
                    break
                W = t
            if W > best["W"]:
                best = {"W": W, "c2": c2, "c3": c3}
                if W == limit:
                    return best
    return best


def bbr_cover(a: int, b: int, limit: int) -> dict:
    c2 = bbr_coeffs(2, a)
    c3 = bbr_coeffs(3, b)
    W = covering_length(c2, c3, limit)
    d2 = len(c2) - 1
    d3 = len(c3) - 1
    return {
        "a": a,
        "b": b,
        "d2": d2,
        "d3": d3,
        "W": W,
        "lambda": lambda_ratio(W, d2, d3) if W >= 0 else None,
        "c2": c2,
        "c3": c3,
    }


def c_eff(M: int, m: int) -> float | None:
    if M <= 1 or m <= 2:
        return None
    lm = math.log(m)
    if lm <= 1:
        return None
    return math.log(M) * math.log(lm) / (lm * lm)


def family_sizes(h: int, w: int, d2: int, d3: int) -> dict:
    M = binom(h, w)
    m_shared = dim_upto(h, max(d2, d3))
    m_concat = dim_upto(h, d2) + dim_upto(h, d3)
    return {
        "h": h,
        "w": w,
        "M": M,
        "m_shared": m_shared,
        "m_concat": m_concat,
        "c_shared": c_eff(M, m_shared),
        "c_concat": c_eff(M, m_concat),
    }


def optimize_slice(W: int, d2: int, d3: int, h_max: int) -> dict:
    best_s = None
    best_c = None
    w_max = min(W, h_max)
    for w in range(1, w_max + 1):
        for h in range(max(w, max(d2, d3) + 1), h_max + 1):
            rec = family_sizes(h, w, d2, d3)
            if rec["c_shared"] is None:
                continue
            if best_s is None or rec["c_shared"] > best_s["c_shared"]:
                best_s = rec
            if best_c is None or (rec["c_concat"] or -1) > (best_c["c_concat"] or -1):
                best_c = rec
    return {"best_shared": best_s, "best_concat": best_c}


def multi_slice_polynomial_scan(h: int, weights: list[int], c2, c3) -> dict:
    """Try one intersection polynomial for a union of weights.

    Diagonal requires the realized value to vanish at every included weight.
    Distinct sets must not realize a vanishing intersection size.
    """
    # Use deficit form per the largest weight only as a probe; then test the
    # actual inclusion construction is not assumed. We enumerate intersection
    # sizes that occur.
    weights = sorted(set(weights))
    masks_by_w = {w: sets_of_weight(h, w) for w in weights}
    # Predicate candidates:
    # 1. R(|S delta T|) style is not an inner product of inclusion monomials.
    # 2. A single P(|S cap T|) that vanishes on every diagonal weight.
    # Scan whether any vanishing set Z of residues can separate the union.
    # Necessary condition: no distinct pair has intersection in Z, and every
    # diagonal weight is in Z. For equal weights, off-diagonal intersections
    # are at most w-1, so Z cannot contain those. Hence Z can contain a weight
    # w only if w never occurs as an intersection of a distinct pair.
    occurring_off = set()
    diagonals = set(weights)
    family = []
    for w in weights:
        family.extend((w, S) for S in masks_by_w[w])
    # Cap enumeration.
    if len(family) > 2500:
        return {"h": h, "weights": weights, "skipped": True, "M": len(family)}
    collision = None
    for i in range(len(family)):
        wi, Si = family[i]
        for j in range(len(family)):
            if i == j:
                continue
            wj, Sj = family[j]
            inter = bin(Si & Sj).count("1")
            if inter in diagonals:
                # A single P of the intersection vanishes at every diagonal
                # weight, so this pair collides.
                collision = {
                    "i_weight": wi,
                    "j_weight": wj,
                    "intersection": inter,
                }
                break
        if collision:
            break
    return {
        "h": h,
        "weights": weights,
        "M": len(family),
        "single_intersection_poly_separates": collision is None,
        "collision": collision,
    }


def deficit_cross_collision(h: int, w_small: int, w_large: int) -> dict:
    """R(|T \\ S|) vanishes when T subset S, so unequal slices collide."""
    small = next(combinations(range(h), w_small))
    large = tuple(sorted(set(small) | set(range(w_small, w_large))))
    S = set(small)
    T = set(large)
    return {
        "h": h,
        "w_small": w_small,
        "w_large": w_large,
        "T_minus_S": len(T - S),
        "S_minus_T": len(S - T),
        "contained": T <= S or S <= T,
    }


def eval_multi_binom(coeffs: dict, t1: int, t2: int, mod: int) -> int:
    s = 0
    for (k1, k2), ck in coeffs.items():
        if ck:
            s += ck * binom_mod(t1, k1, mod) * binom_mod(t2, k2, mod)
    return s % mod


def bivariate_cover_search(d2: int, d3: int, grid: int) -> dict:
    """Search low-degree bivariate polynomials zero only at (0,0) on a grid.

    Total degree at most d. Coefficient count grows quickly, so the search is
    randomized plus the axis-aligned BBR product.
    """
    rng = np.random.default_rng(41)

    def random_poly(deg, mod):
        coeffs = {}
        for k1 in range(deg + 1):
            for k2 in range(deg + 1 - k1):
                if k1 == 0 and k2 == 0:
                    coeffs[(0, 0)] = 0
                else:
                    coeffs[(k1, k2)] = int(rng.integers(0, mod))
        return coeffs

    def covers(c2, c3, W1, W2) -> bool:
        if eval_multi_binom(c2, 0, 0, 2) != 0 or eval_multi_binom(c3, 0, 0, 3) != 0:
            return False
        for t1 in range(W1 + 1):
            for t2 in range(W2 + 1):
                if t1 == 0 and t2 == 0:
                    continue
                if eval_multi_binom(c2, t1, t2, 2) == 0 and eval_multi_binom(c3, t1, t2, 3) == 0:
                    return False
        return True

    # Axis-aligned product of univariate BBR seeds: zero on the axes only if
    # both coordinates are handled. Use f(t1,t2) built from univariate covers.
    best = {"W1": 0, "W2": 0, "area": 0, "method": None, "c2": None, "c3": None}

    # Random trials.
    trials = 400 if d2 + d3 <= 6 else 80
    for _ in range(trials):
        c2 = random_poly(d2, 2)
        c3 = random_poly(d3, 3)
        # Grow a square while covered.
        W = 0
        for cand in range(1, grid + 1):
            if covers(c2, c3, cand, cand):
                W = cand
            else:
                break
        area = (W + 1) * (W + 1) - 1
        if area > best["area"]:
            best = {
                "W1": W,
                "W2": W,
                "area": area,
                "method": "random",
                "c2": {f"{a},{b}": v for (a, b), v in c2.items()},
                "c3": {f"{a},{b}": v for (a, b), v in c3.items()},
            }

    # Structured: OR of the two coordinates via univariate BBR, combined by
    # a modulus-respecting product is not multilinear of low degree. Instead
    # use f(t1, t2) = f_univ(t1) + f_univ(t2) with a correction, checked raw.
    for a, b in ((1, 1), (2, 1), (2, 2), (3, 1)):
        if (2**a - 1) > d2 or (3**b - 1) > d3:
            continue
        u2 = bbr_coeffs(2, a)
        u3 = bbr_coeffs(3, b)
        c2 = {(k, 0): u2[k] for k in range(len(u2))}
        c3 = {(k, 0): u3[k] for k in range(len(u3))}
        # This ignores t2, so it cannot cover a 2D rectangle. Record the
        # univariate shadow only as a control.
        Wu = covering_length(u2, u3, grid)
        best.setdefault("univariate_shadow", Wu)

    # lambda analogue: covered nonzero grid points over degree budget.
    # Budget uses the number of bivariate monomials of total degree <= d,
    # which is binom(d+2, 2), times the two moduli factors already inside d2,d3.
    mon2 = (d2 + 1) * (d2 + 2) // 2
    mon3 = (d3 + 1) * (d3 + 2) // 2
    best["monomials_d2"] = mon2
    best["monomials_d3"] = mon3
    best["lambda_area"] = (best["area"] + 1) / (mon2 * mon3) if mon2 and mon3 else None
    best["d2"] = d2
    best["d3"] = d3
    return best


def trivariate_random_cover(d2: int, d3: int, grid: int, trials: int = 60) -> dict:
    rng = np.random.default_rng(7)

    def random_poly(deg, mod):
        coeffs = {}
        for k1 in range(deg + 1):
            for k2 in range(deg + 1 - k1):
                for k3 in range(deg + 1 - k1 - k2):
                    if k1 == k2 == k3 == 0:
                        coeffs[(0, 0, 0)] = 0
                    else:
                        coeffs[(k1, k2, k3)] = int(rng.integers(0, mod))
        return coeffs

    def evalp(coeffs, t, mod):
        s = 0
        for (k1, k2, k3), ck in coeffs.items():
            if ck:
                s += ck * binom_mod(t[0], k1, mod) * binom_mod(t[1], k2, mod) * binom_mod(t[2], k3, mod)
        return s % mod

    best_W = 0
    for _ in range(trials):
        c2 = random_poly(d2, 2)
        c3 = random_poly(d3, 3)
        W = 0
        for cand in range(1, grid + 1):
            ok = True
            for t in product(range(cand + 1), repeat=3):
                if t == (0, 0, 0):
                    continue
                if evalp(c2, t, 2) == 0 and evalp(c3, t, 3) == 0:
                    ok = False
                    break
            if ok:
                W = cand
            else:
                break
        best_W = max(best_W, W)
    mons = lambda d: sum(1 for k1 in range(d + 1) for k2 in range(d + 1 - k1) for k3 in range(d + 1 - k1 - k2))
    area = (best_W + 1) ** 3 - 1
    return {
        "d2": d2,
        "d3": d3,
        "W": best_W,
        "covered_nonzero": area,
        "lambda_volume": (area + 1) / (mons(d2) * mons(d3)),
        "trials": trials,
    }


def tensor_c_effect(M: int, m: int, r: int) -> dict:
    Mt = M**r
    mt = m**r
    return {
        "r": r,
        "M": Mt,
        "m": mt,
        "c_eff": c_eff(Mt, mt),
        "base_c_eff": c_eff(M, m),
    }


def asymptotic_scan() -> dict:
    """Optimize finite c_eff for growing BBR degrees, shared vs concat."""
    rows = []
    for a, b in ((2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 3), (5, 4), (6, 4)):
        cov = bbr_cover(a, b, limit=max(8, (2**a) * (3**b) + 4))
        # h_max kept moderate so binomials stay exact and the scan finishes.
        h_max = min(80, max(24, 3 * max(cov["W"], 1)))
        opt = optimize_slice(cov["W"], cov["d2"], cov["d3"], h_max=h_max)
        rows.append(
            {
                "a": a,
                "b": b,
                "d2": cov["d2"],
                "d3": cov["d3"],
                "W": cov["W"],
                "lambda": cov["lambda"],
                "h_max": h_max,
                "best_shared": opt["best_shared"],
                "best_concat": opt["best_concat"],
            }
        )
    return {"rows": rows}


def logbinom(n: int, k: int) -> float:
    if k < 0 or k > n:
        return float("-inf")
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def logdim(h: int, D: int) -> float:
    if D >= h:
        return h * math.log(2)
    lb = logbinom(h, D)
    logs = [lb]
    cur = lb
    for k in range(D, 0, -1):
        cur += math.log(k) - math.log(h - k + 1)
        logs.append(cur)
    m = max(logs)
    return m + math.log(sum(math.exp(x - m) for x in logs))


def optimized_c_eff(W: int, D: int, concat_factor: float = 1.0) -> dict:
    """Maximize finite c_eff for slice weight W and monomial degree D.

    concat_factor=2 models equal-degree concatenated packing, whose dimension
    is twice the shared monomial dimension up to lower-order terms.
    """
    best = None
    hs = set()
    base = max(D ** 3, W + 2, D + 2)
    for mul_num in range(1, 29):
        hs.add(int(base * mul_num / 4))
    h = max(W, D) + 2
    limit = max(16 * (D ** 3), W + 2)
    while h <= limit:
        hs.add(int(h))
        h = int(h * 1.25) + 1
    for h in hs:
        if h <= max(W, D):
            continue
        w = min(W, h - 1)
        logM = logbinom(h, w)
        logm = logdim(h, D) + math.log(concat_factor)
        if logm <= 1:
            continue
        c = logM * math.log(logm) / (logm * logm)
        if best is None or c > best["c_eff"]:
            best = {
                "c_eff": c,
                "h": h,
                "w": w,
                "log_m": logm,
                "W": W,
                "D": D,
                "concat_factor": concat_factor,
            }
    return best


def asymptotic_limit() -> dict:
    """Track the optimized constant toward lambda/4.

    For balanced degree D and covering W+1 = lambda_cover * (D+1)^2, the
    Johnson optimum h ~ D^3 has leading constant lambda_cover/4. The finite
    ratio sits above that limit while log log m / log D > 1.
    """
    rows = []
    for D in (32, 64, 128, 256, 512):
        for lam in (1.0, 1.75, 2.0):
            # Covering length used by the slice: W+1 = lam * (D+1)^2, capped
            # so the surrogate stays comparable across the scan.
            W = int(lam * (D + 1) * (D + 1) - 1)
            shared = optimized_c_eff(W, D, 1.0)
            concat = optimized_c_eff(W, D, 2.0)
            rows.append(
                {
                    "D": D,
                    "lambda": lam,
                    "W": W,
                    "target_lambda_over_4": lam / 4,
                    "surrogate_W_over_4D2": (W + 1) / (4 * D * D),
                    "shared": shared,
                    "concat": concat,
                    "shared_minus_concat": shared["c_eff"] - concat["c_eff"],
                }
            )
    # Successive shared ratios for lambda=2 should decrease toward 1/2.
    lam2 = [row["shared"]["c_eff"] for row in rows if row["lambda"] == 2.0]
    return {
        "rows": rows,
        "lambda2_shared_c_eff": lam2,
        "lambda2_decreasing": all(lam2[i] > lam2[i + 1] for i in range(len(lam2) - 1)),
        "limit_formula": "c = lambda/4 for balanced degrees; shared packing leaves lambda unchanged",
    }


def antichain_multislice(h: int, w_low: int, w_high: int, c2, c3) -> dict:
    """Union of two weights is an MV family only on an antichain.

    Each target T uses the deficit polynomial R(|T| - |S cap T|). The inner
    product vanishes when T is contained in S.
    """
    W = covering_length(c2, c3, max(40, w_high + 2))
    if w_high > W:
        return {"ok": False, "reason": "weight exceeds covering", "W": W}
    lows = sets_of_weight(h, w_low)
    highs = sets_of_weight(h, w_high)
    # Keep high sets, and only those low sets contained in no kept high set.
    kept_low = []
    for S in lows:
        if all((S & ~T) != 0 or S == T for T in highs):
            # S contained in T iff S & ~T == 0
            if all((S & ~T) != 0 for T in highs):
                kept_low.append(S)
    # Full high slice plus any low set is never an antichain on these ranges,
    # so also build a containment-free sample: one high set and low sets
    # outside it.
    sample_high = highs[0]
    sample_low = [S for S in lows if (S & ~sample_high) != 0][:12]
    family_sets = [sample_high] + sample_low
    weights = [w_high] + [w_low] * len(sample_low)

    D = max(len(c2), len(c3)) - 1
    mons = monomials(h, D)
    U, V = [], []
    for S, w in zip(family_sets, weights):
        p2 = intersection_poly_from_or(c2, w, 2)
        p3 = intersection_poly_from_or(c3, w, 3)
        cc2 = p2 + [0] * (D - (len(p2) - 1))
        cc3 = p3 + [0] * (D - (len(p3) - 1))
        u2 = build_side_vectors([S], mons, cc2, 2, weighted=False)[0]
        v2 = build_side_vectors([S], mons, cc2, 2, weighted=True)[0]
        u3 = build_side_vectors([S], mons, cc3, 3, weighted=False)[0]
        v3 = build_side_vectors([S], mons, cc3, 3, weighted=True)[0]
        U.append([crt(a if i < len(u2) else 0, b if i < len(u3) else 0) for i, (a, b) in enumerate(zip(u2, u3))])
        # pack_shared expects equal lengths; both sides used the same monomials.
        V.append([crt(a, b) for a, b in zip(v2, v3)])
        U[-1] = [crt(u2[i], u3[i]) for i in range(len(mons))]
    ok, msg = check_mv_numpy(U, V)
    full_union_antichain = len(kept_low) == len(lows) and w_low == w_high
    return {
        "h": h,
        "w_low": w_low,
        "w_high": w_high,
        "W": W,
        "full_slice_union_is_antichain": False if w_low != w_high else True,
        "low_sets_outside_high_slice": len(kept_low),
        "sample_M": len(U),
        "sample_ok": ok,
        "sample_msg": msg,
        "single_high_slice_M": len(highs),
        "sample_beats_single_slice": ok and len(U) > len(highs),
        "full_union_antichain": full_union_antichain,
    }


def analytic_limit_probe() -> dict:
    """For the balanced Kutin schedule, track c_eff along an explicit sequence.

    Weight w = min(W, floor(lambda_target * d^2)) is not assumed. The probe
    uses the measured BBR covering W and chooses h = w * D, a standard
    Johnson scaling, then records c_eff. The limit of this scaling is
    reported from the numerical trend, not from a fitted claim above 1/2.
    """
    seq = []
    for a, b in ((3, 2), (4, 3), (5, 3), (6, 4), (7, 4), (8, 5)):
        cov = bbr_cover(a, b, limit=(2**a) * (3**b) + 2)
        W = cov["W"]
        d2, d3 = cov["d2"], cov["d3"]
        D = max(d2, d3)
        w = W
        # Choose h near w * log-scale. Scan a short ladder and keep best shared c.
        best = None
        for mult in (2, 3, 4, 6, 8, 12):
            h = max(w + 1, mult * max(w, D))
            if h > 400:
                continue
            rec = family_sizes(h, w, d2, d3)
            if rec["c_shared"] is None:
                continue
            if best is None or rec["c_shared"] > best["c_shared"]:
                best = rec
        seq.append(
            {
                "a": a,
                "b": b,
                "d2": d2,
                "d3": d3,
                "W": W,
                "lambda": cov["lambda"],
                "best": best,
            }
        )
    return {"sequence": seq}


def finite_rank_hunt() -> dict:
    """Build small shared-packed slices, compress by coordinate deletion, compare records."""
    covers = [
        bbr_cover(2, 1, 40),  # d2=3, d3=2
        bbr_cover(2, 2, 80),  # d2=3, d3=8
        bbr_cover(3, 2, 120),
    ]
    hits = []
    best_by_m = {}
    for cov in covers:
        if cov["W"] < 1:
            continue
        for w in range(1, min(cov["W"], 6) + 1):
            for h in range(max(w + 1, 6), 13):
                M = binom(h, w)
                D = max(cov["d2"], cov["d3"])
                m_nom = dim_upto(h, D)
                # Full pairwise check only for moderate families and dimensions.
                if M > 220 or m_nom > 400:
                    continue
                U, V, _ = build_slice_family(h, w, cov["c2"], cov["c3"], "shared")
                ok, msg = check_mv_numpy(U, V)
                if not ok:
                    hits.append({"h": h, "w": w, "ok": False, "msg": msg, "a": cov["a"], "b": cov["b"]})
                    continue
                Uc, Vc, keep = drop_coordinates(U, V)
                m = len(Uc[0])
                rec = {
                    "h": h,
                    "w": w,
                    "a": cov["a"],
                    "b": cov["b"],
                    "M": M,
                    "m_nominal": len(U[0]),
                    "m_compressed": m,
                    "standing": STANDING.get(m),
                    "beats_standing": bool(m in STANDING and M > STANDING[m]),
                }
                prev = best_by_m.get(m)
                if prev is None or M > prev["M"]:
                    best_by_m[m] = rec
                if rec["beats_standing"]:
                    hits.append(rec)
    return {
        "best_by_compressed_m": {str(k): v for k, v in sorted(best_by_m.items())},
        "record_beats": hits,
    }


def cartesian_product_probe() -> dict:
    """Cartesian product of an F2 MV family and an F3 MV family, shared packed.

    Over F2 the identity family has size m and is matching for the off-diagonal
    value 1 only for a restricted pattern. Use the standard pair:
    u_i = e_i, v_i = 1 - e_i on the all-ones? Check a tiny explicit product.
    """
    # F2 family of size 3 in dimension 3: u_i = e_i, v_i = e_i. Diagonal 1, not 0.
    # Use u_i = e_i, v_j with <u_i,v_i>=0 and <u_i,v_j>=1.
    # Dimension 3: vectors
    u2 = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    v2 = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    # Check F2 MV
    def ip(a, b, p):
        return sum(x * y for x, y in zip(a, b)) % p

    f2_ok = all(ip(u2[i], v2[i], 2) == 0 for i in range(3)) and all(
        ip(u2[i], v2[j], 2) != 0 for i in range(3) for j in range(3) if i != j
    )
    # F3 family size 3 dim 3: u=e_i, v=e_i gives diagonal 1.
    u3 = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    v3 = [[2, 2, 0], [2, 0, 2], [0, 2, 2]]  # 1+1=2, cross: depends
    f3_ok = all(ip(u3[i], v3[i], 3) == 0 for i in range(3)) and all(
        ip(u3[i], v3[j], 3) != 0 for i in range(3) for j in range(3) if i != j
    )
    result = {"f2_ok": f2_ok, "f3_ok": f3_ok, "product_ok": False, "M": 0, "m": 0}
    if not (f2_ok and f3_ok):
        # Fall back to a verified tiny pair by search.
        result["note"] = "seed families failed; product not built"
        return result
    U, V = [], []
    for i in range(3):
        for k in range(3):
            U.append([crt(u2[i][t], u3[k][t]) for t in range(3)])
            V.append([crt(v2[i][t], v3[k][t]) for t in range(3)])
    ok, msg = check_mv_numpy(U, V)
    result.update({"product_ok": ok, "msg": msg, "M": len(U), "m": 3, "U": U, "V": V})
    return result


def save_witness(name: str, U, V, meta: dict) -> None:
    payload = {"meta": meta, "U": U, "V": V}
    (ART / name).write_text(json.dumps(payload))


def main() -> None:
    t0 = time.time()
    report: dict = {"standing": STANDING}

    # --- identity checks ---
    rng = np.random.default_rng(41)
    ident_ok = True
    for _ in range(40):
        m = int(rng.integers(1, 8))
        u2 = rng.integers(0, 2, size=m)
        v2 = rng.integers(0, 2, size=m)
        u3 = rng.integers(0, 3, size=m)
        v3 = rng.integers(0, 3, size=m)
        ip2 = int(np.dot(u2, v2) % 2)
        ip3 = int(np.dot(u3, v3) % 3)
        packed_u = [crt(int(a), int(b)) for a, b in zip(u2, u3)]
        packed_v = [crt(int(a), int(b)) for a, b in zip(v2, v3)]
        ip = sum(x * y for x, y in zip(packed_u, packed_v)) % 6
        if ip != crt(ip2, ip3):
            ident_ok = False
            break
    report["crt_identity_ok"] = ident_ok

    # --- explicit shared vs concat slice ---
    cov = bbr_cover(2, 1, 40)  # degrees 3 and 2, modest dimension
    h, w = 8, min(3, cov["W"])
    Us, Vs, _ = build_slice_family(h, w, cov["c2"], cov["c3"], "shared")
    Uc, Vc, _ = build_slice_family(h, w, cov["c2"], cov["c3"], "concat")
    ok_s, msg_s = check_mv_numpy(Us, Vs)
    ok_c, msg_c = check_mv_numpy(Uc, Vc)
    report["explicit_slice"] = {
        "h": h,
        "w": w,
        "a": 2,
        "b": 1,
        "W": cov["W"],
        "d2": cov["d2"],
        "d3": cov["d3"],
        "M": len(Us),
        "m_shared": len(Us[0]),
        "m_concat": len(Uc[0]),
        "shared_ok": ok_s,
        "concat_ok": ok_c,
        "shared_msg": msg_s,
        "concat_msg": msg_c,
        "c2": cov["c2"],
        "c3": cov["c3"],
    }
    save_witness(
        "witness_shared_h8_w3.json",
        Us,
        Vs,
        {"kind": "shared", "h": h, "w": w, "a": 2, "b": 1, "c2": cov["c2"], "c3": cov["c3"]},
    )
    save_witness(
        "witness_concat_h8_w3.json",
        Uc,
        Vc,
        {"kind": "concat", "h": h, "w": w, "a": 2, "b": 1, "c2": cov["c2"], "c3": cov["c3"]},
    )

    # Second explicit family, unbalanced degrees, larger slice.
    cov2 = bbr_cover(3, 2, 80)
    h2, w2 = 9, min(4, cov2["W"])
    Us2, Vs2, _ = build_slice_family(h2, w2, cov2["c2"], cov2["c3"], "shared")
    ok2, msg2 = check_mv_numpy(Us2, Vs2)
    report["explicit_slice_2"] = {
        "h": h2,
        "w": w2,
        "W": cov2["W"],
        "d2": cov2["d2"],
        "d3": cov2["d3"],
        "M": len(Us2),
        "m_shared": len(Us2[0]),
        "m_concat_formula": dim_upto(h2, cov2["d2"]) + dim_upto(h2, cov2["d3"]),
        "shared_ok": ok2,
        "msg": msg2,
        "c2": cov2["c2"],
        "c3": cov2["c3"],
    }
    save_witness(
        "witness_shared_h9_w4.json",
        Us2,
        Vs2,
        {"kind": "shared", "h": h2, "w": w2, "a": 3, "b": 2, "c2": cov2["c2"], "c3": cov2["c3"]},
    )

    # --- multi-slice ---
    multi = []
    for h in (8, 9, 10):
        for r in range(6):
            weights = [w for w in range(1, h) if w % 6 == r]
            if len(weights) >= 2:
                multi.append(multi_slice_polynomial_scan(h, weights, cov["c2"], cov["c3"]))
        multi.append(multi_slice_polynomial_scan(h, [2, 3], cov["c2"], cov["c3"]))
        multi.append(multi_slice_polynomial_scan(h, [3, 5], cov["c2"], cov["c3"]))
    report["multi_slice"] = multi
    report["deficit_containment"] = deficit_cross_collision(8, 3, 5)

    # Explicit unequal-weight union using the weight-3 construction vectors
    # padded into the same monomial space, then a direct MV check of the union
    # of weight 2 and weight 3 with the weight-3 deficit polynomial. This is
    # expected to fail; the witness records the failure mode.
    # Build weight-3 family and weight-2 family on h=8 with the same cover,
    # each valid alone, then union and test.
    Ua, Va, _ = build_slice_family(8, 3, cov["c2"], cov["c3"], "shared")
    Ub, Vb, _ = build_slice_family(8, 2, cov["c2"], cov["c3"], "shared")
    # Dimensions match because both use max degree of the same cover.
    union_ok = False
    union_msg = "dimension mismatch"
    if len(Ua[0]) == len(Ub[0]):
        ok_u, union_msg = check_mv_numpy(Ua + Ub, Va + Vb)
        union_ok = ok_u
    report["explicit_union_w2_w3"] = {
        "ok": union_ok,
        "msg": union_msg,
        "M": len(Ua) + len(Ub),
        "m": len(Ua[0]),
        "alone_w3": check_mv_numpy(Ua, Va)[0],
        "alone_w2": check_mv_numpy(Ub, Vb)[0],
    }

    # Residue-class multi-slice with a polynomial that vanishes on a residue.
    # P(t) = t mod 2 and t mod 3 combined: vanishes when t ≡ 0 mod 6.
    # Characteristic-vector family in dimension h: inner product |S cap T|.
    # Uniform weight 6 on h=12: M=C(12,6)=924, too big to store fully; check
    # the predicate on intersection sizes instead and store a smaller h=8,
    # weight 6 family? C(8,6)=28.
    residue_sets = sets_of_weight(8, 6)
    Ur = []
    Vr = []
    for S in residue_sets:
        Ur.append([1 if (S >> i) & 1 else 0 for i in range(8)])
        Vr.append([1 if (S >> i) & 1 else 0 for i in range(8)])
    # Diagonal weight 6 ≡ 0 mod 6. Off-diagonal intersection of distinct 6-sets
    # in an 8-set is 4 or 5, neither 0 mod 6. So this is an MV family, size 28,
    # dimension 8. Record it. Multi-slice version: weights ≡ 0 mod 6, i.e. 0 and 6
    # on h=8. The empty set and... weight 0 is one set. Check union of weight 6
    # only first.
    ok_r, msg_r = check_mv_numpy(Ur, Vr)
    report["residue_weight6_h8"] = {"ok": ok_r, "msg": msg_r, "M": len(Ur), "m": 8}
    save_witness(
        "witness_weight6_h8.json",
        Ur,
        Vr,
        {"kind": "characteristic", "h": 8, "w": 6},
    )
    # Add weight 0 and weight 6? Only one weight-0 set. Intersection with a
    # 6-set is 0 ≡ 0 mod 6, collision if the predicate is |S cap T| mod 6.
    U0 = [[0] * 8]
    V0 = [[0] * 8]
    ok_u0, msg_u0 = check_mv_numpy(Ur + U0, Vr + V0)
    report["residue_union_w0_w6"] = {"ok": ok_u0, "msg": msg_u0}

    # --- covering / lambda / prime-power balances ---
    exhaustive = []
    for d2, d3, limit in (
        (1, 1, 12),
        (1, 2, 16),
        (2, 2, 20),
        (2, 3, 24),
        (3, 2, 24),
        (3, 3, 30),
        (3, 4, 36),
        (4, 3, 36),
        (4, 4, 48),
        (5, 4, 56),
        (4, 5, 56),
        (5, 5, 64),
        (6, 4, 64),
    ):
        # 2^{d2} * 3^{d3} * limit evaluations; skip if too large.
        space = (2**d2) * (3**d3)
        if space > 40000:
            exhaustive.append({"d2": d2, "d3": d3, "skipped": True, "space": space})
            continue
        t1 = time.time()
        best = search_best_cover(d2, d3, limit)
        exhaustive.append(
            {
                "d2": d2,
                "d3": d3,
                "limit": limit,
                "W": best["W"],
                "lambda": lambda_ratio(best["W"], d2, d3),
                "c2": best["c2"],
                "c3": best["c3"],
                "seconds": round(time.time() - t1, 3),
                "hit_limit": best["W"] == limit,
            }
        )
    report["exhaustive_cover"] = exhaustive

    balances = []
    for a in range(1, 7):
        for b in range(1, 6):
            limit = (2**a) * (3**b) + 3
            if limit > 2500:
                # Still evaluate; binomial Lucas is cheap, but cap the loop.
                limit = 2500
            covb = bbr_cover(a, b, limit)
            balances.append(
                {
                    "a": a,
                    "b": b,
                    "d2": covb["d2"],
                    "d3": covb["d3"],
                    "W": covb["W"],
                    "lambda": covb["lambda"],
                    "balanced": abs(math.log(2**a) - math.log(3**b)) < 0.35,
                    "hit_limit": covb["W"] >= limit,
                }
            )
    report["prime_power_balances"] = balances
    report["max_bbr_lambda"] = max(row["lambda"] for row in balances if row["lambda"] is not None)
    report["max_exhaustive_lambda"] = max(
        (row["lambda"] for row in exhaustive if row.get("lambda") is not None),
        default=None,
    )

    # --- bivariate / trivariate ---
    biv = []
    for d2, d3, grid in ((1, 1, 4), (2, 2, 5), (2, 3, 5), (3, 3, 4)):
        biv.append(bivariate_cover_search(d2, d3, grid))
    report["bivariate"] = [
        {k: v for k, v in row.items() if k not in ("c2", "c3")} | {"has_poly": row["c2"] is not None}
        for row in biv
    ]
    # Store one bivariate polynomial if it covered anything.
    report["bivariate_detail"] = biv[0]
    tri = [trivariate_random_cover(1, 1, 3), trivariate_random_cover(2, 2, 3, trials=40)]
    report["trivariate"] = tri

    # Tensor effect on the explicit family and on a larger symbolic size.
    report["tensor"] = [
        tensor_c_effect(len(Us), len(Us[0]), 2),
        tensor_c_effect(len(Us), len(Us[0]), 3),
        tensor_c_effect(binom(40, 8), dim_upto(40, 8), 2),
    ]

    # --- asymptotic ---
    report["asymptotic_scan"] = asymptotic_scan()
    report["analytic_limit_probe"] = analytic_limit_probe()
    report["asymptotic_limit"] = asymptotic_limit()
    report["antichain_multislice"] = antichain_multislice(8, 2, 3, cov["c2"], cov["c3"])

    # Shared vs concat dimension ratio on the same slice family.
    ratios = []
    for row in report["asymptotic_scan"]["rows"]:
        bs = row["best_shared"]
        if not bs:
            continue
        ratios.append(
            {
                "a": row["a"],
                "b": row["b"],
                "m_shared": bs["m_shared"],
                "m_concat": bs["m_concat"],
                "ratio_concat_over_shared": bs["m_concat"] / bs["m_shared"],
                "c_shared": bs["c_shared"],
                "c_concat": bs["c_concat"],
                "M": bs["M"],
                "h": bs["h"],
                "w": bs["w"],
            }
        )
    report["shared_vs_concat"] = ratios

    # Finite hunt.
    report["finite_hunt"] = finite_rank_hunt()
    report["cartesian"] = {k: v for k, v in cartesian_product_probe().items() if k not in ("U", "V")}
    cart = cartesian_product_probe()
    if cart.get("product_ok"):
        save_witness("witness_cartesian.json", cart["U"], cart["V"], {"kind": "cartesian", "m": cart["m"]})

    # Verdict numbers.
    finite_c = []
    for row in report["analytic_limit_probe"]["sequence"]:
        if row["best"] and row["best"]["c_shared"] is not None:
            finite_c.append(row["best"]["c_shared"])
    scan_c = []
    for row in report["asymptotic_scan"]["rows"]:
        bs = row["best_shared"]
        if bs and bs["c_shared"] is not None:
            scan_c.append(bs["c_shared"])
    report["max_finite_c_eff_shared"] = max(finite_c + scan_c) if (finite_c or scan_c) else None
    report["lambda_exceeds_2"] = bool(
        (report["max_bbr_lambda"] or 0) > 2 or (report["max_exhaustive_lambda"] or 0) > 2
    )
    report["finite_record_beaten"] = any(
        rec.get("beats_standing") for rec in report["finite_hunt"]["best_by_compressed_m"].values()
    )
    report["seconds"] = round(time.time() - t0, 3)

    (ART / "results.json").write_text(json.dumps(report, indent=2))
    print(json.dumps({
        "crt_identity_ok": report["crt_identity_ok"],
        "explicit_shared": report["explicit_slice"]["shared_ok"],
        "m_shared": report["explicit_slice"]["m_shared"],
        "m_concat": report["explicit_slice"]["m_concat"],
        "union_w2_w3_ok": report["explicit_union_w2_w3"]["ok"],
        "max_bbr_lambda": report["max_bbr_lambda"],
        "max_exhaustive_lambda": report["max_exhaustive_lambda"],
        "max_finite_c_eff_shared": report["max_finite_c_eff_shared"],
        "lambda2_c_eff_trend": report["asymptotic_limit"]["lambda2_shared_c_eff"],
        "antichain_sample_ok": report["antichain_multislice"]["sample_ok"],
        "finite_record_beaten": report["finite_record_beaten"],
        "seconds": report["seconds"],
    }, indent=2))


if __name__ == "__main__":
    main()
