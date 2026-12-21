#!/usr/bin/env python3
"""Exact Grolmusz (2000) and Kutin (2002) Z/6Z construction sizes.

Dimension is the ambient length of the matching-vector / characteristic
vectors. Family size is the number of vectors.

Convention: |F| = exp(c * (log n)^2 / log log n) with exp and log an
inverse pair (natural log in the numerical implied-c values).
"""
from __future__ import annotations

import json
import math
from math import comb, log
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "wave19b"


def bbr_params(n: int) -> tuple[int, int, int, int]:
    """Minimal BBR degree for weak OR on n bits modulo 6.

    Need period 2**e2 * 3**e3 > n, both primes used.
    Returns (degree, e2, e3, period).
    """
    best = None
    max_e = int(math.log2(max(n, 2))) + 3
    max_f = int(math.log(max(n, 2)) / math.log(3)) + 3
    for e2 in range(1, max_e + 1):
        p2 = 1 << e2
        for e3 in range(1, max_f + 1):
            p3 = 3 ** e3
            period = p2 * p3
            if period <= n:
                continue
            deg = max(p2 - 1, p3 - 1)
            cand = (deg, e2, e3, period)
            if best is None or cand < best:
                best = cand
    if best is None:
        raise RuntimeError(f"no BBR parameters for n={n}")
    return best


def binom_coeffs_g(pe: int) -> list[int]:
    coeffs = [0] * pe
    for j in range(1, pe):
        coeffs[j] = 1 if (j % 2 == 1) else -1
    return coeffs


def crt_poly_binom_coeffs(e2: int, e3: int) -> list[int]:
    """Binomial-basis coefficients of Q = 3*g_{2^e2} + 4*g_{3^e3}."""
    p2 = 1 << e2
    p3 = 3 ** e3
    deg = max(p2, p3) - 1
    c2 = binom_coeffs_g(p2)
    c3 = binom_coeffs_g(p3)
    out = [0] * (deg + 1)
    for j in range(1, deg + 1):
        a = c2[j] if j < len(c2) else 0
        b = c3[j] if j < len(c3) else 0
        out[j] = 3 * a + 4 * b
    return out


def Q_eval(coeffs: list[int], x: int) -> int:
    s = 0
    for j, c in enumerate(coeffs):
        if c and x >= j:
            s += c * comb(x, j)
    return s


def shift_coeffs_for_Q_of_x_plus_1(coeffs: list[int]) -> list[int]:
    deg = len(coeffs) - 1
    g = [0] * (deg + 1)
    for j in range(deg + 1):
        cj = coeffs[j]
        cjp = coeffs[j + 1] if j + 1 <= deg else 0
        g[j] = cj + cjp
    return g


def nonzero_degrees(coeffs: list[int]) -> list[int]:
    return [j for j, c in enumerate(coeffs) if c % 6 != 0]


def universe_size_collapsed(degrees: list[int], N: int) -> int:
    dim = 0
    for j in degrees:
        if N >= j:
            dim += comb(N, j)
            if dim > 10**18:
                return dim
    return dim


def log_binom(N: int, k: int) -> float:
    if k < 0 or k > N:
        return float("-inf")
    return math.lgamma(N + 1) - math.lgamma(k + 1) - math.lgamma(N - k + 1)


def periods_upto(t_limit: int) -> list[tuple[int, int, int]]:
    out = []
    for e2 in range(1, 16):
        for e3 in range(1, 10):
            t = (1 << e2) * (3 ** e3)
            if 2 <= t <= t_limit:
                out.append((t, e2, e3))
    out.sort()
    return out


def validate_period(t: int, e2: int, e3: int) -> list[int]:
    coeffs_Q = crt_poly_binom_coeffs(e2, e3)
    if Q_eval(coeffs_Q, t) % 6 != 0:
        raise RuntimeError(f"Q({t}) not 0 mod 6")
    # Spot-check the forbidden residues rather than every residue for large t.
    checks = list(range(1, min(t, 8))) + [t // 2, t - 1]
    for x in checks:
        if 0 < x < t and Q_eval(coeffs_Q, x) % 6 == 0:
            raise RuntimeError(f"Q({x}) vanished for t={t}")
    return shift_coeffs_for_Q_of_x_plus_1(coeffs_Q)


def largest_N_for_dim(degrees: list[int], max_dim: int, N_min: int) -> int | None:
    if universe_size_collapsed(degrees, N_min) > max_dim:
        return None
    lo = N_min
    hi = max(N_min, 2)
    while universe_size_collapsed(degrees, hi) <= max_dim and hi < 10**7:
        lo = hi
        hi *= 2
    left, right = lo, min(hi, 10**7)
    best = lo
    while left <= right:
        mid = (left + right) // 2
        if universe_size_collapsed(degrees, mid) <= max_dim:
            best = mid
            left = mid + 1
        else:
            right = mid - 1
    return best


def best_kutin_for_dimension(max_dim: int, t_limit: int = 800):
    best = {
        "log_family": 0.0,
        "family_exact": 1,
        "dimension": 1,
        "params": None,
        "construction": "trivial-singleton",
    }
    for t, e2, e3 in periods_upto(t_limit):
        if t - 1 > max_dim:
            continue
        coeffs_g = validate_period(t, e2, e3)
        degrees = nonzero_degrees(coeffs_g)
        if not degrees:
            continue
        N_hi = largest_N_for_dim(degrees, max_dim, t)
        if N_hi is None:
            continue
        # Family binom(N, t-1) increases with N for N >= t-1, so the
        # dimension-feasible maximum N is optimal for this t.
        N = N_hi
        dim = universe_size_collapsed(degrees, N)
        lf = log_binom(N, t - 1)
        if lf > best["log_family"]:
            fam_exact = None
            if N <= 4000 and t <= 400:
                fam_exact = comb(N, t - 1)
            best = {
                "log_family": lf,
                "family_exact": fam_exact,
                "log10_family": lf / math.log(10),
                "dimension": dim,
                "params": {
                    "t": t,
                    "e2": e2,
                    "e3": e3,
                    "N": N,
                    "a": math.log(N) / math.log(t),
                    "deg": max((1 << e2) - 1, 3 ** e3 - 1),
                },
                "construction": "kutin-collapsed",
            }
    return best


def grolmusz_lemma_sizes(n: int):
    deg, e2, e3, period = bbr_params(n)
    coeffs = crt_poly_binom_coeffs(e2, e3)
    max_j = len(coeffs) - 1
    h = 0
    for k in range(0, max_j + 1):
        ck = 0
        for j in range(k, max_j + 1):
            if n - k >= j - k:
                ck += coeffs[j] * comb(n - k, j - k) * ((-1) ** k)
        residue = ck % 6
        pos = 6 if residue == 0 else residue
        h += pos * comb(n, k) * (n ** k)
    family = n ** n
    return {
        "or_n": n,
        "degree": deg,
        "period": period,
        "e2": e2,
        "e3": e3,
        "universe": h,
        "family": family,
        "log10_family": n * math.log10(n),
    }


def implied_c_from_logs(log_family: float, dimension: int) -> float | None:
    if log_family <= 0 or dimension <= 2:
        return None
    ld = log(dimension)
    if ld <= 1:
        return None
    lld = log(ld)
    if lld <= 0:
        return None
    return log_family * lld / (ld * ld)


def veronese_row(h: int):
    deg, e2, e3, period = bbr_params(h)
    dim = sum(comb(h, k) for k in range(0, min(deg, h) + 1))
    return {
        "h": h,
        "degree": deg,
        "period": period,
        "dimension": dim,
        "family": 1 << h,
        "log10_family": h * math.log10(2),
    }


def best_grolmusz_for_dimension(max_dim: int, lemma_rows: list[dict]):
    best = None
    for row in lemma_rows:
        if row["universe"] <= max_dim:
            if best is None or row["family"] > best["family"]:
                best = row
    return best


def main():
    OUT.mkdir(parents=True, exist_ok=True)

    constants = {
        "convention": (
            "c is measured in |F| = exp(c (log n)^2 / log log n), "
            "with exp and log any inverse pair"
        ),
        "grolmusz_2000_remark_1_1": "c roughly p_r^{-r}; mod 6 gives c ≈ 1/9",
        "kutin_reading_of_grolmusz_all_n": (
            "Kutin reports Grolmusz's all-n constant as "
            "1/(2 r p^{2r} r^{r-1}); for r=2, p=3 this is 1/648"
        ),
        "kutin_2002": "every constant c < r^{-r} = 1/4, for infinitely many n",
        "kutin_optimal_exponent_a": 1.5,
        "best_published_c_upper_target": 0.25,
        "subsequent_papers": (
            "Bhowmick-Dvir-Lovett and Efremenko use the Grolmusz family; "
            "they do not improve the construction constant"
        ),
    }

    lemma_rows = [grolmusz_lemma_sizes(n) for n in range(2, 25)]

    dims = list(range(6, 31))
    dims += [40, 50, 60, 80, 100, 150, 200, 300, 500, 750, 1000]
    dims += [2000, 5000, 10000, 20000, 50000, 100000, 200000, 500000, 1000000]

    kutin_rows = []
    grol_curve = []
    for m in dims:
        best = best_kutin_for_dimension(m)
        kutin_rows.append(
            {
                "m": m,
                "log10_family": best.get("log10_family", 0.0),
                "family_exact": best.get("family_exact"),
                "dimension_used": best["dimension"],
                "params": best["params"],
                "construction": best["construction"],
                "implied_c": implied_c_from_logs(best["log_family"], best["dimension"]),
            }
        )
        gbest = best_grolmusz_for_dimension(m, lemma_rows)
        if gbest is None:
            grol_curve.append({"m": m, "family": 1, "universe": 1, "or_n": None})
        else:
            grol_curve.append(
                {
                    "m": m,
                    "family": gbest["family"] if gbest["family"] < 10**18 else None,
                    "log10_family": gbest["log10_family"],
                    "universe": gbest["universe"],
                    "or_n": gbest["or_n"],
                    "degree": gbest["degree"],
                }
            )

    veronese_rows = [veronese_row(h) for h in range(2, 28)]

    asym = []
    for e2, e3 in [(1, 1), (2, 1), (2, 2), (3, 2), (4, 2), (4, 3), (5, 3)]:
        t = (1 << e2) * (3 ** e3)
        N = int(round(t ** 1.5))
        coeffs_g = validate_period(t, e2, e3)
        degrees = nonzero_degrees(coeffs_g)
        dim = universe_size_collapsed(degrees, N)
        lf = log_binom(N, t - 1)
        asym.append(
            {
                "t": t,
                "e2": e2,
                "e3": e3,
                "N": N,
                "dimension": dim if dim < 10**18 else None,
                "log10_dimension": (
                    math.log10(dim) if isinstance(dim, int) and dim < 10**18
                    else None
                ),
                "log10_family": lf / math.log(10),
                "implied_c": implied_c_from_logs(lf, dim) if dim < 10**18 else None,
                "deg": max((1 << e2) - 1, 3 ** e3 - 1),
            }
        )

    def clean(obj):
        if isinstance(obj, dict):
            return {k: clean(v) for k, v in obj.items()}
        if isinstance(obj, list):
            return [clean(v) for v in obj]
        if isinstance(obj, int) and obj.bit_length() > 200:
            return {"log10": math.log10(obj)}
        return obj

    payload = clean(
        {
            "constants": constants,
            "grolmusz_lemma_small": lemma_rows,
            "grolmusz_curve": grol_curve,
            "kutin_curve": kutin_rows,
            "veronese_curve": veronese_rows,
            "kutin_asymptotic_samples": asym,
        }
    )
    out_path = OUT / "baseline.json"
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"wrote {out_path}")
    print("Kutin asymptotic samples (a=3/2):")
    for row in asym:
        print(
            f"  t={row['t']} N={row['N']} log10_dim={row['log10_dimension']} "
            f"log10_fam={row['log10_family']:.3f} c={row['implied_c']}"
        )
    print("Curves:")
    for kr, gr in zip(kutin_rows, grol_curve):
        if kr["m"] in set(dims[:8]) or kr["m"] in (
            20, 50, 100, 200, 500, 1000, 10000, 100000, 1000000
        ):
            print(
                f"  m<={kr['m']}: Kutin log10M={kr['log10_family']:.3f} "
                f"dim={kr['dimension_used']} c={kr['implied_c']} params={kr['params']} | "
                f"Grolmusz log10M={gr.get('log10_family')} univ={gr.get('universe')} n={gr.get('or_n')}"
            )
    print("Veronese:")
    for row in veronese_rows:
        if row["dimension"] <= 1000000:
            print(
                f"  h={row['h']} deg={row['degree']} dim={row['dimension']} M={row['family']}"
            )


if __name__ == "__main__":
    main()
