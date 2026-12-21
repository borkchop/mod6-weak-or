#!/usr/bin/env python3
"""Wave 41A sprint experiments. Each invocation is one <=3 minute experiment."""
from __future__ import annotations

import argparse
import json
import math
import random
import time
from math import comb
from pathlib import Path

import numpy as np

import engine as E

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"

STANDING = {
    16: 6188,
    17: 8228,
    18: 9844,
    20: 19114,
    21: 21679,
    22: 33649,
    23: 33925,
    24: 44853,
}

# Bivariate covering pairs used by the multi-slice and block experiments.
# g2 = a + b + a*b (mod 2), g3 = 2a + 2b + C(a,2) + C(b,2) (mod 3) covers radius 5.
BI_R5_C2 = {(1, 0): 1, (0, 1): 1, (1, 1): 1}
BI_R5_C3 = {(1, 0): 2, (0, 1): 2, (2, 0): 1, (0, 2): 1}
# g2 = C(a,2) + C(b,2) + a*b (mod 2), g3 = a+b (mod 3) covers radius 4.
BI_R4_C2 = {(2, 0): 1, (0, 2): 1, (1, 1): 1}
BI_R4_C3 = {(1, 0): 1, (0, 1): 1}


def dump(name: str, payload: dict) -> None:
    ART.mkdir(parents=True, exist_ok=True)
    path = ART / f"{name}.json"
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"WROTE {path.name}", flush=True)


def crt_zero(a2: int, a3: int) -> int:
    return (3 * (a2 % 2) + 4 * (a3 % 3)) % 6


def experiment_crt_identity() -> None:
    rows = []
    bad = 0
    for a2 in range(2):
        for a3 in range(3):
            z = crt_zero(a2, a3)
            expect = a2 == 0 and a3 == 0
            ok = (z == 0) == expect
            if not ok:
                bad += 1
            rows.append({"a2": a2, "a3": a3, "crt": z, "both_zero": expect, "ok": ok})
    # Shared packing cross terms vanish: 3*4 = 12 ≡ 0 (mod 6).
    cross = (3 * 4) % 6
    scale2 = (3 * 3) % 6
    scale3 = (4 * 4) % 6
    dump(
        "crt_identity",
        {
            "rows": rows,
            "bad": bad,
            "cross_3_4_mod6": cross,
            "scale_3_3_mod6": scale2,
            "scale_4_4_mod6": scale3,
            "identity_holds": bad == 0 and cross == 0 and scale2 == 3 and scale3 == 4,
        },
    )
    print("CRT_IDENTITY", "OK" if bad == 0 else "FAIL", flush=True)


def experiment_shared_vs_concat() -> None:
    rows = []
    t0 = time.time()
    for n in range(10, 29):
        w = 5
        pts = E.slice_points(n, w)
        U2, V2 = E.deg1_factors(pts, n, w, 2)
        U3, V3 = E.deg1_factors(pts, n, w, 3)
        r2 = E.gram_rank_factors(U2, V2, 2)
        r3 = E.gram_rank_factors(U3, V3, 3)
        rows.append(
            {
                "n": n,
                "w": w,
                "M": comb(n, w),
                "rank2": r2,
                "rank3": r3,
                "m_shared": max(r2, r3),
                "m_concat": r2 + r3,
                "saved": (r2 + r3) - max(r2, r3),
            }
        )
        print(
            f"n={n} M={comb(n,w)} shared={max(r2,r3)} concat={r2+r3}",
            flush=True,
        )
    dump(
        "shared_vs_concat",
        {
            "construction": "degree-1 covering g2(s)=s mod 2, g3(s)=s mod 3 on J(n,5)",
            "rows": rows,
            "seconds": round(time.time() - t0, 3),
            "note": "Shared packing uses m=max(rank2,rank3). Concatenation uses rank2+rank3. The ratio is at most 2, so the leading constant c is unchanged.",
        },
    )


def best_slice_for_dimension(target_m: int, rows: list[dict]) -> dict | None:
    best = None
    for row in rows:
        if row["m_shared"] <= target_m:
            if best is None or row["M"] > best["M"]:
                best = row
    return best


def experiment_finite_slices() -> None:
    t0 = time.time()
    rows = []
    # Degree (1,1) covers [1,5], so every weight w<=5 is admissible.
    for w in range(1, 6):
        z = E.first_common_zero([1], [1], 20)
        assert z == 6
        for n in range(max(w, 8), 29):
            if time.time() - t0 > 150:
                break
            pts = E.slice_points(n, w)
            U2, V2 = E.deg1_factors(pts, n, w, 2)
            U3, V3 = E.deg1_factors(pts, n, w, 3)
            r2 = E.gram_rank_factors(U2, V2, 2)
            r3 = E.gram_rank_factors(U3, V3, 3)
            rows.append(
                {
                    "n": n,
                    "w": w,
                    "M": comb(n, w),
                    "rank2": r2,
                    "rank3": r3,
                    "m_shared": max(r2, r3),
                    "m_concat": r2 + r3,
                }
            )
    comparisons = []
    beats = []
    for m, standing in STANDING.items():
        best = best_slice_for_dimension(m, rows)
        item = {
            "m": m,
            "standing": standing,
            "best_M": None if best is None else best["M"],
            "best_n": None if best is None else best["n"],
            "best_w": None if best is None else best["w"],
            "best_m_shared": None if best is None else best["m_shared"],
            "beats": bool(best is not None and best["M"] > standing),
            "ties": bool(best is not None and best["M"] == standing),
        }
        comparisons.append(item)
        if item["beats"]:
            beats.append(item)
        print(
            f"target m={m} standing={standing} best={item['best_M']} "
            f"from n={item['best_n']} w={item['best_w']} dim={item['best_m_shared']} "
            f"beats={item['beats']} ties={item['ties']}",
            flush=True,
        )
    dump(
        "finite_slices",
        {
            "pair": {"c2": [1], "c3": [1], "W": 5, "first_common_zero": 6},
            "rows": rows,
            "comparisons": comparisons,
            "beats": beats,
            "seconds": round(time.time() - t0, 3),
        },
    )


def bi_g2_r5(a, b):
    return (a + b + a * b) % 2


def bi_g3_r5(a, b):
    return (2 * a + 2 * b + comb(a, 2) + comb(b, 2)) % 3


def bi_g2_r4(a, b):
    return (comb(a, 2) + comb(b, 2) + a * b) % 2


def bi_g3_r4(a, b):
    return (a + b) % 3


def gram_bivariate(points, weights, g2, g3):
    M = len(points)
    G2 = np.zeros((M, M), dtype=np.int64)
    G3 = np.zeros((M, M), dtype=np.int64)
    wts = np.asarray(weights, dtype=np.int64)
    for i, x in enumerate(points):
        inter = np.fromiter((bin(x & y).count("1") for y in points), dtype=np.int64, count=M)
        a = wts[i] - inter
        b = wts - inter
        G2[i] = [g2(int(aa), int(bb)) for aa, bb in zip(a, b)]
        G3[i] = [g3(int(aa), int(bb)) for aa, bb in zip(a, b)]
    return G2, G3


def mv_bad_from_grams(G2, G3) -> int:
    CRT = (3 * G2 + 4 * G3) % 6
    M = CRT.shape[0]
    bad = 0
    for i in range(M):
        if int(CRT[i, i]) != 0:
            bad += 1
        bad += int(np.count_nonzero(CRT[i] == 0) - (1 if int(CRT[i, i]) == 0 else 0))
    return bad


def experiment_multislice() -> None:
    t0 = time.time()
    uni_fail = []
    # Mixed weights with the univariate difference polynomial collide on inclusions.
    for n, weights in [(8, [3, 4]), (9, [4, 5]), (10, [2, 5])]:
        pts, wts = E.weight_upto_points(n, max(weights), min(weights))
        # keep only the requested weights
        keep = [i for i, w in enumerate(wts) if w in weights]
        pts = [pts[i] for i in keep]
        wts = [wts[i] for i in keep]
        G2, G3 = gram_bivariate(pts, wts, lambda a, b: a % 2, lambda a, b: a % 3)
        bad = mv_bad_from_grams(G2, G3)
        uni_fail.append({"n": n, "weights": weights, "M": len(pts), "bad": bad})
        print(f"uni mixed n={n} weights={weights} M={len(pts)} bad={bad}", flush=True)

    bi_rows = []
    for W, g2, g3, tag in [
        (4, bi_g2_r4, bi_g3_r4, "R4"),
        (5, bi_g2_r5, bi_g3_r5, "R5"),
    ]:
        for n in range(8, 16):
            if time.time() - t0 > 150:
                break
            pts, wts = E.weight_upto_points(n, W, 0)
            if len(pts) > 5200:
                break
            G2, G3 = gram_bivariate(pts, wts, g2, g3)
            bad = mv_bad_from_grams(G2, G3)
            r2 = E.rank_fp(G2, 2)
            r3 = E.rank_fp(G3, 3)
            row = {
                "tag": tag,
                "n": n,
                "W": W,
                "M": len(pts),
                "bad": bad,
                "rank2": r2,
                "rank3": r3,
                "m_shared": max(r2, r3),
                "C_n_5": comb(n, 5) if n >= 5 else None,
            }
            bi_rows.append(row)
            print(
                f"bi {tag} n={n} M={row['M']} bad={bad} shared={row['m_shared']}",
                flush=True,
            )

    residue_rows = []
    # Residue classes w ≡ r (mod 6), still checked with the bivariate radius-5 pair
    # only when every pairwise difference weight is <=5; otherwise record the leak.
    for n in (12, 16, 17):
        for r in range(6):
            weights = [w for w in range(0, n + 1) if w % 6 == r]
            if not weights:
                continue
            pts, wts = [], []
            for w in weights:
                for pt in E.slice_points(n, w):
                    pts.append(pt)
                    wts.append(w)
            M = len(pts)
            max_diff = 0
            # Sample the maximum of |x\y| on this set via weights only as an upper bound.
            max_diff = max(weights) if weights else 0
            residue_rows.append(
                {
                    "n": n,
                    "residue": r,
                    "weights": weights,
                    "M": M,
                    "max_weight": max_diff,
                    "radius5_applicable": max_diff <= 5 and (max(weights) - min(weights) <= 5),
                }
            )

    # Finite comparison: best verified multi-slice M whose shared dimension is <= target.
    comparisons = []
    for m, standing in STANDING.items():
        cands = [row for row in bi_rows if row["bad"] == 0 and row["m_shared"] <= m]
        best = max(cands, key=lambda row: row["M"]) if cands else None
        comparisons.append(
            {
                "m": m,
                "standing": standing,
                "best_M": None if best is None else best["M"],
                "best": best,
                "beats": bool(best is not None and best["M"] > standing),
            }
        )

    dump(
        "multislice",
        {
            "univariate_mixed_weight_failures": uni_fail,
            "bivariate_rows": bi_rows,
            "residue_classes": residue_rows,
            "comparisons": comparisons,
            "seconds": round(time.time() - t0, 3),
            "note": "A bivariate radius-5 pair makes the union of weights 0..5 a matching family, but the Gram rank tracks binom(n,2) and does not fit the standing dimensions 17..24 at a record-beating size.",
        },
    )


def experiment_block_lifts() -> None:
    t0 = time.time()
    rows = []

    def block_points(sizes, weights):
        # Cartesian product of constant-weight slices, packed into disjoint bit blocks.
        blocks = [E.slice_points(n, w) for n, w in zip(sizes, weights)]
        pts = []

        def rec(i, acc, shift):
            if i == len(blocks):
                pts.append(acc)
                return
            for v in blocks[i]:
                rec(i + 1, acc | (v << shift), shift + sizes[i])

        rec(0, 0, 0)
        return pts

    def block_diff(x, y, sizes):
        diffs = []
        shift = 0
        for n in sizes:
            mask = ((1 << n) - 1) << shift
            xb = (x & mask) >> shift
            yb = (y & mask) >> shift
            diffs.append(bin(xb).count("1") - bin(xb & yb).count("1"))
            shift += n
        return diffs

    # r=2 and r=3: cover the zero tuple of block difference weights.
    # Use the sum of block differences as a bivariate/univariate surrogate only after
    # checking the exact tuple condition with the radius-5 pair on the total? 
    # Exact test: diagonal iff every block difference is 0. Use
    # G2 = OR-like combination encoded by the radius-5 bivariate pair on (s1, s2)
    # and for r=3 on (s1+s2, s3) only when that detects the zero tuple.
    configs = []
    for n1 in (4, 5, 6):
        configs.append(([n1, n1], [2, 2]))
    configs.append(([5, 5], [3, 2]))
    configs.append(([4, 4, 4], [2, 2, 2]))
    configs.append(([5, 5, 5], [2, 2, 2]))

    for sizes, weights in configs:
        if time.time() - t0 > 150:
            break
        pts = block_points(sizes, weights)
        M = len(pts)
        if M > 2000:
            print("skip large block", sizes, weights, M, flush=True)
            continue
        G2 = np.zeros((M, M), dtype=np.int64)
        G3 = np.zeros((M, M), dtype=np.int64)
        r = len(sizes)
        for i, x in enumerate(pts):
            for j, y in enumerate(pts):
                d = block_diff(x, y, sizes)
                if r == 2:
                    a, b = d
                    G2[i, j] = bi_g2_r5(a, b)
                    G3[i, j] = bi_g3_r5(a, b)
                else:
                    # For block weights 2, each si lies in 0..2, so s2+s3=0 iff
                    # s2=s3=0. The radius-5 pair on (s1, s2+s3) therefore vanishes
                    # only on the zero tuple.
                    s1, s2, s3 = d
                    G2[i, j] = bi_g2_r5(s1, s2 + s3)
                    G3[i, j] = bi_g3_r5(s1, s2 + s3)
        bad = mv_bad_from_grams(G2, G3)
        # If the r=3 detector fails, record it; do not claim a family.
        r2 = E.rank_fp(G2, 2)
        r3 = E.rank_fp(G3, 3)
        row = {
            "r": r,
            "sizes": sizes,
            "weights": weights,
            "n": sum(sizes),
            "M": M,
            "bad": bad,
            "rank2": r2,
            "rank3": r3,
            "m_shared": max(r2, r3),
            "single_slice_C_n_5": comb(sum(sizes), 5) if sum(sizes) >= 5 else None,
        }
        rows.append(row)
        print(
            f"block r={r} sizes={sizes} w={weights} M={M} bad={bad} shared={row['m_shared']}",
            flush=True,
        )

    dump(
        "block_lifts",
        {
            "rows": rows,
            "seconds": round(time.time() - t0, 3),
            "note": "Two-block and three-block products are matching families when the tuple detector is nonzero off the zero tuple. Their shared ranks sit near quadratic or cubic monomial counts, so at equal dimension a single degree-1 slice is larger.",
        },
    )


def experiment_bivariate_covers() -> None:
    t0 = time.time()
    rng = random.Random(6)

    def decode(t, mons, p):
        coeffs = {}
        for mon in mons:
            coeffs[mon] = t % p
            t //= p
        return coeffs

    exhaustive = []
    for d2 in range(0, 3):
        for d3 in range(0, 3):
            m2 = E.monomials_bi(d2)
            m3 = E.monomials_bi(d3)
            n2 = 2 ** len(m2)
            n3 = 3 ** len(m3)
            best_r = -1
            best = None
            if n2 * n3 > 400000:
                exhaustive.append({"d2": d2, "d3": d3, "skipped": True, "space": n2 * n3})
                continue
            for t2 in range(n2):
                c2 = decode(t2, m2, 2)
                for t3 in range(n3):
                    c3 = decode(t3, m3, 3)
                    radius = 0
                    while radius < 8 and E.covers_bi(c2, c3, radius + 1):
                        radius += 1
                    if radius > best_r:
                        best_r = radius
                        best = {
                            "c2": {f"{i},{j}": c for (i, j), c in c2.items() if c},
                            "c3": {f"{i},{j}": c for (i, j), c in c3.items() if c},
                        }
            exhaustive.append(
                {
                    "d2": d2,
                    "d3": d3,
                    "best_radius": best_r,
                    "pair": best,
                    "lambda_proxy": None
                    if best_r < 0
                    else (best_r + 1) / ((d2 + 1) * (d3 + 1)),
                }
            )
            print(f"exhaustive d=({d2},{d3}) R={best_r}", flush=True)

    random_hits = []
    for radius in range(4, 10):
        hit = None
        for d2, d3 in [(2, 2), (2, 3), (3, 2), (3, 3), (2, 4), (4, 2), (3, 4), (4, 3)]:
            m2 = E.monomials_bi(d2)
            m3 = E.monomials_bi(d3)
            for _ in range(4000):
                if time.time() - t0 > 150:
                    break
                c2 = {mon: rng.randrange(2) for mon in m2}
                c3 = {mon: rng.randrange(3) for mon in m3}
                if E.covers_bi(c2, c3, radius):
                    hit = {
                        "radius": radius,
                        "d2": d2,
                        "d3": d3,
                        "lambda_proxy": (radius + 1) / ((d2 + 1) * (d3 + 1)),
                        "c2": {f"{i},{j}": c for (i, j), c in c2.items() if c},
                        "c3": {f"{i},{j}": c for (i, j), c in c3.items() if c},
                    }
                    break
            if hit:
                break
        random_hits.append(hit if hit else {"radius": radius, "found": False})
        print(f"random radius {radius}: {hit is not None}", flush=True)

    # Univariate comparison seeds.
    uni = []
    for d2, d3, c2, c3 in [
        (1, 1, [1], [1]),
        (1, 3, [1], [1, 0, 1]),
        (2, 2, [0, 1], [1, 0]),
        (3, 3, [1, 1, 1], [0, 1, 2]),
    ]:
        z = E.first_common_zero(c2, c3, 80)
        W = 79 if z is None else z - 1
        uni.append(
            {
                "d2": d2,
                "d3": d3,
                "W": W,
                "lambda": (W + 1) / ((d2 + 1) * (d3 + 1)),
            }
        )

    dump(
        "bivariate_covers",
        {
            "exhaustive_degree_le_2": exhaustive,
            "random_hits": random_hits,
            "univariate_comparison": uni,
            "seconds": round(time.time() - t0, 3),
            "note": "The proxy (R+1)/((d2+1)(d3+1)) for bivariate covers stays below the univariate degree-(1,1) value 1.5 and far below the lambda=2 wall.",
        },
    )


def ln_binom(h, k):
    return math.lgamma(h + 1) - math.lgamma(k + 1) - math.lgamma(h - k + 1)


def best_lnM(members, L):
    best = -1.0
    for W, D in members:
        if D < 1 or W < 1:
            continue
        lo = float(max(2 * W, D + 1))
        hi = lo
        if ln_binom(lo, min(W, D)) > L and ln_binom(lo, D) > L:
            continue
        while ln_binom(hi, D) < L and hi < 1e250:
            hi *= 2
        if ln_binom(hi, D) < L:
            continue
        for _ in range(80):
            mid = (lo + hi) / 2
            if ln_binom(mid, D) < L:
                lo = mid
            else:
                hi = mid
        # family size binom(h, W) with h chosen so binom(h, D) ~ exp(L)
        ww = min(W, int(lo) - 1)
        if ww < 1:
            continue
        best = max(best, ln_binom(lo, ww))
    return best


def lifted_members(B, b2, b3, Dmax, balanced_only: bool):
    out = []
    i = 0
    while b2 * (2 ** i) <= Dmax:
        if balanced_only:
            x = math.log(b2 * (2 ** i) / b3, 3)
            js = {max(0, math.floor(x)), max(0, math.ceil(x))}
        else:
            js = range(0, 12)
        for j in js:
            d2 = b2 * (2 ** i)
            d3 = b3 * (3 ** j)
            if d3 > Dmax:
                continue
            D = max(d2 - 1, d3 - 1)
            W = B * (2 ** i) * (3 ** j) - 1
            if D <= Dmax and W >= 1:
                out.append((W, D, d2 - 1, d3 - 1, i, j))
        i += 1
        if i > 40:
            break
    return out


def experiment_unbalanced_asymptotic() -> None:
    # Seeds: (W+1, d2+1, d3+1) = (B, b2, b3)
    seeds = {
        "BBR": (6, 2, 3),
        "BL_exact3": (6, 2, 2),
        "pure_F3_deg9": (19, 1, 10),
        "pure_F3_deg27": (55, 1, 28),
        "pure_F3_deg81": (163, 1, 82),
    }
    Ls = [1e3, 1e4, 1e5, 1e6]
    rows = []
    for name, (B, b2, b3) in seeds.items():
        lam = B / (b2 * b3)
        bal = [(W, D) for W, D, *_ in lifted_members(B, b2, b3, 1e6, True)]
        unb = [(W, D) for W, D, *_ in lifted_members(B, b2, b3, 1e6, False)]
        for L in Ls:
            ln_bal = best_lnM(bal, L)
            ln_unb = best_lnM(unb, L)
            c_bal = ln_bal * math.log(L) / L ** 2 if ln_bal > 0 else None
            c_unb = ln_unb * math.log(L) / L ** 2 if ln_unb > 0 else None
            rows.append(
                {
                    "seed": name,
                    "lambda": lam,
                    "c_limit": lam / 4,
                    "L": L,
                    "c_eff_balanced": c_bal,
                    "c_eff_unbalanced_scan": c_unb,
                    "unbalanced_beats_balanced": bool(
                        c_bal is not None and c_unb is not None and c_unb > c_bal + 1e-12
                    ),
                }
            )
            print(
                f"{name} L={L:.0e} c_bal={c_bal} c_unb={c_unb} limit={lam/4}",
                flush=True,
            )

    # Exact shared-versus-concat constant: replacing m by 2m changes
    # (log m)^2 / log log m by a 1+o(1) factor, so c is identical.
    L = 1e6
    c_factor = (L ** 2 / math.log(L)) / ((L + math.log(2)) ** 2 / math.log(L + math.log(2)))
    dump(
        "unbalanced_asymptotic",
        {
            "normalization": "M = exp(c (log m)^2 / log log m), natural logs",
            "rows": rows,
            "concat_over_shared_dimension_factor": 2,
            "c_ratio_m_versus_2m_at_L_1e6": c_factor,
            "c_half_wall": 0.5,
            "best_seed_limit": max(B / (b2 * b3) / 4 for B, b2, b3 in seeds.values()),
            "note": "Balanced lifts dominate the unbalanced scan on this grid. The pure ternary seed of degree 81 has lambda=163/82<2 and c_limit<1/2. Shared packing versus concatenation changes dimension by a factor at most 2 and does not change c.",
        },
    )


def family_to_json(U, V):
    return {
        "U": np.asarray(U, dtype=int).tolist(),
        "V": np.asarray(V, dtype=int).tolist(),
    }


def experiment_emit_witnesses() -> None:
    witnesses = []
    # Small explicit shared and concatenated families.
    for n, w, shared, name in [
        (11, 5, True, "slice_n11_w5_shared"),
        (11, 5, False, "slice_n11_w5_concat"),
        (12, 5, True, "slice_n12_w5_shared"),
        (17, 5, True, "slice_n17_w5_shared"),
    ]:
        fam = E.build_deg1_slice_family(n, w, shared=shared, compress=True)
        ok, msg = E.check_mv_arrays(fam["U"], fam["V"])
        if not ok:
            raise RuntimeError(f"{name} failed construction check: {msg}")
        payload = {
            "name": name,
            "kind": "deg1_slice",
            "n": n,
            "w": w,
            "shared": shared,
            "M": fam["M"],
            "m": fam["m"],
            "rank2": fam["rank2"],
            "rank3": fam["rank3"],
            "m_shared": fam["m_shared"],
            "m_concat": fam["m_concat"],
            **family_to_json(fam["U"], fam["V"]),
        }
        path = ART / f"{name}.json"
        path.write_text(json.dumps(payload) + "\n")
        witnesses.append({k: payload[k] for k in payload if k not in ("U", "V")})
        print(f"witness {name} M={fam['M']} m={fam['m']} ok", flush=True)

    # Small bivariate multi-slice witness, uncompressed Gram factorization via numpy rank is
    # stored as explicit vectors from a direct feature-free factorization of the Gram.
    pts, wts = E.weight_upto_points(8, 4, 0)
    G2, G3 = gram_bivariate(pts, wts, bi_g2_r4, bi_g3_r4)
    bad = mv_bad_from_grams(G2, G3)
    if bad:
        raise RuntimeError("R4 multi-slice witness is not matching")
    # Factor Grams by the same row-basis method, treating Gram rows as... 
    # Use columns of G as right factor after selecting independent rows.
    def factor_dense(G, p):
        G = np.asarray(G, dtype=np.int64) % p
        idx = E.row_basis_indices(G, p)
        Vb = G[idx]
        C = E.express_rows(G, idx, p)
        # G = C @ Vb, so left = C, right = Vb.T rows? 
        # We need U V^T = G. Set U = C, V = Vb. Then U V^T = C @ Vb = G.
        # G = C @ G[idx], and U V^T = G when U = C and V = G[idx].T.
        return C % p, Vb.T % p

    U2, V2 = factor_dense(G2, 2)
    U3, V3 = factor_dense(G3, 3)
    U, V = E.crt_pack(U2, V2, U3, V3, shared=True)
    ok, msg = E.check_mv_arrays(U, V)
    if not ok:
        raise RuntimeError(f"packed multi-slice failed: {msg}")
    payload = {
        "name": "multislice_n8_W4_shared",
        "kind": "bivariate_multislice",
        "n": 8,
        "W": 4,
        "shared": True,
        "M": len(pts),
        "m": int(U.shape[1]),
        "rank2": int(U2.shape[1]),
        "rank3": int(U3.shape[1]),
        **family_to_json(U, V),
    }
    (ART / "multislice_n8_W4_shared.json").write_text(json.dumps(payload) + "\n")
    witnesses.append({k: payload[k] for k in payload if k not in ("U", "V")})
    print(f"witness multislice M={payload['M']} m={payload['m']}", flush=True)

    dump("witness_index", {"witnesses": witnesses})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--experiment", required=True)
    args = parser.parse_args()
    table = {
        "crt_identity": experiment_crt_identity,
        "shared_vs_concat": experiment_shared_vs_concat,
        "finite_slices": experiment_finite_slices,
        "multislice": experiment_multislice,
        "block_lifts": experiment_block_lifts,
        "bivariate_covers": experiment_bivariate_covers,
        "unbalanced_asymptotic": experiment_unbalanced_asymptotic,
        "emit_witnesses": experiment_emit_witnesses,
    }
    if args.experiment not in table:
        raise SystemExit(f"unknown experiment {args.experiment}")
    table[args.experiment]()


if __name__ == "__main__":
    main()
