#!/usr/bin/env python3
"""Exact Grolmusz / Barrington–Beigel–Rudich baseline for A o B = I_L.

Symmetric BBR polynomial on the h-cube: with moduli 2^{k2} and 3^{k3}
whose product exceeds h,
    f2(x) = 0 iff wt(x) ≡ 0 (mod 2^{k2}), else 1,
    f3(x) = 0 iff wt(x) ≡ 0 (mod 3^{k3}), else 2.
The affine images on any set of distinct points are
    A_ij = 1 iff wt(x_i + x_j) ≡ 0 (mod 2^{k2})   in F_2
    B_ij = 1 iff wt(x_i + x_j) ≡ 0 (mod 3^{k3})   in F_3
and satisfy A o B = I_L.  Ranks reported here are the exact matrix ranks.
"""

from __future__ import annotations

import json
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "experiments" / "wave16d"
WIT = OUT / "witnesses"
TARGETS = [16, 24, 32, 48, 64, 96, 128]


def rank_f2(rows: list[int], n: int) -> int:
    M = list(rows)
    rank = 0
    for bit in range(n):
        mask = 1 << bit
        piv = None
        for i in range(rank, len(M)):
            if M[i] & mask:
                piv = i
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pivot_row = M[rank]
        for i in range(len(M)):
            if i != rank and (M[i] & mask):
                M[i] ^= pivot_row
        rank += 1
    return rank


def rank_f3(rows: list[list[int]]) -> int:
    M = [row[:] for row in rows]
    n = len(M)
    if n == 0:
        return 0
    m = len(M[0])
    rank = 0
    for col in range(m):
        piv = None
        for i in range(rank, n):
            if M[i][col]:
                piv = i
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], -1, 3)
        if inv != 1:
            for j in range(col, m):
                M[rank][j] = (M[rank][j] * inv) % 3
        pivot = M[rank]
        for i in range(n):
            if i == rank:
                continue
            f = M[i][col]
            if f:
                for j in range(col, m):
                    M[i][j] = (M[i][j] - f * pivot[j]) % 3
        rank += 1
    return rank


def pack_A(points: list[int], mod2: int) -> list[int]:
    rows = []
    for x in points:
        row = 0
        for j, y in enumerate(points):
            if (x ^ y).bit_count() % mod2 == 0:
                row |= 1 << j
        rows.append(row)
    return rows


def build_B(points: list[int], mod3: int) -> list[list[int]]:
    return [
        [1 if (x ^ y).bit_count() % mod3 == 0 else 0 for y in points]
        for x in points
    ]


def factor_from_work(M: list[list[int]], mod: int) -> tuple[list[list[int]], list[list[int]], int]:
    """Factor M = U V^T over Z/mod. Column relations survive row operations."""
    n = len(M)
    work = [row[:] for row in M]
    r = 0
    pivots: list[int] = []
    for col in range(n):
        piv = None
        for i in range(r, n):
            if work[i][col] % mod:
                piv = i
                break
        if piv is None:
            continue
        work[r], work[piv] = work[piv], work[r]
        inv = pow(work[r][col] % mod, -1, mod)
        if inv != 1:
            for j in range(n):
                work[r][j] = (work[r][j] * inv) % mod
        for i in range(n):
            if i == r:
                continue
            f = work[i][col] % mod
            if f:
                for j in range(n):
                    work[i][j] = (work[i][j] - f * work[r][j]) % mod
        pivots.append(col)
        r += 1
    U = [[M[i][p] % mod for p in pivots] for i in range(n)]
    V = [[work[b][j] % mod for b in range(r)] for j in range(n)]
    return U, V, r


def matmul_mod(U, V, mod: int) -> list[list[int]]:
    n = len(U)
    r = len(U[0]) if n else 0
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(r):
                s += U[i][k] * V[j][k]
            out[i][j] = s % mod
    return out


def eval_points(points: list[int], mod2: int, mod3: int) -> dict | None:
    prod = mod2 * mod3
    for i, x in enumerate(points):
        for y in points[:i]:
            if (x ^ y).bit_count() % prod == 0:
                return None
    Arows = pack_A(points, mod2)
    B = build_B(points, mod3)
    r2 = rank_f2(Arows, len(points))
    r3 = rank_f3(B)
    return {"rank2": r2, "rank3": r3, "B": B, "Arows": Arows}


def monomials(h: int, deg: int) -> int:
    deg = max(0, min(deg, h))
    s = 0
    c = 1
    for k in range(deg + 1):
        s += c
        c = c * (h - k) // (k + 1)
    return s


def point_sets(h: int, L: int, rng: random.Random) -> list[tuple[str, list[int]]]:
    sets: list[tuple[str, list[int]]] = []
    if (1 << h) == L:
        sets.append(("full_cube", list(range(L))))
    if L & (L - 1) == 0 and L.bit_length() - 1 <= h:
        sets.append(("coord_subspace", list(range(L))))
    order = sorted(range(1 << h), key=lambda x: (x.bit_count(), x))
    sets.append(("low_weight", order[:L]))
    sets.append(("lex_first", list(range(L))))
    universe = 1 << h
    nrand = 12 if universe <= 256 else 6
    for s in range(nrand):
        sets.append((f"random_{s}", rng.sample(range(universe), L)))
    # Deduplicate identical lists while keeping the first tag.
    seen = set()
    out = []
    for tag, pts in sets:
        key = tuple(pts)
        if key in seen:
            continue
        seen.add(key)
        out.append((tag, pts))
    return out


def better(old: tuple[int, int] | None, new: tuple[int, int]) -> bool:
    if old is None:
        return True
    return (old[0] + old[1], max(old), old[0]) > (new[0] + new[1], max(new), new[0])


def witness_from(rec: dict, pts: list[int]) -> dict:
    A = []
    for x in pts:
        A.append([1 if (x ^ y).bit_count() % rec["mod2"] == 0 else 0 for y in pts])
    B = build_B(pts, rec["mod3"])
    U2, V2, r2 = factor_from_work(A, 2)
    U3, V3, r3 = factor_from_work(B, 3)
    if matmul_mod(U2, V2, 2) != A or matmul_mod(U3, V3, 3) != B:
        raise RuntimeError(f"factorization failed for L={rec['L']}")
    return {
        "name": f"grolmusz_L{rec['L']}_h{rec['h']}_m{rec['mod2']}x{rec['mod3']}_{rec['point_set']}",
        "source": "grolmusz_bbr",
        "L": rec["L"],
        "h": rec["h"],
        "k2": rec["k2"],
        "k3": rec["k3"],
        "mod2": rec["mod2"],
        "mod3": rec["mod3"],
        "point_set": rec["point_set"],
        "points_hex": [format(p, "x") for p in pts],
        "factor_r2": r2,
        "factor_r3": r3,
        "U2": U2,
        "V2": V2,
        "U3": U3,
        "V3": V3,
    }


def product_witness(n: int, s: int) -> dict:
    """L = n*s, rank F2 = n, rank F3 = s. A = I_n ⊗ J_s, B = J_n ⊗ I_s."""
    L = n * s
    U2 = [[0] * n for _ in range(L)]
    V2 = [[0] * n for _ in range(L)]
    U3 = [[0] * s for _ in range(L)]
    V3 = [[0] * s for _ in range(L)]
    for a in range(n):
        for i in range(s):
            idx = a * s + i
            U2[idx][a] = 1
            V2[idx][a] = 1
            U3[idx][i] = 1
            V3[idx][i] = 1
    return {
        "name": f"product_r2{n}_r3{s}",
        "source": "product_I_tensor_J",
        "L": L,
        "factor_r2": n,
        "factor_r3": s,
        "U2": U2,
        "V2": V2,
        "U3": U3,
        "V3": V3,
        "note": "A=I_n⊗J_s over F2 (rank n), B=J_n⊗I_s over F3 (rank s), L=r2*r3.",
    }


def main() -> None:
    rng = random.Random(16)
    OUT.mkdir(parents=True, exist_ok=True)
    WIT.mkdir(parents=True, exist_ok=True)
    summary: dict = {"targets": {}}
    # Fix search_target return by calling an inner that returns pts.
    for L in TARGETS:
        print(f"searching L={L}", flush=True)
        h_lo = max(1, (L - 1).bit_length())
        best = None
        best_pts: list[int] = []
        genuine = None
        genuine_pts: list[int] = []
        pareto: dict[tuple[int, int], dict] = {}
        for h in range(h_lo, min(h_lo + 3, 9)):
            if (1 << h) < L:
                continue
            sets = point_sets(h, L, rng)
            k2_hi = h.bit_length()
            k3_hi = 0
            p3 = 1
            while p3 <= h:
                p3 *= 3
                k3_hi += 1
            for k2 in range(0, k2_hi + 1):
                for k3 in range(0, k3_hi + 1):
                    mod2 = 1 << k2
                    mod3 = 3 ** k3
                    if mod2 * mod3 <= h:
                        continue
                    for tag, pts in sets:
                        got = eval_points(pts, mod2, mod3)
                        if got is None:
                            continue
                        r2, r3 = got["rank2"], got["rank3"]
                        rec = {
                            "L": L,
                            "h": h,
                            "k2": k2,
                            "k3": k3,
                            "mod2": mod2,
                            "mod3": mod3,
                            "point_set": tag,
                            "rank2": r2,
                            "rank3": r3,
                            "monomial_bound_2": min(L, monomials(h, mod2 - 1) + 1),
                            "monomial_bound_3": min(L, monomials(h, mod3 - 1) + 1),
                            "both_moduli_gt_1": bool(mod2 > 1 and mod3 > 1),
                        }
                        key = (r2, r3)
                        if key not in pareto:
                            pareto[key] = rec
                        if better(None if best is None else (best["rank2"], best["rank3"]), (r2, r3)):
                            best = rec
                            best_pts = list(pts)
                        if rec["both_moduli_gt_1"] and better(
                            None if genuine is None else (genuine["rank2"], genuine["rank3"]),
                            (r2, r3),
                        ):
                            genuine = rec
                            genuine_pts = list(pts)
        assert best is not None
        summary["targets"][str(L)] = {
            "best": best,
            "genuine_best": genuine,
            "pareto_size": len(pareto),
            "pareto_min_sum": [
                {"rank2": p["rank2"], "rank3": p["rank3"], "both": p["both_moduli_gt_1"],
                 "h": p["h"], "mod2": p["mod2"], "mod3": p["mod3"], "point_set": p["point_set"]}
                for p in sorted(pareto.values(), key=lambda p: (p["rank2"] + p["rank3"], max(p["rank2"], p["rank3"])))[:12]
            ],
        }
        wit = witness_from(best, best_pts)
        (WIT / f"grolmusz_L{L}.json").write_text(json.dumps(wit))
        print(
            f"  best r2={best['rank2']} r3={best['rank3']} h={best['h']} "
            f"mod=({best['mod2']},{best['mod3']}) set={best['point_set']}",
            flush=True,
        )
        if genuine is not None:
            w2 = witness_from(genuine, genuine_pts)
            (WIT / f"grolmusz_genuine_L{L}.json").write_text(json.dumps(w2))
            print(
                f"  genuine r2={genuine['rank2']} r3={genuine['rank3']} h={genuine['h']} "
                f"mod=({genuine['mod2']},{genuine['mod3']}) set={genuine['point_set']}",
                flush=True,
            )
    shapes = [(4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (6, 8), (8, 6), (9, 9), (10, 10)]
    for n, s in shapes:
        wit = product_witness(n, s)
        (WIT / f"product_r2{n}_r3{s}.json").write_text(json.dumps(wit))
    for L in TARGETS:
        best_n, best_s = 1, L
        for cand in range(1, L + 1):
            if L % cand == 0:
                n2, s2 = cand, L // cand
                if abs(n2 - s2) < abs(best_n - best_s):
                    best_n, best_s = n2, s2
        wit = product_witness(best_n, best_s)
        (WIT / f"product_L{L}.json").write_text(json.dumps(wit))
        print(f"product L={L} as {best_n}x{best_s}", flush=True)
    (OUT / "grolmusz_baseline.json").write_text(json.dumps(summary, indent=2))
    print("wrote", OUT / "grolmusz_baseline.json", flush=True)


if __name__ == "__main__":
    main()
