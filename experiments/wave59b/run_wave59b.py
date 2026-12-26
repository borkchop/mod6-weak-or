#!/usr/bin/env python3
"""Wave 59B runner: AG-curve / Riemann-Roch Z/6Z matching-vector search."""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

from curves import (  # noqa: E402
    INF,
    grassmannian_2_points,
    gs_level3_points,
    hermitian_basis,
    hermitian_points,
    hermitian_variety_points,
    klein_affine_xy,
    klein_points,
    norm_trace_basis,
    norm_trace_points,
    riemann_roch_dim,
    suzuki_monomials,
    suzuki_points,
)
from gf import GF  # noqa: E402
from linalg import (  # noqa: E402
    check_mv,
    crt_pack,
    expand_fp,
    factor_rank,
    rank_mod,
)

DATA = ROOT / "data" / "wave59b"
DATA.mkdir(parents=True, exist_ok=True)

STANDING = {4: 50, 5: 66, 6: 126, 7: 196, 8: 270, 9: 390, 10: 605, 11: 960, 12: 1213, 13: 2158, 16: 6188}
MAIN_CURVE = {4: 50, 5: 66, 6: 124, 7: 196, 8: 266, 9: 387, 10: 605, 11: 957, 12: 1211, 13: 2158, 16: 6188}


def standing_at(n: int):
    if n < 4:
        return None
    keys = sorted(STANDING)
    prev = keys[0]
    for k in keys:
        if k <= n:
            prev = k
        else:
            break
    return STANDING[prev]


def eval_monomials_affine(F, points, monomials):
    affine = [p for p in points if p != INF]
    rows = []
    for x, y in affine:
        rows.append([F.mul_(F.pow_(x, i), F.pow_(y, j)) for (i, j) in monomials])
    return affine, np.array(rows, dtype=np.int64)


def trace_matrix(F, E):
    E = np.array(E, dtype=np.int64)
    T = np.zeros_like(E)
    for i in range(E.shape[0]):
        for j in range(E.shape[1]):
            T[i, j] = F.trace_to_prime(int(E[i, j]))
    return T


def expand_matrix(F, E):
    return np.array([expand_fp(row, F) for row in E], dtype=np.int64)


def hermitian_eval_bundle(F, q, m):
    pts = hermitian_points(F, q)
    basis = hermitian_basis(q, m)
    affine, E = eval_monomials_affine(F, pts, basis)
    return affine, E, basis


def suzuki_eval_bundle(F, r):
    pts = suzuki_points(F)
    mons = suzuki_monomials(r)
    affine, E = eval_monomials_affine(F, pts, mons)
    return affine, E, mons


def klein_eval_bundle(F, deg):
    pts = klein_points(F)
    mons = [(i, j) for i in range(deg + 1) for j in range(deg + 1 - i)]
    affine, rows = [], []
    for pt in pts:
        xy = klein_affine_xy(F, pt)
        if xy is None:
            continue
        x, y = xy
        affine.append(xy)
        rows.append([F.mul_(F.pow_(x, i), F.pow_(y, j)) for (i, j) in mons])
    return affine, np.array(rows, dtype=np.int64), mons


def norm_trace_eval_bundle(F, q, r, m):
    pts = norm_trace_points(F, q, r)
    basis = norm_trace_basis(q, r, m)
    affine, E = eval_monomials_affine(F, pts, basis)
    return affine, E, basis


def gs3_eval_bundle(F, q, max_deg=1):
    pts = gs_level3_points(F, q)
    mons = [(a, b, c) for a in range(max_deg + 1) for b in range(max_deg + 1 - a) for c in range(max_deg + 1 - a - b)]
    rows = []
    for x1, z2, z3 in pts:
        rows.append([F.mul_(F.mul_(F.pow_(x1, a), F.pow_(z2, b)), F.pow_(z3, c)) for a, b, c in mons])
    return pts, np.array(rows, dtype=np.int64) if rows else np.zeros((0, len(mons)), dtype=np.int64), mons


def variety_eval_bundle(F, points):
    if not points:
        return points, np.zeros((0, 0), dtype=np.int64)
    E = np.array(points, dtype=np.int64)
    return points, E


def subset_sum_evals(E, w, p):
    E = np.array(E, dtype=np.int64) % p
    N = E.shape[0]
    from itertools import combinations
    subsets = list(combinations(range(N), w))
    S = np.zeros((len(subsets), E.shape[1]), dtype=np.int64)
    for t, comb in enumerate(subsets):
        S[t] = np.sum(E[list(comb)], axis=0) % p
    return S


def greedy_clique_from_adj(adj):
    m = adj.shape[0]
    deg = adj.sum(axis=1)
    order = np.argsort(-deg)
    clique = []
    for v in order:
        if all(adj[v, u] for u in clique):
            clique.append(int(v))
    # one improvement pass: drop-and-add
    changed = True
    while changed:
        changed = False
        in_c = set(clique)
        for v in range(m):
            if v in in_c:
                continue
            blockers = [u for u in clique if not adj[v, u]]
            if len(blockers) == 0:
                clique.append(v)
                in_c.add(v)
                changed = True
            elif len(blockers) == 1 and len(clique) >= 1:
                # try swap only if it enables a later add; skip for speed
                pass
    return clique


def family_from_vectors(U2, V2, U3, V3):
    U2 = np.array(U2, dtype=np.int64) % 2
    V2 = np.array(V2, dtype=np.int64) % 2
    U3 = np.array(U3, dtype=np.int64) % 3
    V3 = np.array(V3, dtype=np.int64) % 3
    if U2.shape[0] < 2:
        return None
    A2 = (U2 @ V2.T) % 2
    A3 = (U3 @ V3.T) % 3
    # Compress to the exact prime-field ranks before CRT packing.
    U2, V2 = factor_rank(A2, 2)
    U3, V3 = factor_rank(A3, 3)
    U, V = crt_pack(U2, V2, U3, V3)
    ok, _ = check_mv(U, V)
    if not ok:
        return None
    r2, r3 = rank_mod(A2, 2), rank_mod(A3, 3)
    return {
        "u": U.tolist(),
        "v": V.tolist(),
        "M": int(U.shape[0]),
        "n_packed": int(U.shape[1]),
        "rank2": int(r2),
        "rank3": int(r3),
        "n": int(max(r2, r3, 1)),
    }


def search_symmetric_pools(E2, E3, trials=30, seed=59, cap=70):
    E2 = np.array(E2, dtype=np.int64) % 2
    E3 = np.array(E3, dtype=np.int64) % 3
    if E2.shape[0] == 0 or E3.shape[0] == 0:
        return None
    G2 = (E2 @ E2.T) % 2
    G3 = (E3 @ E3.T) % 3
    iso2 = np.flatnonzero(np.diag(G2) == 0)
    iso3 = np.flatnonzero(np.diag(G3) == 0)
    if len(iso2) < 2 or len(iso3) < 2:
        return None
    rng = np.random.default_rng(seed)
    best = None
    m = min(len(iso2), len(iso3), cap)
    for t in range(trials):
        a = rng.choice(iso2, size=m, replace=False)
        b = rng.choice(iso3, size=m, replace=False)
        U2, U3 = E2[a], E3[b]
        GG2 = (U2 @ U2.T) % 2
        GG3 = (U3 @ U3.T) % 3
        adj = ~((GG2 == 0) & (GG3 == 0))
        np.fill_diagonal(adj, False)
        clique = greedy_clique_from_adj(adj)
        if len(clique) < 2:
            continue
        fam = family_from_vectors(U2[clique], U2[clique], U3[clique], U3[clique])
        if fam is None:
            continue
        if best is None or fam["M"] > best["M"] or (fam["M"] == best["M"] and fam["n"] < best["n"]):
            best = fam
    return best


def search_bipartite_pools(E2, E3, trials=20, seed=7, cap=40):
    E2 = np.array(E2, dtype=np.int64) % 2
    E3 = np.array(E3, dtype=np.int64) % 3
    if min(E2.shape[0], E3.shape[0]) < 2:
        return None
    rng = np.random.default_rng(seed)
    best = None
    m = min(E2.shape[0], E3.shape[0], cap)
    n2, n3 = E2.shape[1], E3.shape[1]
    for t in range(trials):
        U2 = E2[rng.choice(E2.shape[0], size=m, replace=False)].copy()
        U3 = E3[rng.choice(E3.shape[0], size=m, replace=False)].copy()
        V2, V3 = U2.copy(), U3.copy()
        good = []
        for i in range(m):
            ip2 = int(U2[i] @ V2[i]) % 2
            if ip2 != 0:
                ks = np.flatnonzero(U2[i] == 1)
                if len(ks) == 0:
                    continue
                V2[i, ks[0]] ^= 1
            ip3 = int(U3[i] @ V3[i]) % 3
            if ip3 != 0:
                ks = np.flatnonzero(U3[i] % 3 != 0)
                if len(ks) == 0:
                    continue
                k = int(ks[0])
                V3[i, k] = (V3[i, k] - ip3 * pow(int(U3[i, k]), -1, 3)) % 3
            if int(U2[i] @ V2[i]) % 2 == 0 and int(U3[i] @ V3[i]) % 3 == 0:
                good.append(i)
        if len(good) < 2:
            continue
        U2g, V2g, U3g, V3g = U2[good], V2[good], U3[good], V3[good]
        A2 = (U2g @ V2g.T) % 2
        A3 = (U3g @ V3g.T) % 3
        adj = ~((A2 == 0) & (A3 == 0))
        # bipartite matching needs both directions
        adj = adj & adj.T
        np.fill_diagonal(adj, False)
        clique = greedy_clique_from_adj(adj)
        if len(clique) < 2:
            continue
        fam = family_from_vectors(U2g[clique], V2g[clique], U3g[clique], V3g[clique])
        if fam is None:
            continue
        if best is None or fam["M"] > best["M"]:
            best = fam
    return best


def model_f_matrix(F, E, p):
    """For each affine point, a non-zero function vanishing there; return traced square matrix."""
    E = np.array(E, dtype=np.int64)
    N, K = E.shape
    A = np.zeros((N, N), dtype=np.int64)
    for i in range(N):
        row = [int(E[i, j]) for j in range(K)]
        piv = next((j for j in range(K) if row[j] != 0), None)
        best_vals = None
        best_zeros = N + 1
        for free in range(K):
            if piv is not None and free == piv:
                continue
            c = [0] * K
            c[free] = 1
            if piv is not None:
                c[piv] = F.mul_(F.neg[row[free]], F.inv[row[piv]])
            vals = []
            for t in range(N):
                acc = 0
                for j in range(K):
                    acc = F.add_(acc, F.mul_(c[j], int(E[t, j])))
                vals.append(acc)
            if all(v == 0 for v in vals):
                continue
            z = sum(1 for v in vals if F.trace_to_prime(v) % p == 0)
            if z < best_zeros:
                best_zeros = z
                best_vals = vals
        if best_vals is None:
            best_vals = [0] * N
        for j, v in enumerate(best_vals):
            A[i, j] = F.trace_to_prime(v) % p
    return A


def search_model_f(A2, A3, trials=25, seed=3):
    A2 = np.array(A2, dtype=np.int64) % 2
    A3 = np.array(A3, dtype=np.int64) % 3
    M = min(A2.shape[0], A3.shape[0])
    A2, A3 = A2[:M, :M], A3[:M, :M]
    rng = np.random.default_rng(seed)
    best = None
    for t in range(trials):
        perm = np.arange(M) if t == 0 else rng.permutation(M)
        B3 = A3[np.ix_(perm, perm)]
        cand = [i for i in range(M) if A2[i, i] == 0 and B3[i, i] == 0]
        if len(cand) < 2:
            continue
        sub2 = A2[np.ix_(cand, cand)]
        sub3 = B3[np.ix_(cand, cand)]
        adj = ~((sub2 == 0) & (sub3 == 0))
        adj = adj & adj.T
        np.fill_diagonal(adj, False)
        clique = greedy_clique_from_adj(adj)
        if len(clique) < 2:
            continue
        idx = [cand[c] for c in clique]
        S2 = A2[np.ix_(idx, idx)]
        S3 = B3[np.ix_(idx, idx)]
        try:
            U2, V2 = factor_rank(S2, 2)
            U3, V3 = factor_rank(S3, 3)
        except Exception:
            continue
        fam = family_from_vectors(U2, V2, U3, V3)
        if fam is None:
            continue
        if best is None or fam["M"] > best["M"]:
            best = fam
    return best


def catalog(fields):
    rows = []
    specs = [
        ("Hermitian_F4", fields[4], 1, hermitian_points(fields[4], 2), "y^2+y=x^3"),
        ("Hermitian_F16", fields[16], 6, hermitian_points(fields[16], 4), "y^4+y=x^5"),
        ("Hermitian_F9", fields[9], 3, hermitian_points(fields[9], 3), "y^3+y=x^4"),
        ("Suzuki_F8", fields[8], 14, suzuki_points(fields[8]), "y^8+y=x^2(x^8+x)"),
        ("Klein_F8", fields[8], 3, klein_points(fields[8]), "X^3Y+Y^3Z+Z^3X=0"),
        ("NormTrace_F9", fields[9], 3, norm_trace_points(fields[9], 3, 2), "y^3+y=x^4"),
        ("NormTrace_F27", fields[27], 48, norm_trace_points(fields[27], 3, 3), "y^9+y^3+y=x^13"),
        ("GS3_affine_F4", fields[4], None, gs_level3_points(fields[4], 2), "GS level 3 affine"),
        ("GS3_affine_F9", fields[9], None, gs_level3_points(fields[9], 3), "GS level 3 affine"),
        ("GS3_affine_F16", fields[16], None, gs_level3_points(fields[16], 4), "GS level 3 affine"),
        ("HermitianSurface_F4", fields[4], None, hermitian_variety_points(fields[4], 2, 4), "sum x_i^3=0 in P3"),
        ("HermitianSurface_F9", fields[9], None, hermitian_variety_points(fields[9], 3, 4), "sum x_i^4=0 in P3"),
        ("Gr24_F2", fields[2], None, grassmannian_2_points(fields[2], 4), "Gr(2,4)"),
        ("Gr24_F3", fields[3], None, grassmannian_2_points(fields[3], 4), "Gr(2,4)"),
        ("Gr25_F2", fields[2], None, grassmannian_2_points(fields[2], 5), "Gr(2,5)"),
    ]
    for name, F, g, pts, eq in specs:
        rec = {"name": name, "q": F.q, "genus": g, "N": len(pts), "equation": eq}
        rows.append(rec)
        print(f"CURVE {name}: N={len(pts)} g={g} q={F.q}")
    return rows


def rr_tables():
    rows = []
    for q, g, N, name in (
        (2, 1, 9, "Hermitian_F4"),
        (4, 6, 65, "Hermitian_F16"),
        (3, 3, 28, "Hermitian_F9"),
        (8, 14, 65, "Suzuki_F8"),
        (8, 3, 24, "Klein_F8"),
        (27, 48, 244, "NormTrace_F27"),
    ):
        for m in range(0, min(N - 1, 2 * g + 8) + 1):
            ell_rr = (m - g + 1) if m >= 2 * g - 1 else None
            basis = None
            if name.startswith("Hermitian"):
                basis = len(hermitian_basis(q if name != "Hermitian_F4" else 2, m))
                if name == "Hermitian_F16":
                    basis = len(hermitian_basis(4, m))
                if name == "Hermitian_F9":
                    basis = len(hermitian_basis(3, m))
            rows.append({
                "curve": name, "m": m, "g": g, "N": N,
                "ell_rr_exact_if_nonspecial": ell_rr,
                "hermitian_basis": basis,
                "zero_bound": m,
                "direct_M_ceiling": N,
            })
    return rows


def grolmusz_controls():
    out = []
    for h, label in ((8, "H4_affine"), (22, "Klein_affine"), (27, "H9_affine"),
                     (64, "H16_affine"), (64, "Suzuki_affine"), (243, "NT27_affine")):
        for d in (1, 2, 3, 4):
            n = sum(math.comb(h, k) for k in range(d + 1))
            for w in range(1, min(h, d + 3) + 1):
                M = math.comb(h, w)
                out.append({"universe": label, "h": h, "d": d, "w": w, "n": n, "M": M})
    return out


def consider(best_by_n, families, construction, fam):
    if fam is None:
        return
    rec = {
        "construction": construction,
        "M": fam["M"],
        "n": fam["n"],
        "n_packed": fam["n_packed"],
        "rank2": fam["rank2"],
        "rank3": fam["rank3"],
        "standing": standing_at(fam["n"]),
        "beats_standing": standing_at(fam["n"]) is not None and fam["M"] > standing_at(fam["n"]),
    }
    families.append((rec, fam))
    n = fam["n"]
    prev = best_by_n.get(n)
    if prev is None or fam["M"] > prev["M"]:
        best_by_n[n] = rec
    print(f"  HIT {construction}: M={fam['M']} n={fam['n']} standing={rec['standing']} beat={rec['beats_standing']}")


def main():
    fields = {q: GF(q) for q in (2, 3, 4, 8, 9, 16, 27)}
    print("=== catalog ===")
    cat = catalog(fields)
    (DATA / "curve_catalog.json").write_text(json.dumps(cat, indent=2))
    (DATA / "rr_tables.json").write_text(json.dumps(rr_tables(), indent=2))
    (DATA / "grolmusz_controls.json").write_text(json.dumps(grolmusz_controls(), indent=2))

    F2, F3 = fields[2], fields[3]
    F4, F8, F9, F16, F27 = fields[4], fields[8], fields[9], fields[16], fields[27]

    bundles2, bundles3 = [], []
    for m in (4, 6, 8, 10, 12, 16):
        bundles2.append((f"H16_m{m}", F16, hermitian_eval_bundle(F16, 4, m)[1]))
    for r in (8, 10, 12, 14, 16, 20):
        bundles2.append((f"Suz_r{r}", F8, suzuki_eval_bundle(F8, r)[1]))
    for d in (1, 2, 3):
        bundles2.append((f"Klein_d{d}", F8, klein_eval_bundle(F8, d)[1]))
    bundles2.append(("H4_m4", F4, hermitian_eval_bundle(F4, 2, 4)[1]))
    bundles2.append(("H4_m6", F4, hermitian_eval_bundle(F4, 2, 6)[1]))
    bundles2.append(("HSurf4", F4, variety_eval_bundle(F4, hermitian_variety_points(F4, 2, 4))[1]))
    bundles2.append(("Gr24_F2", F2, np.array(grassmannian_2_points(F2, 4), dtype=np.int64)))
    bundles2.append(("GS3_F16", F16, gs3_eval_bundle(F16, 4, 1)[1]))
    bundles2.append(("GS3_F4", F4, gs3_eval_bundle(F4, 2, 1)[1]))

    for m in (3, 4, 6, 8, 10, 12):
        bundles3.append((f"H9_m{m}", F9, hermitian_eval_bundle(F9, 3, m)[1]))
    for m in (9, 12, 15, 18, 24):
        bundles3.append((f"NT27_m{m}", F27, norm_trace_eval_bundle(F27, 3, 3, m)[1]))
    bundles3.append(("HSurf9", F9, variety_eval_bundle(F9, hermitian_variety_points(F9, 3, 4))[1]))
    bundles3.append(("Gr24_F3", F3, np.array(grassmannian_2_points(F3, 4), dtype=np.int64)))
    bundles3.append(("GS3_F9", F9, gs3_eval_bundle(F9, 3, 1)[1]))

    best_by_n = {}
    families = []
    print("=== direct evaluation pairing ===")
    for name2, Fa, E2raw in bundles2:
        for name3, Fb, E3raw in bundles3:
            if E2raw.shape[0] < 2 or E3raw.shape[0] < 2:
                continue
            for mode in ("trace", "expand"):
                E2 = (trace_matrix(Fa, E2raw) if mode == "trace" else expand_matrix(Fa, E2raw)) % 2
                E3 = (trace_matrix(Fb, E3raw) if mode == "trace" else expand_matrix(Fb, E3raw)) % 3
                seed = (sum(ord(c) for c in name2 + name3 + mode) * 17) % 10_000
                fam = search_symmetric_pools(E2, E3, trials=20, seed=seed)
                consider(best_by_n, families, f"eval_sym_{name2}__{name3}_{mode}", fam)
                fam = search_bipartite_pools(E2, E3, trials=12, seed=seed + 1)
                consider(best_by_n, families, f"eval_bip_{name2}__{name3}_{mode}", fam)

    print("=== Model F function rows ===")
    model2 = [
        ("H4_m4", F4, hermitian_eval_bundle(F4, 2, 4)[1], 2),
        ("H16_m12", F16, hermitian_eval_bundle(F16, 4, 12)[1], 2),
        ("Suz_r16", F8, suzuki_eval_bundle(F8, 16)[1], 2),
        ("Klein_d2", F8, klein_eval_bundle(F8, 2)[1], 2),
        ("Klein_d3", F8, klein_eval_bundle(F8, 3)[1], 2),
    ]
    model3 = [
        ("H9_m6", F9, hermitian_eval_bundle(F9, 3, 6)[1], 3),
        ("H9_m8", F9, hermitian_eval_bundle(F9, 3, 8)[1], 3),
        ("NT27_m18", F27, norm_trace_eval_bundle(F27, 3, 3, 18)[1], 3),
        ("NT27_m24", F27, norm_trace_eval_bundle(F27, 3, 3, 24)[1], 3),
    ]
    modelF_stats = []
    mats2, mats3 = [], []
    for name, F, E, p in model2:
        A = model_f_matrix(F, E, p)
        mats2.append((name, A))
        modelF_stats.append({
            "name": name, "p": p, "N": int(A.shape[0]),
            "rank": int(rank_mod(A, p)),
            "diag_zero": int(np.sum(np.diag(A) == 0)),
            "mean_zeros": float(np.mean(np.sum(A == 0, axis=1))),
        })
        print(f"  MODELF {name}: N={A.shape[0]} rank={rank_mod(A,p)} diag0={int(np.sum(np.diag(A)==0))}")
    for name, F, E, p in model3:
        A = model_f_matrix(F, E, p)
        mats3.append((name, A))
        modelF_stats.append({
            "name": name, "p": p, "N": int(A.shape[0]),
            "rank": int(rank_mod(A, p)),
            "diag_zero": int(np.sum(np.diag(A) == 0)),
            "mean_zeros": float(np.mean(np.sum(A == 0, axis=1))),
        })
        print(f"  MODELF {name}: N={A.shape[0]} rank={rank_mod(A,p)} diag0={int(np.sum(np.diag(A)==0))}")
    (DATA / "modelF_stats.json").write_text(json.dumps(modelF_stats, indent=2))
    for n2, A2 in mats2:
        for n3, A3 in mats3:
            fam = search_model_f(A2, A3, trials=20)
            consider(best_by_n, families, f"modelF_{n2}__{n3}", fam)

    print("=== subset RR sums ===")
    subset_specs = [
        ("Klein_d2", F8, klein_eval_bundle(F8, 2)[1], 2),
        ("H16_m8", F16, hermitian_eval_bundle(F16, 4, 8)[1], 2),
        ("Suz_r10", F8, suzuki_eval_bundle(F8, 10)[1], 2),
        ("H4_m4", F4, hermitian_eval_bundle(F4, 2, 4)[1], 2),
        ("H9_m6", F9, hermitian_eval_bundle(F9, 3, 6)[1], 3),
        ("NT27_m12", F27, norm_trace_eval_bundle(F27, 3, 3, 12)[1], 3),
        ("NT27_m15", F27, norm_trace_eval_bundle(F27, 3, 3, 15)[1], 3),
    ]
    pools2, pools3 = [], []
    subset_pool_stats = []
    for name, F, E, p in subset_specs:
        for w in (2, 3):
            if math.comb(int(E.shape[0]), w) > 2500:
                continue
            for mode in ("trace", "expand"):
                EE = (trace_matrix(F, E) if mode == "trace" else expand_matrix(F, E)) % p
                S = subset_sum_evals(EE, w, p)
                item = (f"{name}_w{w}_{mode}", S)
                (pools2 if p == 2 else pools3).append(item)
                G = (S @ S.T) % p
                iso = int(np.sum(np.diag(G) == 0))
                subset_pool_stats.append({
                    "name": item[0], "p": p, "universe": int(S.shape[0]),
                    "dim": int(S.shape[1]), "iso": iso, "rank": int(rank_mod(S, p)),
                })
                print(f"  POOL {item[0]}: univ={S.shape[0]} dim={S.shape[1]} iso={iso} rank={rank_mod(S,p)}")
    (DATA / "subset_pool_stats.json").write_text(json.dumps(subset_pool_stats, indent=2))
    for name2, S2 in pools2:
        for name3, S3 in pools3:
            seed = (sum(ord(c) for c in name2 + name3) * 13) % 10_000
            fam = search_symmetric_pools(S2, S3, trials=16, seed=seed, cap=80)
            consider(best_by_n, families, f"subset_sym_{name2}__{name3}", fam)

    # store top families
    ranked = sorted(families, key=lambda rf: (rf[1]["M"], -rf[1]["n"]), reverse=True)
    stored_names = []
    for i, (rec, fam) in enumerate(ranked[:15]):
        payload = dict(rec)
        payload["u"] = fam["u"]
        payload["v"] = fam["v"]
        path = DATA / f"family_{i:02d}.json"
        path.write_text(json.dumps(payload))
        stored_names.append(path.name)

    # also store best per n
    per_n = []
    for n, rec in sorted(best_by_n.items()):
        # find family vectors
        fam = next(f for r, f in families if r["construction"] == rec["construction"] and f["M"] == rec["M"] and f["n"] == rec["n"])
        payload = dict(rec)
        payload["u"] = fam["u"]
        payload["v"] = fam["v"]
        path = DATA / f"best_n{n}.json"
        path.write_text(json.dumps(payload))
        per_n.append(path.name)

    summary = {
        "standing_comparison_curve": STANDING,
        "main_curve": MAIN_CURVE,
        "n_families_found": len(families),
        "best_by_n": {str(k): best_by_n[k] for k in sorted(best_by_n)},
        "any_beats_standing": any(r["beats_standing"] for r, _ in families),
        "best_M": max((f["M"] for _, f in families), default=0),
        "stored_families": stored_names,
        "stored_best_per_n": per_n,
        "catalog": cat,
        "modelF_stats": modelF_stats,
    }
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2))
    print("=== BEST BY n ===")
    for n in sorted(best_by_n):
        b = best_by_n[n]
        print(f"n={n} M={b['M']} standing={b['standing']} beat={b['beats_standing']} {b['construction']}")
    print("ANY_BEATS_STANDING", summary["any_beats_standing"])
    print("BEST_M", summary["best_M"])
    print("FAMILIES", len(families))


if __name__ == "__main__":
    main()
