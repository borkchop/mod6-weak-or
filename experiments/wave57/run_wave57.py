#!/usr/bin/env python3
"""Wave 57 driver: strong-product screening of quadratic Cayley Gram families."""

from __future__ import annotations

import itertools
import json
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
DATA = ROOT / "data" / "wave57"
ENGINE = HERE / "engine"
sys.path.insert(0, str(HERE))

from exact_mis import solve_strong_mis  # noqa: E402
from product_theta import product_theta_pair  # noqa: E402
from theta_lp import certified_theta_upper, hoffman_bound, theta_lp  # noqa: E402

STANDING = {4: 50, 5: 66, 6: 126, 7: 196, 8: 270, 9: 387, 10: 605, 12: 1211, 16: 6188}


def ncoeff(r: int) -> int:
    return r * (r + 1) // 2


def run_engine(args):
    out = subprocess.check_output([str(ENGINE), *map(str, args)], text=True)
    return json.loads(out)


def compile_engine():
    subprocess.check_call(
        ["gcc", "-O3", "-march=native", "-o", str(ENGINE), str(HERE / "engine.c"), "-lm"]
    )


def crt_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 % 2 and x % 3 == a3 % 3:
            return x
    raise RuntimeError("CRT failure")


def lift_coeffs(c2, c3):
    return [crt_coord(int(a), int(b)) for a, b in zip(c2, c3)]


def q_eval(v, coeffs, mod=6, linear=None, cubic=None) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    if linear is not None:
        for i in range(r):
            s += int(linear[i]) * int(v[i])
    if cubic is not None:
        i, j, k, c = cubic
        s += int(c) * int(v[i]) * int(v[j]) * int(v[k])
    return s % mod


def rank_mod(G, p: int) -> int:
    A = np.asarray(G, dtype=np.int64) % p
    n, m = A.shape
    A = A.copy()
    rank = 0
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, n):
            if A[i, col] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col] % p), -1, p)
        A[row] = (A[row] * inv) % p
        for i in range(n):
            if i != row and A[i, col] % p:
                A[i] = (A[i] - int(A[i, col]) * A[row]) % p
        rank += 1
        row += 1
        if row == n:
            break
    return rank


def gram_of(S, coeffs, linear=None, cubic=None):
    M = len(S)
    r = len(S[0])
    G = np.zeros((M, M), dtype=np.int16)
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            d = tuple((int(x[k]) - int(y[k])) % 6 for k in range(r))
            G[i, j] = q_eval(d, coeffs, 6, linear, cubic)
    return G


def factor_mod(G, p: int):
    A = np.asarray(G, dtype=np.int64) % p
    M = A.shape[0]
    R = A.copy()
    pivots = []
    row = 0
    for col in range(M):
        piv = None
        for i in range(row, M):
            if R[i, col] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            R[[row, piv]] = R[[piv, row]]
        inv = pow(int(R[row, col] % p), -1, p)
        R[row] = (R[row] * inv) % p
        for i in range(M):
            if i != row and R[i, col] % p:
                R[i] = (R[i] - int(R[i, col]) * R[row]) % p
        pivots.append(col)
        row += 1
        if row == M:
            break
    k = len(pivots)
    if k == 0:
        return np.zeros((M, 1), dtype=np.int64), np.zeros((M, 1), dtype=np.int64)
    U = A[:, pivots] % p
    chosen = []
    for i in range(M):
        trial = U[chosen + [i], :]
        if rank_mod(trial, p) > len(chosen):
            chosen.append(i)
        if len(chosen) == k:
            break
    Us = U[chosen, :] % p
    Inv = np.eye(k, dtype=np.int64)
    B = Us.copy()
    for col in range(k):
        piv = None
        for i in range(col, k):
            if B[i, col] % p:
                piv = i
                break
        if piv is None:
            raise RuntimeError("singular pivot block")
        if piv != col:
            B[[col, piv]] = B[[piv, col]]
            Inv[[col, piv]] = Inv[[piv, col]]
        inv = pow(int(B[col, col] % p), -1, p)
        B[col] = (B[col] * inv) % p
        Inv[col] = (Inv[col] * inv) % p
        for i in range(k):
            if i != col and B[i, col] % p:
                f = int(B[i, col])
                B[i] = (B[i] - f * B[col]) % p
                Inv[i] = (Inv[i] - f * Inv[col]) % p
    V = np.zeros((M, k), dtype=np.int64)
    for j in range(M):
        V[j, :] = (Inv @ A[chosen, j]) % p
    if not np.array_equal((U @ V.T) % p, A):
        raise RuntimeError("factorization failed")
    return U, V


def compress_family(S, coeffs, linear=None, cubic=None):
    G = gram_of(S, coeffs, linear, cubic)
    r2, r3 = rank_mod(G, 2), rank_mod(G, 3)
    n = max(r2, r3)
    U2, V2 = factor_mod(G, 2)
    U3, V3 = factor_mod(G, 3)
    # Pad both factorizations to width n, then lift by CRT.
    def pad(M):
        if M.shape[1] == n:
            return M
        out = np.zeros((M.shape[0], n), dtype=np.int64)
        out[:, : M.shape[1]] = M
        return out

    U2, V2, U3, V3 = pad(U2), pad(V2), pad(U3), pad(V3)
    U, V = [], []
    for i in range(len(S)):
        U.append([crt_coord(int(U2[i, k]), int(U3[i, k])) for k in range(n)])
        V.append([crt_coord(int(V2[i, k]), int(V3[i, k])) for k in range(n)])
    return {
        "u": U,
        "v": V,
        "rank2": r2,
        "rank3": r3,
        "n": n,
        "M": len(S),
        "residues": sorted({int(x) for x in G.flatten() if int(x) % 6}),
    }


def max_rectangle(S, r: int):
    v2_index = {}
    rows = {}
    for pt in S:
        a = tuple(int(x) % 2 for x in pt)
        b = tuple(int(x) % 3 for x in pt)
        rows.setdefault(a, set()).add(b)
    keys = list(rows)
    best = 0
    # Exact for the stored radii: enumerate row subsets when there are at most 16 occupied rows,
    # otherwise enumerate only if the binary side has size at most 16.
    if (1 << len(keys)) <= (1 << 16):
        m = len(keys)
        for mask in range(1, 1 << m):
            inter = None
            rows_n = 0
            for i in range(m):
                if (mask >> i) & 1:
                    rows_n += 1
                    inter = set(rows[keys[i]]) if inter is None else inter & rows[keys[i]]
            best = max(best, rows_n * len(inter))
        return best, True
    return best, False


def defect_of(S, r: int):
    rect, exact = max_rectangle(S, r)
    return len(S) - rect, rect, exact


def prime_independent(witness, p, r, coeffs) -> bool:
    for i in range(len(witness)):
        for j in range(i + 1, len(witness)):
            d = tuple((witness[i][k] - witness[j][k]) % p for k in range(r))
            if any(d) and q_eval(d, coeffs, p) == 0:
                return False
    return True


def clique_ok(witness, p, r, coeffs) -> bool:
    for i in range(len(witness)):
        for j in range(i + 1, len(witness)):
            d = tuple((witness[i][k] - witness[j][k]) % p for k in range(r))
            if not any(d) or q_eval(d, coeffs, p) != 0:
                return False
    return True


def classify_and_invariants(p, r, mis_limit):
    raw = run_engine(["classify", p, r])
    rows = []
    for c in raw["classes"]:
        coeffs = c["coeffs"]
        mis = run_engine(["mis", p, r, mis_limit, *coeffs])
        omega = run_engine(["omega", p, r, mis_limit, *coeffs])
        th = theta_lp(p, r, coeffs, False)
        thp = theta_lp(p, r, coeffs, True)
        alpha = int(mis["value"])
        alpha_exact = bool(mis["exact"])
        # A matching upper bound from theta certifies alpha when the search meets it.
        if th["ok"] and certified_theta_upper(th) <= alpha + 1e-6:
            alpha_exact = True
        omega_exact = bool(omega["exact"])
        n = p ** r
        astar = n / float(omega["value"]) if omega["value"] else None
        rows.append(
            {
                "id": c["id"],
                "p": p,
                "r": r,
                "coeffs": coeffs,
                "zeros": c["zeros"],
                "orbit": c["orbit"],
                "degree": mis["degree"],
                "alpha": alpha,
                "alpha_exact": alpha_exact,
                "alpha_witness": mis["witness"],
                "omega": int(omega["value"]),
                "omega_exact": omega_exact,
                "omega_witness": omega["witness"],
                "theta": th["value"],
                "theta_upper": certified_theta_upper(th),
                "theta_min_eigenvalue": th["min_eigenvalue"],
                "theta_prime": thp["value"],
                "hoffman": hoffman_bound(p, r, coeffs),
                "alpha_star": astar,
                "theta_gap": th["value"] - alpha,
            }
        )
        if not prime_independent(mis["witness"], p, r, coeffs):
            raise RuntimeError("alpha witness is not independent")
        if omega_exact and not clique_ok(omega["witness"], p, r, coeffs):
            raise RuntimeError("omega witness is not a clique")
    return {
        "p": p,
        "r": r,
        "n_forms": raw["n_forms"],
        "n_zero_sets": raw["n_zero_sets"],
        "n_classes": raw["n_classes"],
        "classes": rows,
    }


def pair_table(tab2, tab3):
    rows = []
    for a in tab2["classes"]:
        for b in tab3["classes"]:
            prod = a["alpha"] * b["alpha"]
            theta_prod = a["theta"] * b["theta"]
            theta_ub = a["theta_upper"] * b["theta_upper"]
            astar_prod = a["alpha_star"] * b["alpha_star"]
            zero_gain = int(theta_ub) <= prod or theta_ub <= prod + 1e-7
            # Integer certificate: if floor(theta upper product) <= product, no gain.
            certified_zero = int(np.floor(theta_ub + 1e-9)) <= prod
            rows.append(
                {
                    "id2": a["id"],
                    "id3": b["id"],
                    "alpha2": a["alpha"],
                    "alpha3": b["alpha"],
                    "product": prod,
                    "theta2": a["theta"],
                    "theta3": b["theta"],
                    "theta_product": theta_prod,
                    "theta_product_upper": theta_ub,
                    "alpha_star_product": astar_prod,
                    "headroom": theta_prod - prod,
                    "certified_zero_gain": certified_zero,
                }
            )
    return rows


def product_family(r, c2, c3):
    w2 = run_engine(["mis", 2, r, 20, *c2])["witness"]
    w3 = run_engine(["mis", 3, r, 20, *c3])["witness"]
    S = []
    for a in w2:
        for b in w3:
            S.append([crt_coord(a[k], b[k]) for k in range(r)])
    coeffs = lift_coeffs(c2, c3)
    return S, coeffs, w2, w3


def search_poly(r, coeffs, linear, cubic, trials, seed):
    import random

    verts = list(itertools.product(range(6), repeat=r))
    n = len(verts)
    zero = set()
    for v in verts:
        if not any(v):
            continue
        nv = tuple((-x) % 6 for x in v)
        if q_eval(v, coeffs, 6, linear, cubic) == 0 or q_eval(nv, coeffs, 6, linear, cubic) == 0:
            zero.add(v)
    neigh = [0] * n
    for i, x in enumerate(verts):
        for j in range(i + 1, n):
            y = verts[j]
            d = tuple((x[k] - y[k]) % 6 for k in range(r))
            if d in zero:
                neigh[i] |= 1 << j
                neigh[j] |= 1 << i
    rng = random.Random(seed)
    best = []
    for _ in range(trials):
        order = list(range(n))
        rng.shuffle(order)
        chosen = 0
        blocked = 0
        for v in order:
            if (blocked >> v) & 1:
                continue
            chosen |= 1 << v
            blocked |= neigh[v] | (1 << v)
        changed = True
        while changed:
            changed = False
            for v in range(n):
                if (chosen >> v) & 1:
                    continue
                if (neigh[v] & chosen) == 0:
                    chosen |= 1 << v
                    changed = True
        if chosen.bit_count() > len(best):
            best = [list(verts[i]) for i in range(n) if (chosen >> i) & 1]
    return best


def write_json(path: Path, payload):
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def main():
    DATA.mkdir(parents=True, exist_ok=True)
    compile_engine()

    iso = []
    for r, coeffs in [
        (2, [1, 0, 1]),
        (3, [1, 0, 0, 1, 0, 1]),
        (4, [4, 5, 0, 5, 2, 1, 2, 3, 0, 5]),
        (5, [0, 1, 4, 4, 1, 5, 1, 1, 0, 0, 1, 0, 4, 0, 3]),
    ]:
        iso.append(run_engine(["iso", r, *coeffs]))
        if not iso[-1]["iso"]:
            raise RuntimeError("strong-product isomorphism failed")
    write_json(DATA / "iso_checks.json", iso)

    tables = {}
    limits = {(2, 3): 5, (2, 4): 8, (2, 5): 10, (3, 3): 8, (3, 4): 20, (3, 5): 25}
    for p, r in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5)]:
        print(f"classify and invariants p={p} r={r}", flush=True)
        tables[(p, r)] = classify_and_invariants(p, r, limits[(p, r)])
        write_json(DATA / f"canonical_p{p}_r{r}.json", tables[(p, r)])

    pair_summaries = {}
    for r in (3, 4, 5):
        rows = pair_table(tables[(2, r)], tables[(3, r)])
        pair_summaries[r] = {
            "r": r,
            "pairs": len(rows),
            "headroom_pairs": sum(1 for row in rows if not row["certified_zero_gain"]),
            "certified_zero_gain_pairs": sum(1 for row in rows if row["certified_zero_gain"]),
            "max_product": max(row["product"] for row in rows),
            "max_theta_product": max(row["theta_product"] for row in rows),
            "rows": rows,
        }
        write_json(DATA / f"pairs_r{r}.json", pair_summaries[r])
        print(
            f"r={r} pairs={len(rows)} zero_gain={pair_summaries[r]['certified_zero_gain_pairs']} "
            f"max_product={pair_summaries[r]['max_product']} max_theta={pair_summaries[r]['max_theta_product']:.3f}",
            flush=True,
        )

    # Exact r=3 census.
    r3_exact = []
    for row in pair_summaries[3]["rows"]:
        c2 = tables[(2, 3)]["classes"][row["id2"]]["coeffs"]
        c3 = tables[(3, 3)]["classes"][row["id3"]]["coeffs"]
        res = solve_strong_mis(3, c2, c3, time_limit=20)
        r3_exact.append(
            {
                "id2": row["id2"],
                "id3": row["id3"],
                "product": row["product"],
                "alpha": res["size"],
                "exact": res["exact"],
                "status": res["status"],
                "set": res["set"],
            }
        )
        if not res["exact"] or res["size"] != row["product"]:
            raise RuntimeError(f"r=3 pair {(row['id2'], row['id3'])} failed exact collapse")
    write_json(DATA / "r3_exact_pairs.json", r3_exact)

    # Cross-check multiplicativity on the highest-headroom pairs.
    def class_by_alpha(table, alpha):
        for c in table["classes"]:
            if c["alpha"] == alpha:
                return c
        raise RuntimeError(f"no class with alpha={alpha}")

    theta_checks = []
    # The r=5 product group has 7776 elements. The prime-factor theta values
    # already determine theta(H) by multiplicativity; the direct product LP is
    # recorded for the smaller radii.
    for r, a2, a3 in [(3, 4, 9), (4, 5, 15)]:
        left = class_by_alpha(tables[(2, r)], a2)
        right = class_by_alpha(tables[(3, r)], a3)
        th = product_theta_pair(r, left["coeffs"], right["coeffs"], False)
        thp = product_theta_pair(r, left["coeffs"], right["coeffs"], True)
        theta_checks.append(
            {
                "r": r,
                "id2": left["id"],
                "id3": right["id"],
                "theta_H": th["value"],
                "theta_prime_H": thp["value"],
                "theta_product": left["theta"] * right["theta"],
                "min_eigenvalue": th["min_eigenvalue"],
            }
        )
    write_json(DATA / "theta_multiplicativity.json", theta_checks)

    # Best product families.
    best_forms = {}
    families = []
    for r in (3, 4, 5):
        best2 = max(tables[(2, r)]["classes"], key=lambda c: c["alpha"])
        best3 = max(tables[(3, r)]["classes"], key=lambda c: c["alpha"])
        S, coeffs, w2, w3 = product_family(r, best2["coeffs"], best3["coeffs"])
        fam = compress_family(S, coeffs)
        defect, rect, exact = defect_of(S, r)
        meta = {
            "kind": "product",
            "r": r,
            "coeffs": coeffs,
            "f2": best2["coeffs"],
            "f3": best3["coeffs"],
            "alpha2": best2["alpha"],
            "alpha3": best3["alpha"],
            "M": len(S),
            "rank2": fam["rank2"],
            "rank3": fam["rank3"],
            "n": fam["n"],
            "standing": STANDING.get(fam["n"]),
            "defect": defect,
            "rectangle": rect,
            "defect_exact": exact,
            "residues": fam["residues"],
        }
        best_forms[r] = meta
        write_json(DATA / f"product_r{r}_set.json", {"meta": meta, "S": S, "S2": w2, "S3": w3})
        write_json(DATA / f"product_r{r}_mv.json", {"u": fam["u"], "v": fam["v"], "meta": meta})
        families.append(meta)
        print(f"product r={r} M={meta['M']} n={meta['n']} defect={defect}", flush=True)

    # Heuristic search on the highest-headroom pairs.
    searches = []
    search_specs = [(4, 5, 15, 40000), (5, 6, 27, 30000), (5, 6, 15, 20000)]
    for r, a2, a3, steps in search_specs:
        left = class_by_alpha(tables[(2, r)], a2)
        right = class_by_alpha(tables[(3, r)], a3)
        out = run_engine(["search", r, steps, 9, 0.4, *left["coeffs"], *right["coeffs"]])
        searches.append(
            {
                "r": r,
                "id2": left["id"],
                "id3": right["id"],
                "product": left["alpha"] * right["alpha"],
                "search_size": out["size"],
                "defect": out["defect"],
                "rect_exact": out["rect_exact"],
                "set": out["set"],
            }
        )
        print(f"search r={r} alphas=({a2},{a3}) size={out['size']}", flush=True)
    write_json(DATA / "heuristic_searches.json", searches)

    # Short exact attempts on r=4 headroom pairs. Optimality is recorded only when CP-SAT returns OPTIMAL.
    r4_cpsat = []
    for row in pair_summaries[4]["rows"]:
        if row["certified_zero_gain"]:
            continue
        if row["theta_product"] <= 75 + 1e-6:
            continue
        c2 = tables[(2, 4)]["classes"][row["id2"]]["coeffs"]
        c3 = tables[(3, 4)]["classes"][row["id3"]]["coeffs"]
        limit = 90 if row["product"] == 75 else 45
        res = solve_strong_mis(4, c2, c3, time_limit=limit)
        r4_cpsat.append(
            {
                "id2": row["id2"],
                "id3": row["id3"],
                "product": row["product"],
                "theta_product": row["theta_product"],
                "incumbent": res["size"],
                "exact": res["exact"],
                "status": res["status"],
                "time_limit": limit,
            }
        )
        print(f"r4 cpsat pair=({row['id2']},{row['id3']}) {res['status']} size={res['size']}", flush=True)
    write_json(DATA / "r4_cpsat.json", r4_cpsat)

    # Linear and cubic probes.
    linear_best = {"M": 0}
    for form in ([1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0]):
        for lin in itertools.product(range(6), repeat=3):
            S = search_poly(3, form, list(lin), None, 3, 1 + sum(lin))
            G = gram_of(S, form, list(lin), None)
            off = G.copy()
            np.fill_diagonal(off, 1)
            if np.all(np.diag(G) == 0) and not np.any(off % 6 == 0) and len(S) > linear_best["M"]:
                linear_best = {"M": len(S), "coeffs": form, "linear": list(lin), "S": S}
    cubic_best = {"M": 0}
    for cubic in [(0, 1, 2, c) for c in range(1, 6)] + [(0, 0, 1, 1), (0, 1, 1, 1)]:
        S = search_poly(3, [1, 0, 0, 1, 0, 1], None, cubic, 80, 3 + cubic[3])
        G = gram_of(S, [1, 0, 0, 1, 0, 1], None, cubic)
        off = G.copy()
        np.fill_diagonal(off, 1)
        if np.all(np.diag(G) == 0) and not np.any(off % 6 == 0) and len(S) > cubic_best["M"]:
            fam = compress_family(S, [1, 0, 0, 1, 0, 1], None, cubic)
            cubic_best = {
                "M": len(S),
                "coeffs": [1, 0, 0, 1, 0, 1],
                "cubic": list(cubic),
                "S": S,
                "rank2": fam["rank2"],
                "rank3": fam["rank3"],
                "n": fam["n"],
                "u": fam["u"],
                "v": fam["v"],
            }
    write_json(DATA / "linear_r3.json", linear_best)
    write_json(
        DATA / "cubic_r3.json",
        {k: cubic_best[k] for k in cubic_best if k not in ("u", "v")},
    )
    if cubic_best["M"]:
        write_json(DATA / "cubic_r3_mv.json", {"u": cubic_best["u"], "v": cubic_best["v"], "meta": cubic_best})

    summary = {
        "iso_all": all(item["iso"] for item in iso),
        "r3_exact_collapse": all(row["exact"] and row["alpha"] == row["product"] for row in r3_exact),
        "r3_max": max(row["alpha"] for row in r3_exact),
        "pair_summaries": {
            str(r): {k: pair_summaries[r][k] for k in pair_summaries[r] if k != "rows"}
            for r in pair_summaries
        },
        "product_families": families,
        "heuristic_best": {f"r{item['r']}_{item['id2']}_{item['id3']}": item["search_size"] for item in searches},
        "r4_cpsat": r4_cpsat,
        "linear_r3_best": linear_best["M"],
        "cubic_r3_best": cubic_best["M"],
        "cubic_r3_n": cubic_best.get("n"),
        "verdict": {
            "quadratic_beat_product_r3": False,
            "verified_quadratic_above_75_r4": False,
            "verified_quadratic_above_162_r5": False,
            "record_beaten": False,
            "c_above_half": False,
        },
    }
    # Update verdict flags from stored searches.
    if any(item["search_size"] > 75 for item in searches if item["r"] == 4):
        summary["verdict"]["verified_quadratic_above_75_r4"] = True
    if any(item["search_size"] > 162 for item in searches if item["r"] == 5):
        summary["verdict"]["verified_quadratic_above_162_r5"] = True
    if any(meta["standing"] and meta["M"] > meta["standing"] for meta in families):
        summary["verdict"]["record_beaten"] = True
    write_json(DATA / "summary.json", summary)
    print("wrote", DATA)
    return 0


if __name__ == "__main__":
    sys.exit(main())
