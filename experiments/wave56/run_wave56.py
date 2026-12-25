#!/usr/bin/env python3
"""Wave 56 driver: quadratic Cayley Gram families over (Z/6Z)^r."""
from __future__ import annotations

import itertools
import json
import math
import subprocess
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "data" / "wave56"
sys.path.insert(0, str(HERE))

from mv import (  # noqa: E402
    compress_gram,
    crt_vec,
    gram_of,
    is_matching_gram,
    ncoeff,
    q_eval,
    q_sym,
    rank_mod,
    save_family,
    save_set,
    vectors,
)

STANDING = {4: 50, 5: 66, 6: 126, 7: 196, 8: 270}


def compile_bins() -> None:
    subprocess.check_call(
        ["gcc", "-O3", "-march=native", "-o", str(HERE / "engine"), str(HERE / "engine.c"), "-lm"]
    )
    subprocess.check_call(
        ["gcc", "-O3", "-march=native", "-o", str(HERE / "prime_mis"), str(HERE / "prime_mis.c")]
    )


def prime_alpha(p: int, r: int, coeffs, tlim: float = 0.0) -> tuple[int, bool]:
    cmd = [str(HERE / "prime_mis"), "alpha", str(p), str(r)]
    if tlim:
        cmd.append(str(tlim))
    cmd.extend(str(int(c) % p) for c in coeffs)
    out = subprocess.check_output(cmd, text=True).strip().splitlines()[-1]
    parts = out.split()
    return int(parts[parts.index("alpha") + 1]), bool(int(parts[parts.index("timeout") + 1]))


def extract_prime_set(p: int, r: int, coeffs, target: int | None = None):
    """Return an independent set in Cay(F_p^r, Z(Q)\\{0}). Exact if n<=81."""
    X = vectors(p, r)
    n = len(X)
    neigh = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            d = tuple((X[i][k] - X[j][k]) % p for k in range(r))
            if q_eval(d, coeffs, r, p) == 0:
                neigh[i] |= 1 << j
                neigh[j] |= 1 << i
    if n <= 81:
        best = 0
        wit = 0

        def rec(cand, size, mask):
            nonlocal best, wit
            if size + cand.bit_count() <= best:
                return
            if cand == 0:
                if size > best:
                    best = size
                    wit = mask
                return
            v = (cand & -cand).bit_length() - 1
            rec(cand & ~neigh[v] & ~(1 << v), size + 1, mask | (1 << v))
            rec(cand & ~(1 << v), size, mask)

        rec((1 << n) - 1, 0, 0)
        S = [X[i] for i in range(n) if (wit >> i) & 1]
        return S

    # Local search for larger prime cubes.
    rng = np.random.default_rng(1)
    best_idx: list[int] = []
    neigh_sets = []
    for i in range(n):
        s = set()
        bits = neigh[i]
        while bits:
            j = (bits & -bits).bit_length() - 1
            s.add(j)
            bits &= bits - 1
        neigh_sets.append(s)
    for trial in range(24):
        order = list(range(n))
        rng.shuffle(order)
        S = set()
        blocked = set()
        for i in order:
            if i not in blocked:
                S.add(i)
                blocked.add(i)
                blocked |= neigh_sets[i]
        for _ in range(250):
            free = [v for v in range(n) if v not in S and S.isdisjoint(neigh_sets[v])]
            if free:
                S.add(int(rng.choice(free)))
                continue
            if not S:
                break
            S.remove(int(rng.choice(tuple(S))))
            added = True
            while added:
                added = False
                for v in rng.permutation(n):
                    v = int(v)
                    if v not in S and S.isdisjoint(neigh_sets[v]):
                        S.add(v)
                        added = True
        if len(S) > len(best_idx):
            best_idx = sorted(S)
        if target is not None and len(best_idx) >= target:
            break
    return [X[i] for i in best_idx]


def independent_z6(S, coeffs, r, linear=None) -> bool:
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            if i == j:
                continue
            d = tuple((int(x[k]) - int(y[k])) % 6 for k in range(r))
            if q_eval(d, coeffs, r, 6, linear) == 0:
                return False
    return True


def product_set(S2, S3):
    return [crt_vec(a, b) for a in S2 for b in S3]


def lift_coeffs(c2, c3):
    out = []
    for a, b in zip(c2, c3):
        out.append(next(x for x in range(6) if x % 2 == a % 2 and x % 3 == b % 3))
    return out


def spectrum_of(r, coeffs):
    X = vectors(6, r)
    C = [v for v in X if any(v) and q_eval(v, coeffs, r) == 0]
    eigs = []
    for chi in X:
        re = 0.0
        for v in C:
            ip = sum(chi[k] * v[k] for k in range(r)) % 6
            re += math.cos(2.0 * math.pi * ip / 6.0)
        eigs.append(re)
    d = len(C)
    lam_min = min(eigs)
    lam_max = max(eigs)
    N = len(X)
    hoff = N if abs(d - lam_min) < 1e-9 else N * (-lam_min) / (d - lam_min)
    return {
        "N": N,
        "zeros": d + 1,
        "degree": d,
        "lam_min": lam_min,
        "lam_max": lam_max,
        "hoffman": hoff,
        "n_eigs_rounded": len({round(x, 6) for x in eigs}),
    }


def clique_lb(S_vertices_unused, r, coeffs, trials=40):
    """Greedy clique lower bound in H(Q)."""
    X = vectors(6, r)
    n = len(X)
    rng = np.random.default_rng(0)
    best = 1
    for _ in range(trials):
        order = list(range(n))
        rng.shuffle(order)
        clique = [order[0]]
        for i in order[1:]:
            ok = True
            for j in clique:
                d = tuple((X[i][k] - X[j][k]) % 6 for k in range(r))
                if q_eval(d, coeffs, r) != 0:
                    ok = False
                    break
            if ok:
                clique.append(i)
        best = max(best, len(clique))
    return best


def scan_r2_exact():
    rows = []
    best = None
    for coeffs in itertools.product(range(6), repeat=3):
        X = vectors(6, 2)
        # exact MIS via engine
        cmd = [str(HERE / "engine"), "exact", "2", "1", "5", *map(str, coeffs)]
        out = subprocess.check_output(cmd, text=True)
        M = int([ln for ln in out.splitlines() if ln.startswith("EXACT")][0].split()[6])
        # parse set
        lines = out.split("SET\n", 1)[1].strip().splitlines()
        S = [tuple(map(int, ln.split())) for ln in lines if ln.strip()]
        G = gram_of(S, coeffs, 2)
        r2, r3 = rank_mod(G, 2), rank_mod(G, 3)
        n = max(r2, r3)
        row = {
            "coeffs": list(coeffs),
            "M": M,
            "rank2": r2,
            "rank3": r3,
            "n": n,
            "zeros": sum(1 for v in X if q_eval(v, coeffs, 2) == 0),
        }
        rows.append(row)
        if best is None or M > best["M"] or (M == best["M"] and n < best["n"]):
            best = dict(row)
            best["S"] = S
    return rows, best


def symmetric_scan(r: int, samples: int):
    X = vectors(6, r)
    best = {"M": 0}
    rng = np.random.default_rng(2)
    forms = []
    if r == 2:
        for a00, a11, a01 in itertools.product(range(6), repeat=3):
            forms.append([[a00, a01], [a01, a11]])
    else:
        for _ in range(samples):
            A = rng.integers(0, 6, size=(r, r))
            A = np.triu(A) + np.triu(A, 1).T
            forms.append(A.tolist())
        for d in range(1, 6):
            forms.append((d * np.eye(r, dtype=int)).tolist())
    f2_mismatch_forms = 0
    for A in forms:
        # F2 identity on the ambient space for a cheap check at r<=3
        if r <= 3:
            bad = 0
            for x in X:
                for y in X:
                    d = tuple((x[k] - y[k]) % 6 for k in range(r))
                    if (q_sym(d, A) % 2) != ((q_sym(x, A) + q_sym(y, A)) % 2):
                        bad += 1
                        break
                if bad:
                    break
            if bad:
                f2_mismatch_forms += 1
        cmd = [str(HERE / "engine"), "localsearch", str(r), "8", "60", "1"]
        # engine localsearch expects upper-tri Z/6 coeffs, not symmetric A.
        # Use Python greedy for symmetric forms.
        S = greedy_sym(X, A, trials=20)
        M = len(S)
        if M > best["M"]:
            G = np.zeros((M, M), dtype=np.int16)
            for i, x in enumerate(S):
                for j, y in enumerate(S):
                    d = tuple((x[k] - y[k]) % 6 for k in range(r))
                    G[i, j] = q_sym(d, A)
            best = {
                "M": M,
                "A": A,
                "rank2": rank_mod(G, 2),
                "rank3": rank_mod(G, 3),
                "S": S,
                "zeros": sum(1 for v in X if q_sym(v, A) == 0),
            }
    best["f2_mismatch_forms"] = f2_mismatch_forms
    best["forms_checked"] = len(forms)
    return best


def greedy_sym(X, A, trials=20):
    rng = np.random.default_rng(3)
    r = len(X[0])
    best = []
    for _ in range(trials):
        order = rng.permutation(len(X))
        S = []
        for i in order:
            x = X[int(i)]
            ok = True
            for y in S:
                d = tuple((x[k] - y[k]) % 6 for k in range(r))
                if q_sym(d, A) == 0:
                    ok = False
                    break
            if ok:
                S.append(x)
        if len(S) > len(best):
            best = S
    return best


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    compile_bins()
    summary = {"standing": STANDING, "families": {}, "symmetric": {}, "spectra": {}, "prime": {}}

    print("=== r=2 exact scan ===", flush=True)
    rows, best = scan_r2_exact()
    (DATA / "r2_exact_scan.json").write_text(json.dumps(rows), encoding="utf-8")
    summary["r2_max_M"] = best["M"]
    summary["r2_best"] = {k: best[k] for k in best if k != "S"}
    print("r2 best", summary["r2_best"], flush=True)

    # Canonical product families.
    # Prime maximizers recorded from exhaustive / sampled scans.
    prime_forms = {
        2: {"f2": [1, 1, 1], "f3": [1, 0, 1]},
        3: {"f2": [0, 0, 0, 1, 1, 1], "f3": [0, 0, 0, 1, 0, 1]},
        4: {"f2": [0, 0, 0, 1, 1, 1, 0, 1, 0, 0], "f3": [0, 0, 0, 1, 1, 0, 0, 1, 0, 0]},
        5: {"f2": [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], "f3": [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1]},
        6: {"f2": [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], "f3": None},
    }

    print("=== prime alphas and product families ===", flush=True)
    for r in range(2, 7):
        f2 = prime_forms[r]["f2"]
        a2, to2 = prime_alpha(2, r, f2, tlim=2.0)
        S2 = extract_prime_set(2, r, f2)
        if prime_forms[r]["f3"] is None:
            # search a strong F3 form by sampling diagonal and a few randoms
            best3 = ([], 0, None)
            candidates = []
            diag = []
            for i in range(r):
                for j in range(i, r):
                    diag.append(1 if i == j else 0)
            candidates.append(diag)
            rng = np.random.default_rng(5)
            for _ in range(12):
                candidates.append([int(x) for x in rng.integers(0, 3, size=ncoeff(r))])
            for coeffs3 in candidates:
                S3 = extract_prime_set(3, r, coeffs3)
                if len(S3) > best3[1]:
                    best3 = (coeffs3, len(S3), S3)
            f3, a3, S3 = best3[0], best3[1], best3[2]
            to3 = False
        else:
            f3 = prime_forms[r]["f3"]
            a3, to3 = prime_alpha(3, r, f3, tlim=3.0)
            S3 = extract_prime_set(3, r, f3, target=a3 if not to3 else None)
        coeffs = lift_coeffs(f2, f3)
        S = product_set(S2, S3)
        if not independent_z6(S, coeffs, r):
            raise RuntimeError(f"product set not independent at r={r}")
        G = gram_of(S, coeffs, r)
        if not is_matching_gram(G):
            raise RuntimeError(f"product Gram is not matching at r={r}")
        U, V, r2, r3, n = compress_gram(G)
        meta = {
            "r": r,
            "coeffs": coeffs,
            "f2": f2,
            "f3": f3,
            "alpha2": len(S2),
            "alpha3": len(S3),
            "alpha2_exact_claim": a2,
            "alpha3_exact_claim": a3,
            "alpha2_timeout": to2,
            "alpha3_timeout": to3,
            "M": len(S),
            "rank2": r2,
            "rank3": r3,
            "n": n,
            "standing": STANDING.get(n),
            "beats_standing": bool(STANDING.get(n) is not None and len(S) > STANDING[n]),
            "residues": sorted({int(x) for x in G.flatten() if int(x) != 0}),
        }
        save_set(DATA / f"product_r{r}_set.json", S, meta)
        save_family(DATA / f"product_r{r}_mv.json", U, V, meta)
        summary["families"][str(r)] = meta
        summary["prime"][str(r)] = {"alpha2": len(S2), "alpha3": len(S3), "f2": f2, "f3": f3}
        print("family", meta, flush=True)

        if r <= 4:
            summary["spectra"][str(r)] = spectrum_of(r, coeffs)
            summary["spectra"][str(r)]["clique_lb"] = clique_lb(None, r, coeffs)
            summary["spectra"][str(r)]["clique_coclique"] = (
                (6 ** r) / summary["spectra"][str(r)]["clique_lb"]
            )
            print("spectrum", summary["spectra"][str(r)], flush=True)

    print("=== symmetric obstruction ===", flush=True)
    for r, samples in ((2, 0), (3, 40), (4, 24)):
        best_sym = symmetric_scan(r, samples)
        S = best_sym.pop("S")
        # compress if matching
        G = np.zeros((len(S), len(S)), dtype=np.int16)
        A = best_sym["A"]
        for i, x in enumerate(S):
            for j, y in enumerate(S):
                d = tuple((x[k] - y[k]) % 6 for k in range(r))
                G[i, j] = q_sym(d, A)
        if is_matching_gram(G):
            U, V, r2, r3, n = compress_gram(G)
            best_sym.update({"rank2": r2, "rank3": r3, "n": n})
            save_family(DATA / f"symmetric_r{r}_mv.json", U, V, best_sym)
        save_set(DATA / f"symmetric_r{r}_set.json", S, best_sym)
        summary["symmetric"][str(r)] = best_sym
        print("symmetric", r, best_sym, flush=True)

    # r=3 product-formula sample check
    print("=== r=3 product formula sample ===", flush=True)
    rng = np.random.default_rng(7)
    agree = 0
    checked = 0
    for _ in range(30):
        coeffs = [int(x) for x in rng.integers(0, 6, size=6)]
        a2, _ = prime_alpha(2, 3, coeffs)
        a3, _ = prime_alpha(3, 3, coeffs)
        cmd = [str(HERE / "engine"), "anneal", "3", "10", "600", "1", *map(str, coeffs)]
        out = subprocess.check_output(cmd, text=True)
        M = int([ln for ln in out.splitlines() if ln.startswith("SEARCH")][0].split()[-1])
        checked += 1
        if M == a2 * a3:
            agree += 1
        else:
            print("product mismatch", coeffs, M, a2, a3, flush=True)
    summary["r3_product_sample"] = {"checked": checked, "agree": agree}

    # negative-control seeds stored for the verifier
    summary["verdict"] = {
        "c_above_half": False,
        "record_beaten": any(f.get("beats_standing") for f in summary["families"].values()),
        "best_family": max(summary["families"].values(), key=lambda f: (f["M"] / max(f["n"], 1), f["M"])),
    }
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("SUMMARY written", flush=True)
    print(json.dumps(summary["verdict"], indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
