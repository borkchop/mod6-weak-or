#!/usr/bin/env python3
"""Wave 22B exact analysis: slice sums, Walsh/Gowers, origin duals, TB arithmetic.

Writes certificates.json. Budget: 3 minutes.
"""
from __future__ import annotations

import json
import math
import subprocess
import time
from itertools import combinations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
CENSUS_BIN = HERE / "slice_census"
CERT_PATH = HERE / "certificates.json"
T0 = time.time()
BUDGET = 170.0


def die(msg: str) -> None:
    raise SystemExit(msg)


def check_budget(tag: str) -> None:
    if time.time() - T0 > BUDGET:
        die(f"budget exceeded at {tag}")


def popcount(x: int) -> int:
    return x.bit_count()


def binom_mod2(w: int, k: int) -> int:
    return 1 if (w & k) == k else 0


def eval_family(fam: str, N: int) -> np.ndarray:
    n = 1 << N
    if fam == "bent":
        xs = np.arange(n, dtype=np.uint32)
        v = np.zeros(n, dtype=np.int8)
        for i in range(0, N - 1, 2):
            v ^= (((xs >> i) & 1) & ((xs >> (i + 1)) & 1)).astype(np.int8)
        return v
    w = np.fromiter((popcount(x) for x in range(n)), dtype=np.int16, count=n)
    out = np.zeros(n, dtype=np.int8)
    if fam == "e1e4":
        for x, ww in enumerate(w):
            out[x] = binom_mod2(int(ww), 1) ^ binom_mod2(int(ww), 4)
    elif fam == "e1e4e5":
        for x, ww in enumerate(w):
            out[x] = binom_mod2(int(ww), 1) ^ binom_mod2(int(ww), 4) ^ binom_mod2(int(ww), 5)
    elif fam in ("e123", "bbr4"):
        out = np.array([0 if int(ww) % 4 == 0 else 1 for ww in w], dtype=np.int8)
    elif fam == "parity":
        out = (w & 1).astype(np.int8)
    else:
        die(f"unknown family {fam}")
    if out[0] != 0:
        die(f"{fam} q(0) != 0")
    return out


def partners(N: int) -> dict[str, np.ndarray]:
    n = 1 << N
    xs = np.arange(n)
    wt = np.fromiter((popcount(int(x)) for x in xs), dtype=np.int16, count=n)
    x0 = (xs & 1).astype(np.int8)
    x1 = ((xs >> 1) & 1).astype(np.int8)
    pair = ((x0 + x1 + x0 * x1) % 3).astype(np.int8)
    bent3 = np.zeros(n, dtype=np.int16)
    for i in range(0, N - 1, 2):
        bent3 += ((xs >> i) & 1) * ((xs >> (i + 1)) & 1)
    bent3 = (bent3 % 3).astype(np.int8)
    wt3 = (wt % 3).astype(np.int8)
    bbr3 = np.array([0 if int(w) % 3 == 0 else 1 for w in wt], dtype=np.int8)
    cubic = np.array([1 if (x & 1) and (x & 2) and (x & 4) else 0 for x in xs], dtype=np.int8)
    return {"pair": pair, "bent3": bent3, "wt3": wt3, "bbr3": bbr3, "cubic012": cubic}


def zeta_sum_from_hist(hist: list[int]) -> dict:
    n0, n1, n2 = [int(v) for v in hist]
    mag2 = n0 * n0 + n1 * n1 + n2 * n2 - n0 * n1 - n0 * n2 - n1 * n2
    return {"n0": n0, "n1": n1, "n2": n2, "mag2": mag2}


def walsh_hadamard(f: np.ndarray) -> np.ndarray:
    a = f.astype(np.float64).copy()
    n = a.size
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            x = a[i : i + h].copy()
            y = a[i + h : i + 2 * h].copy()
            a[i : i + h] = x + y
            a[i + h : i + 2 * h] = x - y
        h *= 2
    return a


def gowers_u2_fourth_real(f: np.ndarray) -> float:
    hat = walsh_hadamard(f)
    N = int(round(math.log2(f.size)))
    # Normalized Gowers U^2: ||f||_U2^4 = sum_xi |E_x f(x) chi_xi(x)|^4
    # = sum |hat_unnorm|^4 / 2^{4N}.
    return float(np.sum(hat ** 4) / (2 ** (4 * N)))


def gowers_u3_eighth_pm1(f: np.ndarray) -> float:
    n = f.size
    acc = 0.0
    xs = np.arange(n)
    for a in range(n):
        acc += gowers_u2_fourth_real(f * f[xs ^ a])
    return acc / n


def monomials(N: int, K: int) -> list[int]:
    out = [0]
    for d in range(1, K + 1):
        for comb in combinations(range(N), d):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def f3_rref(A_in: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    A = [row[:] for row in A_in]
    m = len(A)
    n = len(A[0])
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 if A[r][c] % 3 == 1 else 2
        for j in range(n):
            A[r][j] = (A[r][j] * inv) % 3
        for i in range(m):
            if i != r and A[i][c] % 3:
                factor = A[i][c] % 3
                for j in range(n):
                    A[i][j] = (A[i][j] - factor * A[r][j]) % 3
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A, pivots


def f3_solvable(rows: list[list[int]], rhs: list[int]) -> bool:
    aug = [row[:] + [b % 3] for row, b in zip(rows, rhs)]
    R, pivots = f3_rref(aug)
    n = len(rows[0])
    for i, row in enumerate(R):
        if all(v % 3 == 0 for v in row[:n]) and row[n] % 3:
            return False
    return True


def f3_left_dual(rows: list[list[int]], rhs: list[int], Z: list[int]) -> dict | None:
    m = len(rows)
    n = len(rows[0])
    AT = [[rows[i][j] % 3 for i in range(m)] for j in range(n)]
    R, pivots = f3_rref(AT)
    pivot_set = set(pivots)
    free = [c for c in range(m) if c not in pivot_set]
    if not free:
        return None
    row_for_col = {pivots[i]: i for i in range(len(pivots))}
    b = [v % 3 for v in rhs]
    # Scan kernel basis vectors; free dimension can be large, but each check is cheap.
    for f in free:
        y = [0] * m
        y[f] = 1
        for c in pivots:
            y[c] = (-R[row_for_col[c]][f]) % 3
        if any(sum(rows[i][j] * y[i] for i in range(m)) % 3 for j in range(n)):
            continue
        dot = sum(y[i] * b[i] for i in range(m)) % 3
        if dot:
            support = [{"x": int(Z[i]), "y": int(y[i])} for i in range(m) if y[i]]
            return {"dot_rhs": int(dot), "support_size": len(support), "support": support}
    return None


def origin_degree_and_dual(q: np.ndarray, kmax: int) -> dict:
    Z = [x for x in range(q.size) if int(q[x]) == 0]
    degree = None
    for K in range(0, kmax + 1):
        mons = monomials(int(round(math.log2(q.size))), K)
        rows = [[1 if (x & m) == m else 0 for m in mons] for x in Z]
        rhs = [1 if x == 0 else 0 for x in Z]
        if f3_solvable(rows, rhs):
            degree = K
            break
    dual = None
    if degree is None or degree > 0:
        # Dual against degree < origin_degree, or against kmax if none found.
        Kdual = (degree - 1) if degree is not None else kmax
        if Kdual >= 0:
            mons = monomials(int(round(math.log2(q.size))), Kdual)
            rows = [[1 if (x & m) == m else 0 for m in mons] for x in Z]
            rhs = [1 if x == 0 else 0 for x in Z]
            if not f3_solvable(rows, rhs):
                dual = f3_left_dual(rows, rhs, Z)
    return {"origin_degree": degree, "kmax": kmax, "Z_size": len(Z), "dual": dual}


def tb_mod6_nmax(d: int) -> dict:
    k = d + 1
    s = 0
    terms = []
    for i in range(1, d + 1):
        term = (d + 1 - i) * math.comb(k, i)
        terms.append({"i": i, "term": term})
        s += term
    n_lt = k + 2 * s
    return {"d": d, "k": k, "sum": s, "n_lt": n_lt, "n_max_possible": n_lt - 1, "terms": terms}


def cohen_tal_m(N: int, r: int) -> int:
    m = 0
    while True:
        S = sum((r - j) * math.comb(m, j) for j in range(0, r))
        if N <= m + S:
            return m
        m += 1
        if m > N:
            return N


def counting_budget(N: int, d: int) -> int:
    return sum(math.comb(N, j) for j in range(0, min(N, 2 * d) + 1))


def rank_plugin_table() -> list[dict]:
    rows = []
    for N in (16, 32, 64, 128, 256, 1024, 4096):
        ds = sorted(set([2, 3, 4, max(2, int(math.floor(math.log2(N))))]))
        for d in ds:
            m = cohen_tal_m(N, d)
            budget = counting_budget(N, d)
            two_m = 1 << m
            contradicts = two_m > budget
            tb = tb_mod6_nmax(d)
            rows.append(
                {
                    "N": N,
                    "d": d,
                    "cohen_tal_m": m,
                    "count_budget_2d": budget,
                    "two_to_m": two_m,
                    "cohen_tal_plus_counting_contradicts": bool(contradicts),
                    "tb_n_max": tb["n_max_possible"],
                    "tb_allows_this_N": N <= tb["n_max_possible"],
                    "log2N": math.log2(N),
                }
            )
    return rows


def slice_walsh(q: np.ndarray, F: np.ndarray) -> dict:
    indZ = (q == 0).astype(np.float64)
    hatZ = walsh_hadamard(indZ)
    max_nontriv = float(np.max(np.abs(hatZ[1:]))) if hatZ.size > 1 else 0.0
    common = ((q == 0) & (F == 0)).astype(np.float64)
    hatC = walsh_hadamard(common)
    max_c = float(np.max(np.abs(hatC[1:]))) if hatC.size > 1 else 0.0
    return {
        "Z_hat0": int(round(hatZ[0])),
        "Z_max_nontrivial_walsh": max_nontriv,
        "common_zero_count": int(round(hatC[0])),
        "common_max_nontrivial_walsh": max_c,
    }


def anf_degree_f2(values: list[int]) -> int:
    a = values[:]
    n = len(a)
    N = n.bit_length() - 1
    for i in range(N):
        bit = 1 << i
        for x in range(n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for mask, c in enumerate(a):
        if c & 1:
            deg = max(deg, popcount(mask))
    return deg


def anf_degree_f3(values: list[int]) -> int:
    a = [v % 3 for v in values]
    n = len(a)
    N = n.bit_length() - 1
    for i in range(N):
        bit = 1 << i
        for x in range(n):
            if x & bit:
                a[x] = (a[x] + 2 * a[x ^ bit]) % 3
    deg = 0
    for mask, c in enumerate(a):
        if c % 3:
            deg = max(deg, popcount(mask))
    return deg


def record_pair(fam: str, N: int) -> dict:
    qv = []
    Fv = []
    common = []
    zq = 0
    fzeros = 0
    for x in range(1 << N):
        w = popcount(x)
        if fam == "e1e4":
            q = binom_mod2(w, 1) ^ binom_mod2(w, 4)
        else:
            q = binom_mod2(w, 1) ^ binom_mod2(w, 4) ^ binom_mod2(w, 5)
        F = 0 if w % 3 == 0 else 1
        qv.append(q)
        Fv.append(F)
        if q == 0:
            zq += 1
            if F == 0:
                fzeros += 1
                common.append(x)
    rec = {
        "family": fam,
        "N": N,
        "Zq": zq,
        "common_zeros": common if len(common) <= 8 else common[:8],
        "common_count": len(common),
        "weakOR": common == [0],
        "Fzeros_on_Zq": fzeros,
        "slice_density": fzeros / zq,
        "one_third": 1.0 / 3.0,
    }
    if N <= 12:
        rec["deg_q"] = anf_degree_f2(qv)
        rec["deg_F"] = anf_degree_f3(Fv)
        rec["pair_degree"] = max(rec["deg_q"], rec["deg_F"])
    return rec


def bbr_pair(N: int) -> dict | None:
    best = None
    for a in range(0, 6):
        for b in range(0, 5):
            if a == 0 and b == 0:
                continue
            if (1 << a) * (3 ** b) <= N:
                continue
            deg_q_cap = (1 << a) - 1 if a else 0
            deg_F_cap = (3 ** b) - 1 if b else 0
            rec = {
                "a": a,
                "b": b,
                "mod_q": 1 << a,
                "mod_F": 3 ** b,
                "deg_q_cap": deg_q_cap,
                "deg_F_cap": deg_F_cap,
                "pair_deg_cap": max(deg_q_cap, deg_F_cap),
            }
            if best is None or rec["pair_deg_cap"] < best["pair_deg_cap"]:
                best = rec
    if best is None:
        return None
    common = []
    zq = 0
    fzeros = 0
    qv = []
    Fv = []
    for x in range(1 << N):
        w = popcount(x)
        q_van = True if best["a"] == 0 else (w % best["mod_q"] == 0)
        F_van = True if best["b"] == 0 else (w % best["mod_F"] == 0)
        qv.append(0 if q_van else 1)
        Fv.append(0 if F_van else 1)
        if q_van:
            zq += 1
            if F_van:
                fzeros += 1
                common.append(x)
    best["common_count"] = len(common)
    best["weakOR"] = common == [0]
    best["Zq"] = zq
    best["Fzeros_on_Zq"] = fzeros
    best["slice_density"] = fzeros / zq
    if N <= 12:
        best["true_deg_q"] = anf_degree_f2(qv)
        best["true_deg_F"] = anf_degree_f3(Fv)
    return best


def compile_census() -> None:
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-o", str(CENSUS_BIN), str(HERE / "slice_census.c")]
    )


def run_census(fam: str, N: int) -> dict:
    return json.loads(subprocess.check_output([str(CENSUS_BIN), fam, str(N)], text=True))


def crt_indicator_check(N: int) -> dict:
    q = eval_family("e1e4", N)
    F = partners(N)["bbr3"]
    crt = {(0, 0): 0, (0, 1): 4, (0, 2): 2, (1, 0): 3, (1, 1): 1, (1, 2): 5}
    max_err = 0.0
    zeros = 0
    for x in range(1 << N):
        P = crt[(int(q[x]), int(F[x]))]
        ind = 1 if (int(q[x]) == 0 and int(F[x]) == 0) else 0
        if P == 0:
            zeros += 1
        s_re = 0.0
        s_im = 0.0
        for a in range(6):
            s_re += math.cos(2 * math.pi * a * P / 6)
            s_im += math.sin(2 * math.pi * a * P / 6)
        max_err = max(max_err, abs(s_re / 6.0 - ind), abs(s_im / 6.0))
        if (P % 6 == 0) != (ind == 1):
            die("CRT zero mismatch")
    return {"N": N, "zeros": zeros, "max_err": max_err, "identity_ok": max_err < 1e-9}


def weight_rule_e1e4(w: int) -> int:
    return binom_mod2(w, 1) ^ binom_mod2(w, 4)


def weight_rule_e1e4e5(w: int) -> int:
    # bit0 OR bit2
    return 0 if ((w & 1) == 0 and (w & 4) == 0) else 1


def main() -> None:
    compile_census()
    cert: dict = {
        "wave": "22B",
        "claim_status": "TB_Omega_logN_NOT_BROKEN",
        "tb": [tb_mod6_nmax(d) for d in range(1, 13)],
        "rank_plugin": rank_plugin_table(),
        "census": [],
        "fourier": [],
        "gowers": [],
        "origin": [],
        "bbr": [],
        "records": [],
        "crt": [],
        "closed_forms": [],
        "weight_rules": [],
    }

    families_even = ["bent", "e1e4", "e1e4e5", "e123", "bbr4", "parity"]
    families_odd = ["e1e4", "e1e4e5", "e123", "bbr4", "parity"]

    for N in range(8, 31):
        check_budget(f"census {N}")
        fams = families_even if N % 2 == 0 else families_odd
        for fam in fams:
            rec = run_census(fam, N)
            for pdata in rec["partners"].values():
                pdata["slice_sum"] = zeta_sum_from_hist(pdata["slice"])
                pdata["cube_sum"] = zeta_sum_from_hist(pdata["cube"])
            cert["census"].append(rec)
            if fam == "bent":
                expect = (1 << (N - 1)) + (1 << (N // 2 - 1))
                cert["closed_forms"].append(
                    {
                        "family": "bent",
                        "N": N,
                        "Zq": rec["Zq"],
                        "expected_Zq": expect,
                        "bias_num": rec["bias_num"],
                        "expected_bias_num": 1 << (N // 2),
                        "ok": rec["Zq"] == expect and rec["bias_num"] == (1 << (N // 2)),
                    }
                )

    # Weight-rule certificates for the record families.
    for N in range(8, 31):
        bad4 = []
        bad5 = []
        for w in range(N + 1):
            q4 = weight_rule_e1e4(w)
            q5 = weight_rule_e1e4e5(w)
            F0 = w % 3 == 0
            if q4 == 0 and F0 and w:
                bad4.append(w)
            if q5 == 0 and F0 and w:
                bad5.append(w)
        cert["weight_rules"].append(
            {
                "N": N,
                "e1e4_bad_weights": bad4,
                "e1e4e5_bad_weights": bad5,
                "e1e4_weakOR": bad4 == [],
                "e1e4e5_weakOR": bad5 == [],
            }
        )

    for N, fam in ((14, "e1e4"), (15, "e1e4"), (17, "e1e4e5"), (18, "e1e4e5"), (8, "e1e4"), (12, "e1e4e5")):
        cert["records"].append(record_pair(fam, N))

    for N in range(8, 17):
        check_budget(f"fourier {N}")
        fams = families_even if N % 2 == 0 else families_odd
        parts = partners(N)
        for fam in fams:
            q = eval_family(fam, N)
            bias_num = int(np.sum(1 - 2 * q.astype(np.int16)))
            row = {
                "family": fam,
                "N": N,
                "Zq": int(np.sum(q == 0)),
                "bias_num": bias_num,
                "partners": {},
            }
            for pname, F in parts.items():
                hist = [int(np.sum((q == 0) & (F == v))) for v in range(3)]
                row["partners"][pname] = {
                    "slice": zeta_sum_from_hist(hist),
                    "walsh": slice_walsh(q, F),
                    "Fzeros_on_Zq": hist[0],
                    "density_num": hist[0],
                    "density_den": int(np.sum(q == 0)),
                }
            cert["fourier"].append(row)

    for N in range(8, 17):
        check_budget(f"gowers {N}")
        fams = ["bent", "e1e4", "e123"] if N % 2 == 0 else ["e1e4", "e123"]
        parts = partners(N)
        for fam in fams:
            q = eval_family(fam, N)
            f2 = 1.0 - 2.0 * q.astype(np.float64)
            rec = {
                "family": fam,
                "N": N,
                "U2_fourth_pm1_q": gowers_u2_fourth_real(f2),
                "mixed_U2_fourth": {},
            }
            sign = 1 - 2 * q.astype(np.int16)
            for pname in ("pair", "bent3", "bbr3"):
                F = parts[pname]
                re = np.empty(1 << N)
                im = np.empty(1 << N)
                for x in range(1 << N):
                    ang = 2 * math.pi * int(F[x]) / 3.0
                    re[x] = float(sign[x]) * math.cos(ang)
                    im[x] = float(sign[x]) * math.sin(ang)
                fc = (re + 1j * im).reshape((2,) * N)
                hat = np.fft.fftn(fc).reshape(-1)
                rec["mixed_U2_fourth"][pname] = float(np.sum(np.abs(hat) ** 4) / (2 ** (4 * N)))
            if N <= 10:
                rec["U3_eighth_pm1_q"] = gowers_u3_eighth_pm1(f2)
            cert["gowers"].append(rec)

    for N in (8, 9, 10):
        check_budget(f"origin {N}")
        fams = families_even if N % 2 == 0 else families_odd
        for fam in fams:
            q = eval_family(fam, N)
            info = origin_degree_and_dual(q, kmax=min(N, 5))
            cert["origin"].append(
                {
                    "family": fam,
                    "N": N,
                    "Zq": info["Z_size"],
                    "origin_degree": info["origin_degree"],
                    "kmax": info["kmax"],
                    "dual": info["dual"],
                }
            )

    for N in range(8, 21):
        rec = bbr_pair(N)
        if rec is not None:
            cert["bbr"].append({"N": N, **rec})

    for N in (8, 10, 12, 14):
        cert["crt"].append(crt_indicator_check(N))

    cert["threshold"] = {
        "tb_form": "n(6,d) < (d+1) + 2*sum_{i=1}^d (d+1-i)*C(d+1,i)",
        "tb_asymptotic": "d = Omega(log N)",
        "cohen_tal_scale_for_growing_d": "m ~ N^{1/(d-1)}; at d ~ log2 N one has m = O(1)",
        "record_e1e4_max_N": 14,
        "record_e1e4e5_max_N": 17,
        "broke_omega_logN": False,
        "reason": (
            "F2 analytic rank controls F2 characters of Z(q), not F3 phases of an "
            "adversarial partner F. Weak-OR is exactly the failure of 1/3-density "
            "equidistribution of F on Z(q). Polynomial analytic/partition-rank bounds "
            "do not enlarge the Cohen-Tal subspace past the Tardos-Barrington scale "
            "d ~ log N, where that subspace has dimension O(1)."
        ),
    }

    bad = [c for c in cert["closed_forms"] if not c["ok"]]
    if bad:
        die(f"bent closed form failed: {bad[:2]}")

    CERT_PATH.write_text(json.dumps(cert, indent=2) + "\n")
    print(f"wrote {CERT_PATH} in {time.time() - T0:.2f}s")
    print("ANALYZE_OK")


if __name__ == "__main__":
    main()
