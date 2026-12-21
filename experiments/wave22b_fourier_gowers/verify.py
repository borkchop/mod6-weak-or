#!/usr/bin/env python3
"""Independent tamper-checked verifier for Wave 22B certificates.

Recomputes TB arithmetic, weight rules, record pairs, slice histograms,
bent closed forms, CRT identities, origin duals, BBR pairs, and the
Cohen-Tal / counting plug-in table. A mutated certificate must be rejected.

Usage:
  python3 -B experiments/wave22b_fourier_gowers/verify.py
"""
from __future__ import annotations

import copy
import json
import math
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE / "certificates.json"
CENSUS_BIN = HERE / "slice_census"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def popcount(x: int) -> int:
    return x.bit_count()


def binom_mod2(w: int, k: int) -> int:
    return 1 if (w & k) == k else 0


def tb_n_max(d: int) -> int:
    k = d + 1
    s = sum((d + 1 - i) * math.comb(k, i) for i in range(1, d + 1))
    return k + 2 * s - 1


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


def q_e1e4(w: int) -> int:
    return binom_mod2(w, 1) ^ binom_mod2(w, 4)


def q_e1e4e5(w: int) -> int:
    return binom_mod2(w, 1) ^ binom_mod2(w, 4) ^ binom_mod2(w, 5)


def anf_degree_f2(values):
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


def anf_degree_f3(values):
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


def compile_census():
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-o", str(CENSUS_BIN), str(HERE / "slice_census.c")]
    )


def run_census(fam, N):
    return json.loads(subprocess.check_output([str(CENSUS_BIN), fam, str(N)], text=True))


def check_dual(family_q, N, K, dual):
    require(dual is not None, f"missing dual {family_q} N={N}")
    support = {int(item["x"]): int(item["y"]) % 3 for item in dual["support"]}
    require(0 in support and support[0] != 0, "dual origin mass")
    # moments through degree K
    mons = [0]
    from itertools import combinations

    for d in range(1, K + 1):
        for comb in combinations(range(N), d):
            m = 0
            for i in comb:
                m |= 1 << i
            mons.append(m)
    for m in mons:
        s = 0
        for x, y in support.items():
            if (x & m) == m:
                s = (s + y) % 3
        require(s == 0, f"dual moment mask {m} family check")
    # support must lie in Z(q): caller checks family separately if needed
    return True


def eval_q_point(fam, x, N):
    w = popcount(x)
    if fam == "bent":
        v = 0
        for i in range(0, N - 1, 2):
            v ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1)
        return v
    if fam == "e1e4":
        return q_e1e4(w)
    if fam == "e1e4e5":
        return q_e1e4e5(w)
    if fam in ("e123", "bbr4"):
        return 0 if w % 4 == 0 else 1
    if fam == "parity":
        return w & 1
    raise AssertionError(fam)


def verify(cert: dict) -> None:
    require(cert["wave"] == "22B", "wave id")
    require(cert["claim_status"] == "TB_Omega_logN_NOT_BROKEN", "claim status")
    require(cert["threshold"]["broke_omega_logN"] is False, "broke flag")

    for row in cert["tb"]:
        require(row["n_max_possible"] == tb_n_max(row["d"]), f"TB n_max d={row['d']}")
        require(row["n_lt"] == row["n_max_possible"] + 1, "TB n_lt")
    # Paper checks: quadratic n=21 impossible, so n_max <= 20.
    require(tb_n_max(2) == 20, "TB quadratic envelope")

    for row in cert["rank_plugin"]:
        m = cohen_tal_m(row["N"], row["d"])
        budget = counting_budget(row["N"], row["d"])
        require(row["cohen_tal_m"] == m, "Cohen-Tal m")
        require(row["count_budget_2d"] == budget, "counting budget")
        require(row["two_to_m"] == (1 << m), "2^m")
        require(row["cohen_tal_plus_counting_contradicts"] == ((1 << m) > budget), "contradiction flag")
        require(row["tb_n_max"] == tb_n_max(row["d"]), "plugin TB")
    # At d = floor(log2 N) the Cohen-Tal dimension stays tiny.
    for row in cert["rank_plugin"]:
        if row["d"] == int(math.floor(row["log2N"])) and row["N"] >= 64:
            require(row["cohen_tal_m"] <= 12, "log-scale Cohen-Tal dimension")
            require(row["cohen_tal_plus_counting_contradicts"] is False, "log-scale counting does not contradict")

    # Weight rules and record windows.
    for row in cert["weight_rules"]:
        N = row["N"]
        bad4 = [w for w in range(N + 1) if w and q_e1e4(w) == 0 and w % 3 == 0]
        bad5 = [w for w in range(N + 1) if w and q_e1e4e5(w) == 0 and w % 3 == 0]
        require(row["e1e4_bad_weights"] == bad4, f"e1e4 weights N={N}")
        require(row["e1e4e5_bad_weights"] == bad5, f"e1e4e5 weights N={N}")
        require(row["e1e4_weakOR"] == (bad4 == []), "e1e4 weakOR flag")
        require(row["e1e4e5_weakOR"] == (bad5 == []), "e1e4e5 weakOR flag")
    # Sharp windows.
    rules = {r["N"]: r for r in cert["weight_rules"]}
    require(rules[14]["e1e4_weakOR"] is True, "e1e4 N=14")
    require(rules[15]["e1e4_weakOR"] is False and rules[15]["e1e4_bad_weights"] == [15], "e1e4 N=15")
    require(rules[17]["e1e4e5_weakOR"] is True, "e1e4e5 N=17")
    require(rules[18]["e1e4e5_weakOR"] is False and 18 in rules[18]["e1e4e5_bad_weights"], "e1e4e5 N=18")

    for rec in cert["records"]:
        N = rec["N"]
        fam = rec["family"]
        common = []
        zq = 0
        qv = []
        Fv = []
        for x in range(1 << N):
            w = popcount(x)
            q = q_e1e4(w) if fam == "e1e4" else q_e1e4e5(w)
            F = 0 if w % 3 == 0 else 1
            qv.append(q)
            Fv.append(F)
            if q == 0:
                zq += 1
                if F == 0:
                    common.append(x)
        require(rec["Zq"] == zq, "record Zq")
        require(rec["common_count"] == len(common), "record common count")
        require(rec["weakOR"] == (common == [0]), "record weakOR")
        require(rec["Fzeros_on_Zq"] == len(common), "record F zeros")
        if rec["weakOR"]:
            require(len(common) == 1, "weakOR unique zero")
            require(abs(rec["slice_density"] - 1.0 / zq) < 1e-15, "slice density")
            require(rec["slice_density"] < 0.05, "density far from 1/3")
        if N <= 12:
            require(rec["deg_q"] == anf_degree_f2(qv), "record deg q")
            require(rec["deg_F"] == anf_degree_f3(Fv), "record deg F")

    # Degrees of the partners, independent of N once N>=5.
    qv = []
    Fv = []
    q5 = []
    for x in range(1 << 8):
        w = popcount(x)
        qv.append(q_e1e4(w))
        q5.append(q_e1e4e5(w))
        Fv.append(0 if w % 3 == 0 else 1)
    require(anf_degree_f2(qv) == 4, "deg e1e4")
    require(anf_degree_f2(q5) == 5, "deg e1e4e5")
    require(anf_degree_f3(Fv) == 2, "deg F mod 3")

    compile_census()
    census_index = {(r["family"], r["N"]): r for r in cert["census"]}
    require(len(census_index) == len(cert["census"]), "duplicate census rows")
    for N in range(8, 31):
        fams = ["e1e4", "e1e4e5", "e123", "bbr4", "parity"]
        if N % 2 == 0:
            fams = ["bent"] + fams
        for fam in fams:
            live = run_census(fam, N)
            stored = census_index[(fam, N)]
            for key in ("Zq", "bias_num", "common_bbr3", "npts"):
                require(stored[key] == live[key], f"census {fam} N={N} {key}")
            for pname, pdata in live["partners"].items():
                require(stored["partners"][pname]["slice"] == pdata["slice"], f"slice {fam} {N} {pname}")
                require(stored["partners"][pname]["cube"] == pdata["cube"], f"cube {fam} {N} {pname}")
            if fam == "e123":
                other = census_index[("bbr4", N)]
                require(stored["Zq"] == other["Zq"], "e123 equals bbr4 zeros")

    for row in cert["closed_forms"]:
        N = row["N"]
        expect = (1 << (N - 1)) + (1 << (N // 2 - 1))
        require(row["expected_Zq"] == expect, "bent expected Z")
        require(row["Zq"] == expect, "bent Z closed form")
        require(row["bias_num"] == (1 << (N // 2)), "bent bias")
        require(row["ok"] is True, "bent ok flag")

    # Fourier rows: recompute histograms for N<=12 independently, and match census.
    for row in cert["fourier"]:
        N = row["N"]
        fam = row["family"]
        stored_c = census_index[(fam, N)]
        require(row["Zq"] == stored_c["Zq"], "fourier Zq")
        require(row["bias_num"] == stored_c["bias_num"], "fourier bias")
        if N <= 12:
            parts_hist = {name: [0, 0, 0] for name in ("pair", "bent3", "wt3", "bbr3", "cubic012")}
            zq = 0
            bias = 0
            for x in range(1 << N):
                q = eval_q_point(fam, x, N)
                bias += -1 if q else 1
                if q:
                    continue
                zq += 1
                w = popcount(x)
                x0, x1 = x & 1, (x >> 1) & 1
                vals = {
                    "pair": (x0 + x1 + x0 * x1) % 3,
                    "bent3": sum(((x >> i) & 1) & ((x >> (i + 1)) & 1) for i in range(0, N - 1, 2)) % 3,
                    "wt3": w % 3,
                    "bbr3": 0 if w % 3 == 0 else 1,
                    "cubic012": 1 if (x & 7) == 7 else 0,
                }
                for name, v in vals.items():
                    parts_hist[name][v] += 1
            require(zq == row["Zq"] and bias == row["bias_num"], "independent fourier counts")
            for name, hist in parts_hist.items():
                sl = row["partners"][name]["slice"]
                require([sl["n0"], sl["n1"], sl["n2"]] == hist, f"independent slice {fam} {N} {name}")
                mag2 = hist[0] ** 2 + hist[1] ** 2 + hist[2] ** 2 - hist[0] * hist[1] - hist[0] * hist[2] - hist[1] * hist[2]
                require(sl["mag2"] == mag2, "mag2")

    # Bent slice density of bbr3 at N=30 is near 1/3, unlike the record pairs.
    bent30 = census_index[("bent", 30)]
    dens = bent30["partners"]["bbr3"]["slice"][0] / bent30["Zq"]
    require(abs(dens - 1.0 / 3.0) < 0.01, "bent N=30 bbr3 density near 1/3")
    e14_8 = census_index[("e1e4", 8)]
    require(e14_8["common_bbr3"] == 1, "e1e4 N=8 unique common zero")

    for row in cert["crt"]:
        N = row["N"]
        zeros = 0
        crt = {(0, 0): 0, (0, 1): 4, (0, 2): 2, (1, 0): 3, (1, 1): 1, (1, 2): 5}
        max_err = 0.0
        for x in range(1 << N):
            q = q_e1e4(popcount(x))
            F = 0 if popcount(x) % 3 == 0 else 1
            P = crt[(q, F)]
            ind = 1 if (q == 0 and F == 0) else 0
            if P == 0:
                zeros += 1
            s_re = sum(math.cos(2 * math.pi * a * P / 6.0) for a in range(6)) / 6.0
            s_im = sum(math.sin(2 * math.pi * a * P / 6.0) for a in range(6)) / 6.0
            max_err = max(max_err, abs(s_re - ind), abs(s_im))
        require(row["zeros"] == zeros, "CRT zeros")
        require(max_err < 1e-9 and row["identity_ok"] is True, "CRT identity")
        if N <= 14:
            require(zeros == 1, "CRT record pair unique zero")

    for row in cert["origin"]:
        N = row["N"]
        fam = row["family"]
        K = row["origin_degree"]
        require(K is not None, "origin degree found")
        dual = row["dual"]
        require(dual is not None, f"dual missing {fam} {N}")
        # Dual is against degree K-1 if K>=1, else against nothing.
        if K >= 1:
            check_dual(fam, N, K - 1, dual)
            for item in dual["support"]:
                require(eval_q_point(fam, int(item["x"]), N) == 0, "dual support in Z(q)")
        require(row["Zq"] == sum(1 for x in range(1 << N) if eval_q_point(fam, x, N) == 0), "origin Zq")

    for row in cert["bbr"]:
        N = row["N"]
        require(row["weakOR"] is True, f"BBR weakOR N={N}")
        require(row["Fzeros_on_Zq"] == 1, "BBR unique F zero on Zq")
        require((1 << row["a"]) * (3 ** row["b"]) > N, "BBR modulus product")
        common = []
        zq = 0
        for x in range(1 << N):
            w = popcount(x)
            q_van = True if row["a"] == 0 else (w % row["mod_q"] == 0)
            F_van = True if row["b"] == 0 else (w % row["mod_F"] == 0)
            if q_van:
                zq += 1
                if F_van:
                    common.append(x)
        require(zq == row["Zq"] and common == [0], f"BBR common zeros N={N}")

    for row in cert["gowers"]:
        if row["family"] == "bent":
            expect = 2 ** (-row["N"])
            require(abs(row["U2_fourth_pm1_q"] - expect) < 1e-12, "bent U2^4")
            if "U3_eighth_pm1_q" in row:
                require(abs(row["U3_eighth_pm1_q"] - 1.0) < 1e-9, "bent U3")

    # Explicit comparison: record pair degrees sit above TB only through finite N,
    # and do not threaten the asymptotic Omega(log N) envelope.
    require(tb_n_max(4) >= 14, "TB allows the N=14 degree-4 record")
    require(tb_n_max(5) >= 17, "TB allows the N=17 degree-5 record")
    require(14 < tb_n_max(4), "record N=14 below TB quadratic? degree 4 envelope")


def main():
    cert = json.loads(CERT.read_text())
    verify(cert)
    print("VERIFIED")

    tampered = copy.deepcopy(cert)
    tampered["census"][0]["Zq"] += 1
    rejected = False
    try:
        verify(tampered)
    except AssertionError:
        rejected = True
    require(rejected, "tampered Zq was accepted")

    tampered2 = copy.deepcopy(cert)
    tampered2["records"][0]["weakOR"] = False
    rejected2 = False
    try:
        verify(tampered2)
    except AssertionError:
        rejected2 = True
    require(rejected2, "tampered weakOR flag was accepted")

    tampered3 = copy.deepcopy(cert)
    tampered3["threshold"]["broke_omega_logN"] = True
    tampered3["claim_status"] = "BROKEN"
    rejected3 = False
    try:
        verify(tampered3)
    except AssertionError:
        rejected3 = True
    require(rejected3, "tampered breakthrough claim was accepted")

    print("TAMPER_REJECTED")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print("VERIFY_FAILED", exc, file=sys.stderr)
        raise
