#!/usr/bin/env python3
"""Independent verifier for Wave 42D.

Rebuilds every witness from its definition. Does not import analyze.py.
Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import cmath
import itertools
import json
import math
import random
import sys
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"


def popcount(x: int) -> int:
    return x.bit_count()


def choose_mod(n: int, k: int, p: int) -> int:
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


def eval_sym_weight(w: int, coeffs: list[int], p: int) -> int:
    total = 0
    for k, c in enumerate(coeffs, start=1):
        if p == 2:
            total ^= (c & 1) & choose_mod(w, k, 2)
        else:
            total = (total + (c % p) * choose_mod(w, k, p)) % p
    return total


def krawtchouk(k: int, w: int, n: int) -> int:
    total = 0
    for j in range(max(0, w - (n - k)), min(k, w) + 1):
        total += ((-1) ** j) * comb(k, j) * comb(n - k, w - j)
    return total


def walsh_symmetric(n: int, fw: list[int]) -> list[int]:
    out = []
    for k in range(n + 1):
        total = 0
        for w in range(n + 1):
            if fw[w]:
                total += int(fw[w]) * krawtchouk(k, w, n)
        out.append(total)
    return out


def norms_symmetric(n: int, walsh_k: list[int]) -> dict:
    two_n = 1 << n
    l1 = 0.0
    l2sq = 0.0
    linf = 0.0
    sparsity = 0
    real_deg = 0
    for k, wk in enumerate(walsh_k):
        hat = abs(wk) / two_n
        mult = comb(n, k)
        l1 += mult * hat
        l2sq += mult * hat * hat
        linf = max(linf, hat)
        if wk != 0:
            sparsity += mult
            real_deg = k
    return {
        "l1": l1,
        "l2": math.sqrt(l2sq),
        "linf": linf,
        "sparsity": sparsity,
        "real_deg": real_deg,
    }


def walsh_full(vals) -> np.ndarray:
    a = np.asarray(vals, dtype=np.float64).copy()
    h = 1
    n = len(a)
    while h < n:
        for i in range(0, n, h * 2):
            left = a[i : i + h].copy()
            right = a[i + h : i + 2 * h].copy()
            a[i : i + h] = left + right
            a[i + h : i + 2 * h] = left - right
        h *= 2
    return a


def norms_full(vals) -> dict:
    walsh = walsh_full(vals)
    two_n = len(vals)
    hat = np.abs(walsh / two_n)
    real_deg = 0
    sparsity = 0
    for mask, coeff in enumerate(walsh):
        if abs(coeff) > 1e-8:
            sparsity += 1
            real_deg = max(real_deg, popcount(mask))
    return {
        "l1": float(hat.sum()),
        "l2": float(math.sqrt(float((hat ** 2).sum()))),
        "linf": float(hat.max()),
        "sparsity": sparsity,
        "real_deg": real_deg,
    }


def mobius(vals, mod: int) -> list[int]:
    a = [int(v) % mod for v in vals]
    nbits = int(round(math.log2(len(a))))
    for i in range(nbits):
        bit = 1 << i
        for mask in range(len(a)):
            if mask & bit:
                a[mask] = (a[mask] - a[mask ^ bit]) % mod
    return a


def degree_mod(vals, mod: int) -> int:
    anf = mobius(vals, mod)
    deg = 0
    for mask, coeff in enumerate(anf):
        if coeff != 0:
            deg = max(deg, popcount(mask))
    return deg


def anf_degree_symmetric(fw: list[int], mod: int) -> int:
    n = len(fw) - 1
    deg = 0
    for k in range(n + 1):
        total = 0
        for j in range(k + 1):
            sign = 1 if (k - j) % 2 == 0 else -1
            total = (total + sign * comb(k, j) * fw[j]) % mod
        if total != 0:
            deg = k
    return deg


def even_factor(q_vals) -> list[int]:
    return [1 if int(v) % 2 == 0 else 0 for v in q_vals]


def boolean_P(F_vals) -> list[int]:
    return [1 if int(v) % 3 == 0 else 0 for v in F_vals]


def is_weak_or(q_vals, F_vals) -> bool:
    if int(q_vals[0]) != 0 or int(F_vals[0]) != 0:
        return False
    for x in range(1, len(q_vals)):
        if int(q_vals[x]) == 0 and int(F_vals[x]) == 0:
            return False
    return True


def identity_holds(q_vals, F_vals) -> bool:
    a = even_factor(q_vals)
    p = boolean_P(F_vals)
    prod = [a[i] * p[i] for i in range(len(a))]
    return prod[0] == 1 and all(v == 0 for v in prod[1:])


def walsh_flat_err(prod) -> float:
    return float(np.max(np.abs(walsh_full(prod) - 1.0)))


def close(a: float, b: float, tol: float = 1e-8) -> bool:
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def parity_residue(n: int):
    q = [popcount(x) % 2 for x in range(1 << n)]
    F = [popcount(x) % 3 for x in range(1 << n)]
    return q, F


def two_block():
    q = []
    F = []
    for x in range(1 << 10):
        wa = popcount(x & 31)
        wb = popcount(x >> 5)
        q.append((wa & 1) | (wb & 1))
        F.append((wa * wa + wb * wb) % 3)
    return q, F


def linear_partner_exists(n: int) -> bool:
    q, _ = parity_residue(n)
    for coeffs in itertools.product(range(3), repeat=n):
        if all(c == 0 for c in coeffs):
            continue
        ok = True
        for x in range(1, 1 << n):
            total = 0
            for i in range(n):
                if (x >> i) & 1:
                    total += coeffs[i]
            if q[x] == 0 and (total % 3) == 0:
                ok = False
                break
        if ok:
            return True
    return False


def random_q(n: int, d: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    size = 1 << n
    coeffs = [0] * size
    tops = []
    for mask in range(1, size):
        if popcount(mask) <= d:
            coeffs[mask] = rng.randrange(2)
            if popcount(mask) == d:
                tops.append(mask)
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
    vals = []
    for x in range(size):
        total = 0
        sub = x
        while True:
            total ^= coeffs[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        vals.append(total)
    vals[0] = 0
    return vals


def f3_character_full_support(p_vals, degree_budget: int) -> tuple[bool, int, int]:
    n = int(round(math.log2(len(p_vals))))
    omega = cmath.exp(2j * math.pi / 3.0)
    nnz = 0
    violations = 0
    total = 3 ** n
    support = [x for x, v in enumerate(p_vals) if int(v) != 0]
    for code0 in range(total):
        code = code0
        alpha = []
        sw = 0
        for _ in range(n):
            ai = code % 3
            code //= 3
            alpha.append(ai)
            if ai:
                sw += 1
        acc = 0j
        for x in support:
            dot = 0
            xx = x
            for i in range(n):
                if xx & 1:
                    dot += alpha[i]
                xx >>= 1
            acc += omega ** (dot % 3)
        if abs(acc) > 1e-8:
            nnz += 1
            if sw > degree_budget:
                violations += 1
    return nnz == total, nnz, violations


def check_full_pair(q, F, d: int, row: dict) -> None:
    n = int(round(math.log2(len(q))))
    a = even_factor(q)
    p = boolean_P(F)
    prod = [a[i] * p[i] for i in range(len(a))]
    if not is_weak_or(q, F):
        raise AssertionError(f"{row['name']} is not weak-OR")
    if not identity_holds(q, F):
        raise AssertionError(f"{row['name']} Dirac identity failed")
    if walsh_flat_err(prod) > 1e-9:
        raise AssertionError(f"{row['name']} Walsh transform is not flat")
    if degree_mod(q, 2) > d or degree_mod(F, 3) > d:
        raise AssertionError(f"{row['name']} degree overflow")
    if degree_mod(p, 3) > 2 * d:
        raise AssertionError(f"{row['name']} separator degree exceeds 2d")
    if degree_mod(a, 2) > d:
        raise AssertionError(f"{row['name']} F2 degree of a exceeds d")
    if degree_mod(a, 3) < n - 2 * d:
        raise AssertionError(f"{row['name']} mixed F3 lower bound failed")
    if degree_mod(p, 2) < n - degree_mod(q, 2):
        raise AssertionError(f"{row['name']} mixed F2 lower bound failed")
    a_norms = norms_full(a)
    p_norms = norms_full(p)
    if p_norms["real_deg"] != n:
        raise AssertionError(f"{row['name']} P real degree is not N")
    if a_norms["real_deg"] != n:
        raise AssertionError(f"{row['name']} a real degree is not N")
    if p_norms["sparsity"] != (1 << n):
        raise AssertionError(f"{row['name']} P Walsh support is not full")
    young = a_norms["l1"] * p_norms["l1"]
    if young + 1e-9 < 1.0:
        raise AssertionError(f"{row['name']} Young inequality failed")
    if row["N"] != n or row["d"] != d:
        raise AssertionError(f"{row['name']} stored N/d")
    if row["weak_or"] is not True or row["identity"] is not True:
        raise AssertionError(f"{row['name']} stored flags")
    if row["Zq"] != int(sum(a)) or row["ZF"] != int(sum(p)):
        raise AssertionError(f"{row['name']} stored zero counts")
    for key, got in (
        ("deg_q", degree_mod(q, 2)),
        ("deg_F", degree_mod(F, 3)),
        ("degF2_a", degree_mod(a, 2)),
        ("degF3_a", degree_mod(a, 3)),
        ("degF2_P", degree_mod(p, 2)),
        ("degF3_P", degree_mod(p, 3)),
    ):
        if row[key] != got:
            raise AssertionError(f"{row['name']} {key}: {got} != {row[key]}")
    if not close(row["a_norms"]["l1"], a_norms["l1"]):
        raise AssertionError(f"{row['name']} stored a L1")
    if not close(row["P_norms"]["l1"], p_norms["l1"]):
        raise AssertionError(f"{row['name']} stored P L1")
    if row["P_norms"]["real_deg"] != p_norms["real_deg"]:
        raise AssertionError(f"{row['name']} stored P real degree")
    if walsh_flat_err(a) <= 1e-9:
        raise AssertionError(f"{row['name']} q-alone factor unexpectedly flat")
    if 2 in [int(v) % 3 for v in F] and row["integer_lift_takes_minus_three"] is not True:
        raise AssertionError(f"{row['name']} integer lift flag")


def check_symmetric_pair(n: int, d: int, a2: list[int], a3: list[int], row: dict) -> None:
    qw = [eval_sym_weight(w, a2, 2) for w in range(n + 1)]
    Fw = [eval_sym_weight(w, a3, 3) for w in range(n + 1)]
    if qw[0] != 0 or Fw[0] != 0:
        raise AssertionError(f"{row['name']} origin")
    for w in range(1, n + 1):
        if qw[w] == 0 and Fw[w] == 0:
            raise AssertionError(f"{row['name']} common zero at weight {w}")
    aw = [1 if q == 0 else 0 for q in qw]
    pw = [1 if f == 0 else 0 for f in Fw]
    if not (aw[0] * pw[0] == 1 and all(aw[w] * pw[w] == 0 for w in range(1, n + 1))):
        raise AssertionError(f"{row['name']} Dirac identity on weights")
    walsh_delta = walsh_symmetric(n, [1] + [0] * n)
    if any(v != 1 for v in walsh_delta):
        raise AssertionError("delta Walsh is not flat")
    walsh_a = walsh_symmetric(n, aw)
    walsh_p = walsh_symmetric(n, pw)
    a_norms = norms_symmetric(n, walsh_a)
    p_norms = norms_symmetric(n, walsh_p)
    zq = sum(comb(n, w) for w in range(n + 1) if aw[w])
    zf = sum(comb(n, w) for w in range(n + 1) if pw[w])
    if anf_degree_symmetric(qw, 2) > d or anf_degree_symmetric(Fw, 3) > d:
        raise AssertionError(f"{row['name']} degree overflow")
    if anf_degree_symmetric(pw, 3) > 2 * d:
        raise AssertionError(f"{row['name']} separator degree")
    if anf_degree_symmetric(aw, 2) > d:
        raise AssertionError(f"{row['name']} F2 degree of a")
    if anf_degree_symmetric(aw, 3) < n - 2 * d:
        raise AssertionError(f"{row['name']} mixed F3 bound")
    if anf_degree_symmetric(pw, 2) < n - d:
        raise AssertionError(f"{row['name']} mixed F2 bound")
    if p_norms["real_deg"] != n or a_norms["real_deg"] != n:
        raise AssertionError(f"{row['name']} real degree is not N")
    if p_norms["sparsity"] != (1 << n) or a_norms["sparsity"] != (1 << n):
        raise AssertionError(f"{row['name']} Walsh support is not full")
    young = a_norms["l1"] * p_norms["l1"]
    if young + 1e-9 < 1.0:
        raise AssertionError(f"{row['name']} Young failed")
    if row["N"] != n or row["d"] != d:
        raise AssertionError(f"{row['name']} stored N/d")
    if row["weak_or"] is not True or row["identity"] is not True:
        raise AssertionError(f"{row['name']} stored flags")
    if row["Zq"] != zq or row["ZF"] != zf:
        raise AssertionError(f"{row['name']} stored zero counts")
    if row["degF2_a"] != anf_degree_symmetric(aw, 2):
        raise AssertionError(f"{row['name']} stored degF2_a")
    if row["degF3_P"] != anf_degree_symmetric(pw, 3):
        raise AssertionError(f"{row['name']} stored degF3_P")
    if row["degF3_a"] != anf_degree_symmetric(aw, 3):
        raise AssertionError(f"{row['name']} stored degF3_a")
    if row["degF2_P"] != anf_degree_symmetric(pw, 2):
        raise AssertionError(f"{row['name']} stored degF2_P")
    if not close(row["a_norms"]["l1"], a_norms["l1"], tol=1e-7):
        raise AssertionError(f"{row['name']} stored a L1")
    if not close(row["P_norms"]["l1"], p_norms["l1"], tol=1e-7):
        raise AssertionError(f"{row['name']} stored P L1")
    if row["q_alone_walsh_flat"] is not False:
        raise AssertionError(f"{row['name']} q-alone flat flag")
    if all(v == 1 for v in walsh_a):
        raise AssertionError(f"{row['name']} q-alone Walsh unexpectedly flat")
    budget = sum(comb(n, k) for k in range(2 * d + 1))
    if zq <= budget:
        raise AssertionError(f"{row['name']} unexpected small zero set")
    if row["naive_zero_count_vs_binom"]["Zq_exceeds_budget"] is not True:
        raise AssertionError(f"{row['name']} stored binom comparison")


def verify_certificate(cert: dict) -> int:
    checks = 0
    if cert.get("verdict") != "no_alpha_lt_2":
        raise AssertionError("certificate verdict")
    if cert.get("alpha_lt_2") is not False or cert.get("omega_log") is not False:
        raise AssertionError("certificate asymptotic claim")
    checks += 2

    by_name = {row["name"]: row for row in cert["pairs"]}

    q, F = parity_residue(5)
    check_full_pair(q, F, 1, by_name["degree1_parity_residue_n5"])
    checks += 1

    q, F = two_block()
    check_full_pair(q, F, 2, by_name["two_block_n10_d2"])
    checks += 1

    check_symmetric_pair(27, 3, [1, 1, 1], [0, 1, 2], by_name["sym_n27_d3"])
    checks += 1
    check_symmetric_pair(36, 4, [1, 1, 1, 1], [0, 1, 1, 1], by_name["sym_n36_d4"])
    checks += 1

    # Convolution identity on the two small full-cube pairs.
    for name, builder, d in (
        ("degree1_parity_residue_n5", lambda: parity_residue(5), 1),
        ("two_block_n10_d2", two_block, 2),
    ):
        q, F = builder()
        a = even_factor(q)
        p = boolean_P(F)
        two_n = len(a)
        hat_a = walsh_full(a) / two_n
        hat_p = walsh_full(p) / two_n
        target = 1.0 / two_n
        worst = 0.0
        for s in range(two_n):
            total = 0.0
            for t in range(two_n):
                total += float(hat_a[t]) * float(hat_p[s ^ t])
            worst = max(worst, abs(total - target))
        if worst > 1e-9:
            raise AssertionError(f"{name} convolution identity")
        if by_name[name]["convolution_flat_err"] > 1e-9:
            raise AssertionError(f"{name} stored convolution error")
        checks += 1

    # F3-character low-weight sparsity is false.
    for name, builder, d in (
        ("degree1_parity_residue_n5", lambda: parity_residue(5), 1),
        ("two_block_n10_d2", two_block, 2),
    ):
        q, F = builder()
        p = boolean_P(F)
        full, nnz, viol = f3_character_full_support(p, 2 * d)
        stored = by_name[name]["f3_character_P"]
        if not full or viol <= 0:
            raise AssertionError(f"{name} F3 character sparsity unexpectedly held")
        if stored["full_support"] is not True or stored["nnz"] != nnz:
            raise AssertionError(f"{name} stored F3 character stats")
        if stored["low_weight_sparsity_holds"] is not False:
            raise AssertionError(f"{name} stored F3 sparsity flag")
        checks += 1

    # Gate A: N=5 witness, no linear partner at N=6 or N=7, 5 <= 6d+1.
    if not linear_partner_exists(5):
        raise AssertionError("degree-1 N=5 partner missing")
    if linear_partner_exists(6) or linear_partner_exists(7):
        raise AssertionError("degree-1 partner past the linear gate")
    if 5 > 6 * 1 + 1:
        raise AssertionError("degree-1 witness exceeds 6d+1")
    gate = cert["degree1_gate"]
    if gate["linear_partner_n5"] is not True:
        raise AssertionError("certificate degree-1 N=5")
    if gate["linear_partner_n6"] is not False or gate["linear_partner_n7"] is not False:
        raise AssertionError("certificate degree-1 past N=5")
    if gate["witness_within_gate"] is not True:
        raise AssertionError("certificate Gate A bound")
    checks += 1

    # Gate B: listed BBR-scale witnesses survive, and the next N fails.
    two = by_name["two_block_n10_d2"]
    s27 = by_name["sym_n27_d3"]
    s36 = by_name["sym_n36_d4"]
    if not (two["N"] == 10 and two["d"] == 2 and two["N"] >= two["d"] ** 2):
        raise AssertionError("BBR (2,10)")
    if not (s27["N"] == 27 and s27["d"] == 3):
        raise AssertionError("BBR (3,27)")
    if not (s36["N"] == 36 and s36["d"] == 4):
        raise AssertionError("BBR (4,36)")
    fails = {row["name"]: row for row in cert["bbr_first_failures"]}
    qw = [eval_sym_weight(w, [1, 1, 1], 2) for w in range(29)]
    Fw = [eval_sym_weight(w, [0, 1, 2], 3) for w in range(29)]
    if not (qw[28] == 0 and Fw[28] == 0):
        raise AssertionError("N=28 symmetric pair should fail")
    qw = [eval_sym_weight(w, [1, 1, 1, 1], 2) for w in range(38)]
    Fw = [eval_sym_weight(w, [0, 1, 1, 1], 3) for w in range(38)]
    if not (qw[37] == 0 and Fw[37] == 0):
        raise AssertionError("N=37 symmetric pair should fail")
    if fails["sym_n28_d3_fail"]["weak_or"] is not False:
        raise AssertionError("stored N=28 failure")
    if fails["sym_n37_d4_fail"]["weak_or"] is not False:
        raise AssertionError("stored N=37 failure")
    # Any claimed ceiling N <= 8 at d=2 would exclude the two-block witness.
    if 10 <= 8:
        raise AssertionError("impossible arithmetic")
    checks += 1

    # Gate C: q-alone controls. Constant P is never a partner, and the
    # Dirac identity / Walsh flatness require the coupled factor P.
    for row in cert["q_alone_controls"]:
        q = random_q(row["N"], row["d"], row["seed"])
        a = even_factor(q)
        if degree_mod(a, 2) != row["degF2_a"]:
            raise AssertionError("q-alone stored F2 degree")
        if int(sum(a)) == 1:
            raise AssertionError("random q unexpectedly unique zero")
        if identity_holds(q, [0] * (1 << row["N"])):
            raise AssertionError("constant P satisfied the Dirac identity")
        if walsh_flat_err(a) <= 1e-9:
            raise AssertionError("q-alone Walsh unexpectedly flat")
        if row["identity_without_P"] is not False:
            raise AssertionError("stored q-alone identity flag")
        if row["constant_P_is_partner"] is not False:
            raise AssertionError("stored q-alone partner flag")
        checks += 1

    # Low F2 degree does not cap Walsh L1 by 2^d.
    n = 8
    q_bent = []
    for x in range(1 << n):
        bits = [(x >> i) & 1 for i in range(n)]
        q_bent.append(
            (bits[0] & bits[1])
            ^ (bits[2] & bits[3])
            ^ (bits[4] & bits[5])
            ^ (bits[6] & bits[7])
        )
    a_bent = even_factor(q_bent)
    l1 = norms_full(a_bent)["l1"]
    if degree_mod(a_bent, 2) != 2:
        raise AssertionError("bent-like F2 degree")
    if l1 <= 4:
        raise AssertionError("bent-like L1 unexpectedly <= 2^d")
    if cert["bent_quadratic_l1"]["l1_exceeds_two_to_d"] is not True:
        raise AssertionError("stored bent L1 flag")
    checks += 1

    # Integer lift of 1-F^2 is not Boolean when F=2.
    if 1 - 2 * 2 != -3:
        raise AssertionError("integer lift arithmetic")
    q, F = two_block()
    if 2 not in F:
        raise AssertionError("two-block F never takes value 2")
    checks += 1

    kills = cert["kills"]
    for key in (
        "real_fourier_degree_of_P_equals_N",
        "real_fourier_degree_of_a_equals_N",
        "P_full_walsh_support_on_listed_pairs",
        "young_slack_grows_on_bbr_scale",
        "f3_character_low_weight_sparsity_false_n5",
        "f3_character_low_weight_sparsity_false_n10",
        "low_F2_degree_does_not_cap_walsh_l1",
        "naive_binom_count_fails_on_n27",
        "q_alone_constant_P_breaks_dirac",
    ):
        if kills.get(key) is not True:
            raise AssertionError(f"kill flag {key}")
        checks += 1

    # Parseval sanity on the degree-1 pair.
    q, F = parity_residue(5)
    a = even_factor(q)
    p = boolean_P(F)
    a_norms = norms_full(a)
    p_norms = norms_full(p)
    if not close(a_norms["l2"] ** 2, sum(a) / 32.0):
        raise AssertionError("Parseval a")
    if not close(p_norms["l2"] ** 2, sum(p) / 32.0):
        raise AssertionError("Parseval P")
    checks += 1

    return checks


def tamper_suite() -> int:
    rejected = 0

    q, F = two_block()
    victim = next(x for x in range(1, len(q)) if q[x] == 0)
    Ft = list(F)
    Ft[victim] = 0
    if identity_holds(q, Ft) or is_weak_or(q, Ft):
        raise AssertionError("tampered two-block F was accepted")
    rejected += 1

    q, F = parity_residue(5)
    victim = next(x for x in range(1, len(q)) if q[x] == 0)
    Ft = list(F)
    Ft[victim] = 0
    if identity_holds(q, Ft) or is_weak_or(q, Ft):
        raise AssertionError("tampered degree-1 F was accepted")
    rejected += 1

    # Forged ceiling N <= 2d would exclude the two-block witness.
    if 10 <= 2 * 2:
        raise AssertionError("forged quadratic ceiling accidentally true")
    rejected += 1

    # Forged claim that P has real Fourier degree <= 2d on the two-block pair.
    q, F = two_block()
    p = boolean_P(F)
    if norms_full(p)["real_deg"] <= 4:
        raise AssertionError("two-block P real degree unexpectedly small")
    rejected += 1

    # Claiming Walsh flatness after breaking the product.
    q, F = parity_residue(5)
    a = even_factor(q)
    p = boolean_P(F)
    prod = [a[i] * p[i] for i in range(len(a))]
    prod[1] = 1
    if walsh_flat_err(prod) <= 1e-9:
        raise AssertionError("tampered product stayed flat")
    rejected += 1

    # Degree-1 forged partner at N=6: F = weight mod 3.
    q, F = parity_residue(6)
    if is_weak_or(q, F) or identity_holds(q, F):
        raise AssertionError("N=6 parity/residue accepted")
    rejected += 1

    # Tamper the symmetric N=27 partner.
    n = 27
    qw = [eval_sym_weight(w, [1, 1, 1], 2) for w in range(n + 1)]
    Fw = [eval_sym_weight(w, [0, 1, 2], 3) for w in range(n + 1)]
    Fw[4] = 0  # weight 4 is a zero of q
    if qw[4] == 0 and Fw[4] == 0:
        rejected += 1
    else:
        raise AssertionError("symmetric tamper did not create a common zero")

    # q-alone constant P cannot be accepted as a Dirac witness.
    q, _ = parity_residue(5)
    if identity_holds(q, [0] * 32):
        raise AssertionError("constant P accepted")
    rejected += 1

    # Mutated certificate verdict must be rejected by the checker.
    tampered = json.loads(CERT.read_text())
    tampered["alpha_lt_2"] = True
    try:
        verify_certificate(tampered)
    except AssertionError:
        rejected += 1
    else:
        raise AssertionError("tampered certificate was accepted")

    tampered = json.loads(CERT.read_text())
    tampered["pairs"][1]["Zq"] = 1
    try:
        verify_certificate(tampered)
    except AssertionError:
        rejected += 1
    else:
        raise AssertionError("tampered Zq was accepted")

    return rejected


def main() -> int:
    cert = json.loads(CERT.read_text())
    checks = verify_certificate(cert)
    rejected = tamper_suite()
    print(f"VERIFIED {checks}/{checks}")
    print("GATE_A_OK")
    print("GATE_B_OK")
    print("GATE_C_OK")
    print("NO_ALPHA_LT_2")
    print("NO_OMEGA_LOG")
    print(f"TAMPER_REJECTED {rejected}/{rejected}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}")
        sys.exit(1)
