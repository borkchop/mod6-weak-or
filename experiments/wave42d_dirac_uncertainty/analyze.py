#!/usr/bin/env python3
"""Wave 42D: coupled Dirac identity, Walsh L-norms, and F3-character tests.

Writes certificates.json. Symmetric witnesses at N = 27 and N = 36 are
handled by Krawtchouk transforms, so the full cubes are never enumerated.
"""
from __future__ import annotations

import cmath
import itertools
import json
import math
import random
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
    j_min = max(0, w - (n - k))
    j_max = min(k, w)
    for j in range(j_min, j_max + 1):
        total += ((-1) ** j) * comb(k, j) * comb(n - k, w - j)
    return total


def walsh_symmetric(n: int, fw: list[int]) -> list[int]:
    """Un-normalized Walsh coefficients W_k of a symmetric function."""
    out = []
    for k in range(n + 1):
        total = 0
        for w in range(n + 1):
            if fw[w]:
                total += int(fw[w]) * krawtchouk(k, w, n)
        out.append(total)
    return out


def norms_from_symmetric_walsh(n: int, walsh_k: list[int]) -> dict:
    two_n = 1 << n
    l1 = 0.0
    l2sq = 0.0
    linf = 0.0
    sparsity = 0
    real_deg = 0
    nonzero_levels = 0
    for k, wk in enumerate(walsh_k):
        hat = abs(wk) / two_n
        mult = comb(n, k)
        l1 += mult * hat
        l2sq += mult * hat * hat
        linf = max(linf, hat)
        if wk != 0:
            sparsity += mult
            real_deg = k
            nonzero_levels += 1
    return {
        "l1": l1,
        "l2": math.sqrt(l2sq),
        "linf": linf,
        "sparsity": sparsity,
        "real_deg": real_deg,
        "nonzero_levels": nonzero_levels,
        "W0": walsh_k[0],
    }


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


def norms_from_full_walsh(vals) -> dict:
    walsh = walsh_full(vals)
    two_n = len(vals)
    hat = walsh / two_n
    abs_hat = np.abs(hat)
    nbits = int(round(math.log2(two_n)))
    real_deg = 0
    sparsity = 0
    for mask, coeff in enumerate(walsh):
        if abs(coeff) > 1e-8:
            sparsity += 1
            real_deg = max(real_deg, popcount(mask))
    return {
        "l1": float(abs_hat.sum()),
        "l2": float(math.sqrt(float((abs_hat ** 2).sum()))),
        "linf": float(abs_hat.max()),
        "sparsity": sparsity,
        "real_deg": real_deg,
        "nonzero_levels": None,
        "W0": float(walsh[0]),
        "nbits": nbits,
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


def degree_and_nnz(vals, mod: int) -> tuple[int, int]:
    anf = mobius(vals, mod)
    deg = 0
    nnz = 0
    for mask, coeff in enumerate(anf):
        if coeff != 0:
            nnz += 1
            deg = max(deg, popcount(mask))
    return deg, nnz


def boolean_lift_P(F_vals) -> list[int]:
    """{0,1} lift of P = 1 - F^2 over F3. Integer 1-F^2 equals -3 when F=2."""
    return [1 if int(v) % 3 == 0 else 0 for v in F_vals]


def even_factor(q_vals) -> list[int]:
    return [1 if int(v) % 2 == 0 else 0 for v in q_vals]


def dirac_product(q_vals, F_vals) -> list[int]:
    a = even_factor(q_vals)
    p = boolean_lift_P(F_vals)
    return [a[i] * p[i] for i in range(len(a))]


def is_weak_or_tables(q_vals, F_vals) -> bool:
    if int(q_vals[0]) != 0 or int(F_vals[0]) != 0:
        return False
    for x in range(1, len(q_vals)):
        if int(q_vals[x]) == 0 and int(F_vals[x]) == 0:
            return False
    return True


def identity_holds(q_vals, F_vals) -> bool:
    prod = dirac_product(q_vals, F_vals)
    if prod[0] != 1:
        return False
    return all(v == 0 for v in prod[1:])


def walsh_flat_error(prod) -> float:
    walsh = walsh_full(prod)
    return float(np.max(np.abs(walsh - 1.0)))


def convolution_flat_error(a_vals, p_vals) -> float:
    two_n = len(a_vals)
    hat_a = walsh_full(a_vals) / two_n
    hat_p = walsh_full(p_vals) / two_n
    target = 1.0 / two_n
    worst = 0.0
    for s in range(two_n):
        total = 0.0
        for t in range(two_n):
            total += float(hat_a[t]) * float(hat_p[s ^ t])
        worst = max(worst, abs(total - target))
    return worst


def f3_character_stats(p_vals, degree_budget: int) -> dict:
    """F3-character sums of the Boolean lift on the cube {0,1}^N."""
    n = int(round(math.log2(len(p_vals))))
    omega = cmath.exp(2j * math.pi / 3.0)
    nnz = 0
    max_support = 0
    violations = 0
    total = 3 ** n
    support_points = [x for x, v in enumerate(p_vals) if int(v) != 0]
    for code0 in range(total):
        code = code0
        alpha = []
        support_wt = 0
        for _ in range(n):
            ai = code % 3
            code //= 3
            alpha.append(ai)
            if ai:
                support_wt += 1
        acc = 0j
        for x in support_points:
            dot = 0
            xx = x
            for i in range(n):
                if xx & 1:
                    dot += alpha[i]
                xx >>= 1
            acc += omega ** (dot % 3)
        if abs(acc) > 1e-8:
            nnz += 1
            max_support = max(max_support, support_wt)
            if support_wt > degree_budget:
                violations += 1
    return {
        "N": n,
        "characters": total,
        "nnz": nnz,
        "full_support": nnz == total,
        "max_support_weight": max_support,
        "degree_budget": degree_budget,
        "low_weight_violations": violations,
        "low_weight_sparsity_holds": violations == 0 and max_support <= degree_budget,
    }


def parity_residue(n: int):
    q = [popcount(x) % 2 for x in range(1 << n)]
    F = [popcount(x) % 3 for x in range(1 << n)]
    return q, F


def two_block_n10():
    q = []
    F = []
    for x in range(1 << 10):
        wa = popcount(x & 31)
        wb = popcount(x >> 5)
        q.append((wa & 1) | (wb & 1))
        F.append((wa * wa + wb * wb) % 3)
    return q, F


def symmetric_tables(n: int, a2: list[int], a3: list[int]):
    qw = [eval_sym_weight(w, a2, 2) for w in range(n + 1)]
    Fw = [eval_sym_weight(w, a3, 3) for w in range(n + 1)]
    return qw, Fw


def symmetric_weak_or(n: int, qw: list[int], Fw: list[int]) -> tuple[bool, int]:
    if qw[0] != 0 or Fw[0] != 0:
        return False, 0
    for w in range(1, n + 1):
        if qw[w] == 0 and Fw[w] == 0:
            return False, w
    return True, -1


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


def random_poly_f2(n: int, d: int, seed: int) -> list[int]:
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


def uncertainty_row(name: str, n: int, d: int, a_norms: dict, p_norms: dict) -> dict:
    young = a_norms["l1"] * p_norms["l1"]
    linf_bound = a_norms["l1"] * p_norms["linf"]
    cs_bound = a_norms["l2"] * p_norms["l2"]
    target = 2.0 ** (-n)
    return {
        "name": name,
        "N": n,
        "d": d,
        "young_l1_product": young,
        "young_holds": young + 1e-9 >= 1.0,
        "young_slack": young - 1.0,
        "l1_linf_product": linf_bound,
        "l1_linf_target": target,
        "l1_linf_holds": linf_bound + 1e-12 >= target,
        "l2_l2_product": cs_bound,
        "l2_l2_holds": cs_bound + 1e-12 >= target,
        "a_full_walsh_support": a_norms["sparsity"] == (1 << n),
        "P_full_walsh_support": p_norms["sparsity"] == (1 << n),
        "a_real_deg": a_norms["real_deg"],
        "P_real_deg": p_norms["real_deg"],
        "real_deg_sum": a_norms["real_deg"] + p_norms["real_deg"],
        "real_deg_sum_ge_N": a_norms["real_deg"] + p_norms["real_deg"] >= n,
    }


def full_pair_report(name: str, q, F, d: int, do_convolution: bool, do_f3_char: bool) -> dict:
    n = int(round(math.log2(len(q))))
    a = even_factor(q)
    p = boolean_lift_P(F)
    prod = [a[i] * p[i] for i in range(len(a))]
    a_norms = norms_from_full_walsh(a)
    p_norms = norms_from_full_walsh(p)
    deg_q, _ = degree_and_nnz(q, 2)
    deg_F, _ = degree_and_nnz(F, 3)
    deg_a_f2, _ = degree_and_nnz(a, 2)
    deg_a_f3, _ = degree_and_nnz(a, 3)
    deg_p_f2, _ = degree_and_nnz(p, 2)
    deg_p_f3, _ = degree_and_nnz(p, 3)
    integer_minus_three = any(int(v) % 3 == 2 for v in F)
    row = {
        "name": name,
        "kind": "full_cube",
        "N": n,
        "d": d,
        "deg_q": deg_q,
        "deg_F": deg_F,
        "weak_or": is_weak_or_tables(q, F),
        "identity": identity_holds(q, F),
        "walsh_flat_err": walsh_flat_error(prod),
        "Zq": int(sum(a)),
        "ZF": int(sum(p)),
        "degF2_a": deg_a_f2,
        "degF3_a": deg_a_f3,
        "degF2_P": deg_p_f2,
        "degF3_P": deg_p_f3,
        "mixed_F3_lower": n - 2 * d,
        "mixed_F2_lower": n - deg_q,
        "a_norms": a_norms,
        "P_norms": p_norms,
        "integer_lift_takes_minus_three": integer_minus_three,
        "q_alone_walsh_flat_err": walsh_flat_error(a),
        "uncertainty": uncertainty_row(name, n, d, a_norms, p_norms),
    }
    row["mixed_F3_holds"] = row["degF3_a"] >= row["mixed_F3_lower"]
    row["mixed_F2_holds"] = row["degF2_P"] >= row["mixed_F2_lower"]
    row["degF3_P_le_2d"] = row["degF3_P"] <= 2 * d
    row["degF2_a_le_d"] = row["degF2_a"] <= d
    if do_convolution:
        row["convolution_flat_err"] = convolution_flat_error(a, p)
    if do_f3_char:
        row["f3_character_P"] = f3_character_stats(p, 2 * d)
    return row


def symmetric_pair_report(name: str, n: int, d: int, a2: list[int], a3: list[int]) -> dict:
    qw, Fw = symmetric_tables(n, a2, a3)
    weak, fail_w = symmetric_weak_or(n, qw, Fw)
    aw = [1 if q == 0 else 0 for q in qw]
    pw = [1 if f == 0 else 0 for f in Fw]
    # Coupled identity on weights: a(w) P(w) = 1 only at w = 0.
    identity = aw[0] * pw[0] == 1 and all(aw[w] * pw[w] == 0 for w in range(1, n + 1))
    walsh_a = walsh_symmetric(n, aw)
    walsh_p = walsh_symmetric(n, pw)
    walsh_delta = walsh_symmetric(n, [1] + [0] * n)
    a_norms = norms_from_symmetric_walsh(n, walsh_a)
    p_norms = norms_from_symmetric_walsh(n, walsh_p)
    delta_norms = norms_from_symmetric_walsh(n, walsh_delta)
    zq = sum(comb(n, w) for w in range(n + 1) if aw[w])
    zf = sum(comb(n, w) for w in range(n + 1) if pw[w])
    row = {
        "name": name,
        "kind": "symmetric",
        "N": n,
        "d": d,
        "a2": a2,
        "a3": a3,
        "deg_q": anf_degree_symmetric(qw, 2),
        "deg_F": anf_degree_symmetric(Fw, 3),
        "weak_or": weak,
        "fail_weight": fail_w,
        "identity": identity,
        "walsh_delta_flat": all(v == 1 for v in walsh_delta),
        "Zq": zq,
        "ZF": zf,
        "degF2_a": anf_degree_symmetric(aw, 2),
        "degF3_a": anf_degree_symmetric(aw, 3),
        "degF2_P": anf_degree_symmetric(pw, 2),
        "degF3_P": anf_degree_symmetric(pw, 3),
        "mixed_F3_lower": n - 2 * d,
        "mixed_F2_lower": n - d,
        "a_norms": a_norms,
        "P_norms": p_norms,
        "delta_norms": delta_norms,
        "integer_lift_takes_minus_three": any(f == 2 for f in Fw),
        "q_alone_walsh_flat": all(v == 1 for v in walsh_a),
        "uncertainty": uncertainty_row(name, n, d, a_norms, p_norms),
        "binom_budget_2d": sum(comb(n, k) for k in range(2 * d + 1)),
    }
    row["mixed_F3_holds"] = row["degF3_a"] >= row["mixed_F3_lower"]
    row["mixed_F2_holds"] = row["degF2_P"] >= row["mixed_F2_lower"]
    row["degF3_P_le_2d"] = row["degF3_P"] <= 2 * d
    row["degF2_a_le_d"] = row["degF2_a"] <= d
    row["naive_zero_count_vs_binom"] = {
        "Zq": zq,
        "budget": row["binom_budget_2d"],
        "Zq_exceeds_budget": zq > row["binom_budget_2d"],
        "note": "Origin-separator degree <= 2d does not bound |Z(q)| by the binomial sum.",
    }
    return row


def q_alone_control(n: int, d: int, seed: int) -> dict:
    q = random_poly_f2(n, d, seed)
    a = even_factor(q)
    p_one = [1] * (1 << n)
    prod = a[:]  # q-alone: replace P by the constant 1
    a_norms = norms_from_full_walsh(a)
    deg_a_f2, _ = degree_and_nnz(a, 2)
    return {
        "N": n,
        "d": d,
        "seed": seed,
        "degF2_a": deg_a_f2,
        "degF3_a": degree_and_nnz(a, 3)[0],
        "Zq": int(sum(a)),
        "unique_zero": int(sum(a)) == 1,
        "product_with_constant_P_is_delta": prod == [1] + [0] * ((1 << n) - 1),
        "walsh_flat_err": walsh_flat_error(prod),
        "a_l1": a_norms["l1"],
        "a_real_deg": a_norms["real_deg"],
        "constant_P_is_partner": is_weak_or_tables(q, [0] * (1 << n)),
        "identity_without_P": identity_holds(q, [0] * (1 << n)),
    }


def main() -> None:
    pairs = []

    q, F = parity_residue(5)
    pairs.append(full_pair_report("degree1_parity_residue_n5", q, F, 1, True, True))

    q, F = two_block_n10()
    pairs.append(full_pair_report("two_block_n10_d2", q, F, 2, True, True))

    pairs.append(
        symmetric_pair_report("sym_n27_d3", 27, 3, [1, 1, 1], [0, 1, 2])
    )
    pairs.append(
        symmetric_pair_report("sym_n36_d4", 36, 4, [1, 1, 1, 1], [0, 1, 1, 1])
    )

    # First failures just past the listed BBR witnesses.
    fail27 = symmetric_pair_report("sym_n28_d3_fail", 28, 3, [1, 1, 1], [0, 1, 2])
    fail36 = symmetric_pair_report("sym_n37_d4_fail", 37, 4, [1, 1, 1, 1], [0, 1, 1, 1])

    degree1 = {
        "linear_partner_n5": linear_partner_exists(5),
        "linear_partner_n6": linear_partner_exists(6),
        "linear_partner_n7": linear_partner_exists(7),
        "witness_N": 5,
        "gate_bound_6d_plus_1": 7,
        "witness_within_gate": 5 <= 6 * 1 + 1,
    }

    q_alone = [
        q_alone_control(8, 2, 1),
        q_alone_control(10, 2, 2),
        q_alone_control(10, 3, 3),
        q_alone_control(12, 2, 4),
    ]

    # Bent-like quadratic: low F2 degree, Walsh L1 growing with N.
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
    bent_row = {
        "N": n,
        "d": 2,
        "degF2_a": degree_and_nnz(a_bent, 2)[0],
        "a_l1": norms_from_full_walsh(a_bent)["l1"],
        "a_real_deg": norms_from_full_walsh(a_bent)["real_deg"],
        "two_to_d": 4,
        "l1_exceeds_two_to_d": norms_from_full_walsh(a_bent)["l1"] > 4,
    }

    kills = {
        "real_fourier_degree_of_P_equals_N": all(
            row["P_norms"]["real_deg"] == row["N"] for row in pairs
        ),
        "real_fourier_degree_of_a_equals_N": all(
            row["a_norms"]["real_deg"] == row["N"] for row in pairs
        ),
        "P_full_walsh_support_on_listed_pairs": all(
            row["P_norms"]["sparsity"] == (1 << row["N"]) for row in pairs
        ),
        "young_slack_grows_on_bbr_scale": (
            pairs[2]["uncertainty"]["young_slack"] > 10
            and pairs[3]["uncertainty"]["young_slack"]
            > pairs[2]["uncertainty"]["young_slack"]
        ),
        "f3_character_low_weight_sparsity_false_n5": (
            pairs[0]["f3_character_P"]["low_weight_sparsity_holds"] is False
        ),
        "f3_character_low_weight_sparsity_false_n10": (
            pairs[1]["f3_character_P"]["low_weight_sparsity_holds"] is False
        ),
        "low_F2_degree_does_not_cap_walsh_l1": bent_row["l1_exceeds_two_to_d"],
        "naive_binom_count_fails_on_n27": pairs[2]["naive_zero_count_vs_binom"][
            "Zq_exceeds_budget"
        ],
        "q_alone_constant_P_breaks_dirac": all(
            (not row["identity_without_P"]) and row["walsh_flat_err"] > 1e-9
            for row in q_alone
        ),
    }

    cert = {
        "verdict": "no_alpha_lt_2",
        "alpha_lt_2": False,
        "omega_log": False,
        "pairs": pairs,
        "bbr_first_failures": [
            {
                "name": fail27["name"],
                "N": fail27["N"],
                "d": fail27["d"],
                "weak_or": fail27["weak_or"],
                "fail_weight": fail27["fail_weight"],
            },
            {
                "name": fail36["name"],
                "N": fail36["N"],
                "d": fail36["d"],
                "weak_or": fail36["weak_or"],
                "fail_weight": fail36["fail_weight"],
            },
        ],
        "degree1_gate": degree1,
        "q_alone_controls": q_alone,
        "bent_quadratic_l1": bent_row,
        "kills": kills,
        "notes": {
            "identity": "delta_0(x) = ((1 + (-1)^{q(x)}) / 2) * P(x) with P the {0,1} lift of 1-F^2 over F3.",
            "boolean_lift": "Over F3, 1-F^2 is 0 or 1. As an integer, 1-F^2 equals -3 when F=2.",
            "walsh_flat": "The un-normalized Walsh transform of delta_0 is identically 1.",
            "cross_degree": "On the BBR-scale witnesses, deg_F2(a) <= d while deg_F3(a) = N, and deg_F3(P) <= 2d while deg_F2(P) is N or N-2. Real Fourier degree of both factors equals N.",
            "f3_characters": "F3 characters are not orthogonal on {0,1}^N, and low F3 degree does not confine the F3-character transform of P to support weight <= 2d.",
            "young": "||hat a||_1 ||hat P||_1 >= 1 holds on every weak-OR witness, with slack growing on the N = Theta(d^2) pairs. Low degree does not cap those L1 norms independently of N.",
            "gate_C": "Every recorded obstruction uses the product a*P or the pair (q, P). Replacing P by the constant 1 leaves a q-alone factor whose Walsh transform is not flat.",
        },
    }
    CERT.write_text(json.dumps(cert, indent=2) + "\n")
    print(f"wrote {CERT}")
    for row in pairs:
        print(
            f"{row['name']}: weak={row['weak_or']} identity={row['identity']} "
            f"degF2(a)={row['degF2_a']} degF3(P)={row['degF3_P']} "
            f"realdeg(P)={row['P_norms']['real_deg']} N={row['N']} d={row['d']}"
        )
    print("kills", json.dumps(kills, sort_keys=True))


if __name__ == "__main__":
    main()
