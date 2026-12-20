#!/usr/bin/env python3
"""Family 3: finite-field trace / norm / Dickson constructions.

A single field embedding of m Boolean bits has N = m. Beating N_sym(d)
therefore requires m > N_sym(d). For d >= 3, N_sym(d) >= 27, so the
exhaustive m <= 12 scan cannot beat BBR even if a pair exists; the scan
still records the largest structured pair found. For d = 2, N_sym = 8,
so m = 9..12 is a genuine beat window.
"""
from __future__ import annotations

import argparse
import time
from math import comb

import numpy as np

from common import (
    ART,
    N_SYM,
    WIT,
    Timeout,
    arm_alarm,
    common_zero_full,
    degree_f2,
    degree_f3,
    disarm_alarm,
    dump_json,
    mobius_f2,
    mobius_f3,
)

PRIM = {
    2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011,
    7: 0b10000011, 8: 0b100011101, 9: 0b1000010001, 10: 0b10000001001,
    11: 0b100000000101, 12: 0b1000001010011,
}


def gf_mul(a, b, m, prim):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= prim
    return res


def gf_pow(a, e, m, prim):
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, m, prim)
        a = gf_mul(a, a, m, prim)
        e >>= 1
    return r


def gf_trace(a, m, prim):
    t = 0
    x = a
    for _ in range(m):
        t ^= x & 1
        x = gf_mul(x, x, m, prim)
    return t & 1


def trace_values(m, terms):
    prim = PRIM[m]
    q = np.zeros(1 << m, dtype=np.uint8)
    for x in range(1 << m):
        acc = 0
        for coeff, expn in terms:
            if coeff & 1:
                pw = 1 if x == 0 and expn == 0 else (0 if x == 0 else gf_pow(x, expn, m, prim))
                acc ^= pw
        q[x] = gf_trace(acc, m, prim)
    return q


def dickson_f2(m, n, a=1):
    prim = PRIM[m]
    q = np.zeros(1 << m, dtype=np.uint8)
    for x in range(1 << m):
        if n == 0:
            val = 0
        elif n == 1:
            val = x
        else:
            d0, d1 = 0, x
            for _ in range(2, n + 1):
                xd1 = gf_mul(x, d1, m, prim)
                ad0 = d0 if a else 0
                d0, d1 = d1, xd1 ^ ad0
            val = d1
        q[x] = gf_trace(val, m, prim)
    return q


def partners(m, d):
    n = 1 << m
    out = []
    specs = []
    if d >= 1:
        specs.append(("wt", None))
    named = {
        "e2": [0, 1] + [0] * max(0, d - 2),
        "e1+e2": [1, 1] + [0] * max(0, d - 2),
        "e1e2e3": [1, 1, 1] + [0] * max(0, d - 3),
    }
    for name, coeffs in named.items():
        if len(coeffs) >= 1 and (name != "e1e2e3" or d >= 3) and (name == "e1e2e3" or d >= 2 or name == "wt"):
            vals = np.zeros(n, dtype=np.int16)
            for x in range(n):
                wt = x.bit_count()
                s = 0
                for k, c in enumerate(coeffs[:d], start=1):
                    s = (s + int(c) * (comb(wt, k) % 3)) % 3
                vals[x] = s
            out.append((name, vals))
    # weight mod 3 is degree 1 over F3
    vals = np.array([x.bit_count() % 3 for x in range(n)], dtype=np.int16)
    out.append(("wt_mod3", vals))
    vals = np.zeros(n, dtype=np.int16)
    for x in range(n):
        sw = sum((1 if i % 2 == 0 else 2) for i in range(m) if (x >> i) & 1)
        vals[x] = sw % 3
    out.append(("w12_mod3", vals))
    return out


def q_list(m, d):
    cands = []
    # Cap exponents so m=12 stays inside the alarm. Weight <= d already
    # bounds the Boolean degree of a monomial trace.
    exp_cap = 80 if m >= 11 else (1 << m)
    kept = 0
    for e in range(1, 1 << m):
        if e.bit_count() <= d:
            cands.append((f"Tr_x^{e}", trace_values(m, [(1, e)])))
            kept += 1
            if kept >= exp_cap:
                break
    if d >= 2:
        # a few two-term traces
        small = [e for e in range(1, min(1 << m, 32)) if e.bit_count() <= d]
        for i, e1 in enumerate(small[:6]):
            for e2 in small[i + 1:i + 4]:
                cands.append((f"Tr_x^{e1}+x^{e2}", trace_values(m, [(1, e1), (1, e2)])))
    for n in range(2, 8):
        cands.append((f"Dickson_{n}", dickson_f2(m, n)))
    if m % 2 == 0:
        cands.append(("norm_trace", trace_values(m, [(1, (1 << (m // 2)) + 1)])))
    return cands


def random_partner(m, d, q, rng, trials=400):
    """Random degree-d ternary polynomials with zero constant."""
    n = 1 << m
    masks = [s for s in range(1, n) if s.bit_count() <= d]
    for _ in range(trials):
        coeffs = {s: int(rng.integers(0, 3)) for s in masks}
        b = np.zeros(n, dtype=np.int16)
        for x in range(n):
            s = 0
            for mask, c in coeffs.items():
                if c and (x & mask) == mask:
                    s += c
            b[x] = s % 3
        if int(b[0]) != 0:
            continue
        if common_zero_full(q, b) == 0:
            db = int(degree_f3(b, m))
            if db <= d:
                return b, db
    return None, None


def hunt(deadline):
    rng = np.random.default_rng(6)
    summary = {}
    for d in range(2, 8):
        best = None
        checked = 0
        # m <= 12 keeps 2^m verification cheap. Beat window only exists for d=2.
        m_hi = 12
        for m in range(m_hi, 2, -1):
            if time.time() > deadline:
                break
            if m not in PRIM:
                continue
            found = None
            parts = partners(m, d)
            for name, q in q_list(m, d):
                if time.time() > deadline:
                    break
                if int(q[0]) != 0:
                    continue
                dq = int(degree_f2(q, m))
                if dq < 1 or dq > d:
                    continue
                for pname, b in parts:
                    checked += 1
                    if int(b[0]) != 0:
                        continue
                    if common_zero_full(q, b) == 0:
                        db = int(degree_f3(b, m))
                        if db <= d:
                            found = {"N": m, "d": d, "q": name, "b": pname,
                                     "deg_q": dq, "deg_b": db, "q_arr": q, "b_arr": b}
                            break
                # Random partners only in the d=2 beat window, and only after
                # structured partners fail. Keep the trial count small so the
                # downward scan still reaches the small-m calibration pairs.
                if found is None and d == 2 and m > N_SYM[d]:
                    b, db = random_partner(m, d, q, rng, trials=30)
                    checked += 30
                    if b is not None:
                        found = {"N": m, "d": d, "q": name, "b": "random_partner",
                                 "deg_q": dq, "deg_b": db, "q_arr": q, "b_arr": b}
                if found:
                    break
            if found:
                best = found
                break
        summary[str(d)] = {
            "N_sym": N_SYM[d],
            "m_hi": m_hi,
            "family_max": 0 if best is None else best["N"],
            "beat_sym": bool(best and best["N"] > N_SYM[d]),
            "can_beat_in_window": m_hi > N_SYM[d],
            "best": None if best is None else {k: best[k] for k in ("N", "d", "q", "b", "deg_q", "deg_b")},
            "checked": checked,
        }
        print(f"d={d} fields {summary[str(d)]}", flush=True)
        if best is not None:
            aq = mobius_f2(best["q_arr"], best["N"])
            ab = mobius_f3(best["b_arr"], best["N"])
            dump_json(WIT / f"family3_d{d}_N{best['N']}.json", {
                "kind": "anf",
                "N": best["N"],
                "d": d,
                "q_anf": {str(i): int(aq[i]) for i in range(1 << best["N"]) if aq[i]},
                "b_anf": {str(i): int(ab[i]) for i in range(1 << best["N"]) if ab[i]},
                "verify_mode": "full",
                "family": "finite_field",
                "q_name": best["q"],
                "b_name": best["b"],
            })
    return summary


def run(alarm=180):
    arm_alarm(alarm)
    t0 = time.time()
    try:
        summary = hunt(t0 + alarm - 3)
        out = {"family": 3, "elapsed_s": round(time.time() - t0, 3), "summary": summary}
        dump_json(ART / "family3.json", out)
        print("FAMILY3 done", out["elapsed_s"], "s", flush=True)
        return out
    except Timeout as e:
        dump_json(ART / "family3.json", {"family": 3, "timeout": str(e)})
        print("FAMILY3 TIMEOUT", e, flush=True)
        return None
    finally:
        disarm_alarm()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--alarm", type=int, default=180)
    args = ap.parse_args()
    run(args.alarm)
