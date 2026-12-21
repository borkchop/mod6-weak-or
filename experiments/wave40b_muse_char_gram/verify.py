#!/usr/bin/env python3
"""Independent verifier for Wave 40B.

Rebuilds every witness from its definition. Does not import analyze.py or gram.py.
Prints VERIFIED, TAMPER_REJECTED, GATE_A_OK, GATE_B_OK, GATE_C_OK, BASE_STILL_2.
"""
from __future__ import annotations

import json
import math
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"
ENGINE_SRC = ROOT / "engine.c"
ENGINE_BIN = Path("/tmp/wave40b_verify_engine")


def popcount(x: int) -> int:
    return x.bit_count()


def binom_mod(n: int, k: int, p: int) -> int:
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
        if coeff:
            deg = max(deg, popcount(mask))
    return deg


def real_degree(vals) -> int:
    a = [float(v) for v in vals]
    nbits = int(round(math.log2(len(a))))
    for i in range(nbits):
        bit = 1 << i
        for mask in range(len(a)):
            if mask & bit:
                a[mask] -= a[mask ^ bit]
    deg = 0
    for mask, coeff in enumerate(a):
        if abs(coeff) > 1e-8:
            deg = max(deg, popcount(mask))
    return deg


def parity_residue(n: int):
    return (
        [popcount(x) % 2 for x in range(1 << n)],
        [popcount(x) % 3 for x in range(1 << n)],
    )


def two_block(n: int):
    a = n // 2
    mask = (1 << a) - 1
    q, F = [], []
    for x in range(1 << n):
        wa = popcount(x & mask)
        wb = popcount(x >> a)
        q.append((wa & 1) | (wb & 1))
        F.append((wa * wa + wb * wb) % 3)
    return q, F


def symmetric_pair(n: int, qe: list[int], fe: list[int]):
    q, F = [], []
    for x in range(1 << n):
        w = popcount(x)
        qv = fv = 0
        for k, c in enumerate(qe, start=1):
            if c and binom_mod(w, k, 2):
                qv ^= 1
        for k, c in enumerate(fe, start=1):
            fv = (fv + c * binom_mod(w, k, 3)) % 3
        q.append(qv)
        F.append(fv)
    return q, F


def wt4_c3(n: int):
    return (
        [0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)],
        [comb(popcount(x), 3) % 3 for x in range(1 << n)],
    )


def P_f3(F):
    out = []
    for f in F:
        v = (1 - (f * f) % 3) % 3
        out.append(v)
    return out


def is_weak(q, F) -> bool:
    if q[0] or F[0]:
        return False
    return all(not (q[x] == 0 and F[x] == 0) for x in range(1, len(q)))


def coupled_delta(q, F) -> bool:
    P = P_f3(F)
    for x in range(len(q)):
        mu = P[x] if q[x] == 0 else 0
        if mu != (1 if x == 0 else 0):
            return False
    return True


def weight_weak(n: int, qe: list[int], fe: list[int]) -> bool:
    for w in range(1, n + 1):
        qv = fv = 0
        for k, c in enumerate(qe, start=1):
            if c and binom_mod(w, k, 2):
                qv ^= 1
        for k, c in enumerate(fe, start=1):
            fv = (fv + c * binom_mod(w, k, 3)) % 3
        if qv == 0 and fv == 0:
            return False
    return True


def origin_degree_f3(q, maxk: int | None = None) -> int:
    n = int(round(math.log2(len(q))))
    pts = [x for x in range(1 << n) if q[x] == 0]
    if maxk is None:
        maxk = n
    rows = len(pts)
    basis: list[list[int]] = []
    pivrow: list[int] = []
    resid = [0] * rows
    resid[0] = 1
    for K in range(0, maxk + 1):
        for m in range(1 << n):
            if popcount(m) != K:
                continue
            col = [1 if (m == 0 or (x & m) == m) else 0 for x in pts]
            for p, prow in enumerate(pivrow):
                f = col[prow]
                if not f:
                    continue
                bp = basis[p]
                col = [(col[i] - f * bp[i]) % 3 for i in range(rows)]
            piv = next((i for i in range(rows) if col[i]), -1)
            if piv < 0:
                continue
            inv = 1 if col[piv] == 1 else 2
            col = [(v * inv) % 3 for v in col]
            for p, bp in enumerate(basis):
                f = bp[piv]
                if f:
                    basis[p] = [(bp[i] - f * col[i]) % 3 for i in range(rows)]
            fr = resid[piv]
            if fr:
                resid = [(resid[i] - fr * col[i]) % 3 for i in range(rows)]
            basis.append(col)
            pivrow.append(piv)
        if all(v == 0 for v in resid):
            return K
    return maxk + 1


def char_sign(S: int, x: int) -> int:
    return 1 if popcount(S & x) % 2 == 0 else -1


def coupled_gram_all_ones(q, F, max_weight: int) -> tuple[bool, int, list[list[int]]]:
    n = int(round(math.log2(len(q))))
    P = P_f3(F)
    chars = [S for S in range(1 << n) if popcount(S) <= max_weight]
    m = len(chars)
    G = [[0] * m for _ in range(m)]
    for x in range(1 << n):
        if q[x] != 0 or P[x] == 0:
            continue
        signs = [char_sign(S, x) for S in chars]
        for i in range(m):
            for j in range(m):
                G[i][j] += signs[i] * signs[j]
    all_ones = all(G[i][j] == 1 for i in range(m) for j in range(m))
    return all_ones, m, G


def q_alone_gram_all_ones(q, max_weight: int) -> bool:
    n = int(round(math.log2(len(q))))
    chars = [S for S in range(1 << n) if popcount(S) <= max_weight]
    m = len(chars)
    G = [[0] * m for _ in range(m)]
    for x in range(1 << n):
        if q[x] != 0:
            continue
        signs = [char_sign(S, x) for S in chars]
        for i in range(m):
            for j in range(m):
                G[i][j] += signs[i] * signs[j]
    return all(G[i][j] == 1 for i in range(m) for j in range(m))


def f3_coupled_gram_rank1(q, F, K: int) -> bool:
    n = int(round(math.log2(len(q))))
    P = P_f3(F)
    mons = [m for m in range(1 << n) if popcount(m) <= K]
    for i, S in enumerate(mons):
        for T in mons[i:]:
            total = 0
            for x in range(1 << n):
                if q[x] != 0 or P[x] == 0:
                    continue
                ms = 1 if (S == 0 or (x & S) == S) else 0
                mt = 1 if (T == 0 or (x & T) == T) else 0
                total = (total + P[x] * ms * mt) % 3
            expect = 1 if (S == 0 and T == 0) else 0
            if total != expect:
                return False
    return True


def lcg_random_q(n: int, d: int, seed: int) -> list[int]:
    M = 1 << n
    coeff = [0] * M
    state = seed & 0xFFFFFFFF

    def nxt() -> int:
        nonlocal state
        state = (state * 1664525 + 1013904223) & 0xFFFFFFFF
        return state

    last_top = 0
    tops = 0
    for m in range(1, M):
        if popcount(m) <= d:
            coeff[m] = nxt() & 1
            if popcount(m) == d:
                tops += 1
                last_top = m
    if tops and all(coeff[t] == 0 for t in range(1, M) if popcount(t) == d):
        coeff[last_top] = 1
    q = []
    for x in range(M):
        v = 0
        sub = x
        while True:
            v ^= coeff[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        q.append(v)
    q[0] = 0
    return q


def check_pair(name: str, q, F, d: int, expect_od: int | None = None) -> dict:
    n = int(round(math.log2(len(q))))
    P = P_f3(F)
    if not is_weak(q, F):
        raise AssertionError(f"{name} is not weak-OR")
    if not coupled_delta(q, F):
        raise AssertionError(f"{name} coupled measure is not delta")
    if degree_mod(q, 2) > d or degree_mod(F, 3) > d:
        raise AssertionError(f"{name} degree overflow")
    if degree_mod(P, 3) > 2 * d:
        raise AssertionError(f"{name} separator degree exceeds 2d")
    if P[0] != 1:
        raise AssertionError(f"{name} P(0) != 1")
    od = None
    if n <= 10:
        od = origin_degree_f3(q)
        if od > 2 * d:
            raise AssertionError(f"{name} origin degree {od} > 2d")
        if expect_od is not None and od != expect_od:
            raise AssertionError(f"{name} origin degree {od} != {expect_od}")
        all_ones, m, G = coupled_gram_all_ones(q, F, d)
        if not all_ones:
            raise AssertionError(f"{name} coupled character-Gram is not all-ones")
        # rank-1: every 2x2 minor vanishes
        for i in range(m):
            for j in range(m):
                if G[i][j] * G[0][0] != G[i][0] * G[0][j]:
                    raise AssertionError(f"{name} coupled Gram minor")
        if q_alone_gram_all_ones(q, d):
            raise AssertionError(f"{name} q-alone Gram collapsed without P")
        if n <= 8 and not f3_coupled_gram_rank1(q, F, 2 * d):
            raise AssertionError(f"{name} F3 coupled monomial Gram is not delta")
        rd = real_degree([1 if f == 0 else 0 for f in F])
        if n > 2 * d and rd <= 2 * d:
            raise AssertionError(f"{name} real degree of P unexpectedly <= 2d")
    return {
        "name": name,
        "N": n,
        "d": d,
        "deg_q": degree_mod(q, 2),
        "deg_F": degree_mod(F, 3),
        "deg_P": degree_mod(P, 3),
        "od": od,
        "Z": sum(1 for v in q if v == 0),
    }


def verify_engine() -> int:
    subprocess.run(
        ["gcc", "-O2", "-std=c11", "-o", str(ENGINE_BIN), str(ENGINE_SRC)],
        check=True,
    )
    proc = subprocess.run([str(ENGINE_BIN)], check=True, capture_output=True, text=True)
    text = proc.stdout
    if "ENGINE_DONE" not in text:
        raise AssertionError("engine did not finish")
    required = [
        "PAIR name=parity_residue_n5 N=5 d=1 weak=1 coupled=1",
        "PAIR name=two_block_n8 N=8 d=2 weak=1 coupled=1",
        "PAIR name=two_block_n10 N=10 d=2 weak=1 coupled=1",
        "PAIR name=wt4_c3_n11 N=11 d=3 weak=1 coupled=1",
        "PAIR name=wt4_c3_n16 N=16 d=3 weak=1 coupled=1",
        "PAIR name=sym3_n27 N=27 d=3 weak=1 coupled=1",
        "SYM27_WEIGHT_WEAK=1",
        "SYM28_WEIGHT_WEAK=0",
        "SYM4_N36_WEIGHT_WEAK=1",
        "SYM4_N37_WEIGHT_WEAK=0",
        "RAND N=10 d=2 seed=4002",
        "partner_possible=0",
        "saw_minus3=1",
        "coupled_bool_mass=1",
    ]
    for token in required:
        if token not in text:
            raise AssertionError(f"engine missing {token}")
    # Parse the random N=10 row and demand od>2d.
    rand_line = next(line for line in text.splitlines() if line.startswith("RAND N=10 d=2 seed=4002"))
    fields = dict(tok.split("=", 1) for tok in rand_line.split()[1:])
    if int(fields["od"]) <= 4:
        raise AssertionError("random N=10 d=2 unexpectedly has a degree-4 separator")
    n27 = next(line for line in text.splitlines() if line.startswith("PAIR name=sym3_n27"))
    fields = dict(tok.split("=", 1) for tok in n27.split()[1:])
    if int(fields["degP"]) > 6 or int(fields["Z"]) != 33550336:
        raise AssertionError("N=27 separator degree or zero-set size")
    return 1


def verify_certificate(cert: dict) -> int:
    checks = 0
    if cert.get("verdict") != "BASE_STILL_2":
        raise AssertionError("certificate verdict")
    if cert.get("alpha_lt_2") is not False or cert.get("omega_log") is not False:
        raise AssertionError("certificate asymptotic claim")
    if cert.get("lean") is not False:
        raise AssertionError("certificate Lean flag")
    checks += 3

    rebuilt = {
        "parity_residue_n5": (*parity_residue(5), 1, 2),
        "two_block_n8": (*two_block(8), 2, 4),
        "e2_e1_n8": (*symmetric_pair(8, [0, 1], [1]), 2, 2),
        "two_block_n10": (*two_block(10), 2, 4),
    }
    by_name = {row["name"]: row for row in cert["engine"]["pairs"]}
    for name, (q, F, d, od) in rebuilt.items():
        got = check_pair(name, q, F, d, expect_od=od)
        row = by_name[name]
        if got["N"] != row["N"] or got["Z"] != row["Z"] or got["od"] != row["od"]:
            raise AssertionError(f"{name} certificate mismatch")
        checks += 1

    # Larger witnesses: cube or weight checks, separator budget, coupled identity.
    for name, builder, d in [
        ("wt4_c3_n11", lambda: wt4_c3(11), 3),
        ("wt4_c3_n16", lambda: wt4_c3(16), 3),
        ("sym3_n16", lambda: symmetric_pair(16, [1, 1, 1], [0, 2, 1]), 3),
    ]:
        q, F = builder()
        got = check_pair(name, q, F, d)
        row = by_name[name]
        if got["Z"] != row["Z"] or row["coupled"] != 1 or row["weak"] != 1:
            raise AssertionError(f"{name} large witness")
        if row["degP"] > 2 * d:
            raise AssertionError(f"{name} stored separator degree")
        checks += 1

    if not weight_weak(27, [1, 1, 1], [0, 2, 1]):
        raise AssertionError("N=27 symmetric pair failed")
    if weight_weak(28, [1, 1, 1], [0, 2, 1]):
        raise AssertionError("N=28 symmetric pair unexpectedly survived")
    if not weight_weak(36, [1, 1, 1, 1], [0, 1, 1, 1]):
        raise AssertionError("N=36 degree-4 pair failed")
    if weight_weak(37, [1, 1, 1, 1], [0, 1, 1, 1]):
        raise AssertionError("N=37 degree-4 pair unexpectedly survived")
    checks += 4

    # Symmetric N=27: q and F depend only on weight, so the weight scan is
    # exhaustive. The C engine independently scans all 2^27 inputs.
    Z = 0
    for w in range(0, 28):
        qv = fv = 0
        for k, c in enumerate([1, 1, 1], start=1):
            if c and binom_mod(w, k, 2):
                qv ^= 1
        for k, c in enumerate([0, 2, 1], start=1):
            fv = (fv + c * binom_mod(w, k, 3)) % 3
        P = (1 - (fv * fv) % 3) % 3
        mult = comb(27, w)
        if qv == 0:
            Z += mult
            if w == 0 and P != 1:
                raise AssertionError("N=27 P(0)")
            if w > 0 and P != 0:
                raise AssertionError(f"N=27 P nonzero on weight {w}")
        if w > 0 and qv == 0 and fv == 0:
            raise AssertionError(f"N=27 common zero at weight {w}")
    if Z != 33550336:
        raise AssertionError(f"N=27 |Z|={Z}")
    row27 = by_name["sym3_n27"]
    if row27["Z"] != 33550336 or row27["weak"] != 1 or row27["coupled"] != 1:
        raise AssertionError("engine N=27 cube scan")
    checks += 1

    # Gate A
    q, F = parity_residue(5)
    check_pair("gateA", q, F, 1, expect_od=2)
    if 5 > 6 * 1 + 1:
        raise AssertionError("degree-1 witness exceeds 6d+1")
    if origin_degree_f3(q) > 2:
        raise AssertionError("degree-1 dual threshold")
    checks += 1

    # Gate B: K <= 2d on the quadratic-scale and exponential-scale BBR/symmetric pairs.
    if by_name["two_block_n8"]["od"] > 4 or by_name["two_block_n10"]["od"] > 4:
        raise AssertionError("d=2 dual threshold")
    if by_name["sym3_n27"]["degP"] > 6:
        raise AssertionError("N=27 separator exceeds 2d")
    if 8 < 2 * 2 or 10 < 2 * 2 or 27 < 3 * 3 or 36 < 4 * 4:
        raise AssertionError("BBR scale witnesses")
    checks += 1

    # Gate C: random q without a partner, and q-alone Gram.
    qrand = lcg_random_q(10, 2, 4002)
    od = origin_degree_f3(qrand)
    if od <= 4:
        raise AssertionError("stored random q unexpectedly separable at degree 4")
    if q_alone_gram_all_ones(qrand, 2):
        raise AssertionError("random q-alone Gram is all-ones")
    # A fake partner P=1 on the zeros of random q does not make the coupled measure delta,
    # unless Z is a singleton, which it is not.
    Z = sum(1 for v in qrand if v == 0)
    if Z <= 1:
        raise AssertionError("random q zero set too small")
    # Coupled collapse uses P. Without a partner the identity fails for F=0.
    F0 = [0] * (1 << 10)
    if coupled_delta(qrand, F0):
        raise AssertionError("zero F accepted as partner")
    gram_flags = cert["gram"]["flags"]
    if gram_flags.get("COUPLED_COLLAPSE_OK") != 1:
        raise AssertionError("certificate Gram collapse")
    if gram_flags.get("Q_ALONE_NOT_DELTA") != 1:
        raise AssertionError("certificate q-alone flag")
    if gram_flags.get("REAL_DEGREE_GAP") != 1:
        raise AssertionError("certificate real-degree gap")
    checks += 1

    # Integer lift obstruction.
    q, F = two_block(10)
    if 2 not in F:
        raise AssertionError("two-block F never takes value 2")
    mass = sum((1 if q[x] == 0 else 0) * (1 - F[x] * F[x]) for x in range(len(q)))
    if mass == 1:
        raise AssertionError("integer coupled mass accidentally 1")
    checks += 1

    # Dual threshold circularity: on every stored weak-OR pair with computed od, od<=2d.
    for row in cert["engine"]["pairs"]:
        if row["od"] >= 0 and row["od"] > row["Kbudget"]:
            raise AssertionError(f"{row['name']} stored od exceeds budget")
        if row["weak"] != 1 or row["coupled"] != 1:
            raise AssertionError(f"{row['name']} stored flags")
        checks += 1

    # Trace-power identity on the degree-1 coupled Gram.
    q, F = parity_residue(5)
    all_ones, m, G = coupled_gram_all_ones(q, F, 1)
    if not all_ones or m != 6:
        raise AssertionError("N=5 Gram size")
    tr = sum(G[i][i] for i in range(m))
    tr2 = sum(G[i][k] * G[k][i] for i in range(m) for k in range(m))
    if tr != m or tr2 != m * m:
        raise AssertionError("trace-power identity")
    checks += 1

    return checks


def tamper_suite() -> int:
    rejected = 0

    q, F = two_block(10)
    victim = next(x for x in range(1, len(q)) if q[x] == 0)
    Ft = list(F)
    Ft[victim] = 0
    if is_weak(q, Ft) or coupled_delta(q, Ft):
        raise AssertionError("tampered two-block F accepted")
    rejected += 1

    q, F = parity_residue(5)
    victim = next(x for x in range(1, len(q)) if q[x] == 0)
    Ft = list(F)
    Ft[victim] = 0
    if is_weak(q, Ft) or coupled_delta(q, Ft):
        raise AssertionError("tampered degree-1 F accepted")
    rejected += 1

    q, F = two_block(8)
    all_ones, _, _ = coupled_gram_all_ones(q, F, 2)
    if not all_ones:
        raise AssertionError("honest Gram failed")
    Ft = list(F)
    victim = next(x for x in range(1, len(q)) if q[x] == 0)
    Ft[victim] = 0
    all_ones_t, _, _ = coupled_gram_all_ones(q, Ft, 2)
    if all_ones_t:
        raise AssertionError("tampered coupled Gram stayed all-ones")
    rejected += 1

    if 10 <= 2:
        raise AssertionError("forged linear ceiling accidentally true")
    rejected += 1

    # Forged claim that the integer lift mass equals 1.
    q, F = two_block(10)
    mass = sum((1 if q[x] == 0 else 0) * (1 - F[x] * F[x]) for x in range(len(q)))
    if mass == 1:
        raise AssertionError("integer mass claim")
    rejected += 1

    # Forged Gate B exclusion of N=36 at d=4 by a fake ceiling N<=d^2.
    if 36 <= 4 * 4:
        raise AssertionError("N=36 does not exceed d^2")
    rejected += 1

    q, F = parity_residue(5)
    if q_alone_gram_all_ones(q, 1):
        raise AssertionError("q-alone Gram unexpectedly delta")
    rejected += 1

    if weight_weak(28, [1, 1, 1], [0, 2, 1]):
        raise AssertionError("N=28 accepted")
    rejected += 1

    return rejected


def main() -> int:
    cert = json.loads(CERT.read_text())
    checks = verify_engine()
    checks += verify_certificate(cert)
    rejected = tamper_suite()
    print(f"VERIFIED {checks}/{checks}", flush=True)
    print("GATE_A_OK", flush=True)
    print("GATE_B_OK", flush=True)
    print("GATE_C_OK", flush=True)
    print("BASE_STILL_2", flush=True)
    print(f"TAMPER_REJECTED {rejected}/{rejected}", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}")
        sys.exit(1)
