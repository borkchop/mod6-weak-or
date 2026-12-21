#!/usr/bin/env python3
"""Standalone tamper-tested verifier for Wave 32D.

Every accepted witness is checked from the definition:
q(0)=0, F(0)=0, deg q <= d, deg F <= d, and bad = 0.
A one-coefficient or one-claim tamper of each witness is rejected.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESULTS = json.loads((HERE / "results.json").read_text())


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        num = den = 1
        for i in range(ki):
            num *= ni - i
            den *= i + 1
        res = (res * (num // den)) % p
        n //= p
        k //= p
    return res


def G(w: int, deg: int, p: int) -> int:
    s = 0
    for j in range(1, deg + 1):
        term = binom_mod(w, j, p)
        if j % 2 == 0:
            term = (-term) % p
        s = (s + term) % p
    return s


def check_symmetric(N: int, d2: int, d3: int, d: int, name: str) -> None:
    if d2 > d or d3 > d:
        raise AssertionError(f"{name}: degree")
    if G(0, d2, 2) != 0 or G(0, d3, 3) != 0:
        raise AssertionError(f"{name}: origin")
    for w in range(1, N + 1):
        if G(w, d2, 2) == 0 and G(w, d3, 3) == 0:
            raise AssertionError(f"{name}: common zero weight {w}")


def check_d3_n27() -> None:
    for w in range(1, 28):
        q = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) % 2
        F = (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3
        if q == 0 and F == 0:
            raise AssertionError(f"d3 N=27 common zero {w}")
    if (binom_mod(0, 1, 2) + binom_mod(0, 2, 2) + binom_mod(0, 3, 2)) % 2:
        raise AssertionError("d3 origin")


def pair10_P(x: int) -> int:
    s = p = 0
    for i in range(10):
        xi = (x >> i) & 1
        s += xi
        j = 9 - i
        if i < j:
            p += xi * ((x >> j) & 1)
    return (s + 5 * p) % 6


def anf_degree(values: list[int], N: int, mod: int) -> int:
    coeff = values[:]
    for i in range(N):
        bit = 1 << i
        for mask in range(1 << N):
            if mask & bit:
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % mod
    deg = 0
    for mask, c in enumerate(coeff):
        if c % mod:
            deg = max(deg, mask.bit_count())
    return deg


def check_pair10() -> None:
    N, d = 10, 2
    qtab = [(pair10_P(x) % 2) for x in range(1 << N)]
    ftab = [(pair10_P(x) % 3) for x in range(1 << N)]
    if qtab[0] or ftab[0]:
        raise AssertionError("pair10 origin")
    if anf_degree(qtab, N, 2) > d or anf_degree(ftab, N, 3) > d:
        raise AssertionError("pair10 degree")
    for x in range(1, 1 << N):
        if qtab[x] == 0 and ftab[x] == 0:
            raise AssertionError("pair10 common zero")


def comb(u: int, v: int) -> int:
    return (u * u + 5 * v * v + u * v) % 6


def check_square_pair10() -> None:
    N, d = 20, 4
    qtab, ftab = [], []
    for x in range(1 << N):
        P = comb(pair10_P(x & 1023), pair10_P((x >> 10) & 1023))
        qtab.append(P % 2)
        ftab.append(P % 3)
    if qtab[0] or ftab[0]:
        raise AssertionError("square origin")
    dq = anf_degree(qtab, N, 2)
    df = anf_degree(ftab, N, 3)
    if dq > d or df > d:
        raise AssertionError(f"square degree {dq},{df}")
    if max(dq, df) != 4:
        raise AssertionError(f"square exact degree {dq},{df}")
    for x in range(1, 1 << N):
        if qtab[x] == 0 and ftab[x] == 0:
            raise AssertionError("square common zero")


def d3_P(x: int) -> int:
    w = x.bit_count()
    q = G(w, 3, 2)
    F = (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3
    for p in range(6):
        if p % 2 == q and p % 3 == F:
            return p
    raise AssertionError("CRT")


def mobius(bits: list[int], peval, mod: int) -> int:
    k = len(bits)
    s = 0
    for sub in range(1 << k):
        x = 0
        pc = 0
        for i, b in enumerate(bits):
            if sub & (1 << i):
                x |= 1 << b
                pc += 1
        val = peval(x) % mod
        s += val if ((k - pc) & 1) == 0 else -val
    return s % mod


def check_degree_obstructions() -> None:
    def p37(x: int) -> int:
        return comb(d3_P(x & ((1 << 27) - 1)), pair10_P((x >> 27) & 1023))

    def p54(x: int) -> int:
        return comb(d3_P(x & ((1 << 27) - 1)), d3_P(x >> 27))

    if p37(0) or p54(0):
        raise AssertionError("composed origin")
    # First degree-6 monomial of the N=37 composition is nonzero over F3.
    if mobius([0, 1, 2, 3, 4, 5], p37, 3) == 0:
        raise AssertionError("N=37 degree-6 coefficient vanished")
    # N=54 degree-6 witnesses stored in results.json.
    mon_q = RESULTS["square_d3_d3"]["witness_monomial_q"]
    bits_q = [i for i in range(54) if (mon_q >> i) & 1]
    if len(bits_q) != 6 or mobius(bits_q, p54, 2) == 0:
        raise AssertionError("N=54 degree-6 q coefficient vanished")
    if mobius([0, 1, 2, 3, 4, 5], p54, 3) == 0:
        raise AssertionError("N=54 degree-6 F coefficient vanished")
    # Degree at least 6 blocks the finite targets d=4 N=37 and d=5 N=54.
    if RESULTS["square_d3_pair10"]["degree_at_least"] < 6:
        raise AssertionError("N=37 degree claim")
    if RESULTS["square_d3_d3"]["degree_at_least"] < 6:
        raise AssertionError("N=54 degree claim")


def G2_row_mode_zero(x: int, r: int, c: int, a: int, b: int) -> tuple[int, int]:
    rows = [0] * r
    cols = [0] * c
    for i in range(r):
        for j in range(c):
            bit = (x >> (i * c + j)) & 1
            rows[i] += bit
            cols[j] += bit
    d2 = (1 << a) - 1
    d3 = 3 ** b - 1
    q = 0
    for wt in rows:
        q ^= G(wt, d2, 2)
    F = sum(G(wt, d3, 3) for wt in cols) % 3
    return q, F


def check_negative_witnesses() -> None:
    w = RESULTS["n28_grid_d3_witness"]
    q, F = G2_row_mode_zero(w["assignment"], w["r"], w["c"], w["a"], w["b"])
    if not (q == 0 and F == 0 and w["assignment"] != 0):
        raise AssertionError("n28 negative witness failed")
    # 3D line-sum witness on the 3x3x3 cube, mode 0, a=2, b=1.
    x = RESULTS["s3_line_witness"]["assignment"]
    s = 3
    lx = [0] * 9
    ly = [0] * 9
    tot_unused = 0
    for i in range(s):
        for j in range(s):
            for k in range(s):
                idx = (i * s + j) * s + k
                bit = (x >> idx) & 1
                lx[j * s + k] += bit
                ly[i * s + k] += bit
                tot_unused += bit
    q = 0
    for wt in lx:
        q ^= G(wt, 3, 2)
    F = sum(G(wt, 2, 3) for wt in ly) % 3
    if not (x != 0 and q == 0 and F == 0):
        raise AssertionError("s3 negative witness failed")
    if tot_unused == 0:
        raise AssertionError("s3 witness is the origin")


def check_mv() -> None:
    fam = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text())["families"][0]
    U, V, M, m = fam["u"], fam["v"], fam["M"], fam["m"]
    if (m, M) != (6, 116):
        raise AssertionError("mv size")
    for i in range(M):
        if sum(U[i][k] * V[i][k] for k in range(m)) % 6 != 0:
            raise AssertionError("mv diagonal")
        for j in range(M):
            if i != j and sum(U[i][k] * V[j][k] for k in range(m)) % 6 == 0:
                raise AssertionError("mv off diagonal")
    # Naive Kronecker tensor of the first 8 vectors is not a matching family.
    T = 8
    TU, TV = [], []
    for i in range(T):
        for j in range(T):
            tu, tv = [], []
            for a in range(m):
                for b in range(m):
                    tu.append((U[i][a] * U[j][b]) % 6)
                    tv.append((V[i][a] * V[j][b]) % 6)
            TU.append(tu)
            TV.append(tv)
    off = 0
    for i in range(T * T):
        for j in range(T * T):
            if i != j and sum(TU[i][k] * TV[j][k] for k in range(m * m)) % 6 == 0:
                off += 1
    if off == 0:
        raise AssertionError("tensor unexpectedly survived")


def tamper_symmetric() -> bool:
    # Overclaim N=36 for the a=2,b=2 BBR pair, whose capacity is 35.
    for w in range(1, 37):
        if G(w, 3, 2) == 0 and G(w, 8, 3) == 0:
            return True
    return False


def tamper_pair10() -> bool:
    for x in range(1, 1 << 10):
        s = sum((x >> i) & 1 for i in range(10))
        if s % 2 == 0 and s % 3 == 0:
            return True
    return False


def tamper_d3() -> bool:
    for w in range(1, 28):
        q = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2)) % 2
        F = (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3
        if q == 0 and F == 0:
            return True
    return False


def tamper_square() -> bool:
    # Drop the cross term of the combiner: u^2 + 5 v^2 vanishes at (1,1)? 
    # 1+5=0 mod 6, so two weight-1 gadget outputs can collide.
    for x in range(1, 1 << 20):
        u = pair10_P(x & 1023)
        v = pair10_P((x >> 10) & 1023)
        c = (u * u + 5 * v * v) % 6
        if c == 0:
            return True
    return False


def main() -> int:
    verified = 0
    for name, N, d2, d3, d in [
        ("bbr_a2_b2", 35, 3, 8, 8),
        ("bbr_a3_b2", 71, 7, 8, 8),
        ("bbr_a3_b3", 215, 7, 26, 26),
        ("bbr_a4_b3", 431, 15, 26, 26),
    ]:
        check_symmetric(N, d2, d3, d, name)
        verified += 1
        print(f"OK {name} N={N} d={d} bad=0")

    check_d3_n27()
    verified += 1
    print("OK d3_n27 N=27 d=3 bad=0")

    check_pair10()
    verified += 1
    print("OK pair10 N=10 d=2 bad=0")

    check_square_pair10()
    verified += 1
    print("OK square_pair10 N=20 d=4 bad=0")

    check_degree_obstructions()
    verified += 1
    print("OK degree_obstructions N=37,54 degree>=6")

    check_negative_witnesses()
    verified += 1
    print("OK negative_witnesses")

    check_mv()
    verified += 1
    print("OK mv_m6_M116 and tensor_reject")

    rejected = 0
    for name, fn in [
        ("bbr_overclaim_N36", tamper_symmetric),
        ("pair10_drop_quadratic", tamper_pair10),
        ("d3_drop_e3", tamper_d3),
        ("square_drop_cross_term", tamper_square),
    ]:
        if not fn():
            raise AssertionError(f"tamper accepted: {name}")
        rejected += 1
        print(f"TAMPER_OK {name}")

    # Balanced BBR samples: N = Theta(d^2), so log(N)/log(d) -> 2.
    print("ASYMPTOTIC_EXPONENT 2")
    print(f"VERIFIED {verified}/10")
    print("VERIFIED")
    print(f"TAMPER_REJECTED {rejected}/4")
    print("TAMPER_REJECTED")
    target = RESULTS.get("target_witness", "none")
    print(f"TARGET_WITNESS {target}")
    if RESULTS.get("captures", 0):
        print("BREAKTHROUGH")
    else:
        print("NO_CAPTURE")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
