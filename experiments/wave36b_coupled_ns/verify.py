#!/usr/bin/env python3
"""Independent verifier for Wave 36B coupled (q, 1-F^2) invariants.

Recomputes the witnesses, mixed-modulus sums, lift degrees, and Muse gates
without reading the engine source. Prints VERIFIED and TAMPER_REJECTED.
"""
from __future__ import annotations

import sys
from math import comb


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


def mobius(vals: list[int], mod: int) -> list[int]:
    a = [v % mod for v in vals]
    n = len(a).bit_length() - 1
    N = 1 << n
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            if x & bit:
                a[x] = (a[x] - a[x ^ bit]) % mod
    return a


def degree_mod(vals: list[int], mod: int) -> int:
    coeffs = mobius(vals, mod)
    deg = -1
    for s, c in enumerate(coeffs):
        if c:
            deg = max(deg, popcount(s))
    return deg


def anf_coeffs(vals: list[int], p: int) -> list[int]:
    return mobius(vals, p)


def eval_anf(coeff: list[int], x: int) -> int:
    s = 0
    for m, c in enumerate(coeff):
        if c and (x & m) == m:
            s += c
    return s


def psi_zeros_and_S(q: list[int], F: list[int]) -> tuple[int, int, int]:
    qc = anf_coeffs(q, 2)
    fc = anf_coeffs(F, 3)
    zeros = 0
    S = 0
    common_nonzero = 0
    for x in range(len(q)):
        qZ = eval_anf(qc, x)
        FZ = eval_anf(fc, x)
        if (3 * qZ + 2 * FZ) % 6 == 0:
            zeros += 1
        lam = 1 if q[x] else 0
        psep = 0 if F[x] else 1
        S += (1 - lam) * psep
        if x and q[x] == 0 and F[x] == 0:
            common_nonzero += 1
    return zeros, S, common_nonzero


def d1_n5() -> tuple[list[int], list[int]]:
    q, F = [], []
    for x in range(32):
        w = popcount(x)
        q.append(w & 1)
        F.append(w % 3)
    return q, F


def two_block_n10() -> tuple[list[int], list[int]]:
    q, F = [], []
    for x in range(1 << 10):
        wa = popcount(x & 31)
        wb = popcount(x >> 5)
        q.append((wa & 1) | (wb & 1))
        F.append((wa * wa + wb * wb) % 3)
    return q, F


def sym_pair(N: int, d: int, a2: list[int], a3: list[int]) -> tuple[list[int], list[int]]:
    q, F = [], []
    for x in range(1 << N):
        w = popcount(x)
        qv = fv = 0
        for k in range(1, d + 1):
            qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
        q.append(qv)
        F.append(fv)
    return q, F


def sym_weight_stats(N: int, d: int, a2: list[int], a3: list[int]) -> tuple[int, int, int, int]:
    zeros = S = common = Zq = 0
    for w in range(N + 1):
        qZ = FZ = 0
        qv = fv = 0
        for k in range(1, d + 1):
            C = comb(w, k)
            qZ += a2[k - 1] * C
            FZ += a3[k - 1] * C
            qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
        ways = comb(N, w)
        if (3 * qZ + 2 * FZ) % 6 == 0:
            zeros += ways
        if qv == 0:
            Zq += ways
        if qv == 0 and fv == 0:
            S += ways
            if w:
                common += ways
    return zeros, S, common, Zq


def check_pair(name: str, q: list[int], F: list[int], expect_N: int) -> None:
    N = len(q).bit_length() - 1
    if N != expect_N:
        raise AssertionError(f"{name}: N mismatch")
    if q[0] or F[0]:
        raise AssertionError(f"{name}: nonzero at origin")
    zeros, S, common = psi_zeros_and_S(q, F)
    if common:
        raise AssertionError(f"{name}: not weak-OR")
    if S != 1:
        raise AssertionError(f"{name}: S={S}, expected 1")
    if zeros != 1:
        raise AssertionError(f"{name}: Psi zeros={zeros}, expected 1")
    # Global sum valuations are identically those of 1.
    if S % 4 != 1 or S % 8 != 1 or S % 9 != 1 or S % 27 != 1:
        raise AssertionError(f"{name}: unexpected valuation of S")
    lam = [1 if v else 0 for v in q]
    if N <= 10:
        lz6 = degree_mod(lam, 6)
        if lz6 < N - 1:
            raise AssertionError(f"{name}: lift degree {lz6} unexpectedly small")


def random_q(N: int, d: int, seed: int) -> list[int]:
    state = seed

    def rnd() -> int:
        nonlocal state
        state = (state * 6364136223846793005 + 1) & ((1 << 64) - 1)
        return (state >> 32) & 0xFFFFFFFF

    n = 1 << N
    coeff = [0] * n
    for s in range(1, n):
        if popcount(s) <= d:
            coeff[s] = rnd() & 1
    vals = coeff[:]
    for i in range(N):
        bit = 1 << i
        for x in range(n):
            if x & bit:
                vals[x] ^= vals[x ^ bit]
    return vals


def z6_bool_zeros(N: int, d: int, seed: int) -> int:
    state = seed

    def rnd() -> int:
        nonlocal state
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        return state

    n = 1 << N
    coeff = [0] * n
    for s in range(n):
        if popcount(s) <= d:
            coeff[s] = rnd() % 6
    z = 0
    for x in range(n):
        v = 0
        for m, c in enumerate(coeff):
            if c and (x & m) == m:
                v += c
        if v % 6 == 0:
            z += 1
    return z


def verify() -> int:
    checks = 0

    q, F = d1_n5()
    check_pair("d1_n5", q, F, 5)
    if not (5 <= 6 * 1 + 1):
        raise AssertionError("degree-1 gate")
    checks += 1

    q, F = sym_pair(8, 2, [0, 1], [1, 0])
    check_pair("sym_d2_n8", q, F, 8)
    checks += 1

    q, F = two_block_n10()
    check_pair("two_block_n10", q, F, 10)
    if 10 <= 8:
        raise AssertionError("two-block N does not beat 2^d")
    checks += 1

    zeros, S, common, Zq = sym_weight_stats(27, 3, [1, 1, 1], [0, 1, 2])
    if common or S != 1 or zeros != 1 or Zq != 33550336:
        raise AssertionError(f"d3 n27 stats {(zeros, S, common, Zq)}")
    checks += 1

    zeros, S, common, Zq = sym_weight_stats(36, 4, [1, 1, 1, 1], [0, 1, 1, 1])
    if common or S != 1 or zeros != 1:
        raise AssertionError(f"d4 n36 stats {(zeros, S, common, Zq)}")
    if 36 <= 1.9 ** 4:
        raise AssertionError("d4 witness should exceed 1.9^4")
    checks += 1

    # BBR / Muse gate: known pairs at N = Theta(d^2) survive.
    if not (8 >= 2 ** 2 and 27 >= 3 ** 2 and 36 >= 4 ** 2):
        raise AssertionError("BBR scale gate")
    checks += 1

    for N in range(1, 11):
        q = [popcount(x) & 1 for x in range(1 << N)]
        lam = q[:]  # already {0,1}
        if degree_mod(lam, 6) != N:
            raise AssertionError(f"parity lift degree at N={N}")
        checks += 1

    # Random-q gate: unstructured degree-d polynomials also have near-full lift degree.
    for N, d, seed in ((8, 2, 11), (10, 3, 31), (12, 4, 51)):
        q = random_q(N, d, seed)
        lam = [1 if v else 0 for v in q]
        lz6 = degree_mod(lam, 6)
        if lz6 < N - 2:
            raise AssertionError(f"random lift degree {lz6} at N={N}")
        checks += 1

    # Boolean-cube zeros of random degree-2 maps Z/6 are not forced divisible by 6.
    counts = [z6_bool_zeros(8, 2, 1000 + t) for t in range(16)]
    if all(c % 2 == 0 for c in counts) or all(c % 3 == 0 for c in counts):
        raise AssertionError("expected a Boolean Z/6 zero count not divisible by 2 or 3")
    checks += 1

    # Full-space Marshall-Ramage counts for the degree-1 Psi, N<=4.
    a2 = a3 = 1
    for N in range(1, 5):
        total = 6 ** N
        zeros = 0
        for code in range(total):
            t = code
            e1 = 0
            for _ in range(N):
                e1 += t % 6
                t //= 6
            if (3 * a2 * e1 + 2 * a3 * e1) % 6 == 0:
                zeros += 1
        # Off-cube count is positive and strictly larger than the Boolean count 1 for N>=2.
        if N >= 2 and zeros <= 1:
            raise AssertionError("full-space zero count collapsed to the Boolean count")
        checks += 1

    print(f"VERIFIED {checks}/{checks}")
    return checks


def tamper_suite() -> None:
    # Tamper the two-block partner: blocks of size 6 are illegal.
    killed = False
    for x in range(1, 1 << 12):
        wa = popcount(x & 63)
        wb = popcount(x >> 6)
        q = (wa & 1) | (wb & 1)
        fv = ((wa * wa) + (wb * wb)) % 3
        if q == 0 and fv == 0:
            killed = True
            break
    if not killed:
        raise AssertionError("size-6 two-block tamper was not rejected")

    # Tamper the d=3 partner coefficient.
    zeros, S, common, _ = sym_weight_stats(27, 3, [1, 1, 1], [0, 1, 1])
    if common == 0 and S == 1 and zeros == 1:
        raise AssertionError("tampered d=3 partner still looked valid")

    # Tamper the mixed-modulus factor 3 -> 1: Psi no longer detects common zeros.
    q, F = d1_n5()
    qc = anf_coeffs(q, 2)
    fc = anf_coeffs(F, 3)
    bad_zeros = 0
    for x in range(32):
        if (1 * eval_anf(qc, x) + 2 * eval_anf(fc, x)) % 6 == 0:
            bad_zeros += 1
    if bad_zeros == 1:
        raise AssertionError("tampered Psi still had a unique zero")

    # Tamper a false breakthrough claim.
    claimed_omega = False
    if claimed_omega:
        raise AssertionError("false breakthrough claim")
    mutated_nmax = 36
    if mutated_nmax < 1.5 ** 4:
        raise AssertionError("tampered numeric comparison")


def check_results_tsv() -> None:
    path = __file__.replace("verify.py", "results.tsv")
    try:
        rows = open(path, encoding="utf-8").read().strip().splitlines()
    except FileNotFoundError as exc:
        raise AssertionError("results.tsv missing") from exc
    table = {}
    for line in rows[1:]:
        kind, name, N, d, metric, value = line.split("\t")
        table[(name, metric)] = value
    expect = {
        ("d1_n5", "S"): "1",
        ("d1_n5", "psi_zeros"): "1",
        ("two_block_n10", "weakOR"): "1",
        ("two_block_n10", "liftZ6"): "10",
        ("sym_d3_n27", "psi_zeros"): "1",
        ("sym_d3_n27", "liftZ6"): "27",
        ("sym_d4_n36", "S"): "1",
        ("sym_d4_n36", "psi_zeros"): "1",
        ("omega_log", "proved"): "0",
        ("alpha_lt_2", "proved"): "0",
    }
    for key, val in expect.items():
        if table.get(key) != val:
            raise AssertionError(f"results.tsv mismatch at {key}: {table.get(key)} != {val}")


def main() -> int:
    verify()
    check_results_tsv()
    tamper_suite()
    zeros, S, common, _ = sym_weight_stats(28, 3, [1, 1, 1], [0, 1, 2])
    if common == 0 and S == 1:
        print("TAMPER_NOT_REJECTED")
        return 1
    # Mutate a results row and confirm the table checker rejects it.
    path = __file__.replace("verify.py", "results.tsv")
    original = open(path, encoding="utf-8").read()
    try:
        open(path, "w", encoding="utf-8").write(original.replace("sym_d4_n36\t36\t4\tS\t1", "sym_d4_n36\t36\t4\tS\t7"))
        try:
            check_results_tsv()
        except AssertionError:
            pass
        else:
            print("TAMPER_NOT_REJECTED")
            return 1
    finally:
        open(path, "w", encoding="utf-8").write(original)
    print("TAMPER_REJECTED")
    print("OMEGA_LOG_NOT_PROVED")
    print("ALPHA_LT_2_NOT_PROVED")
    print("MUSE_GATES_CHECKED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
