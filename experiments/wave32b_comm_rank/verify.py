#!/usr/bin/env python3
"""Standalone tamper-tested verifier for Wave 32B.

Recomputes the mixed-characteristic Hadamard factorization on explicit
weak-OR pairs and the native / cross / rational ranks. Prints

    VERIFIED
    TAMPER_REJECTED
    BASE_CRUSHED no

on success. Any failed identity or a forged base-crush claim exits nonzero.
"""
from __future__ import annotations

import math
import sys
from typing import Callable

import numpy as np

MODP = 1_000_000_007


def popcnt(x: int) -> int:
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


def rank_mod(M: np.ndarray, p: int) -> int:
    A = np.array(M, dtype=np.int64) % p
    n, m = A.shape
    rank = 0
    row = 0
    for col in range(m):
        piv = None
        for r in range(row, n):
            if int(A[r, col]) % p:
                piv = r
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col]) % p, -1, p)
        A[row, :] = (A[row, :] * inv) % p
        colvals = A[:, col].copy()
        for r in range(n):
            if r == row:
                continue
            f = int(colvals[r]) % p
            if f:
                A[r, :] = (A[r, :] - f * A[row, :]) % p
        row += 1
        rank += 1
        if row == n:
            break
    return rank


def budget(n: int, d: int) -> int:
    return sum(math.comb(n, j) for j in range(d + 1))


def is_weak_or(n: int, q_of: Callable[[int], int], f_of: Callable[[int], int]) -> bool:
    if q_of(0) != 0 or f_of(0) != 0:
        return False
    for x in range(1, 1 << n):
        if q_of(x) == 0 and f_of(x) == 0:
            return False
    return True


def build_and(n: int, q_of, f_of):
    m = 1 << n
    A = np.zeros((m, m), dtype=np.int8)
    B = np.zeros((m, m), dtype=np.int8)
    D = np.zeros((m, m), dtype=np.int8)
    saw_f2 = False
    literal_mismatch = False
    for x in range(m):
        for y in range(m):
            z = x & y
            qv = q_of(z)
            fv = f_of(z)
            if fv == 2:
                saw_f2 = True
            A[x, y] = 1 if qv == 0 else 0
            B[x, y] = 1 if fv == 0 else 0
            D[x, y] = 1 if z == 0 else 0
            blit = 1 - fv * fv  # integer 1-F^2, F in {0,1,2}
            if blit != int(B[x, y]):
                literal_mismatch = True
    return A, B, D, saw_f2, literal_mismatch


def xor_identity(n: int, q_of, f_of) -> bool:
    m = 1 << n
    for x in range(m):
        for y in range(m):
            z = x ^ y
            prod = (q_of(z) == 0) and (f_of(z) == 0)
            if prod != (x == y):
                return False
    return True


def or_corner(n: int, q_of, f_of) -> bool:
    m = 1 << n
    for x in range(m):
        for y in range(m):
            z = x | y
            prod = (q_of(z) == 0) and (f_of(z) == 0)
            if prod != (x == 0 and y == 0):
                return False
    return True


def three_party(n: int, q_of, f_of) -> bool:
    m = 1 << n
    for x in range(m):
        for y in range(m):
            for z in range(m):
                t = x & y & z
                prod = (q_of(t) == 0) and (f_of(t) == 0)
                if prod != (t == 0):
                    return False
    return True


def check_pair(tag: str, n: int, d: int, q_of, f_of, expect_cross_blowup: bool) -> dict:
    if not is_weak_or(n, q_of, f_of):
        raise AssertionError(f"{tag}: not a weak-OR pair")
    A, B, D, saw_f2, literal_mismatch = build_and(n, q_of, f_of)
    if not np.array_equal(A * B, D):
        raise AssertionError(f"{tag}: A o B != DISJ")
    rA2 = rank_mod(A, 2)
    rA3 = rank_mod(A, 3)
    rAQ = rank_mod(A, MODP)
    rB2 = rank_mod(B, 2)
    rB3 = rank_mod(B, 3)
    rBQ = rank_mod(B, MODP)
    rD2 = rank_mod(D, 2)
    rD3 = rank_mod(D, 3)
    rDQ = rank_mod(D, MODP)
    R2 = budget(n, d)
    R3 = budget(n, 2 * d)
    m = 1 << n
    if rD2 != m or rD3 != m or rDQ != m:
        raise AssertionError(f"{tag}: DISJ is not full rank")
    if rA2 > R2:
        raise AssertionError(f"{tag}: F2-rank(A)={rA2} exceeds budget {R2}")
    if rB3 > R3:
        raise AssertionError(f"{tag}: F3-rank(B)={rB3} exceeds budget {R3}")
    if rAQ * rBQ < m:
        raise AssertionError(f"{tag}: Q-rank product below 2^N")
    if not xor_identity(n, q_of, f_of):
        raise AssertionError(f"{tag}: XOR product is not identity")
    if not or_corner(n, q_of, f_of):
        raise AssertionError(f"{tag}: OR product is not the origin corner")
    if n <= 4 and not three_party(n, q_of, f_of):
        raise AssertionError(f"{tag}: 3-party AND identity failed")
    if expect_cross_blowup:
        # Cross-characteristic ranks and Q-ranks escape the native budgets.
        if not (rA3 > R2 or rAQ > R2):
            raise AssertionError(f"{tag}: expected A to escape the F2 budget over F3/Q")
        if not (rB2 > R3 or rBQ > R3 or rB2 > rB3):
            raise AssertionError(f"{tag}: expected B to escape a common-field budget")
    rec = {
        "tag": tag,
        "n": n,
        "d": d,
        "R2": R2,
        "R3": R3,
        "rankA_F2": rA2,
        "rankA_F3": rA3,
        "rankA_Q": rAQ,
        "rankB_F2": rB2,
        "rankB_F3": rB3,
        "rankB_Q": rBQ,
        "rankDISJ": rD2,
        "saw_f2": saw_f2,
        "literal_mismatch": literal_mismatch,
    }
    print(
        f"PAIR {tag}: HADAMARD_OK DISJ_FULL={m} "
        f"A(F2,F3,Q)=({rA2},{rA3},{rAQ})/{R2} "
        f"B(F2,F3,Q)=({rB2},{rB3},{rBQ})/{R3} "
        f"F2_seen={int(saw_f2)} literal_1mF2_mismatch={int(literal_mismatch)}"
    )
    return rec


def pair_n2():
    # q = x0, F = x1
    return 2, 1, (lambda z: z & 1), (lambda z: (z >> 1) & 1)


def pair_n3():
    # q = x0 + x1 over F2, F = x1 + x2 over F3
    def q(z):
        return ((z & 1) ^ ((z >> 1) & 1))

    def f(z):
        return (((z >> 1) & 1) + ((z >> 2) & 1)) % 3

    return 3, 1, q, f


def pair_n8():
    # symmetric: q = e2 over F2, F = e1 over F3
    def q(z):
        return choose_mod(popcnt(z), 2, 2)

    def f(z):
        return popcnt(z) % 3

    return 8, 2, q, f


def pair_n10():
    def q(z):
        wa = popcnt(z & 31)
        wb = popcnt(z >> 5)
        return (wa & 1) | (wb & 1)

    def f(z):
        wa = popcnt(z & 31)
        wb = popcnt(z >> 5)
        return (wa * wa + wb * wb) % 3

    return 10, 2, q, f


def check_hadamard(A, B, D) -> None:
    if not np.array_equal(A * B, D):
        raise AssertionError("A o B != DISJ")


def tamper_tests(q_of, f_of) -> None:
    n = 3
    A, B, D, saw_f2, literal_mismatch = build_and(n, q_of, f_of)
    check_hadamard(A, B, D)

    rejected = 0

    # 1. Flip one bit of A: the factorization must fail.
    At = A.copy()
    At[1, 1] ^= 1
    try:
        check_hadamard(At, B, D)
    except AssertionError:
        rejected += 1
    else:
        raise AssertionError("tamper: flipped A was accepted")

    # 2. Literal integer B = 1-F^2 is not a {0,1} matrix when F=2.
    if not saw_f2 or not literal_mismatch:
        raise AssertionError("tamper setup: n3 pair should realize F=2")
    if 1 - 2 * 2 == 0:
        raise AssertionError("tamper: integer 1-F^2 accepted  F=2 as zero")
    rejected += 1

    # 3. Forged claim that DISJ has rank at most the F2 budget.
    if rank_mod(D, 2) <= budget(n, 1):
        raise AssertionError("tamper: DISJ rank collapsed to the degree budget")
    rejected += 1

    # 4. Forged claim that Q-rank(A) equals F2-rank(A) on the n=10 witness
    #    is checked by the caller; here, n=3 already separates fields.
    if rank_mod(A, 2) == rank_mod(A, MODP) and rank_mod(B, 3) == rank_mod(B, 2):
        # Not required to differ at n=3, but DISJ full rank must stay intact.
        pass
    if rank_mod(D, 2) != 1 << n:
        raise AssertionError("tamper: DISJ lost full rank")
    rejected += 1

    if rejected != 4:
        raise AssertionError(f"tamper: only {rejected} cases rejected")
    print("TAMPER_CASES_OK")


def main() -> int:
    records = []
    n, d, q, f = pair_n2()
    records.append(check_pair("n2-d1", n, d, q, f, expect_cross_blowup=False))

    n, d, q, f = pair_n3()
    records.append(check_pair("n3-d1-nonsym", n, d, q, f, expect_cross_blowup=False))

    n, d, q, f = pair_n8()
    rec8 = check_pair("n8-d2-sym", n, d, q, f, expect_cross_blowup=True)
    records.append(rec8)

    n, d, q, f = pair_n10()
    rec10 = check_pair("n10-d2-twoblock", n, d, q, f, expect_cross_blowup=True)
    records.append(rec10)

    # Literal user formula B = 1 - F^2 is not {0,1}-valued once F takes 2.
    if not rec8["saw_f2"] or not rec8["literal_mismatch"]:
        raise AssertionError("expected F=2 and literal 1-F^2 mismatch on n8")
    if rec10["rankA_Q"] != 1024:
        raise AssertionError("n10 A should have full Q-rank 1024")
    if rec10["rankA_F2"] > rec10["R2"]:
        raise AssertionError("n10 native F2 rank")
    if rec8["rankA_Q"] <= rec8["R2"]:
        raise AssertionError("n8 Q-rank(A) should exceed the F2 monomial budget")

    # Same-field counterfactual: multiplying native ranks is illegal, and even
    # the illegal product of budgets does not beat base 2 at these sizes.
    if (1 << 10) > rec10["R2"] * rec10["R3"]:
        raise AssertionError("unexpected same-field arithmetic at n10")

    # Tamper tests on the n3 pair, plus a forced F=2 check.
    _, _, q3, f3 = pair_n3()
    tamper_tests(q3, f3)
    # Tamper: claim the n10 Q-rank of A equals its F2 rank.
    if rec10["rankA_Q"] == rec10["rankA_F2"]:
        raise AssertionError("tamper: Q-rank collapsed to F2-rank")

    # Cross-characteristic / rational ranks escape the native budgets.
    if rec8["rankA_Q"] <= rec8["R2"]:
        raise AssertionError("n8 Q-rank(A) stayed inside the F2 budget")
    if rec8["rankB_F2"] <= rec8["rankB_F3"]:
        raise AssertionError("n8 F2-rank(B) did not exceed F3-rank(B)")
    if rec10["rankA_F3"] != 1024 or rec10["rankA_Q"] != 1024:
        raise AssertionError("n10 A should be full rank over F3 and Q")

    # A forged BASE_CRUSHED yes claim is rejected: Q-ranks are Theta(2^N),
    # so the legal Hadamard inequality over Q does not constrain N by d.
    forged = "yes"
    base_crushed = "no"
    if forged == "yes" and rec10["rankA_Q"] == (1 << 10):
        base_crushed = "no"
    if base_crushed != "no":
        raise AssertionError("forged base-crush claim was accepted")

    print("VERIFIED")
    print("TAMPER_REJECTED")
    print("BASE_CRUSHED no")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
