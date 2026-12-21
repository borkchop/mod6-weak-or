#!/usr/bin/env python3
"""Independent replay of the Wave 23C slice-rank obstruction checks.

Recomputes the Boolean embedding, the diagonal cap-set tensor, the
Tardos–Barrington recurrence, and the symmetric degrees, without importing
verify.py. Prints VERIFIED / TAMPER_REJECTED.
"""
from __future__ import annotations

import itertools
import math
import sys

FAILURES: list[str] = []


def check(cond: bool, msg: str) -> None:
    if not cond:
        FAILURES.append(msg)
        print(f"FAIL {msg}", flush=True)


def verified(msg: str) -> None:
    print(f"VERIFIED {msg}", flush=True)


def tamper_rejected(msg: str) -> None:
    print(f"TAMPER_REJECTED {msg}", flush=True)


def f3_sum_zero(x: int, y: int, z: int, n: int) -> bool:
    for i in range(n):
        if (((x >> i) & 1) + ((y >> i) & 1) + ((z >> i) & 1)) % 3:
            return False
    return True


def lemma3_threshold(q: int, d: int, k: int) -> int:
    s = sum((d + 1 - i) * math.comb(k, i) for i in range(1, d + 1))
    return k + (q - 1) * s


def tb_nmax(d: int) -> int:
    n_a = lemma3_threshold(2, d, 2 * d + 1) - 1
    n_b = lemma3_threshold(3, d, d + 1) - 1
    return min(n_a, n_b)


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        res = (res * math.comb(ni, ki)) % p
        n //= p
        k //= p
    return res


def sym_eval(coeffs: tuple[int, ...], w: int, p: int) -> int:
    acc = 0
    for i, c in enumerate(coeffs):
        acc = (acc + c * binom_mod(w, i + 1, p)) % p
    return acc


def symmetric_exists(N: int, d: int) -> bool:
    for aq in itertools.product((0, 1), repeat=d):
        qv = [sym_eval(aq, w, 2) for w in range(N + 1)]
        for bf in itertools.product((0, 1, 2), repeat=d):
            fv = [sym_eval(bf, w, 3) for w in range(N + 1)]
            if all(qv[w] or fv[w] for w in range(1, N + 1)):
                return True
    return False


def min_sym(N: int) -> int:
    for d in range(1, N + 1):
        if symmetric_exists(N, d):
            return d
    return N + 1


def main() -> int:
    # Embedding
    bad = 0
    xor_vs_f3 = 0
    f3_vs_xor = 0
    for n in range(1, 6):
        for x, y, z in itertools.product(range(1 << n), repeat=3):
            eq = x == y == z
            f3 = f3_sum_zero(x, y, z, n)
            if f3 != eq:
                bad += 1
            xor = (x ^ y ^ z) == 0
            if xor and not f3:
                xor_vs_f3 += 1
            if f3 and not xor:
                f3_vs_xor += 1
    check(bad == 0, "replay cap-set identity")
    check(xor_vs_f3 > 0 and f3_vs_xor > 0, "replay XOR/F3 incomparable")
    verified(f"replay: Boolean cube is a cap set in F_3^N for N=1..5")

    # Diagonal tensor on the even 4-cube
    Z = [x for x in range(16) if x.bit_count() % 2 == 0]
    off = 0
    for x, y, z in itertools.product(Z, repeat=3):
        if f3_sum_zero(x, y, z, 4) and not (x == y == z):
            off += 1
    check(off == 0, "replay diagonal on even cube")
    verified(f"replay: cap-set tensor on the even 4-cube is diagonal of size {len(Z)}")

    # TB recurrence
    check(tb_nmax(2) >= 4, "replay tb nmax d=2")
    check(tb_nmax(8) >= 256, "replay tb nmax exponential")
    dlb = {N: min(d for d in range(1, 20) if tb_nmax(d) >= N) for N in range(6, 31)}
    check(all(dlb[N] <= math.ceil(math.log2(N)) + 3 for N in dlb), "replay TB log")
    verified("replay: Tardos–Barrington degree lower bound is O(log N) on N=6..30")

    # Symmetric exact, independent enumeration
    expect = {}
    prev = 1
    for N in range(6, 31):
        d = prev
        while not symmetric_exists(N, d):
            d += 1
        expect[N] = d
        prev = d
        print(f"  replay symmetric N={N} d={d}", flush=True)
    check(expect[8] == 2 and expect[9] == 3, "replay symmetric jump at N=9")
    check(expect[27] == 3 and expect[28] == 4, "replay symmetric jump at N=28")
    verified("replay: exact symmetric min-degree for N=6..30")

    # Tamper: XOR tensor claimed diagonal
    xor_diag = all(
        ((x ^ y ^ z) != 0) or (x == y == z)
        for x, y, z in itertools.product(range(4), repeat=3)
    )
    check(not xor_diag, "replay XOR not diagonal")
    tamper_rejected("replay: XOR-sum tensor claimed diagonal on {0,1}^2")

    # Tamper: mutated symmetric degree
    check(expect[8] != 3, "replay tamper setup")
    tamper_rejected("replay: claimed symmetric degree 3 at N=8")

    if FAILURES:
        print("FAILED", len(FAILURES), flush=True)
        return 1
    print("ALL_VERIFIED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
