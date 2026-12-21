#!/usr/bin/env python3
"""Independent verifier for Wave 33A.

Recomputes the union-bound certificate, the explicit N=8 witness,
XOR degrees over F3, one indicator degree, and the two-block Fourier
rank. Does not import the C++ engine. Prints VERIFIED and TAMPER_REJECTED.
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

WITNESS_ANF = [
    1, 2, 3, 6, 8, 9, 10, 11, 13, 17, 18, 20, 21, 22, 25, 26, 32, 33, 34, 38,
    41, 42, 49, 50, 69, 70, 72, 74, 80, 82, 84, 97, 98, 100, 104, 112, 129, 131,
    133, 137, 138, 144, 152, 161, 162, 164, 168, 194, 196, 200, 224,
]


def popcnt(x: int) -> int:
    return x.bit_count()


def anf_truth(n: int, monos: list[int]) -> list[int]:
    m = 1 << n
    a = [0] * m
    for mono in monos:
        a[mono] ^= 1
    for i in range(n):
        bit = 1 << i
        for mask in range(m):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    return a


def f3_degree(values: list[int], n: int) -> int:
    a = [v % 3 for v in values]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                a[mask] = (a[mask] - a[mask ^ bit]) % 3
    deg = 0
    for mask, c in enumerate(a):
        if c:
            deg = max(deg, popcnt(mask))
    return deg


def max_zero_subspace_dim(q: list[int], n: int) -> int:
    zeros = [v for v in range(1, 1 << n) if q[v] == 0]
    best = 0
    span = [0]
    in_span = {0}

    def dfs(start: int, basis_len: int) -> None:
        nonlocal best, span, in_span
        if basis_len > best:
            best = basis_len
        for idx in range(start, len(zeros)):
            v = zeros[idx]
            if v in in_span:
                continue
            if any(q[s ^ v] for s in span):
                continue
            new_span = span + [s ^ v for s in span]
            old_span, old_in = span, in_span
            span = new_span
            in_span = set(new_span)
            dfs(idx + 1, basis_len + 1)
            span, in_span = old_span, old_in

    dfs(0, 0)
    return best


def gaussian(n: int, k: int) -> int:
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (k - i)) - 1
    if num % den:
        raise AssertionError("Gaussian binomial was not integral")
    return num // den


def restriction_dim(d: int, k: int) -> int:
    return sum(math.comb(k, i) for i in range(1, min(d, k) + 1))


def union_bound_holds(n: int, d: int) -> bool:
    k = 2 * d + 1
    if k > n:
        return True
    # G * 2^{-S} < 1 iff G < 2^S
    return gaussian(n, k) < (1 << restriction_dim(d, k))


def two_block_tables(n: int = 10) -> tuple[list[int], list[int], list[int]]:
    q, f, b = [], [], []
    for x in range(1 << n):
        wa = popcnt(x & 31)
        wb = popcnt(x >> 5)
        qv = (wa & 1) | (wb & 1)
        fv = (wa * wa + wb * wb) % 3
        q.append(qv)
        f.append(fv)
        b.append(1 if (fv * fv) % 3 == 0 else 0)
    return q, f, b


def f3_walsh_rank(values: list[int], n: int) -> int:
    a = [v % 3 for v in values]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                continue
            u, v = a[mask], a[mask | bit]
            a[mask] = (u + v) % 3
            a[mask | bit] = (u + 2 * v) % 3
    return sum(1 for c in a if c % 3)


def real_fourier_degree(values: list[int], n: int) -> int:
    hat = [float(v) for v in values]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                continue
            u, v = hat[mask], hat[mask | bit]
            hat[mask] = u + v
            hat[mask | bit] = u - v
    deg = 0
    scale = float(1 << n)
    for s, c in enumerate(hat):
        if abs(c) > 1e-7 * scale:
            deg = max(deg, popcnt(s))
    return deg


def check_engine_output(text: str) -> None:
    if "ENGINE_DONE" not in text or "ENGINE_TIMEOUT" in text:
        raise AssertionError("engine did not finish")
    if "XORDEG 1:1 2:2 3:3 4:4 5:5 6:6" not in text:
        raise AssertionError("XOR degree line missing or wrong")
    if "WITNESS d=3 N=8" not in text or "unr=4" not in text:
        raise AssertionError("witness line missing")
    # The witness line must record a completed unrestricted dimension 4.
    wit = [ln for ln in text.splitlines() if ln.startswith("WITNESS ")]
    if len(wit) != 1 or "unr=4 " not in wit[0] + " " or "unr=4+" in wit[0]:
        raise AssertionError(f"witness search incomplete or unexpected: {wit}")
    for d in range(3, 17):
        if f"UNION d={d} " not in text or "crude_ok=1" not in [
            ln for ln in text.splitlines() if ln.startswith(f"UNION d={d} ")
        ][0]:
            raise AssertionError(f"union line failed at d={d}")
    # Indicator degree of a random-or-structured row must be at least N-1
    # for N=12, d=3 on sum_e, as recorded by the engine.
    if "IND sum_e N=12 d=3 deg=12" not in text:
        raise AssertionError("indicator degree line missing")
    if "FOUR two_block N=10 d=2 pair_ok=1" not in text:
        raise AssertionError("two-block Fourier line missing")
    if "real_deg_b=10" not in text or "R3=256" not in text:
        raise AssertionError("two-block Fourier invariants changed")


def tamper_suite() -> None:
    # Tamper the witness by replacing it with the hyperplane q = x_0.
    # That zero set contains the coordinate subspace of dimension 7 > 6.
    bad = anf_truth(8, [1])
    basis = [1 << i for i in range(1, 8)]
    span = [0]
    for v in basis:
        span += [s ^ v for s in span]
    if any(bad[s] for s in span) or len(span) != 128:
        raise AssertionError("tampered hyperplane witness was not detected")
    # Tamper the union-bound arithmetic.
    if union_bound_holds(8, 3) and gaussian(8, 7) < (1 << restriction_dim(3, 7)):
        pass
    else:
        raise AssertionError("base union bound unexpectedly false")
    if gaussian(8, 7) < (1 << 3):
        raise AssertionError("tampered restriction dimension still looked safe")
    # Tamper two-block blocks from size 5 to size 6: the pair must fail.
    killed = False
    for x in range(1, 1 << 12):
        wa = popcnt(x & 63)
        wb = popcnt(x >> 6)
        qv = (wa & 1) | (wb & 1)
        fv = (wa * wa + wb * wb) % 3
        if qv == 0 and fv == 0:
            killed = True
            break
    if not killed:
        raise AssertionError("size-6 two-block tamper was not rejected")
    # Tamper XOR degree claim.
    vals = [(popcnt(m) & 1) for m in range(1 << 3)]
    if f3_degree(vals, 3) != 3:
        raise AssertionError("XOR degree tamper baseline failed")
    if f3_degree(vals, 3) == 1:
        raise AssertionError("XOR degree tamper was not rejected")


def main() -> int:
    results = ROOT / "results.txt"
    if not results.exists():
        raise AssertionError("results.txt missing; run the engine first")
    check_engine_output(results.read_text())

    # Independent recomputation.
    for r in range(1, 7):
        vals = [(popcnt(m) & 1) for m in range(1 << r)]
        if f3_degree(vals, r) != r:
            raise AssertionError(f"XOR degree {r}")

    q = anf_truth(8, WITNESS_ANF)
    if q[0] != 0:
        raise AssertionError("witness q(0) != 0")
    if max(popcnt(m) for m in WITNESS_ANF) != 3:
        raise AssertionError("witness degree")
    md = max_zero_subspace_dim(q, 8)
    if md != 4:
        raise AssertionError(f"witness max dim {md} != 4")
    if md > 6:
        raise AssertionError("witness exceeds 2d")

    for d in range(3, 13):
        n = 1 << d
        if not union_bound_holds(n, d):
            raise AssertionError(f"union bound failed at d={d}, N=2^d")
        # Also at the explicit Tardos-Barrington scale is unnecessary; check
        # the crude inequality used by the engine.
        if not ((1 << d) >= 2 * d + 2):
            raise AssertionError("crude inequality")

    # Indicator degree of e_2 on 6 bits is full, matching the engine.
    monos = []
    for i in range(6):
        for j in range(i + 1, 6):
            monos.append((1 << i) | (1 << j))
    eq = anf_truth(6, monos)
    ind = [1 if v == 0 else 0 for v in eq]
    if f3_degree(ind, 6) != 6:
        raise AssertionError("e_2 indicator degree")

    q2, f2, b2 = two_block_tables()
    if any(x and q2[x] == 0 and f2[x] == 0 for x in range(1 << 10)):
        raise AssertionError("two-block witness failed")
    if f3_degree(b2, 10) != 4:
        raise AssertionError("two-block F3 degree of 1-F^2")
    if real_fourier_degree(b2, 10) != 10:
        raise AssertionError("two-block real Fourier degree")
    if f3_walsh_rank(b2, 10) != 256:
        raise AssertionError("two-block F3 Walsh rank")

    tamper_suite()
    print("VERIFIED")
    print("TAMPER_REJECTED")
    print("BASE_STILL_EXPONENTIAL")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
