#!/usr/bin/env python3
"""Independent Python verifier for Wave 26C witnesses and negative censuses."""
from __future__ import annotations

import sys

import numpy as np


def popcnt(x: int) -> int:
    return x.bit_count()


def anf_degree(values, n, mod):
    a = values[:]
    N = 1 << n
    for i in range(n):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                if mod == 2:
                    a[mask] ^= a[mask ^ bit]
                else:
                    a[mask] = (a[mask] - a[mask ^ bit]) % 3
    deg = 0
    for mask, c in enumerate(a):
        if c % mod:
            deg = max(deg, mask.bit_count())
    return deg


def cube_ok(qv, Fv, need_degree=True):
    n = (len(qv)).bit_length() - 1
    if qv[0] or Fv[0]:
        return False, 0, 0, 1
    bad = 0
    for x in range(1, 1 << n):
        if qv[x] == 0 and Fv[x] == 0:
            bad += 1
    if not need_degree:
        return bad == 0, -1, -1, bad
    dq = anf_degree(qv, n, 2)
    dF = anf_degree(Fv, n, 3)
    return bad == 0, dq, dF, bad


def revpair(N, a=1, b=5):
    qv, Fv = [], []
    for x in range(1 << N):
        s = pr = 0
        for i in range(N):
            s += (x >> i) & 1
        for i in range(N):
            j = N - 1 - i
            if i < j:
                pr += ((x >> i) & 1) & ((x >> j) & 1)
        P = a * s + b * pr
        qv.append(P % 2)
        Fv.append(P % 3)
    return qv, Fv


def two_block():
    N = 10
    qv, Fv = [], []
    for x in range(1 << N):
        wA = popcnt(x & 31)
        wB = popcnt((x >> 5) & 31)
        qv.append((wA & 1) | (wB & 1))
        Fv.append((wA * wA + wB * wB) % 3)
    return qv, Fv


def circulant(N, lin, qc, mod):
    H = N // 2
    tab = []
    for x in range(1 << N):
        v = 0
        for i in range(N):
            if (x >> i) & 1:
                v += lin
        for i in range(N):
            if not ((x >> i) & 1):
                continue
            for j in range(i + 1, N):
                if not ((x >> j) & 1):
                    continue
                dist = j - i
                k = dist if dist < N - dist else N - dist
                v += qc[k]
        tab.append(v % mod)
    return tab


def binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(1, k + 1):
        r = r * (n - k + i) // i
    return r


def main():
    verified = 0
    tamper = 0
    fail = 0

    def check(name, qv, Fv, dmax):
        nonlocal verified, tamper, fail
        ok, dq, dF, bad = cube_ok(qv, Fv)
        if ok and max(dq, dF) <= dmax:
            print(f"VERIFIED {name} deg=({dq},{dF})")
            verified += 1
        else:
            print(f"FAIL {name} ok={ok} bad={bad} deg=({dq},{dF})")
            fail += 1
        qt, Ft = qv[:], Fv[:]
        # Force a nonempty common zero.
        qt[1] = 0
        Ft[1] = 0
        ok2, _, _, _ = cube_ok(qt, Ft)
        if not ok2:
            print(f"TAMPER_REJECTED {name}")
            tamper += 1
        else:
            print(f"TAMPER_SURVIVED {name}")
            fail += 1

    q, F = revpair(10)
    check("revpair_d2_n10", q, F, 2)
    q, F = two_block()
    check("two_block_d2_n10", q, F, 2)

    # Circulant witness at N=10: lin=1, only distance-5 pairs, F lin=2 and distance-5 coeff 1.
    qc = [0, 0, 0, 0, 0, 1]
    fc = [0, 0, 0, 0, 0, 1]
    q = circulant(10, 1, qc, 2)
    F = circulant(10, 2, fc, 3)
    check("circulant_d2_n10", q, F, 2)

    # Symmetric d=3 at N=27 by weights, and N=28 must fail.
    def sym_ok(N):
        for w in range(1, N + 1):
            qq = (binom(w, 1) + binom(w, 2) + binom(w, 3)) & 1
            FF = (2 * binom(w, 2) + binom(w, 3)) % 3
            if qq == 0 and FF == 0:
                return False
        return True

    if sym_ok(27) and not sym_ok(28):
        print("VERIFIED sym_d3_n27_weight")
        verified += 1
    else:
        print("FAIL sym_d3_n27_weight")
        fail += 1
    # Tamper the ternary rule.
    tamper_ok = True
    for w in range(1, 28):
        qq = (binom(w, 1) + binom(w, 2) + binom(w, 3)) & 1
        FF = (binom(w, 2) + binom(w, 3)) % 3
        if qq == 0 and FF == 0:
            tamper_ok = False
    if not tamper_ok:
        print("TAMPER_REJECTED sym_d3_n27_weight")
        tamper += 1
    else:
        print("TAMPER_SURVIVED sym_d3_n27_weight")
        fail += 1

    # Negative: reverse-pair coefficients never give a degree-2 pair at N=11.
    hits = 0
    for a in range(6):
        for b in range(6):
            qv, Fv = revpair(11, a, b)
            ok, dq, dF, _ = cube_ok(qv, Fv)
            if ok and max(dq, dF) <= 2:
                hits += 1
    if hits == 0:
        print("VERIFIED revpair_coeff_n11_hits_0")
        verified += 1
    else:
        print(f"FAIL revpair N=11 hits={hits}")
        fail += 1
    # Tamper: the same scan at N=10 must find hits; a checker that reports 0 is wrong.
    hits10 = 0
    for a in range(6):
        for b in range(6):
            qv, Fv = revpair(10, a, b)
            ok, dq, dF, _ = cube_ok(qv, Fv)
            if ok and max(dq, dF) <= 2:
                hits10 += 1
    if hits10 > 0:
        print("TAMPER_REJECTED revpair_n11_scan_claim_on_n10")
        tamper += 1
    else:
        print("TAMPER_SURVIVED revpair scan lost the N=10 hits")
        fail += 1

    # Negative census: every circulant quadratic pair at N=11 fails.
    N, H = 11, 5
    LIM = 1 << N
    weights = np.array([x.bit_count() for x in range(LIM)], dtype=np.int16)
    dist_counts = np.zeros((LIM, H + 1), dtype=np.int16)
    for x in range(LIM):
        for i in range(N):
            if not ((x >> i) & 1):
                continue
            for j in range(i + 1, N):
                if not ((x >> j) & 1):
                    continue
                dist = j - i
                k = dist if dist < N - dist else N - dist
                dist_counts[x, k] += 1
    hits = 0
    checked = 0
    for qm in range(1 << (H + 1)):
        linq = qm & 1
        qc = np.zeros(H + 1, dtype=np.int16)
        for k in range(1, H + 1):
            qc[k] = (qm >> k) & 1
        qv = (linq * weights + dist_counts @ qc) % 2
        fcount = 3 ** (H + 1)
        for fm in range(fcount):
            t = fm
            linf = t % 3
            t //= 3
            fc = np.zeros(H + 1, dtype=np.int16)
            for k in range(1, H + 1):
                fc[k] = t % 3
                t //= 3
            Fv = (linf * weights + dist_counts @ fc) % 3
            checked += 1
            common = np.logical_and(qv[1:] == 0, Fv[1:] == 0)
            if qv[0] == 0 and Fv[0] == 0 and not bool(common.any()):
                hits += 1
    if checked == 46656 and hits == 0:
        print("VERIFIED circulant_d2_n11_hits_0 checked=46656")
        verified += 1
    else:
        print(f"FAIL circulant N=11 checked={checked} hits={hits}")
        fail += 1
    # Tamper the census by accepting a pair with a forced common zero.
    qv = circulant(11, 1, [0, 0, 0, 0, 0, 1], 2)
    Fv = circulant(11, 2, [0, 0, 0, 0, 0, 1], 3)
    qv[1] = 0
    Fv[1] = 0
    ok, _, _, _ = cube_ok(qv, Fv)
    if not ok:
        print("TAMPER_REJECTED circulant_n11_forced_common_zero")
        tamper += 1
    else:
        print("TAMPER_SURVIVED circulant_n11_forced_common_zero")
        fail += 1

    print(f"VERIFIED {verified}")
    print(f"TAMPER_REJECTED {tamper}")
    print(f"FAIL {fail}")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
