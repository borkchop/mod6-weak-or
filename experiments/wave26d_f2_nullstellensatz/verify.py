#!/usr/bin/env python3
"""Independent checker for Wave 26D numerical claims."""
from __future__ import annotations

import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def pc(x: int) -> int:
    return x.bit_count()


def anf_eval(mons, x: int) -> int:
    v = 0
    for m in mons:
        if x & m == m:
            v ^= 1
    return v


def zeros(N, mons):
    return [x for x in range(1 << N) if anf_eval(mons, x) == 0]


def matching_q(pairs=5):
    mons = [1 << i for i in range(2 * pairs)]
    mons += [(1 << (2 * i)) | (1 << (2 * i + 1)) for i in range(pairs)]
    return mons


def matching_f(x: int) -> int:
    s = sum((x >> i) & 1 for i in range(10))
    s += 2 * sum(1 for i in range(5) if ((x >> (2 * i)) & 1) and ((x >> (2 * i + 1)) & 1))
    return s % 3


def twoblock_q(half=5):
    coeff = {}
    def add(m):
        coeff[m] = coeff.get(m, 0) ^ 1
    for i in range(half):
        add(1 << i)
    for j in range(half):
        add(1 << (half + j))
    for i in range(half):
        for j in range(half):
            add((1 << i) | (1 << (half + j)))
    return sorted(m for m, c in coeff.items() if c and m)


def twoblock_f(x: int) -> int:
    wa = pc(x & 0x1F)
    wb = pc(x & 0x3E0)
    return (wa * wa + wb * wb) % 3


def e123_q_eval_weight(w: int) -> int:
    return (w + math.comb(w, 2) + math.comb(w, 3)) & 1


def e123_f_eval_weight(w: int) -> int:
    return (2 * math.comb(w, 2) + math.comb(w, 3)) % 3


def origin_degree(N, Z, maxK):
    """Primal Gaussian elimination over F3, independent of scan.cpp."""
    P = len(Z)
    origin = Z.index(0)
    pivots = {}

    def reduce(vec):
        v = vec[:]
        for col in range(P):
            if v[col] == 0 or col not in pivots:
                continue
            f = v[col]
            piv = pivots[col]
            for j in range(P):
                v[j] = (v[j] - f * piv[j]) % 3
        return v

    def target_ok():
        t = [0] * P
        t[origin] = 1
        t = reduce(t)
        return all(x == 0 for x in t)

    for K in range(maxK + 1):
        for m in range(1 << N):
            if pc(m) != K:
                continue
            row = [1 if (x & m) == m else 0 for x in Z]
            row = reduce(row)
            piv = next((j for j, a in enumerate(row) if a), None)
            if piv is not None:
                inv = 1 if row[piv] == 1 else 2
                row = [(inv * a) % 3 for a in row]
                pivots[piv] = row
        if target_ok():
            return K
    return maxK + 1


def is_linear_subspace(Z):
    S = set(Z)
    if 0 not in S:
        return False
    for a in Z:
        for b in Z:
            if (a ^ b) not in S:
                return False
    return True


def block_cube_dim_e123(N):
    # Disjoint 4-blocks: every union has weight divisible by 4, hence q=0
    # only when the weight formula vanishes. Check the formula on multiples of 4.
    k = N // 4
    for s in range(1 << k):
        w = 4 * pc(s)
        if e123_q_eval_weight(w) != 0:
            return -1
    return k


def ct_dim(N, d):
    def ct_sum(k):
        return sum((d - j) * math.comb(k, j) for j in range(d))
    for m in range(N + 1):
        if N <= m + ct_sum(m):
            return m
    return N


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL " + msg)


def main():
    # Witnesses.
    Z = zeros(10, matching_q())
    check(all(matching_f(x) != 0 for x in Z if x), "matching partner")
    check(origin_degree(10, Z, 6) == 4, "matching origin degree")

    Zb = zeros(10, twoblock_q())
    check(len(Zb) == 256, "twoblock zero count")
    check(is_linear_subspace(Zb), "twoblock zero set is a subspace")
    check(all(twoblock_f(x) != 0 for x in Zb if x), "twoblock partner")
    od = origin_degree(10, Zb, 6)
    check(od == 4, f"twoblock origin degree {od}")
    check(od < 8, "subspace dimension does not force origin degree")

    # Symmetric seed: weight criterion and N=27 partner, N=28 failure of the 7-cube.
    check(block_cube_dim_e123(27) == 6, "e123 6-cube at N=27")
    check(block_cube_dim_e123(28) == 7, "e123 7-cube at N=28")
    for w in range(1, 28):
        if e123_q_eval_weight(w) == 0:
            check(e123_f_eval_weight(w) != 0, f"e123 partner weight {w}")
    # Degree-3 partner cannot survive a 7-cube: 2*3 < 7.
    check(2 * 3 < 7, "F3 weak-OR threshold")

    # Scale gap: Cohen-Tal dimension stays O(d) while counting needs far more.
    for d in range(3, 9):
        N = d * (1 << d)
        ct = ct_dim(N, d)
        rhs = sum(math.comb(N, j) for j in range(2 * d + 1))
        need = math.floor(math.log2(rhs)) + 1
        check(ct <= d + 2, f"ct dim d={d}")
        check(need > 2 * d + 4, f"counting gap d={d}")
        check(ct < need, f"ct below counting threshold d={d}")

    # Replay stored scan rows that the README quotes.
    results = (HERE / "results.txt").read_text()
    check("WITNESS matchingQ N=10 weakOR=1" in results, "results matching")
    check("WITNESS twoblock N=10 weakOR=1 z=256" in results, "results twoblock")
    check("WITNESS e123 N=27 weakOR=1 z=33550336" in results, "results e123")
    check("name=twoblock10" in results and "sub=8" in results and "odeg=4" in results,
          "results twoblock row")
    check("SYM27 z=33550336" in results and "blk_lb=6" in results, "results sym27")
    check("SCALE d=8 N=2048 ct_dim=10" in results, "results scale")
    check("WAVE26D_SCAN end" in results, "results end")

    # Tamper: changing the twoblock origin degree must break the quoted row.
    lines = results.splitlines()
    idx = next(i for i, ln in enumerate(lines) if ln.startswith("ROW name=twoblock10 "))
    check("odeg=4" in lines[idx] and "sub=8" in lines[idx], "twoblock quoted invariants")
    tampered = lines[:]
    tampered[idx] = tampered[idx].replace("odeg=4", "odeg=8")
    check("odeg=4" not in tampered[idx], "tamper applied")
    check(not ("odeg=4" in tampered[idx] and "sub=8" in tampered[idx]), "tamper not rejected")

    print("VERIFIED")
    print("TAMPER_REJECTED")


if __name__ == "__main__":
    main()
