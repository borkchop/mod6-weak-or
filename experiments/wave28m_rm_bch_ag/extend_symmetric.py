#!/usr/bin/env python3
"""Extend the symmetric degree-d pair by extra coordinates with structured couplings."""
from __future__ import annotations

import itertools
from math import comb


def choose_mod(n, k, p):
    if k < 0 or k > n:
        return 0
    return comb(n, k) % p


def eval_sym(weight, coeffs, p):
    s = 0
    for k, a in enumerate(coeffs):
        if k == 0:
            continue
        s += a * choose_mod(weight, k, p)
    return s % p


def search_one_bit(d, n_base, q_base, f_base):
    """q' = q(x) + z * a(x), F' = F(x) + z * b(x), a,b symmetric degree <= d-1
    plus optional dependence on total weight. Also allow a,b to be functions of weight.
    """
    # a, b as symmetric polynomials of degree <= d-1, including constant term
    # (constant term contributes the linear monomial z).
    hits = []
    a_space = list(itertools.product(range(2), repeat=d))  # coeffs of e0..e_{d-1}
    b_space = list(itertools.product(range(3), repeat=d))
    N = n_base + 1
    for a in a_space:
        for b in b_space:
            ok = True
            # enumerate weights of the base and z in {0,1}
            for z in (0, 1):
                for w in range(n_base + 1):
                    if z == 0 and w == 0:
                        continue
                    # q
                    qv = eval_sym(w, (0,) + tuple(q_base), 2)
                    if z:
                        av = 0
                        for k, ck in enumerate(a):
                            av ^= ck * choose_mod(w, k, 2)
                        qv ^= av
                    fv = eval_sym(w, (0,) + tuple(f_base), 3)
                    if z:
                        bv = 0
                        for k, ck in enumerate(b):
                            bv += ck * choose_mod(w, k, 3)
                        fv = (fv + bv) % 3
                    if qv == 0 and fv == 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                hits.append((a, b))
                return hits
    return hits


def search_two_blocks_plus(d=4):
    """N=37 as blocks (18,19) already covered by two-block complete scan."""
    return None


def main():
    # symmetric seeds
    seeds = {
        3: ((1, 1, 1), (0, 2, 1), 27),
        4: ((1, 1, 1, 1), (0, 1, 1, 1), 36),
    }
    for d, (q, f, n) in seeds.items():
        hits = search_one_bit(d, n, q, f)
        print(f"d={d} baseN={n} one-bit symmetric extension hits={len(hits)} {hits[:3]}")

        # try every base length that works, then add one bit
        # already know max base is n

    # broader: any symmetric base pair that works on n_base, extend by 1
    for d, n_target in ((3, 28), (4, 37)):
        n_base = n_target - 1
        found = []
        q_space = [c for c in itertools.product(range(2), repeat=d) if any(c)]
        f_space = [c for c in itertools.product(range(3), repeat=d) if any(c)]
        for q in q_space:
            # base pair must cover 1..n_base
            for f in f_space:
                base_ok = True
                for w in range(1, n_base + 1):
                    qv = eval_sym(w, (0,) + q, 2)
                    fv = eval_sym(w, (0,) + f, 3)
                    if qv == 0 and fv == 0:
                        base_ok = False
                        break
                if not base_ok:
                    continue
                hits = search_one_bit(d, n_base, q, f)
                if hits:
                    found.append((q, f, hits[0]))
                    break
            if found:
                break
        print(f"target d={d} N={n_target} extension found={found[:1]}")


if __name__ == "__main__":
    main()
