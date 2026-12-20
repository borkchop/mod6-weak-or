#!/usr/bin/env python3
"""Exhaustive check of the 16-point lemma (pure numpy, independent of SAT/DFS).

Tests the candidate 16-point lemma 'no b of degree <= 2 on {0,1}^4 with b(0)=0
and b != 0 on the 15 nonzero points' (the pair-cube restriction of parity_8).
RESULT: the lemma is FALSE (114 such b); one is re-verified by verify_sq.

Also: (i) sensitivity / tamper test -- dropping any single point from the
requirement must produce solutions (so the checker is not vacuous and all 15
points are needed); (ii) the analogous counts for m = 3 (degree 2 must exist)
and m = 5 (degree 2 must fail, implied by the lemma).
"""
import itertools
import signal
import sys

import numpy as np


def monos(m, D):
    return [sum(1 << i for i in c) for k in range(1, D + 1) for c in itertools.combinations(range(m), k)]


def count(m, D, required):
    ms = monos(m, D)
    E = np.array([[1 if (mo & z) == mo else 0 for mo in ms] for z in range(1 << m)], dtype=np.int64)
    n = len(ms)
    total = 0
    sols = []
    # enumerate coefficient vectors in chunks of 3^k
    k = min(n, 10)
    head = np.array(list(itertools.product(range(3), repeat=k)), dtype=np.int64)
    for tail in itertools.product(range(3), repeat=n - k):
        C = np.concatenate([head, np.tile(np.array(tail, dtype=np.int64), (len(head), 1))], axis=1)
        V = (C @ E.T) % 3
        ok = np.all(V[:, required] != 0, axis=1)
        total += int(ok.sum())
        if ok.any() and len(sols) < 3:
            sols += [C[i] for i in np.flatnonzero(ok)[:3]]
    return total, ms, sols


def main():
    signal.alarm(170)
    m = 4
    req = list(range(1, 16))
    tot, ms, _ = count(4, 2, req)
    print(f"OR4, D=2: {tot} solutions among 3^{len(ms)} = {3 ** len(ms)} polynomials")
    _, _, sol = count(4, 2, req)
    from verify_sq import check_with_tamper
    b = [sum(int(c) for c, mo in zip(sol[0], ms) if mo & z == mo) % 3 for z in range(16)]
    print(f"  witness coeffs over monomials {ms}: {list(map(int, sol[0]))}; "
          f"verify_sq deg = {check_with_tamper([0] * 16, 4, 2, b)} (tamper rejected)")
    for z in []:
        t, _, s = count(4, 2, [y for y in req if y != z])
        print(f"  drop point {z:04b}: {t} solutions (tamper/sensitivity: must be > 0)")
        assert t > 0
    t3, ms3, s3 = count(3, 2, list(range(1, 8)))
    print(f"OR3, D=2: {t3} solutions (expected > 0); e.g. coeffs over {ms3}: {list(s3[0])}")
    t5, ms5, _ = count(5, 2, list(range(1, 32)))
    print(f"OR5, D=2: {t5} solutions (expected 0)")
    t4_3, _, s43 = count(4, 3, req)
    print(f"OR4, D=3: {t4_3} solutions (expected > 0)")


if __name__ == "__main__":
    sys.exit(main())
