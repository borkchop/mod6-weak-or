"""Independent origin-degree checker for small cubes.

Uses the dual definition: o is the least k such that the origin indicator
lies in the F3-span of evaluations of monomials of degree at most k on Z.
"""
from __future__ import annotations


def origin_degree_span(q: str) -> int:
    n = len(q).bit_length() - 1
    zeros = [x for x in range(1 << n) if q[x] == "0"]
    z = len(zeros)
    index = {x: i for i, x in enumerate(zeros)}
    if 0 not in index:
        raise ValueError("origin missing from Z")
    delta = [0] * z
    delta[index[0]] = 1

    def in_span(basis: list[list[int]], vec: list[int]) -> bool:
        v = vec[:]
        for b in basis:
            piv = next(i for i, a in enumerate(b) if a)
            if v[piv]:
                f = v[piv]
                v = [(v[i] - f * b[i]) % 3 for i in range(z)]
        return all(a == 0 for a in v)

    basis: list[list[int]] = []
    mons = list(range(1 << n))
    mons.sort(key=lambda m: (m.bit_count(), m))
    k = 0
    mi = 0
    while k <= n:
        while mi < len(mons) and mons[mi].bit_count() <= k:
            t = mons[mi]
            mi += 1
            row = [1 if (x & t) == t else 0 for x in zeros]
            # reduce
            v = row[:]
            for b in basis:
                piv = next(i for i, a in enumerate(b) if a)
                if v[piv]:
                    f = v[piv]
                    v = [(v[i] - f * b[i]) % 3 for i in range(z)]
            if any(v):
                piv = next(i for i, a in enumerate(v) if a)
                inv = 1 if v[piv] == 1 else 2
                v = [(inv * a) % 3 for a in v]
                basis.append(v)
        if in_span(basis, delta):
            return k
        k += 1
    return n
