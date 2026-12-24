"""Rank and zero-subspace measurements for binary polynomials.

Used by the Wave 52C audit. The independent verifier recomputes the same
quantities from stored witnesses and does not import this module.
"""

from __future__ import annotations

import numpy as np


def anf_from_values(values: np.ndarray, n: int) -> np.ndarray:
    """Moebius transform: values[x] in {0,1} -> ANF coefficients."""
    a = values.astype(np.uint8).copy()
    for i in range(n):
        step = 1 << i
        for mask in range(1 << n):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    return a


def degree_of_anf(anf: np.ndarray) -> int:
    deg = 0
    for mask, c in enumerate(anf):
        if c:
            deg = max(deg, int(mask).bit_count())
    return deg


def symplectic_rank_quadratic(anf: np.ndarray, n: int) -> int:
    """Rank over F2 of the polar form of the quadratic part.

    The polar matrix B has B[i,j] = coeff of x_i x_j for i != j and 0 on the
    diagonal. The rank is even.
    """
    b = np.zeros((n, n), dtype=np.uint8)
    for i in range(n):
        for j in range(i + 1, n):
            mask = (1 << i) | (1 << j)
            if anf[mask]:
                b[i, j] = 1
                b[j, i] = 1
    return _rank_f2(b)


def _rank_f2(mat: np.ndarray) -> int:
    a = mat.copy().astype(np.uint8)
    rows, cols = a.shape
    rank = 0
    used = [False] * rows
    for c in range(cols):
        piv = None
        for r in range(rows):
            if not used[r] and a[r, c]:
                piv = r
                break
        if piv is None:
            continue
        used[piv] = True
        rank += 1
        for r in range(rows):
            if r != piv and a[r, c]:
                a[r] ^= a[piv]
    return rank


def max_zero_subspace_dim(values: np.ndarray, n: int, node_limit: int = 2_000_000) -> tuple[int, bool]:
    """Largest k such that some k-dimensional linear subspace lies in {x : h(x)=0}.

    h(0) is required to be 0. Returns (dim, exact). exact is False if the
    node limit was hit, in which case dim is a lower bound.
    """
    if values[0] != 0:
        raise ValueError("h(0) must be 0")
    zero = values == 0
    best = 0
    nodes = 0
    exact = True

    def rec(basis: list[int], span: list[int], start: int) -> None:
        nonlocal best, nodes, exact
        if not exact:
            return
        nodes += 1
        if nodes > node_limit:
            exact = False
            return
        best = max(best, len(basis))
        # Candidate extensions: vectors >= start that are zero and whose
        # sum with every current span vector stays zero. Enumerating in
        # increasing order and requiring the new vector to be the least
        # element of its coset would unique-represent subspaces; for a
        # maximum dimension it is enough to try every zero vector that
        # is independent, with a start pointer to avoid permutations.
        for v in range(start, 1 << n):
            if not zero[v]:
                continue
            if v in span:
                continue
            ok = True
            new_span = []
            for s in span:
                w = s ^ v
                if not zero[w]:
                    ok = False
                    break
                new_span.append(w)
            if not ok:
                continue
            rec(basis + [v], span + new_span, v + 1)

    rec([], [0], 1)
    return best, exact


def values_from_anf_symmetric(coeffs: list[int], n: int) -> np.ndarray:
    """h(x) = sum_{k>=1} coeffs[k] * e_k(wt(x)) mod 2. coeffs[0] ignored."""
    from math import comb

    out = np.zeros(1 << n, dtype=np.uint8)
    # weight -> value
    wval = [0] * (n + 1)
    for s in range(n + 1):
        acc = 0
        for k, c in enumerate(coeffs):
            if k == 0 or c == 0:
                continue
            acc ^= (c & 1) & (comb(s, k) & 1)
        wval[s] = acc
    for x in range(1 << n):
        out[x] = wval[x.bit_count()]
    return out
