#!/usr/bin/env python3
"""GL(4,2) conjugation actions used by the equivariant <4,4,4> searches.

Conjugation by P in GL(4,2) acts by
    U |-> P^T U P^{-T},  V |-> P^T V P^{-T},  W |-> P^{-1} W P
and preserves every Brent equation of <4,4,4> over GF(2).
"""
from __future__ import annotations

import os
import sys
from typing import Dict, Iterable, List, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mm_lib import bits_from_mat, invert_gf2, mat_from_bits, matmul_bits

Term = Tuple[int, int, int]
Mat = List[List[int]]

I4: Mat = [[1 if i == j else 0 for j in range(4)] for i in range(4)]

# Companion matrix of x^3 + x + 1, order 7 in GL(3,2).
S7: Mat = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]
P7: Mat = [
    [0, 0, 1, 0],
    [1, 0, 1, 0],
    [0, 1, 0, 0],
    [0, 0, 0, 1],
]

# Regular representation of Z2 x Z2 on the four basis vectors.
K1: Mat = [
    [0, 1, 0, 0],
    [1, 0, 0, 0],
    [0, 0, 0, 1],
    [0, 0, 1, 0],
]
K2: Mat = [
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [1, 0, 0, 0],
    [0, 1, 0, 0],
]
# Extra involution swapping the two Klein coordinates: generates D4 with K1, K2.
D4X: Mat = [
    [1, 0, 0, 0],
    [0, 0, 1, 0],
    [0, 1, 0, 0],
    [0, 0, 0, 1],
]

# Companion matrix of x^2 + x + 1, order 3 in GL(2,2).
C3: Mat = [[0, 1], [1, 1]]
Q3A: Mat = [
    [0, 1, 0, 0],
    [1, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
]
Q3B: Mat = [
    [0, 1, 0, 0],
    [1, 1, 0, 0],
    [0, 0, 0, 1],
    [0, 0, 1, 1],
]

FAMILIES = {
    "c7": [P7],
    "klein": [K1, K2],
    "d4": [K1, K2, D4X],
    "c3a": [Q3A],
    "c3b": [Q3B],
}


def transpose(M: Mat) -> Mat:
    return [list(row) for row in zip(*M)]


def mat_eq(A: Mat, B: Mat) -> bool:
    return A == B


def group_closure(gens: Sequence[Mat]) -> List[Mat]:
    group = [ [row[:] for row in I4] ]
    changed = True
    while changed:
        changed = False
        for g in list(group):
            for p in gens:
                h = matmul_bits(g, p)
                if not any(mat_eq(h, old) for old in group):
                    group.append(h)
                    changed = True
    return group


def order_of(P: Mat) -> int:
    M = [row[:] for row in I4]
    for k in range(1, 64):
        M = matmul_bits(M, P)
        if mat_eq(M, I4):
            return k
    raise RuntimeError("order exceeded bound")


def conjugate_factors(u: int, v: int, w: int, P: Mat) -> Term:
    pi = invert_gf2(P)
    pt = transpose(P)
    pit = transpose(pi)
    U = matmul_bits(matmul_bits(pt, mat_from_bits(u, 4, 4)), pit)
    V = matmul_bits(matmul_bits(pt, mat_from_bits(v, 4, 4)), pit)
    W = matmul_bits(matmul_bits(pi, mat_from_bits(w, 4, 4)), P)
    return bits_from_mat(U), bits_from_mat(V), bits_from_mat(W)


def conjugate_term(term: Term, P: Mat) -> Term:
    return conjugate_factors(term[0], term[1], term[2], P)


class Action:
    def __init__(self, gens: Sequence[Mat]):
        self.gens = [ [row[:] for row in g] for g in gens ]
        self.group = group_closure(self.gens)
        self.order = len(self.group)
        self.u_maps: List[List[int]] = []
        self.w_maps: List[List[int]] = []
        for g in self.group:
            umap = [0] * 65536
            wmap = [0] * 65536
            for mask in range(65536):
                uu, _, ww = conjugate_factors(mask, mask, mask, g)
                umap[mask] = uu
                wmap[mask] = ww
            self.u_maps.append(umap)
            self.w_maps.append(wmap)

    def apply(self, term: Term, gi: int) -> Term:
        u, v, w = term
        return self.u_maps[gi][u], self.u_maps[gi][v], self.w_maps[gi][w]

    def orbit(self, term: Term) -> List[Term]:
        seen = []
        bag = set()
        for gi in range(self.order):
            img = self.apply(term, gi)
            if img not in bag:
                bag.add(img)
                seen.append(img)
        return seen

    def centralizer_masks(self) -> List[int]:
        """Masks fixed by every group element under the U/V action."""
        out = []
        for mask in range(65536):
            if all(self.u_maps[gi][mask] == mask for gi in range(self.order)):
                # W uses a different action; fixed terms need both.
                out.append(mask)
        return out

    def fixed_factor_masks(self) -> Tuple[List[int], List[int]]:
        ufix = [m for m in range(65536) if all(self.u_maps[gi][m] == m for gi in range(self.order))]
        wfix = [m for m in range(65536) if all(self.w_maps[gi][m] == m for gi in range(self.order))]
        return ufix, wfix

    def basis(self, masks: Sequence[int]) -> List[int]:
        basis: List[int] = []
        for x in masks:
            v = x
            for b in basis:
                v = min(v, v ^ b)
            if v:
                basis.append(v)
                basis.sort(reverse=True)
        # rebuild a spanning set of original masks via Gaussian elimination on values
        pivots: List[int] = []
        span: List[int] = []
        for x in masks:
            v = x
            for b in pivots:
                v = min(v, v ^ b)
            if v:
                pivots.append(v)
                pivots.sort(reverse=True)
                span.append(x)
        return span


def cancel_terms(terms: Iterable[Term]) -> List[Term]:
    counts: Dict[Term, int] = {}
    order: List[Term] = []
    for t in terms:
        if not (t[0] and t[1] and t[2]):
            continue
        if t not in counts:
            order.append(t)
            counts[t] = 0
        counts[t] ^= 1
    return [t for t in order if counts[t] == 1]


def reynolds(terms: Sequence[Term], action: Action) -> List[Term]:
    """Sum of all group images. Valid over GF(2) only when |G| is odd."""
    if action.order % 2 == 0:
        raise ValueError("Reynolds averaging cancels when the group order is even")
    acc: List[Term] = []
    for term in terms:
        for gi in range(action.order):
            acc.append(action.apply(term, gi))
    return cancel_terms(acc)


def decompose(terms: Sequence[Term], action: Action) -> dict:
    remaining = set(terms)
    fixed: List[Term] = []
    orbits: List[Term] = []
    sizes: Dict[int, int] = {}
    while remaining:
        term = min(remaining)
        orb = action.orbit(term)
        missing = [t for t in orb if t not in remaining]
        if missing:
            raise ValueError("scheme is not closed under the group")
        for t in orb:
            remaining.remove(t)
        sizes[len(orb)] = sizes.get(len(orb), 0) + 1
        if len(orb) == 1:
            fixed.append(term)
        else:
            orbits.append(term)
    return {
        "fixed": fixed,
        "orbit_reps": orbits,
        "sizes": {str(k): v for k, v in sorted(sizes.items())},
        "rank": len(terms),
        "n_fixed": len(fixed),
        "n_orbits": len(orbits),
    }


def expand(fixed: Sequence[Term], reps: Sequence[Term], action: Action) -> List[Term]:
    out: List[Term] = []
    for term in fixed:
        out.append(term)
    for term in reps:
        out.extend(action.orbit(term))
    return cancel_terms(out)


def naive_terms() -> List[Term]:
    terms = []
    for i in range(4):
        for k in range(4):
            for j in range(4):
                terms.append((1 << (4 * i + k), 1 << (4 * k + j), 1 << (4 * i + j)))
    return terms


def coordinates(mask: int, basis: Sequence[int]) -> List[int]:
    """Solve mask = XOR of a subset of basis. Basis must be independent."""
    # Gaussian elimination
    rows = []
    for bit in range(16):
        row = 0
        for i, b in enumerate(basis):
            if (b >> bit) & 1:
                row |= 1 << i
        rows.append((row, (mask >> bit) & 1))
    n = len(basis)
    aug = [(row | (rhs << n)) for row, rhs in rows]
    rank = 0
    pivots = [-1] * n
    for col in range(n):
        piv = None
        bit = 1 << col
        for r in range(rank, len(aug)):
            if aug[r] & bit:
                piv = r
                break
        if piv is None:
            continue
        aug[rank], aug[piv] = aug[piv], aug[rank]
        for r in range(len(aug)):
            if r != rank and (aug[r] & bit):
                aug[r] ^= aug[rank]
        pivots[col] = rank
        rank += 1
    for r in range(rank, len(aug)):
        if aug[r] & (1 << n):
            raise ValueError("mask is outside the span")
    sol = [0] * n
    for col in range(n):
        pr = pivots[col]
        if pr >= 0 and (aug[pr] & (1 << n)):
            sol[col] = 1
    recon = 0
    for i, bit in enumerate(sol):
        if bit:
            recon ^= basis[i]
    if recon != mask:
        raise ValueError("coordinate reconstruction failed")
    return sol


def family_action(name: str) -> Action:
    return Action(FAMILIES[name])
