#!/usr/bin/env python3
"""C5 sandwich algebra for <4,4,4> over GF(2), standard Brent convention.

Input conjugation by T acts on scheme coefficients by the dual sandwich

    U |-> T^{-T} U T^T,   V |-> T^{-T} V T^T,   W |-> T W T^{-1}.

This is the unique linear action that preserves the entrywise pairing
<U, A> = sum U_ij A_ij when inputs transform by A |-> T A T^{-1}.
"""
from __future__ import annotations

import itertools
from typing import Iterable

import gf2mat as g

# S companion of x^4 + x + 1, order 15. T = S^3 has order 5.
S = g.companion([1, 1, 0, 0])
T = g.mat_pow(S, 3)
TINV = g.inv(T)
TT = g.transpose(T)
TTINV = g.inv(TT)


def dual_U(M: int, P: int = T) -> int:
    """Coefficient transform of U or V under input sandwich by P."""
    Pt = g.transpose(P)
    return g.mul(g.mul(g.inv(Pt), M), Pt)


def dual_W(M: int, P: int = T) -> int:
    return g.conj(P, g.inv(P), M)


def act_term(term: tuple[int, int, int], P: int = T) -> tuple[int, int, int]:
    U, V, W = term
    return dual_U(U, P), dual_U(V, P), dual_W(W, P)


def field_basis(gen: int) -> list[int]:
    basis = []
    P = g.identity()
    for _ in range(4):
        basis.append(P)
        P = g.mul(P, gen)
    return basis


def span(basis: list[int]) -> list[int]:
    out = []
    for mask in range(1 << len(basis)):
        v = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                v ^= b
        out.append(v)
    return out


# Fixed factors under the dual C5 action.
# U, V fixed  <=>  commute with T^T  <=>  F_2[T^T]
# W fixed      <=>  commute with T    <=>  F_2[T]
FIELD_UV = span(field_basis(TT))          # 16 matrices
FIELD_W = span(field_basis(T))            # 16 matrices
FIELD_UV_NZ = [m for m in FIELD_UV if m]
FIELD_W_NZ = [m for m in FIELD_W if m]


def fixed_terms() -> list[tuple[int, int, int]]:
    return list(itertools.product(FIELD_UV_NZ, FIELD_UV_NZ, FIELD_W_NZ))


def normalizer(P: int = T) -> list[int]:
    powers = {g.mat_pow(P, k) for k in range(5)}
    out = []
    for m in range(1 << 16):
        try:
            mi = g.inv(m)
        except ValueError:
            continue
        if g.conj(m, mi, P) in powers:
            out.append(m)
    return out


def brent_residual(terms: list[tuple[int, int, int]]) -> int:
    bad = 0
    for i, j, k, l, a, b in itertools.product(range(4), repeat=6):
        target = 1 if (j == k and i == a and l == b) else 0
        s = 0
        for U, V, W in terms:
            s ^= g.get(U, i, j) & g.get(V, k, l) & g.get(W, a, b)
        if s != target:
            bad += 1
    return bad


def random_products(terms: list[tuple[int, int, int]], trials: int = 10000, seed: int = 1) -> int:
    rng = seed & 0x7FFFFFFF
    ok = 0
    for _ in range(trials):
        rng = (1103515245 * rng + 12345) & 0x7FFFFFFF
        A = rng & 0xFFFF
        rng = (1103515245 * rng + 12345) & 0x7FFFFFFF
        B = rng & 0xFFFF
        acc = 0
        for U, V, W in terms:
            if g.trace_pair(U, A) and g.trace_pair(V, B):
                acc ^= W
        if acc == g.mul(A, B):
            ok += 1
    return ok


def verify(terms: list[tuple[int, int, int]], trials: int = 10000) -> dict:
    nonzero = [(U, V, W) for U, V, W in terms if U and V and W]
    bad = brent_residual(nonzero)
    ok = random_products(nonzero, trials=trials)
    return {
        "rank": len(nonzero),
        "brent_bad": bad,
        "brent_total": 4096,
        "random_ok": ok,
        "random_trials": trials,
        "valid": bad == 0 and ok == trials and len(nonzero) == len(terms),
    }


def orbit(term: tuple[int, int, int], gens: list[int] | None = None) -> list[tuple[int, int, int]]:
    """Orbit under the dual action of the listed group elements' generated action.

    If gens is None, use <T>.
    """
    if gens is None:
        gens = [T]
    seen = {term}
    stack = [term]
    while stack:
        cur = stack.pop()
        for P in gens:
            nxt = act_term(cur, P)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return list(seen)


def is_invariant(terms: Iterable[tuple[int, int, int]], P: int = T) -> bool:
    s = set(terms)
    return all(act_term(t, P) in s for t in s)


def gm61_phi_frame() -> list[tuple[int, int, int]]:
    """Grochow-Moore lattice 61 in the quotient frame, standard convention."""

    def canon(v5: int) -> int:
        if (v5 >> 4) & 1:
            v5 ^= 0b11111
        return v5 & 0xF

    def outer(p4: int, d5: int) -> int:
        m = 0
        for col in range(4):
            if (d5 >> col) & 1:
                for row in range(4):
                    if (p4 >> row) & 1:
                        m |= g.bit(row, col)
        return m

    terms = [(g.identity(), g.identity(), g.identity())]
    for i, j, k in itertools.product(range(5), repeat=3):
        if len({i, j, k}) < 3:
            continue
        pi, pj, pk = canon(1 << i), canon(1 << j), canon(1 << k)
        U = outer(pi, (1 << j) ^ (1 << i))
        V = outer(pj, (1 << k) ^ (1 << j))
        W = g.transpose(outer(pk, (1 << i) ^ (1 << k)))
        terms.append((U, V, W))
    return terms


def phi_shift() -> int:
    return g.companion([1, 1, 1, 1])


def find_conjugator(src: int, dst: int) -> int:
    for m in range(1 << 16):
        try:
            mi = g.inv(m)
        except ValueError:
            continue
        if g.conj(m, mi, src) == dst:
            return m
    raise RuntimeError("not conjugate")


def transport_term(term: tuple[int, int, int], F: int) -> tuple[int, int, int]:
    """Change of input basis A |-> F A F^{-1}, dualized onto coefficients.

    U' = F^{-T} U F^T, V' similarly, W' = F W F^{-1}.
    """
    return act_term(term, F)


def gm61_symmetry_generator() -> int:
    """Order-5 matrix whose dual sandwich preserves the Phi-frame GM61 scheme.

    The lattice 5-cycle is Phi, but standard-convention coefficients transform by
    the dual sandwich of Phi^{-T}.
    """
    Phi = phi_shift()
    return g.inv(g.transpose(Phi))


def gm61_T_frame() -> list[tuple[int, int, int]]:
    """GM61 transported into the T = S^3 frame, invariant under dual sandwich by T."""
    P = gm61_symmetry_generator()
    F = find_conjugator(P, T)
    return [transport_term(t, F) for t in gm61_phi_frame()]


def scheme_to_json(terms: list[tuple[int, int, int]], meta: dict) -> dict:
    return {
        "rank": len(terms),
        "field": "Z2",
        "convention": "standard",
        "u": [g.to_rows(U) for U, V, W in terms],
        "v": [g.to_rows(V) for U, V, W in terms],
        "w": [g.to_rows(W) for U, V, W in terms],
        "meta": meta,
    }
