#!/usr/bin/env python3
"""Explore the C5 sandwich action on M_4(F_2) and build the Grochow-Moore 61."""
from __future__ import annotations

import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def singer_and_c5():
    # Task: S = companion of x^4 + x + 1, T = S^3.
    # x^4 + x + 1: c0=1, c1=1, c2=0, c3=0
    S = g.companion([1, 1, 0, 0])
    assert g.order(S) == 15, g.order(S)
    T = g.mat_pow(S, 3)
    assert g.order(T) == 5, g.order(T)
    # Also the Phi_5 companion used by Chen
    Phi = g.companion([1, 1, 1, 1])  # x^4 + x^3 + x^2 + x + 1
    assert g.order(Phi) == 5
    return S, T, Phi


def centralizer(T: int) -> list[int]:
    Tinv = g.inv(T)
    out = []
    for m in range(1 << 16):
        if g.conj(T, Tinv, m) == m:
            out.append(m)
    return out


def field_powers(T: int) -> list[int]:
    """F_2[T] as powers of a primitive element, plus 0. Return nonzero field elts."""
    # Centralizer is F_2[T] only if minpoly of T is degree 4.
    cents = centralizer(T)
    # Build F_2[T]
    poly = []
    P = g.identity()
    for _ in range(4):
        poly.append(P)
        P = g.mul(P, T)
    # span
    span = set()
    for mask in range(16):
        v = 0
        for i in range(4):
            if (mask >> i) & 1:
                v ^= poly[i]
        span.add(v)
    return cents, sorted(span)


def normalizer(T: int) -> list[int]:
    """N = { M in GL(4,2) : M T M^{-1} in <T> }."""
    powers = {g.mat_pow(T, k) for k in range(5)}
    N = []
    # Enumerating all 20160 GL elements via invertible matrices
    for m in range(1 << 16):
        try:
            minv = g.inv(m)
        except ValueError:
            continue
        if g.conj(m, minv, T) in powers:
            N.append(m)
    return N


def verify_scheme(terms, random_trials=1000, seed=1) -> dict:
    """terms: list of (U,V,W) ints. Brent + random products."""
    brent_bad = 0
    for i, j, k, l, a, b in itertools.product(range(4), repeat=6):
        target = 1 if (j == k and i == a and l == b) else 0
        s = 0
        for U, V, W in terms:
            s ^= g.get(U, i, j) & g.get(V, k, l) & g.get(W, a, b)
        if s != target:
            brent_bad += 1
    # random products
    rng = seed
    def rnd():
        nonlocal rng
        rng = (1103515245 * rng + 12345) & 0x7FFFFFFF
        return rng & 0xFFFF

    rand_ok = 0
    for _ in range(random_trials):
        A = rnd()
        B = rnd()
        C = g.mul(A, B)
        # reconstruct
        acc = 0
        for U, V, W in terms:
            if g.trace_pair(U, A) and g.trace_pair(V, B):
                acc ^= W
        if acc == C:
            rand_ok += 1
    nonzero = sum(1 for U, V, W in terms if U and V and W)
    return {
        "rank": nonzero,
        "brent_bad": brent_bad,
        "brent_total": 4096,
        "random_ok": rand_ok,
        "random_trials": random_trials,
        "valid": brent_bad == 0 and rand_ok == random_trials and nonzero == len(terms),
    }


def is_c5_invariant(terms, T: int) -> bool:
    Tinv = g.inv(T)
    s = set(terms)
    for U, V, W in terms:
        img = (g.conj(T, Tinv, U), g.conj(T, Tinv, V), g.conj(T, Tinv, W))
        if img not in s:
            return False
    return True


def gm61_terms():
    """Grochow-Moore integral scheme, n=4, reduced mod 2.

    V = {x in F_2^5 : sum x_i = 0}, dim 4.
    Basis of V: b_r = e_r + e_4 for r=0,1,2,3.
    p_i = proj of e_i onto V along <all-ones>? Over GF(2), all-ones has odd weight,
    so F_2^5 = V ⊕ <1>. proj_V(x) = x + (sum x) * 1.

    The lattice formula (K-0913):
      <n,n,n> = I⊗I⊗I + sum_{distinct i,j,k} (p_i d_ji) ⊗ (p_j d_kj) ⊗ (p_k d_ik)

    Interpretation used here:
      d_xy = e_x + e_y  (sum-zero, hence in V)
      p_i  = proj(e_i) in V
      matrix p ⊗ d  means the rank-1 map v |-> <d, v> p, with the coordinate pairing.
    """
    # Build V coordinates
    def to_v(vec5):
        # vec5: 5-bit sum-zero vector -> 4 coordinates in basis b_r = e_r + e_4
        # A sum-zero vector x satisfies x4 = x0+x1+x2+x3.
        # x = sum_r x_r (e_r + e_4) because sum_r x_r = x4, and the e_4 coefficient
        # becomes sum_r x_r = x4. The e_r coefficient is x_r. Good.
        assert (vec5.bit_count() & 1) == 0
        return vec5 & 0xF

    def proj(vec5):
        s = vec5.bit_count() & 1
        if s:
            vec5 ^= 0b11111
        return to_v(vec5)

    def pair(d_v, x_v):
        # coordinate pairing on the 4-bit V coordinates
        return (d_v & x_v).bit_count() & 1

    def outer(p_v, d_v):
        # matrix of v |-> pair(d, v) * p, in the V basis (row-major bits)
        m = 0
        for col in range(4):
            if (d_v >> col) & 1:
                # column `col` equals p
                for row in range(4):
                    if (p_v >> row) & 1:
                        m |= g.bit(row, col)
        return m

    terms = []
    I = g.identity()
    terms.append((I, I, I))
    for i, j, k in itertools.product(range(5), repeat=3):
        if len({i, j, k}) < 3:
            continue
        p_i = proj(1 << i)
        p_j = proj(1 << j)
        p_k = proj(1 << k)
        d_ji = to_v((1 << j) ^ (1 << i))
        d_kj = to_v((1 << k) ^ (1 << j))
        d_ik = to_v((1 << i) ^ (1 << k))
        U = outer(p_i, d_ji)
        V = outer(p_j, d_kj)
        W = outer(p_k, d_ik)
        terms.append((U, V, W))
    return terms


def main():
    S, T, Phi = singer_and_c5()
    print("S order", g.order(S), "T=S^3 order", g.order(T), "Phi order", g.order(Phi))
    print("T rows", g.to_rows(T))
    print("Phi rows", g.to_rows(Phi))

    cents, span = field_powers(T)
    print("centralizer size", len(cents), "F2[T] size", len(span), "equal", set(cents) == set(span))
    nonzero = [m for m in cents if m]
    print("nonzero centralizer", len(nonzero))

    # conjugacy of T and Phi
    # search for M with M T M^{-1} = Phi
    found = None
    for m in range(1 << 16):
        try:
            minv = g.inv(m)
        except ValueError:
            continue
        if g.conj(m, minv, T) == Phi:
            found = m
            break
    print("T conjugate to Phi?", found is not None)

    print("enumerating normalizer...")
    Nrm = normalizer(T)
    print("normalizer order", len(Nrm))

    # involutions in the normalizer
    invs = []
    for m in Nrm:
        if m != g.identity() and g.mul(m, m) == g.identity():
            # action on T
            img = g.conj(m, g.inv(m), T)
            kind = "commute" if img == T else ("invert" if img == g.mat_pow(T, 4) else "other")
            invs.append((m, kind, g.to_rows(m)))
    print("normalizer involutions", len(invs))
    kinds = {}
    for _, kind, _ in invs:
        kinds[kind] = kinds.get(kind, 0) + 1
    print("involution kinds", kinds)

    # transpose of T
    Tt = g.transpose(T)
    print("T^T order", g.order(Tt), "T^T in <T>?", Tt in {g.mat_pow(T, k) for k in range(5)})

    # GM61
    terms = gm61_terms()
    print("GM terms", len(terms), "unique", len(set(terms)))
    zero = sum(1 for t in terms if 0 in t)
    print("zero factors", zero)
    rep = verify_scheme(terms, random_trials=200, seed=1)
    print("GM verify", rep)
    print("GM C5-invariant under T?", is_c5_invariant(terms, T))
    print("GM C5-invariant under Phi?", is_c5_invariant(terms, Phi))

    # orbit sizes under T
    if is_c5_invariant(terms, T):
        Tinv = g.inv(T)
        seen = set()
        sizes = {}
        tset = set(terms)
        for term in terms:
            if term in seen:
                continue
            orb = []
            cur = term
            for _ in range(5):
                orb.append(cur)
                seen.add(cur)
                U, V, W = cur
                cur = (g.conj(T, Tinv, U), g.conj(T, Tinv, V), g.conj(T, Tinv, W))
            sizes[len(set(orb))] = sizes.get(len(set(orb)), 0) + 1
        print("GM orbit sizes", sizes)

    out = {
        "normalizer_order": len(Nrm),
        "involution_kinds": kinds,
        "gm": rep,
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "explore_c5.json"), "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
