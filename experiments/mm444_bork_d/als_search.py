#!/usr/bin/env python3
"""GF(2) alternating / local search for a shorter decomposition of a compressed core.

This is incomplete: failure does not prove a lower bound. Any hit is checked
against the core equations and then lifted by the driver.
"""
from __future__ import annotations

import random
from typing import List, Optional, Sequence, Tuple

Term = Tuple[int, int, int]


def core_from_terms(terms: Sequence[Term], rU: int, rV: int, rW: int) -> List[int]:
    T = [0] * (rU * rV * rW)
    for u, v, w in terms:
        for a in range(rU):
            if ((u >> a) & 1) == 0:
                continue
            for b in range(rV):
                if ((v >> b) & 1) == 0:
                    continue
                base = (a * rV + b) * rW
                for c in range(rW):
                    if (w >> c) & 1:
                        T[base + c] ^= 1
    return T


def residual_weight(core: Sequence[int], terms: Sequence[Term], rU: int, rV: int, rW: int) -> int:
    got = core_from_terms(terms, rU, rV, rW)
    return sum(x ^ y for x, y in zip(core, got))


def random_nonzero(rng: random.Random, nbits: int) -> int:
    return rng.randrange(1, 1 << nbits)


def solve_w_for_fixed_uv(core: Sequence[int], UV: Sequence[Tuple[int, int]], rU: int, rV: int, rW: int) -> Optional[List[int]]:
    """Solve for W factors given fixed U,V. Each W bit is independent across c? 
    The equations couple through... actually for each output (a,b,c):
        XOR_s U_s[a] V_s[b] W_s[c] = core
    For fixed c, the unknowns are W_s[c], and equations are over (a,b). Same matrix for every c.
    """
    r = len(UV)
    # Build matrix M of shape (rU*rV) x r, M[a,b, s] = U_s[a] & V_s[b]
    rows = []
    for a in range(rU):
        for b in range(rV):
            mask = 0
            for s, (u, v) in enumerate(UV):
                if ((u >> a) & 1) and ((v >> b) & 1):
                    mask |= 1 << s
            rows.append(mask)
    W = [0] * r
    for c in range(rW):
        rhs = []
        for a in range(rU):
            for b in range(rV):
                rhs.append(core[(a * rV + b) * rW + c])
        sol = gf2_solve(rows, rhs, r)
        if sol is None:
            return None
        for s in range(r):
            if (sol >> s) & 1:
                W[s] |= 1 << c
    if any(w == 0 for w in W):
        return None
    return W


def gf2_solve(rows: Sequence[int], rhs: Sequence[int], nvars: int) -> Optional[int]:
    """Solve rows · x = rhs over GF(2). Return one solution bitmask or None."""
    eqs = [(rows[i], rhs[i] & 1) for i in range(len(rows))]
    rank = 0
    where = [-1] * nvars
    for col in range(nvars):
        piv = None
        for i in range(rank, len(eqs)):
            if (eqs[i][0] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        eqs[rank], eqs[piv] = eqs[piv], eqs[rank]
        for i in range(len(eqs)):
            if i != rank and ((eqs[i][0] >> col) & 1):
                eqs[i] = (eqs[i][0] ^ eqs[rank][0], eqs[i][1] ^ eqs[rank][1])
        where[col] = rank
        rank += 1
    for mask, bit in eqs:
        if mask == 0 and bit:
            return None
    x = 0
    for col in range(nvars):
        if where[col] >= 0 and eqs[where[col]][1]:
            x |= 1 << col
    return x


def permute_to_solve_U(core: Sequence[int], rU: int, rV: int, rW: int):
    """Return core with axes (V, W, U) so the third factor is original U."""
    out = [0] * (rU * rV * rW)
    for a in range(rU):
        for b in range(rV):
            for c in range(rW):
                out[(b * rW + c) * rU + a] = core[(a * rV + b) * rW + c]
    return out


def permute_to_solve_V(core: Sequence[int], rU: int, rV: int, rW: int):
    """Return core with axes (W, U, V) so the third factor is original V."""
    out = [0] * (rU * rV * rW)
    for a in range(rU):
        for b in range(rV):
            for c in range(rW):
                out[(c * rU + a) * rV + b] = core[(a * rV + b) * rW + c]
    return out


def als_once(core: Sequence[int], rU: int, rV: int, rW: int, rank: int, rng: random.Random, steps: int = 40) -> Optional[List[Term]]:
    U = [random_nonzero(rng, rU) for _ in range(rank)]
    V = [random_nonzero(rng, rV) for _ in range(rank)]
    W = [random_nonzero(rng, rW) for _ in range(rank)]
    core_U = permute_to_solve_U(core, rU, rV, rW)
    core_V = permute_to_solve_V(core, rU, rV, rW)
    for _ in range(steps):
        solW = solve_w_for_fixed_uv(core, list(zip(U, V)), rU, rV, rW)
        if solW is not None:
            W = solW
        solU = solve_w_for_fixed_uv(core_U, list(zip(V, W)), rV, rW, rU)
        if solU is not None:
            U = solU
        solV = solve_w_for_fixed_uv(core_V, list(zip(W, U)), rW, rU, rV)
        if solV is not None:
            V = solV
        terms = list(zip(U, V, W))
        if all(u and v and w for u, v, w in terms) and residual_weight(core, terms, rU, rV, rW) == 0:
            return terms
        s = rng.randrange(rank)
        mode = rng.randrange(3)
        bit_counts = (rU, rV, rW)
        vecs = [U, V, W]
        vecs[mode][s] ^= 1 << rng.randrange(bit_counts[mode])
        if vecs[mode][s] == 0:
            vecs[mode][s] = 1
    terms = list(zip(U, V, W))
    if all(u and v and w for u, v, w in terms) and residual_weight(core, terms, rU, rV, rW) == 0:
        return terms
    return None


def permute_core(core: Sequence[int], rU: int, rV: int, rW: int, mode: str):
    if mode == "V":
        # new axes (V, W, U)
        out = [0] * (rV * rW * rU)
        for a in range(rU):
            for b in range(rV):
                for c in range(rW):
                    out[(b * rW + c) * rU + a] = core[(a * rV + b) * rW + c]
        return out, (rV, rW, rU)
    # mode U: axes (W, U, V)
    out = [0] * (rW * rU * rV)
    for a in range(rU):
        for b in range(rV):
            for c in range(rW):
                out[(c * rU + a) * rV + b] = core[(a * rV + b) * rW + c]
    return out, (rW, rU, rV)


def hillclimb(core: Sequence[int], rU: int, rV: int, rW: int, rank: int, rng: random.Random, steps: int = 2500) -> Optional[List[Term]]:
    U = [random_nonzero(rng, rU) for _ in range(rank)]
    V = [random_nonzero(rng, rV) for _ in range(rank)]
    W = [random_nonzero(rng, rW) for _ in range(rank)]

    def terms() -> List[Term]:
        return list(zip(U, V, W))

    wt = residual_weight(core, terms(), rU, rV, rW)
    for _ in range(steps):
        if wt == 0:
            return terms()
        s = rng.randrange(rank)
        mode = rng.randrange(3)
        vecs = [U, V, W]
        nbits = (rU, rV, rW)[mode]
        old = vecs[mode][s]
        vecs[mode][s] ^= 1 << rng.randrange(nbits)
        if vecs[mode][s] == 0:
            vecs[mode][s] = old
            continue
        nwt = residual_weight(core, terms(), rU, rV, rW)
        if nwt <= wt or rng.random() < 0.04:
            wt = nwt
        else:
            vecs[mode][s] = old
    return terms() if wt == 0 else None


def search_core(core: Sequence[int], rU: int, rV: int, rW: int, rank: int, restarts: int = 30, seed: int = 1) -> Optional[List[Term]]:
    rng = random.Random(seed)
    for _ in range(restarts):
        hit = als_once(core, rU, rV, rW, rank, rng, steps=40)
        if hit is not None and residual_weight(core, hit, rU, rV, rW) == 0:
            return hit
        hit = hillclimb(core, rU, rV, rW, rank, rng, steps=1200)
        if hit is not None and residual_weight(core, hit, rU, rV, rW) == 0:
            return hit
    return None
