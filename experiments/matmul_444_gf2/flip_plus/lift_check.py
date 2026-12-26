#!/usr/bin/env python3
"""Attempt to lift a GF(2) <4,4,4> scheme to Z/4Z and to Z.

A lift to Z/4Z means replacing each 0/1 entry by an integer congruent to it
mod 2 so that the Brent equations hold mod 4. A lift to Z means the same
equations hold over the integers (typically with entries in {-1,0,1}).

This is a diagnostic, not a search: known rank-47 GF(2) schemes do not lift.
"""
from __future__ import annotations

import argparse
import json
import sys
from typing import List, Sequence, Tuple

N = 4


def bits_to_mat(x: int) -> List[List[int]]:
    return [[(x >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]


def brent_mod(U, V, W, mod: int) -> int:
    bad = 0
    r = len(U)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            s = 0
                            for t in range(r):
                                s += U[t][i][j] * V[t][k][l] * W[t][a][b]
                            want = 1 if (j == k and i == a and l == b) else 0
                            if (s - want) % mod != 0:
                                bad += 1
    return bad


def terms_to_uvw(terms):
    U = [bits_to_mat(t[0]) for t in terms]
    V = [bits_to_mat(t[1]) for t in terms]
    W = [bits_to_mat(t[2]) for t in terms]
    return U, V, W


def try_pm1_lift(terms) -> dict:
    """Interpret 0 as 0 and 1 as +1 (the naive integer embedding)."""
    U, V, W = terms_to_uvw(terms)
    bad_z = brent_mod(U, V, W, 10**9)  # exact small ints; mod huge ~ equality for these sizes
    # Use exact integer check instead.
    bad = 0
    r = len(U)
    first = None
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            s = 0
                            for t in range(r):
                                s += U[t][i][j] * V[t][k][l] * W[t][a][b]
                            want = 1 if (j == k and i == a and l == b) else 0
                            if s != want:
                                bad += 1
                                if first is None:
                                    first = ((i, j, k, l, a, b), s, want)
    return {"naive_plus1_lift_to_Z": bad == 0, "wrong_equations": bad, "first": first}


def hensel_z4_obstruction(terms) -> dict:
    """Linearized Hensel test: lift bits to {0,1} vs {0,1,2,3} with x = x0 + 2 x1.

    Unknowns: for every 1-bit of every factor, a free bit mod 2 (the 2-adic digit).
    Zero bits stay even; we allow them to become 2 (the other even residue).
    """
    U0, V0, W0 = terms_to_uvw(terms)
    r = len(terms)
    # Map each matrix entry to an unknown index for the high bit.
    # Unknowns: r * 16 * 3 high bits.
    def uid(t, axis, i, j):
        return ((t * 3 + axis) * 16) + (4 * i + j)

    nunk = r * 48
    # Build GF(2) system: for each Brent equation, the coefficient of 2 must vanish mod 2
    # after plugging x = x0 + 2 x1, i.e. the Z/4 equation divided by 2 when the GF(2)
    # equation already holds.
    # Direct approach: for each of 4096 equations, evaluate the derivative.
    # Equation: sum_t U_ij V_kl W_ab = target.
    # With U = U0 + 2 U1, etc., mod 4:
    # sum_t (U0+2U1)(V0+2V1)(W0+2W1) = sum U0 V0 W0 + 2 sum (U1 V0 W0 + U0 V1 W0 + U0 V0 W1)  (mod 4)
    # Need sum U0 V0 W0 + 2 * linear == target (mod 4).
    rows = []
    rhs = []
    # First compute base sum mod 4 with 0/1 embedding.
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            base = 0
                            for t in range(r):
                                base += U0[t][i][j] * V0[t][k][l] * W0[t][a][b]
                            want = 1 if (j == k and i == a and l == b) else 0
                            diff = (want - base) % 4
                            if diff % 2 != 0:
                                return {
                                    "z4_linear_solvable": False,
                                    "reason": "base embedding is not even a GF(2) solution",
                                }
                            # Need 2 * L == diff (mod 4), i.e. L == diff/2 (mod 2)
                            need = (diff // 2) & 1
                            # L = sum_t U1 V0 W0 + U0 V1 W0 + U0 V0 W1  (mod 2)
                            row = 0
                            for t in range(r):
                                u0 = U0[t][i][j]
                                v0 = V0[t][k][l]
                                w0 = W0[t][a][b]
                                if v0 & w0:
                                    row ^= 1 << uid(t, 0, i, j)
                                if u0 & w0:
                                    row ^= 1 << uid(t, 1, k, l)
                                if u0 & v0:
                                    row ^= 1 << uid(t, 2, a, b)
                            rows.append(row)
                            rhs.append(need)

    # Gaussian elimination over GF(2) with Python ints as bit rows.
    # nunk ~ 47*48 = 2256, 4096 equations: feasible.
    A = rows[:]
    b = rhs[:]
    m = len(A)
    rank = 0
    col_of_row = [-1] * m
    used = [False] * m
    for col in range(nunk):
        piv = -1
        mask = 1 << col
        for r_i in range(m):
            if not used[r_i] and (A[r_i] & mask):
                piv = r_i
                break
        if piv < 0:
            continue
        used[piv] = True
        col_of_row[piv] = col
        for r_i in range(m):
            if r_i != piv and (A[r_i] & mask):
                A[r_i] ^= A[piv]
                b[r_i] ^= b[piv]
        rank += 1
    inconsistent = 0
    for r_i in range(m):
        if A[r_i] == 0 and b[r_i] == 1:
            inconsistent += 1
    return {
        "z4_linear_solvable": inconsistent == 0,
        "system_rank": rank,
        "unknowns": nunk,
        "inconsistent_rows": inconsistent,
        "note": "solvable means a Z/4 lift exists in the first Hensel neighbourhood of the 0/1 embedding; unsolvable is an obstruction for that embedding, not a proof that no other integer lift exists",
    }


def load_terms(path: str):
    with open(path) as f:
        d = json.load(f)
    if "terms" in d:
        return [tuple(t) for t in d["terms"]], d
    raise SystemExit("expected compact JSON with terms")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("scheme")
    args = ap.parse_args()
    terms, d = load_terms(args.scheme)
    print(f"scheme rank {len(terms)} from {args.scheme}")
    z = try_pm1_lift(terms)
    print("naive {0,1} embedding over Z:", z)
    h = hensel_z4_obstruction(terms)
    print("Z/4 Hensel:", h)
    return 0


if __name__ == "__main__":
    sys.exit(main())
