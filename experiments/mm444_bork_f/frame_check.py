#!/usr/bin/env python3
"""C5 weight decomposition of M_4(F_2), checked on the GM61 control.

F_2^4 is identified with K = F_2[T] by a cyclic vector. Under that
identification every matrix is uniquely sum_k L_{a_k} Phi^k. Conjugation by T
preserves each weight and multiplies the coefficient by a nonzero scalar.
"""
from __future__ import annotations

import json
import os

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def apply_mat(M, v):
    out = 0
    for i in range(4):
        bit = 0
        for j in range(4):
            if g.get(M, i, j) and ((v >> j) & 1):
                bit ^= 1
        if bit:
            out |= 1 << i
    return out


def mat_from_columns(cols):
    m = 0
    for j, col in enumerate(cols):
        for i in range(4):
            if (col >> i) & 1:
                m |= g.bit(i, j)
    return m


def main():
    Kmats = c.span(c.field_basis(c.T))  # 16 field matrices
    # cyclic vector
    v0 = None
    for v in range(1, 16):
        images = {apply_mat(A, v) for A in Kmats}
        if len(images) == 16:
            v0 = v
            break
    if v0 is None:
        raise RuntimeError("no cyclic vector")

    # vector <-> field matrix
    vec_of = {}
    mat_of = {}
    for A in Kmats:
        x = apply_mat(A, v0)
        vec_of[A] = x
        mat_of[x] = A

    def fmul_vec(x, y):
        # field product transported to vectors
        return vec_of[g.mul(mat_of[x], mat_of[y])]

    def frob_vec(x):
        A = mat_of[x]
        return vec_of[g.mul(A, A)]

    # matrices of multiplication and Frobenius on F_2^4
    L = {}
    for A in Kmats:
        cols = [apply_mat(A, 1 << j) for j in range(4)]
        L[A] = mat_from_columns(cols)
    Phi = mat_from_columns([frob_vec(1 << j) for j in range(4)])
    Phi_pow = [g.identity()]
    for _ in range(3):
        Phi_pow.append(g.mul(Phi_pow[-1], Phi))

    # basis matrices for the 16 coefficients
    power = c.field_basis(c.T)
    cols = []
    for k in range(4):
        for i in range(4):
            cols.append(g.mul(L[power[i]], Phi_pow[k]))

    def solve_decomp(X):
        rows = []
        for b in range(16):
            row = 0
            for u in range(16):
                if (cols[u] >> b) & 1:
                    row |= 1 << u
            rows.append(row)
        rhs_bits = [(X >> i) & 1 for i in range(16)]
        where = [-1] * 16
        r = 0
        for col in range(16):
            piv = None
            for i in range(r, 16):
                if (rows[i] >> col) & 1:
                    piv = i
                    break
            if piv is None:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            rhs_bits[r], rhs_bits[piv] = rhs_bits[piv], rhs_bits[r]
            for i in range(16):
                if i != r and ((rows[i] >> col) & 1):
                    rows[i] ^= rows[r]
                    rhs_bits[i] ^= rhs_bits[r]
            where[col] = r
            r += 1
        if r != 16:
            raise RuntimeError(f"decomposition basis rank {r}")
        sol = 0
        for col in range(16):
            if rhs_bits[where[col]]:
                sol |= 1 << col
        a = []
        for k in range(4):
            ak = 0
            for i in range(4):
                if (sol >> (4 * k + i)) & 1:
                    ak ^= power[i]
            a.append(ak)
        return a

    bad = 0
    for X in range(1 << 16):
        a = solve_decomp(X)
        rec = 0
        for k in range(4):
            rec ^= g.mul(L[a[k]], Phi_pow[k])
        if rec != X:
            bad += 1

    weights = []
    pure = True
    scalars = []
    for k in range(4):
        M = g.mul(L[g.identity()], Phi_pow[k])
        conj = g.conj(c.T, c.TINV, M)
        a = solve_decomp(conj)
        weights.append([0 if x == 0 else 1 for x in a])
        if a[k] == 0 or any(a[t] != 0 for t in range(4) if t != k):
            pure = False
        scalars.append(a[k])

    # fixed terms should be pure weight 0 on U, V, W? Check one class representative.
    fixed = (33825, 33825, 33825)
    fixed_weights = [solve_decomp(x) for x in fixed]

    report = {
        "cyclic_vector": v0,
        "reconstruct_failures": bad,
        "conjugation_preserves_weights": pure,
        "weight_scalars": scalars,
        "weight_support": weights,
        "fixed_term_weight_support": [
            [0 if x == 0 else 1 for x in dec] for dec in fixed_weights
        ],
        "L_identity_is_identity": L[g.identity()] == g.identity(),
        "phi_order_divides_4": g.mat_pow(Phi, 4) == g.identity(),
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "frame_check.json"), "w") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
