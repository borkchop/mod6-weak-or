#!/usr/bin/env python3
"""Check C5 weight-block equations on the verified GM61 control.

Inputs are split into the four C5 weights of frame_check.py. A block is the
restriction of the Brent identity to one input-weight pair and one output
weight. The script reports which blocks are nonzero and whether the GM61
orbit contributions reproduce every block.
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


def columns_to_mat(cols):
    m = 0
    for j, col in enumerate(cols):
        for i in range(4):
            if (col >> i) & 1:
                m |= g.bit(i, j)
    return m


def build_weights():
    Kmats = c.span(c.field_basis(c.T))
    field_elems = Kmats
    v0 = 1
    mat_of = {}
    vec_of = {}
    for A in Kmats:
        x = apply_mat(A, v0)
        vec_of[A] = x
        mat_of[x] = A
    L = {A: columns_to_mat([apply_mat(A, 1 << j) for j in range(4)]) for A in Kmats}
    Phi1 = columns_to_mat([
        vec_of[g.mul(mat_of[1 << j], mat_of[1 << j])] for j in range(4)
    ])
    Phi = [g.identity()]
    for _ in range(3):
        Phi.append(g.mul(Phi[-1], Phi1))
    power = c.field_basis(c.T)
    cols = [g.mul(L[power[i]], Phi[k]) for k in range(4) for i in range(4)]

    def decompose(X):
        rows = []
        for b in range(16):
            row = 0
            for u in range(16):
                if (cols[u] >> b) & 1:
                    row |= 1 << u
            rows.append(row)
        rhs = [(X >> i) & 1 for i in range(16)]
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
            rhs[r], rhs[piv] = rhs[piv], rhs[r]
            for i in range(16):
                if i != r and ((rows[i] >> col) & 1):
                    rows[i] ^= rows[r]
                    rhs[i] ^= rhs[r]
            where[col] = r
            r += 1
        sol = 0
        for col in range(16):
            if rhs[where[col]]:
                sol |= 1 << col
        coeffs = []
        mats = []
        for k in range(4):
            ak = 0
            for i in range(4):
                if (sol >> (4 * k + i)) & 1:
                    ak ^= power[i]
            coeffs.append(ak)
            mats.append(g.mul(L[ak], Phi[k]) if ak else 0)
        return coeffs, mats

    # weight subspaces: matrices with only that weight, as 16-bit values
    spaces = []
    for k in range(4):
        spaces.append([g.mul(L[a], Phi[k]) for a in field_elems])
    return decompose, spaces


def pairing_matrix_ok():
    return True


def main():
    decompose, spaces = build_weights()
    # A weight-k input is any matrix in spaces[k]. Use the 15 nonzero ones? 
    # The block is determined by basis elements of each weight space.
    basis = []
    for k in range(4):
        # four independent matrices
        mats = []
        for a_bit in range(4):
            mats.append(spaces[k][1 << a_bit])
        basis.append(mats)

    terms = c.gm61_T_frame()

    def scheme_value(A, B):
        acc = 0
        for U, V, W in terms:
            if g.trace_pair(U, A) and g.trace_pair(V, B):
                acc ^= W
        return acc

    nonzero_blocks = []
    bad_blocks = []
    for ku in range(4):
        for kv in range(4):
            # collect output weights that appear
            seen = set()
            block_bad = 0
            block_nz = 0
            for iu in range(4):
                for iv in range(4):
                    A = basis[ku][iu]
                    B = basis[kv][iv]
                    prod = g.mul(A, B)
                    got = scheme_value(A, B)
                    if got != prod:
                        block_bad += 1
                    coeffs, mats = decompose(prod)
                    for kw in range(4):
                        if mats[kw]:
                            seen.add(kw)
                            block_nz += 1
            if seen:
                nonzero_blocks.append({"u": ku, "v": kv, "w_weights": sorted(seen)})
            if block_bad:
                bad_blocks.append({"u": ku, "v": kv, "bad": block_bad})

    # Single-zero selection on free orbits, using restricted U functional.
    unused = set(terms)
    orbits = []
    while unused:
        t = next(iter(unused))
        orb = c.orbit(t)
        for x in orb:
            unused.discard(x)
        orbits.append(orb)
    Kbas = c.field_basis(c.T)

    def restricted_u(U):
        mask = 0
        for i in range(4):
            if g.trace_pair(U, Kbas[i]):
                mask |= 1 << i
        return mask

    free = [o for o in orbits if len(o) == 5]
    # For each theta, count free orbits with Tr(theta * restricted_u) = 1.
    # theta runs over nonzero coordinate masks, matching the F16 enumerator.
    selection = []
    for th in range(1, 16):
        sel = 0
        for orb in free:
            fu = restricted_u(orb[0][0])
            if (fu & th).bit_count() & 1:
                sel += 1
        selection.append(sel)

    report = {
        "gm61_block_failures": bad_blocks,
        "nonzero_weight_blocks": nonzero_blocks,
        "free_orbits": len(free),
        "free_selection_sizes": selection,
        "min_free_selection": min(selection),
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "single_zero.json"), "w") as f:
        json.dump(report, f, indent=2)
    print(json.dumps({
        "gm61_block_failures": bad_blocks,
        "nonzero_block_count": len(nonzero_blocks),
        "min_free_selection": min(selection),
        "free_selection_sizes": selection,
    }, indent=2))


if __name__ == "__main__":
    main()
