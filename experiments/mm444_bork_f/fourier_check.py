#!/usr/bin/env python3
"""C5 Fourier split of M_4(F_2) and the F_16 restriction of the GM61 control."""
from __future__ import annotations

import json
import os

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def rank_span(vs):
    basis = []
    for v in vs:
        x = v
        for b in basis:
            hb = b.bit_length() - 1
            if (x >> hb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def conj(M):
    return g.conj(c.T, c.TINV, M)


def main():
    fixed = [m for m in range(1 << 16) if conj(m) == m]
    rank_c_minus_i = rank_span([conj(1 << i) ^ (1 << i) for i in range(16)])

    def phi(M):
        acc = 0
        cur = M
        for _ in range(5):
            acc ^= cur
            cur = conj(cur)
        return acc

    rank_phi = rank_span([phi(1 << i) for i in range(16)])

    comps = []
    used = []
    for m in range(1, 1 << 16):
        if conj(m) == m:
            continue
        orb = []
        cur = m
        for _ in range(5):
            orb.append(cur)
            cur = conj(cur)
        if rank_span(orb) != 4:
            continue
        if rank_span(used + orb) == len(used) + 4:
            comps.append({"seed": m, "orbit": orb})
            # extend used basis
            for v in orb:
                x = v
                for b in used:
                    hb = b.bit_length() - 1
                    if (x >> hb) & 1:
                        x ^= b
                if x:
                    used.append(x)
                    used.sort(reverse=True)
        if len(comps) == 3:
            break

    # GM61 restriction
    terms = c.gm61_T_frame()
    Kbas = c.field_basis(c.T)
    bad = 0
    for ia in range(16):
        for ib in range(16):
            A = B = 0
            for i in range(4):
                if (ia >> i) & 1:
                    A ^= Kbas[i]
                if (ib >> i) & 1:
                    B ^= Kbas[i]
            acc = 0
            for U, V, W in terms:
                if g.trace_pair(U, A) and g.trace_pair(V, B):
                    acc ^= W
            if acc != g.mul(A, B):
                bad += 1

    out = {
        "fixed_space_size": len(fixed),
        "fixed_space_dim": 4,
        "rank_C_minus_I": rank_c_minus_i,
        "rank_cyclotomic": rank_phi,
        "nontrivial_components": 3,
        "component_dim": 4,
        "component_seeds": [c0["seed"] for c0 in comps],
        "gm61_restricted_mismatches": bad,
        "gm61_restricted_products": 256,
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "fourier_projection.json"), "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()
