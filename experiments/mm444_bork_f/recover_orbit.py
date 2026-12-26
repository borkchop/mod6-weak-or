#!/usr/bin/env python3
"""Positive-control SAT recovery of one missing C5 orbit of the verified GM61 scheme."""
from __future__ import annotations

import json
import os

from pycryptosat import Solver

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def bits_of(m: int) -> list[int]:
    return [(m >> i) & 1 for i in range(16)]


def linear_forms():
    """For each output bit, the dual action is linear. Return masks: new_bit depends on old bits."""
    # Build matrices of the linear maps on 16-bit vectors.
    def mat_of(fn):
        cols = []
        for i in range(16):
            cols.append(fn(1 << i))
        # row masks
        rows = []
        for r in range(16):
            mask = 0
            for i in range(16):
                if (cols[i] >> r) & 1:
                    mask |= 1 << i
            rows.append(mask)
        return rows

    u_rows = mat_of(lambda m: c.dual_U(m))
    w_rows = mat_of(lambda m: c.dual_W(m))
    return u_rows, w_rows


def apply_rows(rows, mask):
    out = 0
    for r, row in enumerate(rows):
        if bin(row & mask).count("1") & 1:
            out |= 1 << r
    return out


def main():
    scheme = c.gm61_T_frame()
    # orbits
    unused = set(scheme)
    orbits = []
    while unused:
        t = next(iter(unused))
        orb = c.orbit(t)
        for x in orb:
            unused.discard(x)
        orbits.append(orb)
    free = [o for o in orbits if len(o) == 5]
    fixed = [o[0] for o in orbits if len(o) == 1]
    assert len(fixed) == 1 and len(free) == 12

    known = list(fixed)
    for o in free[1:]:
        known.extend(o)
    target_orbit = free[0]

    u_rows, w_rows = linear_forms()
    # sanity: rows match library
    sample = target_orbit[0]
    assert apply_rows(u_rows, sample[0]) == c.dual_U(sample[0])
    assert apply_rows(w_rows, sample[2]) == c.dual_W(sample[2])

    solver = Solver(threads=1)
    # representative bits: U 1..16, V 17..32, W 33..48
    def uvar(rot, bit):
        # auxiliary vars for rotated copies, allocated later
        raise NotImplementedError

    # Allocate rotated factor bits as XOR of representative bits.
    # var id starts at 1.
    next_var = 49
    # rot_u[k][bit], etc.
    rot_u = []
    rot_v = []
    rot_w = []
    # rotation 0 is the representative itself
    rot_u.append(list(range(1, 17)))
    rot_v.append(list(range(17, 33)))
    rot_w.append(list(range(33, 49)))
    for k in range(1, 5):
        ru, rv, rw = [], [], []
        prev_u, prev_v, prev_w = rot_u[-1], rot_v[-1], rot_w[-1]
        for bit in range(16):
            # new bit = parity of prev bits selected by row mask
            for rows, prev, dest in ((u_rows, prev_u, ru), (u_rows, prev_v, rv), (w_rows, prev_w, rw)):
                nv = next_var
                next_var += 1
                lits = [prev[b] for b in range(16) if (rows[bit] >> b) & 1]
                # nv XOR lits = 0
                solver.add_xor_clause([nv] + lits, False)
                dest.append(nv)
        rot_u.append(ru)
        rot_v.append(rv)
        rot_w.append(rw)

    # Nonzero factors on the representative.
    solver.add_clause(list(range(1, 17)))
    solver.add_clause(list(range(17, 33)))
    solver.add_clause(list(range(33, 49)))

    # Known contribution to each Brent equation.
    known_sum = [0] * 4096

    def idx(i, j, k, l, a, b):
        return (((((i * 4 + j) * 4 + k) * 4 + l) * 4 + a) * 4 + b)

    for U, V, W in known:
        for i in range(4):
            for j in range(4):
                if not g.get(U, i, j):
                    continue
                for k in range(4):
                    for l in range(4):
                        if not g.get(V, k, l):
                            continue
                        for a in range(4):
                            for b in range(4):
                                if g.get(W, a, b):
                                    known_sum[idx(i, j, k, l, a, b)] ^= 1

    # For each rotation and each (i,j,k,l), product p = <U,Eij> & <V,Ekl>
    # <U,Eij> is exactly the U bit (i,j).
    and_vars = {}
    for rot in range(5):
        for i in range(4):
            for j in range(4):
                ub = 4 * i + j
                for k in range(4):
                    for l in range(4):
                        vb = 4 * k + l
                        pv = next_var
                        next_var += 1
                        u = rot_u[rot][ub]
                        v = rot_v[rot][vb]
                        # pv = u & v
                        solver.add_clause([-pv, u])
                        solver.add_clause([-pv, v])
                        solver.add_clause([pv, -u, -v])
                        and_vars[(rot, i, j, k, l)] = pv

    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            target = 1 if (j == k and i == a and l == b) else 0
                            rhs = target ^ known_sum[idx(i, j, k, l, a, b)]
                            lits = []
                            wb = 4 * a + b
                            for rot in range(5):
                                # contrib = and & Wbit
                                cv = next_var
                                next_var += 1
                                p = and_vars[(rot, i, j, k, l)]
                                w = rot_w[rot][wb]
                                solver.add_clause([-cv, p])
                                solver.add_clause([-cv, w])
                                solver.add_clause([cv, -p, -w])
                                lits.append(cv)
                            solver.add_xor_clause(lits, bool(rhs))

    sat, sol = solver.solve()
    result = {"sat": bool(sat), "vars": next_var - 1}
    if sat:
        U = V = W = 0
        for bit in range(16):
            if sol[1 + bit]:
                U |= 1 << bit
            if sol[17 + bit]:
                V |= 1 << bit
            if sol[33 + bit]:
                W |= 1 << bit
        recovered = c.orbit((U, V, W))
        full = known + recovered
        ver = c.verify(full, trials=10000)
        result["recovered_rep"] = [U, V, W]
        result["orbit_size"] = len(recovered)
        result["verify"] = ver
        result["matches_removed_orbit"] = set(recovered) == set(target_orbit)
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "positive_control_sat.json"), "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
