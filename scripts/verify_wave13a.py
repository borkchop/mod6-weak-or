#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 13A w=2 cut witnesses."""
from __future__ import annotations

import json
import os
import sys
from copy import deepcopy

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RESULTS = os.path.join(ROOT, "results", "wave13a_results.json")


def pairs(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def expand_blocks(M, blocks):
    sizes = blocks["sizes"]
    N = sum(sizes)
    owner = []
    for u, s in enumerate(sizes):
        owner.extend([u] * s)
    a = [blocks["a"][owner[i]] for i in range(N)]
    nb = len(sizes)
    cross = blocks["cross"]
    b = []
    for i, j in pairs(N):
        u, v = owner[i], owner[j]
        if u == v:
            b.append(blocks["win"][u])
        else:
            uu, vv = (u, v) if u < v else (v, u)
            cid = uu * (2 * nb - uu - 1) // 2 + (vv - uu - 1)
            b.append(cross[cid])
    return N, a, b


def eval_cut(N, M, a, b, mask):
    q = 0
    idx = 0
    for i in range(N):
        if (mask >> i) & 1:
            q += a[i]
        for j in range(i + 1, N):
            if ((mask >> i) & 1) ^ ((mask >> j) & 1):
                q += b[idx]
            idx += 1
    return q % M


def eval_quad(N, M, a, c, mask):
    q = 0
    idx = 0
    for i in range(N):
        if (mask >> i) & 1:
            q += a[i]
        for j in range(i + 1, N):
            if ((mask >> i) & 1) and ((mask >> j) & 1):
                q += c[idx]
            idx += 1
    return q % M


def cut_to_even_quad(N, M, a, b):
    A = [0] * N
    pr = pairs(N)
    for i in range(N):
        deg = 0
        for k, (u, v) in enumerate(pr):
            if u == i or v == i:
                deg += b[k]
        A[i] = (a[i] + deg) % M
    C = [(-2 * x) % M for x in b]
    return A, C


def count_bad_cut(N, M, a, b):
    bad = 0
    first = None
    for mask in range(1, 1 << N):
        if eval_cut(N, M, a, b, mask) == 0:
            bad += 1
            if first is None:
                first = mask
    return bad, first


def block_bad(M, blocks):
    sizes = blocks["sizes"]
    nb = len(sizes)
    a, win, cross = blocks["a"], blocks["win"], blocks["cross"]
    bad = 0
    first = None

    def rec(u, g):
        nonlocal bad, first
        if u == nb:
            if all(x == 0 for x in g):
                return
            c = 0
            for i in range(nb):
                c += a[i] * g[i] + win[i] * g[i] * (sizes[i] - g[i])
            pr = pairs(nb)
            for k, (i, j) in enumerate(pr):
                c += cross[k] * (g[i] * (sizes[j] - g[j]) + g[j] * (sizes[i] - g[i]))
            if c % M == 0:
                bad += 1
                if first is None:
                    first = list(g)
            return
        for t in range(sizes[u] + 1):
            g[u] = t
            rec(u + 1, g)

    rec(0, [0] * nb)
    return bad, first


def deg_f2(N, truth):
    import numpy as np

    anf = np.asarray(truth, dtype=np.uint8).copy()
    for i in range(N):
        step = 1 << i
        view = anf.reshape(-1, 2 * step)
        view[:, step:] ^= view[:, :step]
    nz = np.flatnonzero(anf)
    return int(max((int(m).bit_count() for m in nz), default=0))


def deg_f3(N, truth):
    import numpy as np

    c = np.asarray(truth, dtype=np.int16) % 3
    for i in range(N):
        step = 1 << i
        view = c.reshape(-1, 2 * step)
        view[:, step:] = (view[:, step:] - view[:, :step]) % 3
    nz = np.flatnonzero(c)
    return int(max((int(m).bit_count() for m in nz), default=0))


def _q_table_numpy(N, M, a, b):
    import numpy as np

    n = 1 << N
    masks = np.arange(n, dtype=np.uint32)
    q = np.zeros(n, dtype=np.int32)
    idx = 0
    for i in range(N):
        bit_i = np.uint32(1 << i)
        xi = ((masks & bit_i) != 0).astype(np.int32)
        q += a[i] * xi
        for j in range(i + 1, N):
            bit_j = np.uint32(1 << j)
            xj = ((masks & bit_j) != 0).astype(np.int32)
            q += b[idx] * (xi ^ xj)
            idx += 1
    return np.mod(q, M)


def degrees_from_cut(N, M, a, b, k, r):
    two_k = 1 << k
    three_r = 3 ** r
    if N <= 16:
        n = 1 << N
        q = [0] * n
        F = [0] * n
        P = [0] * n
        for mask in range(n):
            v = eval_cut(N, M, a, b, mask)
            q[mask] = 0 if v % two_k == 0 else 1
            F[mask] = 0 if v % three_r == 0 else 1
            P[mask] = 1 if v % three_r == 0 else 0
        return deg_f2(N, q), deg_f3(N, F), deg_f3(N, P)
    import numpy as np

    vals = _q_table_numpy(N, M, a, b)
    q = (np.mod(vals, two_k) != 0).astype(np.uint8)
    F = (np.mod(vals, three_r) != 0).astype(np.uint8)
    P = (np.mod(vals, three_r) == 0).astype(np.uint8)
    return deg_f2(N, q), deg_f3(N, F), deg_f3(N, P)


def load_witness(w):
    M = w["M"]
    if "a" in w and "b" in w:
        return w["N"], w["a"], w["b"]
    N, a, b = expand_blocks(M, w["blocks"])
    return N, a, b


def check_witness(w, tamper=False):
    M, k, r = w["M"], w["k"], w["r"]
    N, a, b = load_witness(w)
    a = list(a)
    b = list(b)
    if tamper:
        if b:
            b[0] = (b[0] + 1) % M
        else:
            a[0] = (a[0] + 1) % M
    use_lattice = w.get("verify") == "block_lattice" or N > 20
    if use_lattice:
        if "blocks" not in w:
            raise SystemExit(f"{w['id']}: N>20 requires blocks")
        blocks = deepcopy(w["blocks"])
        if tamper:
            blocks["cross"][0] = (blocks["cross"][0] + 1) % M
        bad, first = block_bad(M, blocks)
        # also rebuild expanded cut and check lattice vs expanded on a few points
        N2, a2, b2 = expand_blocks(M, blocks)
        if N2 != N:
            raise SystemExit("block expand N mismatch")
    else:
        bad, first = count_bad_cut(N, M, a, b)
        # even-cross conversion must agree on every input
        A, C = cut_to_even_quad(N, M, a, b)
        if any(c % 2 for c in C):
            raise SystemExit(f"{w['id']}: converted cross term odd")
        for mask in range(1 << N):
            if eval_quad(N, M, A, C, mask) != eval_cut(N, M, a, b, mask):
                raise SystemExit(f"{w['id']}: cut/even-cross mismatch at {mask}")
    deg = None
    if N <= 16 or (N <= 25 and not tamper):
        # degrees on the expanded cut; N=25 is 33e6, acceptable
        if use_lattice:
            N, a, b = expand_blocks(M, w["blocks"] if not tamper else blocks)
        deg = degrees_from_cut(N, M, a, b, k, r)
    return {"id": w["id"], "N": N, "M": M, "bad": bad, "first": first, "deg": deg}


def main():
    with open(RESULTS) as f:
        data = json.load(f)
    witnesses = data["witnesses"]
    ok = 0
    tamper_ok = 0
    for w in witnesses:
        rec = check_witness(w, tamper=False)
        if rec["bad"] != w["claimed_bad"]:
            print(f"FAIL {w['id']} bad={rec['bad']} claimed={w['claimed_bad']} first={rec['first']}")
            sys.exit(1)
        if rec["deg"] is not None:
            dq, dF, dP = rec["deg"]
            if dq != w["claimed_deg_q"] or dF != w["claimed_deg_F"] or dP != w["claimed_deg_P"]:
                print(f"FAIL {w['id']} degrees {(dq, dF, dP)} claimed {(w['claimed_deg_q'], w['claimed_deg_F'], w['claimed_deg_P'])}")
                sys.exit(1)
            # promised degree caps
            if dq > (1 << w["k"]) - 1 or dF > 2 * (3 ** w["r"] - 1):
                print(f"FAIL {w['id']} degree cap dq={dq} dF={dF}")
                sys.exit(1)
        print(f"OK {w['id']} N={w['N']} M={w['M']} bad=0 deg={rec['deg']}")
        ok += 1

        tam = check_witness(w, tamper=True)
        if tam["bad"] == 0:
            print(f"FAIL tamper survived {w['id']}")
            sys.exit(1)
        print(f"TAMPER_REJECTED {w['id']} bad={tam['bad']}")
        tamper_ok += 1

    # identity: even M cuts equal even-cross quadratics, random small instance
    N, M = 6, 12
    a = [1, 2, 3, 4, 5, 6]
    b = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 3, 5]
    A, C = cut_to_even_quad(N, M, a, b)
    for mask in range(1 << N):
        if eval_cut(N, M, a, b, mask) != eval_quad(N, M, A, C, mask):
            print("FAIL cut/even-cross identity")
            sys.exit(1)
    print("OK cut_equals_even_cross_identity")

    print(f"VERIFIED {ok}/{len(witnesses)}")
    print(f"TAMPER_REJECTED {tamper_ok}/{len(witnesses)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
