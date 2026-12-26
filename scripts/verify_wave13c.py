#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 13C witnesses.

Loads symmetric binomial witnesses and block witnesses, recomputes
F_2 / F_3 degrees in the binomial basis, and checks q(0)=0, P(0)=1,
and bad=0 on every nonzero lattice point. For N<=16 it also checks
every x in {0,1}^N \\ {0}.
"""
from __future__ import annotations

import copy
import itertools
import json
import os
import sys
from math import comb

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
SYM = os.path.join(ROOT, "data", "wave13c", "n_sym_table.json")
BLOCK = os.path.join(ROOT, "data", "wave13c", "block_witnesses.json")


def fail(msg):
    raise AssertionError(msg)


def binom_mod(n, k, p):
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k) % p


def sym_q(coeffs, w):
    s = 0
    for j, a in enumerate(coeffs, start=1):
        if a:
            s ^= binom_mod(w, j, 2)
    return s


def sym_p(coeffs, w):
    s = 0
    for j, a in enumerate(coeffs):
        s = (s + a * binom_mod(w, j, 3)) % 3
    return s


def check_symmetric(wit, tag):
    N = wit["N"]
    d = wit["d"]
    K = wit["K"]
    qc = wit["q_coeffs"]
    pc = wit["P_coeffs"]
    if len(qc) > d:
        fail(f"{tag}: q coefficient list longer than d")
    if len(pc) != K + 1:
        fail(f"{tag}: P coefficient list length {len(pc)} != K+1")
    qdeg = 0
    for j, a in enumerate(qc, start=1):
        if a:
            qdeg = j
    pdeg = 0
    for j, a in enumerate(pc):
        if a:
            pdeg = j
    if qdeg > d:
        fail(f"{tag}: deg_F2(q)={qdeg} > d={d}")
    if pdeg > K:
        fail(f"{tag}: deg_F3(P)={pdeg} > K={K}")
    if sym_q(qc, 0) != 0:
        fail(f"{tag}: q(0) != 0")
    if sym_p(pc, 0) != 1:
        fail(f"{tag}: P(0) != 1")
    bad = 0
    for w in range(1, N + 1):
        if sym_q(qc, w) == 0 and sym_p(pc, w) != 0:
            bad += 1
    if bad:
        fail(f"{tag}: bad={bad}")
    # Recorded zero weights, when present, must match the binomial evaluation.
    if "zero_weights" in wit:
        zeros = [w for w in range(N + 1) if sym_q(qc, w) == 0]
        if zeros != list(wit["zero_weights"]):
            fail(f"{tag}: zero_weights mismatch")
    return {"id": tag, "N": N, "d": d, "K": K, "qdeg": qdeg, "pdeg": pdeg, "bad": 0}


def block_eval(indices, coeffs, point, p):
    s = 0
    for js, a in zip(indices, coeffs):
        if a == 0:
            continue
        v = 1
        for k, j in zip(point, js):
            c = binom_mod(k, j, p)
            if c == 0:
                v = 0
                break
            v = (v * c) % p
        if p == 2:
            s ^= v
        else:
            s = (s + a * v) % p
    return s


def block_degree(indices, coeffs):
    deg = 0
    for js, a in zip(indices, coeffs):
        if a:
            deg = max(deg, sum(js))
    return deg


def lattice(sizes):
    return list(itertools.product(*[range(s + 1) for s in sizes]))


def check_block(wit, tag, full_cube=True):
    sizes = list(wit["sizes"])
    N = wit["N"]
    if sum(sizes) != N:
        fail(f"{tag}: sizes do not sum to N")
    d, K = wit["d"], wit["K"]
    qi, qc = wit["q_indices"], wit["q_coeffs"]
    pi, pc = wit["p_indices"], wit["p_coeffs"]
    if len(qi) != len(qc) or len(pi) != len(pc):
        fail(f"{tag}: index/coefficient length mismatch")
    for js in qi + pi:
        if len(js) != len(sizes):
            fail(f"{tag}: multi-index length mismatch")
    qdeg = block_degree(qi, qc)
    pdeg = block_degree(pi, pc)
    if qdeg > d:
        fail(f"{tag}: deg_F2(q)={qdeg} > d={d}")
    if pdeg > K:
        fail(f"{tag}: deg_F3(P)={pdeg} > K={K}")
    origin = tuple(0 for _ in sizes)
    if block_eval(qi, qc, origin, 2) != 0:
        fail(f"{tag}: q(0) != 0")
    if block_eval(pi, pc, origin, 3) != 1:
        fail(f"{tag}: P(0) != 1")
    bad = 0
    for pt in lattice(sizes):
        if pt == origin:
            continue
        if block_eval(qi, qc, pt, 2) == 0 and block_eval(pi, pc, pt, 3) != 0:
            bad += 1
    if bad:
        fail(f"{tag}: lattice bad={bad}")

    # Symmetry: q constant on each total-weight shell.
    by_w = {}
    for pt in lattice(sizes):
        by_w.setdefault(sum(pt), set()).add(block_eval(qi, qc, pt, 2))
    symmetric = all(len(v) == 1 for v in by_w.values())

    cube_bad = None
    if full_cube and N <= 16:
        cube_bad = 0
        # Decode each cube point into block weights and evaluate.
        offsets = []
        acc = 0
        for s in sizes:
            offsets.append(acc)
            acc += s
        for x in range(1, 1 << N):
            pt = []
            for s, off in zip(sizes, offsets):
                w = 0
                for i in range(s):
                    w += (x >> (off + i)) & 1
                pt.append(w)
            pt = tuple(pt)
            if block_eval(qi, qc, pt, 2) == 0 and block_eval(pi, pc, pt, 3) != 0:
                cube_bad += 1
        if cube_bad:
            fail(f"{tag}: cube bad={cube_bad}")
    return {
        "id": tag,
        "N": N,
        "d": d,
        "K": K,
        "qdeg": qdeg,
        "pdeg": pdeg,
        "bad": 0,
        "cube_bad": cube_bad,
        "symmetric_q": symmetric,
        "sizes": sizes,
    }


def expect_reject(fn, tag):
    try:
        fn()
    except AssertionError:
        return True
    fail(f"tamper was accepted: {tag}")


def main():
    sym = json.load(open(SYM))
    block = json.load(open(BLOCK))
    verified = []
    for wit in sym["witnesses"]:
        tag = f"sym-d{wit['d']}-K{wit['K']}-N{wit['N']}"
        verified.append(check_symmetric(wit, tag))

    block_results = []
    for wit in block["witnesses"]:
        block_results.append(check_block(wit, wit["id"]))
        verified.append(block_results[-1])

    # Tamper checks: each mutation must be rejected.
    tampers = []
    for wit in sym["witnesses"]:
        tag = f"sym-d{wit['d']}-K{wit['K']}-N{wit['N']}"
        bad = copy.deepcopy(wit)
        # Force P(0) away from 1.
        bad["P_coeffs"][0] = (bad["P_coeffs"][0] + 1) % 3
        expect_reject(lambda b=bad, t=tag: check_symmetric(b, t + "-tamper-P0"), tag)
        tampers.append(tag + "-P0")
        bad2 = copy.deepcopy(wit)
        # Raise a P coefficient degree claim by appending a high term if K allows,
        # otherwise flip q(0) by pretending the constant is present: change a
        # recorded zero weight so the stored zero list disagrees.
        if bad2.get("zero_weights"):
            bad2["zero_weights"] = list(bad2["zero_weights"]) + [N := wit["N"] + 1]
            # N+1 is outside 0..N, so the equality check fails.
            expect_reject(lambda b=bad2, t=tag: check_symmetric(b, t + "-tamper-zeros"), tag)
            tampers.append(tag + "-zeros")
        # Flip the first nonzero q coefficient if any, which usually creates a bad point
        # or changes zeros. If the mutated pair still happens to be valid, flip P at a
        # zero weight by changing P_coeffs[1] when K>=1.
        bad3 = copy.deepcopy(wit)
        if wit["K"] >= 1:
            bad3["P_coeffs"][1] = (bad3["P_coeffs"][1] + 1) % 3
            try:
                check_symmetric(bad3, tag + "-tamper-P1")
            except AssertionError:
                tampers.append(tag + "-P1")
            else:
                # A coefficient flip that preserves the separator is not a tamper.
                # Fall back to forcing a zero-weight violation by setting P identically 1
                # and requiring some nonzero zero weight, which these witnesses have.
                bad4 = copy.deepcopy(wit)
                bad4["P_coeffs"] = [1] + [0] * wit["K"]
                zeros = [w for w in range(1, wit["N"] + 1) if sym_q(wit["q_coeffs"], w) == 0]
                if not zeros:
                    fail(f"{tag}: witness has no nonzero zero weight to tamper against")
                expect_reject(lambda b=bad4, t=tag: check_symmetric(b, t + "-tamper-const"), tag)
                tampers.append(tag + "-const")

    for wit in block["witnesses"]:
        tag = wit["id"]
        bad = copy.deepcopy(wit)
        # Constant term of P is the all-zero index.
        zero_i = next(i for i, js in enumerate(bad["p_indices"]) if sum(js) == 0)
        bad["p_coeffs"][zero_i] = (bad["p_coeffs"][zero_i] + 1) % 3
        expect_reject(lambda b=bad, t=tag: check_block(b, t + "-tamper-P0", full_cube=False), tag)
        tampers.append(tag + "-P0")
        bad2 = copy.deepcopy(wit)
        # Replace P by the constant 1. Every witness has a nonzero zero of q,
        # so the constant fails the bad-point check.
        for i, js in enumerate(bad2["p_indices"]):
            bad2["p_coeffs"][i] = 1 if sum(js) == 0 else 0
        expect_reject(lambda b=bad2, t=tag: check_block(b, t + "-tamper-const", full_cube=False), tag)
        tampers.append(tag + "-const")

    grid = sym["grid"]
    # Symmetric-separator ceiling is maximal: no degree-<=d symmetric q
    # admits a symmetric binomial P of degree <=K at N_sep+1.
    def sym_sep_exists(N, d, K):
        de = min(d, N)
        for mask in range(1 << de):
            coeffs = [(mask >> (j - 1)) & 1 for j in range(1, de + 1)]
            zeros = [w for w in range(N + 1) if sym_q(coeffs, w) == 0]
            # Solve for c_1..c_K with c_0=1.
            rows = []
            rhs = []
            for w in zeros:
                if w == 0:
                    continue
                rows.append([binom_mod(w, j, 3) for j in range(1, K + 1)])
                rhs.append(2)
            if not rows:
                return True
            m = K
            A = [list(r) + [b % 3] for r, b in zip(rows, rhs)]
            n = len(A)
            row = 0
            for col in range(m):
                piv = next((i for i in range(row, n) if A[i][col] % 3), None)
                if piv is None:
                    continue
                A[row], A[piv] = A[piv], A[row]
                if A[row][col] == 2:
                    A[row] = [(2 * v) % 3 for v in A[row]]
                for i in range(n):
                    if i != row and A[i][col]:
                        f = A[i][col]
                        A[i] = [(A[i][j] - f * A[row][j]) % 3 for j in range(m + 1)]
                row += 1
                if row == n:
                    break
            if not any(A[i][m] % 3 for i in range(row, n)):
                return True
        return False

    for dd, row in grid.items():
        for kk, nsep in row.items():
            if sym_sep_exists(int(nsep) + 1, int(dd), int(kk)):
                fail(f"symmetric separator exists past recorded ceiling d={dd} K={kk} N={nsep}")

    print(f"VERIFIED {len(verified)}/{len(verified)}")
    print(f"TAMPER_REJECTED {len(tampers)}/{len(tampers)}")
    print("BLOCK_RESULTS")
    for r in block_results:
        print(
            f"  {r['id']}: N={r['N']} d={r['d']} K={r['K']} "
            f"qdeg={r['qdeg']} pdeg={r['pdeg']} bad={r['bad']} "
            f"cube_bad={r['cube_bad']} symmetric_q={r['symmetric_q']} sizes={r['sizes']}"
        )
    # Symmetric-separator table re-check: every stored grid value equals its witness N.
    for wit in sym["witnesses"]:
        got = grid[str(wit["d"])][str(wit["K"])]
        if got != wit["N"]:
            fail(f"grid mismatch d={wit['d']} K={wit['K']}")
    print("SYM_SEPARATOR_TABLE_OK", len(sym["witnesses"]))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as e:
        print("VERIFY_FAIL", e)
        sys.exit(1)
