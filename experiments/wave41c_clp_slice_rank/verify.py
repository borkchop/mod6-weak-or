#!/usr/bin/env python3
"""Independent verifier for Wave 41C coupled slice-rank probes.

Recomputes the Muse-gate witnesses, the coupled matrices M_{x,y}=P(x XOR y),
and the q-alone versus P comparison. Prints VERIFIED and TAMPER_REJECTED.
Does not import engine.py.
"""
from __future__ import annotations

import json
import sys
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results.json"


CHECKS = 0


def require(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def popcount_arr(n: int) -> np.ndarray:
    x = np.arange(n, dtype=np.uint32)
    x = x - ((x >> 1) & 0x55555555)
    x = (x & 0x33333333) + ((x >> 2) & 0x33333333)
    x = (x + (x >> 4)) & 0x0F0F0F0F
    x = x + (x >> 8)
    x = x + (x >> 16)
    return (x & 0x3F).astype(np.int16)


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def binom_dim(N: int, D: int) -> int:
    return int(sum(comb(N, j) for j in range(min(N, D) + 1)))


def mobius_degree(vals: np.ndarray, p: int) -> int:
    v = np.array(vals, dtype=np.int64, copy=True) % p
    n = v.size.bit_length() - 1
    idx = np.arange(v.size)
    for i in range(n):
        bit = 1 << i
        sel = (idx & bit) != 0
        v[sel] = (v[sel] - v[idx[sel] ^ bit]) % p
    nz = np.flatnonzero(v)
    if nz.size == 0:
        return 0
    return int(popcount_arr(vals.size)[nz].max())


def symmetric_degree(weight_vals: list[int], p: int) -> int:
    deg = 0
    N = len(weight_vals) - 1
    for k in range(N + 1):
        coeff = 0
        for j in range(k + 1):
            b = comb(k, j)
            if p == 2:
                if b % 2:
                    coeff ^= weight_vals[j] & 1
            else:
                sign = 1 if (k - j) % 2 == 0 else 2
                coeff = (coeff + b * sign * weight_vals[j]) % 3
        if coeff % p:
            deg = k
    return deg


def rank_f3(A: np.ndarray) -> int:
    A = np.array(A, dtype=np.int64, copy=True) % 3
    n, m = A.shape
    row = 0
    for col in range(m):
        if row >= n:
            break
        nz = np.flatnonzero(A[row:, col])
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = 1 if int(A[row, col]) == 1 else 2
        A[row] = (A[row] * inv) % 3
        factors = A[:, col].copy()
        factors[row] = 0
        nzr = np.flatnonzero(factors)
        if nzr.size:
            A[nzr] = (A[nzr] - factors[nzr, None] * A[row]) % 3
        row += 1
    return row


def weight_values(N: int, d: int, coeffs: list[int], p: int) -> list[int]:
    out = []
    for w in range(N + 1):
        s = 0
        for k in range(1, d + 1):
            term = (coeffs[k - 1] * choose_mod(w, k, p)) % p
            if p == 2:
                s ^= term & 1
            else:
                s = (s + term) % p
        out.append(s)
    return out


def tables_from_weights(N: int, q_w: list[int], F_w: list[int]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    pc = popcount_arr(1 << N)
    q = np.array([q_w[int(w)] for w in pc], dtype=np.int64)
    F = np.array([F_w[int(w)] for w in pc], dtype=np.int64)
    P = (1 - (F * F) % 3) % 3
    return q, F, P


def two_block_n10() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    N = 10
    q = np.zeros(1 << N, dtype=np.int64)
    F = np.zeros(1 << N, dtype=np.int64)
    for x in range(1 << N):
        wa = int(x & 31).bit_count()
        wb = int(x >> 5).bit_count()
        q[x] = (wa & 1) | (wb & 1)
        F[x] = (wa * wa + wb * wb) % 3
    P = (1 - (F * F) % 3) % 3
    return q, F, P


def weak_or(q: np.ndarray, F: np.ndarray) -> bool:
    if int(q[0]) or int(F[0]) % 3:
        return False
    return not bool(np.any((q[1:] == 0) & (F[1:] % 3 == 0)))


def xor_mod3_ok() -> bool:
    for a in (0, 1):
        for b in (0, 1):
            if ((a + b + a * b) % 3) != (a ^ b):
                return False
    return True


def matrix_report(q: np.ndarray, P: np.ndarray) -> dict:
    Z = np.flatnonzero(q == 0)
    n = int(Z.size)
    xor = Z[:, None] ^ Z[None, :]
    M = P[xor] % 3
    A = (q[xor] == 0).astype(np.int64)
    off = ~np.eye(n, dtype=bool)
    return {
        "|Z|": n,
        "M": M,
        "A": A,
        "M_is_identity": bool(np.array_equal(M, np.eye(n, dtype=np.int64))),
        "rank_M": int(rank_f3(M)),
        "rank_q_alone": int(rank_f3(A)),
        "off_nonzero": int(np.sum((M != 0) & off)),
        "forced_zero_violations": int(np.sum(M[(q[xor] == 0) & off] != 0)),
        "diag_all_1": bool(np.all(np.diag(M) == 1)),
        "q_alone_equals_M": bool(np.array_equal(A, M)),
        "P_on_Z_nonzero": int(np.sum(P[Z] != 0)),
        "Z": Z,
    }


def check_results_schema(res: dict) -> None:
    require(res["wave"] == "41C", "wave id")
    require(res["alpha_lt_2_proved"] is False, "must not claim alpha<2")
    require(res["d_omega_logN_proved"] is False, "must not claim omega(log N)")
    require(res["lean_added"] is False, "Lean must stay absent")
    require(res["verdict"]["ALPHA_LT_2_NOT_FORCED"] is True, "verdict alpha")
    require(res["verdict"]["GATES_SURVIVE"] is True, "verdict gates")
    require(res["gates"]["A"]["survives"] is True, "recorded gate A")
    require(res["gates"]["B"]["survives"] is True, "recorded gate B")
    require(res["gates"]["C"]["survives"] is True, "recorded gate C")
    for row in res["random"]:
        require(row["coupled_uses_P"] is True, "random row must use P")
        require(row["q_alone_t_overlap_used_as_decision"] is False, "q-alone decision forbidden")
        require(row["q_alone_differs_from_coupled"] is True, "q-alone must differ from P")


def recompute_gates() -> dict:
    require(xor_mod3_ok(), "XOR mod 3 identity")

    # Gate A: degree-1 witness at N=5.
    q_w = weight_values(5, 1, [1], 2)
    F_w = weight_values(5, 1, [1], 3)
    q, F, P = tables_from_weights(5, q_w, F_w)
    require(weak_or(q, F), "d=1 N=5 weak-OR")
    require(mobius_degree(q, 2) == 1 and mobius_degree(F, 3) == 1, "d=1 degrees")
    require(5 <= 6 * 1 + 1, "N <= 6d+1")
    a = matrix_report(q, P)
    require(a["M_is_identity"] and a["rank_M"] == 16 and a["|Z|"] == 16, "d=1 M identity")
    require(a["|Z|"] == binom_dim(5, 2), "d=1 counting tight")
    require(a["rank_q_alone"] == 1 and not a["q_alone_equals_M"], "d=1 q-alone differs")
    require(a["forced_zero_violations"] == 0 and a["diag_all_1"], "d=1 diagonal law")
    require(a["P_on_Z_nonzero"] == 1, "d=1 P support on Z")

    # Gate B, d=2, N=8.
    q_w = weight_values(8, 2, [0, 1], 2)
    F_w = weight_values(8, 2, [1, 0], 3)
    q, F, P = tables_from_weights(8, q_w, F_w)
    require(weak_or(q, F), "d=2 N=8 weak-OR")
    require(mobius_degree(q, 2) <= 2 and mobius_degree(F, 3) <= 2, "d=2 N=8 degrees")
    b8 = matrix_report(q, P)
    require(b8["|Z|"] == 136, "d=2 N=8 |Z|")
    require(not b8["M_is_identity"] and b8["off_nonzero"] > 0, "d=2 N=8 M not identity")
    require(b8["rank_M"] == 37, "d=2 N=8 rank_M")
    require(b8["rank_M"] <= binom_dim(8, 4), "d=2 N=8 rank vs dim")
    require(b8["forced_zero_violations"] == 0, "d=2 N=8 forced zeros")
    require(not b8["q_alone_equals_M"], "d=2 N=8 coupling")

    # Gate B, d=2, N=10 two-block.
    q, F, P = two_block_n10()
    require(weak_or(q, F), "d=2 N=10 weak-OR")
    require(mobius_degree(q, 2) <= 2 and mobius_degree(F, 3) <= 2, "d=2 N=10 degrees")
    b10 = matrix_report(q, P)
    require(b10["|Z|"] == 256 and b10["M_is_identity"], "d=2 N=10 identity")
    require(b10["rank_M"] == 256 <= binom_dim(10, 4), "d=2 N=10 counting")
    require(b10["rank_q_alone"] == 1 and not b10["q_alone_equals_M"], "d=2 N=10 q-alone")

    # Listed arities N=11 and N=16.
    q_w = weight_values(11, 3, [1, 1, 1], 2)
    F_w = weight_values(11, 3, [0, 1, 2], 3)
    q, F, P = tables_from_weights(11, q_w, F_w)
    require(weak_or(q, F), "N=11 e123 weak-OR")
    n11 = matrix_report(q, P)
    require(n11["|Z|"] == 496 and not n11["M_is_identity"], "N=11 M not identity")
    require(n11["rank_M"] == 496 <= binom_dim(11, 6), "N=11 rank")
    require(n11["forced_zero_violations"] == 0, "N=11 forced zeros")

    q_w = weight_values(16, 3, [1, 1, 1], 2)
    F_w = weight_values(16, 3, [0, 1, 2], 3)
    q, F, P = tables_from_weights(16, q_w, F_w)
    require(weak_or(q, F), "N=16 e123 weak-OR")
    Z = np.flatnonzero(q == 0)
    require(int(Z.size) == 16512, "N=16 |Z|")
    require(int(Z.size) > binom_dim(16, 6), "N=16 |Z| exceeds dim, M cannot be identity")
    x, y = 0b1111, sum(1 << i for i in range(3, 11))
    require(int(q[x]) == 0 and int(q[y]) == 0, "N=16 witness zeros")
    require(int(P[x ^ y]) != 0 and int(q[x ^ y]) != 0, "N=16 off-diagonal witness")
    require(int(np.sum(P[Z] != 0)) == 1, "N=16 P vanishes on Z nonzero")

    # Gate B, d=3, N=27 and d=4, N=36, weight layers only.
    q27 = weight_values(27, 3, [1, 1, 1], 2)
    F27 = weight_values(27, 3, [0, 1, 2], 3)
    P27 = [(1 - (fv * fv) % 3) % 3 for fv in F27]
    require(all(not (q27[w] == 0 and F27[w] == 0) for w in range(1, 28)), "N=27 weak-OR")
    require(symmetric_degree(q27, 2) == 3 and symmetric_degree(F27, 3) == 3, "N=27 degrees")
    require(symmetric_degree(P27, 3) == 6, "N=27 deg P")
    Z27 = int(sum(comb(27, w) for w in range(28) if q27[w] == 0))
    require(Z27 == 33550336 and Z27 > binom_dim(27, 6), "N=27 |Z| vs dim")
    x, y = 0b1111, sum(1 << i for i in range(3, 11))
    require(q27[x.bit_count()] == 0 and q27[y.bit_count()] == 0, "N=27 witness in Z")
    require(P27[(x ^ y).bit_count()] == 1 and q27[(x ^ y).bit_count()] == 1, "N=27 offdiag")

    q36 = weight_values(36, 4, [1, 1, 1, 1], 2)
    F36 = weight_values(36, 4, [0, 1, 1, 1], 3)
    P36 = [(1 - (fv * fv) % 3) % 3 for fv in F36]
    require(all(not (q36[w] == 0 and F36[w] == 0) for w in range(1, 37)), "N=36 weak-OR")
    require(symmetric_degree(q36, 2) == 4 and symmetric_degree(F36, 3) == 4, "N=36 degrees")
    Z36 = int(sum(comb(36, w) for w in range(37) if q36[w] == 0))
    require(Z36 == 31961192704 and Z36 > binom_dim(36, 8), "N=36 |Z| vs dim")
    x, y = 0b11111, 0b1111100000
    require(q36[x.bit_count()] == 0 and q36[y.bit_count()] == 0, "N=36 witness in Z")
    require(P36[(x ^ y).bit_count()] == 1 and q36[(x ^ y).bit_count()] == 1, "N=36 offdiag")

    # Gate C: random q coupled with P=1-F^2, never q-alone.
    rng_ok = 0
    for N, d, seed in ((5, 1, 1), (8, 2, 1), (10, 2, 1), (11, 3, 1), (16, 3, 1)):
        q, F, P = random_pair(N, d, seed)
        Z = np.flatnonzero(q == 0)
        require(int(Z.size) > 1, f"random |Z| N={N}")
        # Compare coupled P with the q-alone overlap on a sample of pairs.
        disagree = 0
        samples = 0
        step = max(1, int(Z.size) // 40)
        for i in range(0, int(Z.size), step):
            for j in range(i + 1, min(int(Z.size), i + 1 + step)):
                z = int(Z[i]) ^ int(Z[j])
                samples += 1
                if (1 if int(q[z]) == 0 else 0) != int(P[z]):
                    disagree += 1
        require(samples > 0 and disagree > 0, f"random coupling N={N}")
        rng_ok += 1
    require(rng_ok == 5, "random gate C count")

    # 3-tensor diagonal is P(x), not the identity, on the d=1 witness.
    q_w = weight_values(5, 1, [1], 2)
    F_w = weight_values(5, 1, [1], 3)
    q, F, P = tables_from_weights(5, q_w, F_w)
    Z = np.flatnonzero(q == 0)
    require(int(np.sum(P[Z] != 0)) == 1, "T_xxx is not all-ones")

    return {
        "gate_A": True,
        "gate_B": True,
        "gate_C": True,
        "d1_rank": a["rank_M"],
        "d2_n8_rank": b8["rank_M"],
        "d2_n10_rank": b10["rank_M"],
        "n11_rank": n11["rank_M"],
    }


def random_pair(N: int, d: int, seed: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    # Match engine.py random_poly, which uses random.Random rather than numpy.
    import random as pyrandom

    def build(p: int, sd: int) -> np.ndarray:
        rr = pyrandom.Random(sd)
        size = 1 << N
        pc = popcount_arr(size)
        coeffs = np.zeros(size, dtype=np.int64)
        tops = []
        for mask in range(1, size):
            if int(pc[mask]) <= d:
                coeffs[mask] = rr.randrange(p)
                if int(pc[mask]) == d:
                    tops.append(mask)
        if tops and all(int(coeffs[t]) == 0 for t in tops):
            coeffs[rr.choice(tops)] = 1
        v = coeffs.copy()
        idx = np.arange(size)
        for i in range(N):
            bit = 1 << i
            sel = (idx & bit) != 0
            v[sel] = (v[sel] + v[idx[sel] ^ bit]) % p
        v[0] = 0
        return v

    q = build(2, seed)
    F = build(3, seed + 1000)
    P = (1 - (F * F) % 3) % 3
    _ = rng  # seed reserved for any future numpy draws
    return q, F, P


def compare_recorded(res: dict, recomputed: dict) -> None:
    inst = res["instances"]
    require(inst["d1_N5"]["rank_M"] == recomputed["d1_rank"], "recorded d1 rank")
    require(inst["d2_N8"]["rank_M"] == recomputed["d2_n8_rank"], "recorded d2 N=8 rank")
    require(inst["d2_N10"]["rank_M"] == recomputed["d2_n10_rank"], "recorded d2 N=10 rank")
    require(inst["n11_e123"]["rank_M"] == recomputed["n11_rank"], "recorded N=11 rank")
    require(inst["d1_N5"]["M_is_identity"] is True, "recorded d1 identity")
    require(inst["d2_N8"]["M_is_identity"] is False, "recorded d2 N=8 non-identity")
    require(inst["d2_N10"]["M_is_identity"] is True, "recorded d2 N=10 identity")
    require(inst["d3_N27"]["M_is_identity"] is False, "recorded N=27 non-identity")
    require(inst["d4_N36"]["M_is_identity"] is False, "recorded N=36 non-identity")
    require(inst["n16_e123"]["|Z|"] == 16512, "recorded N=16 |Z|")
    require(inst["d3_N27"]["|Z|"] == 33550336, "recorded N=27 |Z|")
    require(inst["d1_N5"]["q_alone_equals_M"] is False, "recorded coupling")
    require(inst["d3_N27"]["offdiag_witness"]["off_diagonal_nonzero"] is True, "N=27 witness")
    require(inst["d4_N36"]["offdiag_witness"]["off_diagonal_nonzero"] is True, "N=36 witness")


def tamper_suite(res: dict) -> None:
    tampered = json.loads(json.dumps(res))
    tampered["alpha_lt_2_proved"] = True
    try:
        check_results_schema(tampered)
        raise AssertionError("tampered alpha claim was accepted")
    except AssertionError as exc:
        if "tampered alpha claim was accepted" in str(exc):
            raise

    tampered = json.loads(json.dumps(res))
    tampered["instances"]["d2_N8"]["M_is_identity"] = True
    tampered["instances"]["d2_N8"]["rank_M"] = 136
    try:
        compare_recorded(tampered, {"d1_rank": 16, "d2_n8_rank": 37, "d2_n10_rank": 256, "n11_rank": 496})
        raise AssertionError("tampered N=8 identity was accepted")
    except AssertionError as exc:
        if "tampered N=8 identity was accepted" in str(exc):
            raise

    tampered = json.loads(json.dumps(res))
    tampered["instances"]["d3_N27"]["M_is_identity"] = True
    try:
        compare_recorded(tampered, {"d1_rank": 16, "d2_n8_rank": 37, "d2_n10_rank": 256, "n11_rank": 496})
        raise AssertionError("tampered N=27 identity was accepted")
    except AssertionError as exc:
        if "tampered N=27 identity was accepted" in str(exc):
            raise

    tampered = json.loads(json.dumps(res))
    tampered["random"][0]["q_alone_t_overlap_used_as_decision"] = True
    try:
        check_results_schema(tampered)
        raise AssertionError("tampered q-alone decision was accepted")
    except AssertionError as exc:
        if "tampered q-alone decision was accepted" in str(exc):
            raise

    tampered = json.loads(json.dumps(res))
    tampered["gates"]["B"]["survives"] = False
    tampered["verdict"]["GATES_SURVIVE"] = False
    try:
        check_results_schema(tampered)
        raise AssertionError("tampered gate failure was accepted")
    except AssertionError as exc:
        if "tampered gate failure was accepted" in str(exc):
            raise

    # A forged identity matrix on N=8 cannot match P(x XOR y).
    q_w = weight_values(8, 2, [0, 1], 2)
    F_w = weight_values(8, 2, [1, 0], 3)
    q, F, P = tables_from_weights(8, q_w, F_w)
    report = matrix_report(q, P)
    fake = np.eye(report["|Z|"], dtype=np.int64)
    require(not np.array_equal(fake, report["M"]), "forged identity equals M")


def main() -> int:
    require(RESULTS.is_file(), "results.json missing; run engine.py first")
    res = json.loads(RESULTS.read_text())
    check_results_schema(res)
    recomputed = recompute_gates()
    compare_recorded(res, recomputed)
    print(f"VERIFIED {CHECKS}/{CHECKS}")
    print("GATES_SURVIVE")
    print("ALPHA_LT_2_NOT_FORCED")
    tamper_suite(res)
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AssertionError as exc:
        print(f"VERIFY_FAILED {exc}", file=sys.stderr)
        raise SystemExit(1)
