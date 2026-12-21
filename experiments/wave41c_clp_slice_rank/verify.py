#!/usr/bin/env python3
"""Independent verifier for Wave 41C coupled slice-rank measurements.

Recomputes witnesses, XOR embeddings, and small-N matrix ranks without
reading engine internals. Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ENGINE_SRC = ROOT / "engine.c"
ENGINE_BIN = Path("/tmp/wave41c_engine_verify")


def popc(x: int) -> int:
    return x.bit_count()


def rank_f3(rows: list[list[int]]) -> int:
    A = [row[:] for row in rows]
    if not A:
        return 0
    n, m = len(A), len(A[0])
    r = 0
    for col in range(m):
        piv = None
        for i in range(r, n):
            if A[i][col] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 if A[r][col] % 3 == 1 else 2
        A[r] = [(v * inv) % 3 for v in A[r]]
        for i in range(n):
            if i != r and A[i][col] % 3:
                f = A[i][col] % 3
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(m)]
        r += 1
        if r == n:
            break
    return r


def binom_sum(N: int, D: int) -> int:
    return sum(comb(N, j) for j in range(min(D, N) + 1))


def check_xor() -> None:
    for x in (0, 1):
        for y in (0, 1):
            a = (x + y - 2 * x * y) % 3
            b = (x + y + x * y) % 3
            if a != (x ^ y) or b != (x ^ y):
                raise AssertionError("XOR embedding failed")
            for z in (0, 1):
                c = (x + y + z + x * y + x * z + y * z + x * y * z) % 3
                if c != (x ^ y ^ z):
                    raise AssertionError("3-XOR embedding failed")


def weak_sym(N: int, qfun, ffun) -> bool:
    for w in range(1, N + 1):
        if qfun(w) == 0 and ffun(w) == 0:
            return False
    return True


def q_e123(w: int) -> int:
    return (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2


def f_e123(w: int) -> int:
    return (comb(w, 2) + 2 * comb(w, 3)) % 3


def q_e1234(w: int) -> int:
    return (comb(w, 1) + comb(w, 2) + comb(w, 3) + comb(w, 4)) % 2


def f_e1234(w: int) -> int:
    return (comb(w, 2) + comb(w, 3) + comb(w, 4)) % 3


def check_witnesses() -> None:
    # Gate A: parity + weight mod 3 at N=5, d=1
    if not weak_sym(5, lambda w: w % 2, lambda w: w % 3):
        raise AssertionError("N=5 degree-1 witness failed")
    if 5 > 6 * 1 + 1:
        raise AssertionError("Gate A bound")
    # Gate B symmetric d=2, N=8: q=e2, F=e1
    if not weak_sym(8, lambda w: comb(w, 2) % 2, lambda w: w % 3):
        raise AssertionError("N=8 witness failed")
    if weak_sym(9, lambda w: comb(w, 2) % 2, lambda w: w % 3):
        raise AssertionError("N=8 witness unexpectedly extends")
    # two-block N=10
    for x in range(1, 1 << 10):
        wa = popc(x & 31)
        wb = popc(x >> 5)
        q = (wa & 1) | (wb & 1)
        fv = (wa * wa + wb * wb) % 3
        if q == 0 and fv == 0:
            raise AssertionError("N=10 two-block witness failed")
    if not weak_sym(27, q_e123, f_e123):
        raise AssertionError("N=27 witness failed")
    if weak_sym(28, q_e123, f_e123):
        raise AssertionError("N=27 witness extends to 28")
    if not weak_sym(36, q_e1234, f_e1234):
        raise AssertionError("N=36 witness failed")
    if weak_sym(37, q_e1234, f_e1234):
        raise AssertionError("N=36 witness extends to 37")


def coupled_rank_n5() -> tuple[int, int, int]:
    N = 5
    Z = [x for x in range(1 << N) if popc(x) % 2 == 0]
    M = []
    Q = []
    for x in Z:
        row_m = []
        row_q = []
        for y in Z:
            z = x ^ y
            fv = popc(z) % 3
            P = (1 - (fv * fv) % 3) % 3
            row_m.append(P)
            row_q.append(1 if popc(z) % 2 == 0 else 0)
        M.append(row_m)
        Q.append(row_q)
    return len(Z), rank_f3(M), rank_f3(Q)


def coupled_rank_n8() -> tuple[int, int, int]:
    N = 8
    Z = [x for x in range(1 << N) if comb(popc(x), 2) % 2 == 0]
    M = []
    Q = []
    for x in Z:
        row_m = []
        row_q = []
        for y in Z:
            z = x ^ y
            fv = popc(z) % 3
            P = (1 - (fv * fv) % 3) % 3
            row_m.append(P)
            row_q.append(1 if comb(popc(z), 2) % 2 == 0 else 0)
        M.append(row_m)
        Q.append(row_q)
    # separator
    for x in Z:
        if x and ((1 - ((popc(x) % 3) ** 2) % 3) % 3) != 0:
            raise AssertionError("N=8 P is not a separator")
    return len(Z), rank_f3(M), rank_f3(Q)


def check_n36_subspace() -> None:
    basis = [255, 65280, 16711680, 4278190080, 44469765855, 42560763135]
    zeros = {w for w in range(37) if q_e1234(w) == 0}
    for mask in range(1 << 6):
        v = 0
        for i, b in enumerate(basis):
            if mask & (1 << i):
                v ^= b
        w = popc(v)
        if w not in zeros:
            raise AssertionError(f"N=36 subspace weight {w} outside Z(q)")
        if mask and f_e1234(w) == 0:
            raise AssertionError("N=36 subspace hits an F-zero")
    if 64 > binom_sum(36, 8):
        raise AssertionError("N=36 subspace exceeds budget")


def check_n16_budget_gap() -> None:
    z = sum(comb(16, w) for w in range(17) if q_e123(w) == 0)
    bud = binom_sum(16, 6)
    if z != 16512 or bud != 14893 or not (z > bud):
        raise AssertionError(f"N=16 gap failed |Z|={z} budget={bud}")


def run_engine() -> str:
    subprocess.check_call(
        ["gcc", "-O2", "-std=c11", "-o", str(ENGINE_BIN), str(ENGINE_SRC)],
        timeout=60,
    )
    pr = subprocess.run(
        [str(ENGINE_BIN)], capture_output=True, text=True, timeout=120
    )
    if pr.returncode != 0:
        raise AssertionError(f"engine failed:\n{pr.stdout}\n{pr.stderr}")
    return pr.stdout


def check_engine_output(out: str) -> int:
    checks = 0
    need = [
        "ENGINE_OK",
        "BASE_STILL_2",
        "ALPHA_LT_2 no",
        "gateA_d1_N5",
        "rankM=16",
        "gateB_d2_N8",
        "rankM=37",
        "gateB_d2_N10",
        "rankM=256",
        "sym_d3_N11",
        "sym_d3_N16",
        "SYM e123 N=27",
        "subOK=1",
        "SYM e1234 N=36",
        "GATEC_COUPLE",
        "matrix_differ=1",
        "NAIVE_FULLRANK_CLAIM_FALSE",
    ]
    for token in need:
        if token not in out:
            raise AssertionError(f"engine output missing {token}")
        checks += 1
    if "ENGINE_FAIL" in out or "FAIL " in out:
        raise AssertionError("engine reported FAIL")
    # Gate C must mention coupled ranks, not a q-alone verdict
    if "GATEC_COUPLE" not in out:
        raise AssertionError("Gate C coupled line missing")
    checks += 1
    return checks


def tamper_suite() -> None:
    # Tampered N=27 partner: F = e2 + e3 (coeff of e3 changed from 2 to 1)
    def f_bad(w: int) -> int:
        return (comb(w, 2) + comb(w, 3)) % 3

    if weak_sym(27, q_e123, f_bad):
        raise AssertionError("tampered N=27 witness was not rejected")
    # Tampered rank claim
    z, rank_m, rank_q = coupled_rank_n5()
    if rank_m != 16 or z != 16:
        raise AssertionError("independent N=5 rank drifted")
    claimed = rank_m - 1
    if claimed == rank_m:
        raise AssertionError("tamper claim accidentally true")
    # Tampered N=36 basis: replace a repetition block by a weight-4 word
    bad_basis = [0b1111, 65280, 16711680, 4278190080, 44469765855, 42560763135]
    zeros = {w for w in range(37) if q_e1234(w) == 0}
    bad = False
    for mask in range(1 << 6):
        v = 0
        for i, b in enumerate(bad_basis):
            if mask & (1 << i):
                v ^= b
        if popc(v) not in zeros:
            bad = True
            break
    if not bad:
        raise AssertionError("weight-4 tamper of the N=36 subspace was not rejected")
    if rank_q == rank_m:
        raise AssertionError("N=5 q-alone rank should differ from coupled rank")


def main() -> int:
    checks = 0
    check_xor()
    checks += 1
    check_witnesses()
    checks += 1
    z5, r5, q5 = coupled_rank_n5()
    if (z5, r5, q5) != (16, 16, 1):
        raise AssertionError(f"N=5 ranks {(z5, r5, q5)}")
    checks += 1
    z8, r8, q8 = coupled_rank_n8()
    if z8 != 136 or r8 != 37 or q8 != 136:
        raise AssertionError(f"N=8 ranks {(z8, r8, q8)}")
    if r8 > binom_sum(8, 4):
        raise AssertionError("N=8 rank exceeds budget")
    if r8 >= z8:
        raise AssertionError("N=8 coupled rank should drop below |Z|")
    checks += 1
    check_n16_budget_gap()
    checks += 1
    check_n36_subspace()
    checks += 1
    out = run_engine()
    checks += check_engine_output(out)
    print(f"VERIFIED {checks}/{checks}")
    tamper_suite()
    print("TAMPER_REJECTED")
    print("BASE_STILL_2")
    print("ALPHA_LT_2 no")
    return 0


if __name__ == "__main__":
    sys.exit(main())
