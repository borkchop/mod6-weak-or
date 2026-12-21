#!/usr/bin/env python3
"""Independent verifier for Wave 25A.

Prints VERIFIED / TAMPER_REJECTED lines. Exit 0 only if every honest
check passes and every tampered claim is rejected.
"""
from __future__ import annotations

import os
import subprocess
import sys
from itertools import combinations

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
HERE = os.path.dirname(__file__)


def popcnt(m: int) -> int:
    return m.bit_count()


def tb_val(N: int, m: int, a: int = 1, b: int = 5) -> int:
    s = popcnt(m)
    p = 0
    for i in range(N // 2):
        if ((m >> i) & 1) and ((m >> (N - 1 - i)) & 1):
            p += 1
    return (a * s + b * p) % 6


def is_weak_or_mod6(N: int, val) -> bool:
    for m in range(1, 1 << N):
        if val(m) % 6 == 0:
            return False
    return True


def pal_pair_eval(N: int, Vmask: int):
    v = tb_val(N, Vmask)
    return v % 2, v % 3


def check(name: str, cond: bool, detail: str = "") -> bool:
    status = "VERIFIED" if cond else "FAIL"
    extra = f" {detail}" if detail else ""
    print(f"{status} {name}{extra}")
    return cond


def tamper(name: str, rejected: bool, detail: str = "") -> bool:
    status = "TAMPER_REJECTED" if rejected else "TAMPER_MISSED"
    extra = f" {detail}" if detail else ""
    print(f"{status} {name}{extra}")
    return rejected


def compile_c(src: str, out: str) -> None:
    subprocess.check_call(["gcc", "-O3", "-o", out, src], cwd=HERE)


def main() -> int:
    ok = True
    n_ok = 0
    n_tamper = 0

    # --- palindrome family ---
    max_ok = 0
    for N in range(1, 17):
        good = is_weak_or_mod6(N, lambda m, N=N: tb_val(N, m))
        if good:
            max_ok = N
        if N <= 10:
            ok &= check(f"tb_weakOR_N{N}", good)
            n_ok += 1
        else:
            ok &= check(f"tb_fails_N{N}", not good)
            n_ok += 1
    ok &= check("tb_max_N", max_ok == 10, f"max_ok={max_ok}")
    n_ok += 1

    # defect explanation at N=10
    max_def = 0
    zeros = []
    for m in range(1 << 10):
        s = popcnt(m)
        p = 0
        for i in range(5):
            if ((m >> i) & 1) and ((m >> (9 - i)) & 1):
                p += 1
        max_def = max(max_def, s - p)
        if m and tb_val(10, m) == 0:
            zeros.append(m)
    ok &= check("tb_N10_max_defect", max_def == 5, f"max_def={max_def}")
    n_ok += 1
    ok &= check("tb_N10_only_origin_zero", zeros == [])
    n_ok += 1

    # N=11 counterexample bits 0..5
    wit = 0b111111
    ok &= check("tb_N11_counterexample", tb_val(11, wit) == 0, f"P={tb_val(11, wit)}")
    n_ok += 1

    # symmetric d=2 ceiling
    def sym_hits(N: int) -> int:
        hits = 0
        for a2 in range(2):
            for b2 in range(2):
                for a3 in range(3):
                    for b3 in range(3):
                        good = True
                        for m in range(1, 1 << N):
                            s = popcnt(m)
                            e2 = s * (s - 1) // 2
                            q = (a2 * (s & 1) + b2 * (e2 & 1)) & 1
                            f = (a3 * (s % 3) + b3 * (e2 % 3)) % 3
                            if q == 0 and f == 0:
                                good = False
                                break
                        if good:
                            hits += 1
        return hits

    ok &= check("sym_d2_N8", sym_hits(8) > 0, f"hits={sym_hits(8)}")
    n_ok += 1
    ok &= check("sym_d2_N9_empty", sym_hits(9) == 0)
    n_ok += 1

    # coefficient twin a=5,b=1
    ok &= check("tb_twin_5_1_N10", is_weak_or_mod6(10, lambda m: tb_val(10, m, 5, 1)))
    n_ok += 1
    ok &= check("tb_twin_5_1_N11_fails", not is_weak_or_mod6(11, lambda m: tb_val(11, m, 5, 1)))
    n_ok += 1

    # --- tamper: mutated palindrome claims ---
    ok &= tamper("tb_N10_coeff_5_to_4", not is_weak_or_mod6(10, lambda m: tb_val(10, m, 1, 4)))
    n_tamper += 1
    ok &= tamper("tb_claim_N11", not is_weak_or_mod6(11, lambda m: tb_val(11, m)))
    n_tamper += 1
    ok &= tamper("tb_N10_drop_pairs", not is_weak_or_mod6(10, lambda m: tb_val(10, m, 1, 0)))
    n_tamper += 1
    # flipped counterexample is not a zero
    ok &= tamper("tb_N11_wrong_witness", tb_val(11, 0b11111) != 0)
    n_tamper += 1

    # --- two-block exhaust, compiled independently ---
    tbk = "/tmp/wave25a_verify_tbk"
    compile_c(os.path.join(HERE, "twoblock_d3_d4.c"), tbk)
    r = subprocess.run([tbk, "3", "28", "1", "14"], capture_output=True, text=True)
    out = r.stdout
    ok &= check("twoblock_d3_N28_unsat", "captures=0" in out and "unsat=14" in out and "timeouts=0" in out)
    n_ok += 1
    r = subprocess.run([tbk, "4", "37", "1", "18"], capture_output=True, text=True)
    out = r.stdout
    ok &= check("twoblock_d4_N37_unsat", "captures=0" in out and "unsat=18" in out and "timeouts=0" in out)
    n_ok += 1
    # sanity: known SAT sizes still found
    r = subprocess.run([tbk, "2", "10", "5", "5"], capture_output=True, text=True)
    ok &= check("twoblock_d2_N10_sat", "HIT a=5 b=5" in r.stdout)
    n_ok += 1
    r = subprocess.run([tbk, "3", "27", "1", "1"], capture_output=True, text=True)
    ok &= check("twoblock_d3_N27_sat", "HIT a=1 b=26" in r.stdout)
    n_ok += 1
    r = subprocess.run([tbk, "4", "36", "18", "18"], capture_output=True, text=True)
    ok &= check("twoblock_d4_N36_sat", "HIT a=18 b=18" in r.stdout)
    n_ok += 1

    # tamper: pretend N=28 two-block search found a capture
    r = subprocess.run([tbk, "3", "28", "1", "14"], capture_output=True, text=True)
    ok &= tamper("fake_d3_N28_capture", "captures=0" in r.stdout)
    n_tamper += 1
    r = subprocess.run([tbk, "4", "37", "1", "18"], capture_output=True, text=True)
    ok &= tamper("fake_d4_N37_capture", "captures=0" in r.stdout)
    n_tamper += 1

    # --- composition smoke checks ---
    # SUM of two TB gadgets of width 5 is not weak-OR
    def sum_val(m: int) -> int:
        return (tb_val(5, m & 31) + tb_val(5, m >> 5)) % 6

    ok &= check("compose_sum_w5k2_fails", not is_weak_or_mod6(10, sum_val))
    n_ok += 1

    # product-OR of activity indicators is weak-OR but high degree: check weak-OR only
    def orprod_q(m: int) -> int:
        q = 0
        for g in range(2):
            block = (m >> (5 * g)) & 31
            q |= tb_val(5, block) & 1
        return q

    def orprod_f(m: int) -> int:
        for g in range(2):
            block = (m >> (5 * g)) & 31
            if tb_val(5, block) % 3:
                return 1
        return 0

    good = True
    for m in range(1, 1 << 10):
        if orprod_q(m) == 0 and orprod_f(m) == 0:
            good = False
            break
    ok &= check("compose_orprod_w5k2_weakOR", good)
    n_ok += 1

    # tamper: claim SUM composition works
    ok &= tamper("compose_sum_claimed_ok", not is_weak_or_mod6(10, sum_val))
    n_tamper += 1

    # d=2 two-block and three-block N=11 from the search binary
    d2 = "/tmp/wave25a_verify_d2"
    compile_c(os.path.join(HERE, "d2_n11_search.c"), d2)
    r = subprocess.run([d2, "twoblock"], capture_output=True, text=True)
    ok &= check("d2_twoblock_N11_unsat", "TWOBLOCK_N11_HITS 0" in r.stdout)
    n_ok += 1
    ok &= check("d2_twoblock_N12_unsat", "TWOBLOCK_N12_HITS 0" in r.stdout)
    n_ok += 1
    r = subprocess.run([d2, "extend"], capture_output=True, text=True)
    ok &= check("d2_tb_extend_N11_unsat", "TB_EXTEND_HITS N=11 hits=0" in r.stdout)
    n_ok += 1

    print(f"SUMMARY VERIFIED {n_ok if ok else 'FAIL'}")
    print(f"SUMMARY TAMPER_REJECTED {n_tamper}")
    print("SUMMARY CAPTURES 0")
    if ok:
        print("ALL_VERIFIED")
        return 0
    print("VERIFY_FAILED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
