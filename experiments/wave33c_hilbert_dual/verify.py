#!/usr/bin/env python3
"""Independent Wave 33C verifier.

Recomputes the obstruction arithmetic, replays the C checker, checks the
real dual branching claim, and rejects tampered certificates.
Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import json
import subprocess
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"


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


def e2_zeros(n: int) -> int:
    return sum(1 for x in range(1 << n) if choose_mod(bin(x).count("1"), 2, 2) == 0)


def two_block_weak_or() -> bool:
    for x in range(1, 1 << 10):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        q = 1 if ((wa & 1) or (wb & 1)) else 0
        fv = (wa * wa + wb * wb) % 3
        if q == 0 and fv == 0:
            return False
    return True


def mons(n: int, k: int) -> list[int]:
    out = [0]
    for r in range(1, k + 1):
        for comb in combinations(range(n), r):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def real_parity_branch(n: int = 8) -> float:
    zs = [x for x in range(1 << n) if bin(x).count("1") % 2 == 0]
    # origin degree over the reals equals 4 for this instance; dual through degree 3.
    k = 3
    M = mons(n, k)
    A = np.zeros((len(zs), len(M)), dtype=float)
    for i, x in enumerate(zs):
        for j, t in enumerate(M):
            A[i, j] = 1.0 if (t & x) == t else 0.0
    u, s, _vt = np.linalg.svd(A, full_matrices=True)
    rank = int(np.sum(s > 1e-8))
    K = u[:, rank:]
    origin = zs.index(0)
    row = K[origin, :]
    if np.linalg.norm(row) < 1e-10:
        raise AssertionError("no real dual")
    w = K @ (row / np.dot(row, row))
    w = w / w[origin]
    if np.linalg.norm(A.T @ w) > 1e-6:
        raise AssertionError("real dual moments")
    l1_0 = l1_1 = 0.0
    for x, wi in zip(zs, w):
        if x & 1:
            l1_1 += abs(wi)
        else:
            l1_0 += abs(wi)
    return (l1_0 + l1_1) / max(l1_0, l1_1)


def compile_and_run() -> str:
    src = ROOT / "verify_independent.c"
    exe = Path("/tmp/wave33c_verify_independent")
    subprocess.check_call(["gcc", "-O2", "-o", str(exe), str(src)])
    return subprocess.check_output([str(exe)], text=True)


def check_certificate(cert: dict) -> None:
    assert cert["obstruction"] == "tight_derivative_doubling"
    assert cert["e2_N8_origin_degree"] == 2
    assert cert["e2_N8_min_derivative_origin_degree"] == 4
    assert cert["e2_N8_ratio"] == 2
    assert cert["e2_N8_sum_isolates"] == 0
    assert cert["parity_N7_origin_degree"] == 3
    assert cert["parity_N7_min_derivative_origin_degree"] == 6
    assert cert["two_block_F_degree"] == 2
    assert cert["two_block_product_degree"] == 4
    assert cert["sym3_N12_origin_degree"] == 3
    assert cert["real_parity_N8_l1_branch"] == 2
    assert cert["alpha_lt_2_proved"] is False
    assert cert["e2_N8_min_derivative_origin_degree"] == 2 * cert["e2_N8_origin_degree"]
    assert cert["parity_N7_min_derivative_origin_degree"] == 2 * cert["parity_N7_origin_degree"]
    assert cert["two_block_product_degree"] == 2 * cert["two_block_F_degree"]
    assert e2_zeros(8) == 136
    assert two_block_weak_or()


def tamper_rejected(cert: dict) -> bool:
    bad = dict(cert)
    bad["e2_N8_min_derivative_origin_degree"] = 3
    try:
        check_certificate(bad)
    except AssertionError:
        return True
    return False


def main() -> int:
    cert = json.loads(CERT.read_text())
    check_certificate(cert)
    out = compile_and_run()
    need = [
        "E2_N8_OD 2",
        "E2_N8_MIN_DERIV_OD 4",
        "E2_N8_SUM_OK 0",
        "PARITY_N7_OD 3",
        "PARITY_N7_MIN_DERIV_OD 6",
        "TWOBLOCK_F_DEG 2",
        "TWOBLOCK_PRODUCT_DEG 4",
        "SYM3_N12_OD 3",
        "INDEPENDENT_OK",
    ]
    for line in need:
        if line not in out:
            print("MISSING", line)
            print(out)
            return 1
    branch = real_parity_branch(8)
    if abs(branch - 2.0) > 1e-6:
        print("real dual branch", branch)
        return 1
    if not tamper_rejected(cert):
        print("tamper was not rejected")
        return 1
    print("VERIFIED")
    print("TAMPER_REJECTED")
    print("BASE_STILL_2")
    return 0


if __name__ == "__main__":
    sys.exit(main())
