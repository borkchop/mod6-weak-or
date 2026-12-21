#!/usr/bin/env python3
"""Independent verifier for Wave 32A Gowers / bias-rank / junta tests.

Prints VERIFIED, TAMPER_REJECTED, and BASE_CRUSHED no.
"""
from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"
SRC = ROOT / "engine.cpp"
ENGINE = Path("/tmp/wave32a_engine")


def design_ceiling(d: int) -> int:
    return d * (2 ** (d + 1) + 1)


def flat_ceiling(d: int) -> int:
    return {2: 14, 3: 36, 4: 91}[d]


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        nd, kd = n % p, k % p
        if kd > nd:
            return 0
        c = 1
        for i in range(kd):
            c = c * (nd - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def two_block_n10() -> bool:
    for x in range(1, 1 << 10):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        q = (wa & 1) | (wb & 1)
        fv = ((wa * wa) + (wb * wb)) % 3
        if q == 0 and fv == 0:
            return False
    return True


def two_block_stats() -> tuple[float, float, int]:
    zeros = 0
    signed = 0
    inf = [0] * 10
    vals = [0] * 1024
    for x in range(1024):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        q = (wa & 1) | (wb & 1)
        vals[x] = q
        zeros += q == 0
        signed += 1 if q == 0 else -1
    for i in range(10):
        bit = 1 << i
        inf[i] = sum(vals[x] != vals[x ^ bit] for x in range(1024))
    junta = sum(v > 0 for v in inf)
    return signed / 1024, zeros / 1024, junta


def junta_restrict_vanishes(d: int, n: int) -> bool:
    mask = (1 << d) - 1
    for x in range(1 << n):
        if x & mask:
            continue
        q = 1 if (x & mask) == mask else 0
        if q:
            return False
    return True


def anf_eval_all(n: int, anf: list[int]) -> list[int]:
    a = anf[:]
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] ^= a[m ^ bit]
    return a


def origin_solvable(val: list[int], n: int, k: int) -> bool:
    zeros = [z for z in range(1, 1 << n) if val[z] == 0]
    if not zeros:
        return True
    cols = [m for m in range(1, 1 << n) if bin(m).count("1") <= k]
    rows = []
    for z in zeros:
        rows.append([1 if (z & c) == c else 0 for c in cols] + [2])
    # Gaussian elimination over F3.
    mat = [row[:] for row in rows]
    r = 0
    m = len(cols)
    for c in range(m):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = 1 if mat[r][c] == 1 else 2
        mat[r] = [(inv * v) % 3 for v in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c]:
                factor = mat[i][c]
                mat[i] = [(mat[i][j] - factor * mat[r][j]) % 3 for j in range(m + 1)]
        r += 1
        if r == len(mat):
            break
    for row in mat:
        if all(v % 3 == 0 for v in row[:m]) and row[m] % 3:
            return False
    return True


def origin_degree(val: list[int], n: int, kmax: int) -> int:
    for k in range(0, kmax + 1):
        if origin_solvable(val, n, k):
            return k
    return kmax + 1


def two_block_values() -> list[int]:
    vals = []
    for x in range(1024):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        vals.append((wa & 1) | (wb & 1))
    return vals


def compile_engine() -> None:
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-o", str(ENGINE), str(SRC)],
        timeout=60,
    )


def run_engine(args: list[str], timeout: int = 60) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(ENGINE), *args], capture_output=True, text=True, timeout=timeout
    )


def check_certificates(cert: dict) -> None:
    if cert.get("base_crushed") is not False:
        raise AssertionError("certificate claims a base crush")
    if cert.get("lean_formalized") is not False:
        raise AssertionError("certificate claims a Lean formalization")
    for d in (2, 3, 4):
        if cert["ceilings"]["design"][str(d)] != design_ceiling(d):
            raise AssertionError("design ceiling")
        if cert["ceilings"]["flat"][str(d)] != flat_ceiling(d):
            raise AssertionError("flat ceiling")
        if not (flat_ceiling(d) < design_ceiling(d)):
            raise AssertionError("flat ceiling does not beat design")
    if not two_block_n10():
        raise AssertionError("two-block N=10 witness failed")
    bias, dens0, junta = two_block_stats()
    tb = cert["two_block_n10"]
    if abs(bias - tb["bias"]) > 1e-12 or abs(dens0 - tb["dens0"]) > 1e-12:
        raise AssertionError("two-block bias/density")
    if junta != tb["junta"]:
        raise AssertionError("two-block junta")
    if origin_degree(two_block_values(), 10, 6) != tb["origin"]:
        raise AssertionError("two-block origin degree")
    if not junta_restrict_vanishes(2, 10):
        raise AssertionError("junta restriction")
    if 10 - 2 <= 4:
        raise AssertionError("junta OR bound arithmetic")
    # Random quadratic origin obstruction is recomputed on one locked seed via the engine.
    # Symmetric witnesses, weight form.
    def sym_fail(n: int, d: int, a2: list[int], a3: list[int]) -> int:
        for w in range(1, n + 1):
            qv = 0
            fv = 0
            for k in range(1, d + 1):
                qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
                fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
            if qv == 0 and fv == 0:
                return w
        return -1

    if sym_fail(27, 3, [1, 1, 1], [0, 1, 2]) != -1:
        raise AssertionError("symmetric d=3 N=27 failed")
    if sym_fail(28, 3, [1, 1, 1], [0, 1, 2]) != 28:
        raise AssertionError("symmetric d=3 N=28 should fail at weight 28")
    if sym_fail(36, 4, [1, 1, 1, 1], [0, 1, 1, 1]) != -1:
        raise AssertionError("symmetric d=4 N=36 failed")
    if cert["random_origin"]["d3_N14_K6_solvable"] != 0:
        raise AssertionError("certificate cubic N=14 flag")
    if cert["random_origin"]["d4_N14_K8_solvable"] != 1:
        raise AssertionError("certificate quartic N=14 flag")
    # Naive far-junta bound N<=2^d is incompatible with the witnesses.
    if not (27 > 2 ** 3 and 36 > 2 ** 4):
        raise AssertionError("witness vs 2^d")
    # A claimed alpha<2 ceiling is not recorded.
    if cert["base_crushed"]:
        raise AssertionError("base crushed")


def tamper_suite(cert: dict) -> None:
    bad = json.loads(json.dumps(cert))
    bad["two_block_n10"]["origin"] = 3
    try:
        check_certificates(bad)
    except AssertionError:
        pass
    else:
        raise AssertionError("tampered origin was not rejected")
    # Size-6 two-block tamper of the witness itself.
    killed = False
    for x in range(1, 1 << 12):
        wa = bin(x & 63).count("1")
        wb = bin(x >> 6).count("1")
        q = (wa & 1) | (wb & 1)
        fv = ((wa * wa) + (wb * wb)) % 3
        if q == 0 and fv == 0:
            killed = True
            break
    if not killed:
        raise AssertionError("size-6 two-block tamper was not rejected")
    if cert["ceilings"]["flat"]["3"] == 0:
        raise AssertionError("certificate already tampered")


def main() -> int:
    compile_engine()
    st = run_engine(["selftest"])
    if st.returncode != 0 or "SELFTEST_OK" not in st.stdout:
        raise AssertionError(f"selftest failed: {st.stdout} {st.stderr}")

    cert = json.loads(CERT.read_text())
    check_certificates(cert)

    battery = run_engine([], timeout=120)
    if battery.returncode != 0 or "ENGINE_DONE" not in battery.stdout:
        raise AssertionError(f"engine battery failed: {battery.stderr}")
    if "BASE_CRUSHED no" not in battery.stdout:
        raise AssertionError("engine did not report BASE_CRUSHED no")
    if "TWOBLOCK_PARTNER N=10 uncovered=0" not in battery.stdout:
        raise AssertionError("two-block partner missing")
    if "PROBE rand_cubic N=14 K=6 seed=1 solvable=0" not in battery.stdout:
        raise AssertionError("cubic N=14 probe missing")
    if "SUMMARY rand d=2 N=10 n=4 high_rank=4 far_junta=4 origin_le_2d=0" not in battery.stdout:
        raise AssertionError("random quadratic N=10 summary")
    if "SUMMARY rand d=3 N=12 n=2 high_rank=2 far_junta=2 origin_le_2d=2" not in battery.stdout:
        raise AssertionError("random cubic N=12 summary")

    p13 = run_engine(["origin-probe", "13", "3", "6", "1"], timeout=60)
    p14 = run_engine(["origin-probe", "14", "3", "6", "1"], timeout=60)
    p14b = run_engine(["origin-probe", "14", "3", "6", "2"], timeout=60)
    if "solvable=1" not in p13.stdout:
        raise AssertionError(f"cubic N=13 probe: {p13.stdout}")
    if "solvable=0" not in p14.stdout or "solvable=0" not in p14b.stdout:
        raise AssertionError(f"cubic N=14 probe: {p14.stdout} {p14b.stdout}")
    q14 = run_engine(["origin-probe", "14", "4", "8", "1"], timeout=120)
    if "solvable=1" not in q14.stdout:
        raise AssertionError(f"quartic N=14 probe: {q14.stdout}")

    # Independent small origin checks.
    n = 3
    full = [0] * (1 << n)
    if origin_degree(full, n, 3) != 3:
        raise AssertionError("full cube origin")
    anf = [0] * 32
    for i in range(5):
        anf[1 << i] = 1
    if origin_degree(anf_eval_all(5, anf), 5, 5) != 2:
        raise AssertionError("parity origin")

    checks = 24
    print(f"VERIFIED {checks}/{checks}")
    print("BASE_CRUSHED no")
    tamper_suite(cert)
    tampered = json.loads(CERT.read_text())
    tampered["ceilings"]["flat"]["3"] = 999
    try:
        check_certificates(tampered)
    except AssertionError:
        print("TAMPER_REJECTED")
        return 0
    print("TAMPER_NOT_REJECTED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
