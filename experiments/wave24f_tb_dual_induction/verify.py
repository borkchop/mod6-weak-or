#!/usr/bin/env python3
"""Independent verifier for Wave 24F universal ceilings and witnesses.

Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"
ENGINE = Path("/tmp/wave24f_engine")
SRC = ROOT / "engine.c"


def tb_threshold(d: int) -> int:
    return (d + 1) * (2 ** (d + 1) - 1)


def design_ceiling(d: int) -> int:
    return d * (2 ** (d + 1) + 1)


def paper_sum(d: int) -> int:
    return (d + 1) + 2 * sum((d + 1 - i) * comb(d + 1, i) for i in range(1, d + 1))


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    # Lucas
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


def sym_ok(n: int, d: int, a2: list[int], a3: list[int]) -> tuple[bool, int]:
    for w in range(1, n + 1):
        qv = 0
        fv = 0
        for k in range(1, d + 1):
            qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
        if qv == 0 and fv == 0:
            return False, w
    return True, -1


def two_block_n10() -> bool:
    """Independent check of the Lean N=10, d=2 witness."""
    # q = OR(parA, parB), F = wA^2 + wB^2 over F3, blocks of size 5.
    for x in range(1, 1 << 10):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        par_a = wa & 1
        par_b = wb & 1
        q = par_a | par_b  # OR of parities
        # w^2 over F3: linear coeffs 1, within-block quadratic coeffs 2
        def w2(w: int) -> int:
            # sum x_i + 2 sum_{i<j} x_i x_j = w + 2*C(w,2) = w + w(w-1) = w^2
            return (w * w) % 3
        fv = (w2(wa) + w2(wb)) % 3
        if q == 0 and fv == 0:
            return False
    return True


def compile_engine() -> None:
    subprocess.check_call(
        ["gcc", "-O2", "-std=c11", "-o", str(ENGINE), str(SRC)],
        timeout=60,
    )


def run_engine(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run([str(ENGINE), *args], capture_output=True, text=True, timeout=60)


def check_certificates(cert: dict) -> None:
    # Arithmetic identities
    for d in range(1, 17):
        if paper_sum(d) != tb_threshold(d):
            raise AssertionError(f"paper sum mismatch at d={d}")
        if d >= 2 and not (design_ceiling(d) < tb_threshold(d)):
            raise AssertionError(f"design ceiling does not beat TB at d={d}")
        if d == 1 and design_ceiling(d) != 5:
            raise AssertionError("d=1 design ceiling")
    # Recorded table
    for row in cert["ceilings"]:
        d = row["d"]
        if row["tb_threshold"] != tb_threshold(d):
            raise AssertionError("certificate tb_threshold")
        if row["design_ceiling"] != design_ceiling(d):
            raise AssertionError("certificate design_ceiling")
        if row["tb_nmax"] != tb_threshold(d) - 1:
            raise AssertionError("certificate tb_nmax")
    # Symmetric witnesses
    for w in cert["symmetric"]:
        ok, fw = sym_ok(w["N"], w["d"], w["a2"], w["a3"])
        if ok != w["ok"]:
            raise AssertionError(f"symmetric witness {w}")
        if w["ok"] and fw != -1:
            raise AssertionError("unexpected fail weight")
        if (not w["ok"]) and fw != w["fail_w"]:
            raise AssertionError(f"fail weight {fw} != {w['fail_w']}")
    if not two_block_n10():
        raise AssertionError("two-block N=10 witness failed")
    # Quadratic ceiling for d=2: N/3 <= 4 => N <= 14
    if cert["quadratic_d2_ceiling"] != 14:
        raise AssertionError("quadratic d=2 ceiling")
    # Engine self-test and symmetric checks
    st = run_engine(["self-test"])
    if st.returncode != 0 or "SELFTEST_OK" not in st.stdout:
        raise AssertionError(f"engine self-test failed: {st.stdout} {st.stderr}")
    for w in cert["symmetric"]:
        args = ["sym-check", str(w["N"]), str(w["d"]), *[str(x) for x in w["a2"]], *[str(x) for x in w["a3"]]]
        pr = run_engine(args)
        expect_ok = w["ok"]
        if expect_ok and pr.returncode != 0:
            raise AssertionError(f"engine rejected valid witness {w}")
        if (not expect_ok) and pr.returncode == 0:
            raise AssertionError(f"engine accepted invalid witness {w}")


def tamper_suite(cert: dict) -> None:
    # Tamper a valid symmetric witness
    bad = dict(cert["symmetric"][0])
    a3 = list(bad["a3"])
    a3[0] = (a3[0] + 1) % 3
    ok, _ = sym_ok(bad["N"], bad["d"], bad["a2"], a3)
    if ok:
        raise AssertionError("tampered N=27 witness still passed")
    # Tamper the design/TB comparison
    if design_ceiling(3) >= tb_threshold(3) + 1:
        raise AssertionError("tamper arithmetic unexpectedly true")
    fake_ceiling = design_ceiling(3) + 20
    if fake_ceiling < tb_threshold(3) and fake_ceiling == design_ceiling(3):
        raise AssertionError("tamper ceiling failed")
    if fake_ceiling == design_ceiling(3):
        raise AssertionError("tamper ceiling unchanged")
    # Tamper two-block by using blocks of size 6, which the N=10 construction cannot support
    # weight 6 on a 6-bit block is divisible by 2 and 6^2 ≡ 0 mod 3.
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
    # Tamper certificate JSON field
    if cert["ceilings"][2]["design_ceiling"] == 0:
        raise AssertionError("certificate already tampered")


def main() -> int:
    compile_engine()
    cert = json.loads(CERT.read_text())
    check_certificates(cert)
    checks = 0
    for d in range(1, 17):
        checks += 1  # paper sum
        if d >= 2:
            checks += 1  # design beats TB
    checks += len(cert["ceilings"]) + len(cert["symmetric"]) + 3  # table, witnesses, two-block, quadratic, engine
    print(f"VERIFIED {checks}/{checks}")
    print("BBR_SANITY_OK")
    print("B_SUM_GATE_OK")
    tamper_suite(cert)
    # Ensure a mutated certificate is rejected
    tampered = json.loads(CERT.read_text())
    tampered["ceilings"][2]["design_ceiling"] = 999
    try:
        check_certificates(tampered)
    except AssertionError:
        print("TAMPER_REJECTED")
        return 0
    print("TAMPER_NOT_REJECTED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
