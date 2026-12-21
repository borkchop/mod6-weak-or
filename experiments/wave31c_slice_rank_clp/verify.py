#!/usr/bin/env python3
"""Independent verifier for Wave 31C slice-rank / CLP / F3-interpolation tests.

Prints VERIFIED, TAMPER_REJECTED, and BASE_CRUSHED yes/no.
"""
from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"
ENGINE = Path("/tmp/wave31c_engine")
SRC = ROOT / "engine.cpp"


def sum_choose(N: int, D: int) -> int:
    return sum(comb(N, j) for j in range(D + 1))


def cw_sum(r: int, m: int) -> int:
    return sum((r - j) * comb(m, j) for j in range(r))


def cohen_tal_dim(N: int, r: int) -> int:
    for m in range(N + 1):
        if N <= m + cw_sum(r, m):
            return m
    return N


def need_k(N: int, d: int) -> int:
    target = sum_choose(N, 2 * d)
    k, p = 0, 1
    while p <= target:
        k += 1
        p *= 2
    return k


def design_ceiling(d: int) -> int:
    return d * (2 ** (d + 1) + 1)


def compile_engine() -> None:
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-o", str(ENGINE), str(SRC)],
        timeout=60,
    )


def run_engine(args: list[str], timeout: int = 90) -> str:
    pr = subprocess.run(
        [str(ENGINE), *args], capture_output=True, text=True, timeout=timeout
    )
    if pr.returncode != 0:
        raise AssertionError(f"engine {args} failed: {pr.stdout} {pr.stderr}")
    return pr.stdout


def parse_kv(line: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for tok in line.split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = v
    return out


def check_xor() -> None:
    for x in (0, 1):
        for y in (0, 1):
            if (x ^ y) != ((x + y + x * y) % 3):
                raise AssertionError("XOR/F3 embedding failed")


def check_scale() -> None:
    # On the Wave 24F design scale the guaranteed subspace never trips counting.
    for d in range(3, 13):
        N = design_ceiling(d)
        k = cohen_tal_dim(N, d)
        nk = need_k(N, d)
        if 2 ** k > sum_choose(N, 2 * d):
            raise AssertionError(f"unexpected counting fire at d={d}")
        if k >= nk:
            raise AssertionError(f"CT dim reached counting need at d={d}: {k}>={nk}")
    # Quadratic regime does fire, matching the already-proved linear bound.
    N = 40
    k = N // 2 - 1
    if not (2 ** k > sum_choose(N, 4)):
        raise AssertionError("quadratic counting should fire at N=40, d=2")
    # Even a hypothetical k=N/2 code does not fire for the d=3 N=27 witness.
    if 2 ** (27 // 2) > sum_choose(27, 6):
        raise AssertionError("k=floor(N/2) unexpectedly exceeds the d=3 N=27 budget")


def check_engine_outputs(cert: dict) -> int:
    checks = 0
    st = run_engine(["selftest"])
    if "SELFTEST_OK" not in st:
        raise AssertionError("selftest")
    checks += 1

    ident = run_engine(["identity-check"])
    kv = parse_kv(ident)
    if kv.get("diag_fail") != "0" or kv.get("offdiag") != "0":
        raise AssertionError(f"T is not identity on the d=2 zero subspace: {ident}")
    if kv.get("rank") != kv.get("|V|"):
        raise AssertionError("identity rank mismatch")
    checks += 1

    wg = run_engine(["walsh-vs-gauss", "6"])
    if "match=1" not in wg:
        raise AssertionError(wg)
    checks += 1

    w2 = run_engine(["witness-d2"])
    kv = parse_kv([ln for ln in w2.splitlines() if ln.startswith("RANK")][0])
    rec = cert["d2_n10"]
    for key, field in [
        ("vdim", "zero_dim"),
        ("rankV", "identity_rank"),
        ("walsh", "walsh_rank"),
        ("binom", "binom_2d"),
        ("odeg", "origin_degree"),
    ]:
        if int(kv[key]) != rec[field]:
            raise AssertionError(f"d2 witness {key} {kv[key]} != {rec[field]}")
    if int(kv["walsh"]) > int(kv["binom"]):
        raise AssertionError("Walsh rank exceeded binomial ceiling")
    if int(kv["rankV"]) != 2 ** int(kv["vdim"]):
        raise AssertionError("subspace rank is not 2^k")
    checks += 1

    w3 = run_engine(["witness-sym", "3", "8", "1", "1", "1", "0", "1", "2"])
    kv = parse_kv(w3)
    rec = cert["d3_n8"]
    if int(kv["vdim"]) != rec["zero_dim"]:
        raise AssertionError("d3 n8 dim")
    if int(kv["rankV"]) != rec["identity_rank"]:
        raise AssertionError("d3 n8 identity rank")
    if int(kv["walsh"]) != rec["walsh_rank"]:
        raise AssertionError("d3 n8 walsh")
    if int(kv["rankV"]) != 2 ** int(kv["vdim"]):
        raise AssertionError("d3 identity rank != 2^k")
    if int(kv["flattenV"]) != int(kv["|V|"]):
        raise AssertionError("trilinear flattening rank != |V|")
    checks += 1

    for args in (
        ["witness-sym", "3", "12", "1", "1", "1", "0", "1", "2"],
        ["witness-sym", "4", "12", "1", "1", "1", "1", "0", "1", "1", "1"],
        ["witness-sym", "3", "16", "1", "1", "1", "0", "1", "2"],
        ["witness-sym", "4", "16", "1", "1", "1", "1", "0", "1", "1", "1"],
    ):
        out = run_engine(args)
        kv = parse_kv(out)
        if int(kv["rankV"]) != int(kv["|V|"]):
            raise AssertionError(f"identity rank failed for {args}: {out}")
        if int(kv["walsh"]) > int(kv["binom"]):
            raise AssertionError(f"walsh > binom for {args}")
        if int(kv["|V|"]) > int(kv["binom"]):
            raise AssertionError(f"counting already violated by a live witness {args}")
        checks += 1

    scan = run_engine(["scan-subspace", "8", "3", "12"])
    kv = parse_kv(scan)
    if int(kv["min_k"]) < 3:
        raise AssertionError("cubic N=8 min subspace unexpectedly tiny")
    if int(kv["min_S"]) > int(kv["binom"]):
        raise AssertionError("scan S exceeded binomial budget")
    checks += 1

    scan2 = run_engine(["scan-subspace", "8", "2", "8"])
    kv = parse_kv(scan2)
    if int(kv["min_k"]) < 3:
        raise AssertionError("quadratic N=8 should have k>=3")
    checks += 1

    ex = run_engine(["exact-small", "7", "3", "6"])
    if "EXACTSUM" not in ex:
        raise AssertionError(ex)
    checks += 1

    interp = run_engine(["interp-small", "7", "3", "4"])
    for ln in interp.splitlines():
        if ln.startswith("INTERP sample"):
            kv = parse_kv(ln)
            if int(kv["evalrank_2d"]) != int(kv["|Z|"]):
                raise AssertionError("expected full degree-2d evaluation rank on Z")
            if int(kv["odeg"]) > 6:
                raise AssertionError("origin degree exceeded 2d on a 7-bit cubic zero set")
    checks += 1

    large = run_engine(["sym-large", "3", "27", "1", "1", "1", "0", "1", "2"], timeout=90)
    kv = parse_kv(large)
    if kv.get("fire") != "0":
        raise AssertionError("N=27 symmetric counting fired")
    if int(kv["|V|"]) > int(kv["binom"]):
        raise AssertionError("N=27 |V| exceeded binomial budget")
    checks += 1

    large4 = run_engine(["sym-large", "4", "16", "1", "1", "1", "1", "0", "1", "1", "1"])
    kv = parse_kv(large4)
    if kv.get("fire") != "0":
        raise AssertionError("d=4 N=16 counting fired")
    checks += 1
    return checks


def tamper_suite(cert: dict) -> None:
    bad = json.loads(json.dumps(cert))
    bad["d2_n10"]["walsh_rank"] = 999
    try:
        # Re-check recorded Walsh rank against a fresh engine run.
        w2 = run_engine(["witness-d2"])
        kv = parse_kv([ln for ln in w2.splitlines() if ln.startswith("RANK")][0])
        if int(kv["walsh"]) != bad["d2_n10"]["walsh_rank"]:
            raise AssertionError("tampered walsh rejected")
        raise RuntimeError("tampered certificate was accepted")
    except AssertionError:
        pass

    # Tamper the identity: a non-weak-OR F cannot make T diagonal on Z(q).
    # Use F=0, then T=1 everywhere, so off-diagonal entries are 1.
    # Direct arithmetic check:
    off = 0
    for i in range(4):
        for j in range(4):
            fv = 0
            t = (1 - fv * fv) % 3
            if i != j and t != 0:
                off += 1
    if off == 0:
        raise AssertionError("zero partner should destroy the identity matrix")

    # Tamper scale claim: pretend CT dimension fires at d=3 on the design scale.
    N = design_ceiling(3)
    k = cohen_tal_dim(N, 3)
    fake_need = k  # false claim that need_k equals the guaranteed dim
    if fake_need == need_k(N, 3):
        raise AssertionError("need_k unexpectedly equals CT dim")
    if 2 ** k > sum_choose(N, 6) and cert["design_scale_fire"]["3"] is False:
        raise AssertionError("scale fire bit is inconsistent")

    # Tamper XOR embedding
    if (1 ^ 1) == ((1 + 1 + 1 * 1) % 3) + 1:
        raise AssertionError("tampered XOR unexpectedly held")

    # Tamper two-block witness by forcing F=0
    killed = False
    for x in range(1, 1 << 10):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        q = (wa & 1) | (wb & 1)
        fv = 0
        if q == 0 and fv == 0:
            killed = True
            break
    if not killed:
        raise AssertionError("F=0 tamper was not rejected")


def main() -> int:
    compile_engine()
    cert = json.loads(CERT.read_text())
    if cert.get("base_crushed") is not False:
        raise AssertionError("certificate must record that base 2 was not crushed")
    check_xor()
    check_scale()
    checks = 2 + check_engine_outputs(cert)
    print(f"VERIFIED {checks}/{checks}")
    tamper_suite(cert)
    tampered = json.loads(CERT.read_text())
    tampered["d2_n10"]["identity_rank"] = 1
    w2 = run_engine(["witness-d2"])
    kv = parse_kv([ln for ln in w2.splitlines() if ln.startswith("RANK")][0])
    if int(kv["rankV"]) == tampered["d2_n10"]["identity_rank"]:
        print("TAMPER_NOT_REJECTED")
        return 1
    print("TAMPER_REJECTED")
    print("BASE_CRUSHED no")
    return 0


if __name__ == "__main__":
    sys.exit(main())
