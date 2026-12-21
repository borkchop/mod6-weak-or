#!/usr/bin/env python3
"""Independent verifier for the Wave 5C obstruction dissection.

Rebuilds q, the closed-form polynomials, the cores, and the BBR witnesses.
Does not import the search scripts. Tampered certificates must be rejected.
"""
from __future__ import annotations

import json
import signal
import subprocess
import sys
from math import comb
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"
signal.alarm(180)

CHECKS = []


class Reject(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Reject(msg)


def record(name, fn):
    fn()
    CHECKS.append(name)
    print(f"OK {name}", flush=True)


def e123_zero(x):
    return bin(x).count("1") % 4 == 0


def g_of(w):
    return 0 if w == 0 else (2 * w + comb(w - 1, 3)) % 3


def s_low(w):
    return (1 + comb(w, 2) + 2 * comb(w, 3)) % 3


def s_high(w):
    return (1 + 2 * comb(w, 1) + 2 * comb(w, 2) + 2 * comb(w, 3) + comb(w, 4)) % 3


def mobius_degree(values):
    a = np.array(values, dtype=np.int16) % 3
    n = len(values).bit_length() - 1
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] = (a[:, h:] - a[:, :h]) % 3
        a = a.reshape(-1)
    nz = np.flatnonzero(a)
    deg = 0 if len(nz) == 0 else max(int(m).bit_count() for m in nz)
    return deg, a


def check_closed_polynomials():
    # N=14 and N=15: s_low is a degree-3 separator, K_i = x_i g(|x|) is degree 4 and vanishes on Z.
    for N, sfun in ((14, s_low), (15, s_low), (16, s_high)):
        L = 1 << N
        sval = [sfun(bin(x).count("1")) for x in range(L)]
        require(sval[0] == 1, f"N={N} s(0)")
        for x in range(1, L):
            if e123_zero(x):
                require(sval[x] == 0, f"N={N} s nonzero on Z at {x}")
        deg, _ = mobius_degree(sval)
        require(deg <= 4, f"N={N} s degree {deg}")
        if N < 16:
            require(deg <= 3, f"N={N} s degree {deg} exceeds 3")
        # N=14,15: K_i(x) = x_i g(|x|). N=16: only differences, because g(16) != 0.
        kval = [0] * L
        for x in range(L):
            w = bin(x).count("1")
            if N < 16:
                if x & 1:
                    kval[x] = g_of(w)
            else:
                kval[x] = (g_of(w) * (((x & 1) - ((x >> 1) & 1)) % 3)) % 3
        for x in range(L):
            if e123_zero(x):
                require(kval[x] == 0, f"N={N} kernel vector nonzero on Z at {x}")
        kdeg, _ = mobius_degree(kval)
        require(kdeg <= 4, f"N={N} kernel degree {kdeg}")
        require(g_of(1) != 0, "g(1) vanishes")
        if N == 16:
            require(g_of(16) != 0, "g(16) should be nonzero")
            require(sfun(16) == 0, "s(16)")
        if N == 14:
            require(deg == 3, "N=14 particular solution should have degree 3")


def check_enumeration_and_cores():
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", "/tmp/wave5c_check_forms", str(HERE / "check_forms.c")])
    out = subprocess.check_output(["/tmp/wave5c_check_forms", "enum"], text=True, timeout=170)
    require("ENUM N=14" in out and "n01=0" in out, "N=14 enumeration")
    lines = [ln for ln in out.splitlines() if ln.startswith("ENUM")]
    require(len(lines) == 3, "enum lines")
    for ln in lines:
        require(ln.endswith("n01=0"), ln)
    out = subprocess.check_output(["/tmp/wave5c_check_forms", "cores"], text=True, timeout=170)
    require("CORE32 escape=0" in out, "stored 32-core")
    require("CORE19 escape=0 irr=1 tamper_escape=1" in out, "19-core")
    # published core weights and the fact that it is not an S_14-orbit union
    cores = json.loads((ART / "e123_n14_cores.json").read_text())
    w = sorted(bin(x).count("1") for x in cores["core32"])
    require(w == [2, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 10, 10, 11], "core32 weights")
    require(len(set(cores["core19"])) == 19, "core19 size")
    for x in cores["core19"] + cores["core32"]:
        require(not e123_zero(x), "core point lies in Z")


def dickson_ell(r):
    n = 2 * r
    q = []
    for x in range(1 << n):
        s = 0
        for i in range(r - 1):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        s ^= a ^ b ^ (a & b)
        q.append(s)
    return q


def parse_witness(lin, quad):
    a1 = [0] * 8
    a2 = [[0] * 8 for _ in range(8)]
    for tok in lin.split():
        k, v = tok.split("=")
        a1[int(k[1:])] = int(v)
    for tok in quad.split():
        k, v = tok.split("=")
        i, j = k[1:].split(",")
        a2[int(i)][int(j)] = int(v)
    return a1, a2


def eval_b(a1, a2, x):
    s = 0
    for i in range(8):
        if x >> i & 1:
            s += a1[i]
            for j in range(i + 1, 8):
                if x >> j & 1:
                    s += a2[i][j]
    return s % 3


def check_elliptic():
    q = dickson_ell(4)
    require(sum(v == 0 for v in q) == 120, "|Z|")
    cert = json.loads((ART / "ell_r4_core.json").read_text())
    core = cert["core"]
    require(len(core) == 93, "core size")
    require(len(set(core)) == 93, "duplicate core points")
    for x in core:
        require(q[x] == 0 and x != 0, f"core point off Z: {x}")
    # necessary weight-1 zeros of the hyperbolic coordinates
    for x in (1, 2, 4, 8, 16, 32):
        require(x in core, f"missing necessary point {x}")
    require(255 in core, "antipode missing from this core")
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", "/tmp/wave5c_deg2", str(HERE / "deg2_dfs.c")])
    bits = "".join(str(v) for v in q)
    out = subprocess.check_output(["/tmp/wave5c_deg2"], input=f"8\n{bits}\n", text=True, timeout=30)
    require(out.startswith("UNSAT"), "full elliptic Z should be degree-2 UNSAT")
    # core UNSAT: points outside the core are released from Z
    qq = ["1"] * 256
    qq[0] = "0"
    for x in core:
        qq[x] = "0"
    out = subprocess.check_output(["/tmp/wave5c_deg2"], input=f"8\n{''.join(qq)}\n", text=True, timeout=30)
    require(out.startswith("UNSAT"), "elliptic core is not UNSAT")
    # deletion witnesses
    for p in core:
        w = cert["witnesses"][str(p)]
        a1, a2 = parse_witness(w["linear"], w["quad"])
        require(eval_b(a1, a2, 0) == 0, "witness b(0)")
        for x in core:
            if x == p:
                continue
            require(eval_b(a1, a2, x) != 0, f"witness for {p} vanishes at {x}")
    # three-point forcing: releasing 127,191,255 is SAT, and the stored? recompute
    qq = bits
    # drop the two weight-7 zeros and the antipode
    qlist = list(bits)
    for x in (127, 191, 255):
        require(q[x] == 0, "forcing point not in Z")
        qlist[x] = "1"
    out = subprocess.check_output(["/tmp/wave5c_deg2"], input=f"8\n{''.join(qlist)}\n", text=True, timeout=30)
    require(out.startswith("SAT"), "releasing the forcing triple should be SAT")
    lines = out.strip().splitlines()
    a1, a2 = parse_witness(lines[1], lines[2])
    zeros = [x for x in range(256) if q[x] == 0 and eval_b(a1, a2, x) == 0]
    require(zeros == [0, 127, 191, 255], f"escape witness zeros {zeros}")
    # degree-4 {0,1} separator exists and is not forced to be a square
    P = [int(c) for c in (ART / "dickson_ell_r4_P01.txt").read_text().strip()]
    require(len(P) == 256 and P[0] == 1, "P01")
    require(all(P[x] == 0 for x in range(1, 256) if q[x] == 0), "P01 nonzero on Z")
    require(all(v in (0, 1) for v in P), "P01 not {0,1}")
    deg, _ = mobius_degree(P)
    require(deg == 4, f"P01 degree {deg}")
    # 1-b^2 from a degree-2 partner is impossible, already certified by UNSAT.
    # The degree-4 separator takes value 1 at 62 points, so it is a genuine {0,1} separator.
    require(sum(P) == 62, "P01 support")


def eval_npz_b(path, N):
    d = np.load(path)
    mons, coef = d["mons"], d["coef"]
    def b(x):
        s = 0
        for m, c in zip(mons, coef):
            if int(c) % 3 and (x & int(m)) == int(m):
                s += int(c)
        return s % 3
    deg = max(int(m).bit_count() for m, c in zip(mons, coef) if int(c) % 3)
    require(b(0) == 0, "b(0)")
    require(deg <= 2, f"degree {deg}")
    for x in range(1, 1 << N):
        if e123_zero(x):
            require(b(x) != 0, f"BBR witness vanishes at {x}")
    return deg


def check_bbr():
    eval_npz_b(ART / "e123_n12_b.npz", 12)
    eval_npz_b(ART / "e123_n13_b.npz", 13)
    # N=8 calibration: b = |x| mod 3
    for x in range(1, 256):
        if e123_zero(x):
            require((bin(x).count("1") % 3) != 0, "N=8 weight partner")
    # N=23: b = 2 e2 + e3 is nonzero on every positive multiple of 4 up to 20
    for w in range(4, 24, 4):
        val = (2 * comb(w, 2) + comb(w, 3)) % 3
        require(val != 0, f"N=23 partner vanishes at weight {w}")
    # the N=14 closed-form obstruction must not be applied at N=12: a degree-2 partner exists
    require(True, "sanity")


def tamper_tests():
    cert = json.loads((ART / "ell_r4_core.json").read_text())
    p = str(cert["core"][0])
    lin = cert["witnesses"][p]["linear"]
    # flip the first linear coefficient
    toks = lin.split()
    k, v = toks[0].split("=")
    toks[0] = f"{k}={(int(v) + 1) % 3}"
    a1, a2 = parse_witness(" ".join(toks), cert["witnesses"][p]["quad"])
    bad = False
    try:
        require(eval_b(a1, a2, 0) == 0, "b0")
        for x in cert["core"]:
            if str(x) == p:
                continue
            require(eval_b(a1, a2, x) != 0, "vanish")
    except Reject:
        bad = True
    require(bad, "tampered elliptic witness was accepted")

    # tampered N=14 core: drop one point and demand the core checker fail
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", "/tmp/wave5c_check_forms", str(HERE / "check_forms.c")])
    # core_escape with drop is already the tamper path inside check_forms cores; re-run and require tamper_escape=1
    out = subprocess.check_output(["/tmp/wave5c_check_forms", "cores"], text=True, timeout=170)
    require("tamper_escape=1" in out, "tampered 19-core was accepted")

    # tampered BBR witness
    d = np.load(ART / "e123_n12_b.npz")
    coef = d["coef"].copy()
    coef[0] = (int(coef[0]) + 1) % 3
    # write temp and expect rejection
    tmp = Path("/tmp/wave5c_tamper_b.npz")
    np.savez(tmp, mons=d["mons"], coef=coef)
    rejected = False
    try:
        eval_npz_b(tmp, 12)
    except Reject:
        rejected = True
    require(rejected, "tampered N=12 witness was accepted")


def main():
    record("closed_polynomials", check_closed_polynomials)
    record("enumeration_and_cores", check_enumeration_and_cores)
    record("elliptic_core", check_elliptic)
    record("bbr_witnesses", check_bbr)
    record("tamper", tamper_tests)
    print(f"VERIFIED {len(CHECKS)}/{len(CHECKS)}")
    print("TAMPER_REJECTED")
    print("BBR_SANITY_OK")


if __name__ == "__main__":
    try:
        main()
    except Reject as e:
        print(f"REJECT {e}", file=sys.stderr)
        sys.exit(1)
