#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 21C CRT captures."""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave21c_witnesses.json"
CHECK_SRC = ROOT / "scripts" / "wave21c_check.c"
CHECK_BIN = Path("/tmp/wave21c_check")

# Wave 15B / Grolmusz comparison baselines.
WAVE15B_L = {
    8: 147,
    9: 238,
    10: 378,
    11: 570,
    12: 825,
    13: 1155,
    14: 1573,
    15: 2184,
    16: 3213,
}
GROLMUSZ_CLASSIC_L = {
    8: 7,
    9: 8,
    10: 9,
    11: 10,
    12: 11,
    13: 12,
    14: 13,
    15: 14,
    16: 15,
}
PREV_WEAKOR_N = {3: 15, 4: 36, 7: 77}


def rank_mod(mat: np.ndarray, p: int) -> int:
    a = np.array(mat, dtype=np.int64) % p
    if a.size == 0:
        return 0
    rows, cols = a.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if a[i, c] % p != 0:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            a[[r, pivot]] = a[[pivot, r]]
        inv = pow(int(a[r, c]), -1, p)
        a[r] = (a[r] * inv) % p
        for i in range(rows):
            if i == r:
                continue
            factor = int(a[i, c]) % p
            if factor:
                a[i] = (a[i] - factor * a[r]) % p
        r += 1
        if r == rows:
            break
    return r


def check_family(U, V, name: str) -> dict:
    if len(U) != len(V) or not U:
        raise AssertionError(f"{name}: empty or mismatched family")
    m = len(U[0])
    L = len(U)
    for i, (u, v) in enumerate(zip(U, V)):
        if len(u) != m or len(v) != m:
            raise AssertionError(f"{name}: ragged vector at {i}")
        if any((x < 0 or x > 5) for x in u) or any((x < 0 or x > 5) for x in v):
            raise AssertionError(f"{name}: coordinate outside Z/6Z at {i}")
    Um = np.array(U, dtype=np.int64)
    Vm = np.array(V, dtype=np.int64)
    gram = (Um @ Vm.T) % 6
    diag = np.diag(gram)
    if np.any(diag != 0):
        bad = int(np.where(diag != 0)[0][0])
        raise AssertionError(f"{name}: diagonal <u,v> != 0 at {bad}: {int(diag[bad])}")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        idx = np.argwhere(off == 0)[0]
        raise AssertionError(
            f"{name}: off-diagonal zero at ({int(idx[0])},{int(idx[1])})"
        )
    residues = sorted(set(int(x) for x in gram.reshape(-1) if x != 0))
    return {
        "name": name,
        "m": m,
        "L": L,
        "residues": residues,
        "rank_U_F2": rank_mod(Um, 2),
        "rank_V_F2": rank_mod(Vm, 2),
        "rank_U_F3": rank_mod(Um, 3),
        "rank_V_F3": rank_mod(Vm, 3),
    }


def tamper_mv(U, V, name: str) -> bool:
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    Ut[0][0] = (Ut[0][0] + 1) % 6
    try:
        check_family(Ut, Vt, name + "/tamper-U")
    except AssertionError:
        return True
    Vt[0][0] = (Vt[0][0] + 1) % 6
    try:
        check_family(U, Vt, name + "/tamper-V")
    except AssertionError:
        return True
    return False


def binom_eval(coeffs, w, p):
    s = 0
    for k, ck in enumerate(coeffs, start=1):
        if k <= w:
            s += int(ck) * math.comb(w, k)
    return s % p


def crt6(a2, a3):
    for t in range(6):
        if t % 2 == a2 % 2 and t % 3 == a3 % 3:
            return t
    raise AssertionError("CRT failure")


def compile_checker() -> None:
    subprocess.check_call(
        ["gcc", "-O3", "-o", str(CHECK_BIN), str(CHECK_SRC)],
    )


def coeff_string(coeffs) -> str:
    return "".join(str(int(c)) for c in coeffs)


def check_weak_or(spec: dict) -> dict:
    N = int(spec["N"])
    d2 = int(spec["d2"])
    d3 = int(spec["d3"])
    c2 = list(spec["c2"])
    c3 = list(spec["c3"])
    if len(c2) != d2 or len(c3) != d3:
        raise AssertionError(f"{spec['name']}: coefficient length mismatch")
    F = []
    zeros = []
    for w in range(N + 1):
        f = crt6(binom_eval(c2, w, 2), binom_eval(c3, w, 3))
        F.append(f)
        if f == 0:
            zeros.append(w)
    if zeros != [0]:
        raise AssertionError(f"{spec['name']}: weight zeros {zeros}")
    if "F_by_weight" in spec and list(spec["F_by_weight"]) != F:
        raise AssertionError(f"{spec['name']}: stored F_by_weight mismatch")

    args = [
        str(CHECK_BIN),
        str(N),
        str(d2),
        coeff_string(c2),
        str(d3),
        coeff_string(c3),
    ]
    proc = subprocess.run(args, capture_output=True, text=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"{spec['name']}: cube check failed: {proc.stdout} {proc.stderr}"
        )

    # Slice checks on n=12..min(24,N): even weight, mid weight, block-balanced.
    slice_ok = []
    for n in range(12, min(24, N) + 1):
        # Symmetric restriction to n bits is the same weight polynomial.
        even_fail = False
        mid_fail = False
        bb_fail = False
        # Weight-class checks suffice for symmetric F, but we also enumerate
        # the n-cube fully for n<=24 as required.
        total = 1 << n
        # Vectorized full-cube evaluation.
        xs = np.arange(total, dtype=np.uint32)
        lut = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)
        packed = xs.view(np.uint8).reshape(-1, 4)
        w = lut[packed].sum(axis=1).astype(np.int16)
        Ftab = np.array(
            [crt6(binom_eval(c2, ww, 2), binom_eval(c3, ww, 3)) for ww in range(n + 1)],
            dtype=np.int16,
        )
        vals = Ftab[w]
        if vals[0] != 0 or np.any(vals[1:] == 0):
            raise AssertionError(f"{spec['name']}: full cube fail at n={n}")
        even = (w % 2) == 0
        if vals[0] != 0 or np.any(vals[even][1:] == 0):
            even_fail = True
        mid = (w == 0) | (w == (n // 2))
        if np.any(vals[mid][1:] == 0) or vals[0] != 0:
            mid_fail = True
        if n % 2 == 0:
            h = n // 2
            mask = (1 << h) - 1
            left_x = xs & mask
            right_x = xs >> h
            left = lut[left_x.view(np.uint8).reshape(-1, 4)].sum(axis=1).astype(np.int16)
            right = lut[right_x.view(np.uint8).reshape(-1, 4)].sum(axis=1).astype(np.int16)
            bb = left == right
            if vals[0] != 0 or np.any(vals[bb][1:] == 0):
                bb_fail = True
        if even_fail or mid_fail or bb_fail:
            raise AssertionError(
                f"{spec['name']}: slice fail n={n} even={even_fail} mid={mid_fail} bb={bb_fail}"
            )
        slice_ok.append(n)

    return {
        "name": spec["name"],
        "N": N,
        "degree": max(d2, d3),
        "cube": proc.stdout.strip(),
        "slices": slice_ok,
        "F_by_weight": F,
    }


def tamper_weak_or(spec: dict) -> bool:
    tampered = dict(spec)
    c2 = list(spec["c2"])
    c2[0] = c2[0] ^ 1
    tampered["c2"] = c2
    tampered.pop("F_by_weight", None)
    try:
        # Weight check is enough to reject a broken symmetric witness.
        N = int(tampered["N"])
        zeros = []
        for w in range(N + 1):
            f = crt6(binom_eval(tampered["c2"], w, 2), binom_eval(tampered["c3"], w, 3))
            if f == 0:
                zeros.append(w)
        if zeros != [0]:
            return True
    except AssertionError:
        return True
    c3 = list(spec["c3"])
    c3[0] = (c3[0] + 1) % 3
    zeros = []
    N = int(spec["N"])
    for w in range(N + 1):
        f = crt6(binom_eval(spec["c2"], w, 2), binom_eval(c3, w, 3))
        if f == 0:
            zeros.append(w)
    return zeros != [0]


def main() -> int:
    compile_checker()
    data = json.loads(WITNESS.read_text())
    families = data["mv_families"]
    weaks = data["weak_or"]

    verified_mv = 0
    tamper_mv_ok = 0
    best_L = {}
    for fam in families:
        info = check_family(fam["U"], fam["V"], fam["name"])
        if info["L"] != fam["L"] or info["m"] != fam["m"]:
            raise AssertionError(f"{fam['name']}: stored L/m mismatch")
        if not tamper_mv(fam["U"], fam["V"], fam["name"]):
            raise AssertionError(f"{fam['name']}: tamper was not rejected")
        verified_mv += 1
        tamper_mv_ok += 1
        prev = best_L.get(info["m"])
        if prev is None or info["L"] > prev:
            best_L[info["m"]] = info["L"]
        w15 = WAVE15B_L.get(info["m"])
        gL = GROLMUSZ_CLASSIC_L.get(info["m"])
        print(
            f"OK {info['name']} m={info['m']} L={info['L']} "
            f"wave15b={w15} grolmusz={gL} residues={info['residues']} "
            f"rankU_F2={info['rank_U_F2']} rankV_F2={info['rank_V_F2']} "
            f"rankU_F3={info['rank_U_F3']} rankV_F3={info['rank_V_F3']}",
            flush=True,
        )

    print("MV_BEST " + " ".join(f"m{m}={best_L[m]}" for m in sorted(best_L)), flush=True)
    for m, L in sorted(best_L.items()):
        if m in WAVE15B_L and L < WAVE15B_L[m]:
            raise AssertionError(f"best L at m={m} regressed vs Wave 15B")
        if m in GROLMUSZ_CLASSIC_L and L <= GROLMUSZ_CLASSIC_L[m]:
            raise AssertionError(f"best L at m={m} does not beat Grolmusz")

    verified_w = 0
    tamper_w = 0
    for spec in weaks:
        info = check_weak_or(spec)
        if not tamper_weak_or(spec):
            raise AssertionError(f"{spec['name']}: weak-OR tamper was not rejected")
        verified_w += 1
        tamper_w += 1
        prev = PREV_WEAKOR_N.get(info["degree"])
        print(
            f"OK {info['name']} degree={info['degree']} N={info['N']} "
            f"prev_best_N={prev} cube={info['cube']} slices={info['slices']}",
            flush=True,
        )

    total = verified_mv + verified_w
    print(f"VERIFIED {total}/{len(families) + len(weaks)}", flush=True)
    print(
        f"TAMPER_REJECTED {tamper_mv_ok + tamper_w}/{len(families) + len(weaks)}",
        flush=True,
    )
    print(f"MV_VERIFIED {verified_mv}/{len(families)}", flush=True)
    print(f"WEAKOR_VERIFIED {verified_w}/{len(weaks)}", flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AssertionError as exc:
        print(f"VERIFY_FAIL {exc}", flush=True)
        raise SystemExit(1)
