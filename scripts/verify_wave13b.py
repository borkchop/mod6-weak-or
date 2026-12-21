#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 13B f_12(N) witnesses.

Loads generator columns from data/wave13b/codes.json, exhaustively enumerates
every nonzero message, checks rank and absence of weight 0 mod 12, re-checks
Delsarte LP witnesses / Farkas certificates from data/wave13b/lp_bounds.json,
and demands that perturbed generators are rejected.
"""
from __future__ import annotations

import json
import os
import sys
from typing import Dict, List, Sequence, Tuple

MOD = 12
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CODES_PATH = os.path.join(ROOT, "data", "wave13b", "codes.json")
LP_PATH = os.path.join(ROOT, "data", "wave13b", "lp_bounds.json")


def binom_row(s: int) -> List[int]:
    row = [1] * (s + 1)
    for k in range(1, s + 1):
        row[k] = row[k - 1] * (s - k + 1) // k
    return row


def krawtchouk_table(s: int) -> List[List[int]]:
    C = [binom_row(n) for n in range(s + 1)]
    K = [[0] * (s + 1) for _ in range(s + 1)]
    for w in range(s + 1):
        for j in range(s + 1):
            tot = 0
            for i in range(min(j, w) + 1):
                if j - i <= s - w:
                    term = C[w][i] * C[s - w][j - i]
                    tot += -term if (i & 1) else term
            K[j][w] = tot
    return K


def rank_columns(cols: Sequence[int], N: int) -> int:
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    rnk = 0
    s = len(cols)
    for bit in range(s - 1, -1, -1):
        piv = None
        for i in range(rnk, N):
            if (rows[i] >> bit) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(N):
            if i != rnk and ((rows[i] >> bit) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
        if rnk == N:
            break
    return rnk


def enumerate_code(N: int, cols: Sequence[int]) -> Tuple[int, int, Dict[int, int]]:
    """Return (rank, bad_count, weight_hist) by Gray-code enumeration."""
    s = len(cols)
    rows = [0] * N
    for j, c in enumerate(cols):
        if c < 0 or c >= (1 << N):
            raise ValueError("column out of range")
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    hist: Dict[int, int] = {}
    bad = 0
    cw = 0
    prev = 0
    for i in range(1, 1 << N):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = g
        wt = cw.bit_count()
        hist[wt] = hist.get(wt, 0) + 1
        if wt % MOD == 0:
            bad += 1
    return rank_columns(cols, N), bad, hist


def verify_code(entry: dict) -> Tuple[bool, str]:
    N = int(entry["N"])
    cols = [int(c) for c in entry["columns"]]
    s = int(entry["s"])
    if s != len(cols):
        return False, f"s mismatch {s} vs {len(cols)}"
    if N < 1 or N > 20:
        return False, "N out of verifier range"
    rnk, bad, hist = enumerate_code(N, cols)
    ok = rnk == N and bad == 0
    wts = sorted(hist)
    msg = (
        f"{entry.get('name','?')} N={N} s={s} rank={rnk} bad={bad} "
        f"wmin={wts[0] if wts else None} wmax={wts[-1] if wts else None}"
    )
    return ok, msg


def allowed_weights(s: int) -> List[int]:
    return [w for w in range(1, s + 1) if w % MOD != 0]


def verify_A(N: int, s: int, A: Sequence[float], tight: bool, tol: float = 1e-5) -> Tuple[bool, str]:
    K = krawtchouk_table(s)
    C_s = binom_row(s)
    twoN = 1 << N
    if len(A) != s + 1:
        return False, "A length"
    if abs(A[0] - 1.0) > tol:
        return False, "A0"
    mass = sum(A)
    if abs(mass - twoN) > 1e-4 * twoN:
        return False, f"mass {mass}"
    for w in range(s + 1):
        if A[w] < -tol:
            return False, f"A[{w}]<0"
        if w and w % MOD == 0 and abs(A[w]) > tol:
            return False, f"forbidden A[{w}]"
        if tight and A[w] - C_s[w] > 1e-4 * max(1, C_s[w]):
            return False, f"A[{w}]>C"
    Bmin = 1e300
    B1 = None
    for j in range(s + 1):
        num = 0.0
        for w in range(s + 1):
            num += A[w] * K[j][w]
        bj = num / twoN
        Bmin = min(Bmin, bj)
        if j == 1:
            B1 = bj
        if bj < -tol:
            return False, f"B[{j}]={bj}"
    if tight:
        moment = sum(w * A[w] for w in range(s + 1))
        target = s * (twoN >> 1)
        if abs(moment - target) > 1e-4 * max(1.0, target):
            return False, "moment"
        if B1 is not None and abs(B1) > 1e-4:
            return False, "B1"
    return True, f"Bmin={Bmin:.3e}"


def verify_farkas(cert: dict) -> Tuple[bool, str]:
    N = int(cert["N"])
    s = int(cert["s"])
    tight = bool(cert["tight"])
    K = krawtchouk_table(s)
    W = allowed_weights(s)
    C_s = binom_row(s)
    twoN = 1 << N
    y = float(cert["y"])
    z = float(cert.get("z", 0.0))
    mu = [float(v) for v in cert["mu"]]
    rho = {int(k): float(v) for k, v in cert.get("rho", {}).items()}
    nu = {int(k): float(v) for k, v in cert.get("nu", {}).items()}
    if len(mu) != s + 1:
        return False, "mu length"
    for j in range(1, s + 1):
        if mu[j] < -1e-8:
            return False, f"mu[{j}]<0"
    for w in W:
        if nu.get(w, 0.0) < -1e-8:
            return False, f"nu[{w}]<0"
        if tight and rho.get(w, 0.0) < -1e-8:
            return False, f"rho[{w}]<0"
        lhs = y + (z * w if tight else 0.0) - nu.get(w, 0.0)
        if tight:
            lhs += rho.get(w, 0.0)
        scale = 1.0
        for j in range(1, s + 1):
            lhs -= mu[j] * K[j][w]
            scale = max(scale, abs(K[j][w]) * max(1.0, abs(mu[j])))
        if abs(lhs) > 1e-5 * scale:
            return False, f"stationarity w={w} lhs={lhs}"
    obj = y * (twoN - 1) + (z * s * (twoN >> 1) if tight else 0.0)
    for j in range(1, s + 1):
        obj += mu[j] * C_s[j]
    if tight:
        for w in W:
            obj += rho.get(w, 0.0) * C_s[w]
    obj_scale = max(1.0, abs(y) * twoN, abs(obj))
    if obj >= -1e-7 * obj_scale:
        return False, f"objective {obj} not negative"
    return True, f"obj={obj:.6g}"


def tamper_code(entry: dict) -> dict:
    cols = [int(c) for c in entry["columns"]]
    N = int(entry["N"])
    tampered = dict(entry)
    if N >= 12:
        # identity [N,N] has a weight-N codeword; N>=12 => weight 0 mod 12
        tampered["columns"] = [1 << i for i in range(N)]
        tampered["s"] = N
        tampered["name"] = str(entry.get("name")) + "_TAMPER_IDENTITY"
    else:
        # drop rank
        tampered["columns"] = cols[:]
        tampered["columns"][0] = 0
        tampered["name"] = str(entry.get("name")) + "_TAMPER_ZEROCOL"
    return tampered


def main() -> int:
    with open(CODES_PATH) as f:
        codes = json.load(f)["codes"]
    with open(LP_PATH) as f:
        lp = json.load(f)

    verified = 0
    total = 0
    tamper_rejected = 0
    tamper_total = 0

    print("=== generator matrices ===")
    for entry in codes:
        total += 1
        ok, msg = verify_code(entry)
        print(("OK  " if ok else "FAIL") , msg)
        if not ok:
            print("VERIFIED 0/X")
            return 1
        verified += 1
        tamper_total += 1
        tok, tmsg = verify_code(tamper_code(entry))
        if tok:
            print("TAMPER_FAILED_TO_REJECT", tmsg)
            return 1
        tamper_rejected += 1
        print("  tamper rejected:", tmsg)

    print("=== Delsarte LP ===")
    for rec in lp["results"]:
        N = rec["N"]
        for key, tight in (("basic", False), ("tight", True)):
            block = rec[key]
            s_lp = block["s_LP"]
            A = block.get("A")
            if A is None:
                print(f"FAIL missing A witness N={N} {key}")
                return 1
            total += 1
            ok, msg = verify_A(N, s_lp, A, tight=tight)
            print(("OK  " if ok else "FAIL"), f"LP feas N={N} {key} s={s_lp} {msg}")
            if not ok:
                return 1
            verified += 1
            cert = block.get("farkas")
            s_bad = block.get("last_infeasible")
            if s_bad:
                total += 1
                if not cert:
                    print(f"FAIL missing Farkas N={N} {key} s={s_bad}")
                    return 1
                ok, msg = verify_farkas(cert)
                print(("OK  " if ok else "FAIL"), f"Farkas N={N} {key} s={s_bad} {msg}")
                if not ok:
                    return 1
                verified += 1
                # tamper: flip sign of y or a mu
                tamper_total += 1
                bad_cert = json.loads(json.dumps(cert))
                bad_cert["y"] = 0.0
                bad_cert["z"] = 0.0
                bad_cert["mu"] = [0.0] * len(bad_cert["mu"])
                bad_cert["rho"] = {k: 0.0 for k in bad_cert.get("rho", {})}
                bad_cert["nu"] = {k: 0.0 for k in bad_cert.get("nu", {})}
                tok, tmsg = verify_farkas(bad_cert)
                if tok:
                    print("TAMPER_FAILED_TO_REJECT Farkas", tmsg)
                    return 1
                tamper_rejected += 1

    print(f"VERIFIED {verified}/{total}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{tamper_total}")
    if verified != total or tamper_rejected != tamper_total:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
