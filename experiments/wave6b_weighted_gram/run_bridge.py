#!/usr/bin/env python3
"""Fourier bridge: monomial moments versus Walsh coefficients. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import json
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import elliptic, e123  # noqa: E402

T0 = time.time()


def walsh_zero_indicator(q):
    n = len(q).bit_length() - 1
    N = 1 << n
    # hat{1_Z}(beta) = sum_{q(x)=0} (-1)^{<beta,x>}
    hat = [0] * N
    for beta in range(N):
        s = 0
        for x in range(N):
            if q[x] == 0:
                s += -1 if (beta & x).bit_count() & 1 else 1
        hat[beta] = s
    return hat


def monomial_moment(q, mask, alpha=0, puncture=True):
    s = 0
    for x, v in enumerate(q):
        if v or (puncture and x == 0):
            continue
        if (x & mask) != mask:
            continue
        sign = -1 if (alpha & x).bit_count() & 1 else 1
        s += sign
    return s


def fwht_identity(q, mask):
    """x^U = 2^{-|U|} sum_{V subset U} (-1)^{|V|} chi_V, checked on the integer moment."""
    n = len(q).bit_length() - 1
    hat = walsh_zero_indicator(q)
    # punctured Walsh: subtract origin contribution, which is +1 for every character
    acc = 0
    sub = mask
    while True:
        sign = -1 if sub.bit_count() & 1 else 1
        acc += sign * (hat[sub] - 1)
        if sub == 0:
            break
        sub = (sub - 1) & mask
    # acc / 2^{|U|} should equal the punctured monomial moment
    denom = 1 << mask.bit_count()
    if acc % denom:
        return False, acc, denom
    return acc // denom == monomial_moment(q, mask), acc // denom, monomial_moment(q, mask)


def main():
    ART.mkdir(parents=True, exist_ok=True)
    checks = []
    for name, q in (("elliptic_r4", elliptic(4)), ("e123_N8", e123(8))):
        n = len(q).bit_length() - 1
        ok = 0
        total = 0
        for mask in range(1 << n):
            if mask.bit_count() > 4:
                continue
            good, lhs, rhs = fwht_identity(q, mask)
            total += 1
            ok += int(good)
            if not good:
                raise AssertionError(f"{name} mask {mask}: {lhs} != {rhs}")
        # character-weighted constant moment equals punctured Walsh
        hat = walsh_zero_indicator(q)
        for alpha in (0, 1, (1 << n) - 1, 0b10101010 & ((1 << n) - 1)):
            signed = monomial_moment(q, 0, alpha=alpha)
            if signed != hat[alpha] - 1:
                raise AssertionError(f"{name} Walsh mismatch alpha={alpha}")
        checks.append({"name": name, "monomial_walsh_ok": ok, "total": total})
        print(f"BRIDGE {name} monomial-Walsh {ok}/{total}", flush=True)

    # Integer unweighted Gram on elliptic r4, K=2: diagonal dominance is not the mechanism.
    q = elliptic(4)
    n = 8
    cols = [0]
    for d in range(1, 3):
        for m in range(1, 1 << n):
            if m.bit_count() == d:
                cols.append(m)
    M = len(cols)
    G = [[0] * M for _ in range(M)]
    for x, v in enumerate(q):
        if v or x == 0:
            continue
        for i, S in enumerate(cols):
            if (x & S) != S:
                continue
            for j, T in enumerate(cols):
                if (x & T) == T:
                    G[i][j] += 1
    dominant = 0
    for i in range(M):
        off = sum(abs(G[i][j]) for j in range(M) if j != i)
        if abs(G[i][i]) > off:
            dominant += 1
    report = {
        "checks": checks,
        "elliptic_r4_K2_integer_diag_dominant_rows": dominant,
        "M": M,
        "note": "Punctured monomial moments are Walsh combinations of 1_Z. Diagonal dominance does not hold.",
        "seconds": round(time.time() - T0, 3),
    }
    (ART / "bridge.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"BRIDGE_DONE dominant_rows={dominant}/{M} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
