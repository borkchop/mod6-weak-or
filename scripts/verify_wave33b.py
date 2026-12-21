#!/usr/bin/env python3
"""Independent verifier for the Wave 33B covering-pair barrier checks.

Recomputes binomial evaluations from scratch. Does not call the search notes.
Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import subprocess
import sys
from itertools import product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave33b_twoblock_d6.json"
W327 = ROOT / "experiments" / "wave33b" / "w3_27.cpp"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def ev(coeffs, s, p):
    return sum(c * (comb(s, k) % p) for k, c in enumerate(coeffs)) % p


def check_alternating_seeds() -> None:
    for b in range(1, 6):
        d = 3 ** b
        coeffs = [0] + [1 if k % 2 else 2 for k in range(1, d + 1)]
        if ev(coeffs, 0, 3) != 0:
            fail(f"seed b={b} nonzero at 0")
        for s in range(1, 2 * d + 1):
            if ev(coeffs, s, 3) == 0:
                fail(f"seed b={b} zero at {s}")
        if ev(coeffs, 2 * d + 1, 3) != 0:
            fail(f"seed b={b} survives past {2 * d}")
        lam = (2 * d + 1) / (d + 1)
        if not lam < 2:
            fail(f"seed b={b} lambda {lam} is not below 2")
        print(f"SEED b={b} d={d} W={2 * d} first_zero={2 * d + 1} lam={lam:.6f}")


def w3_exhaustive(dmax: int) -> None:
    for d in range(1, dmax + 1):
        best = 0
        for tail in product(range(3), repeat=d):
            coeffs = (0,) + tail
            W = 0
            for s in range(1, 2 * d + 4):
                if ev(coeffs, s, 3) == 0:
                    break
                W = s
            if W > best:
                best = W
        if best > 2 * d:
            fail(f"W3({d})={best} exceeds 2d")
        # lambda>2 for a pure ternary seed would need W >= 2d+2
        if best >= 2 * d + 2:
            fail(f"pure degree {d} reaches lambda>2")
        print(f"W3 d={d} W={best} le_2d=1")


def mixed_table(d2max: int, d3max: int, limit: int) -> None:
    def binoms(d, p):
        rows = []
        prev = [0] * (d + 1)
        for s in range(limit):
            cur = [0] * (d + 1)
            cur[0] = 1
            for i in range(1, d + 1):
                cur[i] = ((prev[i - 1] + prev[i]) % p) if s else 0
            rows.append(cur)
            prev = cur
        return rows

    B2 = binoms(d2max, 2)
    B3 = binoms(d3max, 3)
    W3 = {}
    for d3 in range(d3max + 1):
        best = 0
        for tail in product(range(3), repeat=d3):
            coeffs = (0,) + tail
            W = limit - 1
            for s in range(1, limit):
                if sum(coeffs[k] * B3[s][k] for k in range(1, d3 + 1)) % 3 == 0:
                    W = s - 1
                    break
            best = max(best, W)
        W3[d3] = best

    best_lam = 0.0
    for d2 in range(d2max + 1):
        for d3 in range(d3max + 1):
            best = 0
            for tail in product(range(3), repeat=d3):
                c3 = (0,) + tail
                basis = [0] * (d2 + 1)
                rhs = [0] * (d2 + 1)
                have = [False] * (d2 + 1)
                W = limit - 1
                for s in range(1, limit):
                    if sum(c3[k] * B3[s][k] for k in range(1, d3 + 1)) % 3:
                        continue
                    row = 0
                    for i in range(1, d2 + 1):
                        if B2[s][i]:
                            row |= 1 << (i - 1)
                    bit = 1
                    inserted = False
                    for h in range(d2 - 1, -1, -1):
                        if (row >> h) & 1:
                            if have[h]:
                                row ^= basis[h]
                                bit ^= rhs[h]
                            else:
                                basis[h] = row
                                rhs[h] = bit
                                have[h] = True
                                inserted = True
                                break
                    if not inserted and row == 0 and bit == 1:
                        W = s - 1
                        break
                best = max(best, W)
            bound = (W3[d3] + 1) * (d2 + 1) - 1
            lam = (best + 1) / ((d2 + 1) * (d3 + 1))
            best_lam = max(best_lam, lam)
            if best > bound:
                fail(f"mixed inequality fails d2={d2} d3={d3} W={best} bound={bound}")
            if lam >= 2:
                fail(f"lambda {lam} at d2={d2} d3={d3}")
    print(f"MIXED d2<={d2max} d3<={d3max} best_lambda={best_lam:.6f}")


def check_w3_27() -> None:
    binary = Path("/tmp/wave33b_w3_27")
    subprocess.run(
        ["g++", "-O3", "-std=c++17", str(W327), "-o", str(binary)],
        check=True,
    )
    proc = subprocess.run([str(binary)], check=False, capture_output=True, text=True)
    print(proc.stdout.strip())
    if proc.returncode != 0 or "best=54" not in proc.stdout:
        fail("degree-27 ternary run is not exactly 54")


def two_block_value(coeffs, mon, a, b, p):
    total = 0
    for (i, j), c in zip(mon, coeffs):
        total += c * (comb(a, i) % p) * (comb(b, j) % p)
    return total % p


def check_twoblock() -> None:
    data = json.loads(WITNESS.read_text())
    mon = [tuple(x) for x in data["monomials"]]
    q, f = data["q"], data["F"]
    n1, n2 = data["n1"], data["n2"]
    if n1 + n2 != data["N"] or data["N"] <= data["symmetric_W"]:
        fail("two-block witness does not beat the symmetric length")
    for a in range(n1 + 1):
        for b in range(n2 + 1):
            if a == 0 and b == 0:
                continue
            if two_block_value(q, mon, a, b, 2) == 0 and two_block_value(f, mon, a, b, 3) == 0:
                fail(f"two-block common zero at {(a, b)}")
    print(f"TWOBLOCK D=6 N={data['N']} rect=({n1},{n2})")

    qt = q[:]
    qt[0] = (qt[0] + 1) % 2
    tampered = False
    for a in range(n1 + 1):
        for b in range(n2 + 1):
            if a == 0 and b == 0:
                continue
            if two_block_value(qt, mon, a, b, 2) == 0 and two_block_value(f, mon, a, b, 3) == 0:
                tampered = True
                break
        if tampered:
            break
    if not tampered:
        fail("tampered two-block witness still covers")


def tamper_seed_rejected() -> None:
    d = 27
    coeffs = [0] + [1 if k % 2 else 2 for k in range(1, d + 1)]
    coeffs[1] = (coeffs[1] + 1) % 3
    survived = all(ev(coeffs, s, 3) != 0 for s in range(1, 2 * d + 1))
    if survived and ev(coeffs, 2 * d + 1, 3) == 0:
        fail("tampered degree-27 seed still matches the alternating run")
    # The alternating certificate is the claim that this coefficient vector
    # is nonzero through 54 and zero at 55. A one-coefficient change must
    # break that certificate.
    good = [0] + [1 if k % 2 else 2 for k in range(1, d + 1)]
    good[2] = (good[2] + 1) % 3
    cert = all(ev(good, s, 3) != 0 for s in range(1, 55)) and ev(good, 55, 3) == 0
    if cert:
        fail("tampered seed certificate accepted")


def main() -> int:
    check_alternating_seeds()
    w3_exhaustive(8)
    mixed_table(4, 8, 180)
    check_w3_27()
    check_twoblock()
    tamper_seed_rejected()
    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
