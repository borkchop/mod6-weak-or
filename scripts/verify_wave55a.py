#!/usr/bin/env python3
"""Independent verifier for Wave 55A labeled asymmetric Grolmusz families.

Reloads the stored witnesses and recomputes every inner product modulo 6.
Does not import the experiment modules. Also recomputes the raw joint-
agreement covering table and the factored same-support obstruction from the
binomial definitions, then rejects a one-coordinate tamper of each witness.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave55a"
SUMMARY = DATA / "summary.json"
FAMILIES = [
    DATA / "family_factored_locked01_m6_w4_A1_B2.json",
    DATA / "family_raw_locked01_m6_w4_A1_B2.json",
]


def fail(msg: str) -> None:
    raise AssertionError(msg)


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def binom_inversion(values: list[int], p: int) -> list[int]:
    coeffs = []
    for k in range(len(values)):
        acc = 0
        for i in range(k + 1):
            sign = -1 if (k - i) % 2 else 1
            acc += sign * comb(k, i) * values[i]
        coeffs.append(acc % p)
    return coeffs


def binom_eval(coeffs: list[int], t: int, p: int) -> int:
    acc = 0
    for k, c in enumerate(coeffs):
        if k <= t:
            acc += c * comb(t, k)
    return acc % p


def modulus_values(w: int, A: int, B: int) -> tuple[list[int], list[int]]:
    a = int(round(math.log2(A + 1)))
    b = 0
    p = 1
    while p - 1 < B:
        b += 1
        p *= 3
    f2 = [0 if (w - t) % (1 << a) == 0 else 1 for t in range(w + 1)]
    f3 = [0 if (w - t) % (3 ** b) == 0 else 1 for t in range(w + 1)]
    c2 = binom_inversion(f2, 2)
    c3 = binom_inversion(f3, 3)
    for t in range(w + 1):
        if binom_eval(c2, t, 2) != f2[t] or binom_eval(c3, t, 3) != f3[t]:
            fail("independent interpolant mismatch")
    return f2, f3


def crt(f2: int, f3: int) -> int:
    return (3 * f2 + 4 * f3) % 6


def check_family(path: Path) -> None:
    obj = json.loads(path.read_text())
    U = np.asarray(obj["u"], dtype=np.int32)
    V = np.asarray(obj["v"], dtype=np.int32)
    M, n = U.shape
    if V.shape != (M, n) or M != obj["M"] or n != obj["n"]:
        fail(f"{path.name}: shape mismatch")
    if np.any((U < 0) | (U > 5) | (V < 0) | (V > 5)):
        fail(f"{path.name}: coordinate outside Z/6Z")
    if len({tuple(row) for row in U.tolist()}) != M or len({tuple(row) for row in V.tolist()}) != M:
        fail(f"{path.name}: duplicate vector")
    gram = (U @ V.T) % 6
    if np.any(np.diag(gram) != 0):
        fail(f"{path.name}: diagonal nonzero")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{path.name}: off-diagonal zero")
    residues = sorted({int(x) for x in gram.flatten() if int(x) != 0})
    if not set(residues) <= {1, 3, 4}:
        fail(f"{path.name}: residues {residues} outside {{1,3,4}}")

    # Tamper: change one left coordinate in a column that meets a nonzero
    # right entry, and require the Gram check to fail.
    col = next(j for j in range(n) if int(V[0, j]) % 6 != 0)
    Ut = U.copy()
    Ut[0, col] = (int(Ut[0, col]) + 1) % 6
    gram_t = (Ut @ V.T) % 6
    off_t = gram_t.copy()
    np.fill_diagonal(off_t, 1)
    if np.all(np.diag(gram_t) == 0) and np.all(off_t != 0):
        fail(f"{path.name}: tamper was not rejected")
    print(f"{path.name} M={M} n={n} VERIFIED TAMPER_REJECTED residues={residues}")


def check_certificates() -> None:
    # Raw joint agreement works at w=4, (A,B)=(1,2), and fails at w=6.
    f2, f3 = modulus_values(4, 1, 2)
    if crt(f2[4], f3[4]) != 0:
        fail("raw diagonal")
    for t in range(4):
        if crt(f2[t], f3[t]) == 0:
            fail(f"raw collision at t6={t}")
    f2, f3 = modulus_values(6, 1, 2)
    if all(crt(f2[t], f3[t]) != 0 for t in range(6)):
        fail("expected raw collision at w=6, (A,B)=(1,2)")

    # Factored independent agreements collide on a same-support type.
    f2, f3 = modulus_values(4, 3, 2)
    collided = False
    for t2 in range(5):
        for t3 in range(5):
            if (t2, t3) != (4, 4) and crt(f2[t2], f3[t3]) == 0:
                collided = True
    if not collided:
        fail("expected factored same-support collision")

    # Strict predicates of degree w separate every independent agreement type.
    for w in (4, 6, 8, 10):
        f2 = [0 if t == w else 1 for t in range(w + 1)]
        f3 = [0 if t == w else 1 for t in range(w + 1)]
        c2 = binom_inversion(f2, 2)
        c3 = binom_inversion(f3, 3)
        deg2 = max(k for k, c in enumerate(c2) if c)
        deg3 = max(k for k, c in enumerate(c3) if c)
        if deg2 != w or deg3 != w:
            fail(f"strict degree at w={w}: {deg2}, {deg3}")
        if crt(f2[w], f3[w]) != 0:
            fail("strict diagonal")
        for t2 in range(w + 1):
            for t3 in range(w + 1):
                if (t2, t3) != (w, w) and crt(f2[t2], f3[t3]) == 0:
                    fail("strict collision")
    print("CERTIFICATES_OK")


def check_summary() -> None:
    summary = json.loads(SUMMARY.read_text())
    if not summary["factored_search"]:
        fail("missing factored search")
    if any(row["hits"] != 0 for row in summary["factored_search"]):
        fail("factored search recorded a hit")
    valid = [row for row in summary["explicit"] if not row.get("skipped") and row["check"].get("ok")]
    if not valid:
        fail("no verified explicit family")
    if any(row["beats_slice"] for row in valid):
        fail("a verified family claims to beat the slice baseline")
    if any(not row["negative_control"]["rejected"] for row in valid):
        fail("a verified family survived the negative control")
    print(f"SUMMARY_OK verified_families={len(valid)}")


def main() -> int:
    if not SUMMARY.exists():
        fail("missing summary")
    for path in FAMILIES:
        if not path.exists():
            fail(f"missing {path.name}")
        check_family(path)
    check_certificates()
    check_summary()
    print("ALL_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
