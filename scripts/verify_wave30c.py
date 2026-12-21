#!/usr/bin/env python3
"""Independent verifier for the Wave 30C dimension-6 matching-vector family.

Reloads the stored vectors, recomputes every inner product modulo 6, and
rejects one-coordinate tampers. Does not call the search programs.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave30c_witness.json"
PREVIOUS = 116


def fail(msg: str) -> None:
    raise AssertionError(msg)


def check_family(u, v, name: str) -> tuple[int, int]:
    if len(u) != len(v) or not u:
        fail(f"{name}: empty or mismatched family")
    m = len(u[0])
    M = len(u)
    for i, (uu, vv) in enumerate(zip(u, v)):
        if len(uu) != m or len(vv) != m:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in uu) or any(x < 0 or x > 5 for x in vv):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
    if len({tuple(row) for row in u}) != M or len({tuple(row) for row in v}) != M:
        fail(f"{name}: duplicate left or right vector")
    pairs = 0
    for i in range(M):
        diag = sum(u[i][k] * v[i][k] for k in range(m)) % 6
        pairs += 1
        if diag != 0:
            fail(f"{name}: diagonal nonzero at {i}: {diag}")
        for j in range(M):
            if i == j:
                continue
            ip = sum(u[i][k] * v[j][k] for k in range(m)) % 6
            pairs += 1
            if ip == 0:
                fail(f"{name}: off-diagonal zero at ({i},{j})")
    if pairs != M * M:
        fail(f"{name}: pair count {pairs} != {M * M}")
    return m, M


def tamper_rejected(u, v, name: str) -> bool:
    ut = [row[:] for row in u]
    vt = [row[:] for row in v]
    ut[0][0] = (ut[0][0] + 1) % 6
    try:
        check_family(ut, vt, name + "/tamper-u")
    except AssertionError:
        pass
    else:
        return False
    vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(u, vt, name + "/tamper-v")
    except AssertionError:
        return True
    return False


def main() -> int:
    data = json.loads(WITNESS.read_text())
    m, M = check_family(data["u"], data["v"], "wave30c-m6")
    if m != data["m"] or M != data["M"]:
        fail("claimed size mismatch")
    if m != 6 or M <= PREVIOUS:
        fail(f"does not beat previous record {PREVIOUS}")
    if not tamper_rejected(data["u"], data["v"], "wave30c-m6"):
        fail("tamper accepted")
    print(f"OK wave30c-m6 m={m} M={M} pairs={M * M}")
    print("VERIFIED")
    print("TAMPER_REJECTED")
    print("CAPTURES 1")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
