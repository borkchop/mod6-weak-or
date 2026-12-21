#!/usr/bin/env python3
"""Independent exhaustive verifier for Wave 24D Z/6Z matching-vector records.

Reloads every stored family, recomputes all M^2 inner products from the raw
vectors, reconstructs orbit families from their patterns, and rejects a
one-coordinate tamper of each witness.
"""

from __future__ import annotations

import json
import sys
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave24d_witnesses.json"

PREVIOUS = {
    6: 87,
    8: 238,
    9: 378,
    10: 570,
    11: 825,
    12: 1155,
    13: 1573,
    14: 2093,
    15: 2730,
    16: 4368,
}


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
    for i in range(M):
        diag = sum(u[i][k] * v[i][k] for k in range(m)) % 6
        if diag != 0:
            fail(f"{name}: diagonal nonzero at {i}: {diag}")
        for j in range(M):
            if i == j:
                continue
            ip = sum(u[i][k] * v[j][k] for k in range(m)) % 6
            if ip == 0:
                fail(f"{name}: off-diagonal zero at ({i},{j})")
    return m, M


def orbit_vectors(m, patterns):
    u, v = [], []
    seen = set()
    for a, b, *marks in patterns:
        for order in sorted(set(permutations(tuple(mark) for mark in marks))):
            for positions in combinations(range(m), len(marks)):
                x = [a] * m
                y = [b] * m
                for i, (s, t) in zip(positions, order):
                    x[i] = (a + s) % 6
                    y[i] = (b + t) % 6
                key = (tuple(x), tuple(y))
                if key in seen:
                    fail("duplicate orbit vector")
                seen.add(key)
                u.append(x)
                v.append(y)
    return u, v


def tamper_rejected(u, v, name: str) -> bool:
    ut = [row[:] for row in u]
    vt = [row[:] for row in v]
    ut[0][0] = (ut[0][0] + 1) % 6
    try:
        check_family(ut, vt, name + "/tamper-u")
    except AssertionError:
        return True
    vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(u, vt, name + "/tamper-v")
    except AssertionError:
        return True
    return False


def main() -> int:
    data = json.loads(WITNESS.read_text())
    families = data["families"]
    verified = 0
    tampered = 0
    for fam in families:
        name = fam["name"]
        m, M = check_family(fam["u"], fam["v"], name)
        if m != fam["m"] or M != fam["M"]:
            fail(f"{name}: claimed size mismatch")
        if M <= PREVIOUS[m]:
            fail(f"{name}: does not beat previous record {PREVIOUS[m]}")
        if "patterns" in fam:
            ru, rv = orbit_vectors(m, fam["patterns"])
            if ru != fam["u"] or rv != fam["v"]:
                fail(f"{name}: stored vectors disagree with pattern reconstruction")
            check_family(ru, rv, name + "/reconstructed")
        if not tamper_rejected(fam["u"], fam["v"], name):
            fail(f"{name}: tamper accepted")
        verified += 1
        tampered += 1
        print(f"OK {name} m={m} M={M} pairs={M * M}")
    print(f"VERIFIED {verified}/{len(families)}")
    print(f"TAMPER_REJECTED {tampered}/{len(families)}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
