#!/usr/bin/env python3
"""Independent verifier for Wave 34B Z/6Z matching-vector families.

Rebuilds each stored orbit union from its patterns, recomputes every inner
product modulo 6 from the raw vectors, and rejects a one-coordinate tamper.
"""

from __future__ import annotations

import sys
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "experiments" / "wave34b" / "out"

FAMILIES = {
    16: {
        "M": 6188,
        "patterns": [
            (0, 1, [(1, 5)] * 5),
            (1, 1, [(5, 5)] * 4),
        ],
    },
    17: {
        "M": 8228,
        "patterns": [
            (1, 2, [(1, 1)] * 5),
            (2, 1, [(1, 5), (1, 5), (5, 1)]),
        ],
    },
    18: {
        "M": 9844,
        "patterns": [
            (0, 1, [(1, 5)] * 5),
            (2, 1, [(1, 5)] * 3),
            (3, 2, [(1, 1), (4, 4)]),
            (1, 1, [(1, 4), (1, 4)]),
            (1, 1, []),
        ],
    },
    20: {
        "M": 19114,
        "patterns": [
            (1, 2, [(5, 1)] * 5),
            (0, 3, [(1, 1), (1, 1), (5, 5)]),
            (1, 1, [(2, 2), (2, 2)]),
        ],
    },
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def orbit_vectors(m: int, patterns):
    u, v = [], []
    seen = set()
    for a, b, marks in patterns:
        orders = sorted(set(permutations(tuple(mark) for mark in marks)))
        if not marks:
            orders = [()]
        for order in orders:
            positions_iter = [()] if not marks else combinations(range(m), len(marks))
            for positions in positions_iter:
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


def load_family(path: Path):
    lines = path.read_text().splitlines()
    m, M, _tag = lines[0].split()
    m, M = int(m), int(M)
    u = [[int(x) for x in lines[1 + i].split()] for i in range(M)]
    v = [[int(x) for x in lines[1 + M + i].split()] for i in range(M)]
    return m, M, u, v


def check_family(u, v, name: str) -> None:
    if len(u) != len(v) or not u:
        fail(f"{name}: empty or mismatched family")
    m = len(u[0])
    M = len(u)
    for i, (uu, vv) in enumerate(zip(u, v)):
        if len(uu) != m or len(vv) != m:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in uu + vv):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
    try:
        import numpy as np
    except ImportError:
        np = None
    if np is not None:
        U = np.asarray(u, dtype=np.int32)
        V = np.asarray(v, dtype=np.int32)
        gram = (U @ V.T) % 6
        if np.any(np.diag(gram) != 0):
            fail(f"{name}: diagonal nonzero")
        gram = gram.copy()
        np.fill_diagonal(gram, 1)
        if np.any(gram == 0):
            fail(f"{name}: off-diagonal zero")
        return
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


def tamper_rejected(u, v, name: str) -> bool:
    ut = [row[:] for row in u]
    ut[0][0] = (ut[0][0] + 1) % 6
    try:
        check_family(ut, v, name + "/tamper-u")
    except AssertionError:
        return True
    vt = [row[:] for row in v]
    vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(u, vt, name + "/tamper-v")
    except AssertionError:
        return True
    return False


def main() -> int:
    verified = 0
    tampered = 0
    for m, spec in FAMILIES.items():
        path = OUT / f"m{m}.txt"
        fm, fM, u, v = load_family(path)
        if fm != m or fM != spec["M"]:
            fail(f"m={m}: stored size mismatch")
        ru, rv = orbit_vectors(m, spec["patterns"])
        stored = sorted(zip(map(tuple, u), map(tuple, v)))
        rebuilt = sorted(zip(map(tuple, ru), map(tuple, rv)))
        if stored != rebuilt:
            fail(f"m={m}: stored vectors disagree with pattern reconstruction")
        check_family(u, v, f"m{m}")
        check_family(ru, rv, f"m{m}/reconstructed")
        if not tamper_rejected(u, v, f"m{m}"):
            fail(f"m={m}: tamper accepted")
        verified += 1
        tampered += 1
        print(f"OK m={m} M={fM} pairs={fM * fM}")
    print("VERIFIED")
    print("TAMPER_REJECTED")
    print(f"CAPTURES {verified}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
