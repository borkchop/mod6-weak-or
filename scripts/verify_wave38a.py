#!/usr/bin/env python3
"""Independent Wave 38A verifier for Z/6Z matching-vector families.

Reloads raw vectors, recomputes every ordered inner product modulo 6, and
rejects a one-coordinate tamper. Prints VERIFIED, TAMPER_REJECTED, and
CAPTURE or NO_CAPTURE.
"""

from __future__ import annotations

import sys
from pathlib import Path

STANDING = {
    6: 124,
    17: 8228,
    18: 9844,
    19: 14554,
    20: 19114,
    21: 24360,
    22: 33649,
    23: 38962,
    24: 45357,
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def load_family(path: Path):
    lines = path.read_text().splitlines()
    if not lines:
        fail(f"{path}: empty")
    m, M = map(int, lines[0].split())
    if len(lines) != M + 1:
        fail(f"{path}: expected {M} vectors, found {len(lines) - 1}")
    u, v = [], []
    for i, line in enumerate(lines[1:], 1):
        vals = list(map(int, line.split()))
        if len(vals) != 2 * m:
            fail(f"{path}: ragged row {i}")
        if any(x < 0 or x > 5 for x in vals):
            fail(f"{path}: coordinate outside Z/6Z at row {i}")
        u.append(vals[:m])
        v.append(vals[m:])
    return m, u, v


def check_family(u, v, name: str) -> None:
    M = len(u)
    m = len(u[0])
    try:
        import numpy as np
    except ImportError:
        np = None
    if np is not None and M * M <= 80_000_000:
        U = np.asarray(u, dtype=np.int32)
        V = np.asarray(v, dtype=np.int32)
        gram = (U @ V.T) % 6
        if np.any(np.diag(gram) != 0):
            fail(f"{name}: diagonal nonzero")
        off = gram.copy()
        np.fill_diagonal(off, 1)
        if np.any(off == 0):
            fail(f"{name}: off-diagonal zero")
        return
    for i in range(M):
        diag = sum(u[i][k] * v[i][k] for k in range(m)) % 6
        if diag != 0:
            fail(f"{name}: diagonal nonzero at {i}: {diag}")
        ui = u[i]
        for j in range(M):
            if i == j:
                continue
            ip = sum(ui[k] * v[j][k] for k in range(m)) % 6
            if ip == 0:
                fail(f"{name}: off-diagonal zero at ({i},{j})")


def tamper_rejected(u, v, name: str) -> bool:
    vt = [row[:] for row in v]
    if len(vt) >= 2:
        vt[0] = vt[1][:]
    else:
        vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(u, vt, name + "/tamper")
    except AssertionError:
        return True
    return False


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("usage: verify_wave38a.py family.txt [...]", file=sys.stderr)
        return 2
    verified = 0
    tampered = 0
    capture = False
    for arg in argv[1:]:
        path = Path(arg)
        m, u, v = load_family(path)
        check_family(u, v, path.name)
        if not tamper_rejected(u, v, path.name):
            fail(f"{path.name}: tamper accepted")
        M = len(u)
        st = STANDING.get(m, 0)
        print(f"OK {path.name} m={m} M={M} pairs={M * M} standing={st}")
        if st and M > st:
            capture = True
        verified += 1
        tampered += 1
    print(f"VERIFIED {verified}/{len(argv) - 1}")
    print(f"TAMPER_REJECTED {tampered}/{len(argv) - 1}")
    print("CAPTURE" if capture else "NO_CAPTURE")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
