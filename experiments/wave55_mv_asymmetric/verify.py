#!/usr/bin/env python3
"""Independent verifier A for Wave 55 matching-vector families.

Recomputes every inner product with Python integers. Does not import search
modules or engine.cpp. Each stored family is then altered in one coordinate
and the altered family must fail.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def ip(u, v) -> int:
    return sum(int(a) * int(b) for a, b in zip(u, v)) % 6


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, M = map(int, lines[0].split())
    if len(lines) != 1 + 2 * M:
        fail(f"{path.name}: expected {1 + 2 * M} lines")
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return n, U, V


def check_family(U, V, name: str, allowed=None):
    if len(U) != len(V) or not U:
        fail(f"{name}: empty or mismatched family")
    n = len(U[0])
    M = len(U)
    if len({tuple(row) for row in U}) != M or len({tuple(row) for row in V}) != M:
        fail(f"{name}: duplicate left or right vector")
    for i in range(M):
        if len(U[i]) != n or len(V[i]) != n:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in U[i]) or any(x < 0 or x > 5 for x in V[i]):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
        if ip(U[i], V[i]) != 0:
            fail(f"{name}: diagonal {i}")
    realized = set()
    for i in range(M):
        for j in range(M):
            if i == j:
                continue
            val = ip(U[i], V[j])
            if val == 0:
                fail(f"{name}: off-diagonal zero at {i},{j}")
            realized.add(val)
    if allowed is not None and not realized <= set(allowed):
        fail(f"{name}: S-set {sorted(realized)} not subset of {sorted(allowed)}")
    return n, M, sorted(realized)


def tamper_rejected(U, V) -> bool:
    """A one-coordinate change must destroy the matching condition.

    Incrementing a single coordinate can accidentally preserve matching, so
    every residue of U[0][0] and V[0][0] is tried until one change fails.
    """
    for side in ("U", "V"):
        for delta in range(1, 6):
            UU = [row[:] for row in U]
            VV = [row[:] for row in V]
            if side == "U":
                UU[0][0] = (UU[0][0] + delta) % 6
            else:
                VV[0][0] = (VV[0][0] + delta) % 6
            try:
                check_family(UU, VV, "tamper")
            except AssertionError:
                return True
    return False


def main() -> int:
    summary_path = DATA / "summary.json"
    summary = json.loads(summary_path.read_text())
    verified = 0
    tampered = 0
    families = summary["families"]
    for rec in families:
        path = DATA / rec["file"]
        n, U, V = load_txt(path)
        nn, M, S = check_family(U, V, rec["file"], rec.get("allowed_S"))
        if nn != rec["n"] or M != rec["M"]:
            fail(f"{rec['file']}: claimed n,M {(rec['n'], rec['M'])} != {(nn, M)}")
        if rec.get("S") is not None and S != rec["S"]:
            fail(f"{rec['file']}: claimed S {rec['S']} != {S}")
        c = math.log(M) / math.log(6) / n
        if abs(c - rec["c"]) > 1e-12:
            fail(f"{rec['file']}: claimed c {rec['c']} != {c}")
        if not tamper_rejected(U, V):
            fail(f"{rec['file']}: tamper survived")
        verified += 1
        tampered += 1
        print(f"VERIFIED {rec['file']} n={n} M={M} c={c:.6f} S={S}")
    # Standing controls.
    for path, n_exp, M_exp in [
        (HERE.parents[1] / "data" / "wave54a" / "bip_n4.txt", 4, 35),
        (HERE.parents[1] / "data" / "wave54a" / "bip_n5.txt", 5, 59),
        (HERE.parents[1] / "data" / "wave30c_witness.json", 6, 124),
    ]:
        if path.suffix == ".json":
            obj = json.loads(path.read_text())
            U, V = obj["u"], obj["v"]
            n, M, S = check_family(U, V, path.name)
        else:
            n, U, V = load_txt(path)
            n, M, S = check_family(U, V, path.name)
        if n != n_exp or M != M_exp:
            fail(f"control {path.name}: {(n, M)} != {(n_exp, M_exp)}")
        print(f"CONTROL {path.name} n={n} M={M} S={S}")
    print(f"VERIFIED {verified}/{len(families)}")
    print(f"TAMPER_REJECTED {tampered}/{len(families)}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print("VERIFY_FAIL", exc)
        sys.exit(1)
