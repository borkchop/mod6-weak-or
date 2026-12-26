#!/usr/bin/env python3
"""Independent verifier A for Wave 56 matching-vector families.

Recomputes every inner product with Python integers. Does not import the
search engine, lifting search helpers, or grolmusz linearization.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
SEEDS = HERE / "seeds"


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


def cpoly(M: int, n: int) -> float:
    return math.log(M) / (n * math.log(6.0))


def verify_path(path: Path, allowed=None) -> dict:
    n, U, V = load_txt(path)
    n2, M, realized = check_family(U, V, path.name, allowed)
    if n2 != n:
        fail(f"{path.name}: dimension mismatch")
    if not tamper_rejected(U, V):
        fail(f"{path.name}: tamper was not rejected")
    wall = 6 ** (n / 2.0)
    return {
        "file": path.name,
        "n": n,
        "M": M,
        "S": realized,
        "c_poly": cpoly(M, n),
        "wall": wall,
        "crosses_wall": M > wall,
        "verified": True,
        "tamper_rejected": True,
    }


def main() -> None:
    rows = []
    paths = []
    if SEEDS.exists():
        paths.extend(sorted(SEEDS.glob("*.txt")))
    if DATA.exists():
        paths.extend(sorted(DATA.glob("*.txt")))
    if not paths:
        fail("no family files")
    for path in paths:
        row = verify_path(path)
        rows.append(row)
        print(
            f"VERIFIED {path.name} n={row['n']} M={row['M']} "
            f"c_poly={row['c_poly']:.6f} crosses={row['crosses_wall']} TAMPER_REJECTED"
        )
    summary = {
        "n_families": len(rows),
        "families": rows,
        "any_cross_n_ge_7": any(r["n"] >= 7 and r["crosses_wall"] for r in rows),
        "best_by_n": {},
    }
    for r in rows:
        key = str(r["n"])
        prev = summary["best_by_n"].get(key)
        if prev is None or r["M"] > prev["M"]:
            summary["best_by_n"][key] = {"file": r["file"], "M": r["M"], "c_poly": r["c_poly"], "S": r["S"]}
    DATA.mkdir(parents=True, exist_ok=True)
    (DATA / "verify_report.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("VERIFIED", len(rows))
    print("ALL_OK")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("VERIFY_FAIL", exc, file=sys.stderr)
        raise
