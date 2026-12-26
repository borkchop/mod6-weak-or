#!/usr/bin/env python3
"""Independent verifier B: Gram matrix U V^T modulo 6.

Does not import verify.py or the search engine. Checks the matching pattern
from the matrix product and rejects a one-coordinate tamper.
"""

from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, M = map(int, lines[0].split())
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return n, U, V


def gram_ok(U, V) -> bool:
    M = len(U)
    n = len(U[0])
    for i in range(M):
        for j in range(M):
            val = sum(U[i][k] * V[j][k] for k in range(n)) % 6
            if i == j and val != 0:
                return False
            if i != j and val == 0:
                return False
    return True


def tamper_rejected(U, V) -> bool:
    for delta in range(1, 6):
        UU = [row[:] for row in U]
        UU[0][0] = (UU[0][0] + delta) % 6
        if not gram_ok(UU, V):
            return True
        VV = [row[:] for row in V]
        VV[0][0] = (VV[0][0] + delta) % 6
        if not gram_ok(U, VV):
            return True
    return False


def main() -> None:
    paths = sorted((HERE / "seeds").glob("*.txt")) + sorted((HERE / "data").glob("*.txt"))
    if not paths:
        raise SystemExit("no families")
    for path in paths:
        n, U, V = load_txt(path)
        if len(U) != len(V) or not U:
            raise SystemExit(f"{path.name}: empty")
        if any(len(row) != n for row in U + V):
            raise SystemExit(f"{path.name}: shape")
        if not gram_ok(U, V):
            raise SystemExit(f"{path.name}: gram fail")
        if not tamper_rejected(U, V):
            raise SystemExit(f"{path.name}: tamper survived")
        print(f"GRAM_OK {path.name} n={n} M={len(U)} TAMPER_REJECTED")
    print("GRAM_OK", len(paths))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print("GRAM_FAIL", exc, file=sys.stderr)
        raise
