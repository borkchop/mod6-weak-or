#!/usr/bin/env python3
"""Independent verifier B: NumPy Gram matrices over Z/6Z.

This checker is intentionally different from verify.py: it loads families as
integer matrices, forms G = U V^T mod 6, and inspects the diagonal and
off-diagonal. It does not import verify.py or the search engine.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, M = map(int, lines[0].split())
    U = np.array([list(map(int, lines[1 + i].split())) for i in range(M)], dtype=np.int64)
    V = np.array([list(map(int, lines[1 + M + i].split())) for i in range(M)], dtype=np.int64)
    if U.shape != (M, n) or V.shape != (M, n):
        fail(f"{path.name}: shape")
    return n, U, V


def check(path: Path, claimed_M: int, claimed_n: int):
    n, U, V = load_txt(path)
    M = U.shape[0]
    if n != claimed_n or M != claimed_M:
        fail(f"{path.name}: size mismatch")
    if np.any(U < 0) or np.any(U > 5) or np.any(V < 0) or np.any(V > 5):
        fail(f"{path.name}: alphabet")
    if len({tuple(row) for row in U.tolist()}) != M:
        fail(f"{path.name}: duplicate U")
    if len({tuple(row) for row in V.tolist()}) != M:
        fail(f"{path.name}: duplicate V")
    gram = (U @ V.T) % 6
    if np.any(np.diag(gram) != 0):
        fail(f"{path.name}: diagonal")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{path.name}: off-diagonal zero")
    # Tamper: some one-coordinate change of U[0,0] or V[0,0] must break matching.
    broken = False
    for side in ("U", "V"):
        for delta in range(1, 6):
            U2 = U.copy()
            V2 = V.copy()
            if side == "U":
                U2[0, 0] = (U2[0, 0] + delta) % 6
            else:
                V2[0, 0] = (V2[0, 0] + delta) % 6
            gram2 = (U2 @ V2.T) % 6
            bad = bool(np.any(np.diag(gram2) != 0))
            if not bad:
                off2 = gram2.copy()
                np.fill_diagonal(off2, 1)
                bad = bool(np.any(off2 == 0))
            if not bad:
                bad = len({tuple(row) for row in U2.tolist()}) != M or len(
                    {tuple(row) for row in V2.tolist()}
                ) != M
            if bad:
                broken = True
                break
        if broken:
            break
    if not broken:
        fail(f"{path.name}: tamper survived")
    S = sorted({int(x) for x in gram.flatten() if int(x) != 0})
    c = math.log(M) / math.log(6) / n
    return n, M, S, c, True


def main() -> int:
    summary = json.loads((DATA / "summary.json").read_text())
    for rec in summary["families"]:
        n, M, S, c, _ = check(DATA / rec["file"], rec["M"], rec["n"])
        print(f"GRAM_OK {rec['file']} n={n} M={M} c={c:.6f} S={S}")
    # Explicit wall arithmetic for the headline family.
    headline = next(r for r in summary["families"] if r["file"] == summary["headline_file"])
    wall = 6 ** (headline["n"] / 2.0)
    print(
        f"HEADLINE n={headline['n']} M={headline['M']} wall={wall:.6f} "
        f"strict={headline['M'] > wall} c={headline['c']:.6f}"
    )
    print("VERIFIER_B_OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print("VERIFY_B_FAIL", exc)
        sys.exit(1)
