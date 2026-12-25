#!/usr/bin/env python3
"""Structural autopsy for Wave 58B witnesses that beat the comparison curve."""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave58b"


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, m = map(int, lines[0].split())
    U = np.array([list(map(int, lines[1 + i].split())) for i in range(m)], dtype=np.int64)
    V = np.array([list(map(int, lines[1 + m + i].split())) for i in range(m)], dtype=np.int64)
    return n, U, V


def rank_mod(A: np.ndarray, p: int) -> int:
    M = (np.asarray(A, dtype=np.int64) % p).copy()
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if M[i, c] % p:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            M[[r, pivot]] = M[[pivot, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] % p:
                M[i] = (M[i] - int(M[i, c]) * M[r]) % p
        r += 1
        if r == rows:
            break
    return r


def autopsy(path: Path, seed_path: Path | None = None) -> dict:
    n, U, V = load_txt(path)
    G = (U @ V.T) % 6
    M = int(U.shape[0])
    fibers = {}
    for i in range(M):
        key = (tuple(int(x) for x in (U[i] % 2)), tuple(int(x) for x in (U[i] % 3)))
        fibers[str(key)] = fibers.get(str(key), 0) + 1
    rec = {
        "path": str(path.relative_to(ROOT)),
        "n": int(n),
        "M": M,
        "S": sorted({int(x) for x in G.ravel() if int(x) != 0}),
        "rank_F2": rank_mod(G, 2),
        "rank_F3": rank_mod(G, 3),
        "rank_U_F2": rank_mod(U, 2),
        "rank_U_F3": rank_mod(U, 3),
        "rank_V_F2": rank_mod(V, 2),
        "rank_V_F3": rank_mod(V, 3),
        "equal_pairs": int(sum(1 for i in range(M) if np.array_equal(U[i], V[i]))),
        "crt_fiber_count": len(fibers),
        "crt_fiber_max": max(fibers.values()) if fibers else 0,
        "finite_implied_c": math.log(M) * math.log(math.log(n)) / (math.log(n) ** 2) if n > 2 else None,
        "note": "finite_implied_c is a single-dimension diagnostic, not the DGY asymptotic constant",
    }
    if seed_path and seed_path.exists():
        ns, Us, Vs = load_txt(seed_path)
        rec["seed_M"] = int(Us.shape[0])
        rec["prefix_preserved"] = bool(
            ns == n and M >= Us.shape[0] and np.array_equal(U[: Us.shape[0]], Us) and np.array_equal(V[: Vs.shape[0]], Vs)
        )
        rec["inserted_pairs"] = [
            {"u": U[i].tolist(), "v": V[i].tolist()} for i in range(int(Us.shape[0]), M)
        ]
    # Coordinate-permutation action: how many coordinates are interchangeable by usage.
    rec["coordinate_value_sets_U"] = [sorted({int(x) for x in U[:, k]}) for k in range(n)]
    rec["coordinate_value_sets_V"] = [sorted({int(x) for x in V[:, k]}) for k in range(n)]
    return rec


def main() -> None:
    hits = []
    jobs = [
        (DATA / "witnesses" / "hit_n9_M390.txt", DATA / "seeds" / "main_n9_M387.txt"),
        (DATA / "witnesses" / "hit_n11_M960.txt", DATA / "seeds" / "main_n11_M957.txt"),
        (DATA / "witnesses" / "hit_n12_M1213.txt", DATA / "seeds" / "main_n12_M1211.txt"),
    ]
    for path, seed in jobs:
        if not path.exists():
            continue
        rec = autopsy(path, seed)
        hits.append(rec)
        n, U, V = load_txt(path)
        path.with_suffix(".json").write_text(
            json.dumps({"n": n, "M": int(U.shape[0]), "u": U.tolist(), "v": V.tolist(), "autopsy": rec})
            + "\n",
            encoding="utf-8",
        )
    (DATA / "autopsy.json").write_text(json.dumps({"hits": hits}, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"hits": [{k: h[k] for k in h if k != "inserted_pairs"} for h in hits]}, indent=2))


if __name__ == "__main__":
    main()
