#!/usr/bin/env python3
"""Non-diagonal tensor, punctured/shortened, and CRT lifts for Wave 58B.

Diagonal Kronecker products are recorded only as a negative control. Every
candidate Gram matrix is compressed through width max(rank_F2, rank_F3) and
checked against the standing comparison curve.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SEEDS = ROOT / "data" / "wave58b" / "seeds"
OUT = ROOT / "data" / "wave58b"

COMPARE = {
    4: 50,
    5: 66,
    6: 126,
    7: 196,
    8: 270,
    9: 387,
    10: 605,
    11: 957,
    12: 1211,
    13: 2158,
    14: 3185,
    16: 6188,
}


def load_txt(path: Path) -> tuple[int, np.ndarray, np.ndarray]:
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, m = map(int, lines[0].split())
    U = np.array([list(map(int, lines[1 + i].split())) for i in range(m)], dtype=np.int64)
    V = np.array([list(map(int, lines[1 + m + i].split())) for i in range(m)], dtype=np.int64)
    return n, U, V


def save_txt(path: Path, U: np.ndarray, V: np.ndarray) -> None:
    m, n = U.shape
    lines = [f"{n} {m}"]
    for row in U:
        lines.append(" ".join(str(int(x) % 6) for x in row))
    for row in V:
        lines.append(" ".join(str(int(x) % 6) for x in row))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def gram(U: np.ndarray, V: np.ndarray) -> np.ndarray:
    return (U @ V.T) % 6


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


def independent_columns(A: np.ndarray, p: int) -> list[int]:
    M = (np.asarray(A, dtype=np.int64) % p).copy()
    rows, cols = M.shape
    pivots: list[int] = []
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
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return pivots


def solve_left(U: np.ndarray, G: np.ndarray, p: int) -> np.ndarray:
    U = np.asarray(U, dtype=np.int64) % p
    G = np.asarray(G, dtype=np.int64) % p
    m, r = U.shape
    A = np.concatenate([U, G], axis=1)
    row = 0
    for c in range(r):
        piv = None
        for i in range(row, m):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            raise RuntimeError("rank drop")
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, c]), -1, p)
        A[row] = (A[row] * inv) % p
        for i in range(m):
            if i != row and A[i, c] % p:
                A[i] = (A[i] - int(A[i, c]) * A[row]) % p
        row += 1
    return A[:r, r:] % p


def crt_lift(A2: np.ndarray, A3: np.ndarray) -> np.ndarray:
    return (3 * (A2 % 2) + 4 * (A3 % 3)) % 6


def compress_gram(G: np.ndarray) -> tuple[int, int, int, np.ndarray, np.ndarray]:
    G = np.asarray(G, dtype=np.int64) % 6
    m = G.shape[0]
    piv2 = independent_columns(G, 2)
    piv3 = independent_columns(G, 3)
    r2, r3 = len(piv2), len(piv3)
    width = max(r2, r3, 1)
    U2 = np.zeros((m, width), dtype=np.int64)
    V2 = np.zeros((m, width), dtype=np.int64)
    U3 = np.zeros((m, width), dtype=np.int64)
    V3 = np.zeros((m, width), dtype=np.int64)
    if r2:
        U2[:, :r2] = G[:, piv2] % 2
        V2[:, :r2] = solve_left(U2[:, :r2], G, 2).T
    if r3:
        U3[:, :r3] = G[:, piv3] % 3
        V3[:, :r3] = solve_left(U3[:, :r3], G, 3).T
    U = crt_lift(U2, U3)
    V = crt_lift(V2, V3)
    if not np.array_equal((U @ V.T) % 6, G):
        raise RuntimeError("compression failed")
    return width, r2, r3, U, V


def is_matching(G: np.ndarray) -> bool:
    if np.any(np.diag(G) % 6 != 0):
        return False
    off = G.copy()
    np.fill_diagonal(off, 1)
    return not np.any(off % 6 == 0)


def implied_c(n: int, M: int) -> float | None:
    if n <= 2 or M <= 1:
        return None
    ln_n = math.log(n)
    ln_ln = math.log(ln_n) if ln_n > 1 else None
    if not ln_ln or ln_ln <= 0:
        return None
    return math.log(M) * ln_ln / (ln_n ** 2)


def curve_at(n: int) -> int | None:
    if n in COMPARE:
        return COMPARE[n]
    known = sorted(COMPARE)
    lo = max((k for k in known if k <= n), default=None)
    hi = min((k for k in known if k >= n), default=None)
    if lo is None:
        return COMPARE[hi] if hi is not None else None
    if hi is None or hi == lo:
        return COMPARE[lo]
    # Log-linear interpolation of the finite comparison table.
    t = (n - lo) / (hi - lo)
    return int(round(math.exp((1 - t) * math.log(COMPARE[lo]) + t * math.log(COMPARE[hi]))))


def analyze(name: str, U: np.ndarray, V: np.ndarray, raw_n: int) -> dict:
    U = np.asarray(U, dtype=np.int64) % 6
    V = np.asarray(V, dtype=np.int64) % 6
    keep = [k for k in range(U.shape[1]) if np.any(U[:, k]) or np.any(V[:, k])]
    if keep:
        U, V = U[:, keep], V[:, keep]
    G = gram(U, V)
    rec = {
        "name": name,
        "raw_n": raw_n,
        "M": int(U.shape[0]),
        "matching_raw": bool(is_matching(G)),
        "rank_F2": rank_mod(G, 2),
        "rank_F3": rank_mod(G, 3),
    }
    try:
        width, r2, r3, Uc, Vc = compress_gram(G)
    except RuntimeError as exc:
        rec["compress_error"] = str(exc)
        rec["beats_curve"] = False
        return rec
    Gc = gram(Uc, Vc)
    rec.update(
        {
            "compressed_n": int(width),
            "rank_F2": int(r2),
            "rank_F3": int(r3),
            "matching": bool(is_matching(Gc)),
        }
    )
    n = rec["compressed_n"]
    rec["curve"] = curve_at(n)
    rec["beats_curve"] = bool(rec["matching"] and rec["curve"] is not None and rec["M"] > rec["curve"])
    rec["implied_c"] = implied_c(n, rec["M"]) if rec["matching"] else None
    rec["U"] = Uc
    rec["V"] = Vc
    return rec


def restricted_134(U: np.ndarray, V: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    G = gram(U, V)
    m = G.shape[0]
    keep = []
    for i in range(m):
        ok = True
        for j in range(m):
            if i == j:
                continue
            if int(G[i, j]) not in (1, 3, 4):
                ok = False
                break
        if ok:
            keep.append(i)
    if not keep:
        return U[:0], V[:0]
    idx = np.array(keep, dtype=np.int64)
    return U[idx], V[idx]


def kronecker_pairs(U1, V1, U2, V2, mode: str) -> tuple[np.ndarray, np.ndarray]:
    rows_u = []
    rows_v = []
    m1, n1 = U1.shape
    m2, n2 = U2.shape
    for i in range(m1):
        for j in range(m2):
            if mode == "diag" and i != j:
                continue
            if mode == "shift" and (i + 1) % m2 != j % m2:
                continue
            if mode == "cross":
                rows_u.append(np.kron(U1[i], V2[j]) % 6)
                rows_v.append(np.kron(V1[i], U2[j]) % 6)
            else:
                rows_u.append(np.kron(U1[i], U2[j]) % 6)
                rows_v.append(np.kron(V1[i], V2[j]) % 6)
    if not rows_u:
        return np.zeros((0, n1 * n2), dtype=np.int64), np.zeros((0, n1 * n2), dtype=np.int64)
    return np.vstack(rows_u), np.vstack(rows_v)


def quadratic_cross(U1, V1, U2, V2, cap: int = 400) -> tuple[np.ndarray, np.ndarray]:
    """Concatenation plus a bilinear cross block of rank-1 products."""
    m = min(U1.shape[0], U2.shape[0], cap)
    n1, n2 = U1.shape[1], U2.shape[1]
    U = np.zeros((m, n1 + n2 + n1), dtype=np.int64)
    V = np.zeros((m, n1 + n2 + n1), dtype=np.int64)
    for i in range(m):
        U[i, :n1] = U1[i]
        U[i, n1 : n1 + n2] = U2[i]
        V[i, :n1] = V1[i]
        V[i, n1 : n1 + n2] = V2[i]
        # Cross term: coordinatewise product of the first min(n1,n2) slots.
        t = min(n1, n2)
        U[i, n1 + n2 : n1 + n2 + t] = (U1[i, :t] * U2[i, :t]) % 6
        V[i, n1 + n2 : n1 + n2 + t] = (V1[i, :t] * V2[i, :t]) % 6
    return U, V


def crt_concat(U1, V1, U2, V2, dual: bool = False) -> tuple[np.ndarray, np.ndarray]:
    m = min(U1.shape[0], U2.shape[0])
    A_u, A_v = (U1[:m], V1[:m])
    B_u, B_v = (U2[:m], V2[:m])
    if dual:
        left_u = (4 * (A_u % 3)) % 6
        left_v = (4 * (A_v % 3)) % 6
        right_u = (3 * (B_u % 2)) % 6
        right_v = (3 * (B_v % 2)) % 6
    else:
        left_u = (3 * (A_u % 2)) % 6
        left_v = (3 * (A_v % 2)) % 6
        right_u = (4 * (B_u % 3)) % 6
        right_v = (4 * (B_v % 3)) % 6
    return np.concatenate([left_u, right_u], axis=1), np.concatenate([left_v, right_v], axis=1)


def puncture(U, V, cols: list[int]) -> tuple[np.ndarray, np.ndarray]:
    keep = [k for k in range(U.shape[1]) if k not in set(cols)]
    return U[:, keep], V[:, keep]


def shorten(U, V, coord: int, value: int, side: str) -> tuple[np.ndarray, np.ndarray]:
    src = U if side == "u" else V
    idx = np.where(src[:, coord] == value)[0]
    return U[idx], V[idx]


def greedy_matching_subset(U, V, limit: int | None = None) -> tuple[np.ndarray, np.ndarray]:
    m = U.shape[0]
    G = gram(U, V)
    chosen: list[int] = []
    for i in range(m):
        if G[i, i] % 6 != 0:
            continue
        ok = True
        for j in chosen:
            if G[i, j] % 6 == 0 or G[j, i] % 6 == 0:
                ok = False
                break
        if ok:
            chosen.append(i)
            if limit is not None and len(chosen) >= limit:
                break
    if not chosen:
        return U[:0], V[:0]
    idx = np.array(chosen, dtype=np.int64)
    return U[idx], V[idx]


def load_seeds() -> dict[str, tuple[int, np.ndarray, np.ndarray]]:
    mapping = {
        "n4": SEEDS / "compare_n4.txt",
        "n5c": SEEDS / "compare_n5.txt",
        "n5": SEEDS / "main_n5_M59.txt",
        "n6": SEEDS / "compare_n6.txt",
        "n6m": SEEDS / "main_n6_M124.txt",
        "n7": SEEDS / "main_n7_M196.txt",
        "n8": SEEDS / "main_n8_M266.txt",
        "n9": SEEDS / "main_n9_M387.txt",
        "n10": SEEDS / "main_n10_M605.txt",
        "n11": SEEDS / "main_n11_M957.txt",
        "n12": SEEDS / "main_n12_M1211.txt",
        "n13": SEEDS / "main_n13_M2158.txt",
    }
    out = {}
    for k, p in mapping.items():
        out[k] = load_txt(p)
    return out


def run_lifts() -> dict:
    seeds = load_seeds()
    rows = []
    witnesses = OUT / "witnesses"
    witnesses.mkdir(parents=True, exist_ok=True)

    def consider(rec: dict) -> None:
        U = rec.pop("U", None)
        V = rec.pop("V", None)
        rows.append(rec)
        if rec.get("matching") and rec.get("beats_curve") and U is not None:
            path = witnesses / f"lift_{rec['name']}_n{rec['compressed_n']}_M{rec['M']}.txt"
            save_txt(path, U, V)
            rec["witness"] = str(path.relative_to(ROOT))

    # Negative control: diagonal Kronecker of the n=6 family.
    n6, U6, V6 = seeds["n6"]
    Ud, Vd = kronecker_pairs(U6[:40], V6[:40], U6[:40], V6[:40], "diag")
    consider(analyze("neg_diag_kron_n6", Ud, Vd, Ud.shape[1] if len(Ud) else 0))

    pairs = [
        ("n4", "n4"),
        ("n4", "n6"),
        ("n5c", "n6"),
        ("n6", "n6"),
        ("n6", "n7"),
        ("n6", "n8"),
        ("n7", "n7"),
        ("n8", "n8"),
        ("n4", "n8"),
        ("n6", "n12"),
    ]
    for a, b in pairs:
        _, U1, V1 = seeds[a]
        _, U2, V2 = seeds[b]
        # Cap tensor enumeration: full Kronecker of 126 x 126 is 15876 rows.
        cap1 = min(U1.shape[0], 48)
        cap2 = min(U2.shape[0], 48)
        for mode in ("full", "cross", "shift"):
            U, V = kronecker_pairs(U1[:cap1], V1[:cap1], U2[:cap2], V2[:cap2], mode)
            if U.shape[0] == 0:
                continue
            subU, subV = greedy_matching_subset(U, V)
            consider(analyze(f"kron_{mode}_{a}_{b}", subU, subV, U.shape[1]))
        U, V = quadratic_cross(U1, V1, U2, V2)
        subU, subV = greedy_matching_subset(U, V)
        consider(analyze(f"quad_cross_{a}_{b}", subU, subV, U.shape[1]))
        for dual in (False, True):
            U, V = crt_concat(U1, V1, U2, V2, dual=dual)
            subU, subV = greedy_matching_subset(U, V)
            tag = "crt_dual" if dual else "crt"
            consider(analyze(f"{tag}_{a}_{b}", subU, subV, U.shape[1]))

    # Restricted S={1,3,4} Kronecker, the only product that preserves zeros.
    for key in ("n6", "n7", "n8"):
        _, U, V = seeds[key]
        Ur, Vr = restricted_134(U, V)
        rec = {
            "name": f"restricted134_{key}",
            "raw_n": int(U.shape[1]),
            "M": int(Ur.shape[0]),
            "matching_raw": True,
            "note": "largest prefix-closed {1,3,4} row subset extracted greedily",
        }
        if Ur.shape[0] >= 2:
            Uu, Vu = kronecker_pairs(Ur[:24], Vr[:24], Ur[:24], Vr[:24], "full")
            subU, subV = greedy_matching_subset(Uu, Vu)
            consider(analyze(f"kron134_{key}", subU, subV, Uu.shape[1] if len(Uu) else 0))
        rows.append(rec)

    # Puncture / shorten standing witnesses at n=8..13.
    for key in ("n8", "n9", "n10", "n11", "n12", "n13"):
        n, U, V = seeds[key]
        for coord in range(n):
            Up, Vp = puncture(U, V, [coord])
            subU, subV = greedy_matching_subset(Up, Vp)
            consider(analyze(f"puncture_{key}_c{coord}", subU, subV, n - 1))
            for val in range(6):
                Us, Vs = shorten(U, V, coord, val, "u")
                if Us.shape[0] < 2:
                    continue
                consider(analyze(f"shorten_{key}_c{coord}_u{val}", Us, Vs, n))

    # Reed-Muller / BCH style: puncture two coordinates, then CRT-split remaining.
    for key in ("n8", "n12"):
        n, U, V = seeds[key]
        if n >= 4:
            Up, Vp = puncture(U, V, [0, 1])
            # Split remaining coordinates into even/odd CRT blocks by re-encoding.
            U2 = (3 * (Up % 2)) % 6
            V2 = (3 * (Vp % 2)) % 6
            U3 = (4 * (Up % 3)) % 6
            V3 = (4 * (Vp % 3)) % 6
            Uc = np.concatenate([U2, U3], axis=1)
            Vc = np.concatenate([V2, V3], axis=1)
            subU, subV = greedy_matching_subset(Uc, Vc)
            consider(analyze(f"rm_puncture_crt_{key}", subU, subV, Uc.shape[1]))

    matching_rows = [r for r in rows if r.get("matching")]
    hits = [r for r in matching_rows if r.get("beats_curve")]
    best_by_n: dict[str, dict] = {}
    for r in matching_rows:
        n = str(r.get("compressed_n"))
        prev = best_by_n.get(n)
        if prev is None or r["M"] > prev["M"]:
            best_by_n[n] = {k: r[k] for k in r if k not in ("U", "V")}
    summary = {
        "n_candidates": len(rows),
        "n_matching": len(matching_rows),
        "hits": hits,
        "best_by_n": best_by_n,
        "max_implied_c": max((r.get("implied_c") or 0) for r in matching_rows) if matching_rows else None,
        "c_above_half": any((r.get("implied_c") or 0) > 0.5 and r.get("beats_curve") for r in matching_rows),
        "rows": [{k: r[k] for k in r if k not in ("U", "V")} for r in rows],
    }
    (OUT / "lift_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    s = run_lifts()
    print(
        json.dumps(
            {
                "n_candidates": s["n_candidates"],
                "n_matching": s["n_matching"],
                "hits": s["hits"],
                "max_implied_c": s["max_implied_c"],
                "c_above_half": s["c_above_half"],
            },
            indent=2,
        )
    )
