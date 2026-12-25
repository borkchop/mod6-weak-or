#!/usr/bin/env python3
"""Rank, S-set, padding, and composition checks for Wave 54A families."""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np


def ip(u, v) -> int:
    return int(sum(int(a) * int(b) for a, b in zip(u, v)) % 6)


def gram(U, V) -> np.ndarray:
    Ua = np.asarray(U, dtype=np.int64)
    Va = np.asarray(Vv := V, dtype=np.int64)
    return (Ua @ Va.T) % 6


def rank_mod(A: np.ndarray, p: int) -> int:
    M = A.copy() % p
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if M[i, c] % p != 0:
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
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == rows:
            break
    return r


def rank_Q(A: np.ndarray) -> int:
    return int(np.linalg.matrix_rank(A.astype(float), tol=1e-8))


def sset(G: np.ndarray) -> list[int]:
    vals = set(int(x) for x in G.flatten())
    vals.discard(0)
    # diagonal zeros already discarded if matching
    return sorted(vals)


def analyze_family(U, V, name: str) -> dict:
    G = gram(U, V)
    M = G.shape[0]
    n = len(U[0])
    equal = sum(1 for a, b in zip(U, V) if list(a) == list(b))
    off = G.copy()
    np.fill_diagonal(off, 1)
    row = {
        "name": name,
        "n": n,
        "M": M,
        "equal_pairs": equal,
        "symmetric": equal == M,
        "S": sset(G),
        "rank_Q": rank_Q(G),
        "rank_F2": rank_mod(G, 2),
        "rank_F3": rank_mod(G, 3),
        "rank_U_F2": rank_mod(np.asarray(U, dtype=np.int64) % 2, 2),
        "rank_V_F2": rank_mod(np.asarray(V, dtype=np.int64) % 2, 2),
        "rank_U_F3": rank_mod(np.asarray(U, dtype=np.int64) % 3, 3),
        "rank_V_F3": rank_mod(np.asarray(V, dtype=np.int64) % 3, 3),
        "offdiag_all_odd": bool(np.all(off % 2 == 1)),
        "offdiag_none_mult3": bool(np.all(off % 3 != 0)),
        "gram_symmetric": bool(np.array_equal(G, G.T)),
    }
    # Field rank cannot exceed dimension, so M <= n + rank_defect.
    row["F2_rank_cap_applies"] = row["offdiag_all_odd"]
    row["F3_rank_cap_applies"] = row["offdiag_none_mult3"]
    return row


def pad_family(U, V, extra: int):
    Up = [list(u) + [0] * extra for u in U]
    Vp = [list(v) + [0] * extra for v in V]
    return Up, Vp


def tensor_sum(U1, V1, U2, V2):
    """Direct-sum / concatenation product. Inner products add."""
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append(list(u1) + list(u2))
            V.append(list(v1) + list(v2))
    return U, V


def check_mv(U, V, S=None) -> tuple[bool, str]:
    M = len(U)
    if M == 0 or len(V) != M:
        return False, "empty"
    if len({tuple(u) for u in U}) != M or len({tuple(v) for v in V}) != M:
        return False, "duplicate"
    for i in range(M):
        if ip(U[i], V[i]) != 0:
            return False, "diag"
        for j in range(M):
            if i == j:
                continue
            val = ip(U[i], V[j])
            if val == 0:
                return False, "off"
            if S is not None and val not in S:
                return False, "S"
    return True, "ok"


def crt_product(U2, V2, U3, V3):
    """Coordinatewise CRT lift of an F2 family and an F3 family into Z/6Z.

    A residue x mod 6 is recovered from (x mod 2, x mod 3) by
    x = 3*(x mod 2) + 4*(x mod 3)  (mod 6)? Check:
      0 -> (0,0) -> 0
      1 -> (1,1) -> 3+4=7 ≡1
      2 -> (0,2) -> 8 ≡2
      3 -> (1,0) -> 3
      4 -> (0,1) -> 4
      5 -> (1,2) -> 3+8=11 ≡5
    Yes.
    """
    def lift_vec(a, b):
        return [int((3 * (x % 2) + 4 * (y % 3)) % 6) for x, y in zip(a, b)]

    # Families may live in different dimensions; pad the shorter with zeros.
    n2 = len(U2[0])
    n3 = len(U3[0])
    n = max(n2, n3)

    def pad(row, n):
        return list(row) + [0] * (n - len(row))

    U, V = [], []
    for u2, v2 in zip(U2, V2):
        for u3, v3 in zip(U3, V3):
            U.append(lift_vec(pad(u2, n), pad(u3, n)))
            V.append(lift_vec(pad(v2, n), pad(v3, n)))
    return U, V


def mod2_family_from_bip(U, V):
    return [[x % 2 for x in u] for u in U], [[x % 2 for x in v] for v in V]


def mod3_family_from_bip(U, V):
    return [[x % 3 for x in u] for u in U], [[x % 3 for x in v] for v in V]


def empirical_c(M: int, n: int) -> float | None:
    if n <= 2 or M <= 1:
        return None
    # |F| = exp( (c-o(1)) (log n)^2 / log log n ), natural logs.
    return float(np.log(M) * np.log(np.log(n)) / (np.log(n) ** 2))


def load_txt(path: Path):
    lines = path.read_text().strip().splitlines()
    n, M = map(int, lines[0].split())
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return U, V


def main() -> int:
    root = Path(__file__).resolve().parents[2]
    out = {"families": [], "compositions": [], "notes": []}

    stand6 = json.loads((root / "data" / "wave30c_witness.json").read_text())
    out["families"].append(analyze_family(stand6["u"], stand6["v"], "standing_m6_M124"))

    data16 = json.loads((root / "data" / "wave24d_witnesses.json").read_text())
    fam16 = next(f for f in data16["families"] if f["m"] == 16)
    out["families"].append(analyze_family(fam16["u"], fam16["v"], "standing_m16_M6188"))

    # exact small witnesses if present
    data_dir = root / "data" / "wave54a"
    if data_dir.exists():
        for p in sorted(data_dir.glob("*.txt")):
            U, V = load_txt(p)
            ok, msg = check_mv(U, V)
            row = analyze_family(U, V, p.stem)
            row["verified"] = ok
            row["check"] = msg
            row["empirical_c"] = empirical_c(len(U), len(U[0]))
            out["families"].append(row)

    # composition controls on the exact n=2 family if stored
    n2_path = data_dir / "exact_bip_n2.txt"
    if n2_path.exists():
        U, V = load_txt(n2_path)
        Up, Vp = pad_family(U, V, 1)
        ok, msg = check_mv(Up, Vp)
        out["compositions"].append({"name": "pad_n2_to_n3", "ok": ok, "msg": msg, "M": len(Up), "n": 3})
        Ut, Vt = tensor_sum(U, V, U, V)
        ok, msg = check_mv(Ut, Vt)
        out["compositions"].append({"name": "direct_sum_n2_n2", "ok": ok, "msg": msg, "M": len(Ut), "n": 4})

    dest = data_dir / "rank_lift.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps({"n_families": len(out["families"]), "n_comp": len(out["compositions"])}))
    for row in out["families"]:
        print(
            f"{row['name']} n={row['n']} M={row['M']} sym={row['symmetric']} "
            f"S={row['S']} rankQ={row['rank_Q']} rankF2={row['rank_F2']} rankF3={row['rank_F3']}"
        )
    for row in out["compositions"]:
        print(f"COMP {row}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
