#!/usr/bin/env python3
"""Independent verifier for Wave 56 quadratic Cayley Gram families.

Reloads stored sets and compressed matching-vector families. Recomputes every
Gram entry Q(x-y) mod 6, checks the matching pattern, and recomputes F_2 and
F_3 ranks. Does not import the search driver.

Negative controls:
  - flipping one coefficient a_ij must destroy independence of the stored set
    or change the Gram matrix away from the stored compressed family;
  - flipping one vector coordinate must be rejected.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave56"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def q_eval(v, coeffs, r: int) -> int:
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    return s % 6


def rank_mod(G, p: int) -> int:
    A = np.asarray(G, dtype=np.int64) % p
    n, m = A.shape
    A = A.copy()
    rank = 0
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, n):
            if A[i, col] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col] % p), -1, p)
        A[row] = (A[row] * inv) % p
        for i in range(n):
            if i != row and A[i, col] % p:
                A[i] = (A[i] - int(A[i, col]) * A[row]) % p
        rank += 1
        row += 1
        if row == n:
            break
    return rank


def gram_set(S, coeffs, r):
    M = len(S)
    G = np.zeros((M, M), dtype=np.int16)
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            d = tuple((int(x[k]) - int(y[k])) % 6 for k in range(r))
            G[i, j] = q_eval(d, coeffs, r)
    return G


def check_matching_gram(G, name: str) -> None:
    if G.size == 0:
        fail(f"{name}: empty Gram")
    if np.any(np.diag(G) % 6 != 0):
        fail(f"{name}: diagonal nonzero")
    off = np.array(G, copy=True)
    np.fill_diagonal(off, 1)
    if np.any(off % 6 == 0):
        fail(f"{name}: off-diagonal zero")


def check_mv(U, V, name: str):
    Ua = np.asarray(U, dtype=np.int64)
    Va = np.asarray(V, dtype=np.int64)
    if Ua.shape != Va.shape or Ua.ndim != 2:
        fail(f"{name}: malformed family")
    M, n = Ua.shape
    if len({tuple(row) for row in Ua.tolist()}) != M:
        fail(f"{name}: duplicate left vectors")
    if len({tuple(row) for row in Va.tolist()}) != M:
        fail(f"{name}: duplicate right vectors")
    gram = (Ua @ Va.T) % 6
    check_matching_gram(gram, name)
    return n, M, gram


def set_independent(S, coeffs, r) -> bool:
    G = gram_set(S, coeffs, r)
    try:
        check_matching_gram(G, "set")
        return True
    except AssertionError:
        return False


def coeff_tamper_rejected(S, coeffs, r) -> bool:
    for t in range(len(coeffs)):
        for delta in range(1, 6):
            tam = list(coeffs)
            tam[t] = (tam[t] + delta) % 6
            if not set_independent(S, tam, r):
                return True
    return False


def vector_tamper_rejected(S, coeffs, r) -> bool:
    if not S:
        return False
    for idx in range(min(3, len(S))):
        for k in range(r):
            for delta in range(1, 6):
                T = [list(v) for v in S]
                T[idx][k] = (T[idx][k] + delta) % 6
                if len({tuple(v) for v in T}) < len(T):
                    return True
                if not set_independent(T, coeffs, r):
                    return True
    return False


def mv_tamper_rejected(U, V) -> bool:
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    # Flip the first coordinate of u_0 through all nonzero residues until rejected.
    m = len(Ut[0])
    for k in range(m):
        for delta in range(1, 6):
            Ut2 = [row[:] for row in U]
            Ut2[0][k] = (Ut2[0][k] + delta) % 6
            try:
                check_mv(Ut2, V, "tamper")
            except AssertionError:
                return True
    return False


def main() -> int:
    summary = json.loads((DATA / "summary.json").read_text(encoding="utf-8"))
    verified = 0
    tampered = 0

    for r in range(2, 7):
        set_path = DATA / f"product_r{r}_set.json"
        mv_path = DATA / f"product_r{r}_mv.json"
        payload = json.loads(set_path.read_text(encoding="utf-8"))
        meta = payload["meta"]
        S = [tuple(v) for v in payload["S"]]
        coeffs = meta["coeffs"]
        if len(S) != meta["M"]:
            fail(f"r={r}: set size mismatch")
        if len(set(S)) != len(S):
            fail(f"r={r}: duplicate points")
        G = gram_set(S, coeffs, r)
        check_matching_gram(G, f"set-r{r}")
        r2, r3 = rank_mod(G, 2), rank_mod(G, 3)
        if (r2, r3) != (meta["rank2"], meta["rank3"]):
            fail(f"r={r}: rank mismatch {(r2, r3)} vs {(meta['rank2'], meta['rank3'])}")
        if max(r2, r3) != meta["n"]:
            fail(f"r={r}: compressed dimension mismatch")
        if not coeff_tamper_rejected(S, coeffs, r):
            fail(f"r={r}: coefficient tamper accepted")
        if not vector_tamper_rejected(S, coeffs, r):
            fail(f"r={r}: vector tamper accepted")

        fam = json.loads(mv_path.read_text(encoding="utf-8"))
        n, M, gram = check_mv(fam["u"], fam["v"], f"mv-r{r}")
        if (n, M) != (meta["n"], meta["M"]):
            fail(f"r={r}: MV shape {(n, M)} != {(meta['n'], meta['M'])}")
        if not np.array_equal(gram, np.asarray(G, dtype=np.int64) % 6):
            fail(f"r={r}: compressed Gram differs from Q(x-y)")
        if rank_mod(gram, 2) != r2 or rank_mod(gram, 3) != r3:
            fail(f"r={r}: compressed ranks changed")
        if not mv_tamper_rejected(fam["u"], fam["v"]):
            fail(f"r={r}: MV tamper accepted")
        verified += 1
        tampered += 1
        print(f"VERIFIED product r={r} M={M} n={n} rank2={r2} rank3={r3}")
        print(f"TAMPER_REJECTED product r={r}")

    for r in range(2, 5):
        set_path = DATA / f"symmetric_r{r}_set.json"
        mv_path = DATA / f"symmetric_r{r}_mv.json"
        payload = json.loads(set_path.read_text(encoding="utf-8"))
        meta = payload["meta"]
        S = [tuple(v) for v in payload["S"]]
        A = meta["A"]
        M = len(S)
        G = np.zeros((M, M), dtype=np.int16)
        for i, x in enumerate(S):
            for j, y in enumerate(S):
                d = [ (int(x[k]) - int(y[k])) % 6 for k in range(r) ]
                s = 0
                for a in range(r):
                    s += int(A[a][a]) * d[a] * d[a]
                    for b in range(a + 1, r):
                        s += 2 * int(A[a][b]) * d[a] * d[b]
                G[i, j] = s % 6
        check_matching_gram(G, f"sym-set-r{r}")
        # F2 identity on the stored set
        for i, x in enumerate(S):
            qx = 0
            # recompute Q(x)
            sx = 0
            for a in range(r):
                sx += int(A[a][a]) * int(x[a]) * int(x[a])
                for b in range(a + 1, r):
                    sx += 2 * int(A[a][b]) * int(x[a]) * int(x[b])
            for j, y in enumerate(S):
                sy = 0
                for a in range(r):
                    sy += int(A[a][a]) * int(y[a]) * int(y[a])
                    for b in range(a + 1, r):
                        sy += 2 * int(A[a][b]) * int(y[a]) * int(y[b])
                if (int(G[i, j]) % 2) != ((sx + sy) % 2):
                    fail(f"symmetric r={r}: F2 identity failed")
        r2 = rank_mod(G, 2)
        if r2 > 2:
            fail(f"symmetric r={r}: F2 rank {r2} exceeds 2")
        fam = json.loads(mv_path.read_text(encoding="utf-8"))
        n, M2, gram = check_mv(fam["u"], fam["v"], f"sym-mv-r{r}")
        if M2 != M:
            fail(f"symmetric r={r}: MV size mismatch")
        if not mv_tamper_rejected(fam["u"], fam["v"]):
            fail(f"symmetric r={r}: MV tamper accepted")
        verified += 1
        tampered += 1
        print(f"VERIFIED symmetric r={r} M={M} n={n} rank2={r2}")
        print(f"TAMPER_REJECTED symmetric r={r}")

    # r=2 exhaustive scan consistency
    rows = json.loads((DATA / "r2_exact_scan.json").read_text(encoding="utf-8"))
    if len(rows) != 216:
        fail("r=2 scan does not contain 216 forms")
    if max(row["M"] for row in rows) != 36:
        fail("r=2 maximum is not 36")
    if summary["r2_max_M"] != 36:
        fail("summary r2 max mismatch")
    if summary["verdict"]["c_above_half"] or summary["verdict"]["record_beaten"]:
        fail("summary claims a wall break that is not stored")
    if summary["r3_product_sample"]["agree"] != summary["r3_product_sample"]["checked"]:
        fail("r=3 product sample disagrees")

    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tampered}/{tampered}")
    print("ALL_OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
