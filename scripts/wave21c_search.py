#!/usr/bin/env python3
"""Wave 21C: CRT-compress matching-vector families and emit weak-OR witnesses."""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "data" / "wave15b_witnesses.json"
OUT = ROOT / "data" / "wave21c_witnesses.json"
T0 = time.time()
DEADLINE = 170.0


def elapsed() -> float:
    return time.time() - T0


def rank_mod(mat: np.ndarray, p: int) -> int:
    a = np.array(mat, dtype=np.int64) % p
    if a.size == 0:
        return 0
    rows, cols = a.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if a[i, c] % p != 0:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            a[[r, pivot]] = a[[pivot, r]]
        inv = pow(int(a[r, c]), -1, p)
        a[r] = (a[r] * inv) % p
        for i in range(rows):
            if i == r:
                continue
            factor = int(a[i, c]) % p
            if factor:
                a[i] = (a[i] - factor * a[r]) % p
        r += 1
        if r == rows:
            break
    return r


def kernel_vector(mat: np.ndarray, p: int):
    a = np.array(mat, dtype=np.int64) % p
    rows, cols = a.shape
    r = 0
    pivots = [-1] * cols
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if a[i, c] % p != 0:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            a[[r, pivot]] = a[[pivot, r]]
        inv = pow(int(a[r, c]), -1, p)
        a[r] = (a[r] * inv) % p
        for i in range(rows):
            if i == r:
                continue
            factor = int(a[i, c]) % p
            if factor:
                a[i] = (a[i] - factor * a[r]) % p
        pivots[c] = r
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if pivots[c] < 0]
    if not free:
        return None
    n = np.zeros(cols, dtype=np.int64)
    n[free[0]] = 1
    for c in range(cols):
        if pivots[c] >= 0:
            n[c] = (-int(a[pivots[c], free[0]])) % p
    return n


def inv_mod(M: np.ndarray, p: int) -> np.ndarray:
    m = M.shape[0]
    a = np.concatenate([M.copy() % p, np.eye(m, dtype=np.int64)], axis=1)
    for c in range(m):
        pivot = None
        for i in range(c, m):
            if a[i, c] % p != 0:
                pivot = i
                break
        if pivot is None:
            raise RuntimeError("singular matrix")
        if pivot != c:
            a[[c, pivot]] = a[[pivot, c]]
        inv = pow(int(a[c, c]), -1, p)
        a[c] = (a[c] * inv) % p
        for i in range(m):
            if i == c:
                continue
            factor = int(a[i, c]) % p
            if factor:
                a[i] = (a[i] - factor * a[c]) % p
    return a[:, m:]


def complete_last_row(lam: np.ndarray, p: int) -> np.ndarray:
    m = len(lam)
    piv = next(i for i in range(m) if int(lam[i]) % p != 0)
    rows = []
    for i in range(m):
        if i == piv:
            continue
        e = np.zeros(m, dtype=np.int64)
        e[i] = 1
        rows.append(e)
    rows.append(np.array(lam, dtype=np.int64) % p)
    M = np.stack(rows, axis=0) % p
    if rank_mod(M, p) != m:
        raise RuntimeError("failed to complete basis")
    return M


def crt_lift_matrix(M2: np.ndarray, M3: np.ndarray) -> np.ndarray:
    m = M2.shape[0]
    M = np.zeros((m, m), dtype=np.int64)
    for i in range(m):
        for j in range(m):
            a2 = int(M2[i, j]) % 2
            a3 = int(M3[i, j]) % 3
            for c in range(6):
                if c % 2 == a2 and c % 3 == a3:
                    M[i, j] = c
                    break
    return M


def crt_compress(U, V):
    """Drop one CRT-silent coordinate when U is F3-deficient and V is F2-deficient."""
    Um = np.array(U, dtype=np.int64)
    Vm = np.array(V, dtype=np.int64)
    m = Um.shape[1]
    lam = kernel_vector(Um, 3)
    mu = kernel_vector(Vm, 2)
    if lam is None or mu is None:
        return None
    M3 = complete_last_row(lam, 3)
    N2 = complete_last_row(mu, 2)
    N2inv = inv_mod(N2, 2)
    M2 = N2inv.T % 2
    M3inv = inv_mod(M3, 3)
    N3 = M3inv.T % 3
    # Identity on the unconstrained CRT halves.
    if rank_mod(Um, 2) < m:
        M2 = np.eye(m, dtype=np.int64)
        N2 = np.eye(m, dtype=np.int64)
        # still need V last coord 0 mod 2: rebuild properly
        N2 = complete_last_row(mu, 2)
        M2 = inv_mod(N2, 2).T % 2
    if rank_mod(Vm, 3) < m:
        pass
    M = crt_lift_matrix(M2, M3)
    N = crt_lift_matrix(N2, N3)
    Up = (Um @ M.T) % 6
    Vp = (Vm @ N.T) % 6
    if not np.all((Up[:, -1] % 3) == 0):
        raise RuntimeError("U last coordinate not 0 mod 3")
    if not np.all((Vp[:, -1] % 2) == 0):
        raise RuntimeError("V last coordinate not 0 mod 2")
    if not np.all(((Up[:, -1] * Vp[:, -1]) % 6) == 0):
        raise RuntimeError("last-coordinate products not 0 mod 6")
    G0 = (Um @ Vm.T) % 6
    Ud = Up[:, :-1]
    Vd = Vp[:, :-1]
    Gd = (Ud @ Vd.T) % 6
    if not np.array_equal(G0, Gd):
        raise RuntimeError("compression changed the Gram matrix")
    return Ud.tolist(), Vd.tolist()


def pattern_count(pattern, N: int) -> int:
    from collections import Counter

    s = len(pattern)
    if s > N or s == 0:
        return 0
    c = Counter(pattern)
    res = math.comb(N, s) * math.factorial(s)
    for mult in c.values():
        res //= math.factorial(mult)
    return res


def generate_pattern_vectors(patterns, N: int):
    from collections import Counter

    vecs = []
    for _m0, pat in patterns:
        c = Counter(pat)
        values = sorted(c.keys(), reverse=True)

        def place(vi, avail, w):
            if vi == len(values):
                vecs.append(w[:])
                return
            val = values[vi]
            mult = c[val]

            def comb(start_i, left, picked):
                if left == 0:
                    ww = w[:]
                    for pos in picked:
                        ww[pos] = val
                    rest = [a for a in avail if a not in picked]
                    place(vi + 1, rest, ww)
                    return
                for idx in range(start_i, len(avail) - left + 1):
                    picked.append(avail[idx])
                    comb(idx + 1, left - 1, picked)
                    picked.pop()

            comb(0, mult, [])

        place(0, list(range(N)), [0] * N)
    return vecs


def lift_family(ws):
    U, V = [], []
    for w in ws:
        m0 = sum(x * x for x in w)
        U.append([1] + [(-x) % 6 for x in w])
        V.append([m0 % 6] + [x % 6 for x in w])
    return U, V


def check_mv(U, V) -> None:
    Um = np.array(U, dtype=np.int64)
    Vm = np.array(V, dtype=np.int64)
    G = (Um @ Vm.T) % 6
    if np.any(np.diag(G) != 0):
        raise RuntimeError("MV diagonal failure")
    off = G.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        raise RuntimeError("MV off-diagonal failure")


def binom_row_eval(coeffs, w, p):
    s = 0
    for k, ck in enumerate(coeffs, start=1):
        if k <= w:
            s += ck * math.comb(w, k)
    return s % p


def crt6(a2, a3):
    for t in range(6):
        if t % 2 == a2 % 2 and t % 3 == a3 % 3:
            return t
    raise RuntimeError("CRT failure")


WEAK_OR_PAIRS = [
    {"name": "sym-d3-N27", "d2": 3, "d3": 3, "N": 27, "c2": [1, 1, 1], "c3": [0, 1, 2]},
    {"name": "sym-d4-N36", "d2": 4, "d3": 4, "N": 36, "c2": [1, 1, 1, 1], "c3": [0, 1, 1, 1]},
    {"name": "sym-d5-N53", "d2": 5, "d3": 5, "N": 53, "c2": [1, 1, 1, 1, 1], "c3": [1, 0, 1, 2, 1]},
    {"name": "sym-d6-N62", "d2": 6, "d3": 6, "N": 62, "c2": [1, 1, 1, 1, 1, 1], "c3": [1, 0, 1, 2, 1, 0]},
    {"name": "sym-d7-N71", "d2": 7, "d3": 7, "N": 71, "c2": [1, 1, 1, 1, 1, 1, 1], "c3": [1, 0, 1, 0, 1, 0, 1]},
]


def main() -> None:
    src = json.loads(SRC.read_text())
    wave15 = {w["m"]: w for w in src["witnesses"] if w["construction"] == "square-orbit"}

    mv = []
    # Compress Wave 15B families m=9..14 down to m=8..13.
    for m in range(9, 15):
        w = wave15[m]
        compressed = crt_compress(w["U"], w["V"])
        if compressed is None:
            raise RuntimeError(f"expected CRT compression at m={m}")
        U, V = compressed
        check_mv(U, V)
        rec = {
            "name": f"crt-compress-m{m-1}",
            "m": m - 1,
            "L": len(U),
            "construction": "crt-compress-wave15b",
            "source": w["name"],
            "U": U,
            "V": V,
        }
        mv.append(rec)
        print(f"compressed {w['name']} -> m={m-1} L={len(U)} elapsed={elapsed():.1f}s", flush=True)

    # Direct lift-and-compress of the sum≡1 (mod 3) orbit on N coordinates,
    # producing dimension N. Beats Wave 15B at m=14,15,16.
    patterns = [(27, (5, 1, 1)), (4, (1, 1, 1, 1))]
    for N in range(8, 17):
        if elapsed() > DEADLINE:
            break
        ws = generate_pattern_vectors(patterns, N)
        L_expect = pattern_count((5, 1, 1), N) + pattern_count((1, 1, 1, 1), N)
        if len(ws) != L_expect:
            raise RuntimeError(f"pattern generator mismatch N={N}: {len(ws)} != {L_expect}")
        U0, V0 = lift_family(ws)
        compressed = crt_compress(U0, V0)
        if compressed is None:
            raise RuntimeError(f"lifted family failed to compress at N={N}")
        U, V = compressed
        check_mv(U, V)
        rec = {
            "name": f"crt-orbit-m{N}",
            "m": N,
            "L": len(U),
            "construction": "crt-lift-compress-orbit",
            "patterns": [{"m0": m0, "pattern": list(pat)} for m0, pat in patterns],
            "U": U,
            "V": V,
        }
        mv.append(rec)
        print(f"orbit-compress m={N} L={len(U)} elapsed={elapsed():.1f}s", flush=True)

    weak = []
    for spec in WEAK_OR_PAIRS:
        N = spec["N"]
        F = []
        zeros = []
        for w in range(N + 1):
            a2 = binom_row_eval(spec["c2"], w, 2)
            a3 = binom_row_eval(spec["c3"], w, 3)
            f = crt6(a2, a3)
            F.append(f)
            if f == 0:
                zeros.append(w)
        if zeros != [0]:
            raise RuntimeError(f"{spec['name']} weight zeros {zeros}")
        weak.append({**spec, "F_by_weight": F, "degree": max(spec["d2"], spec["d3"])})
        print(f"weak-or {spec['name']} zeros={zeros}", flush=True)

    payload = {
        "modulus": 6,
        "mv_families": mv,
        "weak_or": weak,
        "notes": {
            "crt_compression": (
                "If U has a left kernel mod 3 and V has a left kernel mod 2, "
                "a CRT change of basis makes the last coordinate of every u "
                "divisible by 3 and the last coordinate of every v divisible by 2. "
                "The last-coordinate products vanish mod 6 and the coordinate drops."
            ),
            "weak_or": (
                "Symmetric CRT pairs A2 = sum c2_k e_k over GF(2), "
                "A3 = sum c3_k e_k over GF(3). F vanishes mod 6 only at weight 0."
            ),
        },
    }
    OUT.write_text(json.dumps(payload))
    print(f"wrote {OUT} mv={len(mv)} weak={len(weak)} elapsed={elapsed():.1f}s", flush=True)


if __name__ == "__main__":
    main()
