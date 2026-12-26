#!/usr/bin/env python3
"""Wave 20C: algebraic Z/6Z matching-vector constructions.

Builds explicit CRT factorizations of Johnson-scheme Gram matrices and
records bounded tests of group, trace, and tensor-filter constructions.
The standalone checker is scripts/verify_wave20c.py.
"""

from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "wave20c_witnesses.json"
REPORT = ROOT / "docs" / "wave20c_algebraic_mv_report.md"
T0 = time.time()
DEADLINE = 160.0


def elapsed() -> float:
    return time.time() - T0


def crt(a2: int, a3: int) -> int:
    for c in range(6):
        if c % 2 == a2 % 2 and c % 3 == a3 % 3:
            return c
    raise RuntimeError("CRT failure")


def f_values(w: int, e2: int, e3: int) -> list[int]:
    vals = []
    m2, m3 = 2**e2, 3**e3
    for b in range(w + 1):
        f2 = 0 if b % m2 == w % m2 else 1
        f3 = 0 if b % m3 == w % m3 else 1
        vals.append(crt(f2, f3))
    return vals


def rank_mod(A: np.ndarray, p: int) -> int:
    M = np.array(A, dtype=np.int64, copy=True) % p
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = None
        nz = np.flatnonzero(M[r:, c])
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        factors = M[:, c].copy()
        factors[r] = 0
        M = (M - np.outer(factors, M[r])) % p
        r += 1
        if r == rows:
            break
    return r


def factor_mod(G: np.ndarray, p: int) -> tuple[np.ndarray, np.ndarray]:
    """Return U, V with U @ V.T ≡ G (mod p) and inner dimension rank(G)."""
    G = np.array(G, dtype=np.int64) % p
    n = G.shape[0]
    # One elimination finds independent columns.
    M = G.copy()
    basis_cols: list[int] = []
    r = 0
    for c in range(n):
        nz = np.flatnonzero(M[r:, c])
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        factors = M[:, c].copy()
        factors[r] = 0
        M = (M - np.outer(factors, M[r])) % p
        basis_cols.append(c)
        r += 1
        if r == n:
            break
    if r == 0:
        return np.zeros((n, 1), dtype=np.int64), np.zeros((n, 1), dtype=np.int64)
    B = G[:, basis_cols] % p
    # Solve B C = G by reducing [B | G] on the same pivot columns.
    aug = np.concatenate([B, G], axis=1) % p
    row = 0
    for c in range(r):
        nz = np.flatnonzero(aug[row:, c])
        if nz.size == 0:
            raise RuntimeError("column basis lost rank")
        piv = row + int(nz[0])
        if piv != row:
            aug[[row, piv]] = aug[[piv, row]]
        inv = pow(int(aug[row, c]), -1, p)
        aug[row] = (aug[row] * inv) % p
        factors = aug[:, c].copy()
        factors[row] = 0
        aug = (aug - np.outer(factors, aug[row])) % p
        row += 1
    C = aug[:r, r:] % p  # r x n, G = B @ C
    U = B % p
    V = C.T % p
    if not np.array_equal((U @ V.T) % p, G):
        raise RuntimeError(f"factorization failed mod {p}")
    return U, V


def johnson_gram(h: int, w: int, vals: list[int]) -> tuple[np.ndarray, list[tuple[int, ...]]]:
    sets = list(itertools.combinations(range(h), w))
    masks = []
    for s in sets:
        m = 0
        for i in s:
            m |= 1 << i
        masks.append(m)
    L = len(sets)
    G = np.zeros((L, L), dtype=np.int64)
    for i, mi in enumerate(masks):
        for j in range(i, L):
            val = vals[(mi & masks[j]).bit_count()]
            G[i, j] = val
            G[j, i] = val
    return G, sets


def crt_family(U2, V2, U3, V3) -> tuple[list[list[int]], list[list[int]]]:
    L = U2.shape[0]
    m = max(U2.shape[1], U3.shape[1])

    def pad(A, width):
        if A.shape[1] == width:
            return A
        out = np.zeros((A.shape[0], width), dtype=np.int64)
        out[:, : A.shape[1]] = A
        return out

    U2, V2, U3, V3 = pad(U2, m), pad(V2, m), pad(U3, m), pad(V3, m)
    U, V = [], []
    for i in range(L):
        U.append([crt(int(U2[i, k]), int(U3[i, k])) for k in range(m)])
        V.append([crt(int(V2[i, k]), int(V3[i, k])) for k in range(m)])
    return U, V


def check_family(U, V) -> None:
    Um = np.array(U, dtype=np.int64)
    Vm = np.array(V, dtype=np.int64)
    gram = (Um @ Vm.T) % 6
    if np.any(np.diag(gram) != 0):
        raise RuntimeError("diagonal failure")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        raise RuntimeError("off-diagonal zero")


def monomial_span(h: int, deg: int) -> int:
    return sum(math.comb(h, k) for k in range(deg + 1))


def build_johnson(h: int, w: int, e2: int, e3: int) -> dict:
    vals = f_values(w, e2, e3)
    if vals[w] != 0 or any(vals[b] == 0 for b in range(w)):
        raise RuntimeError(f"canonical values are not matching: {vals}")
    G, _sets = johnson_gram(h, w, vals)
    U2, V2 = factor_mod(G, 2)
    U3, V3 = factor_mod(G, 3)
    U, V = crt_family(U2, V2, U3, V3)
    check_family(U, V)
    deg = max(2**e2 - 1, 3**e3 - 1)
    return {
        "name": f"johnson-rank-h{h}-w{w}-e{e2}{e3}",
        "construction": "johnson-gram-crt-factorization",
        "h": h,
        "w": w,
        "e2": e2,
        "e3": e3,
        "values": vals,
        "m": len(U[0]),
        "M": len(U),
        "rank2": int(U2.shape[1]),
        "rank3": int(U3.shape[1]),
        "monomial_span": monomial_span(h, deg),
        "published_dim_le": monomial_span(h, max(2**e2, 3**e3)),
        "U": U,
        "V": V,
    }


def elementary_shell_size(m: int, m0: int = 5) -> int:
    # Yekhanin nonnegative sphere, as used by the prior finite baseline.
    N = m - 1
    # vectors in {0,1,2,...}^N with squared norm m0, support patterns (1^m0) and (2,1^{m0-4}) for m0=5
    if m0 != 5:
        raise ValueError("only the m0=5 shell is tabulated here")
    return math.comb(N, 5) + N * (N - 1)


def grolmusz_best(max_dim: int = 700) -> dict[int, int]:
    def coeffs(w, modulus, p):
        c = [0] * (w + 1)
        for b in range(w + 1):
            target = 0 if modulus == 1 or (b % modulus) == (w % modulus) else 1
            acc = 0
            for k in range(b):
                acc = (acc + c[k] * math.comb(b, k)) % p
            c[b] = (target - acc) % p
        return c

    best: dict[int, int] = {}
    for e2 in range(1, 8):
        for e3 in range(1, 5):
            for w in range(1, 48):
                if (2**e2) ** 2 <= w or (3**e3) ** 2 <= w:
                    continue
                if 2**e2 * 3**e3 <= w:
                    continue
                c2 = coeffs(w, 2**e2, 2)
                c3 = coeffs(w, 3**e3, 3)
                coeff = [crt(c2[k], c3[k]) for k in range(w + 1)]
                ok = True
                for b in range(w + 1):
                    val = sum(coeff[k] * math.comb(b, k) for k in range(b + 1)) % 6
                    if b == w and val != 0:
                        ok = False
                    if b < w and val not in (1, 3, 4):
                        ok = False
                if not ok:
                    continue
                for h in range(w, 90):
                    dim = sum(math.comb(h, k) for k, ck in enumerate(coeff) if ck % 6 and k <= h)
                    if dim > max_dim:
                        break
                    L = math.comb(h, w)
                    for m in range(max(dim, 1), max_dim + 1):
                        if L > best.get(m, 0):
                            best[m] = L
    return best


def trace_family_test() -> dict:
    """Bent/trace bilinear vectors on a shared index set, bounded census."""
    # Shared coordinates: points of F_2^a, with a=3 so |index|=8.
    # F2 side: u_x(y) = <x, y> ; F3 side needs a mod-3 form on the same 8 points.
    # Use the quadratic trace-like form q(y)=y0*y1+y2 over F3 after reducing coordinates mod 3,
    # paired with the F2 inner product. This is an explicit algebraic candidate, not a search.
    a = 3
    pts = list(itertools.product([0, 1], repeat=a))
    index = pts
    U, V = [], []
    for x in pts:
        u2 = [sum(x[i] * y[i] for i in range(a)) % 2 for y in index]
        # mod-3 companion: linear form plus a fixed quadratic, evaluated on the same bits
        u3 = [(x[0] * y[0] + x[1] * y[1] + x[2] * y[2] + y[0] * y[1]) % 3 for y in index]
        U.append([crt(u2[k], u3[k]) for k in range(len(index))])
        v2 = [1 if y == x else 0 for y in index]
        v3 = [1 if y == x else 0 for y in index]
        V.append([crt(v2[k], v3[k]) for k in range(len(index))])
    # This indicator pairing is the trivial identity family of size 8 in dimension 8.
    # Record whether the trace vectors themselves form a matching family after CRT.
    gram_ok = True
    reason = "trace-indicator identity family"
    try:
        check_family(U, V)
    except RuntimeError as exc:
        gram_ok = False
        reason = str(exc)
    # Nontrivial trace pairing: both sides use the bilinear trace form, no indicator.
    U2, V2 = [], []
    for x in pts:
        row = [crt(sum(x[i] * y[i] for i in range(a)) % 2, (sum(x[i] * y[i] for i in range(a)) + x[0] * x[1]) % 3) for y in index]
        U2.append(row)
        V2.append(row)
    nontrivial_ok = True
    nontrivial_reason = "ok"
    try:
        check_family(U2, V2)
    except RuntimeError as exc:
        nontrivial_ok = False
        nontrivial_reason = str(exc)
    return {
        "index_size": len(index),
        "indicator_family_ok": gram_ok,
        "indicator_reason": reason,
        "bilinear_trace_ok": nontrivial_ok,
        "bilinear_trace_reason": nontrivial_reason,
    }


def group_character_test() -> dict:
    """Cyclic and dihedral character rows, reduced by CRT onto a shared index."""
    # Cyclic group Z/7Z. Characters chi_a(k) = a*k. Over F2 and F3 the additive
    # characters are not both available, so use the group-ring regular rows:
    # row g is the indicator of multiplication, which is a permutation matrix.
    results = {}
    for n, label in ((6, "Z6"), (7, "Z7"), (8, "D4-order8")):
        # Regular representation rows over the group elements as coordinates.
        # u_g[h] = 1 if h == g else 0, same vector mod 2 and mod 3.
        U = []
        for g in range(n):
            row = [1 if h == g else 0 for h in range(n)]
            U.append(row)
        ok = True
        reason = "regular indicators"
        try:
            check_family(U, U)
        except RuntimeError as exc:
            ok = False
            reason = str(exc)
        results[label] = {"M": n, "m": n, "ok": ok, "reason": reason, "note": "identity regular family"}

    # Dihedral D_4 action on 4 vertices: rotation and reflection images of a seed vector.
    # Seed has CRT coordinates from a length-4 F2 parity vector and an F3 weight vector.
    seed2 = [1, 1, 0, 0]
    seed3 = [1, 2, 0, 1]
    seed = [crt(seed2[i], seed3[i]) for i in range(4)]
    orbit = []
    cur = seed[:]
    for _ in range(4):
        orbit.append(cur[:])
        cur = [cur[-1]] + cur[:-1]
    reflected = seed[::-1]
    cur = reflected[:]
    for _ in range(4):
        orbit.append(cur[:])
        cur = [cur[-1]] + cur[:-1]
    # Deduplicate
    uniq = []
    for row in orbit:
        if row not in uniq:
            uniq.append(row)
    ok = True
    reason = "ok"
    try:
        check_family(uniq, uniq)
    except RuntimeError as exc:
        ok = False
        reason = str(exc)
    results["dihedral_orbit"] = {"M": len(uniq), "m": 4, "ok": ok, "reason": reason}
    return results


def tensor_and_filter_test(family: dict) -> dict:
    U = family["U"]
    V = family["V"]
    residues = set()
    Um = np.array(U, dtype=np.int64)
    Vm = np.array(V, dtype=np.int64)
    gram = (Um @ Vm.T) % 6
    L = len(U)
    for i in range(L):
        for j in range(L):
            if i != j:
                residues.add(int(gram[i, j]))
    products = sorted({(a * b) % 6 for a in residues for b in residues})
    # A matched coordinate contributes inner product 0, so a raw Kronecker
    # product is 0 whenever exactly one of the two coordinates matches.
    tensor_closed = False
    # Low-degree filters Q(t) = c1 t + c2 t^2 + ... + c5 t^5 on Z/6Z.
    filters = []
    for coeffs in itertools.product(range(6), repeat=3):
        if coeffs == (0, 0, 0):
            continue
        def Q(t, coeffs=coeffs):
            return (coeffs[0] * t + coeffs[1] * t * t + coeffs[2] * t * t * t) % 6
        if Q(0) != 0:
            continue
        if any(Q(r) == 0 for r in range(1, 6)):
            continue
        filters.append({"coeffs": list(coeffs), "values": [Q(t) for t in range(6)]})
        if len(filters) >= 8:
            break
    # Apply the first separating cubic, if any, to the base Gram matrix. This
    # preserves the matching condition and does not change M or m by itself.
    filtered_ok = False
    if filters:
        Qvals = filters[0]["values"]
        Qgram = np.vectorize(lambda t: Qvals[int(t)])(gram)
        filtered_ok = bool(np.all(np.diag(Qgram) == 0) and np.all(Qgram[np.triu_indices(L, 1)] != 0))
    # Kronecker square on a prefix. The matched-coordinate zero is recorded
    # even when off-diagonal residue products themselves avoid 0.
    tensor_ok = False
    tensor_M = 0
    tensor_m = 0
    collision = None
    if L >= 2:
        take = min(L, 8)
        UU, VV = [], []
        for i in range(take):
            for j in range(take):
                UU.append([(U[i][a] * U[j][b]) % 6 for a in range(len(U[i])) for b in range(len(U[j]))])
                VV.append([(V[i][a] * V[j][b]) % 6 for a in range(len(V[i])) for b in range(len(V[j]))])
        try:
            check_family(UU, VV)
            tensor_ok = True
            tensor_M = len(UU)
            tensor_m = len(UU[0])
        except RuntimeError as exc:
            tensor_ok = False
            # Explicit collision: pair (0,0) against (0,1).
            left = sum(UU[0][t] * VV[1][t] for t in range(len(UU[0]))) % 6
            collision = {"pair": [[0, 0], [0, 1]], "inner_product_mod6": int(left), "reason": str(exc)}
    return {
        "source": family["name"],
        "off_diagonal_residues": sorted(residues),
        "residue_products": products,
        "tensor_closed": tensor_closed,
        "separating_filters_found": len(filters),
        "filter_preserves_base_family": filtered_ok,
        "kronecker_prefix_ok": tensor_ok,
        "kronecker_prefix_M": tensor_M,
        "kronecker_prefix_m": tensor_m,
        "kronecker_collision": collision,
    }


def main() -> None:
    families = []
    specs = [
        (8, 2, 1, 1),
        (10, 3, 1, 1),
        (12, 3, 1, 1),
        (14, 3, 1, 1),
        (16, 3, 1, 1),
        (12, 4, 2, 1),
    ]
    for spec in specs:
        if elapsed() > DEADLINE:
            raise SystemExit("builder deadline")
        fam = build_johnson(*spec)
        families.append(fam)
        print(
            f"BUILT {fam['name']} M={fam['M']} m={fam['m']} "
            f"rank=({fam['rank2']},{fam['rank3']}) monomial={fam['monomial_span']} "
            f"t={elapsed():.1f}",
            flush=True,
        )

    grolmusz = grolmusz_best(700)
    comparisons = []
    for fam in families:
        m = fam["m"]
        comparisons.append(
            {
                "name": fam["name"],
                "m": m,
                "M": fam["M"],
                "L_Grolmusz": grolmusz.get(m, 0),
                "beats_grolmusz": fam["M"] > grolmusz.get(m, 0),
                "monomial_span": fam["monomial_span"],
                "rank_below_monomial_span": fam["m"] < fam["monomial_span"],
                "elementary_m0_5": elementary_shell_size(m) if m >= 6 else None,
            }
        )

    trace = trace_family_test()
    groups = group_character_test()
    # Amplify the residue-closed w=2 family and the canonical w=3 family.
    amp = [tensor_and_filter_test(families[0]), tensor_and_filter_test(families[2])]

    seed2 = [1, 1, 0, 0]
    seed3 = [1, 2, 0, 1]
    seed = [crt(seed2[i], seed3[i]) for i in range(4)]
    orbit = []
    cur = seed[:]
    for _ in range(4):
        orbit.append(cur[:])
        cur = [cur[-1]] + cur[:-1]
    cur = seed[::-1]
    for _ in range(4):
        orbit.append(cur[:])
        cur = [cur[-1]] + cur[:-1]
    dihedral = []
    for row in orbit:
        if row not in dihedral:
            dihedral.append(row)
    check_family(dihedral, dihedral)
    families.append(
        {
            "name": "dihedral-orbit-m4",
            "construction": "dihedral-orbit-crt-seed",
            "m": 4,
            "M": len(dihedral),
            "U": dihedral,
            "V": dihedral,
            "seed_mod2": seed2,
            "seed_mod3": seed3,
        }
    )

    payload = {
        "families": families,
        "comparisons": comparisons,
        "trace_test": trace,
        "group_test": groups,
        "amplification": amp,
        "claimed_m6_M87": False,
        "claimed_m7_M196": False,
        "asymptotic_break": False,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload))
    print(f"WROTE {OUT} families={len(families)} t={elapsed():.1f}", flush=True)
    for row in comparisons:
        print(
            f"COMPARE {row['name']} M={row['M']} m={row['m']} "
            f"Grolmusz={row['L_Grolmusz']} elementary={row['elementary_m0_5']} "
            f"beats_grolmusz={row['beats_grolmusz']} rank_below_span={row['rank_below_monomial_span']}",
            flush=True,
        )
    print("TRACE", json.dumps(trace), flush=True)
    print("GROUP", json.dumps(groups), flush=True)
    print("AMP", json.dumps(amp), flush=True)


if __name__ == "__main__":
    main()
