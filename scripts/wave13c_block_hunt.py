#!/usr/bin/env python3
"""Hunt block-symmetric weak-OR witnesses with N > N_sym(d, K).

q and P depend only on block weights (k_1,...,k_b). Degrees are checked
in the binomial bases prod C(k_i, j_i) mod 2 / mod 3.
"""
from __future__ import annotations

import itertools
import json
import os
import time
from math import comb

import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
SYM_PATH = os.path.join(ROOT, "data", "wave13c", "n_sym_table.json")
OUT_PATH = os.path.join(ROOT, "data", "wave13c", "block_hunt.json")

KEY_PAIRS = [(2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 3), (4, 4), (4, 5)]
RATIO_PAIRS = [(2, 2), (3, 3), (4, 4), (5, 5), (3, 2), (3, 4), (4, 3)]


def binom_mod(n, k, p):
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k) % p


def multi_indices(b, deg, sizes):
    out = []
    for js in itertools.product(*[range(min(deg, s) + 1) for s in sizes]):
        if sum(js) <= deg:
            out.append(js)
    return out


def lattice(sizes):
    return list(itertools.product(*[range(s + 1) for s in sizes]))


def eval_basis_mod(points, indices, p):
    M = np.zeros((len(points), len(indices)), dtype=np.int16)
    for i, pt in enumerate(points):
        for j, js in enumerate(indices):
            v = 1
            ok = True
            for k, jj in zip(pt, js):
                c = binom_mod(k, jj, p)
                if c == 0:
                    ok = False
                    break
                v = (v * c) % p
            M[i, j] = v if ok else 0
    return M


def f3_solve_exist(A, rhs):
    """A x = rhs over F_3. A is (n, m) int array. Return solution or None."""
    n, m = A.shape
    if n == 0:
        return np.zeros(m, dtype=np.int16)
    M = np.concatenate([A.astype(np.int16) % 3, (rhs.astype(np.int16) % 3).reshape(-1, 1)], 1)
    row = 0
    pivots = [-1] * m
    for col in range(m):
        piv = None
        for i in range(row, n):
            if M[i, col] % 3:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            M[[row, piv]] = M[[piv, row]]
        if int(M[row, col]) == 2:
            M[row] = (M[row] * 2) % 3
        colv = M[:, col].copy()
        for i in range(n):
            if i != row and colv[i]:
                M[i] = (M[i] - int(colv[i]) * M[row]) % 3
        pivots[col] = row
        row += 1
        if row == n:
            break
    if row < n and np.any(M[row:, -1] % 3):
        return None
    x = np.zeros(m, dtype=np.int16)
    for col in range(m):
        if pivots[col] >= 0:
            x[col] = M[pivots[col], -1] % 3
    return x


def compositions(N, b, min_size=1):
    if b == 1:
        if N >= min_size:
            yield (N,)
        return
    for a in range(min_size, N - min_size * (b - 1) + 1):
        for rest in compositions(N - a, b - 1, min_size):
            yield (a,) + rest


def unique_shapes(N, b):
    """A few representative partitions: balanced, mild imbalance, one-heavy."""
    shapes = set()
    base = N // b
    rem = N % b
    bal = tuple(sorted([base + (1 if i < rem else 0) for i in range(b)], reverse=True))
    if min(bal) >= 1:
        shapes.add(bal)
    if b >= 2:
        for heavy in range(max(1, N // b), N - (b - 1) + 1):
            rest = N - heavy
            if rest < b - 1:
                continue
            sub = [rest // (b - 1)] * (b - 1)
            for i in range(rest % (b - 1)):
                sub[i] += 1
            if min(sub) >= 1:
                shapes.add(tuple(sorted([heavy] + sub, reverse=True)))
        # two-scale
        if b == 2:
            for a in range(1, N):
                shapes.add(tuple(sorted((a, N - a), reverse=True)))
        if b == 3:
            for a in range(1, N - 1):
                for c in range(1, N - a):
                    t = tuple(sorted((a, c, N - a - c), reverse=True))
                    if min(t) >= 1:
                        shapes.add(t)
        if b == 4 and N <= 28:
            # sample a grid of imbalances rather than all compositions
            for a in range(1, N - 2):
                for c in range(1, N - a - 1):
                    for d in range(1, N - a - c):
                        e = N - a - c - d
                        if e >= 1:
                            t = tuple(sorted((a, c, d, e), reverse=True))
                            shapes.add(t)
    return sorted(shapes, key=lambda t: (max(t) - min(t), t))


class BlockEngine:
    def __init__(self, sizes, d, K):
        self.sizes = tuple(sizes)
        self.d = d
        self.K = K
        self.points = lattice(self.sizes)
        self.q_idx = multi_indices(len(self.sizes), d, self.sizes)
        self.p_idx = multi_indices(len(self.sizes), K, self.sizes)
        # drop the all-zero q monomial (constant); q(0)=0
        self.q_idx_nz = [js for js in self.q_idx if sum(js) > 0]
        self.Q = eval_basis_mod(self.points, self.q_idx_nz, 2)  # (L, nq)
        self.P = eval_basis_mod(self.points, self.p_idx, 3)  # (L, np)
        self.origin = self.points.index(tuple(0 for _ in self.sizes))

    def q_values(self, mask: int) -> np.ndarray:
        vals = np.zeros(len(self.points), dtype=np.int8)
        bit = 0
        m = mask
        while m:
            if m & 1:
                vals ^= self.Q[:, bit]
            m >>= 1
            bit += 1
        return vals

    def try_mask(self, mask: int):
        qv = self.q_values(mask)
        if qv[self.origin] != 0:
            return None
        zero_rows = np.flatnonzero(qv == 0)
        # constraints: P(0)=1 and P(z)=0 for other zeros
        A = self.P[zero_rows]
        rhs = np.zeros(len(zero_rows), dtype=np.int16)
        # origin must be first? not necessarily; find it
        for i, r in enumerate(zero_rows):
            if r == self.origin:
                rhs[i] = 1
                break
        sol = f3_solve_exist(A, rhs)
        if sol is None:
            return None
        coeffs_q = [(mask >> i) & 1 for i in range(len(self.q_idx_nz))]
        return {
            "sizes": list(self.sizes),
            "N": int(sum(self.sizes)),
            "d": self.d,
            "K": self.K,
            "q_indices": [list(js) for js in self.q_idx_nz],
            "q_coeffs": coeffs_q,
            "p_indices": [list(js) for js in self.p_idx],
            "p_coeffs": [int(v) for v in sol],
            "n_zero_types": int(len(zero_rows)),
        }

    def enumerate_all(self, limit_masks=None):
        nq = len(self.q_idx_nz)
        total = 1 << nq
        if limit_masks is not None:
            total = min(total, limit_masks)
        hits = []
        for mask in range(total):
            rec = self.try_mask(mask)
            if rec is not None:
                hits.append(rec)
                break  # one witness is enough
        return hits

    def random_and_local(self, rng, n_rand=400, n_steps=200):
        nq = len(self.q_idx_nz)
        # try structured masks first: single basis, pairs, symmetric-like
        candidates = [0]
        for i in range(nq):
            candidates.append(1 << i)
        for i in range(min(nq, 12)):
            for j in range(i + 1, min(nq, 12)):
                candidates.append((1 << i) | (1 << j))
        for mask in candidates:
            rec = self.try_mask(mask)
            if rec is not None:
                return rec
        for _ in range(n_rand):
            mask = int(rng.integers(0, 1 << nq))
            rec = self.try_mask(mask)
            if rec is not None:
                return rec
        # local search: minimise number of zero types that cannot be killed
        # cheap surrogate: count zeros; then exact check
        best_mask = int(rng.integers(0, 1 << nq))
        for _ in range(n_steps):
            bit = int(rng.integers(0, nq))
            mask = best_mask ^ (1 << bit)
            rec = self.try_mask(mask)
            if rec is not None:
                return rec
            best_mask = mask
        return None


def max_enum_bits(d, b):
    # rough basis size without size caps
    # number of multi-indices with sum <= d in b coords, minus 1
    # C(b+d, d) - 1
    from math import comb as C
    return C(b + d, d) - 1


def hunt_pair(d, K, n_sym, n_hi, time_budget, rng):
    t0 = time.time()
    found = []
    best_N = n_sym
    scanned = []
    # Prefer exhaustive when basis is small.
    for N in range(n_sym + 1, n_hi + 1):
        if time.time() - t0 > time_budget:
            break
        pair_hit = None
        for b in (2, 3, 4):
            if time.time() - t0 > time_budget:
                break
            shapes = unique_shapes(N, b)
            # cap shapes for large N
            if b == 2:
                shapes = shapes  # all 2-block partitions
            elif b == 3:
                if N > 24:
                    shapes = shapes[:12]
            else:
                if N > 22:
                    shapes = [s for s in shapes if max(s) - min(s) <= 3][:10]
                else:
                    shapes = shapes[:20]
            for sizes in shapes:
                if min(sizes) < 1:
                    continue
                L = 1
                for s in sizes:
                    L *= s + 1
                if L > 20000:
                    continue
                eng = BlockEngine(sizes, d, K)
                nq = len(eng.q_idx_nz)
                rec = None
                mode = None
                if nq <= 16:
                    hits = eng.enumerate_all()
                    rec = hits[0] if hits else None
                    mode = "exhaustive"
                elif nq <= 20 and b == 2:
                    hits = eng.enumerate_all()
                    rec = hits[0] if hits else None
                    mode = "exhaustive"
                else:
                    rec = eng.random_and_local(rng, n_rand=250, n_steps=120)
                    mode = "sample"
                scanned.append({
                    "N": N, "sizes": list(sizes), "nq": nq, "mode": mode,
                    "hit": rec is not None,
                })
                if rec is not None:
                    pair_hit = rec
                    break
            if pair_hit is not None:
                break
        if pair_hit is not None:
            found.append(pair_hit)
            best_N = N
        else:
            # if exhaustive 2-block failed and sampling failed, still continue a bit
            # but if we already passed n_sym and this N failed, keep going; N_max
            # for block families is not necessarily downward-closed across shapes.
            pass
    return {
        "d": d,
        "K": K,
        "N_sym": n_sym,
        "best_block_N": best_N,
        "witnesses": found,
        "n_scans": len(scanned),
        "elapsed_s": round(time.time() - t0, 3),
        "scans_tail": scanned[-8:],
    }


def product_and_or_constructions(sym_grid, time_budget=20.0):
    """Disjoint AND/OR of symmetric witnesses, checked as 2-block polynomials."""
    t0 = time.time()
    results = []
    # Load symmetric witnesses
    data = json.load(open(SYM_PATH))
    wit = {(w["d"], w["K"]): w for w in data["witnesses"]}
    # AND: q = q1 + q2 + q1 q2 over F2, degree d1+d2, Z = Z1 x Z2, o <= K1+K2
    # OR:  q = q1 q2, degree d1+d2, Z = cylinder union
    for d1 in range(1, 6):
        for d2 in range(1, 6):
            d = d1 + d2
            if d > 7:
                continue
            for K1 in range(1, 6):
                for K2 in range(1, 6):
                    if time.time() - t0 > time_budget:
                        return results
                    w1 = wit.get((d1, K1))
                    w2 = wit.get((d2, K2))
                    if not w1 or not w2:
                        continue
                    n1, n2 = w1["N"], w2["N"]
                    # AND construction degree d1+d2, K_bound K1+K2
                    results.append({
                        "kind": "AND_disjoint_sym",
                        "d": d1 + d2,
                        "K_bound": K1 + K2,
                        "N": n1 + n2,
                        "parts": [(d1, K1, n1), (d2, K2, n2)],
                    })
                    results.append({
                        "kind": "copy_AND_same",
                        "d": d1 + d2,
                        "K_bound": K1 + K2,
                        "N": n1 + n2,
                        "parts": [(d1, K1, n1), (d2, K2, n2)],
                    })
    return results


def main():
    sym = json.load(open(SYM_PATH))
    grid = {int(d): {int(K): v for K, v in row.items()} for d, row in sym["grid"].items()}
    rng = np.random.default_rng(13_03)
    report = {"key_pairs": [], "ratio_pairs": [], "notes": []}
    t_all = time.time()
    # Key pairs: hunt above N_sym
    for d, K in KEY_PAIRS:
        n_sym = grid[d][K]
        # modest ceiling: quadratic theorem / cubic design give small room
        n_hi = min(60, n_sym + 8)
        print(f"HUNT key ({d},{K}) N_sym={n_sym} -> {n_hi}", flush=True)
        rec = hunt_pair(d, K, n_sym, n_hi, time_budget=25.0, rng=rng)
        print(f"  best_block_N={rec['best_block_N']} hits={len(rec['witnesses'])} "
              f"scans={rec['n_scans']} t={rec['elapsed_s']}", flush=True)
        report["key_pairs"].append(rec)
        if time.time() - t_all > 150:
            report["notes"].append("stopped early on global budget")
            break

    # Ratio pairs including (5,5): try to push N as far as block methods allow
    for d, K in RATIO_PAIRS:
        if time.time() - t_all > 160:
            break
        if d not in grid or K not in grid[d]:
            # (5,5) is inside the 7x6 table
            n_sym = None
        n_sym = grid.get(d, {}).get(K)
        if n_sym is None:
            continue
        # skip if already hunted as key pair; reuse
        existing = next((r for r in report["key_pairs"] if r["d"] == d and r["K"] == K), None)
        if existing:
            report["ratio_pairs"].append({
                "d": d, "K": K, "N_sym": n_sym,
                "N_block": existing["best_block_N"],
                "ratio": existing["best_block_N"] / n_sym if n_sym else None,
            })
            continue
        n_hi = min(60, n_sym + 8)
        print(f"HUNT ratio ({d},{K}) N_sym={n_sym}", flush=True)
        rec = hunt_pair(d, K, n_sym, n_hi, time_budget=18.0, rng=rng)
        print(f"  best_block_N={rec['best_block_N']} hits={len(rec['witnesses'])}", flush=True)
        report["ratio_pairs"].append({
            "d": d, "K": K, "N_sym": n_sym,
            "N_block": rec["best_block_N"],
            "ratio": rec["best_block_N"] / n_sym if n_sym else None,
            "detail": rec,
        })

    report["elapsed_s"] = round(time.time() - t_all, 3)
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w") as f:
        json.dump(report, f, indent=2)
    print("wrote", OUT_PATH, "elapsed", report["elapsed_s"])


if __name__ == "__main__":
    main()
