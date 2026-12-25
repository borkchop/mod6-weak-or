#!/usr/bin/env python3
"""Wave 58C core: modular representations, CRT Grams, bounds, and MIS search."""

from __future__ import annotations

import itertools
import math
from typing import Iterable

import numpy as np

STANDING = {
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
    15: 4383,
    16: 6188,
    17: 8245,
    18: 9862,
    19: 14554,
    20: 19114,
    21: 24360,
    22: 33649,
    23: 38962,
    24: 45381,
}

# Mission curve overrides repository n=6,8 values where they differ.
MISSION_STANDING = {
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
    16: 6188,
}

CRT = np.zeros((2, 3), dtype=np.int64)
for _a in range(2):
    for _b in range(3):
        for _x in range(6):
            if _x % 2 == _a and _x % 3 == _b:
                CRT[_a, _b] = _x


def standing_at(n: int) -> int | None:
    if n in MISSION_STANDING:
        return MISSION_STANDING[n]
    return STANDING.get(n)


def mat_key(M: np.ndarray) -> tuple:
    return tuple(M.reshape(-1).tolist())


def inv_mat(M: np.ndarray, p: int) -> np.ndarray:
    n = M.shape[0]
    A = np.concatenate([(M % p).astype(np.int64), np.eye(n, dtype=np.int64)], axis=1)
    for col in range(n):
        piv = None
        for i in range(col, n):
            if A[i, col] % p:
                piv = i
                break
        if piv is None:
            raise ValueError("singular matrix")
        if piv != col:
            A[[col, piv]] = A[[piv, col]]
        inv = pow(int(A[col, col] % p), -1, p)
        A[col] = (A[col] * inv) % p
        for i in range(n):
            if i != col and A[i, col] % p:
                A[i] = (A[i] - int(A[i, col]) * A[col]) % p
    return A[:, n:] % p


def dual_mat(M: np.ndarray, p: int) -> np.ndarray:
    return inv_mat(M, p).T % p


def close_matrix_group(gens: list[np.ndarray], p: int, limit: int = 25000) -> list[np.ndarray]:
    gens = [np.asarray(g, dtype=np.int64) % p for g in gens]
    n = gens[0].shape[0]
    ident = np.eye(n, dtype=np.int64)
    seen = {mat_key(ident): ident}
    queue = [ident]
    while queue:
        A = queue.pop()
        for g in gens:
            B = (A @ g) % p
            k = mat_key(B)
            if k not in seen:
                seen[k] = B
                queue.append(B)
                if len(seen) > limit:
                    raise RuntimeError(f"group exceeded limit {limit}")
    return list(seen.values())


def sl_generators(n: int, p: int) -> list[np.ndarray]:
    """Transvection generators of SL(n, p)."""
    gens = []
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            M = np.eye(n, dtype=np.int64)
            M[i, j] = 1
            gens.append(M % p)
    if n >= 2:
        # a diagonal-ish SL element if needed; transvections already generate SL(n,p)
        pass
    return gens


def enumerate_sl(n: int, p: int, limit: int = 25000) -> list[np.ndarray]:
    return close_matrix_group(sl_generators(n, p), p, limit=limit)


def enumerate_sl2_z6() -> list[np.ndarray]:
    mats = []
    for a, b, c, d in itertools.product(range(6), repeat=4):
        if (a * d - b * c) % 6 == 1:
            mats.append(np.array([[a, b], [c, d]], dtype=np.int64))
    return mats


def enumerate_gl2_z6() -> list[np.ndarray]:
    mats = []
    units = {1, 5}
    for a, b, c, d in itertools.product(range(6), repeat=4):
        if (a * d - b * c) % 6 in units:
            mats.append(np.array([[a, b], [c, d]], dtype=np.int64))
    return mats


def reduce_mat(M: np.ndarray, p: int) -> np.ndarray:
    return np.asarray(M, dtype=np.int64) % p


def pad_vec(v: np.ndarray, n: int) -> np.ndarray:
    out = np.zeros(n, dtype=np.int64)
    v = np.asarray(v, dtype=np.int64)
    out[: len(v)] = v
    return out


def crt_vec(v2: np.ndarray, v3: np.ndarray, n: int) -> np.ndarray:
    a = pad_vec(v2, n) % 2
    b = pad_vec(v3, n) % 3
    return CRT[a, b]


def apply_mat(M: np.ndarray, v: np.ndarray, p: int) -> np.ndarray:
    return (M @ v) % p


def all_vectors(n: int, p: int, nonzero: bool = False) -> list[np.ndarray]:
    out = []
    for vals in itertools.product(range(p), repeat=n):
        if nonzero and not any(vals):
            continue
        out.append(np.array(vals, dtype=np.int64))
    return out


def random_vectors(n: int, p: int, count: int, rng: np.random.Generator, nonzero: bool = True) -> list[np.ndarray]:
    out = []
    seen = set()
    tries = 0
    while len(out) < count and tries < count * 20:
        tries += 1
        v = rng.integers(0, p, size=n, dtype=np.int64)
        if nonzero and not np.any(v):
            continue
        k = tuple(v.tolist())
        if k in seen:
            continue
        seen.add(k)
        out.append(v)
    return out


def orbit_pairs(
    gens2: list[np.ndarray],
    gens3: list[np.ndarray],
    u2: np.ndarray,
    v2: np.ndarray,
    u3: np.ndarray,
    v3: np.ndarray,
    dual: bool = True,
    twist2: bool = False,
    twist3: bool = False,
    limit: int = 20000,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """BFS the simultaneous orbit of a base quadruple under aligned generators."""
    gens2 = [np.asarray(g, dtype=np.int64) % 2 for g in gens2]
    gens3 = [np.asarray(g, dtype=np.int64) % 3 for g in gens3]
    if len(gens2) != len(gens3):
        raise ValueError("generator lists must be aligned")
    g2_act = [dual_mat(g, 2) if twist2 else g for g in gens2]
    g3_act = [dual_mat(g, 3) if twist3 else g for g in gens3]
    g2_right = [dual_mat(g, 2) for g in g2_act] if dual else g2_act
    g3_right = [dual_mat(g, 3) for g in g3_act] if dual else g3_act

    start = (
        tuple(u2.tolist()),
        tuple(v2.tolist()),
        tuple(u3.tolist()),
        tuple(v3.tolist()),
    )
    seen = {start}
    queue = [start]
    U2, V2, U3, V3 = [], [], [], []
    while queue:
        a2, b2, a3, b3 = queue.pop()
        U2.append(a2)
        V2.append(b2)
        U3.append(a3)
        V3.append(b3)
        ua2 = np.array(a2, dtype=np.int64)
        vb2 = np.array(b2, dtype=np.int64)
        ua3 = np.array(a3, dtype=np.int64)
        vb3 = np.array(b3, dtype=np.int64)
        for i in range(len(gens2)):
            nxt = (
                tuple(apply_mat(g2_act[i], ua2, 2).tolist()),
                tuple(apply_mat(g2_right[i], vb2, 2).tolist()),
                tuple(apply_mat(g3_act[i], ua3, 3).tolist()),
                tuple(apply_mat(g3_right[i], vb3, 3).tolist()),
            )
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
                if len(seen) >= limit:
                    queue.clear()
                    break
    return (
        np.array(U2, dtype=np.int64),
        np.array(V2, dtype=np.int64),
        np.array(U3, dtype=np.int64),
        np.array(V3, dtype=np.int64),
    )


def prepared_actions(
    mats2: list[np.ndarray],
    mats3: list[np.ndarray],
    dual: bool = True,
    twist2: bool = False,
    twist3: bool = False,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    L2 = np.stack([dual_mat(A, 2) if twist2 else np.asarray(A, dtype=np.int64) % 2 for A in mats2])
    L3 = np.stack([dual_mat(A, 3) if twist3 else np.asarray(A, dtype=np.int64) % 3 for A in mats3])
    if dual:
        R2 = np.stack([dual_mat(A, 2) for A in L2])
        R3 = np.stack([dual_mat(A, 3) for A in L3])
    else:
        R2, R3 = L2, L3
    return L2, R2, L3, R3


def group_pair_arrays(
    mats2: list[np.ndarray],
    mats3: list[np.ndarray],
    u2: np.ndarray,
    v2: np.ndarray,
    u3: np.ndarray,
    v3: np.ndarray,
    dual: bool = True,
    twist2: bool = False,
    twist3: bool = False,
    actions=None,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    if actions is None:
        if len(mats2) != len(mats3):
            raise ValueError("matrix lists must be aligned")
        actions = prepared_actions(mats2, mats3, dual=dual, twist2=twist2, twist3=twist3)
    L2, R2, L3, R3 = actions
    U2 = np.einsum("gij,j->gi", L2, np.asarray(u2, dtype=np.int64) % 2) % 2
    V2 = np.einsum("gij,j->gi", R2, np.asarray(v2, dtype=np.int64) % 2) % 2
    U3 = np.einsum("gij,j->gi", L3, np.asarray(u3, dtype=np.int64) % 3) % 3
    V3 = np.einsum("gij,j->gi", R3, np.asarray(v3, dtype=np.int64) % 3) % 3
    # Deduplicate identical quadruples.
    keys = np.concatenate([U2, V2, U3, V3], axis=1)
    _, idx = np.unique(keys, axis=0, return_index=True)
    idx.sort()
    return U2[idx], V2[idx], U3[idx], V3[idx]


def build_uv(U2, V2, U3, V3) -> tuple[np.ndarray, np.ndarray, int]:
    n = max(U2.shape[1], U3.shape[1])
    M = U2.shape[0]
    U = np.zeros((M, n), dtype=np.int64)
    V = np.zeros((M, n), dtype=np.int64)
    for i in range(M):
        U[i] = crt_vec(U2[i], U3[i], n)
        V[i] = crt_vec(V2[i], V3[i], n)
    # drop duplicate left or right vectors; keep first occurrence
    keep = []
    seen_u, seen_v = set(), set()
    for i in range(M):
        ku, kv = tuple(U[i].tolist()), tuple(V[i].tolist())
        if ku in seen_u or kv in seen_v:
            continue
        seen_u.add(ku)
        seen_v.add(kv)
        keep.append(i)
    if not keep:
        return U[:0], V[:0], n
    idx = np.array(keep, dtype=np.int64)
    return U[idx], V[idx], n


def gram_mod(U: np.ndarray, V: np.ndarray, m: int) -> np.ndarray:
    return (U @ V.T) % m


def diagonal_mask(U: np.ndarray, V: np.ndarray, m: int) -> np.ndarray:
    return np.einsum("ij,ij->i", U, V) % m == 0


def conflict_matrix(U: np.ndarray, V: np.ndarray, m: int) -> np.ndarray:
    G = gram_mod(U, V, m)
    C = (G == 0) | (G.T == 0)
    np.fill_diagonal(C, False)
    return C


def greedy_independent(conflict: np.ndarray, rng: np.random.Generator, rounds: int = 24) -> list[int]:
    n = conflict.shape[0]
    if n == 0:
        return []
    best: list[int] = []
    deg = conflict.sum(axis=1)
    for r in range(rounds):
        order = np.arange(n)
        if r == 0:
            order = np.argsort(deg)
        else:
            rng.shuffle(order)
        chosen: list[int] = []
        blocked = np.zeros(n, dtype=bool)
        for i in order:
            if blocked[i]:
                continue
            chosen.append(int(i))
            blocked |= conflict[i]
            blocked[i] = True
        if len(chosen) > len(best):
            best = chosen
    return best


def local_search_independent(
    conflict: np.ndarray,
    start: list[int],
    rng: np.random.Generator,
    steps: int = 400,
) -> list[int]:
    n = conflict.shape[0]
    in_set = np.zeros(n, dtype=bool)
    in_set[start] = True
    best = start[:]
    for _ in range(steps):
        members = np.flatnonzero(in_set)
        outsiders = np.flatnonzero(~in_set)
        if len(outsiders) == 0:
            break
        # try add
        added = False
        rng.shuffle(outsiders)
        for x in outsiders:
            if not np.any(conflict[x, members]):
                in_set[x] = True
                added = True
                break
        if added:
            if in_set.sum() > len(best):
                best = np.flatnonzero(in_set).tolist()
            continue
        # 1-swap or drop
        if len(members) == 0:
            break
        drop = int(rng.choice(members))
        in_set[drop] = False
        members = np.flatnonzero(in_set)
        improved = False
        rng.shuffle(outsiders)
        for x in outsiders:
            if x == drop:
                continue
            if not np.any(conflict[x, members]):
                in_set[x] = True
                improved = True
                break
        if not improved:
            in_set[drop] = True
        if in_set.sum() > len(best):
            best = np.flatnonzero(in_set).tolist()
    return best


def cpsat_independent(conflict: np.ndarray, time_limit: float = 5.0, hint: list[int] | None = None) -> tuple[list[int], bool]:
    from ortools.sat.python import cp_model

    n = conflict.shape[0]
    if n == 0:
        return [], True
    if n > 420:
        return hint or [], False
    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        js = np.flatnonzero(conflict[i])
        for j in js:
            if j > i:
                model.Add(xs[i] + xs[int(j)] <= 1)
    model.Maximize(sum(xs))
    if hint:
        for i in range(n):
            model.AddHint(xs[i], 1 if i in set(hint) else 0)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    chosen = [i for i in range(n) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) and solver.Value(xs[i])]
    optimal = status == cp_model.OPTIMAL
    if hint and len(hint) > len(chosen):
        return hint, False
    return chosen, optimal


def max_clique_greedy(conflict: np.ndarray, rng: np.random.Generator, rounds: int = 16) -> int:
    n = conflict.shape[0]
    if n == 0:
        return 0
    best = 1 if n else 0
    for r in range(rounds):
        order = np.arange(n)
        if r:
            rng.shuffle(order)
        clique: list[int] = []
        for i in order:
            if all(conflict[i, j] for j in clique):
                clique.append(int(i))
        best = max(best, len(clique))
    return best


def hoffman_bound(conflict: np.ndarray) -> dict:
    n = conflict.shape[0]
    if n == 0:
        return {"regular": False, "hoffman": 0, "lambda_min": 0.0, "lambda_max": 0.0, "degree": 0}
    A = conflict.astype(np.float64)
    deg = A.sum(axis=1)
    regular = bool(np.allclose(deg, deg[0]))
    # dense eigendecomposition is fine up to a few hundred vertices
    if n > 700:
        return {"regular": regular, "hoffman": None, "lambda_min": None, "lambda_max": None, "degree": float(deg.mean())}
    evals = np.linalg.eigvalsh(A)
    lmin = float(evals[0])
    lmax = float(evals[-1])
    hoff = None
    if regular and lmax != lmin:
        d = float(deg[0])
        hoff = float(n * (-lmin) / (d - lmin)) if d != lmin else float(n)
    return {
        "regular": regular,
        "hoffman": hoff,
        "lambda_min": lmin,
        "lambda_max": lmax,
        "degree": float(deg.mean()),
    }


def lovasz_theta(conflict: np.ndarray, time_limit: float = 8.0) -> float | None:
    n = conflict.shape[0]
    if n == 0:
        return 0.0
    if n > 90:
        return None
    import cvxpy as cp

    X = cp.Variable((n, n), symmetric=True)
    constraints = [X >> 0, cp.trace(X) == 1]
    rows, cols = np.where(np.triu(conflict, 1))
    for i, j in zip(rows.tolist(), cols.tolist()):
        constraints.append(X[i, j] == 0)
    prob = cp.Problem(cp.Maximize(cp.sum(X)), constraints)
    try:
        prob.solve(solver=cp.SCS, verbose=False, max_iters=4000, eps=1e-4)
    except Exception:
        try:
            prob.solve(solver=cp.CLARABEL, verbose=False)
        except Exception:
            return None
    if X.value is None:
        return None
    # theta(G) = max <J, X> with the normalization above equals the usual Lovasz number
    return float(np.sum(X.value))


def rank_mod(G: np.ndarray, p: int) -> int:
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


def compressed_dimension(U: np.ndarray, V: np.ndarray) -> dict:
    if len(U) == 0:
        return {"rank2": 0, "rank3": 0, "n_compressed": 0}
    G = (U @ V.T) % 6
    r2 = rank_mod(G, 2)
    r3 = rank_mod(G, 3)
    return {"rank2": r2, "rank3": r3, "n_compressed": max(r2, r3)}


def analyze_family(
    U2,
    V2,
    U3,
    V3,
    rng: np.random.Generator,
    *,
    do_theta: bool = True,
    do_cpsat: bool = True,
    cpsat_time: float = 4.0,
    theta_limit: int = 90,
) -> dict:
    U, V, n_amb = build_uv(U2, V2, U3, V3)
    # restrict to diagonal-zero candidates for mod 6, but alpha2/alpha3 use their own diagonals
    if len(U) == 0:
        return {"M": 0, "n_ambient": n_amb, "candidates": 0}

    mask6 = diagonal_mask(U, V, 6)
    # Rebuild prime projections from CRT vectors so they stay aligned after dedup.
    U2p, V2p = U % 2, V % 2
    U3p, V3p = U % 3, V % 3
    mask2 = diagonal_mask(U2p, V2p, 2)
    mask3 = diagonal_mask(U3p, V3p, 3)

    def solve_side(mask, UU, VV, mod):
        idx = np.flatnonzero(mask)
        if len(idx) == 0:
            return 0, [], True, idx
        C = conflict_matrix(UU[idx], VV[idx], mod)
        g = greedy_independent(C, rng, rounds=12)
        g = local_search_independent(C, g, rng, steps=80)
        opt = False
        chosen = g
        if do_cpsat and len(idx) <= 220:
            chosen, opt = cpsat_independent(C, time_limit=cpsat_time, hint=g)
        return len(chosen), [int(idx[i]) for i in chosen], opt, idx

    a2, _, a2opt, _ = solve_side(mask2, U2p, V2p, 2)
    a3, _, a3opt, _ = solve_side(mask3, U3p, V3p, 3)

    idx6 = np.flatnonzero(mask6)
    result = {
        "candidates": int(len(U)),
        "diag0": int(len(idx6)),
        "n_ambient": int(n_amb),
        "alpha2": int(a2),
        "alpha3": int(a3),
        "alpha2_exact": bool(a2opt),
        "alpha3_exact": bool(a3opt),
        "product": int(a2 * a3),
        "M": 0,
        "M_exact": False,
        "gain": None,
        "hoffman": None,
        "theta": None,
        "clique": None,
        "regular": None,
        "indices": [],
        "U": None,
        "V": None,
    }
    if len(idx6) == 0:
        return result

    C6 = conflict_matrix(U[idx6], V[idx6], 6)
    g = greedy_independent(C6, rng, rounds=20)
    g = local_search_independent(C6, g, rng, steps=160)
    chosen, exact = g, False
    if do_cpsat and len(idx6) <= 260:
        chosen, exact = cpsat_independent(C6, time_limit=cpsat_time, hint=g)
    M = len(chosen)
    glob = [int(idx6[i]) for i in chosen]
    Uw, Vw = U[glob], V[glob]
    comp = compressed_dimension(Uw, Vw) if M else {"rank2": 0, "rank3": 0, "n_compressed": 0}
    hoff = hoffman_bound(C6)
    theta = None
    if do_theta and len(idx6) <= theta_limit:
        theta = lovasz_theta(C6)
    clique = max_clique_greedy(C6, rng)
    product = max(a2 * a3, 1)
    result.update(
        {
            "M": int(M),
            "M_exact": bool(exact),
            "gain": float(M) / float(product),
            "hoffman": hoff.get("hoffman"),
            "theta": theta,
            "clique": int(clique),
            "regular": hoff.get("regular"),
            "lambda_min": hoff.get("lambda_min"),
            "lambda_max": hoff.get("lambda_max"),
            "degree": hoff.get("degree"),
            "indices": glob,
            "U": Uw.tolist(),
            "V": Vw.tolist(),
            **comp,
        }
    )
    n_cmp = comp["n_compressed"] or n_amb
    st = standing_at(n_cmp) or standing_at(n_amb)
    result["standing"] = st
    result["beats_standing"] = bool(st is not None and M > st)
    result["n_compare"] = int(n_cmp)
    return result


def verify_mv(U: np.ndarray, V: np.ndarray) -> str | None:
    U = np.asarray(U, dtype=np.int64)
    V = np.asarray(V, dtype=np.int64)
    if U.ndim != 2 or V.shape != U.shape or len(U) == 0:
        return "shape"
    if U.min() < 0 or U.max() > 5 or V.min() < 0 or V.max() > 5:
        return "coordinate"
    if len({tuple(r) for r in U.tolist()}) != len(U):
        return "duplicate left"
    if len({tuple(r) for r in V.tolist()}) != len(V):
        return "duplicate right"
    G = (U @ V.T) % 6
    if np.any(np.diag(G) != 0):
        return "diagonal"
    G = G.copy()
    np.fill_diagonal(G, 1)
    if np.any(G == 0):
        return "off-diagonal"
    return None


def tensor_mats(A: np.ndarray, B: np.ndarray, p: int) -> np.ndarray:
    return np.kron(A, B) % p


def direct_sum_mats(A: np.ndarray, B: np.ndarray, p: int) -> np.ndarray:
    n, m = A.shape[0], B.shape[0]
    out = np.zeros((n + m, n + m), dtype=np.int64)
    out[:n, :n] = A % p
    out[n:, n:] = B % p
    return out


def projective_points(n: int, p: int) -> list[np.ndarray]:
    pts = []
    seen = set()
    for v in all_vectors(n, p, nonzero=True):
        # normalize by first nonzero coord
        for i in range(n):
            if v[i] % p:
                inv = pow(int(v[i]), -1, p)
                w = (v * inv) % p
                break
        k = tuple(w.tolist())
        if k not in seen:
            seen.add(k)
            pts.append(w)
    return pts
