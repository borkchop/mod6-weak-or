"""Exact linear algebra, CRT packing, matching checks, clique search."""

from __future__ import annotations

from itertools import combinations

import numpy as np


def rank_mod(A, p: int) -> int:
    M = np.array(A, dtype=np.int64) % p
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = 0
    row = 0
    for c in range(cols):
        piv = None
        for i in range(row, rows):
            if M[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            M[[row, piv]] = M[[piv, row]]
        inv = pow(int(M[row, c]), -1, p)
        M[row] = (M[row] * inv) % p
        for i in range(rows):
            if i != row and M[i, c] % p != 0:
                M[i] = (M[i] - M[i, c] * M[row]) % p
        row += 1
        r += 1
        if row == rows:
            break
    return r


def factor_rank(A, p: int):
    """Return U, V with A ≡ U V^T (mod p), shapes (M, r), (M, r)."""
    A = np.array(A, dtype=np.int64) % p
    M, N = A.shape
    B = A.copy()
    row = 0
    used_cols = []
    perm_rows = list(range(M))
    for c in range(N):
        piv = None
        for i in range(row, M):
            if B[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            B[[row, piv]] = B[[piv, row]]
            perm_rows[row], perm_rows[piv] = perm_rows[piv], perm_rows[row]
        inv = pow(int(B[row, c]), -1, p)
        B[row] = (B[row] * inv) % p
        for i in range(M):
            if i != row and B[i, c] % p != 0:
                B[i] = (B[i] - B[i, c] * B[row]) % p
        used_cols.append(c)
        row += 1
        if row == M:
            break
    r = len(used_cols)
    if r == 0:
        return np.zeros((M, 1), dtype=np.int64), np.zeros((N, 1), dtype=np.int64)
    # V^T rows: independent rows of A (in original order) — use column space of A^T
    # Simpler: U = A[:, used_cols] but those columns are of the ORIGINAL A only if
    # we recompute used_cols from original A without row swaps affecting A.
    # used_cols from the second pass were discovered on B, which is row-permuted A,
    # but column independence is invariant under row permutation. Good.
    U = A[:, used_cols] % p  # M x r
    # Solve U V^T = A, i.e. V U^T = A^T. Use r independent rows of U.
    # Find r independent rows of U.
    Bu = U.copy()
    row = 0
    ind_rows = []
    for i in range(M):
        # check if row i increases rank of selected
        trial = U[ind_rows + [i]]
        if rank_mod(trial, p) > len(ind_rows):
            ind_rows.append(i)
        if len(ind_rows) == r:
            break
    Us = U[ind_rows]  # r x r invertible
    # Invert Us over F_p
    Inv = invert_mod(Us, p)
    # U V^T = A => Us V^T = A[ind_rows] => V^T = Inv @ A[ind_rows]
    VT = (Inv @ (A[ind_rows] % p)) % p  # r x N
    V = VT.T % p  # N x r
    # If A is M x M, V is M x r. Good.
    return U % p, V % p


def invert_mod(A, p: int):
    A = np.array(A, dtype=np.int64) % p
    n = A.shape[0]
    M = np.concatenate([A, np.eye(n, dtype=np.int64)], axis=1) % p
    for c in range(n):
        piv = None
        for i in range(c, n):
            if M[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            raise RuntimeError("singular matrix")
        if piv != c:
            M[[c, piv]] = M[[piv, c]]
        inv = pow(int(M[c, c]), -1, p)
        M[c] = (M[c] * inv) % p
        for i in range(n):
            if i != c and M[i, c] % p != 0:
                M[i] = (M[i] - M[i, c] * M[c]) % p
    return M[:, n:] % p


CRT_TABLE = {(a, b): next(x for x in range(6) if x % 2 == a and x % 3 == b) for a in range(2) for b in range(3)}


def crt_pack(U2, V2, U3, V3):
    U2 = np.array(U2, dtype=np.int64) % 2
    V2 = np.array(V2, dtype=np.int64) % 2
    U3 = np.array(U3, dtype=np.int64) % 3
    V3 = np.array(V3, dtype=np.int64) % 3
    M = U2.shape[0]
    n2 = U2.shape[1]
    n3 = U3.shape[1]
    n = max(n2, n3)
    U = np.zeros((M, n), dtype=np.int64)
    V = np.zeros((M, n), dtype=np.int64)
    for i in range(M):
        for k in range(n):
            a2 = int(U2[i, k]) if k < n2 else 0
            a3 = int(U3[i, k]) if k < n3 else 0
            b2 = int(V2[i, k]) if k < n2 else 0
            b3 = int(V3[i, k]) if k < n3 else 0
            U[i, k] = CRT_TABLE[(a2, a3)]
            V[i, k] = CRT_TABLE[(b2, b3)]
    return U, V


def check_mv(U, V):
    U = np.array(U, dtype=np.int64)
    V = np.array(V, dtype=np.int64)
    M, n = U.shape
    if V.shape != (M, n) or M == 0:
        return False, "shape"
    if U.min() < 0 or U.max() > 5 or V.min() < 0 or V.max() > 5:
        return False, "coord"
    G = (U @ V.T) % 6
    if np.any(np.diag(G) != 0):
        return False, "diag"
    G2 = G.copy()
    np.fill_diagonal(G2, 1)
    if np.any(G2 == 0):
        return False, "offdiag"
    return True, "ok"


def zero_pattern_ok(A2, A3) -> bool:
    A2 = np.array(A2, dtype=np.int64) % 2
    A3 = np.array(A3, dtype=np.int64) % 3
    if A2.shape != A3.shape:
        return False
    M = A2.shape[0]
    if np.any(np.diag(A2) != 0) or np.any(np.diag(A3) != 0):
        return False
    both = (A2 == 0) & (A3 == 0)
    np.fill_diagonal(both, False)
    return not np.any(both)


def expand_fp(vec, F):
    """Expand F_q coordinates to F_p coordinates."""
    out = []
    for a in vec:
        d = F._digits(int(a))
        out.extend(d)
    return out


def greedy_clique(adj, order=None):
    n = len(adj)
    if order is None:
        deg = [sum(adj[i]) for i in range(n)]
        order = sorted(range(n), key=lambda i: -deg[i])
    clique = []
    for v in order:
        if all(adj[v][u] for u in clique):
            clique.append(v)
    return clique


def local_clique(adj, clique, rounds=200):
    n = len(adj)
    clique = list(clique)
    in_c = set(clique)
    for _ in range(rounds):
        improved = False
        # try add
        for v in range(n):
            if v in in_c:
                continue
            if all(adj[v][u] for u in clique):
                clique.append(v)
                in_c.add(v)
                improved = True
        # 1-swap
        for v in range(n):
            if v in in_c:
                continue
            blockers = [u for u in clique if not adj[v][u]]
            if len(blockers) == 1:
                u = blockers[0]
                clique.remove(u)
                in_c.remove(u)
                clique.append(v)
                in_c.add(v)
                improved = True
                break
        if not improved:
            # try add again
            added = False
            for v in range(n):
                if v not in in_c and all(adj[v][u] for u in clique):
                    clique.append(v)
                    in_c.add(v)
                    added = True
            if not added:
                break
    return clique


def cpsat_clique(adj, time_limit=5.0):
    n = len(adj)
    if n == 0:
        return []
    if n > 90:
        return None
    try:
        from ortools.sat.python import cp_model
    except ImportError:
        return None
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if not adj[i][j]:
                model.Add(x[i] + x[j] <= 1)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return [i for i in range(n) if solver.Value(x[i]) == 1]


def max_clique(adj, time_limit=4.0):
    g = greedy_clique(adj)
    g = local_clique(adj, g)
    c = cpsat_clique(adj, time_limit=time_limit)
    if c is not None and len(c) >= len(g):
        return c, "cpsat" if len(c) > len(g) or True else "greedy"
    return g, "greedy"


def compatibility_adj_from_family(U, V):
    """Not used for MV extraction; placeholder."""
    raise NotImplementedError
