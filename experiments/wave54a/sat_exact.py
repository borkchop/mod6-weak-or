#!/usr/bin/env python3
"""Exact matching-vector maxima via MiniSat / PySAT.

Symmetric families are maximum cliques of self-isotropic vectors.
Bipartite families are maximum cliques of isotropic pairs.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22


def all_vectors(n: int) -> np.ndarray:
    N = 6 ** n
    V = np.zeros((N, n), dtype=np.int16)
    for i in range(N):
        x = i
        for k in range(n):
            V[i, k] = x % 6
            x //= 6
    return V


def ip_table(V: np.ndarray) -> np.ndarray:
    return (V @ V.T) % 6


def allowed_mask(S: set[int]) -> np.ndarray:
    m = np.zeros(6, dtype=bool)
    for s in S:
        m[s] = True
    return m


def solve_clique(adj: np.ndarray, lower: int, timeout_s: int) -> dict:
    nv = int(adj.shape[0])
    if nv == 0:
        return {"M": 0, "status": "EXACT", "vertices": []}
    base = []
    for i in range(nv):
        row = adj[i]
        for j in range(i + 1, nv):
            if not row[j]:
                base.append([-(i + 1), -(j + 1)])
    best = lower
    best_set: list[int] = []
    k = lower + 1
    status = "EXACT"
    while k <= nv:
        cnf = list(base)
        card = CardEnc.atleast(lits=list(range(1, nv + 1)), bound=k, encoding=EncType.seqcounter)
        cnf.extend(card.clauses)
        solver = Minisat22(bootstrap_with=cnf)
        # MiniSat via PySAT has no built-in CPU limit; rely on conflict budget loosely
        # by interrupting after timeout using a timer thread.
        import threading

        timer = threading.Timer(timeout_s, solver.interrupt)
        timer.start()
        sat = solver.solve_limited(expect_interrupt=True)
        timer.cancel()
        if sat is None:
            status = "TIMEOUT"
            solver.delete()
            break
        if not sat:
            status = "EXACT"
            solver.delete()
            break
        model = set(solver.get_model() or [])
        chosen = [i for i in range(nv) if (i + 1) in model]
        solver.delete()
        if len(chosen) < k:
            status = "TIMEOUT"
            break
        best = len(chosen)
        best_set = chosen
        k = best + 1
    return {"M": best, "status": status, "vertices": best_set}


def symmetric_instance(n: int, S: set[int]):
    V = all_vectors(n)
    G = ip_table(V)
    iso = [i for i in range(1, len(V)) if int(G[i, i]) == 0]
    nv = len(iso)
    adj = np.zeros((nv, nv), dtype=bool)
    allow = allowed_mask(S)
    iso_arr = np.array(iso, dtype=np.int32)
    sub = G[np.ix_(iso_arr, iso_arr)]
    for a in range(nv):
        for b in range(a + 1, nv):
            if allow[int(sub[a, b])]:
                adj[a, b] = adj[b, a] = True
    return iso, adj, V


def bipartite_instance(n: int, S: set[int]):
    V = all_vectors(n)
    G = ip_table(V)
    N = len(V)
    pairs = [(u, v) for u in range(1, N) for v in range(1, N) if int(G[u, v]) == 0]
    nv = len(pairs)
    adj = np.zeros((nv, nv), dtype=bool)
    allow = allowed_mask(S)
    U = np.array([p[0] for p in pairs], dtype=np.int32)
    W = np.array([p[1] for p in pairs], dtype=np.int32)
    for i in range(nv):
        ui, vi = pairs[i]
        js = np.arange(i + 1, nv)
        if js.size == 0:
            continue
        ok = (U[js] != ui) & (W[js] != vi) & allow[G[ui, W[js]]] & allow[G[U[js], vi]]
        idx = np.nonzero(ok)[0]
        for t in idx:
            j = i + 1 + int(t)
            adj[i, j] = adj[j, i] = True
    return pairs, adj, V


def save_family(path: Path, U, Vv) -> None:
    n = len(U[0])
    with path.open("w", encoding="utf-8") as fh:
        fh.write(f"{n} {len(U)}\n")
        for row in U:
            fh.write(" ".join(str(int(x)) for x in row) + "\n")
        for row in Vv:
            fh.write(" ".join(str(int(x)) for x in row) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("kind", choices=["sym", "bip"])
    ap.add_argument("n", type=int)
    ap.add_argument("--S", default="1,2,3,4,5")
    ap.add_argument("--lower", type=int, default=0)
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    S = {int(x) for x in args.S.split(",") if x}
    if args.kind == "sym":
        iso, adj, V = symmetric_instance(args.n, S)
        print(f"SYM n={args.n} iso={len(iso)} S={sorted(S)}", flush=True)
        res = solve_clique(adj, args.lower, args.timeout)
        print(f"EXACT_SYM_SAT n={args.n} M={res['M']} status={res['status']}", flush=True)
        if args.out and res["vertices"]:
            U = [V[iso[i]].tolist() for i in res["vertices"]]
            save_family(Path(args.out), U, U)
    else:
        pairs, adj, V = bipartite_instance(args.n, S)
        print(f"BIP n={args.n} pairs={len(pairs)} S={sorted(S)}", flush=True)
        res = solve_clique(adj, args.lower, args.timeout)
        print(f"EXACT_BIP_SAT n={args.n} M={res['M']} status={res['status']}", flush=True)
        if args.out and res["vertices"]:
            U = [V[pairs[i][0]].tolist() for i in res["vertices"]]
            W = [V[pairs[i][1]].tolist() for i in res["vertices"]]
            save_family(Path(args.out), U, W)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
