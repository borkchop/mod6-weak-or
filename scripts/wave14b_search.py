#!/usr/bin/env python3
"""Wave 14B: 4/5-block and unrestricted searches for Q ≢ 0 (mod M) on {0,1}^N \\ {0}.

Families
  cut:        Q(x) = Σ a_i x_i + Σ_{i<j} w_ij (x_i XOR x_j)
  even_cross: Q(x) = Σ a_i x_i + 2 Σ_{i<j} c_ij x_i x_j

Writes JSON witnesses under data/wave14b/.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from itertools import combinations, product
from math import comb
from typing import Any

from ortools.sat.python import cp_model

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OUTDIR = os.path.join(ROOT, "data", "wave14b")


def pairs_of(n: int) -> list[tuple[int, int]]:
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def block_pairs(nb: int) -> list[tuple[int, int]]:
    return [(u, v) for u in range(nb) for v in range(u + 1, nb)]


def lattice_states(sizes: tuple[int, ...]):
    for g in product(*[range(s + 1) for s in sizes]):
        if any(g):
            yield g


def cut_block_value(sizes, a, win, cr, g) -> int:
    nb = len(sizes)
    c = 0
    for u in range(nb):
        c += a[u] * g[u] + win[u] * g[u] * (sizes[u] - g[u])
    for idx, (u, v) in enumerate(block_pairs(nb)):
        c += cr[idx] * (g[u] * (sizes[v] - g[v]) + g[v] * (sizes[u] - g[u]))
    return c


def even_block_value(sizes, a, cuu, cuv, g) -> int:
    nb = len(sizes)
    c = 0
    for u in range(nb):
        c += a[u] * g[u] + cuu[u] * g[u] * (g[u] - 1)  # 2 * c_uu * C(k,2)
    for idx, (u, v) in enumerate(block_pairs(nb)):
        c += 2 * cuv[idx] * g[u] * g[v]
    return c


def count_block_bad(M, sizes, family, params) -> tuple[int, int, list]:
    bad_states = []
    bad_inputs = 0
    nstates = 0
    for g in lattice_states(sizes):
        nstates += 1
        if family == "cut":
            q = cut_block_value(sizes, params["a"], params["win"], params["cr"], g)
        else:
            q = even_block_value(sizes, params["a"], params["cuu"], params["cuv"], g)
        if q % M == 0:
            mult = 1
            for u, s in enumerate(sizes):
                mult *= comb(s, g[u])
            bad_states.append({"g": list(g), "Q": q, "mult": mult})
            bad_inputs += mult
    return len(bad_states), bad_inputs, bad_states


def unrestricted_Q_cut(a, w, x_bits) -> int:
    n = len(a)
    q = 0
    for i in range(n):
        if x_bits[i]:
            q += a[i]
    for i, j in pairs_of(n):
        if x_bits[i] ^ x_bits[j]:
            q += w[i][j]
    return q


def unrestricted_Q_even(a, c, x_bits) -> int:
    n = len(a)
    q = 0
    for i in range(n):
        if x_bits[i]:
            q += a[i]
    for i, j in pairs_of(n):
        if x_bits[i] and x_bits[j]:
            q += 2 * c[i][j]
    return q


def bits_of(x: int, n: int) -> list[int]:
    return [(x >> i) & 1 for i in range(n)]


def count_unrestricted_bad(M, N, family, a, mat) -> tuple[int, list[int]]:
    bad = []
    for x in range(1, 1 << N):
        xb = bits_of(x, N)
        q = unrestricted_Q_cut(a, mat, xb) if family == "cut" else unrestricted_Q_even(a, mat, xb)
        if q % M == 0:
            bad.append(x)
    return len(bad), bad


def add_mod_nonzero(model: cp_model.CpModel, q, qmax: int, M: int, name: str) -> None:
    # Remainder form (q = k*M + r, r in 1..M-1) is correct but much slower
    # than AddModuloEquality on these cut models. N=7 unrestricted is ~0.25s
    # with AddModuloEquality and times out at 15s with the remainder form.
    mod = model.NewIntVar(0, M - 1, f"mod_{name}")
    model.AddModuloEquality(mod, q, M)
    model.Add(mod != 0)


def solve_block(M: int, sizes: tuple[int, ...], family: str, time_limit: float, hint: dict | None = None):
    model = cp_model.CpModel()
    nb = len(sizes)
    a = [model.NewIntVar(0, M - 1, f"a{u}") for u in range(nb)]
    pairs = block_pairs(nb)
    if family == "cut":
        win = [model.NewIntVar(0, M - 1, f"win{u}") for u in range(nb)]
        cr = [model.NewIntVar(0, M - 1, f"cr{i}") for i in range(len(pairs))]
        cuu = cuv = None
    else:
        cuu = [model.NewIntVar(0, M - 1, f"cuu{u}") for u in range(nb)]
        cuv = [model.NewIntVar(0, M - 1, f"cuv{i}") for i in range(len(pairs))]
        win = cr = None

    if hint:
        for u in range(nb):
            model.AddHint(a[u], int(hint["a"][u]) % M)
        if family == "cut" and "win" in hint:
            for u in range(nb):
                model.AddHint(win[u], int(hint["win"][u]) % M)
            for i in range(len(pairs)):
                model.AddHint(cr[i], int(hint["cr"][i]) % M)
        if family != "cut" and "cuu" in hint:
            for u in range(nb):
                model.AddHint(cuu[u], int(hint["cuu"][u]) % M)
            for i in range(len(pairs)):
                model.AddHint(cuv[i], int(hint["cuv"][i]) % M)

    for si, g in enumerate(lattice_states(sizes)):
        expr_terms = []
        qmax = 0
        for u in range(nb):
            if g[u]:
                expr_terms.append(a[u] * g[u])
                qmax += (M - 1) * g[u]
        if family == "cut":
            for u in range(nb):
                cut_in = g[u] * (sizes[u] - g[u])
                if cut_in:
                    expr_terms.append(win[u] * cut_in)
                    qmax += (M - 1) * cut_in
            for idx, (u, v) in enumerate(pairs):
                cut_uv = g[u] * (sizes[v] - g[v]) + g[v] * (sizes[u] - g[u])
                if cut_uv:
                    expr_terms.append(cr[idx] * cut_uv)
                    qmax += (M - 1) * cut_uv
        else:
            for u in range(nb):
                internal = g[u] * (g[u] - 1)  # 2*C(k,2)
                if internal:
                    expr_terms.append(cuu[u] * internal)
                    qmax += (M - 1) * internal
            for idx, (u, v) in enumerate(pairs):
                cross = 2 * g[u] * g[v]
                if cross:
                    expr_terms.append(cuv[idx] * cross)
                    qmax += (M - 1) * cross
        q = model.NewIntVar(0, max(qmax, 1), f"q{si}")
        model.Add(q == (sum(expr_terms) if expr_terms else 0))
        add_mod_nonzero(model, q, max(qmax, 1), M, str(si))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    t0 = time.time()
    status = solver.Solve(model)
    dt = time.time() - t0
    name = solver.StatusName(status)
    params = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        params = {"a": [solver.Value(a[u]) for u in range(nb)]}
        if family == "cut":
            params["win"] = [solver.Value(win[u]) for u in range(nb)]
            params["cr"] = [solver.Value(cr[i]) for i in range(len(pairs))]
        else:
            params["cuu"] = [solver.Value(cuu[u]) for u in range(nb)]
            params["cuv"] = [solver.Value(cuv[i]) for i in range(len(pairs))]
    return name, params, dt


def solve_unrestricted(M: int, N: int, family: str, time_limit: float, force_m6_cut_caps: bool = True):
    model = cp_model.CpModel()
    a = [model.NewIntVar(0, M - 1, f"a{i}") for i in range(N)]
    prs = pairs_of(N)
    mat = {(i, j): model.NewIntVar(0, M - 1, f"m{i}_{j}") for i, j in prs}

    # Optional M=6 cut Lean caps: at most one even singleton at N=8; none at N=9.
    if force_m6_cut_caps and family == "cut" and M == 6 and N in (8, 9):
        even_flags = []
        for i in range(N):
            qi = model.NewIntVar(0, (M - 1) * N, f"sing{i}")
            model.Add(qi == a[i] + sum(mat[tuple(sorted((i, j)))] for j in range(N) if j != i))
            # even iff qi % 2 == 0
            half = model.NewIntVar(0, ((M - 1) * N) // 2 + 1, f"half{i}")
            is_even = model.NewBoolVar(f"even{i}")
            # qi = 2*half  <=> even; qi = 2*half+1 <=> odd
            model.Add(qi == 2 * half).OnlyEnforceIf(is_even)
            model.Add(qi == 2 * half + 1).OnlyEnforceIf(is_even.Not())
            even_flags.append(is_even)
        if N == 8:
            model.Add(sum(even_flags) <= 1)
        else:
            model.Add(sum(even_flags) == 0)

    for x in range(1, 1 << N):
        xb = bits_of(x, N)
        expr_terms = []
        qmax = 0
        for i in range(N):
            if xb[i]:
                expr_terms.append(a[i])
                qmax += M - 1
        if family == "cut":
            for i, j in prs:
                if xb[i] ^ xb[j]:
                    expr_terms.append(mat[(i, j)])
                    qmax += M - 1
        else:
            for i, j in prs:
                if xb[i] and xb[j]:
                    expr_terms.append(mat[(i, j)] * 2)
                    qmax += 2 * (M - 1)
        q = model.NewIntVar(0, max(qmax, 1), f"q{x}")
        model.Add(q == (sum(expr_terms) if expr_terms else 0))
        add_mod_nonzero(model, q, max(qmax, 1), M, str(x))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    t0 = time.time()
    status = solver.Solve(model)
    dt = time.time() - t0
    name = solver.StatusName(status)
    params = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        aa = [solver.Value(a[i]) for i in range(N)]
        mm = [[0] * N for _ in range(N)]
        for i, j in prs:
            mm[i][j] = mm[j][i] = solver.Value(mat[(i, j)])
        params = {"a": aa, "mat": mm}
    return name, params, dt


def anf_degree_f2(values: list[int]) -> int:
    """Degree of the unique multilinear F2 polynomial; values length 2^N, 0/1."""
    n = (len(values).bit_length() - 1)
    f = values[:]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                f[mask] ^= f[mask ^ bit]
    deg = 0
    for mask, c in enumerate(f):
        if c & 1:
            deg = max(deg, mask.bit_count())
    return deg


def interp_degree_f3(values: list[int]) -> int:
    """Degree of unique multilinear interpolant {0,1}^N -> F3."""
    N = (len(values).bit_length() - 1)
    # Möbius over F3 for the boolean lattice: f(S) = Σ_{T subset S} c_T, invert.
    coeff = [v % 3 for v in values]
    for i in range(N):
        bit = 1 << i
        for mask in range(1 << N):
            if mask & bit:
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % 3
    deg = 0
    for mask, c in enumerate(coeff):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def factor_M(M: int) -> tuple[int, int]:
    k = r = 0
    m = M
    while m % 2 == 0:
        k += 1
        m //= 2
    while m % 3 == 0:
        r += 1
        m //= 3
    if m != 1:
        raise ValueError(f"M={M} is not of the form 2^k 3^r")
    return k, r


def degrees_from_Q_table(Q: list[int], M: int) -> dict[str, int]:
    k, r = factor_M(M)
    two = 1 << k
    three = 3 ** r
    q_bits = [0] + [0 if (Q[x] % two == 0) else 1 for x in range(1, len(Q))]
    # P(x) = 0 iff 3^r | Q(x); canonical lift: (Q mod 3^r) reduced into 0..3^r-1,
    # then for r=1 this is already in F3. For r>1 map nonzero residues to 1.
    if r == 1:
        p_vals = [0] + [Q[x] % 3 for x in range(1, len(Q))]
    else:
        p_vals = [0] + [0 if (Q[x] % three == 0) else 1 for x in range(1, len(Q))]
        # 1 is in F3; degree of the vanishing indicator over F3.
    return {
        "deg_F2_q": anf_degree_f2(q_bits),
        "deg_F3_P": interp_degree_f3(p_vals),
        "k": k,
        "r": r,
    }


def Q_table_unrestricted(N, family, a, mat) -> list[int]:
    Q = [0] * (1 << N)
    for x in range(1, 1 << N):
        xb = bits_of(x, N)
        Q[x] = unrestricted_Q_cut(a, mat, xb) if family == "cut" else unrestricted_Q_even(a, mat, xb)
    return Q


def Q_table_block(N, sizes, family, params) -> list[int]:
    # vertices laid out in block order
    blocks = []
    idx = 0
    for s in sizes:
        blocks.append(list(range(idx, idx + s)))
        idx += s
    Q = [0] * (1 << N)
    for x in range(1, 1 << N):
        g = tuple(sum((x >> v) & 1 for v in blocks[u]) for u in range(len(sizes)))
        if family == "cut":
            Q[x] = cut_block_value(sizes, params["a"], params["win"], params["cr"], g)
        else:
            Q[x] = even_block_value(sizes, params["a"], params["cuu"], params["cuv"], g)
    return Q


def expand_block_cut_to_unrestricted(sizes, params):
    N = sum(sizes)
    a = []
    owner = []
    for u, s in enumerate(sizes):
        a.extend([params["a"][u]] * s)
        owner.extend([u] * s)
    mat = [[0] * N for _ in range(N)]
    pairs = block_pairs(len(sizes))
    cr_map = {pairs[i]: params["cr"][i] for i in range(len(pairs))}
    for i in range(N):
        for j in range(i + 1, N):
            if owner[i] == owner[j]:
                w = params["win"][owner[i]]
            else:
                uu, vv = sorted((owner[i], owner[j]))
                w = cr_map[(uu, vv)]
            mat[i][j] = mat[j][i] = w
    return a, mat


def expand_block_even_to_unrestricted(sizes, params):
    N = sum(sizes)
    a = []
    owner = []
    for u, s in enumerate(sizes):
        a.extend([params["a"][u]] * s)
        owner.extend([u] * s)
    mat = [[0] * N for _ in range(N)]
    pairs = block_pairs(len(sizes))
    cuv_map = {pairs[i]: params["cuv"][i] for i in range(len(pairs))}
    for i in range(N):
        for j in range(i + 1, N):
            if owner[i] == owner[j]:
                c = params["cuu"][owner[i]]
            else:
                uu, vv = sorted((owner[i], owner[j]))
                c = cuv_map[(uu, vv)]
            mat[i][j] = mat[j][i] = c
    return a, mat


def compositions_exact(N: int, nb: int, min_size: int = 1):
    """Nondecreasing sizes summing to N."""
    def rec(remain, left, minv, acc):
        if left == 1:
            if remain >= minv:
                yield tuple(acc + [remain])
            return
        for v in range(minv, remain - minv * (left - 1) + 1):
            yield from rec(remain - v, left - 1, v, acc + [v])
    yield from rec(N, nb, min_size, [])


def save_witness(obj: dict[str, Any]) -> str:
    os.makedirs(OUTDIR, exist_ok=True)
    tag = obj["id"]
    path = os.path.join(OUTDIR, f"{tag}.json")
    with open(path, "w") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write("\n")
    return path


def pack_block_witness(M, N, sizes, family, params, solver_status, dt, source) -> dict:
    bs, bi, details = count_block_bad(M, sizes, family, params)
    rec = {
        "id": f"M{M}_N{N}_{family}_{len(sizes)}block_{'_'.join(map(str, sizes))}",
        "M": M,
        "N": N,
        "family": family,
        "symmetry": f"{len(sizes)}-block",
        "sizes": list(sizes),
        "params": params,
        "bad_lattice_states": bs,
        "bad_inputs": bi,
        "bad_state_details": details,
        "solver_status": solver_status,
        "solve_seconds": round(dt, 3),
        "source": source,
    }
    if N <= 16:
        Q = Q_table_block(N, sizes, family, params)
        rec.update(degrees_from_Q_table(Q, M))
        rec["Q_mod_M_zero_nonzero_inputs"] = sum(1 for x in range(1, 1 << N) if Q[x] % M == 0)
    return rec


def pack_unrestricted_witness(M, N, family, params, solver_status, dt, source) -> dict:
    bad_n, bad_xs = count_unrestricted_bad(M, N, family, params["a"], params["mat"])
    rec = {
        "id": f"M{M}_N{N}_{family}_unrestricted",
        "M": M,
        "N": N,
        "family": family,
        "symmetry": "unrestricted",
        "a": params["a"],
        "mat": params["mat"],
        "bad_inputs": bad_n,
        "bad_inputs_list": bad_xs[:32],
        "solver_status": solver_status,
        "solve_seconds": round(dt, 3),
        "source": source,
    }
    if N <= 16:
        Q = Q_table_unrestricted(N, family, params["a"], params["mat"])
        rec.update(degrees_from_Q_table(Q, M))
    return rec


# Known 3-block bad=1 seeds from the mission statement.
SEEDS_3 = {
    (6, 8): {"sizes": (1, 3, 4), "a": [4, 4, 3], "win": [3, 4, 5], "cr": [3, 1, 2]},
    (12, 14): {"sizes": (4, 4, 6), "a": [6, 11, 11], "win": [1, 8, 8], "cr": [5, 7, 9]},
    (12, 15): {"sizes": (2, 2, 11), "a": [2, 7, 5], "win": [0, 7, 1], "cr": [10, 9, 1]},
    (24, 26): {"sizes": (1, 6, 19), "a": [23, 11, 0], "win": [5, 8, 13], "cr": [2, 17, 2]},
}


def split_hint_cut(seed: dict, split_block: int, left: int) -> tuple[tuple[int, ...], dict] | None:
    sizes = list(seed["sizes"])
    s = sizes[split_block]
    if left <= 0 or left >= s:
        return None
    right = s - left
    new_sizes = sizes[:split_block] + [left, right] + sizes[split_block + 1 :]
    # map old block index -> new indices
    # old u < split: u; split -> split, split+1; u > split: u+1
    def mp(u):
        if u < split_block:
            return [u]
        if u == split_block:
            return [split_block, split_block + 1]
        return [u + 1]

    nb_old = len(sizes)
    nb_new = nb_old + 1
    a = [0] * nb_new
    win = [0] * nb_new
    for u in range(nb_old):
        for nu in mp(u):
            a[nu] = seed["a"][u]
            win[nu] = seed["win"][u]
    old_pairs = block_pairs(nb_old)
    old_cr = {old_pairs[i]: seed["cr"][i] for i in range(len(old_pairs))}
    new_pairs = block_pairs(nb_new)
    cr = []
    for u, v in new_pairs:
        # invert mapping roughly: find old owners
        def owner(nu):
            if nu < split_block:
                return nu
            if nu in (split_block, split_block + 1):
                return split_block
            return nu - 1
        ou, ov = owner(u), owner(v)
        if ou == ov:
            cr.append(seed["win"][ou])
        else:
            a1, b1 = sorted((ou, ov))
            cr.append(old_cr[(a1, b1)])
    hint = {"a": a, "win": win, "cr": cr}
    # keep a canonical nondecreasing? don't; search this exact split layout
    return tuple(new_sizes), hint


def run_campaign(deadline: float) -> dict:
    log = []
    captures = []
    attempts = []

    def remaining():
        return deadline - time.time()

    def note(msg):
        print(msg, flush=True)
        log.append(msg)

    # 1) Unrestricted M=6 N=8, both families — highest priority exact solves.
    for family in ("cut", "even_cross"):
        if remaining() < 8:
            break
        tl = min(40.0, max(8.0, remaining() - 5))
        note(f"SOLVE unrestricted M=6 N=8 family={family} tl={tl:.1f}")
        status, params, dt = solve_unrestricted(6, 8, family, tl)
        attempts.append({"kind": "unrestricted", "M": 6, "N": 8, "family": family, "status": status, "dt": dt})
        note(f"  -> {status} in {dt:.2f}s")
        if params is not None:
            rec = pack_unrestricted_witness(6, 8, family, params, status, dt, "cpsat_unrestricted")
            note(f"  bad_inputs={rec['bad_inputs']} degF2={rec.get('deg_F2_q')} degF3={rec.get('deg_F3_P')}")
            if rec["bad_inputs"] == 0:
                path = save_witness(rec)
                captures.append(rec)
                note(f"  CAPTURE {path}")

    # 2) 3-block CP-SAT at the four walls (maybe bad=0 exists even if the seed has bad=1).
    for (M, N), seed in SEEDS_3.items():
        for family in ("cut",):
            if remaining() < 6:
                break
            sizes = tuple(sorted(seed["sizes"]))
            # search the seed size tuple and nearby partitions
            size_list = [tuple(seed["sizes"])] + [s for s in compositions_exact(N, 3) if s != tuple(sorted(seed["sizes"]))]
            # unique preserve order of first
            seen = set()
            ordered = []
            for s in [tuple(seed["sizes"])] + list(compositions_exact(N, 3)):
                key = tuple(sorted(s))
                if key not in seen:
                    seen.add(key)
                    ordered.append(s if s == tuple(seed["sizes"]) else key)
            for sizes in ordered:
                if remaining() < 5:
                    break
                tl = min(8.0, max(3.0, remaining() / 12))
                hint = None
                if tuple(sizes) == tuple(seed["sizes"]) or tuple(sorted(sizes)) == tuple(sorted(seed["sizes"])):
                    # only hint if sizes match seed order
                    if tuple(sizes) == tuple(seed["sizes"]):
                        hint = {"a": seed["a"], "win": seed["win"], "cr": seed["cr"]}
                note(f"SOLVE 3-block M={M} N={N} sizes={sizes} family={family} tl={tl:.1f}")
                status, params, dt = solve_block(M, sizes, family, tl, hint=hint)
                attempts.append({"kind": "3-block", "M": M, "N": N, "sizes": list(sizes), "family": family, "status": status, "dt": dt})
                note(f"  -> {status} in {dt:.2f}s")
                if params is not None:
                    rec = pack_block_witness(M, N, sizes, family, params, status, dt, "cpsat_3block")
                    note(f"  bad_lattice={rec['bad_lattice_states']} bad_inputs={rec['bad_inputs']}")
                    if rec["bad_lattice_states"] == 0:
                        path = save_witness(rec)
                        captures.append(rec)
                        note(f"  CAPTURE {path}")
                        break

    # 3) 4-block splits of the bad=1 seeds, then all 4-block size tuples at those N.
    for (M, N), seed in SEEDS_3.items():
        if remaining() < 6:
            break
        # splits first
        split_jobs = []
        for b, s in enumerate(seed["sizes"]):
            for left in range(1, s):
                sh = split_hint_cut(seed, b, left)
                if sh:
                    split_jobs.append(sh)
        # unique size tuples from splits, keep a hint
        hinted = {}
        for sizes, hint in split_jobs:
            hinted.setdefault(tuple(sizes), hint)
        all_sizes = list(hinted.keys()) + [s for s in compositions_exact(N, 4) if s not in hinted and tuple(sorted(s)) not in {tuple(sorted(x)) for x in hinted}]
        # also add canonical partitions
        for s in compositions_exact(N, 4):
            if s not in all_sizes:
                all_sizes.append(s)
        for family in ("cut", "even_cross"):
            captured_here = False
            for sizes in all_sizes:
                if remaining() < 5:
                    break
                tl = min(10.0, max(3.0, remaining() / 10))
                hint = hinted.get(tuple(sizes)) if family == "cut" else None
                note(f"SOLVE 4-block M={M} N={N} sizes={sizes} family={family} tl={tl:.1f}")
                status, params, dt = solve_block(M, tuple(sizes), family, tl, hint=hint)
                attempts.append({"kind": "4-block", "M": M, "N": N, "sizes": list(sizes), "family": family, "status": status, "dt": dt})
                note(f"  -> {status} in {dt:.2f}s")
                if params is not None:
                    rec = pack_block_witness(M, N, tuple(sizes), family, params, status, dt, "cpsat_4block")
                    note(f"  bad_lattice={rec['bad_lattice_states']} bad_inputs={rec['bad_inputs']} degF2={rec.get('deg_F2_q')} degF3={rec.get('deg_F3_P')}")
                    if rec["bad_lattice_states"] == 0:
                        path = save_witness(rec)
                        captures.append(rec)
                        note(f"  CAPTURE {path}")
                        captured_here = True
                        break
            if captured_here:
                # push higher N for this M
                break

    # 4) If M=6 N=8 captured, push N=9,10 unrestricted and 4-block.
    have_m6_n8 = any(c["M"] == 6 and c["N"] == 8 and c.get("bad_inputs", 1) == 0 for c in captures)
    if have_m6_n8:
        for N in (9, 10):
            for family in ("cut", "even_cross"):
                if remaining() < 8:
                    break
                tl = min(35.0, max(8.0, remaining() - 5))
                note(f"SOLVE unrestricted M=6 N={N} family={family} tl={tl:.1f}")
                status, params, dt = solve_unrestricted(6, N, family, tl)
                attempts.append({"kind": "unrestricted", "M": 6, "N": N, "family": family, "status": status, "dt": dt})
                note(f"  -> {status} in {dt:.2f}s")
                if params is not None:
                    rec = pack_unrestricted_witness(6, N, family, params, status, dt, "cpsat_unrestricted")
                    note(f"  bad_inputs={rec['bad_inputs']} degF2={rec.get('deg_F2_q')} degF3={rec.get('deg_F3_P')}")
                    if rec["bad_inputs"] == 0:
                        path = save_witness(rec)
                        captures.append(rec)
                        note(f"  CAPTURE {path}")

    # 5) Unrestricted M=6 N=9 even if N=8 unrestricted failed: 4-block might have succeeded.
    if not any(c["M"] == 6 and c["N"] == 9 and c.get("bad_inputs", 1) == 0 for c in captures):
        if remaining() > 12:
            for family in ("cut", "even_cross"):
                if remaining() < 8:
                    break
                tl = min(25.0, remaining() - 6)
                note(f"SOLVE unrestricted M=6 N=9 family={family} tl={tl:.1f}")
                status, params, dt = solve_unrestricted(6, 9, family, tl)
                attempts.append({"kind": "unrestricted", "M": 6, "N": 9, "family": family, "status": status, "dt": dt})
                note(f"  -> {status} in {dt:.2f}s")
                if params is not None:
                    rec = pack_unrestricted_witness(6, 9, family, params, status, dt, "cpsat_unrestricted")
                    if rec["bad_inputs"] == 0:
                        path = save_witness(rec)
                        captures.append(rec)
                        note(f"  CAPTURE {path}")

    # 6) 5-block at M=6 N=8 if still open.
    if not any(c["M"] == 6 and c["N"] >= 8 and (c.get("bad_inputs", 1) == 0 or c.get("bad_lattice_states", 1) == 0) for c in captures):
        for family in ("cut", "even_cross"):
            for sizes in compositions_exact(8, 5):
                if remaining() < 5:
                    break
                tl = min(8.0, remaining() / 8)
                note(f"SOLVE 5-block M=6 N=8 sizes={sizes} family={family} tl={tl:.1f}")
                status, params, dt = solve_block(6, sizes, family, tl)
                attempts.append({"kind": "5-block", "M": 6, "N": 8, "sizes": list(sizes), "family": family, "status": status, "dt": dt})
                note(f"  -> {status} in {dt:.2f}s")
                if params is not None:
                    rec = pack_block_witness(6, 8, sizes, family, params, status, dt, "cpsat_5block")
                    if rec["bad_lattice_states"] == 0:
                        path = save_witness(rec)
                        captures.append(rec)
                        note(f"  CAPTURE {path}")
                        break

    # 7) Unrestricted M=12 N=14 if time remains.
    if remaining() > 20:
        for family in ("cut", "even_cross"):
            if remaining() < 12:
                break
            tl = min(40.0, remaining() - 8)
            note(f"SOLVE unrestricted M=12 N=14 family={family} tl={tl:.1f}")
            status, params, dt = solve_unrestricted(12, 14, family, tl, force_m6_cut_caps=False)
            attempts.append({"kind": "unrestricted", "M": 12, "N": 14, "family": family, "status": status, "dt": dt})
            note(f"  -> {status} in {dt:.2f}s")
            if params is not None:
                rec = pack_unrestricted_witness(12, 14, family, params, status, dt, "cpsat_unrestricted")
                note(f"  bad_inputs={rec['bad_inputs']}")
                if rec["bad_inputs"] == 0:
                    path = save_witness(rec)
                    captures.append(rec)
                    note(f"  CAPTURE {path}")

    # 8) Push higher N on any M that broke N>M+1 via blocks, using 4-block CP-SAT.
    broken = {}
    for c in captures:
        if c["N"] > c["M"] + 1 and (c.get("bad_inputs", 1) == 0 or c.get("bad_lattice_states", 1) == 0):
            broken[c["M"]] = max(broken.get(c["M"], 0), c["N"])
    push_plan = {6: range(9, 14), 12: range(15, 26), 24: range(27, 49)}
    for M, Ns in push_plan.items():
        if M not in broken:
            continue
        for N in Ns:
            if remaining() < 6:
                break
            got = False
            for family in ("cut", "even_cross"):
                for nb in (4, 5, 3):
                    for sizes in compositions_exact(N, nb):
                        if remaining() < 4:
                            break
                        tl = min(6.0, remaining() / 8)
                        note(f"PUSH {nb}-block M={M} N={N} sizes={sizes} family={family} tl={tl:.1f}")
                        status, params, dt = solve_block(M, sizes, family, tl)
                        attempts.append({"kind": f"{nb}-block-push", "M": M, "N": N, "sizes": list(sizes), "family": family, "status": status, "dt": dt})
                        note(f"  -> {status} in {dt:.2f}s")
                        if params is not None:
                            rec = pack_block_witness(M, N, sizes, family, params, status, dt, f"cpsat_{nb}block_push")
                            if rec["bad_lattice_states"] == 0:
                                path = save_witness(rec)
                                captures.append(rec)
                                note(f"  CAPTURE {path}")
                                got = True
                                break
                    if got:
                        break
                if got:
                    break
            if not got:
                note(f"PUSH M={M} N={N}: no bad=0 capture; stop pushing this M")
                break

    summary = {
        "captures": [
            {
                "id": c["id"],
                "M": c["M"],
                "N": c["N"],
                "family": c["family"],
                "symmetry": c["symmetry"],
                "bad_inputs": c.get("bad_inputs"),
                "bad_lattice_states": c.get("bad_lattice_states"),
                "deg_F2_q": c.get("deg_F2_q"),
                "deg_F3_P": c.get("deg_F3_P"),
            }
            for c in captures
        ],
        "attempts": attempts,
        "log": log,
    }
    os.makedirs(OUTDIR, exist_ok=True)
    with open(os.path.join(OUTDIR, "search_summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    note(f"DONE captures={len(captures)} attempts={len(attempts)}")
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=150.0)
    args = ap.parse_args()
    deadline = time.time() + args.seconds
    run_campaign(deadline)


if __name__ == "__main__":
    main()
