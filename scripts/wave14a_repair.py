#!/usr/bin/env python3
"""Partial-column SAT / CP-SAT / Z3 repair for Wave 14A f_12 codes.

Freeze s-k columns of a near-miss generator and solve for the remaining k
columns so that every nonzero message has weight not divisible by 12.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import signal
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

MOD = 12


def rank_columns(cols: Sequence[int], N: int) -> int:
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    rnk = 0
    s = len(cols)
    for bit in range(s - 1, -1, -1):
        piv = None
        for i in range(rnk, N):
            if (rows[i] >> bit) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(N):
            if i != rnk and ((rows[i] >> bit) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
        if rnk == N:
            break
    return rnk


def weights_and_bad(N: int, cols: Sequence[int]) -> Tuple[List[int], int]:
    s = len(cols)
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    wt = [0] * (1 << N)
    cw = 0
    prev = 0
    bad = 0
    for i in range(1, 1 << N):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = g
        w = cw.bit_count()
        wt[g] = w
        if w % MOD == 0:
            bad += 1
    return wt, bad


def frozen_weights(N: int, frozen: Sequence[int]) -> List[int]:
    wt, _ = weights_and_bad(N, frozen) if frozen else ([0] * (1 << N), 0)
    if not frozen:
        return [0] * (1 << N)
    return wt


def bad_messages(N: int, cols: Sequence[int]) -> List[int]:
    wt, _ = weights_and_bad(N, cols)
    return [m for m in range(1, 1 << N) if wt[m] % MOD == 0]


def choose_free_sets(N: int, cols: Sequence[int], k: int, nsets: int) -> List[List[int]]:
    s = len(cols)
    bads = bad_messages(N, cols)
    scores = [0] * s
    for m in bads:
        for j, c in enumerate(cols):
            if bin(m & c).count("1") & 1:
                scores[j] += 2
            else:
                scores[j] += 1
    order = sorted(range(s), key=lambda j: (-scores[j], j))
    sets: List[List[int]] = []
    sets.append(sorted(order[:k]))
    # last k columns
    sets.append(list(range(s - k, s)))
    # first k
    sets.append(list(range(k)))
    # mix: half high-score, half tail
    mix = order[: k // 2] + list(range(s - (k - k // 2), s))
    mix = sorted(set(mix))[:k]
    if len(mix) == k:
        sets.append(mix)
    rng_state = 0xC0FFEE
    seen = {tuple(x) for x in sets}
    while len(sets) < nsets:
        rng_state = (1103515245 * rng_state + 12345) & 0x7FFFFFFF
        pick = list(range(s))
        # Fisher-Yates with LCG
        for i in range(s - 1, 0, -1):
            rng_state = (1103515245 * rng_state + 12345) & 0x7FFFFFFF
            j = rng_state % (i + 1)
            pick[i], pick[j] = pick[j], pick[i]
        cand = tuple(sorted(pick[:k]))
        if cand not in seen:
            seen.add(cand)
            sets.append(list(cand))
    # unique
    out = []
    seen2 = set()
    for st in sets:
        t = tuple(sorted(st))
        if len(t) == k and t not in seen2:
            seen2.add(t)
            out.append(list(t))
    return out[:nsets]


class Timeout(Exception):
    pass


def _alarm_handler(signum, frame):
    raise Timeout()


def solve_cadical(N: int, frozen_cols: Sequence[int], k: int, timeout_s: float,
                  solver_name: str = "cadical") -> Optional[List[int]]:
    from pysat.formula import CNF, IDPool
    from pysat.solvers import Cadical195, Kissat404, Glucose4

    s_f = len(frozen_cols)
    s = s_f + k
    fw = frozen_weights(N, frozen_cols)
    pool = IDPool()
    cnf = CNF()

    def xvar(j: int, r: int) -> int:
        return pool.id(("x", j, r))

    def pvar(m: int, j: int) -> int:
        return pool.id(("p", m, j))

    # nonzero free columns
    for j in range(k):
        cnf.append([xvar(j, r) for r in range(N)])

    # p[m,j] = parity of <m, col_j>
    for j in range(k):
        for m in range(1, 1 << N):
            bits = [xvar(j, r) for r in range(N) if (m >> r) & 1]
            p = pvar(m, j)
            if len(bits) == 1:
                # p <=> bits[0]
                b = bits[0]
                cnf.append([-p, b])
                cnf.append([p, -b])
            else:
                # chain XOR
                prev = bits[0]
                for t, b in enumerate(bits[1:], start=1):
                    out = p if t == len(bits) - 1 else pool.id(("xor", m, j, t))
                    # out = prev XOR b
                    cnf.append([-prev, -b, -out])
                    cnf.append([prev, b, -out])
                    cnf.append([prev, -b, out])
                    cnf.append([-prev, b, out])
                    prev = out

    multiples = [t for t in range(0, s + 1) if t % MOD == 0]
    for m in range(1, 1 << N):
        f = fw[m]
        # free contribution in 0..k; skip if cannot reach a multiple
        reachable = False
        forbidden_sums = []
        for add in range(k + 1):
            tot = f + add
            if tot % MOD == 0:
                reachable = True
                forbidden_sums.append(add)
        if not reachable:
            continue
        ps = [pvar(m, j) for j in range(k)]
        for add in forbidden_sums:
            # forbid popcount(ps) == add by blocking every combination
            for comb in itertools.combinations(range(k), add):
                clause = []
                cset = set(comb)
                for j in range(k):
                    clause.append(-ps[j] if j in cset else ps[j])
                cnf.append(clause)

    Solver = {"cadical": Cadical195, "kissat": Kissat404, "glucose": Glucose4}[solver_name]
    solver = Solver(bootstrap_with=cnf.clauses)
    signal.signal(signal.SIGALRM, _alarm_handler)
    # alarm only supports integer seconds
    signal.alarm(max(1, int(timeout_s)))
    try:
        sat = solver.solve()
    except Timeout:
        solver.delete()
        signal.alarm(0)
        return None
    signal.alarm(0)
    if not sat:
        solver.delete()
        return None
    model = set(solver.get_model())
    solver.delete()
    free = []
    for j in range(k):
        c = 0
        for r in range(N):
            if xvar(j, r) in model:
                c |= 1 << r
        if c == 0:
            c = 1
        free.append(c)
    return free


def solve_cpsat(N: int, frozen_cols: Sequence[int], k: int, timeout_s: float) -> Optional[List[int]]:
    from ortools.sat.python import cp_model

    fw = frozen_weights(N, frozen_cols)
    s = len(frozen_cols) + k
    model = cp_model.CpModel()
    x = [[model.new_bool_var(f"x{j}_{r}") for r in range(N)] for j in range(k)]
    for j in range(k):
        model.add(sum(x[j][r] for r in range(N)) >= 1)
    p = [[model.new_bool_var(f"p{m}_{j}") for j in range(k)] for m in range(1 << N)]
    for j in range(k):
        for m in range(1, 1 << N):
            bits = [x[j][r] for r in range(N) if (m >> r) & 1]
            # p == XOR(bits): XOR(p.Not(), bits) == True  (odd count)
            model.add_bool_xor([p[m][j].Not()] + bits)
    multiples_forbidden = True
    for m in range(1, 1 << N):
        f = fw[m]
        reachable = any((f + add) % MOD == 0 for add in range(k + 1))
        if not reachable:
            continue
        sm = sum(p[m][j] for j in range(k))
        for tot in range(0, s + 1):
            if tot % MOD == 0:
                model.add(sm != tot - f)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(timeout_s)
    solver.parameters.num_search_workers = 4
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    free = []
    for j in range(k):
        c = 0
        for r in range(N):
            if solver.value(x[j][r]):
                c |= 1 << r
        free.append(c if c else 1)
    return free


def solve_z3(N: int, frozen_cols: Sequence[int], k: int, timeout_s: float) -> Optional[List[int]]:
    import z3

    fw = frozen_weights(N, frozen_cols)
    s = len(frozen_cols) + k
    x = [[z3.Bool(f"x{j}_{r}") for r in range(N)] for j in range(k)]
    solver = z3.Solver()
    solver.set("timeout", int(timeout_s * 1000))
    for j in range(k):
        solver.add(z3.Or(x[j]))
    p = [[z3.Bool(f"p{m}_{j}") for j in range(k)] for m in range(1 << N)]
    for j in range(k):
        for m in range(1, 1 << N):
            bits = [x[j][r] for r in range(N) if (m >> r) & 1]
            acc = bits[0]
            for b in bits[1:]:
                acc = z3.Xor(acc, b)
            solver.add(p[m][j] == acc)
    for m in range(1, 1 << N):
        f = fw[m]
        if not any((f + add) % MOD == 0 for add in range(k + 1)):
            continue
        sm = z3.Sum([z3.If(p[m][j], 1, 0) for j in range(k)])
        for tot in range(0, s + 1):
            if tot % MOD == 0:
                solver.add(sm != tot - f)
    res = solver.check()
    if res != z3.sat:
        return None
    md = solver.model()
    free = []
    for j in range(k):
        c = 0
        for r in range(N):
            if z3.is_true(md.evaluate(x[j][r], model_completion=True)):
                c |= 1 << r
        free.append(c if c else 1)
    return free


def assemble(cols: Sequence[int], free_idx: Sequence[int], free_vals: Sequence[int]) -> List[int]:
    out = list(cols)
    for j, v in zip(free_idx, free_vals):
        out[j] = v
    return out


def repair_seed(N: int, cols: List[int], ks: Sequence[int], nsets: int,
                timeout_s: float, engines: Sequence[str]) -> Dict:
    s = len(cols)
    wt, bad = weights_and_bad(N, cols)
    report = {
        "N": N,
        "s": s,
        "start_bad": bad,
        "attempts": [],
        "found": False,
        "columns": None,
    }
    if bad == 0 and rank_columns(cols, N) == N:
        report["found"] = True
        report["columns"] = cols
        return report
    t0 = time.time()
    for k in ks:
        if k <= 0 or k >= s:
            continue
        for free_idx in choose_free_sets(N, cols, k, nsets):
            frozen = [cols[j] for j in range(s) if j not in set(free_idx)]
            for eng in engines:
                left = timeout_s - (time.time() - t0)
                if left < 1.0:
                    report["stopped"] = "timeout"
                    return report
                slice_t = min(left, max(2.0, timeout_s / max(1, len(ks) * nsets * len(engines))))
                free_vals = None
                err = None
                try:
                    if eng == "cadical":
                        free_vals = solve_cadical(N, frozen, k, slice_t, "cadical")
                    elif eng == "kissat":
                        free_vals = solve_cadical(N, frozen, k, slice_t, "kissat")
                    elif eng == "cpsat":
                        free_vals = solve_cpsat(N, frozen, k, slice_t)
                    elif eng == "z3":
                        free_vals = solve_z3(N, frozen, k, slice_t)
                except Exception as e:
                    err = str(e)
                attempt = {
                    "k": k,
                    "free_idx": free_idx,
                    "engine": eng,
                    "slice_s": slice_t,
                    "error": err,
                    "sat": free_vals is not None,
                }
                if free_vals is not None:
                    new_cols = assemble(cols, free_idx, free_vals)
                    _, nbad = weights_and_bad(N, new_cols)
                    rnk = rank_columns(new_cols, N)
                    attempt["bad"] = nbad
                    attempt["rank"] = rnk
                    if nbad == 0 and rnk == N:
                        report["found"] = True
                        report["columns"] = new_cols
                        report["attempts"].append(attempt)
                        return report
                report["attempts"].append(attempt)
    return report


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed-json", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--ks", default="4,5,6,8")
    ap.add_argument("--nsets", type=int, default=3)
    ap.add_argument("--timeout", type=float, default=150.0)
    ap.add_argument("--engines", default="cadical,cpsat,z3")
    args = ap.parse_args()
    with open(args.seed_json) as f:
        seed = json.load(f)
    N = int(seed["N"])
    cols = [int(c) for c in seed["columns"]]
    ks = [int(x) for x in args.ks.split(",") if x]
    engines = [e.strip() for e in args.engines.split(",") if e.strip()]
    t0 = time.time()
    report = repair_seed(N, cols, ks, args.nsets, args.timeout, engines)
    report["elapsed_s"] = time.time() - t0
    report["seed_name"] = seed.get("name")
    with open(args.out, "w") as f:
        json.dump(report, f, indent=2)
    print(json.dumps({k: report[k] for k in ("N", "s", "start_bad", "found", "elapsed_s")}))
    if report["found"]:
        print("FOUND", " ".join(f"{c:x}" for c in report["columns"]))
        return 0
    print("NOT_FOUND attempts", len(report["attempts"]))
    return 2


if __name__ == "__main__":
    sys.exit(main())
