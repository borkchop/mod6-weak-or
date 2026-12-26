"""CP-SAT / exhaustive searches for sparse weak-OR and S-separators."""

from __future__ import annotations

import itertools
import time
from typing import Iterable

from ortools.sat.python import cp_model

from lib import (
    CRT_TABLE,
    allowed_pairs_for_S,
    eval_anf,
    monomials,
    popcount,
)


def _present(mons: list[int], x: int) -> list[int]:
    return [m for m in mons if (x & m) == m]


def solve_weak_or(
    n: int,
    degree: int | None = None,
    max_union: int | None = None,
    max_q: int | None = None,
    max_F: int | None = None,
    minimize: str | None = "union",
    time_limit: float = 30.0,
    workers: int = 8,
    hint_q: dict | None = None,
    hint_F: dict | None = None,
    require_linear_cover: bool = True,
    S: Iterable[int] | None = None,
    forced_zero_weight: int | None = None,
    nonzero_below_weight: int | None = None,
    allow_constant: bool = False,
) -> dict:
    """Search for a Boolean (q, F) pair.

    Default: weak-OR on the full cube, zero constant.
    If forced_zero_weight = w and nonzero_below_weight = w, this is a layer
    separator: P vanishes on weight w and is nonzero on every smaller weight.
    """
    mons = monomials(n, degree=degree, constant=allow_constant)
    model = cp_model.CpModel()
    qv = {m: model.NewBoolVar(f"q{m}") for m in mons}
    fv = {m: model.NewIntVar(0, 2, f"f{m}") for m in mons}
    fpos = {m: model.NewBoolVar(f"fp{m}") for m in mons}
    used = {m: model.NewBoolVar(f"u{m}") for m in mons}
    for m in mons:
        model.Add(fv[m] >= 1).OnlyEnforceIf(fpos[m])
        model.Add(fv[m] == 0).OnlyEnforceIf(fpos[m].Not())
        model.Add(used[m] >= qv[m])
        model.Add(used[m] >= fpos[m])
        model.Add(used[m] <= qv[m] + fpos[m])

    if require_linear_cover and not allow_constant:
        for i in range(n):
            bit = 1 << i
            if bit in used:
                model.Add(used[bit] == 1)

    allowed = allowed_pairs_for_S(S) if S is not None else None

    domain = []
    for x in range(1 << n):
        wt = popcount(x)
        if forced_zero_weight is None and nonzero_below_weight is None:
            if x == 0:
                continue
            domain.append(("cover", x))
        else:
            if nonzero_below_weight is not None and wt < nonzero_below_weight:
                domain.append(("cover", x))
            elif forced_zero_weight is not None and wt == forced_zero_weight:
                domain.append(("zero", x))

    for kind, x in domain:
        present = _present(mons, x)
        qx = model.NewBoolVar(f"qx{x}")
        if present:
            model.AddBoolXOr([qv[m] for m in present] + [qx.Not()])
        else:
            model.Add(qx == 0)
        fx = model.NewIntVar(0, 2, f"fx{x}")
        if present:
            k = model.NewIntVar(0, max(1, len(present)), f"k{x}")
            model.Add(sum(fv[m] for m in present) == fx + 3 * k)
        else:
            model.Add(fx == 0)
        fnz = model.NewBoolVar(f"fnz{x}")
        model.Add(fx >= 1).OnlyEnforceIf(fnz)
        model.Add(fx == 0).OnlyEnforceIf(fnz.Not())
        if kind == "cover":
            model.AddBoolOr([qx, fnz])
            if allowed is not None:
                # Encode (qx, fx) in allowed pairs. fx is 0,1,2 and qx is 0,1.
                pair_ok = []
                for aq, af in allowed:
                    b = model.NewBoolVar(f"pair{x}_{aq}_{af}")
                    model.Add(qx == aq).OnlyEnforceIf(b)
                    model.Add(fx == af).OnlyEnforceIf(b)
                    pair_ok.append(b)
                model.AddBoolOr(pair_ok)
        else:
            model.Add(qx == 0)
            model.Add(fx == 0)

    union_sum = sum(used[m] for m in mons)
    q_sum = sum(qv[m] for m in mons)
    f_sum = sum(fpos[m] for m in mons)
    if max_union is not None:
        model.Add(union_sum <= max_union)
    if max_q is not None:
        model.Add(q_sum <= max_q)
    if max_F is not None:
        model.Add(f_sum <= max_F)

    if minimize == "union":
        model.Minimize(union_sum)
    elif minimize == "max":
        t = model.NewIntVar(0, len(mons), "tmax")
        model.Add(q_sum <= t)
        model.Add(f_sum <= t)
        model.Minimize(t)
    elif minimize == "q_then_F":
        model.Minimize(q_sum * (len(mons) + 1) + f_sum)
    elif minimize is None:
        pass
    else:
        raise ValueError(minimize)

    if hint_q is not None or hint_F is not None:
        hq = hint_q or {}
        hf = hint_F or {}
        for m in mons:
            model.AddHint(qv[m], 1 if hq.get(m, 0) else 0)
            model.AddHint(fv[m], int(hf.get(m, 0)))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = 59
    t0 = time.time()
    status = solver.Solve(model)
    elapsed = time.time() - t0
    name = solver.StatusName(status)
    rec = {
        "n": n,
        "degree": degree,
        "status": name,
        "elapsed_s": round(elapsed, 3),
        "minimize": minimize,
        "S": None if S is None else list(S),
        "allow_constant": allow_constant,
        "forced_zero_weight": forced_zero_weight,
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        q = {m: int(solver.Value(qv[m])) for m in mons if solver.Value(qv[m])}
        f = {m: int(solver.Value(fv[m])) for m in mons if solver.Value(fv[m])}
        rec["q"] = {str(k): v for k, v in q.items()}
        rec["F"] = {str(k): v for k, v in f.items()}
        rec["n_q"] = sum(1 for v in q.values() if v)
        rec["n_F"] = sum(1 for v in f.values() if v)
        rec["n_union"] = len(set(q) | set(f))
        rec["n_max"] = max(rec["n_q"], rec["n_F"])
        rec["objective"] = int(solver.ObjectiveValue()) if minimize else None
        rec["best_bound"] = float(solver.BestObjectiveBound()) if minimize else None
    else:
        rec["q"] = None
        rec["F"] = None
    return rec


def decide_union_at_most(n: int, s: int, degree: int | None, time_limit: float) -> dict:
    return solve_weak_or(
        n,
        degree=degree,
        max_union=s,
        minimize=None,
        time_limit=time_limit,
        require_linear_cover=True,
    )


def exact_min_union(n: int, degree: int | None, time_limit: float) -> dict:
    return solve_weak_or(n, degree=degree, minimize="union", time_limit=time_limit)


def univariate_s_decoder_sparsity(S: tuple[int, ...], max_degree: int = 24) -> dict:
    """Minimum monomial count of a univariate S-decoding polynomial over C.

    P(gamma^s) = 0 for s in S, P(1) = 1, gamma = exp(2 pi i / 6).
    Search is exhaustive for sparsity 1..3 and degree <= max_degree, then
    records the trivial |S|+1 construction.
    """
    import cmath
    import math

    gamma = cmath.exp(2j * math.pi / 6)
    roots = [gamma ** s for s in S]

    def eval_poly(coeffs: dict[int, complex], z: complex) -> complex:
        return sum(c * (z ** k) for k, c in coeffs.items())

    # Trivial product polynomial, expanded.
    # P(z) = prod (z - r) / prod (1 - r)
    trivial_deg = len(S)
    # sparsity at most trivial_deg+1

    found = None
    # sparsity 1 impossible: c z^k vanishes at a root of unity only if c=0.
    # sparsity 2: a z^i + b z^j. Scale so leading 1: z^j (z^{i-j} + c) after factor.
    for sparsity in (2, 3):
        for deg in range(1, max_degree + 1):
            for exps in itertools.combinations(range(deg + 1), sparsity):
                # Solve for coefficients with P(1)=1 and P(roots)=0, least squares / exact.
                # Unknowns: sparsity complex coeffs. Conditions: P(1)=1, P(r)=0 for r in roots.
                # Use linear algebra over C.
                import numpy as np

                rows = []
                rhs = []
                rows.append([1 ** k for k in exps])
                rhs.append(1)
                for r in roots:
                    rows.append([r ** k for k in exps])
                    rhs.append(0)
                A = np.array(rows, dtype=np.complex128)
                b = np.array(rhs, dtype=np.complex128)
                try:
                    coef, *_ = np.linalg.lstsq(A, b, rcond=None)
                except np.linalg.LinAlgError:
                    continue
                if np.linalg.norm(A @ coef - b) > 1e-8:
                    continue
                if np.any(np.abs(coef) < 1e-8):
                    continue
                # Verify
                ok = abs(sum(coef[t] * (1 ** exps[t]) for t in range(sparsity)) - 1) < 1e-7
                for r in roots:
                    val = sum(coef[t] * (r ** exps[t]) for t in range(sparsity))
                    if abs(val) > 1e-7:
                        ok = False
                if ok:
                    found = {
                        "sparsity": sparsity,
                        "exponents": list(exps),
                        "degree": max(exps),
                    }
                    break
            if found:
                break
        if found:
            break

    return {
        "S": list(S),
        "trivial_degree": trivial_deg,
        "trivial_sparsity_cap": trivial_deg + 1,
        "found": found,
        "min_sparsity_upper": found["sparsity"] if found else trivial_deg + 1,
        "searched_degree": max_degree,
    }


def pair_from_record(rec: dict) -> tuple[dict[int, int], dict[int, int]]:
    q = {int(k): int(v) for k, v in rec["q"].items()}
    f = {int(k): int(v) for k, v in rec["F"].items()}
    return q, f
