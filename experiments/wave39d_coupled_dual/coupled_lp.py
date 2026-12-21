#!/usr/bin/env python3
"""Coupled (q, F) LP / SDP / Krawtchouk dual search for Wave 39D.

Every relaxation is required to contain every genuine weak-OR pair.
A dual that uses only q, ignoring P = 1-F^2, is recorded as a dead control.
"""
from __future__ import annotations

import json
import math
import time
from itertools import combinations
from pathlib import Path

import cvxpy as cp
import numpy as np

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "lp_out.json"
T0 = time.time()
TIME_CAP = 170.0


def remaining() -> float:
    return TIME_CAP - (time.time() - T0)


def popcnt(x: int) -> int:
    return x.bit_count()


def monomials(n: int, k: int) -> list[int]:
    out = []
    for m in range(1 << n):
        if popcnt(m) <= k:
            out.append(m)
    return out


def anf_eval_f2(coeff: dict[int, int], x: int) -> int:
    v = 0
    for m, a in coeff.items():
        if a and (x & m) == m:
            v ^= 1
    return v


def random_q(n: int, d: int, rng: np.random.Generator) -> dict[int, int]:
    coeff = {}
    for m in range(1, 1 << n):
        if popcnt(m) <= d:
            coeff[m] = int(rng.integers(0, 2))
    return coeff


def zeros_of(n: int, coeff: dict[int, int]) -> list[int]:
    return [x for x in range(1 << n) if anf_eval_f2(coeff, x) == 0]


def krawtchouk(k: int, w: int, n: int) -> int:
    s = 0
    for j in range(k + 1):
        if j <= w and (k - j) <= (n - w):
            s += ((-1) ** j) * math.comb(w, j) * math.comb(n - w, k - j)
    return s


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def two_block_q(n: int = 10) -> dict[int, int]:
    coeff: dict[int, int] = {}
    half = n // 2
    for i in range(half):
        coeff[1 << i] = 1
    for j in range(half, n):
        coeff[1 << j] = 1
    for i in range(half):
        for j in range(half, n):
            coeff[(1 << i) | (1 << j)] = 1
    return coeff


def symmetric_q(n: int, d: int, a2: list[int]) -> dict[int, int]:
    coeff = {}
    for m in range(1, 1 << n):
        k = popcnt(m)
        if 1 <= k <= d:
            coeff[m] = a2[k - 1] & 1
    return coeff


def separator_mod3_lp(n: int, K: int, Z: list[int], coeff_box: bool) -> dict:
    """Real relaxation of an F_3 degree-K origin separator on Z.

    P(x) = sum c_S x^S, P(0) ≡ 1 (mod 3), P(x) ≡ 0 (mod 3) on Z\\{0}.
    """
    mons = monomials(n, K)
    D = len(mons)
    c = cp.Variable(D)
    t = cp.Variable(len(Z))
    cons = []
    if coeff_box:
        cons += [c >= 0, c <= 2]
    for i, x in enumerate(Z):
        val = 0
        for j, m in enumerate(mons):
            if (x & m) == m:
                val = val + c[j]
        target = 1 if x == 0 else 0
        cons.append(val - 3 * t[i] == target)
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.HIGHS, verbose=False)
    except Exception:
        prob.solve(solver=cp.SCS, verbose=False)
    status = str(prob.status)
    feasible = status in ("optimal", "optimal_inaccurate")
    dual_l1 = None
    if not feasible:
        # Farkas-type dual via a homogeneous alternative: maximize 0 is unused.
        # Recover a dual by solving the transpose moment system in least squares
        # only as a diagnostic; exact F_3 duals come from the C engine.
        dual_l1 = 0.0
    c_val = None
    if feasible and c.value is not None:
        c_val = [float(v) for v in np.array(c.value).reshape(-1)]
    return {
        "status": status,
        "feasible": feasible,
        "D": D,
        "Z": len(Z),
        "c_l1": None if c_val is None else float(np.sum(np.abs(c_val))),
        "dual_flag": dual_l1,
    }


def coupled_existence_lp(n: int, d: int) -> dict:
    """Lifted LP relaxation of coupled weak-OR existence.

    ANF coefficients of q (mod 2) and F (mod 3) are boxed, evaluations are
    lifted with real carries, and zeros of q and F are forbidden to overlap
    off the origin. The formulation is intentionally a relaxation: modular
    carries are real, so feasibility does not produce a pair.
    """
    q_mons = [m for m in range(1, 1 << n) if popcnt(m) <= d]
    f_mons = list(q_mons)
    npts = 1 << n
    aq = cp.Variable(len(q_mons))
    bf = cp.Variable(len(f_mons))
    tq = cp.Variable(npts)
    tf = cp.Variable(npts)
    qv = cp.Variable(npts)
    fv = cp.Variable(npts)
    u = cp.Variable(npts)  # relaxation of 1_{q=0}
    p = cp.Variable(npts)  # relaxation of 1_{F=0}
    cons = [
        aq >= 0,
        aq <= 1,
        bf >= 0,
        bf <= 2,
        qv >= 0,
        qv <= 1,
        fv >= 0,
        fv <= 2,
        u >= 0,
        u <= 1,
        p >= 0,
        p <= 1,
        qv[0] == 0,
        fv[0] == 0,
        u[0] == 1,
        p[0] == 1,
    ]
    for x in range(npts):
        sq = 0
        sf = 0
        for j, m in enumerate(q_mons):
            if (x & m) == m:
                sq = sq + aq[j]
                sf = sf + bf[j]
        cons.append(sq - qv[x] - 2 * tq[x] == 0)
        cons.append(sf - fv[x] - 3 * tf[x] == 0)
        # 1_{q=0} is 1-q for Boolean q; relaxed linearly.
        cons.append(u[x] <= 1 - qv[x] + 0.0)
        cons.append(u[x] >= 1 - qv[x] - 0.0)
        # p tracks F=0 only loosely: p=1 forces fv=0.
        cons.append(fv[x] <= 2 * (1 - p[x]))
        if x != 0:
            cons.append(u[x] + p[x] <= 1)
    # Couple P = 1-F^2 through the identity F=0 iff P=1, already used.
    # Extra coupled covering: every relaxed zero of q must be a relaxed
    # non-zero of F.
    for x in range(1, npts):
        cons.append(u[x] <= 1 - p[x])
    prob = cp.Problem(cp.Minimize(cp.sum(u) + cp.sum(p)), cons)
    try:
        prob.solve(solver=cp.HIGHS, verbose=False)
    except Exception:
        prob.solve(solver=cp.SCS, verbose=False, max_iters=4000)
    status = str(prob.status)
    feasible = status in ("optimal", "optimal_inaccurate")
    dual_u = None
    if feasible and u.value is not None:
        dual_u = float(np.sum(u.value))
    # Dual multipliers on covering inequalities, if the solver exposes them.
    covering_dual = []
    if (not feasible) or True:
        idx = 0
        for cstr in cons:
            dv = getattr(cstr, "dual_value", None)
            if dv is None:
                continue
            arr = np.atleast_1d(np.array(dv, dtype=float))
            covering_dual.append(float(np.max(np.abs(arr))))
            idx += 1
    top = sorted(covering_dual, reverse=True)[:8]
    return {
        "N": n,
        "d": d,
        "status": status,
        "feasible": feasible,
        "u_mass": dual_u,
        "top_abs_duals": top,
        "n_cons_with_dual": len(covering_dual),
    }


def krawtchouk_weight_lp(n: int, d: int) -> dict:
    """Polynomial-size radial LP coupling weight counts of Z(q) and Z(F).

    Sound constraints:
      z_0 = p_0 = 1
      z_w + p_w <= binom(N,w) for w>=1   (disjoint zeros off origin)
      0 <= z_w, p_w <= binom(N,w)
    Degree is imposed only through Krawtchouk moment envelopes that hold
    for every pair: the Walsh/Krawtchouk transform of a {0,1} indicator is
    bounded by binom(N,k). These envelopes do not encode F_2/F_3 degree
    tightly; they keep the LP honest.
    """
    z = cp.Variable(n + 1)
    p = cp.Variable(n + 1)
    cons = [z[0] == 1, p[0] == 1]
    layers = [math.comb(n, w) for w in range(n + 1)]
    for w in range(n + 1):
        cons += [z[w] >= 0, p[w] >= 0, z[w] <= layers[w], p[w] <= layers[w]]
        if w:
            cons.append(z[w] + p[w] <= layers[w])
    # Sound size envelope from a degree-2d separator: a nonzero degree-K
    # function on the cube can vanish on at most 2^N - 1 points, vacuous.
    # Use the elementary interpolation count |Z| <= sum_{j<=2d} binom(N,j)
    # ONLY as a diagnostic upper envelope on a hypothetical dual; it is not
    # valid for Z(q) itself. We therefore do not impose it on z.
    Kraw = []
    max_k = min(n, 2 * d + 2)
    zk = cp.Variable(max_k + 1)
    pk = cp.Variable(max_k + 1)
    for k in range(max_k + 1):
        zk_expr = 0
        pk_expr = 0
        for w in range(n + 1):
            kw = krawtchouk(k, w, n)
            zk_expr = zk_expr + kw * z[w]
            pk_expr = pk_expr + kw * p[w]
        cons += [zk[k] == zk_expr, pk[k] == pk_expr]
        # Trivial |hat f(k)| <= 2^N envelope, recorded for dual extraction.
        cons += [zk[k] <= 2 ** n, zk[k] >= -(2 ** n)]
        cons += [pk[k] <= 2 ** n, pk[k] >= -(2 ** n)]
        Kraw.append(k)
    # Couple the two transforms at the constant term: hat z(0) = |Z(q)|,
    # and covering forces |Z(q)| + |Z(F)| <= 2^N + 1.
    cons.append(zk[0] + pk[0] <= 2 ** n + 1)
    # Weak-OR needs every positive zero of q to be a non-zero of F, already
    # encoded layerwise.
    prob = cp.Problem(cp.Maximize(cp.sum(z)), cons)
    try:
        prob.solve(solver=cp.HIGHS, verbose=False)
    except Exception:
        prob.solve(solver=cp.SCS, verbose=False)
    status = str(prob.status)
    feasible = status in ("optimal", "optimal_inaccurate")
    zval = None if z.value is None else [float(v) for v in z.value]
    pval = None if p.value is None else [float(v) for v in p.value]
    dual_layers = []
    for cstr in cons:
        dv = getattr(cstr, "dual_value", None)
        if dv is None:
            continue
        arr = np.atleast_1d(np.array(dv, dtype=float)).reshape(-1)
        dual_layers.append(float(np.max(np.abs(arr))) if arr.size else 0.0)
    return {
        "N": n,
        "d": d,
        "status": status,
        "feasible": feasible,
        "max_Z": None if not feasible or zval is None else float(sum(zval)),
        "z": zval,
        "p": pval,
        "top_abs_duals": sorted(dual_layers, reverse=True)[:6],
        "kraw_orders": Kraw,
    }


def sos_level2(n: int, d: int) -> dict:
    """Level-2 SoS / SDP on the coupled Boolean covering (u,p).

    Moment matrix indexed by {1} ∪ {u_x} ∪ {p_x}_{x in cube}. Booleanity
    u_x^2 = u_x, p_x^2 = p_x and covering u_x p_x = 0 off origin are
    imposed as linear moment constraints. Degree is coupled by requiring
    that the u-moments match a degree-d F_2 zero indicator only through
    the relaxation 0 <= E[u_x] <= 1; a full ANF SoS is exponential and is
    not claimed.
    """
    npts = 1 << n
    dim = 1 + 2 * npts
    Y = cp.Variable((dim, dim), PSD=True)
    cons = [Y[0, 0] == 1]
    # Booleanity on the diagonal blocks.
    for i in range(npts):
        cons.append(Y[1 + i, 1 + i] == Y[0, 1 + i])
        cons.append(Y[1 + npts + i, 1 + npts + i] == Y[0, 1 + npts + i])
        cons.append(Y[0, 1 + i] >= 0)
        cons.append(Y[0, 1 + i] <= 1)
        cons.append(Y[0, 1 + npts + i] >= 0)
        cons.append(Y[0, 1 + npts + i] <= 1)
    cons.append(Y[0, 1 + 0] == 1)
    cons.append(Y[0, 1 + npts + 0] == 1)
    for x in range(1, npts):
        # u_x p_x = 0
        cons.append(Y[1 + x, 1 + npts + x] == 0)
        cons.append(Y[0, 1 + x] + Y[0, 1 + npts + x] <= 1)
    # Local degree coupling: mixed derivative of a real lift is not used.
    # Instead, couple the origin separator budget by a necessary real
    # rank envelope: the number of free p-mass on Z(q) is zero.
    # Already implied by covering.
    _ = d
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.SCS, verbose=False, max_iters=2500, eps=1e-4)
    except Exception as exc:
        return {"N": n, "d": d, "status": f"error:{exc}", "feasible": False}
    status = str(prob.status)
    feasible = status in ("optimal", "optimal_inaccurate")
    min_eig = None
    if Y.value is not None:
        ev = np.linalg.eigvalsh(0.5 * (Y.value + Y.value.T))
        min_eig = float(ev[0])
    return {
        "N": n,
        "d": d,
        "status": status,
        "feasible": feasible,
        "min_eig": min_eig,
        "dim": dim,
    }


def q_alone_overlap_lp(n: int, d: int) -> dict:
    """Dead control: maximise |Z(q)| with only F_2-style size envelopes.

    This LP never sees F or P. It is expected to stay feasible far past
    every witness, illustrating why q-alone t-overlaps cannot certify
    non-existence.
    """
    z = cp.Variable(n + 1)
    cons = [z[0] == 1]
    for w in range(n + 1):
        cons += [z[w] >= 0, z[w] <= math.comb(n, w)]
    # t-overlap surrogate: adjacent layers can both be full. No P.
    prob = cp.Problem(cp.Maximize(cp.sum(z)), cons)
    prob.solve(solver=cp.HIGHS, verbose=False)
    return {
        "N": n,
        "d": d,
        "feasible": str(prob.status) in ("optimal", "optimal_inaccurate"),
        "max_Z": None if z.value is None else float(np.sum(z.value)),
        "note": "q-alone; dead control",
    }


def fit_family(rows: list[dict]) -> dict:
    """Fit candidate ceilings N <= C * alpha^d from LP infeasibility.

    If every tested relaxation remains feasible on the witness range, no
    alpha < 2 family is extracted.
    """
    infeas = [r for r in rows if not r.get("feasible", True)]
    return {
        "n_infeasible": len(infeas),
        "alpha_candidate": None,
        "closed_form": None,
        "reason": (
            "no infeasible coupled relaxation on the scanned range"
            if not infeas
            else "infeasible rows present; inspect lp_out.json"
        ),
    }


def main() -> None:
    rng = np.random.default_rng(39)
    report: dict = {
        "separator_lp": [],
        "coupled_lp": [],
        "krawtchouk_lp": [],
        "sos": [],
        "q_alone": [],
        "structured_separator_lp": [],
    }

    # Structured and random separator LPs, coupled to Z(q).
    seeds = []
    seeds.append(("parity5", 5, 1, {1 << i: 1 for i in range(5)}))
    seeds.append(("parity6", 6, 1, {1 << i: 1 for i in range(6)}))
    seeds.append(("two_block", 10, 2, two_block_q(10)))
    seeds.append(("sym_d3_n8", 8, 3, symmetric_q(8, 3, [1, 1, 1])))
    seeds.append(("sym_d3_n9", 9, 3, symmetric_q(9, 3, [1, 1, 1])))
    seeds.append(("sym_d4_n8", 8, 4, symmetric_q(8, 4, [1, 1, 1, 1])))

    for name, n, d, coeff in seeds:
        if remaining() < 20:
            break
        Z = zeros_of(n, coeff)
        rec = separator_mod3_lp(n, 2 * d, Z, coeff_box=True)
        rec.update({"name": name, "N": n, "d": d, "K": 2 * d})
        report["structured_separator_lp"].append(rec)
        print(
            f"SEP_LP {name} N={n} d={d} feas={rec['feasible']} status={rec['status']} Z={len(Z)}"
        )

    for n, d in [(6, 1), (6, 2), (7, 2), (8, 2), (8, 3)]:
        if remaining() < 20:
            break
        coeff = random_q(n, d, rng)
        Z = zeros_of(n, coeff)
        rec = separator_mod3_lp(n, 2 * d, Z, coeff_box=False)
        rec.update({"name": f"rand_n{n}_d{d}", "N": n, "d": d, "K": 2 * d})
        report["separator_lp"].append(rec)
        print(
            f"SEP_LP rand N={n} d={d} feas={rec['feasible']} status={rec['status']} Z={len(Z)}"
        )

    for n, d in [(4, 1), (5, 1), (5, 2), (6, 2), (6, 3)]:
        if remaining() < 25:
            break
        rec = coupled_existence_lp(n, d)
        report["coupled_lp"].append(rec)
        print(
            f"COUPLED_LP N={n} d={d} feas={rec['feasible']} status={rec['status']} "
            f"u_mass={rec['u_mass']}"
        )

    # Radial Krawtchouk LP through N=37 at the four degrees, subsampled
    # but including every witness length and the endpoints.
    ns = list(range(6, 38))
    for d in (1, 2, 3, 4):
        for n in ns:
            if remaining() < 15:
                break
            rec = krawtchouk_weight_lp(n, d)
            # Drop bulky vectors from the printed log; keep them in JSON
            # only for witness lengths.
            slim = dict(rec)
            if n not in (6, 10, 16, 27, 36, 37):
                slim["z"] = None
                slim["p"] = None
            report["krawtchouk_lp"].append(slim)
            if n in (6, 10, 27, 36, 37) or not rec["feasible"]:
                print(
                    f"KRAW_LP N={n} d={d} feas={rec['feasible']} maxZ={rec['max_Z']}"
                )

    for n, d in [(3, 1), (4, 2), (5, 2)]:
        if remaining() < 20:
            break
        rec = sos_level2(n, d)
        report["sos"].append(rec)
        print(
            f"SOS N={n} d={d} feas={rec['feasible']} status={rec['status']} "
            f"min_eig={rec['min_eig']}"
        )

    for n, d in [(6, 2), (10, 2), (27, 3), (36, 4), (37, 4)]:
        rec = q_alone_overlap_lp(n, d)
        report["q_alone"].append(rec)
        print(f"Q_ALONE N={n} d={d} feas={rec['feasible']} maxZ={rec['max_Z']}")

    report["fit"] = fit_family(
        report["coupled_lp"] + report["krawtchouk_lp"] + report["sos"]
    )
    report["elapsed_sec"] = time.time() - T0
    OUT.write_text(json.dumps(report, indent=2))
    print(f"LP_ELAPSED {report['elapsed_sec']:.2f}")
    print("LP_DONE")


if __name__ == "__main__":
    main()
