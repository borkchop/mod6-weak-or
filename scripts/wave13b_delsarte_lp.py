#!/usr/bin/env python3
"""Exact Delsarte / MacWilliams LP lower bounds on f_12(N).

A binary linear [s, N] code with no nonzero weight divisible by 12 has a
weight distribution A_w satisfying the MacWilliams inequalities B_j >= 0.
The Delsarte LP is the resulting linear relaxation.  s_LP(N) is the least
s such that the LP is feasible; every actual code obeys f_12(N) >= s_LP(N).

Krawtchouk values are computed in Python integers, then each MacWilliams
row is scaled by its max absolute coefficient so HiGHS sees well-scaled
floats.  Dual Farkas certificates of infeasibility are extracted and
re-checked from the integer Krawtchouk table.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

MOD = 12
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT_DIR = os.path.join(ROOT, "data", "wave13b")


def binom_row(s: int) -> List[int]:
    row = [1] * (s + 1)
    for k in range(1, s + 1):
        row[k] = row[k - 1] * (s - k + 1) // k
    return row


def krawtchouk_table(s: int) -> List[List[int]]:
    """K[j][w] = sum_i (-1)^i C(w,i) C(s-w, j-i), exact ints."""
    C = [binom_row(n) for n in range(s + 1)]
    K = [[0] * (s + 1) for _ in range(s + 1)]
    for w in range(s + 1):
        for j in range(s + 1):
            tot = 0
            imax = min(j, w)
            for i in range(imax + 1):
                if j - i <= s - w:
                    term = C[w][i] * C[s - w][j - i]
                    tot += -term if (i & 1) else term
            K[j][w] = tot
    return K


def allowed_weights(s: int) -> List[int]:
    return [w for w in range(1, s + 1) if w % MOD != 0]


def lp_feasible(
    N: int,
    s: int,
    tight: bool,
    K: Optional[List[List[int]]] = None,
    time_limit: float = 10.0,
) -> Tuple[bool, Optional[np.ndarray], dict]:
    """Return (feasible, A_full or None, info). A_full has length s+1, A[0]=1."""
    if s < N:
        return False, None, {"reason": "s < N"}
    twoN = 1 << N
    if twoN > (1 << s):
        return False, None, {"reason": "2^N > 2^s"}
    if K is None:
        K = krawtchouk_table(s)
    W = allowed_weights(s)
    nvar = len(W)
    if nvar == 0:
        return False, None, {"reason": "no allowed weights"}
    idx = {w: i for i, w in enumerate(W)}

    # Equality: sum A_w = 2^N - 1
    A_eq = [np.ones(nvar)]
    b_eq = [float(twoN - 1)]
    if tight:
        # no zero columns <=> B_1 = 0 <=> sum w A_w = s * 2^{N-1}
        A_eq.append(np.array([float(w) for w in W]))
        b_eq.append(float(s * (twoN >> 1)))

    # Inequalities B_j >= 0 for j=1..s, scaled.
    A_ub = []
    b_ub = []
    scales = []
    C_s = binom_row(s)
    for j in range(1, s + 1):
        row_int = [-K[j][w] for w in W]
        rhs_int = C_s[j]  # -sum A_w K_j(w) <= C(s,j)
        scale = max(1, abs(rhs_int), max((abs(v) for v in row_int), default=1))
        scales.append(scale)
        A_ub.append(np.array([v / scale for v in row_int], dtype=float))
        b_ub.append(rhs_int / scale)

    bounds = []
    for w in W:
        hi = float(C_s[w]) if tight else None
        bounds.append((0.0, hi))

    t0 = time.time()
    res = linprog(
        c=np.zeros(nvar),
        A_ub=np.vstack(A_ub) if A_ub else None,
        b_ub=np.array(b_ub) if b_ub else None,
        A_eq=np.vstack(A_eq),
        b_eq=np.array(b_eq),
        bounds=bounds,
        method="highs",
        options={"time_limit": time_limit, "presolve": True},
    )
    info = {
        "status": int(res.status),
        "message": str(res.message),
        "time": time.time() - t0,
        "success": bool(res.success),
    }
    if res.success and res.x is not None:
        A = np.zeros(s + 1)
        A[0] = 1.0
        for w, i in idx.items():
            A[w] = float(res.x[i])
        ok, check = verify_A(N, s, A, K, tight=tight, tol=1e-6)
        info["verify"] = check
        if ok:
            return True, A, info
        # numerical false positive: treat as unknown/infeasible for the scan
        info["numeric_reject"] = True
        return False, A, info
    return False, None, info


def verify_A(
    N: int,
    s: int,
    A: Sequence[float],
    K: List[List[int]],
    tight: bool,
    tol: float = 1e-6,
) -> Tuple[bool, dict]:
    twoN = 1 << N
    C_s = binom_row(s)
    mass = sum(A)
    issues = []
    if abs(A[0] - 1.0) > tol:
        issues.append("A0")
    if abs(mass - twoN) > tol * max(1.0, twoN):
        issues.append(f"mass {mass}")
    for w in range(s + 1):
        if A[w] < -tol:
            issues.append(f"A{w}<0")
        if w > 0 and w % MOD == 0 and abs(A[w]) > tol:
            issues.append(f"A{w} forbidden")
        if tight and A[w] - C_s[w] > tol * max(1, C_s[w]):
            issues.append(f"A{w}>C")
    Bmin = 1e300
    B = []
    for j in range(s + 1):
        bj_num = 0.0
        for w in range(s + 1):
            bj_num += A[w] * K[j][w]
        bj = bj_num / twoN
        B.append(bj)
        if bj < Bmin:
            Bmin = bj
        if bj < -tol:
            issues.append(f"B{j}<0")
    if tight:
        moment = sum(w * A[w] for w in range(s + 1))
        target = s * (twoN >> 1)
        if abs(moment - target) > tol * max(1.0, target):
            issues.append("moment")
        if abs(B[1]) > 10 * tol:
            issues.append("B1")
    return (len(issues) == 0), {"Bmin": Bmin, "mass": mass, "issues": issues[:12]}


def farkas_certificate(
    N: int, s: int, tight: bool, K: Optional[List[List[int]]] = None
) -> Optional[dict]:
    """Solve the Farkas LP and return a dual certificate of infeasibility.

    Constraints in <= form (A_w free except explicit bounds):
      (E)   sum A_w = M-1                  multiplier y free
      (M_j) -sum K_j(w) A_w <= C(s,j)      mu_j >= 0
      (U_w) A_w <= C(s,w)                  rho_w >= 0   [tight]
      (L_w) -A_w <= 0                      nu_w >= 0
      (P)   sum w A_w = s 2^{N-1}          multiplier z free  [tight]
    Stationarity for each allowed w:
      y + z*w - sum_j mu_j K_j(w) + rho_w - nu_w = 0
    Dual objective (must be < 0):
      y*(M-1) + z*(s 2^{N-1}) + sum mu_j C(s,j) + sum rho_w C(s,w)
    """
    if K is None:
        K = krawtchouk_table(s)
    W = allowed_weights(s)
    C_s = binom_row(s)
    twoN = 1 << N
    nW = len(W)
    # vars: y, z, mu[1..s], rho[W], nu[W]
    # index layout
    off_y = 0
    off_z = 1
    off_mu = 2
    off_rho = 2 + s
    off_nu = off_rho + (nW if tight else 0)
    nvar = off_nu + nW

    # min dual objective
    c = np.zeros(nvar)
    c[off_y] = float(twoN - 1)
    if tight:
        c[off_z] = float(s * (twoN >> 1))
    for j in range(1, s + 1):
        c[off_mu + (j - 1)] = float(C_s[j])
    if tight:
        for i, w in enumerate(W):
            c[off_rho + i] = float(C_s[w])

    # stationarity equalities, scaled
    A_eq = []
    b_eq = []
    for i, w in enumerate(W):
        row = np.zeros(nvar)
        row[off_y] = 1.0
        if tight:
            row[off_z] = float(w)
        scale = 1.0
        ks = [K[j][w] for j in range(1, s + 1)]
        scale = max(1.0, max((abs(v) for v in ks), default=1), float(w), 1.0)
        row[off_y] = 1.0 / scale
        if tight:
            row[off_z] = float(w) / scale
        for j in range(1, s + 1):
            row[off_mu + (j - 1)] = -K[j][w] / scale
        if tight:
            row[off_rho + i] = 1.0 / scale
        row[off_nu + i] = -1.0 / scale
        A_eq.append(row)
        b_eq.append(0.0)

    # normalize: sum mu + |parts| >= 1 via an inequality, plus objective < 0
    # Use sum of all nonnegative multipliers + |y| proxy: y = yp - ym
    # Simpler: bound the L1 of multipliers and require objective <= -eps.
    # We'll add: sum mu_j + sum rho + sum nu + 1  >= 1 always, and
    # minimize objective; if min < 0 we have a ray. To avoid the zero
    # solution being optimal when feasible, we *maximize* nothing; instead
    # constrain objective <= -1 after scaling multipliers freely (rays).
    # Bounds: mu,rho,nu >= 0 unbounded above; y,z free.
    bounds = []
    for k in range(nvar):
        if k == off_y or (tight and k == off_z):
            bounds.append((None, None))
        elif (not tight) and k == off_z:
            bounds.append((0.0, 0.0))
        else:
            bounds.append((0.0, None))

    # Force a nontrivial certificate: objective <= -1
    A_ub = [c.copy()]
    b_ub = [-1.0]

    res = linprog(
        c=np.zeros(nvar),
        A_ub=np.vstack(A_ub),
        b_ub=np.array(b_ub),
        A_eq=np.vstack(A_eq) if A_eq else None,
        b_eq=np.array(b_eq) if b_eq else None,
        bounds=bounds,
        method="highs",
        options={"time_limit": 15.0, "presolve": True},
    )
    if not res.success or res.x is None:
        return None
    x = res.x
    cert = {
        "y": float(x[off_y]),
        "z": float(x[off_z]) if tight else 0.0,
        "mu": [0.0] + [float(x[off_mu + j - 1]) for j in range(1, s + 1)],
        "rho": {str(w): (float(x[off_rho + i]) if tight else 0.0) for i, w in enumerate(W)},
        "nu": {str(w): float(x[off_nu + i]) for i, w in enumerate(W)},
        "tight": tight,
        "N": N,
        "s": s,
    }
    ok, detail = verify_farkas(cert, K)
    cert["verified"] = ok
    cert["detail"] = detail
    return cert if ok else None


def verify_farkas(cert: dict, K: Optional[List[List[int]]] = None) -> Tuple[bool, dict]:
    N = int(cert["N"])
    s = int(cert["s"])
    tight = bool(cert["tight"])
    if K is None:
        K = krawtchouk_table(s)
    W = allowed_weights(s)
    C_s = binom_row(s)
    twoN = 1 << N
    y = float(cert["y"])
    z = float(cert.get("z", 0.0))
    mu = [float(v) for v in cert["mu"]]
    rho = {int(k): float(v) for k, v in cert.get("rho", {}).items()}
    nu = {int(k): float(v) for k, v in cert.get("nu", {}).items()}
    issues = []
    if len(mu) != s + 1:
        issues.append("mu length")
    for j in range(1, s + 1):
        if mu[j] < -1e-8:
            issues.append(f"mu{j}<0")
    for w in W:
        if nu.get(w, 0.0) < -1e-8:
            issues.append(f"nu{w}<0")
        if tight and rho.get(w, 0.0) < -1e-8:
            issues.append(f"rho{w}<0")
    max_stat = 0.0
    for w in W:
        # stationarity in unscaled form; scale by max |K| for tolerance
        lhs = y + (z * w if tight else 0.0) - nu.get(w, 0.0)
        if tight:
            lhs += rho.get(w, 0.0)
        scale = 1.0
        for j in range(1, s + 1):
            lhs -= mu[j] * K[j][w]
            scale = max(scale, abs(K[j][w]) * max(1.0, abs(mu[j])))
        max_stat = max(max_stat, abs(lhs) / scale)
        if abs(lhs) > 1e-6 * scale:
            issues.append(f"stat w={w}")
            if len(issues) > 8:
                break
    obj = y * (twoN - 1) + (z * s * (twoN >> 1) if tight else 0.0)
    for j in range(1, s + 1):
        obj += mu[j] * C_s[j]
    if tight:
        for w in W:
            obj += rho.get(w, 0.0) * C_s[w]
    # scale objective
    obj_scale = max(1.0, abs(y) * twoN, abs(obj))
    if obj >= -1e-8 * obj_scale:
        issues.append(f"obj {obj} not negative")
    return len(issues) == 0, {"obj": obj, "max_stat": max_stat, "issues": issues[:10]}


def ilp_feasible(N: int, s: int, tight: bool, time_limit: float = 8.0) -> Tuple[Optional[bool], dict]:
    """Integer A_w Delsarte relaxation. None = timeout/unknown."""
    twoN = 1 << N
    K = krawtchouk_table(s)
    W = allowed_weights(s)
    nvar = len(W)
    C_s = binom_row(s)
    # milp: min 0, integer vars
    constraints = []
    # sum A = 2^N-1
    Aeq = np.ones((1, nvar))
    constraints.append(LinearConstraint(Aeq, twoN - 1, twoN - 1))
    if tight:
        Am = np.array([[w for w in W]], dtype=float)
        constraints.append(LinearConstraint(Am, s * (twoN >> 1), s * (twoN >> 1)))
    # B_j >= 0: C(s,j) + sum A_w K_j(w) >= 0
    Aub = []
    lb = []
    ub = []
    for j in range(1, s + 1):
        Aub.append([K[j][w] for w in W])
        lb.append(-C_s[j])
        ub.append(np.inf)
    constraints.append(LinearConstraint(np.array(Aub, dtype=float), lb, ub))
    bounds_lb = np.zeros(nvar)
    bounds_ub = np.array([C_s[w] if tight else twoN for w in W], dtype=float)
    t0 = time.time()
    res = milp(
        c=np.zeros(nvar),
        integrality=np.ones(nvar),
        bounds=Bounds(bounds_lb, bounds_ub),
        constraints=constraints,
        options={"time_limit": time_limit, "disp": False},
    )
    info = {"status": int(res.status), "message": str(res.message), "time": time.time() - t0}
    if res.status == 0 and res.x is not None:
        return True, info
    if res.status == 2:  # infeasible
        return False, info
    return None, info


def scan_N(N: int, s_max: int, do_ilp: bool, ilp_s_max: int) -> dict:
    print(f"=== N={N}  2^N={1<<N}  s_max={s_max} ===", flush=True)
    out: dict = {"N": N, "basic": {}, "tight": {}}
    for tight, key in ((False, "basic"), (True, "tight")):
        s_lp = None
        last_infeas = None
        witness_A = None
        cert = None
        t0 = time.time()
        # linear scan upward; LP is cheap
        for s in range(N, s_max + 1):
            feas, A, info = lp_feasible(N, s, tight=tight)
            tag = "FEAS" if feas else "infeas"
            if s == N or s == s_max or feas or (last_infeas is not None and s == last_infeas + 1 and not feas):
                print(f"  {key} s={s} {tag} t={info.get('time', 0):.3f}s", flush=True)
            if feas:
                s_lp = s
                witness_A = A
                break
            last_infeas = s
        rec = {
            "s_LP": s_lp,
            "last_infeasible": last_infeas if s_lp is None else (s_lp - 1 if s_lp > N else None),
            "scan_time": time.time() - t0,
        }
        if s_lp is not None and witness_A is not None:
            rec["A"] = [float(x) for x in witness_A]
            rec["s_feasible"] = s_lp
        if rec["last_infeasible"]:
            s_bad = rec["last_infeasible"]
            print(f"  {key} extracting Farkas at s={s_bad}", flush=True)
            cert = farkas_certificate(N, s_bad, tight=tight)
            rec["farkas"] = cert
            rec["farkas_ok"] = bool(cert and cert.get("verified"))
            print(f"  {key} Farkas verified={rec['farkas_ok']}", flush=True)
        out[key] = rec
        print(f"  {key} s_LP={s_lp}", flush=True)

    if do_ilp:
        s_ilp = None
        last = None
        t0 = time.time()
        start = out["tight"]["s_LP"] or N
        for s in range(max(N, start), min(s_max, ilp_s_max) + 1):
            feas, info = ilp_feasible(N, s, tight=True, time_limit=6.0)
            print(f"  ILP tight s={s} feas={feas} t={info['time']:.3f}s status={info['status']}", flush=True)
            if feas is True:
                s_ilp = s
                break
            if feas is False:
                last = s
            if feas is None:
                break
        out["ilp_tight"] = {"s_ILP": s_ilp, "last_infeasible": last, "time": time.time() - t0}
    return out


def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    Ns = [12, 13, 14, 15, 16, 18, 20, 24, 30]
    if len(sys.argv) > 1:
        Ns = [int(x) for x in sys.argv[1:]]
    # s_max: generous vs linear; if LP stays feasible near N we stop early anyway
    results = []
    table = []
    t_all = time.time()
    for N in Ns:
        s_max = max(N + 24, int(2.5 * N) + 8)
        if N >= 24:
            s_max = max(s_max, N + 40)
        do_ilp = N <= 16
        rec = scan_N(N, s_max=s_max, do_ilp=do_ilp, ilp_s_max=N + 16)
        results.append(rec)
        table.append(
            {
                "N": N,
                "s_LP_basic": rec["basic"]["s_LP"],
                "s_LP_tight": rec["tight"]["s_LP"],
                "s_ILP_tight": rec.get("ilp_tight", {}).get("s_ILP"),
            }
        )
        if time.time() - t_all > 150:
            print("time budget approaching, stopping scan", flush=True)
            break
    payload = {"modulus": MOD, "table": table, "results": results, "elapsed": time.time() - t_all}
    path = os.path.join(OUT_DIR, "lp_bounds.json")
    with open(path, "w") as f:
        json.dump(payload, f, indent=2)
    print("TABLE", json.dumps(table, indent=2))
    print("wrote", path, "elapsed", payload["elapsed"])


if __name__ == "__main__":
    main()
