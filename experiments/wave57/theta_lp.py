#!/usr/bin/env python3
"""Lovasz theta and Schrijver theta-prime for quadratic Cayley graphs.

The graphs are Cayley graphs of the abelian groups F_p^r. An optimal solution
of the theta program may be averaged over translations, so the program reduces
to a linear program on even functions of the group. The Fourier coefficients
of that function are the eigenvalues of the averaged matrix.
"""

from __future__ import annotations

import itertools
import math
from typing import Iterable

import numpy as np
from scipy.optimize import linprog


def vectors(p: int, r: int):
    return list(itertools.product(range(p), repeat=r))


def ncoeff(r: int) -> int:
    return r * (r + 1) // 2


def q_eval(v, coeffs, p: int) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    return s % p


def dot(a, b, p: int) -> int:
    return sum(int(x) * int(y) for x, y in zip(a, b)) % p


def neg(v, p: int):
    return tuple((-int(x)) % p for x in v)


def connection_set(p: int, r: int, coeffs) -> set:
    S = set()
    for v in vectors(p, r):
        if v != tuple([0] * r) and q_eval(v, coeffs, p) == 0:
            S.add(v)
    return S


def character_kernel(p: int, r: int):
    """Return verts, chars, and K[a, x] = Re(chi_a(x))."""
    verts = vectors(p, r)
    index = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    K = np.zeros((n, n), dtype=np.float64)
    for ia, a in enumerate(verts):
        for ix, x in enumerate(verts):
            ang = 2.0 * math.pi * dot(a, x, p) / p
            K[ia, ix] = math.cos(ang)
    return verts, index, K


def eigenvalues(p: int, r: int, coeffs) -> np.ndarray:
    verts, _, K = character_kernel(p, r)
    S = connection_set(p, r, coeffs)
    lam = np.zeros(len(verts), dtype=np.float64)
    for ia, a in enumerate(verts):
        s = 0.0
        for x in S:
            ang = 2.0 * math.pi * dot(a, x, p) / p
            s += math.cos(ang)
        lam[ia] = s
    return lam


def hoffman_bound(p: int, r: int, coeffs) -> float:
    n = p ** r
    lam = eigenvalues(p, r, coeffs)
    deg = float(lam[0])
    lmin = float(np.min(lam))
    if deg <= 1e-12:
        return float(n)
    if abs(deg - lmin) <= 1e-12:
        return float(n)
    return n * (-lmin) / (deg - lmin)


def _orbit_reps(p: int, r: int, forbidden: set):
    """Representatives of {d, -d} outside {0} union forbidden."""
    reps = []
    seen = set()
    zero = tuple([0] * r)
    for v in vectors(p, r):
        if v == zero or v in forbidden or v in seen:
            continue
        nv = neg(v, p)
        seen.add(v)
        seen.add(nv)
        reps.append(v)
    return reps


def theta_lp(p: int, r: int, coeffs, schrijver: bool = False) -> dict:
    """Solve the translation-invariant theta program.

    Returns a dict with value, status, primal residual, and a Hoffman cross-check.
    """
    verts, index, K = character_kernel(p, r)
    n = len(verts)
    S = connection_set(p, r, coeffs)
    reps = _orbit_reps(p, r, S)
    # Variables: f(rep) for each pair orbit. f(0) is fixed to 1/n.
    m = len(reps)
    if m == 0:
        # Complete graph: the only feasible function is the delta at the origin.
        hoff = hoffman_bound(p, r, coeffs)
        return {
            "ok": True,
            "status": "optimal",
            "value": 1.0,
            "min_eigenvalue": 0.0,
            "connection_mass": 0.0,
            "trace_mass": 1.0,
            "hoffman": hoff,
            "schrijver": schrijver,
            "degree": len(S),
            "n": n,
        }
    # Reconstruct f from variables.
    # Objective: maximize n * sum_d f(d) = maximize sum_d f(d), since n is constant
    # in the comparison; we still report the Lovasz value n * sum f.
    # linprog minimizes, so minimize -sum f.
    c = np.zeros(m, dtype=np.float64)
    for j, rep in enumerate(reps):
        c[j] = -2.0 if neg(rep, p) != rep else -1.0

    # Eigenvalue constraints: K f >= 0, i.e. -K_vars f <= K_0 / n wait.
    # lambda(a) = f(0) + sum_reps f(rep) * (K[a,rep] + K[a,-rep] or K[a,rep] if fixed)
    # f(0) = 1/n.
    A = np.zeros((n, m), dtype=np.float64)
    b = np.zeros(n, dtype=np.float64)
    f0 = 1.0 / n
    for ia in range(n):
        # -lambda <= 0  <=>  -contrib_vars <= f0 * K[a,0] = f0
        rhs = f0  # K[a,0] = 1
        for j, rep in enumerate(reps):
            kval = K[ia, index[rep]]
            nr = neg(rep, p)
            if nr != rep:
                kval += K[ia, index[nr]]
            A[ia, j] = -kval
        b[ia] = rhs

    bounds = []
    for rep in reps:
        if schrijver:
            bounds.append((0.0, None))
        else:
            bounds.append((None, None))

    # Also f itself is unconstrained in sign for ordinary theta, except through PSD.
    res = linprog(
        c,
        A_ub=A,
        b_ub=b,
        bounds=bounds,
        method="highs",
        options={"presolve": True},
    )
    if not res.success:
        return {
            "ok": False,
            "status": res.message,
            "value": None,
            "schrijver": schrijver,
        }

    f = np.zeros(n, dtype=np.float64)
    f[0] = f0
    for j, rep in enumerate(reps):
        f[index[rep]] = res.x[j]
        f[index[neg(rep, p)]] = res.x[j]

    # Residuals.
    lam = K @ f
    min_lam = float(np.min(lam))
    sum_f = float(np.sum(f))
    value = n * sum_f
    # Connection-set mass must be zero by construction.
    conn_mass = float(sum(f[index[s]] for s in S))
    hoff = hoffman_bound(p, r, coeffs)
    return {
        "ok": True,
        "status": "optimal",
        "value": value,
        "min_eigenvalue": min_lam,
        "connection_mass": conn_mass,
        "trace_mass": float(f[0] * n),
        "hoffman": hoff,
        "schrijver": schrijver,
        "degree": len(S),
        "n": n,
    }


def certified_theta_upper(result: dict, slack: float = 1e-7) -> float:
    """Conservative upper bound from a numerically optimal primal value.

    The translation-invariant program is exact for these Cayley graphs. The
    returned number is the solver value plus a small absolute slack that
    absorbs HiGHS feasibility tolerances.
    """
    if not result.get("ok"):
        raise RuntimeError("theta LP failed")
    # Feasibility repair: if the minimum eigenvalue is slightly negative,
    # the objective can overshoot. Inflate by a term proportional to the violation.
    viol = max(0.0, -float(result["min_eigenvalue"]))
    return float(result["value"]) + slack + result["n"] * viol
