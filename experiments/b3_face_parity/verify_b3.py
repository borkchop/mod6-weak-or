#!/usr/bin/env python3
"""Independent checker for B_3 witnesses (numpy zeta transforms, no elimination).

primal v at K:  supp v within Sup = {T != 0 : 3 | |T|, q(T) = 1} and
                sum_{T subset U} v_T = 1 (mod 3) for every |U| >= K + 3.
                Also rebuilds Q(T) = -(-1)^|T| v_T, Q(0) = 1 and checks that Q
                vanishes off Sup u {0} and has F3-degree <= K + 2.
dual w at K-1:  supp w within {|U| >= K + 2}, sum_{U superset T} w_U = 0 on Sup,
                sum_U w_U != 0 (mod 3).
Every check is also run on a tampered witness, which must be rejected.
"""
from __future__ import annotations

import numpy as np

from common import popcounts


class Reject(Exception):
    pass


def need(c, msg):
    if not c:
        raise Reject(msg)


def _sup_mask(q, n, pc):
    qa = np.asarray(q, dtype=np.int64)
    s = (pc % 3 == 0) & (qa == 1)
    s[0] = False
    return s


def subset_sum(a, n):
    a = a.copy()
    for i in range(n):
        b = 1 << i
        a = a.reshape(-1, 2 * b)
        a[:, b:] += a[:, :b]
        a = a.reshape(-1) % 3
    return a


def superset_sum(a, n):
    a = a.copy()
    for i in range(n):
        b = 1 << i
        a = a.reshape(-1, 2 * b)
        a[:, :b] += a[:, b:]
        a = a.reshape(-1) % 3
    return a


def mobius_f3(a, n):
    a = a.copy()
    for i in range(n):
        b = 1 << i
        a = a.reshape(-1, 2 * b)
        a[:, b:] -= a[:, :b]
        a = a.reshape(-1) % 3
    return a


def check_primal(q, n, K, v: dict[int, int]):
    pc = popcounts(n)
    sup = _sup_mask(q, n, pc)
    vec = np.zeros(1 << n, dtype=np.int64)
    for T, x in v.items():
        need(0 <= T < (1 << n), "mask range")
        need(sup[T], f"v supported off Sup at {T}")
        vec[T] = x % 3
    f = subset_sum(vec, n)
    rows = pc >= K + 3
    bad = int(np.count_nonzero(f[rows] != 1))
    need(bad == 0, f"A v != 1 on {bad} rows")
    Q = (-np.where(pc % 2 == 0, 1, -1) * vec) % 3
    Q[0] = 1
    need(np.all(Q[~sup & (np.arange(1 << n) != 0)] == 0), "Q nonzero off Sup")
    coef = mobius_f3(Q, n)
    deg = int(pc[coef != 0].max())
    need(deg <= K + 2, f"Q degree {deg} > {K + 2}")
    return int(rows.sum()), deg


def check_dual(q, n, K, w: dict[int, int]):
    """w certifies that K - 1 fails, i.e. 1 not in col(A_{K+2})."""
    pc = popcounts(n)
    sup = _sup_mask(q, n, pc)
    vec = np.zeros(1 << n, dtype=np.int64)
    for U, x in w.items():
        need(0 <= U < (1 << n), "mask range")
        need(pc[U] >= K + 2, f"w supported on |U|={pc[U]} < {K + 2}")
        vec[U] = x % 3
    g = superset_sum(vec, n)
    bad = int(np.count_nonzero(g[sup] != 0))
    need(bad == 0, f"A^T w != 0 on {bad} columns")
    tot = int(vec.sum() % 3)
    need(tot != 0, "1^T w == 0")
    return int(sup.sum()), tot


def _tamper(d: dict[int, int]):
    """Perturb the entry with the largest mask weight (its face meets Sup)."""
    d = dict(d)
    k = max(d, key=lambda m: (bin(m).count("1"), m))
    delta = (-sum(d.values())) % 3 or 1  # dual: forces 1^T w = 0
    d[k] = (d[k] + delta) % 3
    return d


def verify_pair(q, n, K, v, w):
    """Returns dict of verification counts; raises Reject on failure."""
    out = {}
    if v is not None:
        out["primal_rows"], out["Q_deg"] = check_primal(q, n, K, v)
        try:
            check_primal(q, n, K, _tamper(v))
            raise AssertionError("tampered primal accepted")
        except Reject:
            out["primal_tamper_rejected"] = 1
    if w is not None:
        out["dual_cols"], out["dual_sum"] = check_dual(q, n, K, w)
        try:
            check_dual(q, n, K, _tamper(w))
            raise AssertionError("tampered dual accepted")
        except Reject:
            out["dual_tamper_rejected"] = 1
    return out
