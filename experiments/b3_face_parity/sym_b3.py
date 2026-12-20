#!/usr/bin/env python3
"""Compressed (orbit) exact checks for symmetric q at N up to 24.

For symmetric q, look for a symmetric primal v_T = g(|T|) at level K and a
symmetric dual w_U = f(|U|) at level K-1.  Both are genuine (unsymmetrised)
witnesses, so when they meet, B_3(q) = K exactly.  Witnesses are expanded to the
full cube and rechecked by the numpy verifier, with tampered-witness rejection.
"""
from __future__ import annotations

import sys
import time
from math import comb

import numpy as np

from common import bbr_mod, e123, popcounts
from f3lin import solve_mod3
from verify_b3 import Reject, mobius_f3, subset_sum, superset_sum


def sup_weights(qw, n):
    return [t for t in range(3, n + 1, 3) if qw[t] == 1]


def sym_primal(qw, n, K):
    ts = sup_weights(qw, n)
    us = list(range(K + 3, n + 1))
    if not us:
        return {}
    if not ts:
        return None
    A = [[comb(u, t) for t in ts] for u in us]
    x = solve_mod3(A, [1] * len(us))
    return None if x is None else dict(zip(ts, x))


def sym_dual(qw, n, K):
    """Dual certifying K fails: f(u), u >= K+3, with sum_u f(u) C(n-t, u-t) = 0 on Sup weights, sum f C(n,u) != 0."""
    ts = sup_weights(qw, n)
    us = list(range(K + 3, n + 1))
    A = [[comb(n - t, u - t) if u >= t else 0 for u in us] for t in ts]
    A.append([comb(n, u) for u in us])
    x = solve_mod3(A, [0] * len(ts) + [1])
    return None if x is None else dict(zip(us, x))


def expand(n, pc, fw):
    vec = np.zeros(1 << n, dtype=np.int64)
    for k, x in fw.items():
        vec[pc == k] = x % 3
    return vec


def check_full(q, n, K, g, f, pc):
    qa = np.asarray(q, dtype=np.int64)
    sup = (pc % 3 == 0) & (qa == 1)
    sup[0] = False
    # primal
    v = expand(n, pc, g)
    assert not np.any(v[~sup]), "v off Sup"
    fv = subset_sum(v, n)
    ok_p = bool(np.all(fv[pc >= K + 3] == 1))
    Q = (-np.where(pc % 2 == 0, 1, -1) * v) % 3
    Q[0] = 1
    qdeg = int(pc[mobius_f3(Q, n) != 0].max())
    ok_p = ok_p and qdeg <= K + 2
    # dual
    w = expand(n, pc, f)
    assert not np.any(w[pc < K + 2]), "w low support"
    gw = superset_sum(w, n)
    ok_d = bool(np.all(gw[sup] == 0)) and int(w.sum() % 3) != 0
    # tamper: one entry of each
    vt = v.copy()
    i = int(np.flatnonzero(sup)[-1])
    vt[i] = (vt[i] + 1) % 3
    rej_p = not bool(np.all(subset_sum(vt, n)[pc >= K + 3] == 1))
    wt = w.copy()
    j = (1 << n) - 1
    wt[j] = (wt[j] - int(w.sum() % 3)) % 3
    rej_d = not (bool(np.all(superset_sum(wt, n)[sup] == 0)) and int(wt.sum() % 3) != 0)
    return ok_p, qdeg, ok_d, rej_p, rej_d


def run(name, qfun, n, full_check):
    t0 = time.time()
    q = qfun(n)
    qw = [q[(1 << t) - 1] for t in range(n + 1)]
    Kp = next(K for K in range(0, n + 1) if sym_primal(qw, n, K) is not None)
    Kd = max([K for K in range(1, n + 1) if sym_dual(qw, n, K - 1) is not None], default=0)
    exact = (Kd == Kp)
    res = [name, n, Kp, Kd, "EXACT" if exact else f"[{Kd},{Kp}]"]
    if exact and full_check and Kp > 0:
        pc = popcounts(n)
        g, f = sym_primal(qw, n, Kp), sym_dual(qw, n, Kp - 1)
        res += list(check_full(q, n, Kp, g, f, pc))
        res += [str(g), str({u: x for u, x in f.items() if x})]
    elif exact and Kp == 0:
        res += ["(K=0: degree-1 separator impossible)"]
    res.append(f"{time.time() - t0:.1f}s")
    print("\t".join(map(str, res)), flush=True)


if __name__ == "__main__":
    import signal
    signal.alarm(300)  # hard 5-minute cap for the whole script
    print("name\tN\tK_sym_primal\tK_sym_dual\tstatus\tprimal_ok\tQ_deg\tdual_ok\ttamperP\ttamperW\tg(t)\tf(u)\ttime")
    for n in [8, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24]:
        run(f"e123_N{n}", e123, n, n in (12, 14, 16, 20, 24))
    for n in [12, 16, 20, 23, 24]:
        run(f"bbr_mod8_N{n}", lambda m: bbr_mod(m, 3), n, n in (20, 24))
