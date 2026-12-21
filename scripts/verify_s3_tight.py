#!/usr/bin/env python3
"""s3 versus o3 on the TB-tight symmetric instances, and s3 of their derivatives.

s3(Z) = least F_3-degree of F with F(0) = 0 and F(x) in {+1,-1} on Z minus {0}
(so 1 - F^2 = delta_0 on Z). Always ceil(o3/2) <= s3, because 1 - F^2 separates.

For symmetric q = sum_{j in J} e_j on N bits with claimed K = o3(Z(q)):
  * certify K (block-invariant separator + dual, expanded and checked on the full cube);
  * s3 upper bound: exhaustive search over symmetric F; witness checked on the full cube,
    then tampered (each single-coefficient change and each new monomial must be rejected
    for the claim to count as TAMPER_REJECTED; survivors are listed);
  * for every shift weight w with q(a) = 1 (a = first w bits): certify o3(Z(Q_a)) and
    bound s3(Z(Q_a)) the same way with blocks (w, N-w).
A value is EXACT when the symmetric upper bound meets ceil(o3/2).

usage: verify_s3_tight.py N K J [J ...]     e.g.  11 2 1,2,3
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from blocksym_cert import (o3_cert, invariant_zero_weights, find_square, check_square, refine, eval_anf)
from s3_sat import s3_sat


def sym_tt(n, J):
    w = np.array([bin(x).count('1') for x in range(1 << n)])
    from math import comb
    t = np.zeros(1 << n, dtype=np.int64)
    for j in J:
        t += np.array([comb(int(v), j) for v in w])
    return (t % 2).astype(np.int64)


def tamper_square(anf, tt, n, s, rng):
    """Single-coefficient changes of F and added monomials; returns (rejected, tried, survivors)."""
    tried = rej = 0
    surv = []
    for m in list(anf):
        for delta in (1, 2):
            a2 = dict(anf); a2[m] = (a2[m] + delta) % 3
            a2 = {k: v for k, v in a2.items() if v}
            tried += 1
            ok = check_square(a2, tt, n, s)
            rej += not ok
            if ok:
                surv.append(('coef', m, delta))
    for _ in range(12):  # random new monomials of degree <= s (skip if none is free)
        m = None
        for _attempt in range(200):
            bits = rng.choice(n, size=int(rng.integers(1, s + 1)), replace=False)
            c = int(sum(1 << int(b) for b in bits))
            if c not in anf:
                m = c
                break
        if m is None:
            break
        a2 = dict(anf); a2[m] = int(rng.integers(1, 3))
        tried += 1
        ok = check_square(a2, tt, n, s)
        rej += not ok
        if ok:
            surv.append(('new', m))
    return rej, tried, surv


def rigid_tamper(F, tt, n, s):
    """Corruptions that must be rejected: F + 1 (breaks F(0) = 0), and the zero set enlarged by
    one nonzero point where F vanishes (breaks F != 0 on Z). Returns (rejected, tried)."""
    rej = tried = 0
    a2 = dict(F); a2[0] = (a2.get(0, 0) + 1) % 3
    tried += 1; rej += not check_square(a2, tt, n, s)
    v = eval_anf(F, n)
    holes = [x for x in range(1, 1 << n) if v[x] == 0 and tt[x]]
    if holes:
        t2 = tt.copy(); t2[holes[0]] = 0
        tried += 1; rej += not check_square(F, t2, n, s)
    return rej, tried


def report_witness(F, tt, n, s, rng, label, how):
    ok = check_square(F, tt, n, s)
    rr, rt = rigid_tamper(F, tt, n, s)
    crej, ctried, surv = tamper_square(F, tt, n, s, rng)
    return ok, (f'{how} F deg {s} {"VERIFIED" if ok else "FAILED"}; rigid tamper {rr}/{rt} '
                f'{"TAMPER_REJECTED" if rr == rt else "TAMPER_SURVIVOR"}; single-coefficient edits rejected '
                f'{crej}/{ctried} (survivors are themselves valid witnesses: the sign condition is not rigid)')


def s3_bounds(tt, bs, n, o3v, smax, rng, label, sat_nmax=0):
    lo = (o3v + 1) // 2
    zw = invariant_zero_weights(tt, bs)
    up, Fs = None, None
    for s in range(lo, smax + 1):
        Fs = find_square(zw, bs, s)
        if Fs is not None:
            up = s
            break
    notes = []
    exact_from = 'ceil(o3/2)'
    if up is None or up > lo:
        if n <= sat_nmax:
            hi = (up if up is not None else smax + 1)
            for s in range(lo, hi):
                F = s3_sat(tt, n, s)
                if F is not None:
                    up, Fs = s, F
                    notes.append(f'nonsymmetric SAT witness at {s}')
                    break
                F2 = s3_sat(tt, n, s, solver='maplechrono')
                if F2 is not None:
                    raise SystemExit('solver disagreement')
                notes.append(f'deg {s} UNSAT (cadical195 + maplechrono)')
                lo = s + 1
                exact_from = 'SAT'
        else:
            notes.append('nonsymmetric search skipped (N too large)')
    if up is None:
        print(f'  {label}: s3 >= {lo} (certified via o3); no symmetric witness searched/found up to degree {smax} (family capped at 3^11)' + ('; ' + '; '.join(notes) if notes else ''))
        return lo, None
    ok, msg = report_witness(Fs, tt, n, up, rng, label, 'symmetric' if not any('SAT witness' in t for t in notes) else 'SAT')
    status = f'EXACT {up}' if up == lo else f'in [{lo},{up}]'
    print(f'  {label}: s3 {status} (o3={o3v}, ceil(o3/2)={(o3v+1)//2}; lower from {exact_from}); {msg}'
          + ('; ' + '; '.join(notes) if notes else ''))
    return lo, up


def main():
    n, K = int(sys.argv[1]), int(sys.argv[2])
    J = [int(t) for t in sys.argv[3].split(',')]
    rng = np.random.default_rng(2026)
    tt = sym_tt(n, J)
    assert tt[0] == 0
    up, lo, _, _ = o3_cert(tt, [n], n, K)
    print(f'q = sum e_j, J={J}, N={n}: o3(Z(q))={K} separator={up} dual={lo} -> '
          + ('VERIFIED' if up and lo else 'NOT_VERIFIED (no block-invariant certificate)'))
    s_lo, s_up = s3_bounds(tt, [n], n, K, K + 2, rng, 'q')
    xs = np.arange(1 << n)
    rows = []
    for w in range(1, n + 1):
        a = (1 << w) - 1
        dq = tt[xs ^ a] ^ tt ^ tt[a]
        bs = [w, n - w] if w < n else [n]
        k, cert = 0, False
        while True:
            u, l, _, _ = o3_cert(dq, bs, n, k)
            if u:
                cert = l
                break
            k += 1
        print(f' shift weight {w} (q(a)={tt[a]}): o3(Z(Q_a))={k} [{"VERIFIED" if cert else "upper only"}]')
        slo, sup = s3_bounds(dq, bs, n, k, (k + 1) // 2 + 1, rng, f'Q_a w={w}')
        rows.append((w, int(tt[a]), k, cert, slo, sup))
    pos = [r for r in rows if r[1] == 1]
    mpos = min(r[2] for r in pos) if pos else None
    mall = min(r[2] for r in rows)
    allcert = all(r[3] for r in rows)
    print(f'SUMMARY N={n} J={J} o3={K} s3(q)={s_lo if s_up == s_lo else (s_lo, s_up)} '
          f'min_(q(a)=1) o3(Z(Q_a))={mpos} (2K+1={2*K+1}) min_all o3(Z(Q_a))={mall} '
          f'min_all s3(Z(Q_a))>={min(r[4] for r in rows)} derivative certificates {"ALL VERIFIED" if allcert else "INCOMPLETE"}')


if __name__ == '__main__':
    main()
