#!/usr/bin/env python3
"""Independent checker for Wave 48 (interior cells of N + 1 <= (d_q + 1)(2s + 1), s = 2).

Shares no code with experiments/wave48_interior/*.

Modes
  witness FILE.json [...]   A (d, s) pair: F over F_3 (lin[i], quad [i, j, c]) and binary g (monomial
                            index lists, g = 1 + sum of monomials).  Checks deg F <= s, deg g <= d,
                            F(0) = 0, g(0) = 1, and that no x != 0 has F(x) = 0 and g(x) = 1, on the
                            full cube.  Tampers that must be rejected: g + 1, F = 0, and the claim
                            deg g <= d - 1.
  duals FILE.jsonl [...]    Block-symmetric dual certificates {n, par, d, y}: rebuilds Z(F) from the
                            block-type formula with math.comb, checks y(0) = 1, supp y inside Z(F) and
                            superset sums of y vanishing (mod 2) for every monomial of degree <= d,
                            by a numpy zeta transform on the full cube.  Tampers: drop the origin,
                            add a point outside Z(F), toggle a point of Z(F) of weight <= d.
Prints VERIFIED / NOT_VERIFIED and TAMPER_REJECTED / TAMPER_ACCEPTED.
"""
import sys, json
from math import comb
import numpy as np


def popc_table(N):
    p = np.zeros(1, dtype=np.int64)
    for _ in range(N):
        p = np.concatenate([p, p + 1])
    return p


# ------------------------------------------------------------------ witnesses
def F_table(N, lin, quad):
    v = np.zeros(1 << N, dtype=np.int64)
    x = np.arange(1 << N, dtype=np.int64)
    for i, c in enumerate(lin):
        v += c * ((x >> i) & 1)
    for i, j, c in quad:
        v += c * (((x >> i) & 1) * ((x >> j) & 1))
    return v % 3


def g_table(N, mons, const=1):
    a = np.zeros(1 << N, dtype=np.uint8)
    a[0] = const
    for m in mons:
        a[sum(1 << i for i in m)] ^= 1
    for i in range(N):                     # Moebius: ANF -> truth table (subset sums)
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    return a


def check_pair(N, d, s, lin, quad, mons, const=1):
    if any(len(m) > d or len(m) == 0 for m in mons):
        return False
    if s < 2 and any(c % 3 for _, _, c in quad):
        return False
    if any(i == j for i, j, _ in quad):
        return False
    Fv = F_table(N, lin, quad)
    gv = g_table(N, mons, const)
    if Fv[0] != 0 or gv[0] != 1:
        return False
    bad = (Fv == 0) & (gv == 1)
    bad[0] = False
    return not bad.any()


def run_witness(files):
    ok_all = tam_all = True
    for fn in files:
        w = json.load(open(fn))
        N, d, s = w['N'], w['d'], w['s']
        lin, quad, mons = w['lin'], w['quad'], [tuple(m) for m in w['g']]
        ok = check_pair(N, d, s, lin, quad, mons)
        tam = []
        tam.append(('g_plus_1', check_pair(N, d, s, lin, quad, mons, const=0)))
        # zero out F entirely: then every x != 0 needs g(x) = 0, impossible for deg g < N
        tam.append(('F_zero', check_pair(N, d, s, [0] * N, [], mons)))
        if d >= 1 and any(len(m) == d for m in mons):
            tam.append(('claim_deg_minus_1', check_pair(N, d - 1, s, lin, quad, mons)))
        acc = [t for t, a in tam if a]
        ok_all &= ok; tam_all &= not acc
        print(f'{fn}: N={N} d={d} s={s} pair_ok={ok} tamper_accepted={acc}')
    print('VERIFIED' if ok_all else 'NOT_VERIFIED')
    print('TAMPER_REJECTED' if tam_all else 'TAMPER_ACCEPTED')


# ------------------------------------------------------------------ block duals
def block_Z(n, par):
    r = len(n); N = sum(n)
    pc = popc_table(N)
    x = np.arange(1 << N, dtype=np.int64)
    off = np.cumsum([0] + list(n))
    w = [pc[(x >> off[b]) & ((1 << n[b]) - 1)] for b in range(r)]
    # F = sum a_b w_b + sum be_b C(w_b, 2) + sum_{b<c} ga_bc w_b w_c, via math.comb tables
    ct = {b: np.array([comb(t, 2) for t in range(n[b] + 1)], dtype=np.int64) for b in range(r)}
    v = np.zeros(1 << N, dtype=np.int64); p = 0
    for b in range(r):
        v += par[p] * w[b]; p += 1
    for b in range(r):
        v += par[p] * ct[b][w[b]]; p += 1
    for b in range(r):
        for c in range(b + 1, r):
            v += par[p] * w[b] * w[c]; p += 1
    return (v % 3) == 0, N


def check_dual(inZ, N, pts, d):
    y = np.zeros(1 << N, dtype=np.uint8)
    np.bitwise_xor.at(y, np.asarray(pts, dtype=np.int64), 1)
    if y[0] != 1 or np.any(y.astype(bool) & ~inZ):
        return False
    a = y.copy()
    for i in range(N):                     # superset sums
        a = a.reshape(-1, 2, 1 << i); a[:, 0, :] ^= a[:, 1, :]; a = a.reshape(-1)
    return not np.any(a[popc_table(N) <= d])


def run_duals(files):
    ok_all = tam_all = True
    cnt = 0; kinds = {}
    for fn in files:
        for line in open(fn):
            c = json.loads(line)
            n, par, d, pts = tuple(c['n']), c['par'], c['d'], c['y']
            if pts is None:
                ok_all = False; print('MISSING', n, par); continue
            inZ, N = block_Z(n, par)
            ok = check_dual(inZ, N, pts, d)
            tam = [('drop_origin', check_dual(inZ, N, [p for p in pts if p != 0], d))]
            outside = np.nonzero(~inZ)[0]
            if len(outside):
                tam.append(('add_nonZ', check_dual(inZ, N, pts + [int(outside[0])], d)))
            pc = popc_table(N)
            low = [int(x) for x in np.nonzero(inZ & (pc <= d) & (pc >= 1))[0]]
            if low:
                tam.append(('toggle_low_Z_point', check_dual(inZ, N, pts + [low[0]], d)))
            acc = [t for t, a in tam if a]
            ok_all &= ok; tam_all &= not acc; cnt += 1
            kinds[c.get('kind')] = kinds.get(c.get('kind'), 0) + 1
            if not ok or acc:
                print(f'FAIL n={n} par={par} ok={ok} acc={acc}')
    print(f'dual certificates checked: {cnt} {kinds}')
    print('VERIFIED' if ok_all else 'NOT_VERIFIED')
    print('TAMPER_REJECTED' if tam_all else 'TAMPER_ACCEPTED')


if __name__ == '__main__':
    if sys.argv[1] == 'witness':
        run_witness(sys.argv[2:])
    elif sys.argv[1] == 'duals':
        run_duals(sys.argv[2:])
