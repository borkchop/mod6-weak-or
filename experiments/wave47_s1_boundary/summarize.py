#!/usr/bin/env python3
"""Merge the engine sweep (o2lin), the invariant sweep (invsolve) and the closed form.

usage: summarize.py ENGINE_RESULTS.tsv INVSOLVE.tsv OUTDIR
Writes OUTDIR/exact_N1_20.tsv, OUTDIR/certificates_N21_60.tsv, OUTDIR/min_by_N.tsv and prints
a summary.  f(n0,n1,n2) = n0 + min(n1,n2) + floor(|n1-n2|/3) is the product-dual lower bound;
Kreq = ceil((N-2)/3) is what N + 1 <= 3(d_q + 1) needs.
"""
import sys
from collections import defaultdict


def f(n0, n1, n2):
    return n0 + min(n1, n2) + abs(n1 - n2) // 3


def kreq(N):
    return max(0, -(-(N - 2) // 3))


eng = {}
for l in open(sys.argv[1]):
    t = l.split()
    if not t:
        continue
    N, n0, n1, n2 = map(int, t[:4])
    eng[(N, n0, n1, n2)] = t[4]          # exact value, or ">k" (lower bound only)
inv = {}
for l in open(sys.argv[2]):
    t = l.rstrip('\n').split('\t')
    N, n0, n1, n2, Kr, kd, kg = map(int, t[:7])
    inv[(N, n0, n1, n2)] = (kd, kg, t[7])
od = sys.argv[3]

viol, mism = [], []
rows = []
for N in range(1, 21):
    for n0 in range(N + 1):
        for n1 in range(N - n0 + 1):
            n2 = N - n0 - n1
            key = (N, n0, n1, n2)
            sym = (N, n0, max(n1, n2), min(n1, n2))
            lo = f(n0, n1, n2)                         # product dual (verified)
            kd, kg, st = inv[sym]
            hi = kg                                    # invariant g (verified)
            e = eng.get(key)
            src = 'certificates'
            if e is not None:
                if e.startswith('>'):
                    if int(e[1:]) + 1 > lo:
                        mism.append((key, e, lo))
                    src = f'engine o2{e} + certificates'
                else:
                    if int(e) != lo or int(e) != hi:
                        mism.append((key, e, lo, hi))
                    src = 'engine exact'
            exact = lo if lo == hi else None
            if lo < kreq(N):
                viol.append(key)
            rows.append((N, n0, n1, n2, lo, hi, exact, kreq(N), src, st))

with open(f'{od}/exact_N1_20.tsv', 'w') as w:
    w.write('N\tn0\tn1\tn2\to2_lower(product dual)\to2_upper(invariant g)\to2_exact\tKreq\tsource\tthree_block_dual_at_Kreq-1\n')
    for r in rows:
        w.write('\t'.join(map(str, r)) + '\n')

cert = []
for key, (kd, kg, st) in sorted(inv.items()):
    N, n0, n1, n2 = key
    if N < 21:
        continue
    lo = f(n0, n1, n2)
    if lo < kreq(N):
        viol.append(key)
    if kg != lo:
        mism.append((key, 'kg', kg, lo))
    cert.append((N, n0, n1, n2, kreq(N), lo, kg, kd, st))
with open(f'{od}/certificates_N21_60.tsv', 'w') as w:
    w.write('N\tn0\tn1\tn2\tKreq\tproduct_dual_K\tinvariant_g_deg\tthree_block_dual_max\tthree_block_dual_at_Kreq-1\n')
    for r in cert:
        w.write('\t'.join(map(str, r)) + '\n')

byN = defaultdict(list)
for r in rows:
    byN[r[0]].append(r)
for r in cert:
    byN[r[0]].append((r[0], r[1], r[2], r[3], r[5], r[6], r[5] if r[5] == r[6] else None, r[4], '', r[8]))
with open(f'{od}/min_by_N.tsv', 'w') as w:
    w.write('N\tmin_o2\tfloor(N/3)\tKreq\tslack 3(d+1)-(N+1)\tminimizers (n0,n1,n2)\tpartitions\tthree_block_dual_ok\n')
    for N in sorted(byN):
        R = byN[N]
        m = min(r[4] for r in R)
        arg = [f'({r[1]},{r[2]},{r[3]})' for r in R if r[4] == m]
        ok = sum(1 for r in R if r[9] == 'DUAL_OK')
        w.write(f'{N}\t{m}\t{N // 3}\t{kreq(N)}\t{3 * (m + 1) - (N + 1)}\t{" ".join(arg)}\t{len(R)}\t{ok}\n')

nE = sum(1 for v in eng.values() if not v.startswith('>'))
print(f'engine runs: {len(eng)} ({nE} exact, {len(eng) - nE} lower-bound-only)')
print(f'N=1..20 partitions: {len(rows)}, exact by matching certificates: {sum(1 for r in rows if r[6] is not None)}')
print(f'N=21..60 partitions (n1>=n2): {len(cert)}')
print(f'violations of N+1 <= 3(d+1): {len(viol)}')
print(f'engine/certificate mismatches: {len(mism)} {mism[:5]}')
