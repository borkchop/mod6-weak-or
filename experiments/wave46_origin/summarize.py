"""Summarize sym.tsv: per (N,d) the family minimum K and descent data of its minimizers.

Columns in: N d poly K |R| dmin dmax alpha   (dmin = min over reducing shifts of o3(Z(Q_a)))
Out: N d Kmin floor(N/(d+1)) minimizers  best_dmin worst_dmin  tight(=2K+1)  at_2K  alpha_worst
"alpha_worst" is max over minimizers of dmin/K: the worst single-shift descent factor
among polynomials that actually bind the lower bound at (N,d).
"""
import sys
from collections import defaultdict
rows = defaultdict(list)
for line in open(sys.argv[1]):
    f = line.rstrip('\n').split('\t')
    if len(f) < 8 or not f[3]:
        continue
    N, d, poly, K, R, dmin, dmax, al = f
    if not dmin:
        continue
    rows[(int(N), int(d))].append((int(K), poly, int(R), int(dmin), int(dmax)))
print('N\td\tKmin\tkernel1\tc=N/K\t#min\tdmin_range\tTB_tight\tat_2K\talpha_worst')
for (N, d) in sorted(rows, key=lambda t: (t[1], t[0])):
    r = rows[(N, d)]
    K = min(x[0] for x in r)
    mins = [x for x in r if x[0] == K]
    dm = [x[3] for x in mins]
    tight = sum(1 for x in dm if x == 2 * K + 1)
    at2k = sum(1 for x in dm if x == 2 * K)
    print(f'{N}\t{d}\t{K}\t{N//(d+1)}\t{N/K:.2f}\t{len(mins)}\t{min(dm)}-{max(dm)}\t{tight}\t{at2k}\t{max(dm)/K:.3f}'
          + ('\tVIOLATION' if K < N // (d + 1) else ''))
