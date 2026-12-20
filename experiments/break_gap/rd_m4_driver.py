# Exhaustive m = 4 run of rd_lowrank, split into subtree jobs so that no single process runs longer than ~45 s.
# Each job is (prefix, weight): rd_lowrank with PREFIX=prefix and a CPU budget.  If the job finishes, its counts
# (which include the prefix node itself) are added.  If it aborts, only the prefix node is counted and its canonical
# valid children (CHILDREN=1, each with orbit weight |Stab|/|Aut|) are queued instead.  The union of finished
# subtrees plus counted split nodes is exactly the orderly-generation tree, so totals are exact.
# usage: python3 rd_m4_driver.py classes_file Nmax dump_n out_prefix [workers] [budget_s]
import sys, subprocess, re, os, collections
from concurrent.futures import ThreadPoolExecutor
cls_file, Nmax, dumpn, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
workers = int(sys.argv[5]) if len(sys.argv) > 5 else 4
budget = float(sys.argv[6]) if len(sys.argv) > 6 else 40
EXE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rd_lowrank')
def run(m, z, prefix, children=False):
    env = dict(os.environ, PREFIX=prefix, DUMP=str(dumpn))
    if children: env['CHILDREN'] = '1'
    r = subprocess.run([EXE, str(m), z, str(Nmax), str(budget)], env=env, capture_output=True, text=True, timeout=58)
    return r.stdout
def job(m, z, prefix, w):
    out = run(m, z, prefix)
    if 'ABORTED' not in out:
        orb = dict(map(int, t.split(':')) for t in re.search(r'orbits\) by N: (.*)', out).group(1).split())
        mul = {int(a): float(b) for a, b in (t.split(':') for t in re.search(r'weighted\) by N: (.*)', out).group(1).split())}
        dumps = [l[5:] for l in out.splitlines() if l.startswith('dump ')]
        return ('done', prefix, orb, mul, dumps, re.search(r'time=([\d.]+)', out).group(1))
    kids = []
    for l in run(m, z, prefix, children=True).splitlines():
        if l.startswith('child '):
            _, p, wt = l.split(); kids.append((p, float(wt)))
    return ('split', prefix, w, kids)
log = open(outp + '.log', 'w')
for line in open(cls_file):
    m, z, lab = line.split()
    orb, mul, dumps = collections.Counter(), collections.Counter(), []
    pending, njobs, nsplit = [('', 1.0)], 0, 0
    with ThreadPoolExecutor(workers) as ex:
        while pending:
            futs = [ex.submit(job, int(m), z, p, w) for p, w in pending]
            pending = []
            for f in futs:
                res = f.result(); njobs += 1
                if res[0] == 'done':
                    _, p, o, mu, d, t = res
                    orb.update(o); mul.update(mu); dumps += d
                    print(f'{lab} done prefix={p or "-"} time={t}s', file=log, flush=True)
                else:
                    _, p, w, kids = res; nsplit += 1
                    n0 = len(p.split(',')) if p else 0
                    orb[n0] += 1; mul[n0] += w
                    if n0 == dumpn: dumps.append(p.replace(',', ' '))
                    pending += kids
                    print(f'{lab} split prefix={p or "-"} -> {len(kids)} children', file=log, flush=True)
    nmax = max(n for n in orb if orb[n])
    s = (f'{lab} m={m} Z={z}: Nmax={nmax} (exhaustive; {njobs} jobs, {nsplit} split)\n'
         f'  orbits by N: ' + ' '.join(f'{n}:{orb[n]}' for n in sorted(orb)) + '\n'
         f'  multisets by N: ' + ' '.join(f'{n}:{mul[n]:.0f}' for n in sorted(mul)) + '\n')
    print(s, end='', flush=True)
    with open(outp + '.txt', 'a') as fo: fo.write(s)
    with open(f'{outp}_dump{dumpn}_{lab}.txt', 'w') as fo: fo.write('\n'.join(dumps) + ('\n' if dumps else ''))
