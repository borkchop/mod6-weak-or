# summarize rd_highrank "rand" output by rmin
import sys,re,collections
for fn in sys.argv[1:]:
    rows=[dict(re.findall(r'([|\w]+)=([\d.]+)',l)) for l in open(fn) if l.startswith('N=')]
    if not rows: continue
    by=collections.defaultdict(list)
    for r in rows: by[int(r['rmin'])].append(r)
    N=int(rows[0]['N']); print(f"== {fn}: N={N}, {len(rows)} random b")
    print(" rmin   n  cons  kappa=0  |Z|/2^N  cube-bias  3^(-r/2)  mean rB  mmin values")
    for k in sorted(by):
        L=by[k]
        print(f" {k:4d} {len(L):3d} {sum(int(r['cons']) for r in L):5d} {sum(r['kappa']=='0' for r in L):8d}   {sum(int(r['|Z|']) for r in L)/len(L)/2**N:.3f}    {sum(float(r['bias']) for r in L)/len(L):.4f}    {3**(-k/2):.4f}   {sum(int(r['rB']) for r in L)/len(L):5.1f}   {sorted(set(int(r['mmin']) for r in L))}")
