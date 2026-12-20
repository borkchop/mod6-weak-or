"""Attack 2, local search: min-conflicts over orbit coefficients c in F3^K (same orbits/oracle as
qfixed.py) minimising the number of zeros of b on a fixed sample of layer points (plus 1^37).
Zero conflicts on the sample -> re-check on fresh samples; survivors are saved for full verification.
usage: python3 qfixed_ls.py h [--drop37] [--m 20000] [--cap SEC] [--seed S] [--from-b0 R]
  --from-b0 R: restart from b0 = e2+e3+e4 with R random orbit coefficients changed
"""
import sys, time
import numpy as np
argv = sys.argv
src = open('qfixed.py').read().split('master = ')[0]
exec(src)  # orbits, row_of, sample, evaluate, L, K, orb, t0
m = int(argv[argv.index('--m') + 1]) if '--m' in argv else 20000
cap = float(argv[argv.index('--cap') + 1]) if '--cap' in argv else 60
seed = int(argv[argv.index('--seed') + 1]) if '--seed' in argv else 0
pts = sample(m)
R = np.array([[0] * K for _ in range(len(pts))], dtype=np.int8)
for i, x in enumerate(pts.tolist()):
    for o, v in row_of(int(x)).items(): R[i, o] = v
Rt = R.T.astype(np.int16).copy()
gen = np.random.default_rng(seed)
fromb0 = int(argv[argv.index('--from-b0') + 1]) if '--from-b0' in argv else None
sizes = np.zeros(K, dtype=np.int64)
for r_, T in enumerate(subs): sizes[orb[r_]] = len(T)
b0 = np.where(sizes == 1, 0, 1).astype(np.int16)
best_overall = None
while time.time() - t0 < cap:
    if fromb0 is None:
        c = gen.integers(0, 3, K).astype(np.int16)
    else:
        c = b0.copy()
        for j in gen.choice(K, size=min(fromb0, K), replace=False): c[j] = (c[j] + gen.integers(1, 3)) % 3
    val = (R.astype(np.int16) @ c) % 3
    zeros = int((val == 0).sum()); best = zeros; stall = 0
    while time.time() - t0 < cap and zeros > 0 and stall < 2000:
        # evaluate all K*2 single-coordinate moves
        bestmove = None; bestz = None
        for d in (1, 2):
            nv = (val[None, :] + d * Rt) % 3           # K x m
            z = (nv == 0).sum(axis=1)
            j = int(np.argmin(z))
            if bestz is None or z[j] < bestz: bestz, bestmove = int(z[j]), (j, d)
        if bestz >= zeros and gen.random() < 0.3:     # random walk step on a violated row
            viol = np.nonzero(val == 0)[0]; i = int(gen.choice(viol))
            js = np.nonzero(R[i])[0]; j = int(gen.choice(js)); d = int(gen.integers(1, 3))
        else:
            j, d = bestmove
        c[j] = (c[j] + d) % 3; val = (val + d * Rt[j]) % 3; zeros = int((val == 0).sum())
        if zeros < best: best = zeros; stall = 0
        else: stall += 1
    if best_overall is None or best < best_overall[0]: best_overall = (best, c.copy())
    if zeros == 0:
        fresh = sample(1_000_000); z2 = int((evaluate(c.tolist(), fresh) == 0).sum())
        print(f"  zero on sample; fresh 1M sample zeros={z2}", flush=True)
        if z2 == 0:
            np.save(f"core_runs/qfixed_ls_survivor_h{h}{'_drop37' if drop37 else ''}.npy", c.astype(np.int8))
            print(f"qfixed_ls h={h} K={K} SURVIVOR (saved) wall={time.time()-t0:.1f}s", flush=True); sys.exit(0)
print(f"qfixed_ls h={h} K={K}{' drop37' if drop37 else ''} m={len(pts)} best_zeros={best_overall[0]} wall={time.time()-t0:.1f}s", flush=True)
