"""Structured quadratic families, scored by exact o2(Z(F)) (Wave 50 engine).
(a) overlapping squares  F = sum_B e_B (sum_{i in B} x_i)^2 + L  over incidence structures
(b) graph forms          F = sum w_i x_i + c * sum_{ij in E} x_i x_j  for named graphs (Paley, Petersen, Clebsch, ...)
For each structure: random signs/weights, keep the minimum o2.  Benchmark: o2 = ceil((N-4)/3)."""
import sys, os, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'wave48_interior'))
from f3lib import o2, zeta3, quad_coeffs
rng = np.random.default_rng(7)
def sq_form(N, blocks, eps, L):
    lin = list(L); Q = {}
    for B, e in zip(blocks, eps):
        for i in B: lin[i] = (lin[i] + e) % 3
        for i, j in itertools.combinations(sorted(B), 2): Q[(i, j)] = (Q.get((i, j), 0) + 2 * e) % 3
    return lin, Q
def o2F(N, lin, Q):
    r = o2(N, zeta3(quad_coeffs(N, lin, Q), N) == 0, bench(N))
    return 99 if r < 0 else r     # 99 = above benchmark
def bench(N): return -(-(N - 4) // 3)
def incidence():
    S = {}
    for a, b in [(3, 4), (4, 4), (3, 5), (4, 5), (3, 6), (4, 4)]:
        S[f'grid {a}x{b} rows+cols'] = (a * b, [[r * b + c for c in range(b)] for r in range(a)] + [[r * b + c for r in range(a)] for c in range(b)])
    fano = [[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]; S['Fano lines'] = (7, fano)
    pg23 = [sorted({(i + d) % 13 for d in (0, 1, 3, 9)}) for i in range(13)]; S['PG(2,3) lines'] = (13, pg23)
    ag = []; pts = [(x, y) for x in range(3) for y in range(3)]
    for dx, dy in [(0,1),(1,0),(1,1),(1,2)]:
        seen = set()
        for p0 in pts:
            line = frozenset(((p0[0] + t*dx) % 3, (p0[1] + t*dy) % 3) for t in range(3))
            if line not in seen: seen.add(line); ag.append(sorted(3*x+y for x, y in line))
    S['AG(2,3) lines'] = (9, ag)
    for n in (5, 6):
        E = list(itertools.combinations(range(n), 2)); S[f'K{n} edges, stars'] = (len(E), [[t for t, e in enumerate(E) if v in e] for v in range(n)])
    pts16 = list(range(16)); hyp = []
    for a in range(1, 16):
        for c in (0, 1): hyp.append([x for x in pts16 if (bin(a & x).count('1') + c) % 2 == 0])
    S['F2^4 affine hyperplanes (RM)'] = (16, hyp)
    S['F2^4 2-flats subset (RM)'] = (16, [[x for x in pts16 if (x & 3) == v] for v in range(4)] + [[x for x in pts16 if (x >> 2) == v] for v in range(4)] + [[x for x in pts16 if ((x ^ (x >> 2)) & 3) == v] for v in range(4)])
    return S
def graphs():
    G = {}
    for p in (5, 9, 13, 17):
        if p == 9:
            F9 = [(a, b) for a in range(3) for b in range(3)]
            def mul(u, v): return ((u[0]*v[0] + 2*u[1]*v[1]) % 3, (u[0]*v[1] + u[1]*v[0]) % 3)  # F9 = F3[i], i^2 = -1 -> 2
            sq = {mul(u, u) for u in F9 if u != (0, 0)}
            E = [(i, j) for i in range(9) for j in range(i + 1, 9) if ((F9[i][0]-F9[j][0]) % 3, (F9[i][1]-F9[j][1]) % 3) in sq]
        else:
            qr = {(x * x) % p for x in range(1, p)}; E = [(i, j) for i in range(p) for j in range(i + 1, p) if (j - i) % p in qr]
        G[f'Paley({p})'] = (p, E)
    pet = [(i, (i+1) % 5) for i in range(5)] + [(5+i, 5+(i+2) % 5) for i in range(5)] + [(i, i+5) for i in range(5)]
    G['Petersen'] = (10, pet)
    cl = [(i, j) for i in range(16) for j in range(i+1, 16) if bin(i ^ j).count('1') in (1, 4)]; G['Clebsch(16)'] = (16, cl)
    for n in (11, 12, 14): G[f'cycle C{n}'] = (n, [(i, (i+1) % n) for i in range(n)])
    for n in (12, 14): G[f'circulant C{n}(1,3)'] = (n, [(i, (i+s) % n) for i in range(n) for s in (1, 3) if i < (i+s) % n] + [((i+s) % n, i) for i in range(n) for s in (1, 3) if i > (i+s) % n])
    G['Petersen line graph-ish K5 complement L(K5)'] = (10, [(a, b) for a, b in itertools.combinations(range(10), 2) if set(list(itertools.combinations(range(5), 2))[a]) & set(list(itertools.combinations(range(5), 2))[b])])
    return G
if __name__ == '__main__':
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    for name, (N, blocks) in incidence().items():
        if N > 18: continue
        best = 99
        for t in range(trials):
            eps = rng.integers(1, 3, size=len(blocks)); L = rng.integers(0, 3, size=N) if t % 2 else np.zeros(N, int)
            best = min(best, o2F(N, *sq_form(N, blocks, eps, L)))
        print(json.dumps(dict(family='squares', structure=name, N=N, min_o2=(best if best < 99 else f'>{bench(N)}'), benchmark=bench(N), beats=best < bench(N))), flush=True)
    for name, (N, E) in graphs().items():
        if N > 18: continue
        best = 99
        for t in range(trials):
            w = rng.integers(0, 3, size=N); c = int(rng.integers(1, 3))
            best = min(best, o2F(N, [int(v) for v in w], {(min(i, j), max(i, j)): c for i, j in E}))
        print(json.dumps(dict(family='graph', structure=name, N=N, min_o2=(best if best < 99 else f'>{bench(N)}'), benchmark=bench(N), beats=best < bench(N))), flush=True)
