"""Attack 1: lift a fixed pure-core root on c core sites to s free specials (d = 4).

Interchangeable-core model (see CORE_SCAN.md): F(y,w) = sum_{T subset y} sum_j coef(T,j) C(w,j)
mod 6, with |T| + j <= 4, and the T = {} row fixed to the root (0, B, H, G) and k = coef({},4).
Coefficients of the T != {} monomials are unknown; optionally they are tied along the orbits of
a permutation group Gamma on the specials. CEGAR (lincegar.py) with exact numpy checks on all
(y, w) points. A SAT model passing the exact check is written in core_scan's candidate format.

usage: python3 k0lift.py c s B H G k GROUP      GROUP in trivial, S10, S5xS5, S6xS4, C10, D10, C5x2, D5x2
"""
import sys, time, itertools
from math import comb
import numpy as np
from lincegar import LinCegar

c, s, B, H, G, k = map(int, sys.argv[1:7]); group = sys.argv[7]
D = 4

def gens(name):
    if name == 'trivial': return []
    def sym(block):  # generators of Sym(block)
        b = list(block); g1 = list(range(s)); g2 = list(range(s))
        if len(b) < 2: return []
        g1[b[0]], g1[b[1]] = b[1], b[0]
        for i, x in enumerate(b): g2[x] = b[(i + 1) % len(b)]
        return [g1, g2]
    if name == 'S10': return sym(range(s))
    if name == 'S5xS5': return sym(range(5)) + sym(range(5, s))
    if name == 'S6xS4': return sym(range(6)) + sym(range(6, s))
    if name == 'C10': return [[(i + 1) % s for i in range(s)]]
    if name == 'D10': return [[(i + 1) % s for i in range(s)], [(-i) % s for i in range(s)]]
    h = s // 2
    rot = [((i % h) + 1) % h + h * (i // h) for i in range(s)]
    ref = [(-(i % h)) % h + h * (i // h) for i in range(s)]
    if name == 'C5x2': return [rot]
    if name == 'D5x2': return [rot, ref]
    raise SystemExit('unknown group')

gs = gens(group)
monos = [(T, j) for t in range(1, D + 1) for T in itertools.combinations(range(s), t) for j in range(D - t + 1)]
# orbits of monomials under the group (j fixed)
orb = {}
nO = 0
for T, j in monos:
    if (T, j) in orb: continue
    frontier = [T]; seen = {T}
    while frontier:
        X = frontier.pop()
        for g in gs:
            Y = tuple(sorted(g[i] for i in X))
            if Y not in seen: seen.add(Y); frontier.append(Y)
    for Y in seen: orb[(Y, j)] = nO
    nO += 1
mask_of = lambda T: sum(1 << i for i in T)
# exact evaluation matrices over all points (y, w) != (0, 0)
pts = [(y, w) for y in range(1 << s) for w in range(c + 1) if y or w]
M = np.zeros((len(pts), nO), dtype=np.int64)
const = np.zeros(len(pts), dtype=np.int64)
mono_by_mask = {}
for (T, j), o in orb.items():
    mono_by_mask.setdefault(mask_of(T), []).append((j, o))
for p, (y, w) in enumerate(pts):
    const[p] = B * w + H * comb(w, 2) + G * comb(w, 3) + k * comb(w, 4)
    z = y
    while z:
        for j, o in mono_by_mask.get(z, ()):
            M[p, o] += comb(w, j)
        z = (z - 1) & y
M2 = M % 2; M3 = M % 3; k2 = const % 2; k3 = const % 3

def violations(a, cc):
    qv = (M2 @ np.array(a) + k2) % 2
    bv = (M3 @ np.array(cc) + k3) % 3
    return np.nonzero((qv == 0) & (bv == 0))[0]

t0 = time.time()
solver = LinCegar(nO, nO)
def add(p):
    row2 = [o for o in np.nonzero(M2[p])[0]]
    row3 = {int(o): int(M3[p, o]) for o in np.nonzero(M3[p])[0]}
    solver.add(row2, int(k2[p]), row3, int(k3[p]))
order = sorted(range(len(pts)), key=lambda p: (bin(pts[p][0]).count('1') + pts[p][1]))
for p in order[:64] + [len(pts) - 1]:
    add(p)
it = 0
while True:
    it += 1
    r = solver.solve()
    if r is None:
        print(f"k0lift c={c} s={s} root=({B},{H},{G}) k={k} group={group} orbits={nO} UNSAT iters={it} rows={solver.rows} wall={time.time()-t0:.2f}s", flush=True)
        break
    a, cc = r
    bad = violations(a, cc)
    if len(bad) == 0:
        print(f"k0lift c={c} s={s} root=({B},{H},{G}) k={k} group={group} CANDIDATE iters={it} wall={time.time()-t0:.2f}s", flush=True)
        terms = {0: [0, B, H, G]}
        for (T, j), o in orb.items():
            mm = mask_of(T)
            terms.setdefault(mm, [0, 0, 0, 0])
            terms[mm][j] = (3 * a[o] + 4 * cc[o]) % 6  # CRT: = a mod 2, = cc mod 3
        with open(f"core_runs/k0lift_candidate_{group}_{B}{H}{G}.txt", 'w') as f:
            f.write(f"candidate D=4 N={c+s} c={c} s={s} k={k}\n")
            for mm in sorted(terms):
                f.write(f"{mm} " + " ".join(map(str, terms[mm])) + "\n")
        break
    sel = sorted(bad, key=lambda p: bin(pts[p][0]).count('1') + pts[p][1])
    for p in list(sel[:24]) + list(sel[::max(1, len(sel) // 8)]):
        add(p)
