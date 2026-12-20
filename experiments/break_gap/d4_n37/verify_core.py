"""Independent check of a core_scan candidate (reads its stdout).

Rebuilds F(y, w) = sum_{z subset y} sum_j t[z][j] C(w, j) + k C(w, D) mod 6 directly
from the monomial table, checks the degree bound |z| + j <= D and R_0(0) = 0, and
tests every (special mask y, core weight w) != (0, 0).  Then expands the model into
explicit q (mod 2) and b (mod 3) polynomials on N variables and evaluates them at
random points and at every point of weight <= 3 as a spot check of the expansion.
usage: python3 verify_core.py candidate.txt
"""
import sys, random, itertools
from math import comb

lines = [l.split() for l in open(sys.argv[1]) if l.strip()]
head = next(l for l in lines if l[0] == 'candidate')
kv = dict(x.split('=') for x in head[1:])
D, N, c, s, k = (int(kv[x]) for x in ('D', 'N', 'c', 's', 'k'))
terms = {}
for l in lines:
    if l[0].isdigit():
        terms[int(l[0])] = [int(x) % 6 for x in l[1:1+D]]
assert terms[0][0] == 0, "constant term must vanish"
for z, t in terms.items():
    for j, x in enumerate(t):
        assert x == 0 or bin(z).count('1') + j <= D, ("degree", z, j)
bad = 0
for y in range(1 << s):
    subs = [z for z in terms if z & y == z]
    R = [sum(terms[z][j] for z in subs) % 6 for j in range(D)]
    for w in range(c + 1):
        if y == 0 and w == 0: continue
        v = (sum(R[j] * comb(w, j) for j in range(D)) + k * comb(w, D)) % 6
        if v == 0: bad += 1
print(f"grid check D={D} N={N} {c}+{s}: {bad} zeros mod 6 over {(1<<s)*(c+1)-1} (y,w) pairs")
# explicit polynomial: monomial x_T x_U (T special, U core, |U| = j) has coefficient terms[T][j] (j<D) or k (T empty, j=D)
def F(x):
    xs, xc = x[:s], x[s:]
    y = sum(b << i for i, b in enumerate(xs))
    tot = 0
    for z, t in terms.items():
        if z & y != z: continue
        for j in range(D):
            if t[j]: tot += t[j] * comb(sum(xc), j)   # sum over j-subsets of core of prod x_U = C(w, j)
    tot += k * comb(sum(xc), D)
    return tot % 6
rng = random.Random(1)
pts = [[rng.randint(0, 1) for _ in range(N)] for _ in range(20000)]
for r in range(1, 4):
    for T in itertools.combinations(range(N), r):
        x = [0]*N
        for i in T: x[i] = 1
        pts.append(x)
z = sum(1 for x in pts if any(x) and F(x) == 0)
print(f"explicit spot check: {z} zeros over {len(pts)} points")
print("VERIFIED" if bad == 0 and z == 0 else "FAILED")
