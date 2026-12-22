"""Greedy zero-cube lemma (F_3 side), its ceiling, and the first-moment barrier for product duals.

Lemma.  F over F_3, degree <= s, F(0) = 0, on N variables.  Put
    B_t = sum_{j=0}^{min(t, s-1)} C(t, j) (s - j).
If N >= sum_{t<T} (2 B_t + 1) then F vanishes on every union of some T disjoint nonempty blocks, so
o2(Z(F)) >= T  (collapse + F_2 Chevalley-Warning).  Hence
    M(d, s) <= G(d, s) := sum_{t=0}^{d} (2 B_t + 1) - 1.
Proof of the step: with blocks B_0..B_{t-1} already a zero cube, for S inside a fresh pool P the mixed
differences  D_I(S) = sum_{J subset I} (-1)^{|I-J|} [F(S u B_J) - F(B_J)],  |I| <= s-1, have degree
<= s - |I| in the indicator of S, vanish at S = {} and vanish identically for |I| >= s.  Boolean
Chevalley-Warning for the system gives a nonempty common zero once |P| > 2 sum_I (s - |I|) = 2 B_t,
and F(S u B_I) = F(B_I) + sum_{J subset I} D_J(S) = 0.

This script (1) tabulates G against the product bound, the design ceiling 2^d 2s + d and the
first-moment barrier, (2) runs the greedy on random F and checks the produced cubes independently."""
import sys, itertools, json, math
from math import comb
import numpy as np

def B(t, s): return sum(comb(t, j) * (s - j) for j in range(0, min(t, s - 1) + 1))
def G(d, s): return sum(2 * B(t, s) + 1 for t in range(d + 1)) - 1
def design(d, s): return 2 ** d * 2 * s + d
def product(d, s): return (d + 1) * (2 * s + 1) - 1
def barrier(d, s):
    """product duals cannot refute (d, s) on N variables unless N log_3(d+2) >= sum_{j=1}^s C(d+1, j)."""
    return math.ceil(sum(comb(d + 1, j) for j in range(1, s + 1)) / math.log(d + 2, 3))

def table():
    out = []
    for s in range(1, 9):
        for d in range(0, 13):
            out.append(dict(d=d, s=s, product=product(d, s), greedy=G(d, s), design=design(d, s), barrier=barrier(d, s)))
    return out

# ---------- greedy on an explicit F ----------
def rand_F(N, s, rng):
    F = {}
    for k in range(1, s + 1):
        for T in itertools.combinations(range(N), k):
            c = int(rng.integers(0, 3))
            if c: F[frozenset(T)] = c
    return F

def Fval(F, X):
    X = frozenset(X)
    return sum(c for T, c in F.items() if T <= X) % 3

def greedy(F, N, s, T, maxsize=7):
    blocks = []; used = set()
    for t in range(T):
        pool = [i for i in range(N) if i not in used]
        need = 2 * B(t, s) + 1
        if len(pool) < need: return blocks, 'pool exhausted'
        pool = pool[:need]
        Is = [I for j in range(0, min(t, s - 1) + 1) for I in itertools.combinations(range(t), j)]
        found = None
        for size in range(1, maxsize + 1):
            for S in itertools.combinations(pool, size):
                if all(Fval(F, set(S).union(*[blocks[i] for i in I])) == Fval(F, set().union(*[blocks[i] for i in I])) for I in itertools.combinations(range(t), 0)) and \
                   all(Fval(F, set(S).union(*[blocks[i] for i in I])) == 0 for r in range(t + 1) for I in itertools.combinations(range(t), r)):
                    found = set(S); break
            if found: break
        if not found: return blocks, f'no block of size <= {maxsize} in pool of {need}'
        blocks.append(found); used |= found
    return blocks, 'ok'

def check_cube(F, blocks):
    for r in range(len(blocks) + 1):
        for I in itertools.combinations(range(len(blocks)), r):
            if Fval(F, set().union(*[blocks[i] for i in I])) != 0: return False
    return True

if __name__ == '__main__':
    tab = table()
    json.dump(tab, open('data/ceilings.json', 'w'), indent=0)
    print("d=s diagonal:  product | greedy G | design 2^d*2s+d | product-dual barrier")
    for s in range(1, 9):
        r = next(x for x in tab if x['d'] == s and x['s'] == s)
        print(f"  s=d={s}: {r['product']:5d} | {r['greedy']:6d} | {r['design']:6d} | {r['barrier']:5d}")
    print("s=2 row (d=0..8): G =", [G(d, 2) for d in range(9)], " = d^2+6d+4:", all(G(d, 2) == d * d + 6 * d + 4 for d in range(50)))
    print("s=1 row: G = 3d+2:", all(G(d, 1) == 3 * d + 2 for d in range(50)), "; d=0 column: G = 2s:", all(G(0, s) == 2 * s for s in range(1, 50)))
    rng = np.random.default_rng(5)
    for (N, s, T) in [(30, 2, 4), (40, 2, 5), (36, 3, 3), (60, 3, 4)]:
        F = rand_F(N, s, rng)
        blocks, status = greedy(F, N, s, T)
        print(f"random F N={N} s={s}: target T={T} needs N>={sum(2*B(t,s)+1 for t in range(T))}; got {len(blocks)} blocks ({status}); sizes {[len(b) for b in blocks]}; independent cube check {check_cube(F, blocks)}")
