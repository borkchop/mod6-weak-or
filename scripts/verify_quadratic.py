#!/usr/bin/env python3
"""Independent checks for Wave 50 (shares no code with experiments/wave50_quadratic).

lemma            Low-rank lemma: if F = L + sum_{k<r} c_k (u_k . x)^2 (Boolean rank <= r), greedy zero-sum blocks
                 (Davenport: any 2r+3 vectors of F_3^{r+1} have a nonempty zero-sum subset) give a zero cube of
                 dimension >= floor(N/(2r+3)).  Builds the cube for random instances, checks F (from its monomial
                 coefficients, not from the forms) on every union.  Tamper: one cross coefficient between two blocks.
instances FILE   Recomputes o2(Z(F)) and the hitting threshold by dense F_2 elimination and compares with the
                 claims.  Tampers: claim o2 + 1, claim hit + 1.
Prints VERIFIED / TAMPER_REJECTED."""
import sys, json, itertools, random
from math import comb

def Fval(N, lin, Q, x):
    s = sum(lin[i] for i in range(N) if x >> i & 1)
    s += sum(c for (i, j), c in Q.items() if (x >> i & 1) and (x >> j & 1))
    return s % 3

def lemma(trials=40, seed=5):
    rnd = random.Random(seed); ok = True; tamper_caught = True
    for t in range(trials):
        N = rnd.randint(10, 36); r = rnd.randint(0, 3); m = r + 1
        L = [rnd.randrange(3) for _ in range(N)]
        U = [[rnd.randrange(3) for _ in range(N)] for _ in range(r)]; cs = [rnd.choice((1, 2)) for _ in range(r)]
        lin = list(L); Q = {}
        for u, c in zip(U, cs):
            for i in range(N):
                lin[i] = (lin[i] + c * u[i] * u[i]) % 3
                for j in range(i + 1, N): Q[(i, j)] = (Q.get((i, j), 0) + 2 * c * u[i] * u[j]) % 3
        vec = [tuple([L[i]] + [u[i] for u in U]) for i in range(N)]
        rest = list(range(N)); blocks = []
        while len(rest) >= 2 * m + 1:
            pool = rest[:2 * m + 1]; found = None
            for k in range(1, len(pool) + 1):
                for S in itertools.combinations(pool, k):
                    if all(sum(vec[i][c] for i in S) % 3 == 0 for c in range(m)): found = S; break
                if found: break
            if not found: ok = False; break
            blocks.append(found); rest = [i for i in rest if i not in found]
        T = len(blocks)
        if T < N // (2 * r + 3): ok = False
        masks = [sum(1 << i for i in B) for B in blocks]
        unions = [sum(masks[i] for i in range(T) if I >> i & 1) for I in range(1 << T)]
        if any(Fval(N, lin, Q, x) for x in unions): ok = False
        if T >= 2:
            a, b = blocks[0][0], blocks[1][0]; e = (min(a, b), max(a, b))
            Q2 = dict(Q); Q2[e] = (Q2.get(e, 0) + 1) % 3
            if not any(Fval(N, lin, Q2, x) for x in unions): tamper_caught = False
    print(f"low-rank lemma: {trials} random instances, zero cubes of dimension >= floor(N/(2r+3)) built and checked: {ok}")
    return ok, tamper_caught

def gf2_solvable(rows, rhs):
    """dense Gaussian elimination over F2: rows are lists of 0/1, returns True if rows * a = rhs solvable."""
    R = [r[:] + [b] for r, b in zip(rows, rhs)]; n = len(R[0]) - 1; piv = 0
    for c in range(n):
        p = next((i for i in range(piv, len(R)) if R[i][c]), None)
        if p is None: continue
        R[piv], R[p] = R[p], R[piv]
        for i in range(len(R)):
            if i != piv and R[i][c]: R[i] = [x ^ y for x, y in zip(R[i], R[piv])]
        piv += 1
    return not any(all(v == 0 for v in row[:n]) and row[n] for row in R)

def gf2_rank(cols):
    basis = []
    for v in cols:
        for b in basis:
            if v ^ b < v: v ^= b
        if v: basis.append(v); basis.sort(reverse=True)
    return len(basis)

def o2_and_hit(N, lin, Q):
    Z = [x for x in range(1 << N) if Fval(N, lin, Q, x) == 0]
    o2 = None
    for k in range(N + 1):
        mons = [m for d in range(k + 1) for m in itertools.combinations(range(N), d)]
        on = lambda x, m: all(x >> i & 1 for i in m)
        rows = [[1 if on(x, m) else 0 for m in mons] for x in Z]
        rhs = [1 if x == 0 else 0 for x in Z]
        if gf2_solvable(rows, rhs): o2 = k; break
    Zs = [x for x in Z if x]
    hitk = N
    for k in range(N + 1):
        mons = [m for d in range(k + 1) for m in itertools.combinations(range(N), d)]
        cols = [sum(1 << t for t, x in enumerate(Zs) if all(x >> i & 1 for i in m)) for m in mons]
        if gf2_rank(cols) < len(mons): hitk = k - 1; break
    return o2, hitk

def instances(path):
    ok = True; tamper_caught = True
    for I in json.load(open(path)):
        N = I['N']; Q = {(i, j): c for i, j, c in I['Q']}
        o, h = o2_and_hit(N, I['lin'], Q)
        good = (o == I['o2'] and h == I['hit'])
        tam = [o == I['o2'] + 1, h == I['hit'] + 1]
        print(f"{I['name']}: claimed o2={I['o2']} hit={I['hit']}  recomputed o2={o} hit={h}  {'ok' if good else 'MISMATCH'}")
        ok &= good; tamper_caught &= not any(tam)
    return ok, tamper_caught

if __name__ == '__main__':
    ok, t = lemma() if sys.argv[1] == 'lemma' else instances(sys.argv[2])
    print('VERIFIED' if ok else 'FAILED'); print('TAMPER_REJECTED' if t else 'TAMPER_ACCEPTED')
