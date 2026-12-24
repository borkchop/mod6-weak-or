#!/usr/bin/env python3
"""Local repair around a near-miss pair: mutate F and h, keep rank(h) >= rankmin.

Independent of engine.c. usage: repair.py near.json seconds seed rankmin
"""
import json, sys, random, math, time, os

def load(fn):
    w = json.load(open(fn))
    N = w['N']
    lin = [int(v) % 3 for v in w['lin']]
    Q = [[0] * N for _ in range(N)]
    for i, j, v in w['quad']:
        Q[i][j] = Q[j][i] = int(v) % 3
    g = [0] * (1 << N)
    for m in w['g']:
        mask = sum(1 << i for i in m)
        g[mask] = 1
    return w, N, lin, Q, g

def polar_rank(N, g):
    A = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            if g[(1 << i) | (1 << j)]:
                A[i][j] = A[j][i] = 1
    r = 0
    M = [row[:] for row in A]
    for c in range(N):
        piv = next((i for i in range(r, N) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(N):
            if i != r and M[i][c]:
                M[i] = [a ^ b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def eval_all(N, lin, Q, g, D):
    NX = 1 << N
    F = [0] * NX
    H = [0] * NX
    mons = [m for m in range(1, NX) if g[m] and bin(m).count('1') <= D]
    # actually g[] is coeff by mask; use all masks with coeff
    mons = [m for m in range(1, NX) if g[m]]
    for x in range(1, NX):
        s = 0
        h = 0
        for i in range(N):
            if (x >> i) & 1:
                s += lin[i]
                for j in range(i + 1, N):
                    if (x >> j) & 1:
                        s += Q[i][j]
        for m in mons:
            if (x & m) == m:
                h ^= 1
        F[x] = s % 3
        H[x] = h
    esc = [x for x in range(1, NX) if F[x] == 0 and H[x] == 0]
    return F, H, esc

def dump(path, N, D, lin, Q, g, esc, rk):
    w = {'N': N, 'd': D, 's': 2, 'escapes': esc, 'rank': rk,
         'lin': lin,
         'quad': [[i, j, Q[i][j]] for i in range(N) for j in range(i + 1, N) if Q[i][j]],
         'g': [[i for i in range(N) if (m >> i) & 1] for m in range(1, 1 << N) if g[m]]}
    json.dump(w, open(path, 'w'))

def main():
    fn, secs, seed, rankmin = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    w, N, lin, Q, g = load(fn)
    D = w['d']
    rng = random.Random(seed)
    F, H, esc = eval_all(N, lin, Q, g, D)
    best = len(esc)
    print(f'start escapes={best} rank={polar_rank(N,g)}', flush=True)
    t0 = time.time()
    T = 1.2
    it = 0
    best_state = (lin[:], [row[:] for row in Q], g[:], best)
    mons_h = [m for m in range(1, 1 << N) if bin(m).count('1') <= D]
    while time.time() - t0 < secs:
        it += 1
        if best == 0:
            break
        # pick an escape if any
        if esc and rng.random() < 0.7:
            x = rng.choice(esc)
        else:
            x = rng.randrange(1, 1 << N)
        if rng.random() < 0.5:
            # flip h monomial that divides x, or random
            cands = [m for m in mons_h if (x & m) == m] or mons_h
            m = rng.choice(cands)
            g[m] ^= 1
            if D >= 2 and polar_rank(N, g) < rankmin:
                g[m] ^= 1
                continue
            F, H, esc2 = eval_all(N, lin, Q, g, D)
            e2 = len(esc2)
            if e2 <= len(esc) or rng.random() < math.exp((len(esc) - e2) / T):
                esc = esc2
            else:
                g[m] ^= 1
        else:
            # change F coeff
            bits = [i for i in range(N) if (x >> i) & 1]
            if not bits:
                continue
            if len(bits) == 1 or rng.random() < 0.3:
                i = rng.choice(bits)
                old = lin[i]
                lin[i] = (lin[i] + 1 + rng.randrange(2)) % 3
                F, H, esc2 = eval_all(N, lin, Q, g, D)
                e2 = len(esc2)
                if e2 <= len(esc) or rng.random() < math.exp((len(esc) - e2) / T):
                    esc = esc2
                else:
                    lin[i] = old
            else:
                i, j = rng.sample(bits, 2)
                old = Q[i][j]
                Q[i][j] = Q[j][i] = (Q[i][j] + 1 + rng.randrange(2)) % 3
                F, H, esc2 = eval_all(N, lin, Q, g, D)
                e2 = len(esc2)
                if e2 <= len(esc) or rng.random() < math.exp((len(esc) - e2) / T):
                    esc = esc2
                else:
                    Q[i][j] = Q[j][i] = old
        if len(esc) < best:
            best = len(esc)
            best_state = (lin[:], [row[:] for row in Q], g[:], best)
            print(f'it={it} best={best} rank={polar_rank(N,g)} t={time.time()-t0:.1f}', flush=True)
        T *= 0.9995
        if T < 0.05:
            T = 0.8
    lin, Q, g, best = best_state[0], best_state[1], best_state[2], best_state[3]
    rk = polar_rank(N, g)
    out = f'repair_N{N}_s{seed}.json'
    dump(out, N, D, lin, Q, g, best, rk)
    print(f'DONE repair best={best} rank={rk} file={out}', flush=True)

if __name__ == '__main__':
    main()
