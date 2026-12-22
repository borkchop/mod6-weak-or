#!/usr/bin/env python3
"""Independent checks for Wave 49 (shares no code with experiments/wave49_f3side).

witness FILE...   symmetric pair F = sum_k a_k e_k (mod 3), g = sum_j b_j e_j (mod 2) on N variables.
                  Checks degrees, F(0) = 0, g(0) = 1, and for every weight 1..N: F != 0 or g = 0 (valid because
                  e_k(x) depends only on |x|).  For N <= 16 also evaluates both polynomials monomial by monomial
                  on the whole cube.  Tampers: g + 1, claim N + 1, a_1 + 1, claim deg g <= d - 1.
ceiling           re-derives the greedy zero-cube ceiling and compares it with the Tardos-Barrington threshold.
Prints VERIFIED / TAMPER_REJECTED."""
import sys, json, itertools
from math import comb

def weight_ok(a, b, N, d, s):
    if any(a[k] % 3 for k in range(len(a)) if k > s) or any(b[j] % 2 for j in range(len(b)) if j > d): return False
    if a[0] % 3 != 0: return False
    if sum(b[j] * comb(0, j) for j in range(len(b))) % 2 != 1: return False
    for w in range(1, N + 1):
        F = sum(a[k] * comb(w, k) for k in range(len(a))) % 3
        g = sum(b[j] * comb(w, j) for j in range(len(b))) % 2
        if F == 0 and g == 1: return False
    return True

def cube_ok(a, b, N):
    monF = [(a[k], m) for k in range(len(a)) if a[k] % 3 for m in itertools.combinations(range(N), k)]
    monG = [(b[j], m) for j in range(len(b)) if b[j] % 2 for m in itertools.combinations(range(N), j)]
    for x in range(1 << N):
        on = lambda m: all(x >> i & 1 for i in m)
        F = sum(c for c, m in monF if on(m)) % 3
        g = sum(c for c, m in monG if on(m)) % 2
        if x == 0:
            if F != 0 or g != 1: return False
        elif F == 0 and g == 1: return False
    return True

def witness(files):
    ok = True; tamper_ok = True
    for f in files:
        W = json.load(open(f)); a, b, N, d, s = W['F_elem'], W['g_elem'], W['N'], W['d'], W['s']
        good = weight_ok(a, b, N, d, s) and (N > 16 or cube_ok(a, b, N))
        bound = (d + 1) * (2 * s + 1) - 1
        tam = {
            'g_plus_1': weight_ok(a, [(b[0] + 1) % 2] + b[1:], N, d, s),
            'claim_N_plus_1': weight_ok(a, b, N + 1, d, s),
            'perturb_a1': weight_ok([a[0], (a[1] + 1) % 3] + a[2:], b, N, d, s),
            'claim_deg_d_minus_1': d >= 1 and weight_ok(a, b, N, d - 1, s),
        }
        acc = [k for k, v in tam.items() if v]
        print(f"{f}: d={d} s={s} N={N} product bound={bound} pair_ok={good} attains_bound={N == bound} tamper_accepted={acc}")
        ok &= good and N == bound; tamper_ok &= not acc
    return ok, tamper_ok

def ceiling():
    def B(t, s): return sum(comb(t, j) * (s - j) for j in range(min(t, s - 1) + 1))
    def G(d, s): return sum(2 * B(t, s) + 1 for t in range(d + 1)) - 1
    ok = all(G(d, d) == (d + 1) * (2 ** (d + 1) - 1) - 1 for d in range(1, 80))
    ok &= all(G(d, 1) == 3 * d + 2 for d in range(80)) and all(G(0, s) == 2 * s for s in range(1, 80))
    tamper = G(5, 5) + 1 == 6 * 63 - 1          # an off-by-one claim must be rejected
    print(f"greedy ceiling == TB threshold for d <= 79, s = 1 row = 3d+2, d = 0 column = 2s: {ok}")
    return ok, not tamper

if __name__ == '__main__':
    mode = sys.argv[1]
    ok, t = witness(sys.argv[2:]) if mode == 'witness' else ceiling()
    print('VERIFIED' if ok else 'FAILED'); print('TAMPER_REJECTED' if t else 'TAMPER_ACCEPTED')
