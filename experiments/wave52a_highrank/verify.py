#!/usr/bin/env python3
"""Independent brute-force verifier for Wave 52A pair witnesses.

Shares no code with engine.c or the SAT scripts. Evaluates F over F_3 and
g = 1+h over F_2 on every point of {0,1}^N. A pair is valid iff there is no
nonzero x with F(x) = 0 and g(x) = 1 (equivalently h(x) = 0).

Also reports symplectic rank of the quadratic part of h (rank of the polar
alternating matrix over F_2) and whether supp(F) ⊆ supp(g).

Negative control: bumping one F coefficient, or dropping one g monomial,
must produce at least one escape (unless the witness is degenerate).

usage:
  verify.py witness.json
  verify.py --dir witnesses/
"""
import json, os, sys, glob

def load(fn):
    w = json.load(open(fn))
    N = w['N']
    lin = [int(v) % 3 for v in w['lin']]
    Q = {}
    for item in w['quad']:
        i, j, v = int(item[0]), int(item[1]), int(item[2]) % 3
        if v:
            Q[(min(i, j), max(i, j))] = v
    g = []
    for m in w['g']:
        if isinstance(m, int):
            g.append(frozenset(i for i in range(N) if m >> i & 1))
        else:
            g.append(frozenset(int(i) for i in m))
    return w, N, lin, Q, g

def F_at(N, lin, Q, x):
    s = 0
    for i in range(N):
        if (x >> i) & 1:
            s += lin[i]
            for j in range(i + 1, N):
                if (x >> j) & 1:
                    s += Q.get((i, j), 0)
    return s % 3

def h_at(g, x):
    # h = g - 1, constant term of g is 1, so h is XOR of listed monomials
    s = 0
    for m in g:
        if all((x >> i) & 1 for i in m):
            s ^= 1
    return s

def polar_rank(N, g):
    A = [[0] * N for _ in range(N)]
    for m in g:
        if len(m) == 2:
            i, j = tuple(m)
            A[i][j] ^= 1
            A[j][i] ^= 1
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

def pfaffian4(N, g):
    B = [[0] * N for _ in range(N)]
    for m in g:
        if len(m) == 2:
            i, j = tuple(m)
            B[i][j] = B[j][i] = 1
    hits = []
    for a in range(N):
        for b in range(a + 1, N):
            for c in range(b + 1, N):
                for d in range(c + 1, N):
                    pf = (B[a][b] & B[c][d]) ^ (B[a][c] & B[b][d]) ^ (B[a][d] & B[b][c])
                    if pf:
                        hits.append((a, b, c, d))
    return hits

def escapes(N, lin, Q, g):
    esc = []
    z = 0
    for x in range(1, 1 << N):
        hx = h_at(g, x)
        if hx == 0:
            z += 1
            if F_at(N, lin, Q, x) == 0:
                esc.append(x)
    return esc, z

def support_contained(N, lin, Q, g):
    gset = set(g)
    for i, v in enumerate(lin):
        if v and frozenset([i]) not in gset:
            return False
    for (i, j), v in Q.items():
        if v and frozenset([i, j]) not in gset:
            return False
    return True

def degrees_ok(w, N, g, Q):
    d, s = w.get('d', 99), w.get('s', 2)
    if any(len(m) == 0 or len(m) > d for m in g):
        return False
    if any(i < 0 or i >= N for m in g for i in m):
        return False
    if s < 2 and Q:
        return False
    return True

def verify_one(fn, tamper=True):
    w, N, lin, Q, g = load(fn)
    esc, z = escapes(N, lin, Q, g)
    rk = polar_rank(N, g)
    pf = pfaffian4(N, g)
    contained = support_contained(N, lin, Q, g)
    degok = degrees_ok(w, N, g, Q)
    F0 = F_at(N, lin, Q, 0)
    h0 = h_at(g, 0)
    valid = (len(esc) == 0 and degok and F0 == 0 and h0 == 0)
    print(f"{os.path.basename(fn)}: N={N} d={w.get('d')} escapes={len(esc)} "
          f"|Z(h)\\0|={z} rank={rk} pf4={len(pf)} suppF_subseteq_suppg={contained} "
          f"deg_ok={degok} F(0)={F0} h(0)={h0} VALID={valid}")
    if esc:
        print(f"  first escapes: {esc[:8]}")
    tam_ok = True
    if tamper and valid:
        # mutate one F coefficient
        lin2 = lin[:]
        Q2 = dict(Q)
        if any(lin2):
            i = next(i for i, v in enumerate(lin2) if v)
            lin2[i] = (lin2[i] + 1) % 3
        elif Q2:
            k = next(iter(Q2))
            Q2[k] = (Q2[k] + 1) % 3
            if Q2[k] == 0:
                del Q2[k]
        else:
            lin2[0] = 1
        e2, _ = escapes(N, lin2, Q2, g)
        g2 = list(g)
        if g2:
            g2 = g2[1:]
        e3, _ = escapes(N, lin, Q, g2)
        tam_ok = (len(e2) > 0) and (len(e3) > 0 or not g)
        print(f"  TAMPER F -> escapes={len(e2)}; TAMPER drop g-monomial -> escapes={len(e3)}; "
              f"{'TAMPER_REJECTED' if tam_ok else 'TAMPER_FAILED'}")
    return valid, tam_ok, len(esc), rk

def main():
    args = sys.argv[1:]
    files = []
    if args and args[0] == '--dir':
        files = sorted(glob.glob(os.path.join(args[1], '*.json')))
    else:
        files = args
    if not files:
        print('no files'); sys.exit(1)
    all_ok = True
    any_valid = False
    for fn in files:
        valid, tam_ok, esc, rk = verify_one(fn)
        if valid:
            any_valid = True
            all_ok &= tam_ok
            print('VERIFIED' if tam_ok else 'VERIFY_TAMPER_FAIL')
        else:
            print(f'NOT_A_WITNESS escapes={esc} rank={rk}')
    sys.exit(0 if all_ok else 2)

if __name__ == '__main__':
    main()
