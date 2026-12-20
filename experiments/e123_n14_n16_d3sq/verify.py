"""Independent verifier (imports nothing from affine.py / search01.py / core.py / the C code).

lower N D : the stored A_D = P0 + span(basis) is (i) inside the separator space, (ii) independent,
            (iii) complete: rank of a random F_3 combination R*M of the constraint rows is
            >= cols - k, so the null space has dimension exactly k; and (iv) on the stored core
            X, every one of the 3^k elements of A_D takes the value 2 somewhere. Hence no
            {0,1}-valued P of degree <= D separates the origin from Z minus 0.
dual N D  : y on Z with all moments of degree <= D zero and y(0) != 0, so o(Z) > D.
sepwit    : a stored polynomial is a ({0,1}-valued) separator of the claimed degree.
bwit      : b = e_3 has b(0) = 0, b != 0 on Z minus 0 (all 2^N points), degree 3.
Every check is followed by a tampered copy that must be rejected."""
import itertools, json, signal, sys
import numpy as np
signal.alarm(180)
rng = np.random.default_rng(12345)


def Zpts(N):
    x = np.arange(1 << N); w = np.array([bin(int(v)).count('1') for v in x])
    return x[w % 4 == 0]


def incid(pts, mons):
    return ((pts[:, None] & mons[None, :]) == mons[None, :]).astype(np.int64)


def rank3(A):
    A = (np.array(A, dtype=np.int64) % 3).astype(np.int16); r = 0
    for c in range(A.shape[1]):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        p = r + nz[0]; A[[r, p]] = A[[p, r]]
        if A[r, c] == 2: A[r] = (A[r] * 2) % 3
        below = np.nonzero(A[r + 1:, c])[0] + r + 1
        if len(below): A[below] = (A[below] - A[below, c:c + 1] * A[r]) % 3
        r += 1
        if r == A.shape[0]: break
    return r


def lower(N, D, basis_drop=0, core_drop=0, p0_flip=False):
    A = np.load(f'out/A_N{N}_D{D}.npz'); core = json.load(open(f'out/core_N{N}_D{D}.json'))
    mons, P0, B = A['mons'].astype(np.int64), A['sol'].astype(np.int64) % 3, A['basis'].astype(np.int64) % 3
    if p0_flip: P0 = P0.copy(); P0[len(P0) // 2] = (P0[len(P0) // 2] + 1) % 3
    if basis_drop: B = B[:-basis_drop]
    X = np.array(core['core_points'][core_drop:], dtype=np.int64)
    if any(bin(int(m)).count('1') > D for m in mons): return False, 'monomial above D'
    Z = Zpts(N); M = incid(Z, mons); k = B.shape[0]
    tgt = np.zeros(len(Z), np.int64); tgt[Z == 0] = 1
    if not np.array_equal((M @ P0) % 3, tgt): return False, 'P0 not a separator'
    if k and np.any((M @ B.T) % 3): return False, 'basis vector not in null space'
    if k and rank3(B) != k: return False, 'basis dependent'
    R = rng.integers(0, 3, size=(len(mons) + 8, len(Z)))
    RM = np.remainder(R.astype(np.float64) @ M.astype(np.float64), 3)
    if rank3(RM) < len(mons) - k: return False, f'completeness: rank(RM) < cols - k'
    MX = incid(X, mons); v0 = (MX @ P0) % 3; VB = (MX @ B.T) % 3     # |X| x k
    for hi in itertools.product(range(3), repeat=max(0, k - 10)):
        h = np.array(hi, dtype=np.int64)
        lo = np.array(list(itertools.product(range(3), repeat=min(k, 10))), dtype=np.int64)
        T = np.concatenate([np.broadcast_to(h, (len(lo), len(h))), lo], axis=1) if len(h) else lo
        vals = (v0[None, :] + T @ VB.T) % 3
        if np.any(~(vals == 2).any(axis=1)): return False, 'some P in A_D avoids 2 on the core'
    return True, f'k={k}, cols={len(mons)}, |core|={len(X)}, all 3^{k} elements hit 2 on the core'


def dual(N, D, tamper=False):
    d = np.load(f'out/dual_N{N}_D{D}.npz'); Z, y = d['Z'].astype(np.int64), d['y'].astype(np.int64)
    if tamper: y = y.copy(); i = int(np.nonzero(y)[0][-1]); y[i] = (y[i] + 1) % 3
    if not np.array_equal(Z, Zpts(N)): return False, 'support not Z'
    mons = np.array([sum(1 << i for i in c) for e in range(D + 1) for c in itertools.combinations(range(N), e)], dtype=np.int64)
    if np.any((y @ incid(Z, mons)) % 3): return False, 'nonzero moment'
    if y[Z == 0][0] % 3 == 0: return False, 'y(0) = 0'
    return True, f'support {int(np.count_nonzero(y))}'


def sepwit(N, path, D, tamper=False, need01=True):
    d = np.load(path); mons, c = d['mons'].astype(np.int64), d['coef'].astype(np.int64) % 3
    if tamper: c = c.copy(); i = int(np.nonzero(c)[0][-1]); c[i] = (c[i] + 1) % 3
    if any(bin(int(m)).count('1') > D for m, cc in zip(mons, c) if cc): return False, 'degree'
    keep = c != 0; mons, c = mons[keep], c[keep]
    x = np.arange(1 << N, dtype=np.int64); v = np.zeros(1 << N, np.int64)
    for s0 in range(0, 1 << N, 2048):
        v[s0:s0 + 2048] = (incid(x[s0:s0 + 2048], mons) @ c) % 3
    w = np.array([bin(int(t)).count('1') for t in x])
    if v[0] != 1 or np.any(v[(w % 4 == 0) & (x != 0)]): return False, 'not a separator'
    if need01 and np.any(v == 2): return False, 'takes value 2'
    return True, 'separator' + (', {0,1}-valued' if need01 else '') + f', {len(mons)} terms'


def bwit(N, tamper=False):
    mons = np.array([sum(1 << i for i in c) for c in itertools.combinations(range(N), 3)], dtype=np.int64)
    c = np.ones(len(mons), np.int64)
    if tamper: c[0] = 0
    x = np.arange(1 << N, dtype=np.int64); v = (incid(x, mons) @ c) % 3
    Z = Zpts(N)
    if v[0] != 0: return False, 'b(0) != 0'
    bad = int(np.sum(v[Z[Z != 0]] == 0))
    return bad == 0, f'zeros of b on Z minus 0: {bad}'


def bgen(N, path, D, tamper=False):
    d = np.load(path); mons, c = d['mons'].astype(np.int64), d['coef'].astype(np.int64) % 3
    x = np.arange(1 << N, dtype=np.int64); Z = Zpts(N); Z = Z[Z != 0]
    v = (incid(x, mons) @ c) % 3
    if tamper:  # shift one linear coefficient so that b vanishes at the first weight-4 zero z (degree kept)
        z = int(Z[0]); i = (z & -z).bit_length() - 1
        mons = np.append(mons, 1 << i); c = np.append(c, (-v[z]) % 3); v = (incid(x, mons) @ c) % 3
    if any(bin(int(m)).count('1') > D or m == 0 for m, cc in zip(mons, c) if cc): return False, 'degree/constant'
    bad = int(np.sum(v[Z] == 0))
    return v[0] == 0 and bad == 0, f'deg<={D}, zeros of b on Z minus 0: {bad}'


if __name__ == '__main__':
    job = sys.argv[1]; args = [a for a in sys.argv[2:]]
    if job == 'lower':
        N, D = int(args[0]), int(args[1])
        tests = [('claim', {}), ('tamper: drop a basis vector', dict(basis_drop=1)),
                 ('tamper: drop a core point', dict(core_drop=1)), ('tamper: flip a P0 coefficient', dict(p0_flip=True))]
        if np.load(f'out/A_N{N}_D{D}.npz')['basis'].shape[0] == 0: tests = [t for t in tests if 'basis' not in t[0]]
        out = [(n, lower(N, D, **kw)) for n, kw in tests]
    elif job == 'dual':
        N, D = int(args[0]), int(args[1]); out = [('claim', dual(N, D)), ('tamper', dual(N, D, True))]
    elif job == 'sepwit':
        N, path, D = int(args[0]), args[1], int(args[2]); n01 = len(args) < 4 or args[3] != 'any'
        out = [('claim', sepwit(N, path, D, need01=n01)), ('tamper', sepwit(N, path, D, True, need01=n01))]
    elif job == 'bgen':
        N, path, D = int(args[0]), args[1], int(args[2]); out = [('claim', bgen(N, path, D)), ('tamper', bgen(N, path, D, True))]
    elif job == 'bwit':
        N = int(args[0]); out = [('claim', bwit(N)), ('tamper', bwit(N, True))]
    ok = out[0][1][0] and not any(r[0] for _, r in out[1:])
    line = f"{job} {' '.join(args)}: {'PASS' if ok else 'FAIL'} :: " + ' | '.join(f'{n}: {r[0]} ({r[1]})' for n, r in out)
    print(line); open('verify.out', 'a').write(line + '\n')
