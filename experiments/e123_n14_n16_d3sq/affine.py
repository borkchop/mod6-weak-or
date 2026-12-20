"""A_D = {P : deg P <= D, P(0) = 1, P = 0 on Z(e1+e2+e3) minus 0} over F_3, via libf3.so.
usage: affine.py N D   (hard alarm(180)). Writes out/A_N{N}_D{D}.npz (monomials, particular, basis) or
the dual certificate (measure y on Z with zero degree-<=D moments and y(0) != 0)."""
import ctypes, itertools, os, signal, sys, time
import numpy as np
signal.alarm(180)
here = os.path.dirname(os.path.abspath(__file__))
lib = ctypes.CDLL(os.path.join(here, 'libf3.so'))
u8 = np.ctypeslib.ndpointer(dtype=np.uint8, flags='C_CONTIGUOUS')
lib.f3_solve.restype = ctypes.c_int
lib.f3_solve.argtypes = [ctypes.c_int, ctypes.c_int, u8, u8, u8, u8, ctypes.c_int, u8]


def zero_set(N):
    w = np.array([bin(x).count('1') for x in range(1 << N)])
    return np.nonzero(w % 4 == 0)[0]          # e1+e2+e3 = 0 mod 2 iff |x| = 0 mod 4 (Lucas)


def monomials(N, D):
    return [sum(1 << i for i in c) for d in range(D + 1) for c in itertools.combinations(range(N), d)]


def solve(N, D, maxdim=100000):
    Z = zero_set(N)                           # includes 0 (first)
    mons = np.array(monomials(N, D), dtype=np.int64)
    M = ((Z[:, None] & mons[None, :]) == mons[None, :]).astype(np.uint8)
    rhs = np.zeros(len(Z), np.uint8); rhs[0] = 1
    nc = len(mons)
    sol = np.zeros(nc, np.uint8); basis = np.zeros((min(maxdim, nc), nc), np.uint8); dual = np.zeros(len(Z), np.uint8)
    k = lib.f3_solve(nc, len(Z), np.ascontiguousarray(M), rhs, sol, basis, min(maxdim, nc), dual)
    return Z, mons, k, sol, basis[:max(k, 0)], dual


if __name__ == '__main__':
    N, D = int(sys.argv[1]), int(sys.argv[2])
    t = time.time(); Z, mons, k, sol, basis, dual = solve(N, D); dt = time.time() - t
    os.makedirs(os.path.join(here, 'out'), exist_ok=True)
    if k < 0:
        np.savez_compressed(os.path.join(here, f'out/dual_N{N}_D{D}.npz'), Z=Z, y=dual)
        print(f'N={N} D={D} |Z|={len(Z)} cols={len(mons)} INFEASIBLE (o > {D}); dual support={int(np.count_nonzero(dual))} {dt:.1f}s')
    else:
        np.savez_compressed(os.path.join(here, f'out/A_N{N}_D{D}.npz'), mons=mons, sol=sol, basis=basis)
        print(f'N={N} D={D} |Z|={len(Z)} cols={len(mons)} FEASIBLE dim(A_D)={k} {dt:.1f}s')
