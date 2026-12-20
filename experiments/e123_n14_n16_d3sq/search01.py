"""Search A_D for a {0,1}-valued P (P(x) != 2 on all of {0,1}^N). usage: search01.py N D [cap]
Exhaustive over F_3^dim(A_D) by pruned DFS (dfs01.c). hard alarm(180)."""
import ctypes, json, os, signal, sys, time
import numpy as np
signal.alarm(180)
here = os.path.dirname(os.path.abspath(__file__))
lib = ctypes.CDLL(os.path.join(here, 'libdfs.so'))
u8 = np.ctypeslib.ndpointer(dtype=np.uint8, flags='C_CONTIGUOUS')
lib.dfs01.restype = ctypes.c_longlong
lib.dfs01.argtypes = [ctypes.c_int, ctypes.c_int, u8, ctypes.c_longlong, u8, ctypes.POINTER(ctypes.c_longlong)]


def evaluate(N, mons, coef):
    """values of sum_m coef[m] x^m on all x (zeta transform mod 3)."""
    t = np.zeros(1 << N, np.int64); t[mons] = coef
    idx = np.arange(1 << N)
    for i in range(N):
        s = (idx >> i) & 1 == 1
        t[s] += t[idx[s] ^ (1 << i)]
    return t % 3


def table(N, D):
    A = np.load(os.path.join(here, f'out/A_N{N}_D{D}.npz'))
    mons, sol, basis = A['mons'], A['sol'].astype(np.int64), A['basis'].astype(np.int64)
    cols = [evaluate(N, mons, sol)] + [evaluate(N, mons, b) for b in basis]
    return mons, sol, basis, np.stack(cols, axis=1).astype(np.uint8)   # (2^N, k+1)


if __name__ == '__main__':
    N, D = int(sys.argv[1]), int(sys.argv[2]); cap = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    mons, sol, basis, V = table(N, D)
    Vu, inv = np.unique(V, axis=0, return_inverse=True)
    k = basis.shape[0]
    t = np.zeros(max(k, 1), np.uint8); nodes = ctypes.c_longlong(0); t0 = time.time()
    r = lib.dfs01(k, len(Vu), np.ascontiguousarray(Vu), cap, t, ctypes.byref(nodes))
    res = dict(N=N, D=D, dimA=int(k), unique_points=int(len(Vu)), solutions=int(r), nodes=int(nodes.value), secs=round(time.time() - t0, 2))
    if r > 0:
        P = (sol + (t[:k].astype(np.int64) @ basis if k else 0)) % 3
        res['witness_terms'] = int(np.count_nonzero(P))
        np.savez_compressed(os.path.join(here, f'out/P01_N{N}_D{D}.npz'), mons=mons, coef=P)
    print(json.dumps(res)); open(os.path.join(here, 'results.jsonl'), 'a').write(json.dumps(res) + '\n')
