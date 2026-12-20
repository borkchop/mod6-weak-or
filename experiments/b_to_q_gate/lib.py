"""ctypes wrapper for d2solve.c plus F_3 polynomial evaluation on {0,1}^N."""
import ctypes, os, numpy as np
_here = os.path.dirname(os.path.abspath(__file__))
_lib = ctypes.CDLL(os.path.join(_here, 'libd2.so'))
_u8 = np.ctypeslib.ndpointer(dtype=np.uint8, flags='C_CONTIGUOUS')
_lib.d2.restype = ctypes.c_int
_lib.d2.argtypes = [ctypes.c_int, _u8, ctypes.c_int, _u8, _u8, ctypes.c_uint64]
_lib.feasible.restype = ctypes.c_int
_lib.feasible.argtypes = [ctypes.c_int, _u8, ctypes.c_int, _u8, ctypes.c_uint64]


def truth_f3(N, coeffs):
    """coeffs: dict monomial mask -> coefficient mod 3. Returns b(x) mod 3 for all x (zeta transform)."""
    t = np.zeros(1 << N, dtype=np.int64)
    for m, c in coeffs.items():
        t[m] = (t[m] + c) % 3
    idx = np.arange(1 << N)
    for i in range(N):
        sel = (idx >> i) & 1 == 1
        t[sel] = (t[sel] + t[idx[sel] ^ (1 << i)]) % 3
    return t


def S_of(N, coeffs):
    t = truth_f3(N, coeffs)
    S = (t == 0).astype(np.uint8)
    S[0] = 0
    return S


def d2(N, S, kcap=None, seed=1):
    """Returns (d, q_coeff_array, u_indicator_array)."""
    P = 1 << N
    q = np.zeros(P, np.uint8); u = np.zeros(P, np.uint8)
    d = _lib.d2(N, np.ascontiguousarray(S, np.uint8), kcap or N, q, u, seed)
    return d, q, u


def feasible(N, S, k, seed=1):
    q = np.zeros(1 << N, np.uint8)
    return _lib.feasible(N, np.ascontiguousarray(S, np.uint8), k, q, seed), q
