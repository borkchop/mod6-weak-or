"""Shared exact arithmetic for the strike-6 hunt. Not imported by verify.py."""
from __future__ import annotations

import json
import signal
import time
from math import comb
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"
WIT = HERE / "witnesses"
ART.mkdir(exist_ok=True)
WIT.mkdir(exist_ok=True)

# Symmetric BBR = best fully symmetric pair, computed independently below.
N_SYM = {1: 5, 2: 8, 3: 27, 4: 36, 5: 53, 6: 62, 7: 71, 8: 80}
# Best previously recorded N in this repo (blocks / unrestricted), for context.
N_RECORD = {2: 10, 3: 27, 4: 36, 5: 53, 6: 66, 7: 77}


class Timeout(Exception):
    pass


def arm_alarm(seconds: int = 180):
    def handler(signum, frame):
        raise Timeout(f"alarm({seconds})")

    signal.signal(signal.SIGALRM, handler)
    signal.alarm(seconds)


def disarm_alarm():
    signal.alarm(0)


def mobius_f2(values: np.ndarray, n: int) -> np.ndarray:
    a = np.array(values, dtype=np.uint8, copy=True)
    for i in range(n):
        a = a.reshape(1 << (n - 1 - i), 2, 1 << i)
        a[:, 1, :] ^= a[:, 0, :]
        a = a.reshape(-1)
    return a


def mobius_f3(values: np.ndarray, n: int) -> np.ndarray:
    a = np.array(values, dtype=np.int16, copy=True) % 3
    for i in range(n):
        a = a.reshape(1 << (n - 1 - i), 2, 1 << i)
        a[:, 1, :] = (a[:, 1, :] + 2 * a[:, 0, :]) % 3
        a = a.reshape(-1)
    return a


def degree_f2(values: np.ndarray, n: int) -> int:
    c = mobius_f2(values, n)
    nz = np.flatnonzero(c)
    if nz.size == 0:
        return -1
    return max(int(i).bit_count() for i in nz)


def degree_f3(values: np.ndarray, n: int) -> int:
    c = mobius_f3(values, n)
    nz = np.flatnonzero(c)
    if nz.size == 0:
        return -1
    return max(int(i).bit_count() for i in nz)


def profile_degree(values, p: int) -> int:
    vals = [int(v) % p for v in values]
    ans = 0
    for j in range(len(vals)):
        if vals[0] % p:
            ans = j
        vals = [(y - x) % p for x, y in zip(vals, vals[1:])]
        if not vals:
            break
    return ans


def multi_split_degree(table, p: int) -> int:
    arr = np.array(table, dtype=np.int64)
    if arr.ndim == 1:
        return profile_degree(arr.tolist(), p)

    def rec(a: np.ndarray) -> int:
        if a.ndim == 1:
            return profile_degree(a.tolist(), p)
        best = 0
        layer = a % p
        for diff_order in range(a.shape[0]):
            sl = layer[0]
            if np.any(sl % p):
                best = max(best, diff_order + rec(sl))
            if layer.shape[0] == 1:
                break
            layer = (layer[1:] - layer[:-1]) % p
        return best

    return rec(arr)


def common_zero_full(q: np.ndarray, b: np.ndarray) -> int:
    both = np.flatnonzero((q == 0) & (b == 0))
    both = both[both != 0]
    return int(both.size)


def dump_json(path: Path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def n_sym_search(d: int, nmax: int = 90):
    """Exhaustive best fully symmetric pair of degree <= d."""
    best = 0
    witness = None
    C2 = [[comb(w, k) & 1 for k in range(d + 1)] for w in range(nmax + 1)]
    C3 = [[comb(w, k) % 3 for k in range(d + 1)] for w in range(nmax + 1)]
    from itertools import product

    for aq in product(range(2), repeat=d):
        qz = []
        for w in range(nmax + 1):
            s = 0
            for k in range(1, d + 1):
                s ^= aq[k - 1] & C2[w][k]
            qz.append(s == 0)
        for ab in product(range(3), repeat=d):
            fail = nmax + 1
            for w in range(1, nmax + 1):
                if not qz[w]:
                    continue
                s = 0
                for k in range(1, d + 1):
                    s = (s + ab[k - 1] * C3[w][k]) % 3
                if s == 0:
                    fail = w
                    break
            N = fail - 1
            if N > best:
                best = N
                witness = (list(aq), list(ab), N)
    return best, witness


def crt_indicator_tables(n: int, mod2: int, mod3: int):
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        wt = x.bit_count()
        q[x] = 0 if wt % mod2 == 0 else 1
        b[x] = 0 if wt % mod3 == 0 else 1
    return q, b
