"""Shared helpers for block-symmetric joint (q, b) mod-6 weak-OR search at degree d.

A profile (n_1, ..., n_k) partitions [N] into blocks.  A block-symmetric polynomial is a
combination of monomials  prod_i e_{a_i}(B_i)  with  1 <= sum a_i <= d  (and a_i <= n_i);
on an input with count vector w it evaluates to  prod_i C(w_i, a_i).
"""
import itertools
from math import comb

import numpy as np


def monomials(profile, d):
    k = len(profile)
    out = []
    for a in itertools.product(*(range(min(d, n) + 1) for n in profile)):
        if 1 <= sum(a) <= d:
            out.append(a)
    return out


def count_vectors(profile):
    """All nonzero count vectors (w_1..w_k), 0 <= w_i <= n_i, as an int array."""
    grids = np.meshgrid(*(np.arange(n + 1) for n in profile), indexing="ij")
    W = np.stack([g.ravel() for g in grids], axis=1)
    return W[W.sum(axis=1) > 0]


def eval_matrix(profile, d, mod, W=None, mons=None):
    """E[w, m] = prod_i C(w_i, a_i) mod `mod` (exact integer binomials)."""
    if W is None:
        W = count_vectors(profile)
    if mons is None:
        mons = monomials(profile, d)
    maxn = max(profile)
    B = np.array([[comb(w, a) % mod for a in range(d + 1)] for w in range(maxn + 1)], dtype=np.int64)
    E = np.ones((len(W), len(mons)), dtype=np.int64)
    for j, a in enumerate(mons):
        col = np.ones(len(W), dtype=np.int64)
        for i, ai in enumerate(a):
            col = (col * B[W[:, i], ai]) % mod
        E[:, j] = col
    return E


def violations(profile, d, qcoef, bcoef):
    """Independent brute-force check: count nonzero w with q(w)=0 mod 2 and b(w)=0 mod 3.

    qcoef / bcoef: dict monomial-tuple -> coefficient.  Uses exact Python-int binomials.
    """
    for a, c in list(qcoef.items()) + list(bcoef.items()):
        assert len(a) == len(profile) and 1 <= sum(a) <= d, (a, d)
    W = count_vectors(profile)
    bad = []
    qa = [(a, c % 2) for a, c in qcoef.items() if c % 2]
    ba = [(a, c % 3) for a, c in bcoef.items() if c % 3]
    for w in W:
        w = tuple(int(x) for x in w)
        qv = sum(c * np.prod([comb(wi, ai) for wi, ai in zip(w, a)], dtype=object) for a, c in qa) % 2
        if qv:
            continue
        bv = sum(c * np.prod([comb(wi, ai) for wi, ai in zip(w, a)], dtype=object) for a, c in ba) % 3
        if bv == 0:
            bad.append(w)
    return len(W), bad
