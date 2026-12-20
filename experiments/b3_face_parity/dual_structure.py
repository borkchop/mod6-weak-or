#!/usr/bin/env python3
"""Task 2: what do the dual vectors w look like, and do they lift from face parity?

For each instance at its failing level L = B_3 + 2 (rows |U| >= L):
  (a) layer profile of the smallest fundamental-circuit dual w found;
  (b) single-layer duals: is there a w supported on one layer |U| = j only?
  (c) face-parity feature duals: is there a dual of the form
        w_U = sum_k alpha_k phi_k(U)
      with phi_k built only from q's face data, layer by layer j = |U|:
        [|U|=j],  [|U|=j] q(U),
        [|U|=j] (#{T subset U : |T|=t, q(T)=1} mod 2)   (layer face parities, t<=j)
        [|U|=j] (#{T subset U : |T|=t, q(T)=1} mod 3)   (layer face counts,   t<=j)
        [|U|=j] (sum_{T subset U} q(T) mod 2)           (full face parity; = 0 for j>3)
      Solved exactly over F3; every feature dual found is re-verified.
  (d) dimension of the left kernel vs. the rank formula sum_i C(N, N-L-3i).
"""
from __future__ import annotations

import sys
import time
from collections import Counter
from math import comb

import numpy as np

from b3lib import b3, build, solve
from common import e123, popcounts, random_cubics, trace_monomial
from f3lin import solve_mod3
from verify_b3 import check_dual, subset_sum, superset_sum


def layer_counts(q, n, pc, t):
    """#{T subset U : |T| = t, q(T) = 1} for every U (integer)."""
    a = ((np.asarray(q) == 1) & (pc == t)).astype(np.int64)
    out = a.copy()
    for i in range(n):
        b = 1 << i
        out = out.reshape(-1, 2 * b)
        out[:, b:] += out[:, :b]
        out = out.reshape(-1)
    return out


def feature_dual(q, n, L, pc):
    qa = np.asarray(q, dtype=np.int64)
    sup = (pc % 3 == 0) & (qa == 1)
    sup[0] = False
    counts = {t: layer_counts(q, n, pc, t) for t in range(1, n + 1)}
    full = sum(counts.values()) % 2
    feats, names = [], []
    for j in range(L, n + 1):
        lay = (pc == j).astype(np.int64)
        feats.append(lay); names.append(f"[|U|={j}]")
        feats.append(lay * qa); names.append(f"[|U|={j}]q(U)")
        feats.append(lay * full); names.append(f"[|U|={j}]faceparity")
        for t in range(1, j + 1):
            feats.append(lay * (counts[t] % 2)); names.append(f"[|U|={j}]par_t{t}")
            feats.append(lay * (counts[t] % 3)); names.append(f"[|U|={j}]cnt3_t{t}")
    cols = [superset_sum(f % 3, n)[sup] for f in feats]
    tot = [int(f.sum() % 3) for f in feats]
    A = [list(r) for r in np.array(cols).T.tolist()] + [tot]
    x = solve_mod3(A, [0] * int(sup.sum()) + [1])
    if x is None:
        return None, len(feats)
    w = sum(int(c) * f for c, f in zip(x, feats)) % 3
    wd = {int(U): int(w[U]) for U in np.flatnonzero(w)}
    check_dual(q, n, L - 2, wd)  # certificate that K = L - 3 fails
    used = [names[i] for i, c in enumerate(x) if c]
    return used, len(feats)


def main():
    build()
    print("name\tN\tB3\tL_fail\tR\trank\tkernel_dim\trank_formula_fullS\tcircuit_supp\tcircuit_layers"
          "\tsingle_layer_duals\tfeature_dual(#feats)", flush=True)
    insts = []
    for n in (10, 12):
        insts.append((f"tr_x7_m{n}", n, trace_monomial(n, 7)))
        insts.append((f"e123_N{n}", n, e123(n)))
        for i, q in enumerate(random_cubics(n, 3)):
            insts.append((f"rand_cubic_N{n}_s{i}", n, q))
    insts.append(("tr_x7_m14", 14, trace_monomial(14, 7)))
    insts.append(("rand_cubic_N14_s0", 14, random_cubics(14, 1)[0]))
    for name, n, q in insts:
        t0 = time.time()
        pc = popcounts(n)
        rec = b3(q, n, L0=min(n, n // 2 + 3) if not name.startswith("e123") else n)
        K = rec["K"]
        L = K + 2
        if L < 3:
            print(f"{name}\t{n}\t{K}\t{L}\t(trivial K=0 dual)", flush=True)
            continue
        prof = Counter(int(pc[U]) for U in rec["w"])
        R = rec["rows_Km1"]
        formula = sum(comb(n, n - L - 3 * i) for i in range(n) if n - L - 3 * i >= 0)
        singles = []
        for j in range(L, n + 1):
            r = solve(q, n, j, 290, H=j)
            if r["kind"] == "DUAL":
                singles.append(j)
        fd, nf = (None, 0)
        if n <= 12:
            fd, nf = feature_dual(q, n, L, pc)
        fdesc = "NONE" if fd is None else ",".join(fd)
        print(f"{name}\t{n}\t{K}\t{L}\t{R}\t{rec['rank_Km1']}\t{R - rec['rank_Km1']}\t{formula}"
              f"\t{len(rec['w'])}\t{dict(sorted(prof.items()))}\t{singles}\t{fdesc}({nf})"
              f"\t{time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    import signal
    signal.alarm(300)  # hard 5-minute cap for the whole script
    sys.exit(main())
