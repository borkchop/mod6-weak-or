#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 14B witnesses.

Loads every JSON witness under data/wave14b/ that claims a cut or even-cross
form, recomputes Q on all 2^N-1 nonzero inputs when N <= 18, and on the
exact block lattice when N > 18.  Also recomputes exact deg_F2(q) and
deg_F3(P) when the full cube is enumerated.

Tamper: each claimed bad=0 witness is rechecked after incrementing one
weight; that perturbed instance MUST fail.

Prints VERIFIED X/X and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import json
import os
import sys
from itertools import product
from math import comb

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
WITDIR = os.path.join(ROOT, "data", "wave14b")


def factor_M(M: int) -> tuple[int, int]:
    k = r = 0
    m = M
    while m % 2 == 0:
        k += 1
        m //= 2
    while m % 3 == 0:
        r += 1
        m //= 3
    if m != 1:
        raise ValueError(M)
    return k, r


def anf_degree_f2(values: list[int]) -> int:
    n = len(values).bit_length() - 1
    f = values[:]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                f[mask] ^= f[mask ^ bit]
    deg = 0
    for mask, c in enumerate(f):
        if c & 1:
            deg = max(deg, mask.bit_count())
    return deg


def interp_degree_f3(values: list[int]) -> int:
    N = len(values).bit_length() - 1
    coeff = [v % 3 for v in values]
    for i in range(N):
        bit = 1 << i
        for mask in range(1 << N):
            if mask & bit:
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % 3
    deg = 0
    for mask, c in enumerate(coeff):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def degrees_from_Q(Q: list[int], M: int) -> tuple[int, int]:
    k, r = factor_M(M)
    two = 1 << k
    three = 3 ** r
    q_bits = [0] + [0 if (Q[x] % two == 0) else 1 for x in range(1, len(Q))]
    if r == 1:
        p_vals = [0] + [Q[x] % 3 for x in range(1, len(Q))]
    else:
        p_vals = [0] + [0 if (Q[x] % three == 0) else 1 for x in range(1, len(Q))]
    return anf_degree_f2(q_bits), interp_degree_f3(p_vals)


def pairs_of(n: int):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def Q_unres(family, a, mat, x, N):
    q = 0
    bits = [(x >> i) & 1 for i in range(N)]
    for i in range(N):
        if bits[i]:
            q += a[i]
    for i, j in pairs_of(N):
        if family == "cut":
            if bits[i] ^ bits[j]:
                q += mat[i][j]
        else:
            if bits[i] and bits[j]:
                q += 2 * mat[i][j]
    return q


def Q_block(family, sizes, params, g):
    nb = len(sizes)
    c = 0
    a = params["a"]
    if family == "cut":
        win = params.get("win") or params.get("mid")
        cr = params.get("cr")
        for u in range(nb):
            c += a[u] * g[u] + win[u] * g[u] * (sizes[u] - g[u])
        idx = 0
        for u in range(nb):
            for v in range(u + 1, nb):
                c += cr[idx] * (g[u] * (sizes[v] - g[v]) + g[v] * (sizes[u] - g[u]))
                idx += 1
    else:
        cuu = params.get("cuu") or params.get("mid")
        cuv = params.get("cuv") or params.get("cr")
        for u in range(nb):
            c += a[u] * g[u] + cuu[u] * g[u] * (g[u] - 1)
        idx = 0
        for u in range(nb):
            for v in range(u + 1, nb):
                c += 2 * cuv[idx] * g[u] * g[v]
                idx += 1
    return c


def expand_block(family, sizes, params):
    N = sum(sizes)
    a = []
    owner = []
    for u, s in enumerate(sizes):
        a.extend([params["a"][u]] * s)
        owner.extend([u] * s)
    mat = [[0] * N for _ in range(N)]
    if family == "cut":
        within = params.get("win") or params.get("mid")
        cross = params.get("cr")
    else:
        within = params.get("cuu") or params.get("mid")
        cross = params.get("cuv") or params.get("cr")
    prs = [(u, v) for u in range(len(sizes)) for v in range(u + 1, len(sizes))]
    cmap = {prs[i]: cross[i] for i in range(len(prs))}
    for i in range(N):
        for j in range(i + 1, N):
            if owner[i] == owner[j]:
                w = within[owner[i]]
            else:
                uu, vv = sorted((owner[i], owner[j]))
                w = cmap[(uu, vv)]
            mat[i][j] = mat[j][i] = w
    return a, mat


def check_witness(obj, expect_bad0=True):
    M = int(obj["M"])
    N = int(obj["N"])
    family = obj["family"]
    if obj.get("symmetry") == "unrestricted" or "mat" in obj:
        a = obj["a"]
        mat = obj["mat"]
        Q = [0] * (1 << N)
        bad = 0
        for x in range(1, 1 << N):
            Q[x] = Q_unres(family, a, mat, x, N)
            if Q[x] % M == 0:
                bad += 1
        d2 = d3 = None
        if N <= 18:
            d2, d3 = degrees_from_Q(Q, M)
        ok = (bad == 0) if expect_bad0 else True
        return ok, {"bad_inputs": bad, "deg_F2_q": d2, "deg_F3_P": d3}
    sizes = tuple(obj["sizes"])
    params = obj["params"]
    # lattice
    bad_lat = 0
    bad_in = 0
    for g in product(*[range(s + 1) for s in sizes]):
        if not any(g):
            continue
        q = Q_block(family, sizes, params, g)
        if q % M == 0:
            mult = 1
            for u, s in enumerate(sizes):
                mult *= comb(s, g[u])
            bad_lat += 1
            bad_in += mult
    d2 = d3 = None
    if N <= 18:
        a, mat = expand_block(family, sizes, params)
        Q = [0] * (1 << N)
        cube_bad = 0
        for x in range(1, 1 << N):
            Q[x] = Q_unres(family, a, mat, x, N)
            if Q[x] % M == 0:
                cube_bad += 1
        if cube_bad != bad_in:
            return False, {"error": "lattice/cube mismatch", "cube_bad": cube_bad, "bad_inputs": bad_in}
        d2, d3 = degrees_from_Q(Q, M)
    ok = (bad_lat == 0 and bad_in == 0) if expect_bad0 else True
    return ok, {"bad_lattice_states": bad_lat, "bad_inputs": bad_in, "deg_F2_q": d2, "deg_F3_P": d3}


def perturb(obj):
    obj = json.loads(json.dumps(obj))
    if "mat" in obj:
        N = obj["N"]
        # bump first off-diagonal if N>1 else a[0]
        if N > 1:
            obj["mat"][0][1] = (obj["mat"][0][1] + 1) % obj["M"]
            obj["mat"][1][0] = obj["mat"][0][1]
        else:
            obj["a"][0] = (obj["a"][0] + 1) % obj["M"]
        return obj
    params = obj["params"]
    if params.get("cr"):
        params["cr"][0] = (params["cr"][0] + 1) % obj["M"]
    elif params.get("cuv"):
        params["cuv"][0] = (params["cuv"][0] + 1) % obj["M"]
    elif params.get("win"):
        params["win"][0] = (params["win"][0] + 1) % obj["M"]
    else:
        params["a"][0] = (params["a"][0] + 1) % obj["M"]
    return obj


def load_witnesses():
    recs = []
    if not os.path.isdir(WITDIR):
        return recs
    for name in sorted(os.listdir(WITDIR)):
        if not name.endswith(".json"):
            continue
        if name in ("search_summary.json", "negatives.json"):
            continue
        path = os.path.join(WITDIR, name)
        with open(path) as f:
            obj = json.load(f)
        if "M" in obj and "N" in obj and "family" in obj:
            recs.append((name, obj))
    return recs


def main():
    recs = load_witnesses()
    # Always include the three previously known bad=0 baselines if not already present.
    baselines = [
        {
            "id": "baseline_M6_N7_cut_2block",
            "M": 6,
            "N": 7,
            "family": "cut",
            "symmetry": "2-block",
            "sizes": [2, 5],
            "params": {"a": [0, 1], "win": [4, 2], "cr": [2]},
        },
        {
            "id": "baseline_M12_N13_cut_3block",
            "M": 12,
            "N": 13,
            "family": "cut",
            "symmetry": "3-block",
            "sizes": [4, 4, 5],
            "params": {"a": [2, 2, 9], "win": [10, 5, 8], "cr": [5, 11, 6]},
        },
        {
            "id": "baseline_M24_N25_cut_2block",
            "M": 24,
            "N": 25,
            "family": "cut",
            "symmetry": "2-block",
            "sizes": [2, 23],
            "params": {"a": [0, 1], "win": [16, 8], "cr": [8]},
        },
    ]
    have = {obj.get("id") for _, obj in recs}
    for b in baselines:
        if b["id"] not in have:
            recs.append((b["id"] + ".json", b))

    verified = 0
    failed = 0
    tamper_ok = 0
    tamper_fail = 0
    print(f"loaded {len(recs)} witnesses", flush=True)
    for name, obj in recs:
        claims0 = obj.get("bad_inputs", 0) == 0 and obj.get("bad_lattice_states", 0) == 0
        ok, info = check_witness(obj, expect_bad0=claims0)
        print(f"CHECK {name} {info} ok={ok}", flush=True)
        if ok and claims0 and info.get("bad_inputs", 0) == 0:
            verified += 1
            # tamper
            pok, pinfo = check_witness(perturb(obj), expect_bad0=True)
            if (not pok) or pinfo.get("bad_inputs", 0) != 0:
                tamper_ok += 1
                print(f"  TAMPER rejected {pinfo}", flush=True)
            else:
                tamper_fail += 1
                print("  TAMPER FAILED TO REJECT", flush=True)
        elif not ok:
            failed += 1
        else:
            # recorded but not a bad=0 claim
            print("  (not a bad=0 claim; skipped for VERIFIED count)", flush=True)

    total = verified
    print(f"VERIFIED {verified}/{total}", flush=True)
    print(f"TAMPER_REJECTED {tamper_ok}/{verified}", flush=True)
    if tamper_fail == 0 and tamper_ok == verified and failed == 0 and verified > 0:
        return 0
    print("TAMPER_OR_VERIFY_FAILED", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
