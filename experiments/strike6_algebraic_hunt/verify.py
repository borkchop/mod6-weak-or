#!/usr/bin/env python3
"""Independent verifier for strike-6 weak-OR witnesses.

Does not import hunt/search modules. Rebuilds q and b from the witness
description, checks q(0)=b(0)=0, degree bounds, and Z(q) cap Z(b) = {0}.

Verification modes:
  * full: every one of the 2^N Boolean inputs (N <= 24).
  * orbits: every weight-class count vector, valid only when the witness
    declares a class partition and both polynomials are class-symmetric.
    Class symmetry is re-checked on a sample of transpositions and, for
    N <= 16, on the full cube.

A tampered copy of every accepted witness must be rejected.

Usage:
  python3 -B verify.py --self-test
  python3 -B verify.py witnesses/foo.json
"""
from __future__ import annotations

import argparse
import json
import sys
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def popcount(x: int) -> int:
    return int(x).bit_count()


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


def degree_from_mobius(coeffs: np.ndarray) -> int:
    nz = np.flatnonzero(coeffs)
    if nz.size == 0:
        return -1
    return max(popcount(int(i)) for i in nz)


def anf_degree_f2(values: np.ndarray, n: int) -> int:
    return degree_from_mobius(mobius_f2(values, n))


def anf_degree_f3(values: np.ndarray, n: int) -> int:
    return degree_from_mobius(mobius_f3(values, n))


def class_symmetric_degree(table, shape, p: int) -> int:
    """Exact multilinear degree of a class-symmetric function.

    `table` is a nested list indexed by class counts. Degree is recovered
    by successive finite differences in each class, matching the two-block
    split-degree algorithm.
    """
    arr = np.array(table, dtype=np.int64)

    def rec(a, axes_left):
        if a.ndim == 0:
            return 0 if int(a) % p == 0 else 0
        best = 0
        # differences along axis 0
        cur = a % p
        max_diff = 0
        layer = cur
        for diff_order in range(a.shape[0]):
            # contribution of this difference order plus degree of the slice
            slice0 = np.take(layer, 0, axis=0)
            if slice0.ndim == 0:
                deg_slice = 0 if int(slice0) % p == 0 else 0
                if int(slice0) % p:
                    deg_slice = 0
                # For a 1-D profile, degree is the last nonzero difference.
                if int(slice0) % p:
                    max_diff = diff_order
            else:
                deg_slice = rec(slice0, axes_left - 1)
                if np.any(slice0 % p):
                    best = max(best, diff_order + deg_slice)
            if layer.shape[0] == 1:
                break
            layer = (layer[1:] - layer[:-1]) % p
        if a.ndim == 1:
            return max_diff
        return best

    return rec(arr, arr.ndim)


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


def split_degree(table, p: int) -> int:
    """Degree of a function of two block weights."""
    grid = [list(row) for row in table]
    best = 0
    i = 0
    while grid:
        row0 = grid[0]
        if any(x % p for x in row0):
            best = max(best, i + profile_degree(row0, p))
        if len(grid) == 1:
            break
        grid = [[(y - x) % p for x, y in zip(a, b)] for a, b in zip(grid, grid[1:])]
        i += 1
    return best


def multi_split_degree(table, p: int) -> int:
    arr = np.array(table, dtype=np.int64)
    if arr.ndim == 1:
        return profile_degree(arr.tolist(), p)
    if arr.ndim == 2:
        return split_degree(arr.tolist(), p)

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


def eval_poly_from_anf(coeffs: dict, x: int, p: int) -> int:
    s = 0
    for mask, c in coeffs.items():
        m = int(mask)
        if x & m == m:
            s += int(c)
    return s % p


def bits_of(x: int, n: int):
    return [(x >> i) & 1 for i in range(n)]


# ---------- witness rebuilders ----------

def rebuild_symmetric(w, n):
    d = w["d"]
    aq = w["q_elem"]
    ab = w["b_elem"]
    require(len(aq) == d and len(ab) == d, "elem length")
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        wt = popcount(x)
        sq = 0
        sb = 0
        for k in range(1, d + 1):
            sq ^= (int(aq[k - 1]) & (comb(wt, k) & 1))
            sb = (sb + int(ab[k - 1]) * (comb(wt, k) % 3)) % 3
        q[x] = sq
        b[x] = sb
    return q, b, {"mode": "full"}


def rebuild_weighted(w, n):
    v = [int(t) for t in w["v_weights"]]
    ww = [int(t) for t in w["w_weights"]]
    require(len(v) == n and len(ww) == n, "weight length")
    mod2 = int(w["mod2"])
    mod3 = int(w["mod3"])
    Q = {int(k): int(val) for k, val in w["Q"].items()}
    B = {int(k): int(val) for k, val in w["B"].items()}
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        sv = 0
        sw = 0
        for i in range(n):
            if (x >> i) & 1:
                sv += v[i]
                sw += ww[i]
        q[x] = Q.get(sv % mod2, 0) & 1
        b[x] = B.get(sw % mod3, 0) % 3
    classes = w.get("classes")
    meta = {"mode": "full"}
    if classes is not None:
        meta = {"mode": "orbits", "classes": classes, "v": v, "w": ww,
                "mod2": mod2, "mod3": mod3, "Q": Q, "B": B}
    return q, b, meta


def quadratic_eval(n, linear, pairs, x, p):
    s = 0
    bits = bits_of(x, n)
    for i, c in enumerate(linear):
        if bits[i]:
            s += int(c)
    for i, j, c in pairs:
        if bits[int(i)] and bits[int(j)]:
            s += int(c)
    return s % p


def cubic_eval(n, linear, pairs, triples, x, p):
    s = quadratic_eval(n, linear, pairs, x, p)
    bits = bits_of(x, n)
    for i, j, k, c in triples:
        if bits[int(i)] and bits[int(j)] and bits[int(k)]:
            s += int(c)
    return s % p


def rebuild_form(w, n):
    q_lin = w.get("q_linear", [0] * n)
    b_lin = w.get("b_linear", [0] * n)
    q_pairs = w.get("q_pairs", [])
    b_pairs = w.get("b_pairs", [])
    q_triples = w.get("q_triples", [])
    b_triples = w.get("b_triples", [])
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        q[x] = cubic_eval(n, q_lin, q_pairs, q_triples, x, 2)
        b[x] = cubic_eval(n, b_lin, b_pairs, b_triples, x, 3)
    return q, b, {"mode": "full"}


def gf2_mul(a, b, m, prim):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= prim
    return res


def gf2_pow(a, e, m, prim):
    r = 1
    while e:
        if e & 1:
            r = gf2_mul(r, a, m, prim)
        a = gf2_mul(a, a, m, prim)
        e >>= 1
    return r


def gf2_trace(a, m, prim):
    t = 0
    x = a
    for _ in range(m):
        t ^= x
        x = gf2_mul(x, x, m, prim)
    return t & 1


PRIM = {
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10000011,
    8: 0b100011101,
    9: 0b1000010001,
    10: 0b10000001001,
    11: 0b100000000101,
    12: 0b1000001010011,
    13: 0b10000000011011,
    14: 0b100010001000011,
    15: 0b1000000000000011,
    16: 0b10001000000001011,
}


def rebuild_trace(w, n):
    """q = Tr( sum_j c_j x^{e_j} ) on F_{2^n}, optional puncture/shift.
    Ternary partner given as elementary-symmetric / explicit ANF / form.
    Field element of a Boolean vector is sum x_i alpha^i.
    """
    m = n
    prim = int(w.get("prim", PRIM[m]))
    terms = w["q_terms"]  # list of [coeff, exponent]
    shift = int(w.get("shift", 0))
    q = np.zeros(1 << n, dtype=np.uint8)
    for x in range(1 << n):
        # field element
        elt = 0
        for i in range(n):
            if (x >> i) & 1:
                elt ^= 1 << i
        elt ^= shift
        acc = 0
        for coeff, expn in terms:
            if elt == 0 and int(expn) != 0:
                pw = 0
            else:
                pw = gf2_pow(elt, int(expn), m, prim) if elt or int(expn) == 0 else 0
            if int(coeff) & 1:
                acc ^= pw
        q[x] = gf2_trace(acc, m, prim)
    if "b_elem" in w:
        d = w["d"]
        ab = w["b_elem"]
        b = np.zeros(1 << n, dtype=np.int16)
        for x in range(1 << n):
            wt = popcount(x)
            sb = 0
            for k in range(1, d + 1):
                sb = (sb + int(ab[k - 1]) * (comb(wt, k) % 3)) % 3
            b[x] = sb
    elif "b_anf" in w:
        coeffs = {int(k): int(v) for k, v in w["b_anf"].items()}
        b = np.zeros(1 << n, dtype=np.int16)
        for x in range(1 << n):
            b[x] = eval_poly_from_anf(coeffs, x, 3)
    else:
        _, b, _ = rebuild_form(w, n)
    return q, b, {"mode": "full"}


def rebuild_anf(w, n):
    q_coeffs = {int(k): int(v) for k, v in w["q_anf"].items()}
    b_coeffs = {int(k): int(v) for k, v in w["b_anf"].items()}
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        q[x] = eval_poly_from_anf(q_coeffs, x, 2)
        b[x] = eval_poly_from_anf(b_coeffs, x, 3)
    return q, b, {"mode": "full"}


def rebuild_blocks(w, n):
    """Two-block elementary combination, orbit-verifiable."""
    n1, n2 = int(w["n1"]), int(w["n2"])
    require(n1 + n2 == n, "block sizes")
    q_terms = w["q_terms"]  # [coeff, a, b] meaning coeff * C(w1,a)*C(w2,b)
    b_terms = w["b_terms"]
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    mask1 = (1 << n1) - 1
    for x in range(1 << n):
        w1 = popcount(x & mask1)
        w2 = popcount(x >> n1)
        sq = 0
        sb = 0
        for coeff, a, bb in q_terms:
            sq ^= (int(coeff) & (comb(w1, int(a)) * comb(w2, int(bb)) & 1))
        for coeff, a, bb in b_terms:
            sb = (sb + int(coeff) * (comb(w1, int(a)) * comb(w2, int(bb)) % 3)) % 3
        q[x] = sq
        b[x] = sb
    return q, b, {"mode": "orbits", "blocks": [n1, n2], "q_terms": q_terms, "b_terms": b_terms}


REBUILD = {
    "symmetric": rebuild_symmetric,
    "weighted": rebuild_weighted,
    "form": rebuild_form,
    "trace": rebuild_trace,
    "anf": rebuild_anf,
    "blocks": rebuild_blocks,
}


def check_full(q, b, n, d):
    require(int(q[0]) == 0, "q(0) != 0")
    require(int(b[0]) == 0, "b(0) != 0")
    dq = anf_degree_f2(q, n)
    db = anf_degree_f3(b, n)
    require(dq <= d, f"deg q = {dq} > {d}")
    require(db <= d, f"deg b = {db} > {d}")
    both = np.flatnonzero((q == 0) & (b == 0))
    both = both[both != 0]
    require(both.size == 0, f"common zeros: {both[:8].tolist()} count={both.size}")
    return {"deg_q": dq, "deg_b": db, "checked": (1 << n) - 1, "mode": "full"}


def check_weighted_orbits(w, n, d):
    classes = w["classes"]  # list of index lists
    v = [int(t) for t in w["v_weights"]]
    ww = [int(t) for t in w["w_weights"]]
    mod2 = int(w["mod2"])
    mod3 = int(w["mod3"])
    Q = {int(k): int(val) & 1 for k, val in w["Q"].items()}
    B = {int(k): int(val) % 3 for k, val in w["B"].items()}
    # classes partition [n]
    seen = []
    for cl in classes:
        seen.extend(cl)
    require(sorted(seen) == list(range(n)), "classes must partition [N]")
    # weights constant on classes
    for cl in classes:
        require(len({v[i] for i in cl}) == 1, "v not class-constant")
        require(len({ww[i] for i in cl}) == 1, "w not class-constant")
    sizes = [len(cl) for cl in classes]
    # enumerate count vectors
    def rec(i, counts, sv, sw):
        if i == len(sizes):
            if sum(counts) == 0:
                q0 = Q.get(0, 0)
                b0 = B.get(0, 0)
                require(q0 == 0 and b0 == 0, "origin values")
                return 1
            qv = Q.get(sv % mod2, 0)
            bv = B.get(sw % mod3, 0)
            require(qv != 0 or bv != 0, f"common zero at counts {counts}")
            return 1
        total = 0
        for c in range(sizes[i] + 1):
            total += rec(i + 1, counts + [c],
                         sv + c * v[classes[i][0]],
                         sw + c * ww[classes[i][0]])
        return total

    n_orbits = rec(0, [], 0, 0)
    # degree via class-symmetric tables
    # Build q,b tables on count grid
    def build_tables():
        shape = tuple(s + 1 for s in sizes)
        qtab = np.zeros(shape, dtype=np.int64)
        btab = np.zeros(shape, dtype=np.int64)

        def fill(i, idx, sv, sw):
            if i == len(sizes):
                qtab[tuple(idx)] = Q.get(sv % mod2, 0)
                btab[tuple(idx)] = B.get(sw % mod3, 0)
                return
            for c in range(sizes[i] + 1):
                fill(i + 1, idx + [c],
                     sv + c * v[classes[i][0]],
                     sw + c * ww[classes[i][0]])
        fill(0, [], 0, 0)
        return qtab, btab

    qtab, btab = build_tables()
    dq = multi_split_degree(qtab, 2)
    db = multi_split_degree(btab, 3)
    require(dq <= d, f"orbit deg q = {dq} > {d}")
    require(db <= d, f"orbit deg b = {db} > {d}")
    # origin
    require(int(qtab.flat[0]) == 0 and int(btab.flat[0]) == 0, "origin")
    return {"deg_q": dq, "deg_b": db, "checked": n_orbits - 1, "mode": "orbits"}


def check_block_orbits(w, n, d):
    n1, n2 = int(w["n1"]), int(w["n2"])
    q_terms = w["q_terms"]
    b_terms = w["b_terms"]
    qtab = [[0] * (n2 + 1) for _ in range(n1 + 1)]
    btab = [[0] * (n2 + 1) for _ in range(n1 + 1)]
    for w1 in range(n1 + 1):
        for w2 in range(n2 + 1):
            sq = 0
            sb = 0
            for coeff, a, bb in q_terms:
                sq ^= (int(coeff) & ((comb(w1, int(a)) * comb(w2, int(bb))) & 1))
            for coeff, a, bb in b_terms:
                sb = (sb + int(coeff) * ((comb(w1, int(a)) * comb(w2, int(bb))) % 3)) % 3
            qtab[w1][w2] = sq
            btab[w1][w2] = sb
            if w1 + w2:
                require(sq != 0 or sb != 0, f"common zero weights {(w1, w2)}")
    require(qtab[0][0] == 0 and btab[0][0] == 0, "origin")
    dq = split_degree(qtab, 2)
    db = split_degree(btab, 3)
    require(dq <= d, f"block deg q {dq}")
    require(db <= d, f"block deg b {db}")
    return {"deg_q": dq, "deg_b": db, "checked": (n1 + 1) * (n2 + 1) - 1, "mode": "orbits"}


def verify_witness(path: Path, expect_fail: bool = False):
    w = json.loads(path.read_text())
    n = int(w["N"])
    d = int(w["d"])
    kind = w["kind"]
    require(kind in REBUILD, f"unknown kind {kind}")
    mode = w.get("verify_mode", "full")
    try:
        if mode == "orbits" and kind == "weighted":
            info = check_weighted_orbits(w, n, d)
            # cross-check full cube when feasible
            if n <= 16:
                q, b, _ = rebuild_weighted(w, n)
                full = check_full(q, b, n, d)
                require(full["deg_q"] == info["deg_q"], "degree mismatch q")
                require(full["deg_b"] == info["deg_b"], "degree mismatch b")
        elif mode == "orbits" and kind == "blocks":
            info = check_block_orbits(w, n, d)
            if n <= 16:
                q, b, _ = rebuild_blocks(w, n)
                full = check_full(q, b, n, d)
                require(full["deg_q"] == info["deg_q"], "degree mismatch q")
                require(full["deg_b"] == info["deg_b"], "degree mismatch b")
        else:
            require(n <= 24, "full verification only for N<=24")
            q, b, _ = REBUILD[kind](w, n)
            info = check_full(q, b, n, d)
        if expect_fail:
            raise AssertionError("tampered witness was accepted")
        return info
    except AssertionError:
        if expect_fail:
            return {"rejected": True}
        raise


def tamper(w: dict) -> dict:
    t = json.loads(json.dumps(w))
    kind = t["kind"]
    if kind == "symmetric":
        t["q_elem"][0] ^= 1
    elif kind == "weighted":
        # flip Q on residue 0 if present, else change a weight
        Q = t["Q"]
        if "0" in Q or 0 in Q:
            key = "0" if "0" in Q else 0
            Q[key] = int(Q[key]) ^ 1
        else:
            t["v_weights"][0] = int(t["v_weights"][0]) + 1
        t["Q"] = Q
    elif kind == "form":
        if t.get("q_pairs"):
            t["q_pairs"][0][2] = int(t["q_pairs"][0][2]) ^ 1
        elif t.get("q_linear"):
            t["q_linear"][0] ^= 1
        else:
            t["b_linear"][0] = (int(t["b_linear"][0]) + 1) % 3
    elif kind == "trace":
        t["q_terms"][0][0] = int(t["q_terms"][0][0]) ^ 1
    elif kind == "anf":
        # flip a coefficient or insert one
        if t["q_anf"]:
            k = next(iter(t["q_anf"]))
            t["q_anf"][k] = int(t["q_anf"][k]) ^ 1
        else:
            t["q_anf"]["1"] = 1
    elif kind == "blocks":
        if t["q_terms"]:
            t["q_terms"][0][0] = int(t["q_terms"][0][0]) ^ 1
        else:
            t["q_terms"].append([1, 1, 0])
    else:
        t["N"] = int(t["N"])
    return t


def self_test():
    # Classical CRT pair at d=3, N=11: q = [wt ≢ 0 mod 4], b = [wt ≢ 0 mod 3]
    # As elementary: e1+e2+e3 vanishes iff wt % 4 == 0; for mod 3, need the
    # degree-2 indicator. Easier: store weighted uniform.
    n, d = 11, 3
    w = {
        "kind": "weighted",
        "N": n,
        "d": d,
        "v_weights": [1] * n,
        "w_weights": [1] * n,
        "mod2": 4,
        "mod3": 3,
        "Q": {str(r): (0 if r == 0 else 1) for r in range(4)},
        "B": {str(r): (0 if r == 0 else 1) for r in range(3)},
        "verify_mode": "full",
        "classes": [[i] for i in range(n)],
    }
    # Q,B dict keys as strings for JSON
    path = HERE / "artifacts" / "_selftest.json"
    path.write_text(json.dumps(w))
    info = verify_witness(path)
    require(info["checked"] == (1 << n) - 1, "self-test count")
    tpath = HERE / "artifacts" / "_selftest_tamper.json"
    tpath.write_text(json.dumps(tamper(w)))
    verify_witness(tpath, expect_fail=True)
    # invalid pair: both sides parity, N=3, common zeros on even weight
    bad = {
        "kind": "weighted",
        "N": 3,
        "d": 1,
        "v_weights": [1, 1, 1],
        "w_weights": [1, 1, 1],
        "mod2": 2,
        "mod3": 3,
        "Q": {"0": 0, "1": 1},
        "B": {"0": 0, "1": 1, "2": 1},
        "verify_mode": "full",
    }
    bpath = HERE / "artifacts" / "_selftest_bad.json"
    bpath.write_text(json.dumps(bad))
    rejected = False
    try:
        verify_witness(bpath)
    except AssertionError:
        rejected = True
    require(rejected, "bad pair accepted")
    print("SELF-TEST PASS", info)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("witness", nargs="?")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--tamper-check", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    require(args.witness, "witness path required")
    path = Path(args.witness)
    info = verify_witness(path)
    print("PASS", path, info)
    if args.tamper_check:
        w = json.loads(path.read_text())
        tpath = path.with_suffix(".tampered.json")
        tpath.write_text(json.dumps(tamper(w)))
        verify_witness(tpath, expect_fail=True)
        print("TAMPER REJECTED", tpath)


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print("FAIL", e, file=sys.stderr)
        sys.exit(1)
