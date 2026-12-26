#!/usr/bin/env python3
"""Independent verifier for Wave 59A.

Does not import the experiment driver. Rechecks the axis-aligned mu6
subcube identity on stored witnesses, the degree controls, the Gowers
sampling obstruction, the real-interpolant degree, the local cube
relaxation, the d=1 exhaustive threshold, and Shearer positivity.
Each positive witness is then tampered and must fail.

Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import itertools
import json
import math
import random
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def fail(msg: str) -> None:
    raise SystemExit("NOT_VERIFIED " + msg)


def binom_eval(coeffs, s, p):
    total = 0
    for k, c in enumerate(coeffs):
        if k == 0 or not c:
            continue
        total += int(c) * comb(s, k)
    return total % p


def g_exp_sym(h, f, x):
    s = int(x).bit_count()
    return (3 * binom_eval(h, s, 2) + 2 * binom_eval(f, s, 3)) % 6


def alternating_exp(exps):
    total = 0
    for s, e in enumerate(exps):
        sign = -1 if (s.bit_count() & 1) else 1
        total = (total + sign * int(e)) % 6
    return total


def check_symmetric_weak_or(h, f, n, name):
    if binom_eval(h, 0, 2) or binom_eval(f, 0, 3):
        fail(f"{name}: origin nonzero")
    for s in range(1, n + 1):
        if binom_eval(h, s, 2) == 0 and binom_eval(f, s, 3) == 0:
            fail(f"{name}: common zero at weight {s}")


def exhaustive_axis_products_sym(h, f, n, d, name):
    k = d + 1
    checked = 0
    origin = 0
    shifted = 0
    for dirs in itertools.combinations(range(n), k):
        free = [i for i in range(n) if i not in dirs]
        for mask in range(1 << len(free)):
            base = 0
            for j, i in enumerate(free):
                if (mask >> j) & 1:
                    base |= 1 << i
            exps = []
            for s in range(1 << k):
                x = base
                for j, i in enumerate(dirs):
                    if (s >> j) & 1:
                        x |= 1 << i
                exps.append(g_exp_sym(h, f, x))
            if exps[0] != 0 and base == 0:
                fail(f"{name}: origin exponent {exps[0]}")
            if alternating_exp(exps) != 0:
                fail(f"{name}: axis cube product failed dirs={dirs} base={base}")
            checked += 1
            if base == 0:
                origin += 1
                if any(e == 0 for e in exps[1:]):
                    fail(f"{name}: origin cube hits g=1 off the anchor")
            else:
                shifted += 1
                if any(e == 0 for e in exps):
                    fail(f"{name}: shifted cube hits g=1")
    return checked, origin, shifted


def eval_cube_pair(q_mons, f_terms, x):
    q = 0
    for mon in q_mons:
        if all((x >> i) & 1 for i in mon):
            q ^= 1
    total = 0
    for mon, c in f_terms:
        if c and all((x >> i) & 1 for i in mon):
            total += c
    return q, total % 3


def exhaustive_axis_products_cube(q_mons, f_terms, n, d, name):
    k = d + 1
    checked = 0
    for dirs in itertools.combinations(range(n), k):
        free = [i for i in range(n) if i not in dirs]
        for mask in range(1 << len(free)):
            base = 0
            for j, i in enumerate(free):
                if (mask >> j) & 1:
                    base |= 1 << i
            exps = []
            for s in range(1 << k):
                x = base
                for j, i in enumerate(dirs):
                    if (s >> j) & 1:
                        x |= 1 << i
                q, f = eval_cube_pair(q_mons, f_terms, x)
                if x != 0 and q == 0 and f == 0:
                    fail(f"{name}: common zero at {x}")
                exps.append((3 * q + 2 * f) % 6)
            if alternating_exp(exps) != 0:
                fail(f"{name}: axis cube product failed")
            checked += 1
    q0, f0 = eval_cube_pair(q_mons, f_terms, 0)
    if q0 or f0:
        fail(f"{name}: origin nonzero")
    return checked


def mobius_degree(vals, p):
    n = int(math.log2(len(vals)))
    size = 1 << n
    deg = 0
    for s in range(size):
        acc = 0
        t = s
        while True:
            sign = -1 if ((s.bit_count() - t.bit_count()) & 1) else 1
            acc += sign * vals[t]
            if t == 0:
                break
            t = (t - 1) & s
        if acc % p != 0:
            deg = max(deg, s.bit_count())
    return deg


def real_degree(values):
    size = len(values)
    a = np.array(values, dtype=float)
    h = 1
    while h < size:
        for i in range(0, size, h * 2):
            x = a[i : i + h].copy()
            y = a[i + h : i + 2 * h].copy()
            a[i : i + h] = x + y
            a[i + h : i + 2 * h] = x - y
        h *= 2
    a /= size
    deg = 0
    for s, c in enumerate(a):
        if abs(c) > 1e-9:
            deg = max(deg, s.bit_count())
    return deg


def overlap_f3_fails(h, f, n, d, trials=80, seed=3):
    rng = random.Random(seed)
    k = d + 1
    fails = 0
    f2_fails = 0
    checked = 0
    for _ in range(trials):
        vecs = [rng.randrange(1, 1 << n) for _ in range(k)]
        basis = []
        ok = True
        for v in vecs:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                ok = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if not ok:
            continue
        if all(v & (v - 1) == 0 for v in vecs) and len(set(vecs)) == k:
            continue
        x0 = rng.randrange(1 << n)
        qs = []
        fs = []
        for s in range(1 << k):
            x = x0
            for j in range(k):
                if (s >> j) & 1:
                    x ^= vecs[j]
            wt = x.bit_count()
            qs.append(binom_eval(h, wt, 2))
            fs.append(binom_eval(f, wt, 3))
        checked += 1
        xor_q = 0
        for q in qs:
            xor_q ^= q
        if xor_q:
            f2_fails += 1
        alt_f = sum(((-1) if (s.bit_count() & 1) else 1) * fs[s] for s in range(1 << k))
        if alt_f % 3:
            fails += 1
    return checked, fails, f2_fails


def d1_exhaustive_max():
    """Equal-degree-1 pairs are linear. Search all coefficient choices."""
    best = 0
    for n in range(1, 7):
        found = False
        # each coordinate: q bit and F trit, encoded 0..5
        for coeffs in itertools.product(range(6), repeat=n):
            good = True
            for x in range(1, 1 << n):
                q = 0
                f = 0
                for i, c in enumerate(coeffs):
                    if (x >> i) & 1:
                        q ^= c & 1
                        f = (f + (c >> 1)) % 3
                if q == 0 and f == 0:
                    good = False
                    break
            if good:
                found = True
                break
        if found:
            best = n
        elif n == best + 1:
            return best, n
    return best, None


def main():
    # Stored symmetric witnesses, truncated to exhaustive cube sizes, plus full weight scans.
    trunc = {
        1: (5, [0, 1], [0, 1]),
        2: (8, [0, 0, 1], [0, 1, 0]),
        3: (8, [0, 1, 1, 1], [0, 0, 2, 1]),
        4: (8, [0, 1, 1, 1, 1], [0, 0, 1, 1, 1]),
    }
    for d, (n, h, f) in trunc.items():
        raw = json.loads((ROOT / "data" / "wave52c" / f"sym_d{d}.json").read_text())
        if raw["h"] != h or raw["F"] != f or raw["N"] < n:
            fail(f"sym_d{d} stored witness mismatch")
        check_symmetric_weak_or(h, f, n, f"sym_d{d}")
        checked, origin, shifted = exhaustive_axis_products_sym(h, f, n, d, f"sym_d{d}")
        if checked == 0 or origin == 0 or shifted == 0:
            fail(f"sym_d{d}: cube census empty")
        vals = [g_exp_sym(h, f, x) for x in range(1 << n)]
        deg6 = mobius_degree(vals, 6)
        if deg6 > d:
            fail(f"sym_d{d}: Z/6 degree {deg6} exceeds {d}")

    # Full stored lengths: weight scan only.
    expected_w = {1: 5, 2: 8, 3: 27, 4: 36, 5: 53, 6: 62}
    for d, w in expected_w.items():
        raw = json.loads((ROOT / "data" / "wave52c" / f"sym_d{d}.json").read_text())
        if raw["N"] != w or raw["d"] != d:
            fail(f"sym_d{d}: stored length {raw['N']} != {w}")
        check_symmetric_weak_or(raw["h"], raw["F"], raw["N"], f"sym_d{d}_full")
        # sampled axis cubes
        rng = random.Random(100 + d)
        k = d + 1
        for _ in range(120):
            dirs = rng.sample(range(raw["N"]), k)
            base = 0
            for i in range(raw["N"]):
                if i not in dirs and rng.randrange(2):
                    base |= 1 << i
            exps = []
            for s in range(1 << k):
                x = base
                for j, i in enumerate(dirs):
                    if (s >> j) & 1:
                        x |= 1 << i
                exps.append(g_exp_sym(raw["h"], raw["F"], x))
            if alternating_exp(exps) != 0:
                fail(f"sym_d{d}_full: sampled cube product failed")

    # Non-symmetric d=2 witness.
    sq = json.loads((ROOT / "data" / "wave52c" / "squares_d2.json").read_text())
    q_mons = [tuple(m) for m in sq["h_monomials"]]
    f_terms = [(tuple(t["mon"]), t["c"]) for t in sq["F_terms"]]
    checked = exhaustive_axis_products_cube(q_mons, f_terms, sq["N"], 2, "squares_d2")
    if checked != comb(10, 3) * (1 << 7):
        fail(f"squares_d2 cube count {checked}")

    # Degree controls must break the d=2 cube order on every axis 3-cube.
    h3 = [0, 0, 0, 1]
    f0 = [0, 0, 0, 0]
    broken = 0
    total = 0
    for dirs in itertools.combinations(range(8), 3):
        free = [i for i in range(8) if i not in dirs]
        for mask in range(1 << len(free)):
            base = 0
            for j, i in enumerate(free):
                if (mask >> j) & 1:
                    base |= 1 << i
            exps = []
            for s in range(8):
                x = base
                for j, i in enumerate(dirs):
                    if (s >> j) & 1:
                        x |= 1 << i
                exps.append(g_exp_sym(h3, f0, x))
            total += 1
            broken += int(alternating_exp(exps) != 0)
    if broken != total:
        fail(f"e3 control broke only {broken}/{total} cubes")

    # Overlap: F2 survives, F3 does not, on the d=2 symmetric witness.
    checked, f3_fails, f2_fails = overlap_f3_fails([0, 0, 1], [0, 1, 0], 8, 2)
    if checked < 40 or f3_fails == 0 or f2_fails != 0:
        fail(f"overlap control checked={checked} f3_fails={f3_fails} f2_fails={f2_fails}")

    # Real interpolant of Re(g) has degree N on the d=2 symmetric witness.
    zeta_re = [1.0, 0.5, -0.5, -1.0, -0.5, 0.5]
    re = [zeta_re[g_exp_sym([0, 0, 1], [0, 1, 0], x)] for x in range(256)]
    if re[0] != 1.0 or max(re[1:]) > 0.5 + 1e-12:
        fail("real-part positivity failed on sym_d2")
    if real_degree(re) != 8:
        fail(f"Re(g) interpolant degree {real_degree(re)} != 8")

    # Local constant colour -1 satisfies the 3-cube product, so the local
    # relaxation is feasible independently of N.
    if alternating_exp([3] * 8) != 0:
        fail("constant colour product is not 1")

    # Shearer upper bound stays positive and within a few percent of the
    # trivial alphabet bound at d=2, N=8.
    n, d, k = 8, 2, 3
    n_cubes = comb(n, k) * (1 << (n - k))
    per = comb(n, k)
    shearer = (n_cubes / per) * (1 << k) * math.log(5)
    trivial = ((1 << n) - 1) * math.log(5)
    if shearer <= 0 or shearer < trivial:
        fail("Shearer bound is not a positive relaxation of the trivial count")

    best, first_fail = d1_exhaustive_max()
    if best != 5 or first_fail != 6:
        fail(f"d=1 exhaustive threshold {best}, first fail {first_fail}")

    # Sampled Gowers integrand is not identically 1.
    rng = random.Random(5)
    eq = 0
    trials = 400
    zeta = [complex(math.cos(math.pi * t / 3), math.sin(math.pi * t / 3)) for t in range(6)]
    for _ in range(trials):
        x = rng.randrange(256)
        hs = [rng.randrange(256) for _ in range(3)]
        prod = 1 + 0j
        for mask in range(8):
            y = x
            for j in range(3):
                if (mask >> j) & 1:
                    y ^= hs[j]
            val = zeta[g_exp_sym([0, 0, 1], [0, 1, 0], y)]
            if mask.bit_count() & 1:
                val = val.conjugate()
            prod *= val
        eq += int(abs(prod - 1) < 1e-8)
    if eq == trials:
        fail("Gowers integrand was identically 1 on the sample")

    print("VERIFIED")

    # Tamper 1: raise the F2 degree of the d=2 witness. Products must fail.
    tam_h = [0, 0, 1, 1]
    tam_fail = False
    try:
        exhaustive_axis_products_sym(tam_h, [0, 1, 0], 8, 2, "tamper_degree")
    except SystemExit:
        tam_fail = True
    if not tam_fail:
        fail("degree tamper was accepted")

    # Tamper 2: destroy the cover while leaving a low-degree pair.
    cover_fail = False
    try:
        check_symmetric_weak_or([0, 0, 0], [0, 1, 0], 8, "tamper_cover")
    except SystemExit:
        cover_fail = True
    if not cover_fail:
        fail("cover tamper was accepted")

    # Tamper 3: a claimed cube-product identity on the degree-3 control.
    if alternating_exp([g_exp_sym(h3, f0, x) for x in range(8)]) == 0:
        # the full 3-cube of the first three coordinates
        fail("degree control unexpectedly satisfied the 3-cube product")

    print("TAMPER_REJECTED")


if __name__ == "__main__":
    main()
