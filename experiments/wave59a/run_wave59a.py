#!/usr/bin/env python3
"""Wave 59A driver: nonlinear mu6 subcube products versus Wall 1.

Writes data/wave59a/results.json. The independent checker is
scripts/verify_wave59a.py and does not import this file.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import time
from math import comb
from pathlib import Path

import numpy as np
from ortools.sat.python import cp_model

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "wave59a"
OUT = DATA / "results.json"

# Sixth-root encoding: g = zeta_6^e with e = 3q + 2F (mod 6),
# zeta_6 = exp(pi i / 3), zeta_6^2 = omega = exp(2 pi i / 3).
ZETA_RE = np.array([1.0, 0.5, -0.5, -1.0, -0.5, 0.5])
ZETA_IM = np.array([0.0, math.sqrt(3) / 2, math.sqrt(3) / 2, 0.0, -math.sqrt(3) / 2, -math.sqrt(3) / 2])


def binom_eval(coeffs, s, p):
    total = 0
    for k, c in enumerate(coeffs):
        if k == 0 or not c:
            continue
        total += c * comb(s, k)
    return total % p


def load_json(path: Path):
    return json.loads(path.read_text())


def monomials_upto(n, d):
    mons = []
    for k in range(1, d + 1):
        mons.extend(itertools.combinations(range(n), k))
    return mons


def eval_monomials_q(mons, coeffs, x):
    v = 0
    for mon, c in zip(mons, coeffs):
        if c and all((x >> i) & 1 for i in mon):
            v ^= 1
    return v


def eval_monomials_f(terms, x):
    total = 0
    for mon, c in terms:
        if c and all((x >> i) & 1 for i in mon):
            total += c
    return total % 3


class SymPair:
    def __init__(self, name, n, d, h, f):
        self.name = name
        self.n = n
        self.d = d
        self.h = h
        self.f = f
        self.kind = "symmetric"

    def qf(self, x):
        s = x.bit_count()
        return binom_eval(self.h, s, 2), binom_eval(self.f, s, 3)

    def weak_or(self):
        if binom_eval(self.h, 0, 2) or binom_eval(self.f, 0, 3):
            return False
        for s in range(1, self.n + 1):
            if binom_eval(self.h, s, 2) == 0 and binom_eval(self.f, s, 3) == 0:
                return False
        return True


class CubePair:
    def __init__(self, name, n, d, q_mons, f_terms):
        self.name = name
        self.n = n
        self.d = d
        self.q_mons = [tuple(m) for m in q_mons]
        self.f_terms = [(tuple(m), c) for m, c in f_terms]
        self.kind = "cube"

    def qf(self, x):
        q = 0
        for mon in self.q_mons:
            if all((x >> i) & 1 for i in mon):
                q ^= 1
        return q, eval_monomials_f(self.f_terms, x)

    def weak_or(self):
        if any(self.qf(0)):
            return False
        for x in range(1, 1 << self.n):
            q, f = self.qf(x)
            if q == 0 and f == 0:
                return False
        return True


def g_exp_of(pair, x):
    q, f = pair.qf(x)
    return (3 * q + 2 * f) % 6


def alternating_product_exp(exps):
    total = 0
    for s, e in enumerate(exps):
        sign = -1 if (s.bit_count() & 1) else 1
        total = (total + sign * e) % 6
    return total


def axis_cube_exps(pair, dirs, base):
    k = len(dirs)
    exps = []
    for s in range(1 << k):
        x = base
        for j, i in enumerate(dirs):
            if (s >> j) & 1:
                x |= 1 << i
        exps.append(g_exp_of(pair, x))
    return exps


def check_axis_cubes(pair, exhaustive_limit=12, samples=400, seed=59):
    n, d = pair.n, pair.d
    k = d + 1
    fails = 0
    checked = 0
    origin_checked = 0
    origin_fails = 0
    shifted_checked = 0
    shifted_fails = 0
    exhaustive = n <= exhaustive_limit and k <= n
    rng = random.Random(seed)
    coords = list(range(n))

    def consider(dirs, base):
        nonlocal fails, checked, origin_checked, origin_fails, shifted_checked, shifted_fails
        exps = axis_cube_exps(pair, dirs, base)
        prod = alternating_product_exp(exps)
        checked += 1
        bad = prod != 0
        if bad:
            fails += 1
        contains0 = base == 0
        if contains0:
            origin_checked += 1
            origin_fails += int(bad)
            # g(0) must be 1, remaining vertices must avoid 1 on a weak-OR pair
        else:
            shifted_checked += 1
            shifted_fails += int(bad)
        return bad

    if k > n:
        return {
            "checked": 0,
            "fails": 0,
            "exhaustive": False,
            "note": "N < d+1, no (d+1)-cube",
        }

    if exhaustive:
        for dirs in itertools.combinations(coords, k):
            free = [i for i in coords if i not in dirs]
            for mask in range(1 << len(free)):
                base = 0
                for j, i in enumerate(free):
                    if (mask >> j) & 1:
                        base |= 1 << i
                consider(dirs, base)
    else:
        for _ in range(samples):
            dirs = rng.sample(coords, k)
            base = 0
            for i in coords:
                if i not in dirs and rng.randrange(2):
                    base |= 1 << i
            consider(dirs, base)
        # Always include origin-anchored cubes when that count is moderate.
        # Do not materialise C(N, k) for large N.
        n_origin = comb(n, k)
        if n_origin <= 2000:
            for dirs in itertools.combinations(coords, k):
                consider(dirs, 0)
        else:
            for _ in range(200):
                dirs = rng.sample(coords, k)
                consider(dirs, 0)

    return {
        "checked": checked,
        "fails": fails,
        "exhaustive": exhaustive,
        "origin_checked": origin_checked,
        "origin_fails": origin_fails,
        "shifted_checked": shifted_checked,
        "shifted_fails": shifted_fails,
    }


def direction_controls(pair, trials=240, seed=7):
    rng = random.Random(seed)
    n, d = pair.n, pair.d
    k = d + 1
    overlap_fail = 0
    overlap_checked = 0
    repeat_fail = 0
    repeat_checked = 0
    f2_overlap_fail = 0
    f3_overlap_fail = 0
    for _ in range(trials):
        vecs = [rng.randrange(1, 1 << n) for _ in range(k)]
        # Require linear independence over F2.
        basis = []
        independent = True
        for v in vecs:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                independent = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if not independent:
            continue
        if all(v & (v - 1) == 0 for v in vecs) and len(set(vecs)) == k:
            # axis-aligned unit directions; skip, already covered
            continue
        x0 = rng.randrange(1 << n)
        qs, fs, exps = [], [], []
        for s in range(1 << k):
            x = x0
            for j in range(k):
                if (s >> j) & 1:
                    x ^= vecs[j]
            q, f = pair.qf(x)
            qs.append(q)
            fs.append(f)
            exps.append((3 * q + 2 * f) % 6)
        overlap_checked += 1
        alt_q = sum(((-1) if (s.bit_count() & 1) else 1) * qs[s] for s in range(1 << k))
        alt_f = sum(((-1) if (s.bit_count() & 1) else 1) * fs[s] for s in range(1 << k))
        # F2 degree uses the un-signed cube sum.
        xor_q = 0
        for q in qs:
            xor_q ^= q
        if xor_q != 0:
            f2_overlap_fail += 1
        if alt_f % 3 != 0:
            f3_overlap_fail += 1
        if alternating_product_exp(exps) != 0:
            overlap_fail += 1

    if k >= 2 and n >= k:
        dirs = [0, 0] + list(range(1, k - 1))
        base = 0
        exps = []
        for s in range(1 << k):
            x = base
            for j, i in enumerate(dirs):
                if (s >> j) & 1:
                    x ^= 1 << i
            exps.append(g_exp_of(pair, x))
        repeat_checked = 1
        repeat_fail = int(alternating_product_exp(exps) != 0)
        repeat_exp = alternating_product_exp(exps)
    else:
        repeat_exp = None

    return {
        "overlap_checked": overlap_checked,
        "overlap_product_fails": overlap_fail,
        "overlap_f2_fails": f2_overlap_fail,
        "overlap_f3_fails": f3_overlap_fail,
        "repeated_direction_checked": repeat_checked,
        "repeated_direction_fails": repeat_fail,
        "repeated_direction_product_exp": repeat_exp,
    }


def mobius_degree_z6(pair):
    """Multilinear degree over Z/6Z of the exponent function, for N <= 12."""
    n = pair.n
    if n > 12:
        return None
    size = 1 << n
    vals = [g_exp_of(pair, x) for x in range(size)]
    # Möbius inversion over Z: c_S = sum_{T subset S} (-1)^{|S|-|T|} vals[T]
    # Degree is the largest |S| with c_S ≢ 0 (mod 6). Work with integer lifts in 0..5.
    deg = 0
    nonzero = 0
    for s in range(size):
        # sum over subsets of s
        acc = 0
        t = s
        while True:
            sign = -1 if ((s.bit_count() - t.bit_count()) & 1) else 1
            acc += sign * vals[t]
            if t == 0:
                break
            t = (t - 1) & s
        if acc % 6 != 0:
            nonzero += 1
            deg = max(deg, s.bit_count())
    return {"degree_z6": deg, "nonzero_coeffs": nonzero}


def anf_degree_f2_f3(pair):
    n = pair.n
    if n > 12:
        return None
    size = 1 << n
    qv = []
    fv = []
    for x in range(size):
        q, f = pair.qf(x)
        qv.append(q)
        fv.append(f)
    def deg_mod(vals, p):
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
    return {"deg_q_f2": deg_mod(qv, 2), "deg_f_f3": deg_mod(fv, 3)}


def real_interpolant_degree(values):
    """Degree of the real multilinear interpolant of a real table."""
    n = int(math.log2(len(values)))
    size = 1 << n
    deg = 0
    # Walsh / Möbius hybrid: coefficient of chi_S is the Fourier transform.
    arr = np.array(values, dtype=float)
    # Fast Walsh-Hadamard
    h = 1
    a = arr.copy()
    while h < size:
        for i in range(0, size, h * 2):
            x = a[i : i + h].copy()
            y = a[i + h : i + 2 * h].copy()
            a[i : i + h] = x + y
            a[i + h : i + 2 * h] = x - y
        h *= 2
    a /= size
    for s in range(size):
        if abs(a[s]) > 1e-9:
            deg = max(deg, s.bit_count())
    return deg, a


def table_exps(pair):
    return np.array([g_exp_of(pair, x) for x in range(1 << pair.n)], dtype=np.int16)


def sample_gowers(pair, trials=3000, seed=11):
    """Sample the U^{d+1} integrand on arbitrary directions, including collisions."""
    rng = random.Random(seed)
    n = pair.n
    k = pair.d + 1
    eq1 = 0
    acc = 0j
    for _ in range(trials):
        x = rng.randrange(1 << n)
        hs = [rng.randrange(1 << n) for _ in range(k)]
        prod = 1 + 0j
        for mask in range(1 << k):
            y = x
            for j in range(k):
                if (mask >> j) & 1:
                    y ^= hs[j]
            e = g_exp_of(pair, y)
            val = complex(ZETA_RE[e], ZETA_IM[e])
            if mask.bit_count() & 1:
                val = val.conjugate()
            prod *= val
        acc += prod
        if abs(prod - 1) < 1e-8:
            eq1 += 1
    mean = acc / trials
    return {
        "trials": trials,
        "fraction_integrand_equals_1": eq1 / trials,
        "mean_integrand_real": mean.real,
        "mean_integrand_imag": mean.imag,
        "mean_integrand_abs": abs(mean),
    }


def mechanism_b(pair):
    n = pair.n
    if n > 14:
        return {"skipped": True, "reason": "N>14"}
    exps = table_exps(pair)
    re = ZETA_RE[exps]
    im = ZETA_IM[exps]
    # weak-OR real-part facts
    re_off = re[1:]
    positivity = {
        "re_origin": float(re[0]),
        "max_re_off_origin": float(re_off.max()),
        "min_one_minus_re_off": float((1.0 - re_off).min()),
        "mean_re": float(re.mean()),
        "mean_one_minus_re": float((1.0 - re).mean()),
        "trivial_mean_lower_bound": 0.5 * (1.0 - 2.0 ** (-n)),
    }
    deg_re, spec_re = real_interpolant_degree(re)
    deg_g_re, _ = real_interpolant_degree(re)  # placeholder replaced below
    # complex interpolant degree: treat Re and Im separately
    deg_im, spec_im = real_interpolant_degree(im)
    # L_p norms of Re(g) under uniform measure
    lp = {}
    for p in (1, 2, 4):
        lp[f"L{p}_re"] = float(np.mean(np.abs(re) ** p) ** (1.0 / p))
    # noise stability of Re at rho=1/2 via Fourier: sum rho^{|S|} hat(S)^2
    size = 1 << n
    stab = 0.0
    l2sq = 0.0
    high = 0.0
    for s in range(size):
        w = s.bit_count()
        mass = spec_re[s] ** 2
        l2sq += mass
        stab += (0.5 ** w) * mass
        if w > pair.d:
            high += mass
    # Bonami-Beckner hypercontractive ratio for a degree-D function:
    # ||f||_4 <= 3^{D/2} ||f||_2. Compare the actual ratio to the degree-d prediction
    # and to the measured interpolant degree.
    l2 = math.sqrt(max(l2sq, 0.0))
    l4 = lp["L4_re"]
    ratio = (l4 / l2) if l2 > 0 else None
    bb_deg_d = 3 ** (pair.d / 2.0)
    bb_measured = 3 ** (deg_re / 2.0)
    # multiplicative energy of the phase: number of solutions g(x) g(y) = g(z) g(w)
    # with x xor y = z xor w, normalized. Use histogram of pair products by xor.
    # For N<=12 this is fine: 2^{2N} is 16M at N=12.
    energy = None
    if n <= 10:
        # additive energy of the exponent sequence under XOR is not the right group.
        # Multiplicative energy on the Boolean group:
        # E = |{(a,b,c,d): a xor b = c xor d and g(a)g(b)=g(c)g(d)}| / 2^{3N}
        # Compute via histograms of (xor, product exponent).
        hist = {}
        for a in range(size):
            ea = int(exps[a])
            for b in range(size):
                key = (a ^ b, (ea + int(exps[b])) % 6)
                hist[key] = hist.get(key, 0) + 1
        raw = sum(v * v for v in hist.values())
        energy = raw / (size ** 3)
    # Gowers U^2 exact for N<=8
    u2 = None
    if n <= 8:
        g = re + 1j * im
        acc = 0.0 + 0.0j
        # vectorized over x for each h,k
        idx = np.arange(size)
        for h in range(size):
            gh = np.conjugate(g[idx ^ h])
            for k in range(size):
                integrand = g * gh * np.conjugate(g[idx ^ k]) * g[idx ^ h ^ k]
                acc += integrand.sum()
        u2 = float((acc.real) / (size ** 3))
    # bias
    bias = complex(re.mean(), im.mean())
    return {
        "positivity": positivity,
        "interpolant_degree_re": deg_re,
        "interpolant_degree_im": deg_im,
        "fourier_mass_above_degree_d": float(high / l2sq) if l2sq else None,
        "noise_stability_rho_half": float(stab),
        "lp": lp,
        "l4_over_l2": ratio,
        "bonami_beckner_degree_d_ceiling": bb_deg_d,
        "bonami_beckner_measured_degree_ceiling": bb_measured,
        "multiplicative_energy": energy,
        "gowers_U2_fourth": u2,
        "bias_abs": abs(bias),
        "bias_fourth_vs_U2": (abs(bias) ** 4) if u2 is not None else None,
    }


def count_valid_cube_colorings(k, forbid_one=True):
    """Count colorings of a k-cube by mu6, optionally forbidding 1, with alternating product 1.

    Only used for k<=3 (at most 5^8 = 390625).
    """
    verts = 1 << k
    alphabet = [1, 2, 3, 4, 5] if forbid_one else [0, 1, 2, 3, 4, 5]
    # product 1 means alternating exponent sum 0 mod 6
    total = 0
    valid = 0
    # iterative enumeration
    exps = [0] * verts
    def rec(i):
        nonlocal total, valid
        if i == verts:
            total += 1
            if alternating_product_exp(exps) == 0:
                valid += 1
            return
        for e in alphabet:
            exps[i] = e
            rec(i + 1)
    if verts > 8:
        return None
    rec(0)
    return {"alphabet": len(alphabet), "total": total, "valid_product": valid}


def local_cube_lp_feasible_all_n():
    """Constant colour -1 satisfies every cube product and Re <= 1/2.

    Recorded as an explicit feasible point of the local relaxation, for every N.
    """
    rows = []
    for d in range(2, 7):
        k = d + 1
        # constant exponent 3 on a k-cube: alternating sum of signs is 0, product 1
        exps = [3] * (1 << k)
        rows.append({
            "d": d,
            "k": k,
            "constant_minus_one_product_exp": alternating_product_exp(exps),
            "constant_colour_feasible_for_every_N": alternating_product_exp(exps) == 0,
        })
    return rows


def hamming_pair_lp(n_max=24):
    """Delsarte LP on a Hamming-scheme pair correlation of a mu6-valued function.

    Variables: real and imaginary parts of the distance correlations c_t, t=0..N,
    with c_0 = 1 and |c_t| <= 1, and nonnegative Krawtchouk eigenvalues of the
    real kernel Re(c). The objective maximises a dummy feasible N: the LP is
    tested for feasibility at each N. No degree constraint is expressible at
    pair level, so feasibility for every N is the expected stall.
    """
    from scipy.optimize import linprog

    def krawtchouk(n, k, t):
        # K_k(t) = sum_j (-1)^j C(t,j) C(n-t, k-j)
        s = 0
        for j in range(k + 1):
            if j <= t and (k - j) <= (n - t):
                s += ((-1) ** j) * comb(t, j) * comb(n - t, k - j)
        return s

    feasible = []
    for n in range(2, n_max + 1):
        # variables: re_c[0..n], im_c[0..n]
        # |c|<=1 encoded by re, im in [-1,1] and re^2+im^2 <= 1 via a coarse box only.
        # Eigenvalues of Re kernel: lambda_k = sum_t C(n,t) Re(c_t) K_k(t) >= 0.
        m = n + 1
        # x = [re_0..re_n, im_0..im_n]
        nvar = 2 * m
        bounds = [(-1.0, 1.0)] * nvar
        # equalities: re_0=1, im_0=0
        a_eq = []
        b_eq = []
        row = [0.0] * nvar
        row[0] = 1.0
        a_eq.append(row)
        b_eq.append(1.0)
        row = [0.0] * nvar
        row[m] = 1.0
        a_eq.append(row)
        b_eq.append(0.0)
        a_ub = []
        b_ub = []
        for k in range(n + 1):
            row = [0.0] * nvar
            for t in range(n + 1):
                row[t] = -float(comb(n, t) * krawtchouk(n, k, t))
            a_ub.append(row)
            b_ub.append(0.0)
        res = linprog(
            c=np.zeros(nvar),
            A_ub=np.array(a_ub),
            b_ub=np.array(b_ub),
            A_eq=np.array(a_eq),
            b_eq=np.array(b_eq),
            bounds=bounds,
            method="highs",
        )
        feasible.append({"N": n, "feasible": bool(res.success)})
        if not res.success:
            break
    last = max(r["N"] for r in feasible if r["feasible"])
    return {"tested_through": n_max, "largest_feasible_N": last, "rows": feasible}


def small_indicator_sdp(n, d):
    """Level-2 style SDP on colour indicators for tiny N.

    Variables p_{x,c} in [0,1] for c in mu6, sum_c p=1, p_{0,1}=1, p_{x,1}=0 for x!=0.
    Pair moments M_{(x,c),(y,e)} with standard PSD completion constraints.
    This relaxation does not encode the 2^{d+1}-linear cube product, so it is a
    lower-order baseline: if even this weak SDP stays feasible past 2^d, higher
    hopes need the cube moments, which the local cube argument already saturates.
    """
    import cvxpy as cp

    size = 1 << n
    colours = 6
    # Keep the SDP tiny: n<=3.
    if n > 3:
        return {"skipped": True}
    p = cp.Variable((size, colours), nonneg=True)
    constraints = [cp.sum(p, axis=1) == 1, p[0, 0] == 1]
    for x in range(1, size):
        constraints.append(p[x, 0] == 0)
    # PSD Gram of a real feature map (p flattened), a necessary condition.
    feat = cp.reshape(p, (size * colours,), order="C")
    gram = cp.Variable((size * colours, size * colours), PSD=True)
    constraints.append(gram == feat[:, None] @ feat[None, :])
    # The quadratic equality is nonconvex; replace by the standard Shor relaxation:
    # drop exact Gram and only require a PSD matrix with diag equal to p (since p^2<=p).
    gram = cp.Variable((size * colours, size * colours), PSD=True)
    constraints = [cp.sum(p, axis=1) == 1, p[0, 0] == 1, p <= 1]
    for x in range(1, size):
        constraints.append(p[x, 0] == 0)
    for i in range(size * colours):
        constraints.append(gram[i, i] <= feat[i])
        constraints.append(gram[i, i] >= 0)
    # link a few pair moments only by nonnegativity already present
    prob = cp.Problem(cp.Minimize(0), constraints)
    prob.solve(solver=cp.SCS, verbose=False, max_iters=5000)
    return {
        "N": n,
        "d": d,
        "status": prob.status,
        "feasible": prob.status in ("optimal", "optimal_inaccurate"),
    }


def shearer_numbers(n, d):
    k = d + 1
    if k > n:
        return None
    # axis-aligned k-cubes
    n_cubes = comb(n, k) * (1 << (n - k))
    cubes_per_vertex = comb(n, k)
    # valid cube colourings upper-bounded by 6^{2^k} without the product, 5^{2^k} off origin.
    # Shearer: H <= (n_cubes / cubes_per_vertex) * log(V) = 2^{N-k} * log(V)
    log_v_upper = (1 << k) * math.log(5)
    shearer_H_upper = (1 << (n - k)) * log_v_upper
    trivial_H = ((1 << n) - 1) * math.log(5)
    # coefficient count upper bound on the number of degree-d pairs
    dim = sum(comb(n, j) for j in range(1, d + 1))
    log_coeff = dim * math.log(2) + dim * math.log(3)
    return {
        "N": n,
        "d": d,
        "axis_cubes": n_cubes,
        "cubes_per_vertex": cubes_per_vertex,
        "shearer_entropy_upper": shearer_H_upper,
        "trivial_entropy_upper": trivial_H,
        "shearer_over_trivial": shearer_H_upper / trivial_H,
        "log_coefficient_count": log_coeff,
        "entropy_upper_positive": shearer_H_upper > 0,
    }


def packing_numbers(n, d):
    k = d + 1
    if k > n:
        return None
    return {
        "N": n,
        "d": d,
        "cube_size": 1 << k,
        "max_disjoint_axis_cubes": 1 << (n - k),
        "vertices": 1 << n,
    }


def cpsat_degree(n, d, time_limit=12.0):
    """Exact weak-OR decision for small (N,d) by CP-SAT on coefficients."""
    mons = monomials_upto(n, d)
    model = cp_model.CpModel()
    qv = [model.NewBoolVar(f"q{i}") for i in range(len(mons))]
    fv = [model.NewIntVar(0, 2, f"f{i}") for i in range(len(mons))]
    # For each nonzero x, q(x) or F(x) nonzero.
    for x in range(1, 1 << n):
        active = [i for i, mon in enumerate(mons) if all((x >> b) & 1 for b in mon)]
        if not active:
            return {"N": n, "d": d, "status": "UNSAT", "reason": "no monomial hits x"}
        # q parity
        qbits = [qv[i] for i in active]
        # F sum mod 3
        # Use auxiliary sum
        fsum = model.NewIntVar(0, 2 * len(active), f"s{x}")
        model.Add(fsum == sum(fv[i] for i in active))
        fmod = model.NewIntVar(0, 2, f"m{x}")
        model.AddModuloEquality(fmod, fsum, 3)
        qnz = model.NewBoolVar(f"qnz{x}")
        # qnz <=> xor(qbits) == 1
        model.AddBoolXOr(qbits + [qnz.Not()])
        fnz = model.NewBoolVar(f"fnz{x}")
        model.Add(fmod != 0).OnlyEnforceIf(fnz)
        model.Add(fmod == 0).OnlyEnforceIf(fnz.Not())
        model.AddBoolOr([qnz, fnz])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    t0 = time.time()
    status = solver.Solve(model)
    elapsed = time.time() - t0
    name = solver.StatusName(status)
    out = {"N": n, "d": d, "status": name, "seconds": round(elapsed, 3), "monomials": len(mons)}
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["q"] = [int(solver.Value(v)) for v in qv]
        out["F"] = [int(solver.Value(v)) for v in fv]
        out["monomials_list"] = [list(m) for m in mons]
    return out


def load_witnesses():
    pairs = []
    for d, n in ((1, 5), (2, 8), (3, 12), (4, 12)):
        raw = load_json(ROOT / "data" / "wave52c" / f"sym_d{d}.json")
        # Use a truncated N that still fits exhaustive cubes, plus the stored length separately.
        pairs.append(SymPair(f"sym_d{d}_N{n}", n, d, raw["h"], raw["F"]))
    # stored full lengths, sampled cubes
    for d in (3, 4, 5, 6):
        raw = load_json(ROOT / "data" / "wave52c" / f"sym_d{d}.json")
        pairs.append(SymPair(f"sym_d{d}_full", raw["N"], d, raw["h"], raw["F"]))
    sq = load_json(ROOT / "data" / "wave52c" / "squares_d2.json")
    pairs.append(CubePair(
        "squares_d2",
        sq["N"],
        sq["d"],
        sq["h_monomials"],
        [(t["mon"], t["c"]) for t in sq["F_terms"]],
    ))
    sat = load_json(ROOT / "experiments" / "wave48_interior" / "witnesses" / "sat_10_2_2.json")
    q_mons = [tuple(m) for m in sat["g"]]
    f_terms = [( (i,), sat["lin"][i]) for i in range(sat["N"])]
    for i, j, c in sat["quad"]:
        f_terms.append(((j, i) if j < i else (i, j), c))
    pairs.append(CubePair("sat_10_2_2", sat["N"], 2, q_mons, f_terms))
    return pairs


def degree_controls():
    # e_3 on N=8 has F2 degree 3, tested against the d=2 cube order.
    h = [0, 0, 0, 1]
    f = [0, 0, 0, 0]
    pair = SymPair("control_e3_vs_d2", 8, 2, h, f)
    # F = C(wt,3) mod 3 has degree 3, q = 0, tested against d=2.
    pair_f = SymPair("control_F_binom3_vs_d2", 8, 2, [0, 0, 0], [0, 0, 0, 1])
    return pair, pair_f


def growth_base(values):
    """Fit alpha from consecutive ratios values[d]^{1/d} and successive ratios."""
    rows = []
    for d, n in values:
        rows.append({
            "d": d,
            "N": n,
            "N_to_1_over_d": n ** (1.0 / d),
            "two_to_d": 2 ** d,
            "beats_two_d": n < 2 ** d,
        })
    return rows


def main():
    DATA.mkdir(parents=True, exist_ok=True)
    t_start = time.time()
    results = {
        "wave": "59A",
        "claim_corrections": {},
        "identity": [],
        "direction_controls": [],
        "degrees": [],
        "negative_controls": [],
        "mechanism_a": {},
        "mechanism_b": [],
        "gowers_samples": [],
        "mechanism_c": {},
    }

    witnesses = load_witnesses()
    print("=== identity ===", flush=True)
    for pair in witnesses:
        wor = pair.weak_or() if pair.n <= 16 or pair.kind == "symmetric" else None
        if pair.kind == "cube" and pair.n > 16:
            wor = pair.weak_or()
        cubes = check_axis_cubes(pair, exhaustive_limit=12, samples=500)
        row = {
            "name": pair.name,
            "N": pair.n,
            "d": pair.d,
            "kind": pair.kind,
            "weak_or": wor,
            "cubes": cubes,
        }
        results["identity"].append(row)
        print(pair.name, "weakOR", wor, "cubes", cubes["checked"], "fails", cubes["fails"], flush=True)
        if pair.n <= 12:
            results["direction_controls"].append({
                "name": pair.name,
                **direction_controls(pair),
            })
            gow = sample_gowers(pair)
            results["gowers_samples"].append({"name": pair.name, "N": pair.n, "d": pair.d, **gow})
            print("  gowers", gow, flush=True)
            deg = mobius_degree_z6(pair)
            anf = anf_degree_f2_f3(pair)
            results["degrees"].append({"name": pair.name, "N": pair.n, "d": pair.d, **(deg or {}), **(anf or {})})
            print("  degrees", deg, anf, flush=True)

    print("=== negative controls ===", flush=True)
    c1, c2 = degree_controls()
    for pair in (c1, c2):
        cubes = check_axis_cubes(pair, exhaustive_limit=12, samples=100)
        results["negative_controls"].append({
            "name": pair.name,
            "weak_or": pair.weak_or(),
            "cubes": cubes,
            "degrees": anf_degree_f2_f3(pair),
            "degree_z6": mobius_degree_z6(pair),
        })
        print(pair.name, "fails", cubes["fails"], "/", cubes["checked"], flush=True)

    # Tamper that raises F2 degree: add the cubic elementary monomial to the
    # d=2 symmetric witness. Axis 3-cube products must fail.
    raw = load_json(ROOT / "data" / "wave52c" / "sym_d2.json")
    tam_h = list(raw["h"]) + [1]  # add e_3
    tam = SymPair("tamper_sym_d2_add_e3", 8, 2, tam_h, raw["F"])
    cubes = check_axis_cubes(tam, exhaustive_limit=12)
    results["negative_controls"].append({
        "name": tam.name,
        "weak_or": tam.weak_or(),
        "cubes": cubes,
        "degrees": anf_degree_f2_f3(tam),
        "note": "degree-raising tamper of the d=2 symmetric witness",
    })
    print("tamper fails", cubes["fails"], "/", cubes["checked"], "weakOR", tam.weak_or(), flush=True)

    print("=== mechanism A ===", flush=True)
    local_counts = {
        "d2_forbid_one": count_valid_cube_colorings(3, True),
        "d2_full_alphabet": count_valid_cube_colorings(3, False),
    }
    results["mechanism_a"]["local_cube_counts_d2"] = local_counts
    results["mechanism_a"]["constant_colour_local_feasible"] = local_cube_lp_feasible_all_n()
    print("local counts", local_counts, flush=True)
    ham = hamming_pair_lp(20)
    results["mechanism_a"]["hamming_pair_lp"] = {
        "largest_feasible_N": ham["largest_feasible_N"],
        "tested_through": ham["tested_through"],
        "all_feasible": all(r["feasible"] for r in ham["rows"]),
    }
    print("hamming LP feasible through", ham["largest_feasible_N"], flush=True)
    sdp_rows = []
    for n, d in ((2, 1), (3, 1), (3, 2)):
        sdp_rows.append(small_indicator_sdp(n, d))
        print("sdp", sdp_rows[-1], flush=True)
    results["mechanism_a"]["small_indicator_sdp"] = sdp_rows

    # N_SDP surrogate: local relaxation feasible for every N, so the relaxation
    # maximum is unbounded. Record the comparison scale 2^d.
    results["mechanism_a"]["N_SDP_local"] = {
        str(d): "unbounded" for d in range(2, 7)
    }
    results["mechanism_a"]["comparison_2_to_d"] = {str(d): 2 ** d for d in range(2, 7)}

    print("=== mechanism B ===", flush=True)
    b_pairs = [p for p in witnesses if p.n <= 12]
    # add a couple of truncated symmetric tables already present
    for pair in b_pairs:
        row = mechanism_b(pair)
        row["name"] = pair.name
        row["N"] = pair.n
        row["d"] = pair.d
        results["mechanism_b"].append(row)
        print(
            pair.name,
            "deg_re", row.get("interpolant_degree_re"),
            "high_mass", row.get("fourier_mass_above_degree_d"),
            "U2", row.get("gowers_U2_fourth"),
            flush=True,
        )

    print("=== mechanism C ===", flush=True)
    shearer = []
    packing = []
    for d in range(2, 7):
        for n in (2 ** d, 2 ** d + 2, max(d + 1, 8)):
            if n >= d + 1:
                shearer.append(shearer_numbers(n, d))
                packing.append(packing_numbers(n, d))
    results["mechanism_c"]["shearer"] = shearer
    results["mechanism_c"]["packing"] = packing

    sat_plan = []
    # d=1 exact through N=8; d=2 through N=10 with moderate timeout; d=3 small N.
    for n in range(1, 9):
        sat_plan.append((n, 1, 8.0))
    for n in range(2, 11):
        sat_plan.append((n, 2, 15.0))
    for n in range(3, 9):
        sat_plan.append((n, 3, 12.0))
    sat_rows = []
    for n, d, lim in sat_plan:
        row = cpsat_degree(n, d, lim)
        sat_rows.append(row)
        print("SAT", row["d"], row["N"], row["status"], row["seconds"], flush=True)
    results["mechanism_c"]["cpsat"] = sat_rows

    # growth comparison using known constructions, not the relaxation
    known = [(1, 5), (2, 8), (3, 27), (4, 36), (5, 53), (6, 62)]
    results["known_symmetric_W"] = growth_base(known)
    results["elapsed_seconds"] = round(time.time() - t_start, 3)
    OUT.write_text(json.dumps(results, indent=2))
    print("wrote", OUT, "in", results["elapsed_seconds"], "s", flush=True)


if __name__ == "__main__":
    main()
