#!/usr/bin/env python3
"""Strike 8 driver: exact origin degrees, duals, routes A/B/C, Muse recursion."""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import os
import random
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
DUALS = ART / "duals"
ENGINE = Path("/tmp/strike8_engine")
TIMEOUT = 180

sys.path.insert(0, str(ROOT))
from families import (  # noqa: E402
    anf_degree,
    bbr_layer,
    bits,
    cyclic_consecutive_cubic,
    derivative,
    dickson,
    e123,
    e1234,
    e123_plus_monomial,
    elliptic,
    even_weights,
    random_poly,
    zeros_of,
)
from verify import check_dual_with_tamper, check_separator_with_tamper  # noqa: E402


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def run_engine(args, qbits, timeout=TIMEOUT):
    signal.alarm(timeout)
    try:
        p = subprocess.run(
            [str(ENGINE), *args],
            input=qbits,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
    finally:
        signal.alarm(0)
    if p.returncode != 0:
        raise RuntimeError(f"engine {args} failed rc={p.returncode} err={p.stderr}")
    return p.stdout


def origin_and_sep(q):
    n = len(q).bit_length() - 1
    out = run_engine(["origin", str(n)], bits(q)).splitlines()
    o, origin_val, viol = map(int, out[0].split())
    sep = [int(c) for c in out[1].strip()]
    if viol != 0 or origin_val != 1:
        raise RuntimeError("separator self-check failed")
    return o, sep


def extract_dual(q, k):
    n = len(q).bit_length() - 1
    out = run_engine(["dual", str(n), str(k)], bits(q))
    lines = out.splitlines()
    supp = []
    for line in lines[1:]:
        x, w = map(int, line.split())
        supp.append((x, w))
    return supp


def cube_dim(q):
    n = len(q).bit_length() - 1
    L = 1 << n
    full = [False] * L
    full[0] = True
    best = 0
    for m in range(1, L):
        ok = q[m] == 0
        if ok:
            mm = m
            while mm and ok:
                b = mm & -mm
                if not full[m ^ b]:
                    ok = False
                mm ^= b
        full[m] = ok
        if ok:
            best = max(best, m.bit_count())
    return best


def f3_anf_degree(values):
    a = [v % 3 for v in values]
    n = len(values).bit_length() - 1
    N = 1 << n
    b = 1
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] = (a[x] - a[x - b]) % 3
        b *= 2
    deg = 0
    for mask, c in enumerate(a):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def linear_rank(vectors):
    basis = []
    for v in vectors:
        x = v
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def max_linear_zero_dim(q, cap_subspaces=20000):
    """Exact max dimension of a linear zero subspace, with a subspace cap."""
    n = len(q).bit_length() - 1
    Z = set(zeros_of(q))
    best = 0
    start = frozenset([0])
    seen = {start}
    stack = [(start, 0)]
    while stack:
        S, d = stack.pop()
        if d > best:
            best = d
        if d >= n or len(seen) >= cap_subspaces:
            continue
        for v in range(1, 1 << n):
            if v in S:
                continue
            new = set(S)
            ok = True
            for s in S:
                w = s ^ v
                if w not in Z:
                    ok = False
                    break
                new.add(w)
            if not ok:
                continue
            fs = frozenset(new)
            if fs not in seen:
                seen.add(fs)
                stack.append((fs, d + 1))
                if len(seen) >= cap_subspaces:
                    break
    return best, len(seen) < cap_subspaces


def dual_on_set(points, n, k):
    """Return a dual of degree k supported on `points`, or None."""
    pts = sorted(set(points))
    if 0 not in pts:
        return None
    mons = [0]
    for d in range(1, k + 1):
        for comb in combinations(range(n), d):
            m = 0
            for i in comb:
                m |= 1 << i
            mons.append(m)
    # columns = points, rows = moments; solve mu(0)=1, other free -> 0
    nZ = len(pts)
    index = {x: i for i, x in enumerate(pts)}
    M = len(mons)
    A = [[0] * nZ for _ in range(M)]
    rhs = [0] * M
    for e, m in enumerate(mons):
        # mu(0) contributes 1 to every moment, so the remaining mass is -1.
        rhs[e] = 2
        for x in pts:
            if x == 0:
                continue
            if (x & m) == m:
                A[e][index[x]] = 1
    # GE
    row = 0
    where = [-1] * nZ
    for col in range(1, nZ):
        piv = None
        for r in range(row, M):
            if A[r][col] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        rhs[row], rhs[piv] = rhs[piv], rhs[row]
        inv = 1 if A[row][col] == 1 else 2
        for j in range(col, nZ):
            A[row][j] = (A[row][j] * inv) % 3
        rhs[row] = (rhs[row] * inv) % 3
        for r in range(M):
            if r != row and A[r][col] % 3:
                f = A[r][col]
                for j in range(col, nZ):
                    A[r][j] = (A[r][j] - f * A[row][j]) % 3
                rhs[r] = (rhs[r] - f * rhs[row]) % 3
        where[col] = row
        row += 1
        if row == M:
            break
    for r in range(M):
        if all(A[r][c] % 3 == 0 for c in range(nZ)) and rhs[r] % 3:
            return None
    mu = {0: 1}
    for col in range(1, nZ):
        if where[col] >= 0:
            mu[pts[col]] = rhs[where[col]] % 3
    return {x: w for x, w in mu.items() if w % 3}


def origin_degree_of_set(points, n):
    """Least F3 origin degree of a zero set containing 0."""
    q = [1] * (1 << n)
    for x in points:
        q[x] = 0
    q[0] = 0
    o, _ = origin_and_sep(q)
    return o


def analyze_dual(q, supp, k):
    n = len(q).bit_length() - 1
    support = [x for x, w in supp]
    weights = Counter(x.bit_count() for x in support)
    mu_table = [0] * (1 << n)
    for x, w in supp:
        mu_table[x] = w
    affine_rank = linear_rank([x ^ support[0] for x in support]) if support else 0
    # Is the support contained in a coordinate cube through 0?
    union = 0
    for x in support:
        union |= x
    cube_coords = union.bit_count()
    in_coord_cube = all((x & ~union) == 0 for x in support) and all(
        q[y] == 0 for y in range(1 << n) if (y & ~union) == 0
    )
    # Weight-layer only?
    layer_only = len(weights) == 1
    # Face parity: for each coordinate, mass on x_i=1
    face = []
    for i in range(n):
        mass = 0
        for x, w in supp:
            if x >> i & 1:
                mass = (mass + w) % 3
        face.append(mass)
    return {
        "support": len(supp),
        "weight_hist": dict(sorted(weights.items())),
        "affine_rank": affine_rank,
        "span_coords": cube_coords,
        "support_is_full_coord_cube": bool(in_coord_cube and len(support) == (1 << cube_coords)),
        "layer_only": layer_only,
        "mu_f3_degree": f3_anf_degree(mu_table),
        "face_mass": face,
        "min_support_floor": 1 << (k + 1) if k >= 0 else 1,
    }


def xor_lift_f3_degree(n_sub, r):
    """F3 degree of the r-bit XOR function on F2^r, r <= n_sub."""
    N = 1 << r
    vals = [0] * N
    for x in range(N):
        vals[x] = x.bit_count() & 1
    return f3_anf_degree(vals)


def route_a(q, name):
    n = len(q).bit_length() - 1
    rec = {"name": name, "N": n, "cube": cube_dim(q)}
    if n <= 10:
        dim, exact = max_linear_zero_dim(q)
        rec["linear_zero_dim"] = dim
        rec["linear_zero_exact"] = exact
        # Build one max isotropic-style subspace greedily and measure o(V).
        Z = set(zeros_of(q))
        basis = []
        span = {0}
        for v in range(1, 1 << n):
            new = set(span)
            ok = True
            for s in span:
                w = s ^ v
                if w not in Z:
                    ok = False
                    break
                new.add(w)
            if ok and v not in span:
                basis.append(v)
                span = new
        rec["greedy_linear_dim"] = len(basis)
        rec["greedy_linear_o"] = origin_degree_of_set(span, n) if span else 0
        rec["greedy_is_coord_cube"] = all(b.bit_count() == 1 for b in basis)
    # Ambient coordinate restricted to a non-coordinate linear zero flat:
    # even-weight hyperplane control is recorded separately.
    # Low-codimension affine slice: fix x_{n-1}=0, measure uniform on V∩Z.
    if n >= 2:
        V = [x for x in range(1 << n) if (x >> (n - 1) & 1) == 0]
        inter = [x for x in V if q[x] == 0]
        rec["hyperplane_inter_zeros"] = len(inter)
        rec["hyperplane_even"] = len(inter) % 2 == 0
        mu = dual_on_set(inter, n, 1) if n <= 12 else None
        rec["hyperplane_uniform_k1"] = mu is not None
        if mu is not None:
            rec["hyperplane_k1_support"] = len(mu)
    rec["xor2_f3_degree"] = xor_lift_f3_degree(n, 2)
    rec["xor3_f3_degree"] = xor_lift_f3_degree(n, 3)
    rec["xor4_f3_degree"] = xor_lift_f3_degree(min(n, 4), 4) if n >= 4 else None
    return rec


def route_b(q, name, o):
    n = len(q).bit_length() - 1
    N = 1 << n
    indicator = [1 - v for v in q]  # 1 on Z, 0 outside, values in {0,1} subset F3
    # 1 + (-1)^q over F3: (-1)^0=1, (-1)^1=2, so 1+(-1)^q = 2 on Z and 0 outside.
    signed = [2 if q[x] == 0 else 0 for x in range(N)]
    rec = {
        "name": name,
        "indicator_f3_degree": f3_anf_degree(indicator),
        "signed_f3_degree": f3_anf_degree(signed),
        "trials": [],
    }

    def moments_zero(mu, k):
        for d in range(0, k + 1):
            if d == 0:
                if sum(mu) % 3:
                    return False
                continue
            for comb in combinations(range(n), d):
                m = 0
                for i in comb:
                    m |= 1 << i
                s = 0
                for x in range(N):
                    if (x & m) == m:
                        s += mu[x]
                if s % 3:
                    return False
        return True

    candidates = []
    candidates.append(("g=1", [1] * N))
    # linear g = 1 + x_0
    g = [1 + ((x >> 0) & 1) for x in range(N)]
    candidates.append(("g=1+x0", g))
    # g = 1 - x0
    g = [(1 - ((x >> 0) & 1)) % 3 for x in range(N)]
    candidates.append(("g=1-x0", g))
    # product over coordinates of (1 + x_i) = 2^{wt} 
    g = [pow(2, x.bit_count(), 3) for x in range(N)]
    candidates.append(("g=2^{wt}", g))
    # g = indicator of even weight
    g = [1 if x.bit_count() % 2 == 0 else 0 for x in range(N)]
    candidates.append(("g=even", g))
    rng = random.Random(8)
    for t in range(6):
        coeffs = [rng.randrange(3) for _ in range(N)]
        # random degree <=2 polynomial
        vals = [0] * N
        mons = [0] + [1 << i for i in range(n)]
        for i, j in combinations(range(n), 2):
            mons.append((1 << i) | (1 << j))
        chosen = [mons[rng.randrange(len(mons))] for _ in range(min(8, len(mons)))]
        cs = [rng.randrange(1, 3) for _ in chosen]
        for x in range(N):
            s = 1  # keep g(0) likely nonzero
            for m, c in zip(chosen, cs):
                if (x & m) == m:
                    s += c
            vals[x] = s % 3
        candidates.append((f"rand_deg2_{t}", vals))

    best_k = -1
    for label, g in candidates:
        mu = [(indicator[x] * g[x]) % 3 for x in range(N)]
        if mu[0] % 3 == 0:
            rec["trials"].append({"g": label, "mu0": 0, "max_k": -1})
            continue
        max_k = -1
        for k in range(0, min(o, 6)):
            if moments_zero(mu, k):
                max_k = k
            else:
                break
        rec["trials"].append({"g": label, "mu0": mu[0], "max_k": max_k, "supp": sum(1 for v in mu if v)})
        if max_k > best_k:
            best_k = max_k
    rec["best_k"] = best_k
    rec["kills_degree"] = best_k
    rec["matches_o_minus_1"] = best_k >= o - 1
    return rec


def fold_along_shift(q, a, mu):
    if q[a] != 1:
        return None
    folded = defaultdict(int)
    for x, weight in mu.items():
        weight %= 3
        if weight == 0:
            continue
        if q[x] == 0:
            target = x
        elif q[x ^ a] == 0:
            target = x ^ a
        else:
            return None
        folded[target] = (folded[target] + weight) % 3
    return {x: w for x, w in folded.items() if w % 3}


def cube_measure_on_set(points, n):
    """Alternating measure if `points` is a coordinate cube through 0, else None."""
    S = set(points)
    if 0 not in S:
        return None
    union = 0
    for x in S:
        union |= x
    cube = [y for y in range(1 << n) if (y & ~union) == 0]
    if set(cube) != S:
        return None
    mu = {}
    for y in cube:
        mu[y] = 2 if (y.bit_count() & 1) else 1
    return mu


def greedy_flat_measure(q, n):
    Z = set(zeros_of(q))
    span = {0}
    for v in range(1, 1 << n):
        new = set(span)
        ok = True
        for s in span:
            w = s ^ v
            if w not in Z:
                ok = False
                break
            new.add(w)
        if ok and v not in span:
            span = new
    # Try alternating measure in a linear identification only if span is a coord cube.
    mu = cube_measure_on_set(span, n)
    if mu:
        return mu, len(span).bit_length() - 1, "coord_cube"
    # Fall back: exact dual of degree 0 (constant mass) if |span| ≢ 0 mod 3? constant 1 on span
    # Use dual_on_set for k=0,1,... up to dim
    dim = len(span).bit_length() - 1
    for k in range(dim, -1, -1):
        mu = dual_on_set(span, n, k)
        if mu and mu.get(0, 0) % 3:
            return mu, k + 1, "linear_flat"
    return {0: 1}, 1, "origin_only"


def muse_recursion(q, name, true_o, max_shifts=8):
    """Derivative-slice duals folded back to Z(q) and glued over F3."""
    n = len(q).bit_length() - 1
    N = 1 << n
    atoms = []
    # Depth 0: dual on a greedy linear zero flat of q itself.
    mu0, strength0, kind0 = greedy_flat_measure(q, n)
    atoms.append(("flat0", mu0, strength0, kind0, 0))

    # Also the exact unrestricted dual of degree min(true_o-1, 3) if n small.
    # Derivative slices.
    scored = []
    actives = [a for a in range(1, N) if q[a] == 1]
    # Prefer low-weight actives, then a deterministic sample of the rest.
    actives.sort(key=lambda a: (a.bit_count(), a))
    sample = actives[: min(len(actives), 24 if n <= 10 else 16)]
    if len(actives) > len(sample):
        step = max(1, len(actives) // 8)
        sample.extend(actives[len(sample) :: step][:8])
    seen_a = set()
    for a in sample:
        if a in seen_a:
            continue
        seen_a.add(a)
        Da = derivative(q, a)
        try:
            oa, _ = origin_and_sep(Da)
        except Exception:
            continue
        scored.append((oa, a.bit_count(), a, Da))
    scored.sort(reverse=True)
    slice_rows = []
    for oa, wt, a, Da in scored[:max_shifts]:
        mu_slice, strength, kind = greedy_flat_measure(Da, n)
        folded = fold_along_shift(q, a, mu_slice)
        slice_rows.append(
            {
                "a": a,
                "wt": wt,
                "o_Da": oa,
                "slice_kind": kind,
                "slice_strength": strength,
                "folded": folded is not None,
                "folded_supp": 0 if folded is None else len(folded),
                "folded_origin": 0 if folded is None else folded.get(0, 0),
            }
        )
        if folded and folded.get(0, 0) % 3:
            atoms.append((f"fold_{a}", folded, strength, kind, oa))

    # Glue atoms over F3: try single atoms and pairwise combinations.
    best = {"k": -1, "support": 0, "how": None, "mu": None}
    candidates = []
    for label, mu, strength, kind, oa in atoms:
        candidates.append((label, mu))
    for i in range(len(atoms)):
        for j in range(i + 1, min(len(atoms), i + 5)):
            for c in (1, 2):
                mu = defaultdict(int)
                for x, w in atoms[i][1].items():
                    mu[x] = (mu[x] + w) % 3
                for x, w in atoms[j][1].items():
                    mu[x] = (mu[x] + c * w) % 3
                mu = {x: w for x, w in mu.items() if w % 3}
                if mu.get(0, 0) % 3:
                    candidates.append((f"{atoms[i][0]}+{c}*{atoms[j][0]}", mu))

    for label, mu in candidates:
        # support must stay in Z(q)
        if any(q[x] != 0 for x in mu):
            continue
        supp = [(x, w) for x, w in mu.items()]
        max_k = -1
        for k in range(0, true_o):
            try:
                check_dual_with_tamper(q, supp, k)
                max_k = k
            except AssertionError:
                break
        if max_k > best["k"] or (max_k == best["k"] and (best["mu"] is None or len(mu) < best["support"])):
            best = {"k": max_k, "support": len(mu), "how": label, "mu": mu}

    claimed = best["k"] + 1  # certified lower bound on o
    return {
        "name": name,
        "true_o": true_o,
        "depth0_kind": kind0,
        "depth0_strength": strength0,
        "n_active": sum(1 for x in range(1, N) if q[x] == 1),
        "slices": slice_rows,
        "best_k": best["k"],
        "claimed_o_lower": claimed,
        "best_support": best["support"],
        "best_how": best["how"],
        "matches_true": claimed == true_o,
        "overclaims": claimed > true_o,
        "false_kill_bbr": False,  # filled by caller
    }


def can_separate(q, K):
    n = len(q).bit_length() - 1
    out = run_engine(["can", str(n), str(K)], bits(q)).strip()
    return out == "1"


def route_c():
    rows = []
    # Exact low-o tests: does a degree-3 or 4 q have o <= 3 at N=16,18,20?
    targets = []
    for n in (16, 18, 20):
        targets.append((f"e123_N{n}", e123(n), 3))
        targets.append((f"e1234_N{n}", e1234(n), 4))
        targets.append((f"bbr_mod8_N{n}", bbr_layer(n, 3), 3))
        targets.append((f"cyclic_N{n}", cyclic_consecutive_cubic(n), 3))
        for s in range(4):
            targets.append((f"rand_cubic_N{n}_s{s}", random_poly(n, 3, 1000 + 17 * n + s), 3))
            targets.append((f"rand_quartic_N{n}_s{s}", random_poly(n, 4, 2000 + 19 * n + s), 4))
        # local perturbations of e123
        for mask in (0b111, 0b1111, (1 << (n - 1)) | 0b11):
            if mask < (1 << n):
                targets.append((f"e123_flip_{mask}_N{n}", e123_plus_monomial(n, mask), 3))

    for name, q, deg in targets:
        n = len(q).bit_length() - 1
        t0 = time.time()
        sep3 = can_separate(q, 3)
        sep2 = can_separate(q, 2)
        # exact o only when n<=16 or when o<=3 (then we already know)
        exact_o = None
        if n <= 16 or sep3:
            exact_o, _ = origin_and_sep(q)
        rows.append(
            {
                "name": name,
                "N": n,
                "deg": anf_degree(q),
                "zeros": sum(1 for v in q if v == 0),
                "o_le_2": sep2,
                "o_le_3": sep3,
                "exact_o": exact_o,
                "cube": cube_dim(q) if n <= 16 else None,
                "secs": round(time.time() - t0, 3),
            }
        )
        print(
            f"C {name} o<=2={sep2} o<=3={sep3} exact={exact_o} t={rows[-1]['secs']}",
            flush=True,
        )
    return rows


def catalog():
    items = [
        ("elliptic_r4", elliptic(4)),
        ("elliptic_r3", elliptic(3)),
        ("elliptic_r5", elliptic(5)),
        ("dickson_r4", dickson(4)),
        ("dickson_r5", dickson(5)),
        ("e123_N8", e123(8)),
        ("e123_N10", e123(10)),
        ("e123_N12", e123(12)),
        ("e123_N14", e123(14)),
        ("e1234_N10", e1234(10)),
        ("e1234_N12", e1234(12)),
        ("e1234_N14", e1234(14)),
        ("e1234_N16", e1234(16)),
        ("bbr_mod8_N8", bbr_layer(8, 3)),
        ("bbr_mod8_N12", bbr_layer(12, 3)),
        ("rand_cubic_N8_s0", random_poly(8, 3, 20261220)),
        ("rand_cubic_N12_s0", random_poly(12, 3, 20261220)),
        ("e123_plus_x0x1x2_N12", e123_plus_monomial(12, 0b111)),
        ("cyclic_cubic_N12", cyclic_consecutive_cubic(12)),
    ]
    return items


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    ART.mkdir(parents=True, exist_ok=True)
    DUALS.mkdir(parents=True, exist_ok=True)
    if not ENGINE.exists():
        subprocess.check_call(
            ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")]
        )

    t_all = time.time()
    table = []
    analyses = []
    print("=== exact origin degrees and duals ===", flush=True)
    for name, q in catalog():
        n = len(q).bit_length() - 1
        t0 = time.time()
        o, sep = origin_and_sep(q)
        check_separator_with_tamper(q, sep, o)
        k = o - 1
        if n <= 16 and k >= 0:
            supp = extract_dual(q, k)
            check_dual_with_tamper(q, supp, k)
            dual_path = DUALS / f"{name}.dual"
            with dual_path.open("w") as f:
                f.write(f"DUAL {len(supp)}\n")
                for x, w in supp:
                    f.write(f"{x} {w}\n")
            analysis = analyze_dual(q, supp, k)
        else:
            supp = []
            analysis = {}
        row = {
            "name": name,
            "N": n,
            "degF2": anf_degree(q),
            "zeros": sum(1 for v in q if v == 0),
            "o": o,
            "cube": cube_dim(q),
            "nonsubcube_gap": o - cube_dim(q),
            "dual_support": len(supp),
            "qbits": bits(q),
            "separator": sep,
            "secs": round(time.time() - t0, 3),
        }
        table.append(row)
        analyses.append({"name": name, **analysis})
        print(
            f"{name} N={n} o={o} cube={row['cube']} gap={row['nonsubcube_gap']} "
            f"|Z|={row['zeros']} dual={len(supp)} t={row['secs']}",
            flush=True,
        )

    (ART / "origin_table.json").write_text(json.dumps(table, indent=2) + "\n")
    (ART / "dual_analysis.json").write_text(json.dumps(analyses, indent=2) + "\n")

    print("=== Route A ===", flush=True)
    route_a_rows = []
    for name, q in catalog():
        if len(q).bit_length() - 1 > 12:
            continue
        rec = route_a(q, name)
        route_a_rows.append(rec)
        print(f"A {name} { {k: rec[k] for k in rec if k != 'name'} }", flush=True)
    # even-weight hyperplane control: linear dim N-1, cube 0
    for n in (6, 8, 10):
        q = even_weights(n)
        o, _ = origin_and_sep(q)
        dim, exact = max_linear_zero_dim(q)
        route_a_rows.append(
            {
                "name": f"even_N{n}",
                "N": n,
                "o": o,
                "cube": cube_dim(q),
                "linear_zero_dim": dim,
                "linear_zero_exact": exact,
                "note": "even hyperplane: linear dim is not an o-bound",
            }
        )
        print(f"A even_N{n} o={o} cube={cube_dim(q)} lin={dim}", flush=True)
    (ART / "route_a.json").write_text(json.dumps(route_a_rows, indent=2) + "\n")

    print("=== Route B ===", flush=True)
    route_b_rows = []
    o_of = {r["name"]: r["o"] for r in table}
    for name, q in catalog():
        if len(q).bit_length() - 1 > 12:
            continue
        rec = route_b(q, name, o_of[name])
        route_b_rows.append(rec)
        print(
            f"B {name} 1Z_deg={rec['indicator_f3_degree']} best_k={rec['best_k']} "
            f"match={rec['matches_o_minus_1']}",
            flush=True,
        )
    (ART / "route_b.json").write_text(json.dumps(route_b_rows, indent=2) + "\n")

    print("=== Muse recursion ===", flush=True)
    muse_rows = []
    bench = [
        ("elliptic_r4", elliptic(4)),
        ("dickson_r4", dickson(4)),
        ("e123_N8", e123(8)),
        ("e123_N10", e123(10)),
        ("e123_N12", e123(12)),
        ("bbr_mod8_N8", bbr_layer(8, 3)),
        ("bbr_mod8_N12", bbr_layer(12, 3)),
        ("rand_cubic_N8_s0", random_poly(8, 3, 20261220)),
        ("rand_cubic_N12_s0", random_poly(12, 3, 20261220)),
        ("even_N8", even_weights(8)),
    ]
    o_lookup = dict(o_of)
    for name, q in bench:
        if name not in o_lookup:
            o_lookup[name], _ = origin_and_sep(q)
        rec = muse_recursion(q, name, o_lookup[name], max_shifts=6 if len(q) > 1024 else 8)
        # BBR sanity: claimed lower bound must not exceed true o, and for
        # layers with a linear partner must stay <= 2.
        rec["false_kill_bbr"] = rec["claimed_o_lower"] > o_lookup[name]
        if name.startswith("e123_N8") or name.startswith("e123_N10") or name.startswith("even_"):
            rec["bbr_linear_partner_gate"] = rec["claimed_o_lower"] <= 2 or name.startswith("even_")
        muse_rows.append(rec)
        print(
            f"MUSE {name} true_o={rec['true_o']} claimed>={rec['claimed_o_lower']} "
            f"how={rec['best_how']} over={rec['overclaims']}",
            flush=True,
        )
    (ART / "muse_recursion.json").write_text(json.dumps(muse_rows, indent=2) + "\n")

    print("=== Route C ===", flush=True)
    c_rows = route_c()
    (ART / "route_c.json").write_text(json.dumps(c_rows, indent=2) + "\n")

    summary = {
        "elapsed_s": round(time.time() - t_all, 3),
        "n_exact": len(table),
        "nonsubcube": [
            {"name": r["name"], "o": r["o"], "cube": r["cube"], "gap": r["nonsubcube_gap"]}
            for r in table
            if r["nonsubcube_gap"] > 0
        ],
        "route_c_low": [r for r in c_rows if r["o_le_3"]],
        "muse_overclaims": [r["name"] for r in muse_rows if r["overclaims"]],
    }
    (ART / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("SUMMARY", json.dumps(summary, indent=2), flush=True)
    print(f"elapsed {summary['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
