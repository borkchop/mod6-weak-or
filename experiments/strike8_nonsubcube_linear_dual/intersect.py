#!/usr/bin/env python3
"""Duals supported on Z(q) ∩ {D_a q = 0}, never on Z(D_a q) alone.

S_a = {x : q(x) = 0 and D_a q(x) = 0} is always a subset of Z(q) and
contains the origin. When q(a) = 0 this equals Z(q) ∩ Z(q(·+a)).
When q(a) = 1 the two sets differ, and the intersection with the translate
misses the origin, so it cannot carry an origin dual.
"""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import json
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
DUALS = ART / "duals"
ENGINE = Path("/tmp/strike8_engine")
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    bbr_layer,
    bits,
    derivative,
    dickson,
    e123,
    elliptic,
    random_poly,
)
from verify import check_dual_with_tamper  # noqa: E402


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def run_engine(args, qbits, timeout=180):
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
        raise RuntimeError(f"engine {args} rc={p.returncode} {p.stderr}")
    return p.stdout


def origin_degree(q):
    n = len(q).bit_length() - 1
    out = run_engine(["origin", str(n)], bits(q)).splitlines()
    return int(out[0].split()[0])


def can_separate(q, K):
    n = len(q).bit_length() - 1
    return run_engine(["can", str(n), str(K)], bits(q)).strip() == "1"


def extract_dual(q, k):
    n = len(q).bit_length() - 1
    out = run_engine(["dual", str(n), str(k)], bits(q))
    supp = []
    for line in out.splitlines()[1:]:
        x, w = map(int, line.split())
        supp.append((x, w))
    return supp


def slice_set(q, a):
    """S_a = {q = 0, D_a q = 0}, always inside Z(q) and containing 0."""
    Da = derivative(q, a)
    return [x for x in range(len(q)) if q[x] == 0 and Da[x] == 0]


def synthetic_from_set(points, n):
    q = [1] * (1 << n)
    for x in points:
        q[x] = 0
    q[0] = 0
    return q


def cube_dim_of_set(points, n):
    S = set(points)
    if 0 not in S:
        return 0
    best = 0
    # Coordinate cubes through the origin only.
    L = 1 << n
    full = [False] * L
    full[0] = True
    for m in range(1, L):
        ok = m in S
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


def symmetric_weight_separator(N, K):
    """Least-or-equal-K symmetric separator for zeros of weight divisible by 4."""

    def binom(n, k):
        if k < 0 or k > n:
            return 0
        r = 1
        for i in range(k):
            r = r * (n - i) // (i + 1)
        return r

    def top_coeff(f, d):
        s = 0
        for k in range(d + 1):
            s += binom(d, k) * f[k] * pow(2, d - k, 3)
        return s % 3

    fixed = {0: 1}
    for w in range(1, N + 1):
        if w % 4 == 0:
            fixed[w] = 0
    free = [w for w in range(N + 1) if w not in fixed]
    rows = []
    rhs = []
    for d in range(K + 1, N + 1):
        coeffs = [0] * (N + 1)
        for k in range(d + 1):
            coeffs[k] = (binom(d, k) * pow(2, d - k, 3)) % 3
        acc = 0
        for w, val in fixed.items():
            if w <= d:
                acc = (acc + coeffs[w] * val) % 3
        rows.append([coeffs[w] if w <= d else 0 for w in free])
        rhs.append((-acc) % 3)
    M = len(rows)
    C = len(free)
    A = [rows[i][:] + [rhs[i]] for i in range(M)]
    r = 0
    where = [-1] * C
    for c in range(C):
        piv = None
        for i in range(r, M):
            if A[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 if A[r][c] == 1 else 2
        for j in range(c, C + 1):
            A[r][j] = (A[r][j] * inv) % 3
        for i in range(M):
            if i != r and A[i][c] % 3:
                fct = A[i][c]
                for j in range(c, C + 1):
                    A[i][j] = (A[i][j] - fct * A[r][j]) % 3
        where[c] = r
        r += 1
    for i in range(M):
        if all(A[i][c] % 3 == 0 for c in range(C)) and A[i][C] % 3:
            return None, None
    sol = [0] * C
    for c in range(C):
        if where[c] >= 0:
            sol[c] = A[where[c]][C]
    f = [0] * (N + 1)
    for w, val in fixed.items():
        f[w] = val
    for w, val in zip(free, sol):
        f[w] = val
    deg = max(d for d in range(N + 1) if top_coeff(f, d))
    # Direct zero check.
    if f[0] != 1 or any(f[w] % 3 for w in range(1, N + 1) if w % 4 == 0):
        return None, None
    return f, deg


def audit_derivative_support():
    q = e123(8)
    a = 1
    Da = derivative(q, a)
    ZDa = [x for x in range(256) if Da[x] == 0]
    off = [x for x in ZDa if q[x] == 1]
    Sa = slice_set(q, a)
    inter = [x for x in range(256) if q[x] == 0 and q[x ^ a] == 0]
    return {
        "name": "e123_N8",
        "a": a,
        "q_a": q[a],
        "Z_Da": len(ZDa),
        "Z_Da_outside_Zq": len(off),
        "S_a": len(Sa),
        "intersection_translate": len(inter),
        "S_a_subset_Zq": all(q[x] == 0 for x in Sa),
        "origin_in_S_a": 0 in Sa,
        "identity_intersection_equals_Sa": inter == Sa,
    }


def best_slice_bound(q, max_shifts=12):
    n = len(q).bit_length() - 1
    N = 1 << n
    scored = []
    candidates = list(range(1, N))
    candidates.sort(key=lambda a: (a.bit_count(), a))
    sample = candidates[:max_shifts]
    if N > max_shifts:
        step = max(1, (N - 1) // max_shifts)
        sample.extend(candidates[::step][:max_shifts])
    seen = set()
    rows = []
    best = {"a": None, "o_Sa": 0, "size": 0, "dual": None, "k": -1}
    for a in sample:
        if a in seen:
            continue
        seen.add(a)
        Sa = slice_set(q, a)
        if len(Sa) <= 1:
            rows.append({"a": a, "q_a": q[a], "size": len(Sa), "o_Sa": 0})
            continue
        qs = synthetic_from_set(Sa, n)
        o_sa = origin_degree(qs)
        rec = {"a": a, "q_a": q[a], "size": len(Sa), "o_Sa": o_sa, "subset": True}
        if n <= 16 and o_sa >= 1:
            dual = extract_dual(qs, o_sa - 1)
            check_dual_with_tamper(q, dual, o_sa - 1)
            rec["dual_support"] = len(dual)
            rec["tamper"] = True
            if o_sa > best["o_Sa"]:
                best = {"a": a, "o_Sa": o_sa, "size": len(Sa), "dual": dual, "k": o_sa - 1}
        elif o_sa > best["o_Sa"]:
            best = {"a": a, "o_Sa": o_sa, "size": len(Sa), "dual": None, "k": o_sa - 1}
        rows.append(rec)
    return best, rows


def glue_two(q, mu, nu):
    best = None
    for c in (1, 2):
        acc = defaultdict(int)
        for x, w in mu:
            acc[x] = (acc[x] + w) % 3
        for x, w in nu:
            acc[x] = (acc[x] + c * w) % 3
        glued = [(x, w) for x, w in acc.items() if w]
        if not glued or dict(glued).get(0, 0) % 3 == 0:
            continue
        if any(q[x] != 0 for x, _ in glued):
            continue
        max_k = -1
        for k in range(0, 8):
            try:
                check_dual_with_tamper(q, glued, k)
                max_k = k
            except AssertionError:
                break
        if best is None or max_k > best["k"]:
            best = {"c": c, "k": max_k, "support": len(glued), "dual": glued}
    return best


def save_dual(path, supp):
    with path.open("w") as f:
        f.write(f"DUAL {len(supp)}\n")
        for x, w in supp:
            f.write(f"{x} {w}\n")


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    ART.mkdir(parents=True, exist_ok=True)
    DUALS.mkdir(parents=True, exist_ok=True)
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")]
    )

    audit = audit_derivative_support()
    print("AUDIT", json.dumps(audit), flush=True)
    if audit["Z_Da_outside_Zq"] == 0:
        raise SystemExit("expected Z(D_a q) to leave Z(q)")
    (ART / "derivative_support_audit.json").write_text(json.dumps(audit, indent=2) + "\n")

    instances = [
        ("elliptic_r4", elliptic(4), None),
        ("dickson_r4", dickson(4), None),
        ("e123_N8", e123(8), 3),
        ("e123_N10", e123(10), 3),
        ("e123_N12", e123(12), 3),
        ("e123_N14", e123(14), 3),
        ("rand_cubic_N8", random_poly(8, 3, 20261220), 3),
        ("rand_cubic_N12", random_poly(12, 3, 20261220), 3),
        ("bbr_mod4_N11", bbr_layer(11, 2), 2),
        ("bbr_mod8_N8", bbr_layer(8, 3), 3),
        ("bbr_mod8_N12", bbr_layer(12, 3), 3),
    ]

    results = []
    print("=== intersection-slice duals ===", flush=True)
    for name, q, d in instances:
        t0 = time.time()
        true_o = origin_degree(q)
        n = len(q).bit_length() - 1
        shifts = 10 if n <= 10 else 8
        best, rows = best_slice_bound(q, max_shifts=shifts)
        glue = None
        duals = [r for r in rows if r.get("dual_support")]
        # Recompute two strongest slice duals for an F3 glue.
        strong = sorted(rows, key=lambda r: -r.get("o_Sa", 0))[:2]
        extracted = []
        for rec in strong:
            if rec.get("o_Sa", 0) < 1 or n > 16:
                continue
            Sa = slice_set(q, rec["a"])
            qs = synthetic_from_set(Sa, n)
            extracted.append(extract_dual(qs, rec["o_Sa"] - 1))
        if len(extracted) == 2:
            glue = glue_two(q, extracted[0], extracted[1])
        claimed = best["o_Sa"]
        if glue and glue["k"] + 1 > claimed:
            claimed = glue["k"] + 1
        if best["dual"] is not None:
            save_dual(DUALS / f"{name}_slice.dual", best["dual"])
        gate_e123 = True
        if name == "e123_N14":
            gate_e123 = claimed <= 3 and true_o == 3
        rec = {
            "name": name,
            "N": n,
            "true_o": true_o,
            "best_a": best["a"],
            "best_Sa_size": best["size"],
            "slice_o": best["o_Sa"],
            "glue_k": None if glue is None else glue["k"],
            "claimed_lower": claimed,
            "overclaim": claimed > true_o,
            "e123_N14_gate": gate_e123,
            "secs": round(time.time() - t0, 3),
            "slices": rows,
        }
        results.append(rec)
        print(
            f"{name} true_o={true_o} slice_o={best['o_Sa']} claimed={claimed} "
            f"over={rec['overclaim']} t={rec['secs']}",
            flush=True,
        )

    # BBR calibration: K = 2d at N = 2d(d+1)-1.
    print("=== BBR K=2d gates ===", flush=True)
    bbr_gates = []
    for d in (2, 3):
        N = 2 * d * (d + 1) - 1
        K = 2 * d
        q = e123(N)
        t0 = time.time()
        if N <= 16:
            sep_ok = can_separate(q, K)
            best_slice = 0
            for a in (1, 3, 7, 15):
                Sa = slice_set(q, a)
                if len(Sa) <= 1:
                    continue
                best_slice = max(best_slice, origin_degree(synthetic_from_set(Sa, N)))
            sep_deg = None
        else:
            # Full interpolation at N=23 exceeds the 180s call budget for K>=5.
            # A symmetric separator of degree 5 is an explicit upper witness,
            # and degree-3 / degree-4 separators are excluded by the engine.
            no_deg3 = not can_separate(q, 3)
            no_deg4 = not can_separate(q, 4)
            f, sep_deg = symmetric_weight_separator(N, K)
            sep_ok = f is not None and sep_deg <= K and no_deg3 and no_deg4
            best_slice = 0
            for a in (1, 3, 7, 15):
                Sa = slice_set(q, a)
                best_slice = max(best_slice, cube_dim_of_set(Sa, N))
            (ART / "e123_N23_symmetric_separator.json").write_text(
                json.dumps({"N": N, "K": K, "degree": sep_deg, "f": f, "no_deg3": no_deg3, "no_deg4": no_deg4}, indent=2)
                + "\n"
            )
        false_kill = best_slice > K or (not sep_ok)
        gate = {
            "d": d,
            "N": N,
            "K": K,
            "separator_of_degree_K": sep_ok,
            "separator_degree": sep_deg,
            "slice_lower": best_slice,
            "false_kill": false_kill,
            "secs": round(time.time() - t0, 3),
        }
        bbr_gates.append(gate)
        print(gate, flush=True)

    payload = {"audit": audit, "instances": results, "bbr_gates": bbr_gates}
    (ART / "intersection_duals.json").write_text(json.dumps(payload, indent=2) + "\n")
    if any(r["overclaim"] for r in results):
        raise SystemExit("intersection dual overclaimed true origin degree")
    if any(g["false_kill"] for g in bbr_gates):
        raise SystemExit("BBR gate failed")
    e123_14 = next(r for r in results if r["name"] == "e123_N14")
    if not e123_14["e123_N14_gate"]:
        raise SystemExit("e123 N=14 K=3 gate failed")
    print("INTERSECTION_OK", flush=True)


if __name__ == "__main__":
    main()
