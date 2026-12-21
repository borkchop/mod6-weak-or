#!/usr/bin/env python3
"""Mandatory BBR sanity gates. Hard 180s alarm."""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import signal
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine, exact_o, sq1, sq2, stats  # noqa: E402
from engine_client import run_engine  # noqa: E402
from families import bits, e123, e2_only, slice_set, synthetic_from_set  # noqa: E402

T0 = time.time()


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def origin_of_set(points, n):
    return exact_o(synthetic_from_set(points, n))


def binom_mod3_degree_table(f):
    N = len(f) - 1
    deg = 0
    for d in range(N + 1):
        coeff = 0
        for k in range(d + 1):
            coeff += comb(d, k) * f[k] * pow(2, d - k, 3)
        if coeff % 3:
            deg = d
    return deg


def symmetric_separator_e123(N, K):
    """Least-or-equal-K symmetric separator for zeros of weight divisible by 4."""

    def top_ok_rows():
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
                coeffs[k] = (comb(d, k) * pow(2, d - k, 3)) % 3
            acc = 0
            for w, val in fixed.items():
                if w <= d:
                    acc = (acc + coeffs[w] * val) % 3
            rows.append([coeffs[w] if w <= d else 0 for w in free])
            rhs.append((-acc) % 3)
        return fixed, free, rows, rhs

    fixed, free, rows, rhs = top_ok_rows()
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
    if f[0] != 1 or any(f[w] % 3 for w in range(1, N + 1) if w % 4 == 0):
        return None, None
    return f, binom_mod3_degree_table(f)


def symmetric_square_partner(N, D):
    """Search symmetric b(w) of F3-degree <= D, b(0)=0, b(w)!=0 for w=4,8,...,<=N."""
    zeros_w = [w for w in range(1, N + 1) if w % 4 == 0]
    # Unknowns f[1]..f[N], f[0]=0. Degree constraint: top coefficients vanish above D.
    free = list(range(1, N + 1))
    # We'll brute small D by sampling linear algebra with random nonzero constraints
    # on zero weights: require f(w) in {1,2}. Exhaust 2^{#zeros} is tiny for N=23 (5 zeros).
    targets = zeros_w
    from itertools import product

    for values in product((1, 2), repeat=len(targets)):
        fixed = {0: 0}
        for w, v in zip(targets, values):
            fixed[w] = v
        free_w = [w for w in range(1, N + 1) if w not in fixed]
        rows = []
        rhs = []
        for d in range(D + 1, N + 1):
            coeffs = [(comb(d, k) * pow(2, d - k, 3)) % 3 for k in range(d + 1)]
            acc = 0
            row = [0] * len(free_w)
            for k, val in fixed.items():
                if k <= d:
                    acc = (acc + coeffs[k] * val) % 3
            for j, w in enumerate(free_w):
                if w <= d:
                    row[j] = coeffs[w]
            rows.append(row)
            rhs.append((-acc) % 3)
        # solve
        M = len(rows)
        C = len(free_w)
        if C == 0:
            if all(r % 3 == 0 for r in rhs):
                f = [0] * (N + 1)
                for w, val in fixed.items():
                    f[w] = val
                if binom_mod3_degree_table(f) <= D:
                    return f
            continue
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
        bad = False
        for i in range(M):
            if all(A[i][c] % 3 == 0 for c in range(C)) and A[i][C] % 3:
                bad = True
                break
        if bad:
            continue
        sol = [0] * C
        for c in range(C):
            if where[c] >= 0:
                sol[c] = A[where[c]][C]
        f = [0] * (N + 1)
        for w, val in fixed.items():
            f[w] = val
        for w, val in zip(free_w, sol):
            f[w] = val
        if any(f[w] % 3 == 0 for w in targets):
            continue
        if binom_mod3_degree_table(f) <= D:
            return f
    return None


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    gates = []

    # d=2, N=10, q=e_2. User gate: SAT.
    q = e2_only(10)
    st = stats(q)
    o, sep = exact_o(q, sep_out=True)
    s1, c1 = sq1(q)
    s2, s2out = sq2(q)
    sa = 0
    for i in range(10):
        sa = max(sa, origin_of_set(slice_set(q, [1 << i]), 10))
    gate = {
        "name": "d2_N10_e2",
        "d": 2,
        "N": 10,
        "o": o,
        "cube": st["cube"],
        "slice_o": sa,
        "sq1": s1,
        "sq2": s2,
        "sq1_coeff": c1,
        "sq2_witness": s2out if s2 == "SAT" else None,
        "separator": sep,
        "K": 4,
        "separator_deg_le_2d": o <= 4,
        "false_kill": False,
    }
    # A dual/slice claim that o>=5 would contradict o<=4.
    if o > 4 or sa > 4:
        gate["false_kill"] = True
    if s2 != "SAT" and s1 != "SAT":
        # If both searches fail, we cannot certify SAT; mark unknown rather than kill.
        gate["sat_status"] = "UNKNOWN"
    else:
        gate["sat_status"] = "SAT"
    gates.append(gate)
    print("GATE", gate, flush=True)

    # d=2, N=11, e1+e2+e3 as mod-4 BBR layer. Strike8: o=2.
    q = e123(11)
    st = stats(q)
    o = exact_o(q)
    s1, c1 = sq1(q)
    gate = {
        "name": "d2_N11_e123",
        "d": 2,
        "N": 11,
        "o": o,
        "cube": st["cube"],
        "sq1": s1,
        "sq1_coeff": c1,
        "false_kill": o > 4,
        "sat_status": "SAT" if s1 == "SAT" or o <= 4 else "UNKNOWN",
    }
    gates.append(gate)
    print("GATE", gate, flush=True)

    # d=3, N=23, e1+e2+e3. Symmetric separator and square partner.
    fsep = None
    o_sym = None
    for K in range(0, 8):
        f, deg = symmetric_separator_e123(23, K)
        if f is not None:
            fsep, o_sym = f, deg
            break
    b3 = symmetric_square_partner(23, 3)
    b2 = symmetric_square_partner(23, 2)
    # Sample a few slices via weight structure is expensive at N=23; use coordinate
    # slice origin only if time remains. Skip full 2^23 origin.
    gate = {
        "name": "d3_N23_e123",
        "d": 3,
        "N": 23,
        "symmetric_separator": fsep,
        "symmetric_o_upper": o_sym,
        "square_deg2_symmetric": b2,
        "square_deg3_symmetric": b3,
        "o_le_6": o_sym is not None and o_sym <= 6,
        "d3sq_le_3": b3 is not None,
        "false_kill": False,
    }
    if o_sym is not None and o_sym > 6:
        gate["false_kill"] = True
    # Claiming d_3^sq > 3 would contradict a verified degree-3 partner.
    gates.append(gate)
    print(
        f"GATE d3_N23 o_sym<={o_sym} d3sq3={b3 is not None} d3sq2={b2 is not None}",
        flush=True,
    )

    # Extra: d=3 N=16 e123 still below BBR threshold; o=4<=6.
    q = e123(16)
    o = exact_o(q)
    gates.append({"name": "d3_N16_e123", "o": o, "false_kill": o > 6, "K": 6})
    print(f"GATE d3_N16 o={o}", flush=True)

    ok = all(not g.get("false_kill") for g in gates)
    sat_ok = gates[0].get("sat_status") == "SAT"
    n23_ok = gates[2].get("o_le_6") and gates[2].get("d3sq_le_3")
    report = {
        "gates": gates,
        "BBR_SANITY_OK": bool(ok and sat_ok and n23_ok),
        "d2_N10_SAT": sat_ok,
        "d3_N23_o_le_6": gates[2].get("o_le_6"),
        "d3_N23_d3sq_le_3": gates[2].get("d3sq_le_3"),
    }
    (ART / "bbr_gates.json").write_text(json.dumps(report, indent=2) + "\n")
    print("BBR_SANITY_OK" if report["BBR_SANITY_OK"] else "BBR_SANITY_FAIL", flush=True)
    print(f"BBR_DONE t={time.time()-T0:.1f}s", flush=True)
    signal.alarm(0)
    return 0 if report["BBR_SANITY_OK"] else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"BBR_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
