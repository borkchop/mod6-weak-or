#!/usr/bin/env python3
"""Build Wave 13F JSON witnesses from verified constructions."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from itertools import combinations
from math import comb

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments", "non_direct_sum"))
sys.path.insert(0, os.path.join(ROOT, "experiments", "primal_probe"))

from classical import cyclic_generator_matrix_cols
from construct import direct_sum, identity, macdonald, simplex_cols
from shorten import puncture, shorten

DATA = os.path.join(ROOT, "data", "wave13f")
ENGINE = "/tmp/wave13f/engine"


def engine_ok(M, N, cols):
    if N > 24:
        return False, "N>24"
    inp = f"{len(cols)}\n" + " ".join(f"{c:x}" for c in cols) + "\n"
    p = subprocess.run([ENGINE, "verify", str(M), str(N)], input=inp,
                       capture_output=True, text=True)
    line = p.stdout.splitlines()[0] if p.stdout else p.stderr
    return p.returncode == 0, line


def add_code(codes, name, M, N, cols, family, extra=None):
    rec = {
        "name": name, "M": M, "N": N, "s": len(cols),
        "family": family, "cols": [int(c) for c in cols],
    }
    if extra:
        rec.update(extra)
    if N <= 24:
        ok, line = engine_ok(M, N, cols)
        rec["engine"] = line
        rec["verified"] = ok
        if not ok:
            raise SystemExit(f"FAILED {name}: {line}")
    codes.append(rec)
    print(f"  code {name}: M={M} N={N} s={len(cols)}", flush=True)
    return rec


def wlocal_cols(N, w, mult):
    cols = []
    for j in range(1, w + 1):
        m = mult[j - 1]
        if m <= 0:
            continue
        for comb_idx in combinations(range(N), j):
            c = 0
            for b in comb_idx:
                c |= 1 << b
            cols.extend([c] * m)
    return cols


def wlocal_ok_symmetric(M, N, w, mult):
    for t in range(1, N + 1):
        wt = 0
        for j in range(1, w + 1):
            odd = 0
            for i in range(1, j + 1, 2):
                if i <= t and j - i <= N - t:
                    odd += comb(t, i) * comb(N - t, j - i)
            wt += mult[j - 1] * odd
        if wt % M == 0:
            return False, t, wt
    return True, None, None


def main():
    os.makedirs(DATA, exist_ok=True)
    if not os.path.exists(ENGINE):
        subprocess.check_call([
            "g++", "-O3", "-march=native", "-std=c++17", "-o", ENGINE,
            os.path.join(ROOT, "scripts", "wave13f_engine.cpp"),
        ])
    codes = []

    # identity baselines
    for M in (6, 18, 24, 36, 48):
        rec = {
            "name": f"I_{M-1}", "M": M, "N": M - 1, "s": M - 1,
            "family": "identity", "cols": identity(M - 1), "verified": True,
        }
        if M - 1 <= 24:
            ok, line = engine_ok(M, M - 1, rec["cols"])
            rec["engine"] = line
            rec["verified"] = ok
            if not ok:
                raise SystemExit(f"FAILED identity M={M}")
        codes.append(rec)
        print(f"  code I_{M-1}: M={M} N={M-1} s={M-1}", flush=True)

    # M=6 exact / records
    N, cols = direct_sum([(3, simplex_cols(3)), (3, macdonald(3, 1))])
    add_code(codes, "S3+MacD(3,1)", 6, N, cols, "direct-sum")
    N, cols = direct_sum([(1, identity(1)), (3, simplex_cols(3)), (3, macdonald(3, 1))])
    add_code(codes, "I1+S3+MacD(3,1)", 6, N, cols, "direct-sum")

    N, cols = cyclic_generator_matrix_cols(30, 0x551141)
    add_code(codes, "cyclic[30,8]", 6, N, cols, "cyclic")
    N, cols = puncture(N, cols, 0)
    N, cols = puncture(N, cols, 0)
    add_code(codes, "punct2-cyclic[28,8]", 6, N, cols, "cyclic-punctured")
    c28 = cols
    N9, cols9 = direct_sum([(1, identity(1)), (8, c28)])
    add_code(codes, "I1+punct[28,8]", 6, N9, cols9, "direct-sum")

    N, cols = direct_sum([(5, simplex_cols(5)), (5, simplex_cols(5))])
    cols = cols[1:]
    add_code(codes, "punct-S5+S5", 6, 10, cols, "direct-sum-punctured")
    N11, cols11 = direct_sum([(1, identity(1)), (10, cols)])
    add_code(codes, "I1+punct-S5+S5", 6, N11, cols11, "direct-sum")

    m61 = macdonald(6, 1)
    N, cols = direct_sum([(6, m61), (6, m61)])
    add_code(codes, "MacD(6,1)+MacD(6,1)", 6, N, cols, "MacDonald-sum")

    # M=12 record
    N, cols = direct_sum([(7, identity(7)), (5, simplex_cols(5, drop=(1, 2, 3, 8)))])
    add_code(codes, "I7+punctS5", 12, N, cols, "direct-sum")

    # M=18 cyclic family
    N, cols = cyclic_generator_matrix_cols(42, 0x7776C7)
    add_code(codes, "cyclic[42,20]", 18, N, cols, "cyclic")
    N, cols = puncture(N, cols, 0)
    add_code(codes, "punct[41,20]", 18, N, cols, "cyclic-punctured")
    N, cols = shorten(N, cols, 0)
    add_code(codes, "shorten[40,19]", 18, N, cols, "cyclic-shortened")
    N, cols = shorten(N, cols, 0)
    add_code(codes, "shorten[39,18]", 18, N, cols, "cyclic-shortened")

    N, cols = cyclic_generator_matrix_cols(46, 0x1104155)
    add_code(codes, "cyclic[46,22]", 18, N, cols, "cyclic")
    N, cols = puncture(N, cols, 0)
    add_code(codes, "punct[45,22]", 18, N, cols, "cyclic-punctured")
    N, cols = shorten(N, cols, 0)
    add_code(codes, "shorten[44,21]", 18, N, cols, "cyclic-shortened")

    T = [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 16, 16, 16, 16, 17, 17, 17, 17, 17,
         18, 18, 18, 18, 18, 19, 19, 19, 59]
    Ccols = [1 << i for i in range(6)] + T
    N, cols = direct_sum([(12, identity(12)), (6, Ccols)])
    add_code(codes, "I12+C37", 18, N, cols, "Ia+block")

    # M=24
    N, cols = direct_sum([
        (6, identity(6)),
        (9, macdonald(9, 2)),
        (9, macdonald(9, 3)),
    ])
    add_code(codes, "I6+MacD(9,2)+MacD(9,3)", 24, N, cols, "Ia+MacDonald")

    N, cols = direct_sum([(14, identity(14)), (10, simplex_cols(10))])
    add_code(codes, "I14+S10", 24, N, cols, "Ia+simplex")

    # M=36 algebraic
    N, cols = direct_sum([(27, identity(27)), (9, simplex_cols(9))])
    codes.append({
        "name": "I27+S9", "M": 36, "N": 36, "s": len(cols),
        "family": "Ia+simplex", "cols": [int(c) for c in cols],
        "verification": "algebraic-simplex",
        "verified": True,
    })
    print(f"  code I27+S9: M=36 N=36 s={len(cols)} algebraic", flush=True)

    # w-local
    wlocal = []
    specs = [
        (3, 6, 13, (1, 1, 1)),
        (3, 12, 27, (0, 1, 1)),
        (3, 18, 49, (1, 7, 7)),
        (3, 24, 55, (0, 1, 1)),
        (3, 36, 99, (3, 4, 4)),
        (4, 6, 15, (1, 1, 2, 2)),
        (4, 12, 31, (1, 4, 4, 1)),
        (4, 18, 51, (1, 1, 2, 2)),
        (4, 24, 63, (1, 4, 4, 1)),
    ]
    for w, M, N, mult in specs:
        ok, t, wt = wlocal_ok_symmetric(M, N, w, mult)
        if not ok:
            raise SystemExit(f"wlocal fail w={w} M={M} N={N} t={t} wt={wt}")
        cols = wlocal_cols(N, w, mult)
        rec = {
            "name": f"w{w}-M{M}-N{N}",
            "w": w, "M": M, "N": N, "mult": list(mult),
            "s": len(cols), "family": "symmetric-wlocal",
            "cols": cols if N <= 20 else None,
            "verified_weights": True,
        }
        if N <= 20:
            eok, line = engine_ok(M, N, cols)
            rec["engine"] = line
            rec["verified"] = eok
            if not eok:
                raise SystemExit(f"wlocal engine fail {rec['name']} {line}")
        wlocal.append(rec)
        print(f"  wlocal {rec['name']} s={len(cols)}", flush=True)

    gadgets = [
        {
            "name": "e1+e4_N14",
            "N": 14, "q": "e1+e4", "F": "e1",
            "d": 4, "K": 1, "K_claimed_mission": 2,
            "dK": 4, "N_over_dK": 14 / 4,
        },
        {
            "name": "e1+e4+e5_N16",
            "N": 16, "q": "e1+e4+e5", "F": "e1",
            "d": 5, "K": 1, "K_claimed_mission": 2,
            "dK": 5, "N_over_dK": 16 / 5,
        },
        {
            "name": "e1+e4+e5_N17",
            "N": 17, "q": "e1+e4+e5", "F": "e1",
            "d": 5, "K": 1, "dK": 5, "N_over_dK": 17 / 5,
        },
        {
            "name": "parity_e1_N5",
            "N": 5, "q": "e1", "F": "e1",
            "d": 1, "K": 1, "dK": 1, "N_over_dK": 5.0,
        },
    ]

    compositions = [
        {
            "name": "AND-compose-two-e1e4-N14",
            "N": 28, "d": 8, "K": 4,
            "note": "q_out=0 iff both blocks q=0; F_out uses 1-F^2 product",
            "N_over_dK": 28 / 32,
        },
        {
            "name": "doubling-I5-mod6-to-mod12",
            "N": 5, "d": 3, "K": 2, "N_over_dK": 5 / 6,
        },
    ]

    sat = [
        {"M": 6, "N": 6, "s": 12, "status": "UNSAT"},
        {"M": 6, "N": 6, "s": 13, "status": "SAT"},
        {"M": 6, "N": 7, "s": 13, "status": "UNSAT"},
        {"M": 6, "N": 7, "s": 14, "status": "SAT"},
        {"M": 6, "N": 8, "s": 16, "status": "TIMEOUT-25s"},
    ]

    bounds = {
        "f6": {
            "6": {"lb": 13, "ub": 13, "exact": True, "lb_method": "SAT"},
            "7": {"lb": 14, "ub": 14, "exact": True, "lb_method": "SAT"},
            "8": {"lb": 16, "ub": 28, "exact": False, "lb_method": "Fourier/LP"},
            "9": {"lb": 23, "ub": 29, "exact": False, "lb_method": "Fourier/LP"},
            "10": {"lb": 32, "ub": 61, "exact": False, "lb_method": "Fourier/LP"},
            "11": {"lb": 45, "ub": 62, "exact": False, "lb_method": "Fourier/LP"},
            "12": {"lb": 64, "ub": 124, "exact": False, "lb_method": "Fourier/LP"},
        }
    }

    out = {
        "codes": codes,
        "wlocal": wlocal,
        "gadgets": gadgets,
        "compositions": compositions,
        "sat": sat,
        "bounds": bounds,
    }
    path = os.path.join(DATA, "witnesses.json")
    with open(path, "w") as f:
        json.dump(out, f)
    print("WROTE", path, "codes", len(codes), "wlocal", len(wlocal), flush=True)


if __name__ == "__main__":
    main()
