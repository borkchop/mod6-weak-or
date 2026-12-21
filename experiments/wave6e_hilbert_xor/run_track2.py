#!/usr/bin/env python3
"""Track 2: XOR direct-sum amplification of origin degree."""
from __future__ import annotations

from pathlib import Path
import json
import signal
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine, exact_o, ranks  # noqa: E402
from families import (  # noqa: E402
    anf_degree,
    bits,
    e123,
    e2_only,
    e3_only,
    parity,
    product_zero_table,
    random_poly,
    xor_tables,
)

DEADLINE = 175.0
T0 = time.time()


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def remaining():
    return DEADLINE - (time.time() - T0)


def origin_only(q, timeout):
    o, deg, sep = exact_o(q, timeout=timeout)
    return o, deg, sep


def analyze_pair(name, q1, q2, degree):
    n1 = len(q1).bit_length() - 1
    n2 = len(q2).bit_length() - 1
    q = xor_tables(q1, q2)
    prod = product_zero_table(q1, q2)
    t0 = time.time()
    budget = max(5, int(remaining() - 2))
    o1, _, _ = origin_only(q1, budget)
    o2, _, _ = origin_only(q2, budget)
    ox, degx, sepx = origin_only(q, budget)
    op, _, _ = origin_only(prod, budget)
    K = min(4, max(1, ox - 1))
    rk = None
    if n1 + n2 <= 16 and remaining() > 8:
        try:
            rk = ranks(q, K, timeout=max(5, int(remaining() - 2)))
        except Exception as exc:
            rk = {"error": str(exc)}
    rec = {
        "name": name,
        "d": degree,
        "N1": n1,
        "N2": n2,
        "N": n1 + n2,
        "deg_xor": anf_degree(q),
        "o1": o1,
        "o2": o2,
        "o_xor": ox,
        "o_product": op,
        "sep_deg": degx,
        "sum_o": o1 + o2,
        "min_o": min(o1, o2),
        "xor_minus_max": ox - max(o1, o2),
        "xor_minus_sum": ox - (o1 + o2),
        "product_le_xor": op <= ox,
        "ranks": rk,
        "qbits": bits(q),
        "separator": sepx,
        "seconds": round(time.time() - t0, 3),
    }
    print(
        f"{name:28s} N={n1}+{n2} o=({o1},{o2}) xor={ox} prod={op} "
        f"sum={o1+o2} t={rec['seconds']}",
        flush=True,
    )
    return rec


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    rows = []
    jobs = []

    # d=2
    for n1, n2 in ((4, 4), (5, 5), (6, 6), (4, 8), (7, 7), (8, 8), (6, 10)):
        jobs.append((f"e2_{n1}_xor_e2_{n2}", e2_only(n1), e2_only(n2), 2))
    for n1, n2 in ((4, 4), (6, 6), (8, 8)):
        jobs.append((f"parity_{n1}_xor_parity_{n2}", parity(n1), parity(n2), 1))
    for n1, n2, s in ((4, 4, 1), (6, 6, 2), (7, 7, 3), (8, 8, 4)):
        jobs.append(
            (
                f"randq_{n1}_xor_randq_{n2}",
                random_poly(n1, 2, 3000 + s),
                random_poly(n2, 2, 4000 + s),
                2,
            )
        )

    # d=3
    for n1, n2 in ((5, 5), (6, 6), (7, 7), (8, 8), (6, 8)):
        jobs.append((f"e3_{n1}_xor_e3_{n2}", e3_only(n1), e3_only(n2), 3))
        jobs.append((f"e123_{n1}_xor_e123_{n2}", e123(n1), e123(n2), 3))
    for n1, n2, s in ((5, 5, 1), (6, 6, 2), (7, 7, 3)):
        jobs.append(
            (
                f"randc_{n1}_xor_randc_{n2}",
                random_poly(n1, 3, 5000 + s),
                random_poly(n2, 3, 6000 + s),
                3,
            )
        )

    try:
        for name, q1, q2, degree in jobs:
            if remaining() < 10:
                print(f"SKIP {name} remaining={remaining():.1f}", flush=True)
                continue
            rows.append(analyze_pair(name, q1, q2, degree))
    except TimeoutError as exc:
        print(f"TRACK2_TIMEOUT {exc} remaining={remaining():.1f}", flush=True)

    out = {"rows": rows, "seconds": round(time.time() - T0, 3)}
    (ART / "track2.json").write_text(json.dumps(out, indent=2))
    print(f"TRACK2_DONE rows={len(rows)} t={out['seconds']}", flush=True)


if __name__ == "__main__":
    main()
