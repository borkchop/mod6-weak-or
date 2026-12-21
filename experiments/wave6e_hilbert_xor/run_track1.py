#!/usr/bin/env python3
"""Track 1: exact Hilbert function, k_dep, origin degree, Groebner footprint."""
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

from engine_client import compile_engine, exact_o, hilbert  # noqa: E402
from families import (  # noqa: E402
    anf_degree,
    bits,
    cube_dim_of_q,
    dickson,
    e123,
    elliptic,
    gl_cubic,
    lowcube_n14,
    random_poly,
    trace_cubic,
)

DEADLINE = 175.0
T0 = time.time()
MON_CAP = 16000


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def remaining():
    return DEADLINE - (time.time() - T0)


def binom_sum(n, k):
    return sum(comb(n, i) for i in range(k + 1))


def k_cap(n, want):
    k = min(want, n)
    while k > 0 and binom_sum(n, k) > MON_CAP:
        k -= 1
    return k


def analyze(name, q, family):
    n = len(q).bit_length() - 1
    t0 = time.time()
    o, deg, sep = exact_o(q, timeout=max(5, int(remaining() - 2)))
    K = k_cap(n, max(o, 1))
    H = hilbert(q, K, MON_CAP, timeout=max(5, int(remaining() - 2)))
    k_dep = H["k_dep"]
    certified = False
    if k_dep < 0 and H["K"] >= o - 1 and H["rank"] == H["M"]:
        # Full column rank through degree o-1, and a degree-o separator
        # vanishes on Z', so the first dependence is exactly at degree o.
        k_dep = o
        certified = True
    gap = None if k_dep < 0 else o - k_dep
    rec = {
        "name": name,
        "family": family,
        "N": n,
        "deg_q": anf_degree(q),
        "zeros": q.count(0),
        "cube": cube_dim_of_q(q) if n <= 16 else None,
        "o": o,
        "sep_deg": deg,
        "K_hilbert": H["K"],
        "h": H["h"],
        "C": H["C"],
        "rank_le": H["rank_le"],
        "k_dep": k_dep,
        "k_dep_certified_from_full_rank": certified,
        "gap_o_minus_kdep": gap,
        "lead_count": H["lead_count"],
        "lead": H["lead"][:16],
        "dep_const": H["dep_const"],
        "ker_sep": H["ker_sep"],
        "qbits": bits(q),
        "separator": sep,
        "seconds": round(time.time() - t0, 3),
    }
    print(
        f"{name:22s} N={n:2d} o={o} k_dep={k_dep} gap={gap} "
        f"K={H['K']} lead={H['lead_count']} t={rec['seconds']}",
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

    qlow = lowcube_n14()
    jobs.append(("lowcube_N14", qlow, "lowcube"))
    jobs.append(("gl_cubic_N12", gl_cubic(12), "gl_cubic"))
    jobs.append(("gl_cubic_N16", gl_cubic(16), "gl_cubic"))
    for n in (12, 14, 16, 18, 20):
        jobs.append((f"e123_N{n}", e123(n), "e123"))
    for n in (12, 15, 16):
        jobs.append((f"trace7_N{n}", trace_cubic(n), "trace"))
    jobs.append(("elliptic_r6", elliptic(6), "elliptic"))
    jobs.append(("elliptic_r8", elliptic(8), "elliptic"))
    jobs.append(("dickson_r6", dickson(6), "dickson"))
    jobs.append(("dickson_r8", dickson(8), "dickson"))
    for n in (12, 14, 16):
        jobs.append((f"rand_cubic_N{n}", random_poly(n, 3, 20261221), "rand_cubic"))
        jobs.append((f"rand_quart_N{n}", random_poly(n, 4, 20261221), "rand_quart"))
    # N=18 random: origin degree only if Hilbert cap would truncate below a useful degree.
    jobs.append(("rand_cubic_N18", random_poly(18, 3, 20261221), "rand_cubic"))
    jobs.append(("rand_quart_N18", random_poly(18, 4, 20261221), "rand_quart"))

    try:
        for name, q, family in jobs:
            if remaining() < 8:
                print(f"SKIP {name} remaining={remaining():.1f}", flush=True)
                continue
            rows.append(analyze(name, q, family))
    except TimeoutError as exc:
        print(f"TRACK1_TIMEOUT {exc} remaining={remaining():.1f}", flush=True)

    out = {"rows": rows, "seconds": round(time.time() - T0, 3)}
    (ART / "track1.json").write_text(json.dumps(out, indent=2))
    print(f"TRACK1_DONE rows={len(rows)} t={out['seconds']}", flush=True)


if __name__ == "__main__":
    main()
