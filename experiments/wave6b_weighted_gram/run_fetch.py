#!/usr/bin/env python3
"""Rebuild Wave 5B/5E reference cubics and record hashes. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    anf_degree,
    bits,
    cube_dim_of_q,
    dickson,
    e123,
    elliptic,
    gl_cubic,
    hillclimb_low_cube,
    linear_flat_dim,
    qhash,
    random_poly,
)

T0 = time.time()
DEADLINE = 170.0


def check_time():
    if time.time() - T0 > DEADLINE:
        raise TimeoutError("fetch budget exhausted")


def wave5b_qbits(name: str) -> str | None:
    try:
        raw = subprocess.check_output(
            [
                "git",
                "-C",
                str(ROOT.parents[1]),
                "show",
                "origin/wave5b/door-b-dichotomy-test:experiments/wave5b_door_b_dichotomy/artifacts/scaling.json",
            ],
            text=True,
        )
    except subprocess.CalledProcessError:
        return None
    for row in json.loads(raw):
        if row["name"] == name:
            return row.get("qbits")
    return None


def wave5e_rand16() -> str:
    raw = subprocess.check_output(
        [
            "git",
            "-C",
            str(ROOT.parents[1]),
            "show",
            "origin/wave5e/union-of-slices-theorem:experiments/wave5e_union_slices/artifacts/scale_duals.json",
        ],
        text=True,
    )
    for row in json.loads(raw):
        if row["name"] == "rand_d3_N16":
            return row["qbits"]
    raise RuntimeError("Wave 5E rand_d3_N16 qbits missing")


def record(name, q, source, expect_hash_qbits=None):
    check_time()
    n = len(q).bit_length() - 1
    rec = {
        "name": name,
        "N": n,
        "source": source,
        "zeros": sum(v == 0 for v in q),
        "deg": anf_degree(q),
        "cube": cube_dim_of_q(q),
        "flat": linear_flat_dim(q, trials=40 if n <= 14 else 16),
        "qhash": qhash(q),
        "qbits": bits(q) if n <= 16 else None,
    }
    if expect_hash_qbits is not None:
        rec["matches_reference"] = bits(q) == expect_hash_qbits
        if not rec["matches_reference"]:
            raise RuntimeError(f"{name} does not match stored reference qbits")
    print(
        f"{name:22s} N={n:2d} zeros={rec['zeros']} cube={rec['cube']} flat={rec['flat']} "
        f"deg={rec['deg']} hash={rec['qhash']} match={rec.get('matches_reference')}",
        flush=True,
    )
    return rec


def main():
    ART.mkdir(parents=True, exist_ok=True)
    rows = []
    rows.append(record("lowcube_cubic_N14", hillclimb_low_cube(14, 9011, 12), "wave5b hillclimb seed 9011 steps 12", wave5b_qbits("lowcube_cubic_N14")))
    rows.append(record("gl_cubic_N12", gl_cubic(12), "wave5b GL seed 57/4007", wave5b_qbits("gl_cubic_N12")))
    rows.append(record("gl_cubic_N16", gl_cubic(16), "wave5b GL recipe extended to N=16"))
    rows.append(record("rand_cubic_N14", random_poly(14, 3, 20261221), "wave5b random seed 20261221", wave5b_qbits("rand_cubic_N14_s1")))
    q16 = wave5e_rand16()
    rows.append(record("rand_cubic_N16", [1 if c == "1" else 0 for c in q16], "wave5e stored rand_d3_N16", q16))
    rows.append(record("rand_cubic_N20", random_poly(20, 3, 20261221), "wave5b random seed extended to N=20"))
    rows.append(record("elliptic_r4", elliptic(4), "wave5b elliptic r=4", wave5b_qbits("elliptic_r4")))
    rows.append(record("elliptic_r6", elliptic(6), "wave5b elliptic r=6", wave5b_qbits("elliptic_r6")))
    rows.append(record("dickson_r4", dickson(4), "wave5b dickson r=4", wave5b_qbits("dickson_r4")))
    rows.append(record("dickson_r6", dickson(6), "dickson r=6 formula"))
    for n in (14, 16, 20, 23, 24):
        rows.append(record(f"e123_N{n}", e123(n), "symmetric e1+e2+e3"))

    low = next(r for r in rows if r["name"] == "lowcube_cubic_N14")
    if low["cube"] != 2 or low["flat"] < 5:
        raise RuntimeError(f"lowcube N=14 expected cube=2 flat>=5, got {low}")
    (ART / "instances.json").write_text(json.dumps(rows, indent=2) + "\n")
    (ART / "rand_cubic_N16.qbits").write_text(q16 + "\n")
    print(f"FETCH_DONE rows={len(rows)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"FETCH_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
