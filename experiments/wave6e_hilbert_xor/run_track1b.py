#!/usr/bin/env python3
"""Track 1 continuation: Dickson and random cubics/quartics skipped by the first pass."""
from __future__ import annotations

from pathlib import Path
import json
import signal
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from run_track1 import analyze, alarm_handler, remaining  # noqa: E402
from engine_client import compile_engine  # noqa: E402
from families import dickson, random_poly  # noqa: E402

T0 = time.time()


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    compile_engine()
    path = ART / "track1.json"
    data = json.loads(path.read_text())
    have = {r["name"] for r in data["rows"]}
    jobs = [
        ("dickson_r6", dickson(6), "dickson"),
        ("dickson_r8", dickson(8), "dickson"),
        ("rand_cubic_N12", random_poly(12, 3, 20261221), "rand_cubic"),
        ("rand_quart_N12", random_poly(12, 4, 20261221), "rand_quart"),
        ("rand_cubic_N14", random_poly(14, 3, 20261221), "rand_cubic"),
        ("rand_quart_N14", random_poly(14, 4, 20261221), "rand_quart"),
        ("rand_cubic_N16", random_poly(16, 3, 20261221), "rand_cubic"),
        ("rand_quart_N16", random_poly(16, 4, 20261221), "rand_quart"),
        ("rand_cubic_N18", random_poly(18, 3, 20261221), "rand_cubic"),
        ("rand_quart_N18", random_poly(18, 4, 20261221), "rand_quart"),
    ]
    try:
        for name, q, family in jobs:
            if name in have:
                continue
            if name.endswith("N18"):
                print(f"SKIP {name} reserved for a separate N=18 pass", flush=True)
                continue
            if remaining() < 12:
                print(f"SKIP {name} remaining={remaining():.1f}", flush=True)
                continue
            data["rows"].append(analyze(name, q, family))
            path.write_text(json.dumps(data, indent=2))
    except Exception as exc:
        print(f"TRACK1B_TIMEOUT {exc}", flush=True)
        path.write_text(json.dumps(data, indent=2))
    data["seconds_b"] = round(time.time() - T0, 3)
    path.write_text(json.dumps(data, indent=2))
    print(f"TRACK1B_DONE rows={len(data['rows'])}", flush=True)


if __name__ == "__main__":
    main()
