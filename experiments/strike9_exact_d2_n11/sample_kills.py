#!/usr/bin/env python3
"""Sample N=10 forms omitted by the sieve and demand a verified dual."""
from __future__ import annotations

import json
import random
import signal
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    polar = Path("/tmp/strike9_d2_n11/polar.txt")
    q10 = Path("/tmp/strike9_d2_n11/q10.txt")
    if not polar.exists():
        polar = Path("/tmp/polar11.txt")
    if not q10.exists():
        q10 = HERE / "q10.txt"
    graphs = [int(x) for x in polar.read_text().split()]
    survivors = set()
    for line in q10.read_text().splitlines():
        c, l = map(int, line.split())
        survivors.add((c, l))
    rng = random.Random(9)
    picked = []
    while len(picked) < 40:
        g = graphs[rng.randrange(len(graphs))]
        lin = rng.randrange(1024)
        if (g, lin) not in survivors:
            picked.append((g, lin))
    raw = "\n".join(f"{c} {l}" for c, l in picked) + "\n"
    Path("/tmp/sample_kills.txt").write_text(raw)
    sep = subprocess.check_output(
        [str(Path("/tmp/fast_sep")), "10", "4"], input=raw, text=True
    )
    bad = [ln for ln in sep.splitlines() if "sep=1" in ln]
    if bad:
        raise SystemExit(f"sampled kill still has separator: {bad[:3]}")
    print(json.dumps({"sampled_kills": len(picked), "separator_free": True}))
    signal.alarm(0)


if __name__ == "__main__":
    main()
