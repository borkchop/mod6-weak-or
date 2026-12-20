#!/usr/bin/env python3
"""Rebuild and save the degree-4 dual certificate for Z(e2) at N=11."""
from __future__ import annotations

import json
import signal
from pathlib import Path

from origin_degree import check_dual, dual_certificate, zeros_e2


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    N = 11
    Z = zeros_e2(N)
    g = dual_certificate(Z, N, 4)
    if g is None:
        raise SystemExit("no dual")
    ok, msg = check_dual(g, N, 4)
    if not ok:
        raise SystemExit(msg)
    payload = {str(N): {str(k): int(v) for k, v in g.items()}}
    Path(__file__).with_name("dual_e2.json").write_text(json.dumps(payload))
    print(json.dumps({"status": "saved", "N": N, "support": len(g), "check": msg}))
    signal.alarm(0)


if __name__ == "__main__":
    main()
