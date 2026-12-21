#!/usr/bin/env python3
"""Replay the minimal slice-union search on one Wave 5B instance. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave5e_engine")


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else "gl_cubic_N12"
    target = {"gl_cubic_N12": 6, "lowcube_cubic_N12": 6, "rand_cubic_N12_s1": 6,
              "lowcube_cubic_N14": 7, "rand_cubic_N14_s1": 7}[name]
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )
    rows = {r["name"]: r for r in json.loads((ART / "wave5b_instances.json").read_text())}
    rec = rows[name]
    t0 = time.time()
    p = subprocess.run(
        [str(ENGINE), "slicesearch", str(rec["N"]), str(target), "4", "1"],
        input=rec["qbits"],
        text=True,
        capture_output=True,
        timeout=180,
    )
    (ART / f"slicesearch_{name}.txt").write_text(p.stdout)
    print(p.stdout.split("DUAL")[0])
    print(f"DISSECT_DONE {name} t={time.time()-t0:.1f}s rc={p.returncode}")
    return p.returncode


if __name__ == "__main__":
    sys.exit(main())
