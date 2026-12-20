#!/usr/bin/env python3
"""Run the strike-6 hunt under a global wall-clock cap.

Each child script also arms alarm(180). No sleep loops.
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"
WALL = 18 * 60


def main():
    t0 = time.time()
    ART.mkdir(exist_ok=True)
    steps = [
        ["python3", "-B", str(HERE / "verify.py"), "--self-test"],
        ["python3", "-B", str(HERE / "baseline.py"), "--alarm", "180"],
        ["python3", "-B", str(HERE / "family1_driver.py"), "--alarm", "180"],
        ["python3", "-B", str(HERE / "family2_forms.py"), "--alarm", "180"],
        ["python3", "-B", str(HERE / "family3_fields.py"), "--alarm", "180"],
        ["python3", "-B", str(HERE / "family4_composition.py"), "--alarm", "180"],
    ]
    log = []
    for cmd in steps:
        elapsed = time.time() - t0
        remain = WALL - elapsed
        if remain < 8:
            log.append({"cmd": cmd, "skipped": True, "reason": "wall clock"})
            print("SKIP wall", cmd, flush=True)
            break
        print("RUN", cmd, "remain", round(remain, 1), flush=True)
        try:
            p = subprocess.run(cmd, cwd=str(HERE), timeout=min(180, remain))
            log.append({"cmd": cmd, "returncode": p.returncode,
                        "elapsed_s": round(time.time() - t0, 3)})
        except subprocess.TimeoutExpired:
            log.append({"cmd": cmd, "timeout": True,
                        "elapsed_s": round(time.time() - t0, 3)})
            print("TIMEOUT", cmd, flush=True)
    # verify every witness
    wit = HERE / "witnesses"
    vlog = []
    if wit.exists():
        for path in sorted(wit.glob("*.json")):
            if path.name.endswith(".tampered.json"):
                continue
            elapsed = time.time() - t0
            if WALL - elapsed < 5:
                vlog.append({"witness": path.name, "skipped": True})
                break
            p = subprocess.run(
                ["python3", "-B", str(HERE / "verify.py"), str(path), "--tamper-check"],
                cwd=str(HERE),
                capture_output=True,
                text=True,
                timeout=min(60, max(5, WALL - elapsed)),
            )
            vlog.append({
                "witness": path.name,
                "returncode": p.returncode,
                "stdout": p.stdout.strip(),
                "stderr": p.stderr.strip(),
            })
            print(path.name, "PASS" if p.returncode == 0 else "FAIL",
                  p.stdout.strip() or p.stderr.strip(), flush=True)
    out = {
        "wall_s": round(time.time() - t0, 3),
        "steps": log,
        "verify": vlog,
    }
    (ART / "run_all.json").write_text(json.dumps(out, indent=2) + "\n")
    print("RUN_ALL", out["wall_s"], "s", flush=True)
    if any(v.get("returncode", 0) != 0 for v in vlog):
        sys.exit(1)


if __name__ == "__main__":
    main()
