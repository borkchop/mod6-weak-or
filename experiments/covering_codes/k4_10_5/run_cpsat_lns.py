#!/usr/bin/env python3
"""Iterate conflict-driven CP-SAT LNS on a near-covering."""
from __future__ import annotations

import argparse
import subprocess
import tempfile
from pathlib import Path


def hole_count(solver: Path, code: Path) -> int:
    p = subprocess.run([str(solver), "verify", str(code)], capture_output=True, text=True)
    for ln in (p.stdout + p.stderr).splitlines():
        if ln.startswith("ball-marking uncovered:"):
            return int(ln.split(":")[1])
    raise RuntimeError(p.stdout + p.stderr)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("code")
    ap.add_argument("--export", required=True)
    ap.add_argument("--verify", required=True)
    ap.add_argument("--iters", type=int, default=40)
    ap.add_argument("--time", type=float, default=10.0)
    ap.add_argument("--cands", type=int, default=1200)
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--refill", default="")
    args = ap.parse_args()

    code = Path(args.code)
    best_path = Path(args.out)
    best_path.write_text(code.read_text())
    best = hole_count(Path(args.verify), best_path)
    print(f"start holes={best}", flush=True)
    modes = ["dist6", "unique", "holebias", "random"]
    ks = [3, 4, 5, 6, 8]
    seed = args.seed
    for it in range(1, args.iters + 1):
        k = ks[(it - 1) % len(ks)]
        mode = modes[(it - 1) % len(modes)]
        with tempfile.TemporaryDirectory(prefix="lns_") as td:
            subprocess.check_call(
                [args.export, str(best_path), str(k), mode, str(seed), td, str(args.cands)]
            )
            refill = Path(td) / "refill.txt"
            refill_py = args.refill or str(Path(__file__).with_name("cpsat_refill.py"))
            rc = subprocess.run(
                ["python3", refill_py, td, "--time", str(args.time), "--out", str(refill)]
            ).returncode
            seed += 1
            if rc != 0 or not refill.exists():
                print(f"iter {it} k={k} mode={mode} no refill", flush=True)
                continue
            holes = hole_count(Path(args.verify), refill)
            print(f"iter {it} k={k} mode={mode} holes={holes} best={best}", flush=True)
            if holes < best or (holes == best and holes <= 7 and it % 5 == 0):
                # Accept improvements; occasionally accept a same-hole plateau shift.
                if holes <= best:
                    best = holes
                    best_path.write_text(refill.read_text())
                    print(f"BEST holes={best}", flush=True)
                    if best == 0:
                        return 0
    print(f"CPSAT LNS DONE best={best}", flush=True)
    return 0 if best == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
