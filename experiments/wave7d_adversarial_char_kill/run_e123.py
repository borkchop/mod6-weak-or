#!/usr/bin/env python3
"""Compressed e1+e2+e3 character-weight scan through the BBR wall. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave7d_engine")
T0 = time.time()
DEADLINE = T0 + 170


def compile_engine():
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-march=native", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def alternating(n: int) -> int:
    return sum(1 << i for i in range(n) if i % 2 == 0)


def a6b_weights(n: int) -> set[int]:
    weights = {0, 1, min(6, n), alternating(n).bit_count(), n}
    return weights


def parse_e123(stdout: str) -> dict:
    weights = []
    summary = {}
    dual = None
    for line in stdout.splitlines():
        if line.startswith("E123SYM "):
            kv = dict(tok.split("=", 1) for tok in line.split()[1:])
            weights.append({k: int(v) for k, v in kv.items()})
        elif line.startswith("E123SUM "):
            kv = dict(tok.split("=", 1) for tok in line.split()[1:])
            summary = {k: int(v) for k, v in kv.items()}
        elif line.startswith("SYMDUAL "):
            parts = line.split()
            w = int(parts[1])
            ntypes = int(parts[2])
            nums = [int(x) for x in parts[3:]]
            triples = []
            coeffs = []
            for i in range(ntypes):
                a, b, c = nums[3 * i : 3 * i + 3]
                triples.append([a, b, c])
                coeffs.append(c)
            dual = {"w": w, "types": triples, "c": coeffs}
    return {"weights": weights, "summary": summary, "dual": dual}


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    plans = [
        (20, (4, 5)),
        (23, (4, 5)),
        (24, (4, 5)),
        (27, (4, 5)),
        (28, (5, 6)),
    ]
    rows = []
    duals = []
    for n, Ks in plans:
        osym = subprocess.check_output([str(ENGINE), "osym", str(n), "10"], text=True).strip()
        o_sym = int(osym.split("o_sym=")[1])
        for K in Ks:
            if time.time() > DEADLINE:
                rows.append({"N": n, "K": K, "skipped": "deadline"})
                print(f"SKIP e123 N={n} K={K} deadline", flush=True)
                break
            t0 = time.time()
            p = subprocess.run(
                [str(ENGINE), "e123sym", str(n), str(K)],
                text=True,
                capture_output=True,
                timeout=max(5, int(DEADLINE - time.time())),
            )
            if p.returncode != 0:
                raise RuntimeError(p.stderr or p.stdout)
            parsed = parse_e123(p.stdout)
            winners = [w["w"] for w in parsed["weights"] if w["pivot"] == 1]
            a6b = a6b_weights(n)
            a6b_win = [w for w in winners if w in a6b]
            w2_win = [w for w in winners if w == 2]
            row = {
                "N": n,
                "K": K,
                "o_sym": o_sym,
                "o_gt_from_osym": int(o_sym > K),
                "winners": winners,
                "win_w": parsed["summary"].get("win_w", -1),
                "a6b_winning_weights": a6b_win,
                "weight2_wins": bool(w2_win),
                "seconds": round(time.time() - t0, 3),
            }
            rows.append(row)
            print(
                f"e123 N={n} K={K} o_sym={o_sym} win_w={row['win_w']} winners={winners} "
                f"a6b_w={a6b_win} t={row['seconds']:.1f}s",
                flush=True,
            )
            if parsed["dual"] and o_sym > K:
                duals.append({"N": n, "K": K, **parsed["dual"]})
        else:
            continue
        break

    (ART / "e123.json").write_text(json.dumps({"rows": rows, "duals": duals}, indent=2) + "\n")
    print(f"E123_DONE rows={len(rows)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
