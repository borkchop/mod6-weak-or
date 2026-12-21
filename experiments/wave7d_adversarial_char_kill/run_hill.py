#!/usr/bin/env python3
"""Adversarial hill climb maximizing A_6B failures among degree-3 cubics. Hard 180s."""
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


def parse_hill(stdout: str) -> dict:
    rec = {"trace": []}
    for line in stdout.splitlines():
        if line.startswith("HILL"):
            rec["trace"].append(line)
            if line.startswith("HILLBEST"):
                rec["best"] = dict(tok.split("=", 1) for tok in line.split()[1:])
        elif line.startswith("QBITS "):
            rec["qbits"] = line.split()[1]
        elif line.startswith("DUAL "):
            bits = line.split()
            rec["dual"] = {"kind": bits[1], "alpha": int(bits[2]), "c": [int(x) for x in bits[3:]]}
    return rec


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    jobs = [
        (14, 3, 180, 21, "bent"),
        (14, 3, 180, 22, "lowcube"),
        (14, 4, 28, 24, "lowcube"),
        (16, 3, 40, 26, "lowcube"),
        (16, 3, 40, 25, "bent"),
    ]
    rows = []
    worst = None
    broken = []
    for n, K, steps, seed, start in jobs:
        if time.time() > DEADLINE:
            rows.append({"N": n, "K": K, "start": start, "skipped": "deadline"})
            print(f"SKIP hill N={n} K={K} {start} deadline", flush=True)
            break
        remain = max(5, int(DEADLINE - time.time()))
        t0 = time.time()
        p = subprocess.run(
            [str(ENGINE), "hill", str(n), str(K), str(steps), str(seed), start],
            text=True,
            capture_output=True,
            timeout=remain,
        )
        if p.returncode != 0:
            raise RuntimeError(p.stderr or p.stdout)
        rec = parse_hill(p.stdout)
        best = rec.get("best", {})
        row = {
            "N": n,
            "K": K,
            "steps": steps,
            "seed": seed,
            "start": start,
            "best": best,
            "seconds": round(time.time() - t0, 3),
            "qbits": rec.get("qbits"),
            "dual": rec.get("dual"),
        }
        rows.append(row)
        denom = best.get("fails", "0/0")
        fails = int(str(denom).split("/")[0])
        print(
            f"hill N={n} K={K} start={start} best={denom} o_gt={best.get('o_gt')} "
            f"a6b_piv={best.get('a6b_pivot')} w2_piv={best.get('w2_pivot')} t={row['seconds']:.1f}s",
            flush=True,
        )
        tested = int(str(denom).split("/")[1]) if "/" in str(denom) else 0
        if int(best.get("o_gt", "0")) and int(best.get("a6b_pivot", "1")) == 0 and int(best.get("w2_pivot", "1")) == 0:
            broken.append(row)
        if worst is None or fails > worst["fails"]:
            worst = {"fails": fails, "tested": tested, "N": n, "K": K, "start": start, "qbits": rec.get("qbits"),
                     "best": best}

    # Persist qbits separately; JSON keeps the summary.
    slim = []
    for row in rows:
        item = {k: v for k, v in row.items() if k not in ("qbits", "dual")}
        if row.get("dual"):
            item["dual_alpha"] = row["dual"]["alpha"]
            item["dual_kind"] = row["dual"]["kind"]
        slim.append(item)
        if row.get("qbits"):
            (ART / f"hill_N{row['N']}_K{row['K']}_{row['start']}.bits").write_text(row["qbits"] + "\n")
    out = {
        "rows": slim,
        "worst": None if worst is None else {k: v for k, v in worst.items() if k != "qbits"},
        "broken": len(broken),
        "seconds": round(time.time() - T0, 3),
    }
    (ART / "hill.json").write_text(json.dumps(out, indent=2) + "\n")
    if worst and worst.get("qbits"):
        (ART / "hill_worst.bits").write_text(worst["qbits"] + "\n")
        duals = []
        for row in rows:
            if row.get("dual") and row.get("qbits"):
                duals.append(
                    {
                        "N": row["N"],
                        "K": row["K"],
                        "start": row["start"],
                        "alpha": row["dual"]["alpha"],
                        "kind": row["dual"]["kind"],
                        "c": row["dual"]["c"],
                        "qbits": row["qbits"],
                    }
                )
        (ART / "hill_duals.json").write_text(json.dumps(duals) + "\n")
    print(f"HILL_DONE rows={len(rows)} broken={len(broken)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
