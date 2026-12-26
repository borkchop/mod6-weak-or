#!/usr/bin/env python3
"""Attack 1 hill climb / annealing proxy: minimise sampled p_rand. Hard 180s."""
from __future__ import annotations

import sys
import time

ROOT = __import__("pathlib").Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from scanlib import (  # noqa: E402
    ART,
    ENGINE,
    SEED,
    compile_engine,
    dump_json,
    eval_rank,
    origin,
    prand,
    remaining,
    run_engine,
)

T0 = time.time()
DEADLINE = T0 + 170

JOBS = [
    # n, K, start, rank_eq, climb_samples, seed_off
    (10, 1, "e123", 0, 32, 1),
    (10, 1, "schmidt1", 0, 32, 2),
    (12, 2, "e123", 0, 48, 3),
    (12, 2, "e123sparse", 0, 48, 4),
    (12, 2, "rand", 0, 48, 5),
    (12, 2, "e123", 1, 48, 6),
    (12, 3, "rand", 0, 32, 7),
    (12, 3, "bentcubic", 1, 32, 8),
    (14, 2, "e123", 0, 32, 9),
    (14, 3, "rand", 0, 24, 10),
    (14, 3, "bentcubic", 1, 24, 11),
    (16, 3, "e123", 0, 24, 12),
    (16, 3, "rand", 1, 16, 13),
    (18, 3, "e123", 0, 16, 14),
]


def parse_hill(stdout: str) -> dict:
    rec = {"trace": []}
    for line in stdout.splitlines():
        if line.startswith("HILL"):
            rec["trace"].append(line)
            if line.startswith("HILLBEST"):
                rec["best"] = {tok.split("=", 1)[0]: tok.split("=", 1)[1] for tok in line.split()[1:]}
        elif line.startswith("QBITS "):
            rec["qbits"] = line.split()[1]
    return rec


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    rows = []
    worst = None
    kill = []
    qdir = ART / "qbits"
    qdir.mkdir(exist_ok=True)

    for n, K, start, rank_eq, climb_samples, off in JOBS:
        if time.time() > DEADLINE - 8:
            rows.append({"N": n, "K": K, "start": start, "rank_eq": rank_eq, "skipped": "deadline"})
            print(f"SKIP hill N={n} K={K} {start} deadline", flush=True)
            break
        budget_ms = min(18000, max(4000, int((DEADLINE - time.time() - 6) * 1000 / max(1, len(JOBS) - len(rows)))))
        seed = SEED + off
        t0 = time.time()
        p = run_engine(
            ["hillprand", n, K, 400, seed, start, rank_eq, budget_ms, climb_samples],
            timeout=remaining(DEADLINE),
        )
        if p.returncode != 0:
            rows.append({"N": n, "K": K, "start": start, "error": p.stderr or p.stdout})
            print(f"fail hill N={n} K={K} {start} {p.stderr}", flush=True)
            continue
        rec = parse_hill(p.stdout)
        q = rec.get("qbits")
        best = rec.get("best", {})
        row = {
            "N": n,
            "K": K,
            "start": start,
            "rank_eq": rank_eq,
            "seed": seed,
            "best": best,
            "seconds": round(time.time() - t0, 3),
        }
        if q:
            (qdir / f"hill_N{n}_K{K}_{start}_r{rank_eq}.bits").write_text(q + "\n")
            ev = eval_rank(n, K, q, remaining(DEADLINE))
            row["rankE"] = ev["rankE"]
            row["M"] = ev["M"]
            row["o_gt"] = ev["o_gt"]
            row["arank"] = ev["arank"]
            exhaustive = 1 if n <= 12 else 0
            samples = 0 if exhaustive else (256 if ev["M"] <= 2600 else 64)
            if ev["o_gt"] and time.time() < DEADLINE:
                pr = prand(n, K, q, samples, seed, exhaustive, 1, remaining(DEADLINE))
                row["samples"] = pr["samples"]
                row["pivots"] = pr["pivots"]
                row["p_rand"] = pr["pivots"] / pr["samples"]
                row["exhaustive"] = exhaustive
                row["dual_alpha"] = pr.get("dual_alpha")
                row["dual_c"] = pr.get("dual_c")
                print(
                    f"hill N={n} K={K} start={start} rank_eq={rank_eq} "
                    f"p={row['p_rand']:.4f} {pr['pivots']}/{pr['samples']} "
                    f"rankE={ev['rankE']}/{ev['M']} arank={ev['arank']:.3f}",
                    flush=True,
                )
                if row["p_rand"] < 0.10 and ev["o_gt"]:
                    kill.append(row)
                if worst is None or row["p_rand"] < worst["p_rand"]:
                    worst = dict(row)
                    worst["qbits"] = q
        rows.append({k: v for k, v in row.items() if k != "dual_c"})

    locked = None
    if worst and worst.get("qbits") and time.time() < DEADLINE:
        q = worst["qbits"]
        (ART / "hill1_worst.bits").write_text(q + "\n")
        try:
            og = origin(worst["N"], q, min(worst["N"], 9), 1, remaining(DEADLINE))
            locked = {
                "N": worst["N"],
                "K": worst["K"],
                "start": worst["start"],
                "o": og.get("o"),
                "dH": og.get("dH"),
                "p_rand": worst.get("p_rand"),
                "samples": worst.get("samples"),
                "pivots": worst.get("pivots"),
                "rankE": worst.get("rankE"),
                "M": worst.get("M"),
                "arank": worst.get("arank"),
            }
            if og.get("sep"):
                (ART / "hill1_worst.sep").write_text(og["sep"] + "\n")
            if og.get("gate"):
                (ART / "hill1_worst.gate").write_text(og["gate"] + "\n")
            if worst.get("dual_c") is not None:
                dump_json(
                    ART / "hill1_worst_dual.json",
                    {"N": worst["N"], "K": worst["K"], "alpha": worst.get("dual_alpha"), "c": worst["dual_c"]},
                )
        except Exception as exc:
            locked = {"error": str(exc)}

    dump_json(
        ART / "hill1.json",
        {
            "rows": rows,
            "worst": None if worst is None else {k: v for k, v in worst.items() if k not in ("qbits", "dual_c")},
            "locked": locked,
            "kill_lt_0_10": len(kill),
            "seconds": round(time.time() - T0, 3),
        },
    )
    print(
        f"HILL1_DONE rows={len(rows)} kill={len(kill)} worst_p="
        f"{None if worst is None else worst.get('p_rand')} t={time.time()-T0:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
