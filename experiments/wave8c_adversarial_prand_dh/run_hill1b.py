#!/usr/bin/env python3
"""Exact / denser hill climb from the Attack 1 worst rows. Hard 180s."""
from __future__ import annotations

import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from scanlib import (  # noqa: E402
    ART,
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


def parse_hill(stdout: str) -> dict:
    rec = {}
    for line in stdout.splitlines():
        if line.startswith("HILLBEST"):
            rec["best"] = {tok.split("=", 1)[0]: tok.split("=", 1)[1] for tok in line.split()[1:]}
        elif line.startswith("QBITS "):
            rec["qbits"] = line.split()[1]
    return rec


def climb(n, K, qbits, rank_eq, climb_samples, budget_ms, seed):
    p = run_engine(
        ["hillprand", n, K, 800, seed, "stdin", rank_eq, budget_ms, climb_samples],
        inp=qbits,
        timeout=remaining(DEADLINE),
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    return parse_hill(p.stdout)


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    qdir = ART / "qbits"
    jobs = [
        # Exact climbs at N=10,12 from the family-scan worst cells.
        (10, 2, qdir / "a1_e123sparse_N10_K2.bits", 0, 0, 25000),
        (10, 2, qdir / "a1_e123sparse_N10_K2.bits", 1, 0, 20000),
        (12, 3, qdir / "a1_e123sparse_N12_K3.bits", 0, 0, 25000),
        (12, 3, qdir / "a1_rand_N12_K3.bits", 1, 0, 20000),
        (16, 4, qdir / "a1_e123sparse_N16_K4.bits", 0, 64, 30000),
        (16, 4, qdir / "a1_e123sparse_N16_K4.bits", 1, 64, 25000),
    ]
    rows = []
    worst = None
    kill = []
    for i, (n, K, path, rank_eq, climb_samples, budget) in enumerate(jobs):
        if time.time() > DEADLINE - 8:
            rows.append({"N": n, "K": K, "skipped": "deadline"})
            break
        if not path.exists():
            rows.append({"N": n, "K": K, "error": f"missing {path.name}"})
            continue
        q0 = path.read_text().strip()
        budget_ms = min(budget, max(4000, int((DEADLINE - time.time() - 5) * 1000)))
        t0 = time.time()
        rec = climb(n, K, q0, rank_eq, climb_samples, budget_ms, SEED + 200 + i)
        q = rec.get("qbits", q0)
        ev = eval_rank(n, K, q, remaining(DEADLINE))
        exhaustive = 1 if n <= 12 else 0
        samples = 0 if exhaustive else 256
        pr = prand(n, K, q, samples, SEED + 300 + i, exhaustive, 1, remaining(DEADLINE))
        row = {
            "N": n,
            "K": K,
            "start_file": path.name,
            "rank_eq": rank_eq,
            "best": rec.get("best"),
            "rankE": ev["rankE"],
            "M": ev["M"],
            "o_gt": ev["o_gt"],
            "arank": ev["arank"],
            "samples": pr["samples"],
            "pivots": pr["pivots"],
            "p_rand": pr["pivots"] / pr["samples"],
            "exhaustive": exhaustive,
            "seconds": round(time.time() - t0, 3),
            "dual_alpha": pr.get("dual_alpha"),
        }
        (qdir / f"hill1b_N{n}_K{K}_r{rank_eq}.bits").write_text(q + "\n")
        if pr.get("dual_c") is not None:
            dump_json(
                ART / f"hill1b_N{n}_K{K}_r{rank_eq}_dual.json",
                {"N": n, "K": K, "alpha": pr.get("dual_alpha"), "c": pr["dual_c"]},
            )
        rows.append(row)
        print(
            f"hill1b N={n} K={K} rank_eq={rank_eq} p={row['p_rand']:.4f} "
            f"{pr['pivots']}/{pr['samples']} rankE={ev['rankE']}/{ev['M']} o_gt={ev['o_gt']}",
            flush=True,
        )
        if ev["o_gt"] and row["p_rand"] < 0.10:
            kill.append(row)
        if ev["o_gt"] and (worst is None or row["p_rand"] < worst["p_rand"]):
            worst = dict(row)
            worst["qbits"] = q
            worst["dual_c"] = pr.get("dual_c")

    locked = None
    if worst and time.time() < DEADLINE:
        q = worst["qbits"]
        (ART / "hill1b_worst.bits").write_text(q + "\n")
        og = origin(worst["N"], q, min(worst["N"], 9), 1, remaining(DEADLINE))
        locked = {
            "N": worst["N"],
            "K": worst["K"],
            "o": og.get("o"),
            "dH": og.get("dH"),
            "p_rand": worst["p_rand"],
            "samples": worst["samples"],
            "pivots": worst["pivots"],
            "rankE": worst["rankE"],
            "M": worst["M"],
            "arank": worst["arank"],
        }
        if og.get("sep"):
            (ART / "hill1b_worst.sep").write_text(og["sep"] + "\n")
        if og.get("gate"):
            (ART / "hill1b_worst.gate").write_text(og["gate"] + "\n")
        # Dual at K = o-1 if different from the scan K.
        if og.get("o", -1) > 0 and og["o"] - 1 != worst["K"] and time.time() < DEADLINE:
            K2 = og["o"] - 1
            exhaustive = 1 if worst["N"] <= 12 else 0
            samples = 0 if exhaustive else 256
            pr2 = prand(worst["N"], K2, q, samples, SEED + 9, exhaustive, 1, remaining(DEADLINE))
            locked["K_crit"] = K2
            locked["p_rand_crit"] = pr2["pivots"] / pr2["samples"]
            locked["pivots_crit"] = pr2["pivots"]
            locked["samples_crit"] = pr2["samples"]
            if pr2.get("dual_c") is not None:
                dump_json(
                    ART / "hill1b_worst_dual.json",
                    {"N": worst["N"], "K": K2, "alpha": pr2.get("dual_alpha"), "c": pr2["dual_c"]},
                )
        elif worst.get("dual_c") is not None:
            dump_json(
                ART / "hill1b_worst_dual.json",
                {"N": worst["N"], "K": worst["K"], "alpha": worst.get("dual_alpha"), "c": worst["dual_c"]},
            )

    dump_json(
        ART / "hill1b.json",
        {
            "rows": rows,
            "worst": None if worst is None else {k: v for k, v in worst.items() if k not in ("qbits", "dual_c")},
            "locked": locked,
            "kill_lt_0_10": len(kill),
            "seconds": round(time.time() - T0, 3),
        },
    )
    print(
        f"HILL1B_DONE kill={len(kill)} worst_p={None if worst is None else worst['p_rand']} t={time.time()-T0:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
