#!/usr/bin/env python3
"""Attack 1 family scan: minimise p_rand(q,K) subject to o(Z(q)) > K. Hard 180s."""
from __future__ import annotations

import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILY_NAMES, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    SEED,
    compile_engine,
    dump_json,
    eval_rank,
    family,
    origin,
    prand,
    remaining,
)

T0 = time.time()
DEADLINE = T0 + 170

# Critical cells: K close to o-1, with M small enough for exact / 256-sample work.
CELLS = [
    (10, 1),
    (10, 2),
    (12, 2),
    (12, 3),
    (14, 2),
    (14, 3),
    (14, 4),
    (16, 3),
    (16, 4),
    (18, 3),
]


def samples_for(n: int, M: int) -> tuple[int, int]:
    if n <= 12:
        return 0, 1  # exhaustive
    if M <= 2600:
        return 256, 0
    if M <= 4500:
        return 64, 0
    return 32, 0


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    rows = []
    qdir = ART / "qbits"
    qdir.mkdir(exist_ok=True)
    worst = None
    kill = []

    for n, K in CELLS:
        if time.time() > DEADLINE:
            break
        for name in FAMILY_NAMES:
            if time.time() > DEADLINE:
                break
            seed = SEED + 17 * n + K + len(name)
            try:
                q = family(name, n, seed)
            except Exception as exc:
                rows.append({"family": name, "N": n, "K": K, "error": str(exc)})
                continue
            try:
                ev = eval_rank(n, K, q, remaining(DEADLINE))
            except Exception as exc:
                rows.append({"family": name, "N": n, "K": K, "error": f"eval {exc}"})
                continue
            rec = {
                "family": name,
                "N": n,
                "K": K,
                "seed": seed,
                "qhash": qhash(q),
                "M": ev["M"],
                "rankE": ev["rankE"],
                "o_gt": ev["o_gt"],
                "arank": ev["arank"],
                "zeros": ev["zeros"],
                "rankE_eq_M": int(ev["rankE"] == ev["M"]),
            }
            if not ev["o_gt"]:
                rec["skipped"] = "o<=K"
                rows.append(rec)
                print(f"skip {name} N={n} K={K} o<=K rankE={ev['rankE']}/{ev['M']}", flush=True)
                continue
            samples, exhaustive = samples_for(n, ev["M"])
            try:
                pr = prand(n, K, q, samples, seed, exhaustive, 1, remaining(DEADLINE))
            except Exception as exc:
                rec["error"] = f"prand {exc}"
                rows.append(rec)
                print(f"fail prand {name} N={n} K={K} {exc}", flush=True)
                continue
            rec.update(
                {
                    "samples": pr["samples"],
                    "pivots": pr["pivots"],
                    "full": pr["full"],
                    "p_rand": pr["pivots"] / pr["samples"],
                    "exhaustive": exhaustive,
                    "dual_alpha": pr.get("dual_alpha"),
                    "dual_c": pr.get("dual_c"),
                }
            )
            rows.append(rec)
            qpath = qdir / f"a1_{name}_N{n}_K{K}.bits"
            qpath.write_text(q + "\n")
            print(
                f"{name} N={n} K={K} p={rec['p_rand']:.4f} {pr['pivots']}/{pr['samples']} "
                f"rankE={ev['rankE']}/{ev['M']} arank={ev['arank']:.3f} o_gt=1",
                flush=True,
            )
            if rec["p_rand"] < 0.10:
                kill.append(rec)
            key = (rec["p_rand"], -n, K)
            if worst is None or key < (worst["p_rand"], -worst["N"], worst["K"]):
                worst = rec

    # Exact origin on the worst surviving row, plus a dual at K = o-1 if cheap.
    locked = None
    if worst is not None and time.time() < DEADLINE:
        q = (qdir / f"a1_{worst['family']}_N{worst['N']}_K{worst['K']}.bits").read_text().strip()
        try:
            og = origin(worst["N"], q, min(worst["N"], 9), 1, remaining(DEADLINE))
            locked = {
                "family": worst["family"],
                "N": worst["N"],
                "K": worst["K"],
                "o": og.get("o"),
                "dH": og.get("dH"),
                "p_rand": worst["p_rand"],
                "samples": worst["samples"],
                "pivots": worst["pivots"],
                "exhaustive": worst["exhaustive"],
                "rankE": worst["rankE"],
                "M": worst["M"],
                "arank": worst["arank"],
                "qhash": worst["qhash"],
                "sep": og.get("sep"),
                "gate": og.get("gate"),
                "dual_alpha": worst.get("dual_alpha"),
                "dual_c": worst.get("dual_c"),
            }
            (ART / "attack1_worst.bits").write_text(q + "\n")
            if og.get("sep"):
                (ART / "attack1_worst.sep").write_text(og["sep"] + "\n")
            if og.get("gate"):
                (ART / "attack1_worst.gate").write_text(og["gate"] + "\n")
        except Exception as exc:
            locked = {"error": str(exc), "worst": {k: worst[k] for k in worst if k != "dual_c"}}

    slim = []
    for rec in rows:
        item = {k: v for k, v in rec.items() if k != "dual_c"}
        slim.append(item)
    out = {
        "rows": slim,
        "worst": None if worst is None else {k: v for k, v in worst.items() if k != "dual_c"},
        "locked": None if locked is None else {k: v for k, v in locked.items() if k not in ("sep", "gate", "dual_c")},
        "kill_lt_0_10": len(kill),
        "seconds": round(time.time() - T0, 3),
    }
    dump_json(ART / "attack1.json", out)
    if worst and worst.get("dual_c") is not None:
        dump_json(
            ART / "attack1_worst_dual.json",
            {
                "N": worst["N"],
                "K": worst["K"],
                "alpha": worst.get("dual_alpha"),
                "c": worst.get("dual_c"),
                "qhash": worst["qhash"],
            },
        )
    print(
        f"ATTACK1_DONE rows={len(rows)} kill={len(kill)} worst_p="
        f"{None if worst is None else round(worst['p_rand'], 6)} t={time.time()-T0:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
