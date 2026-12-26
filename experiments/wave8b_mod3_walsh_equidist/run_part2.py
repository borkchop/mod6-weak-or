#!/usr/bin/env python3
"""Wave 8B Part 2: falsify deg_alpha(f_alpha) <= K and measure rank({f_alpha})."""
from __future__ import annotations

from pathlib import Path
import json
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILIES, load_family, qhash  # noqa: E402
from scanlib import ART, compile_engine, parse_kv, remaining, run_engine  # noqa: E402

DEADLINE_S = 175

# Exact cells: all families at N=8,10,12 with K in {1,2}, plus K=3 at N=8,10
# and the Wave 7B decisive K=3 lowcube / K=2 random-cubic analogues.
EXACT_NS = (8, 10, 12)


def exact_ks(n: int) -> list[int]:
    if n <= 10:
        return [1, 2, 3]
    return [1, 2, 3]


def main() -> int:
    t0 = time.time()
    deadline = t0 + DEADLINE_S
    compile_engine()
    ART.mkdir(parents=True, exist_ok=True)

    rows = []
    dumps = []

    for n in EXACT_NS:
        for K in exact_ks(n):
            for name in FAMILIES:
                if time.time() > deadline - 8:
                    break
                q = load_family(name, n)
                ev = parse_kv(run_engine(["eval", str(n), str(K)], q, remaining(deadline)).splitlines()[0])
                dump = 4 if (n == 12 and K == 2 and name in ("dickson", "e123", "rand_cubic", "lowcube")) else 0
                out = run_engine(
                    ["failscan", str(n), str(K), "0", "1", str(dump)],
                    q,
                    remaining(deadline),
                )
                rec = parse_kv(out.splitlines()[0])
                rec.update(
                    {
                        "family": name,
                        "N": n,
                        "K": K,
                        "qhash": qhash(q),
                        "rankE": ev["rankE"],
                        "o_gt": ev["o_gt"],
                        "M_eval": ev["M"],
                    }
                )
                rows.append(rec)
                print(rec["raw"] + f" family={name} o_gt={ev['o_gt']} rankE={ev['rankE']}", flush=True)
                for line in out.splitlines()[1:]:
                    if line.startswith("FROW"):
                        dumps.append({"family": name, "N": n, "K": K, "raw": line})

    # Sampled N=14: Wave 7B unique-kernel cells and the same family list at K=2.
    for name in FAMILIES:
        for K in (2, 3):
            if time.time() > deadline - 8:
                break
            n = 14
            q = load_family(name, n)
            ev = parse_kv(run_engine(["eval", str(n), str(K)], q, remaining(deadline)).splitlines()[0])
            ns = 1024 if K == 2 else 384
            dump = 3 if name in ("rand_cubic", "lowcube") else 0
            out = run_engine(
                ["failscan", str(n), str(K), str(ns), "20261221", str(dump)],
                q,
                remaining(deadline),
            )
            rec = parse_kv(out.splitlines()[0])
            rec.update(
                {
                    "family": name,
                    "N": n,
                    "K": K,
                    "qhash": qhash(q),
                    "rankE": ev["rankE"],
                    "o_gt": ev["o_gt"],
                    "M_eval": ev["M"],
                }
            )
            rows.append(rec)
            print(rec["raw"] + f" family={name} o_gt={ev['o_gt']} rankE={ev['rankE']}", flush=True)
            for line in out.splitlines()[1:]:
                if line.startswith("FROW"):
                    dumps.append({"family": name, "N": n, "K": K, "raw": line})

    # Kill-gate summary on non-vacuous rows with o>K and a nonempty failing set.
    kills = []
    survivors = []
    for r in rows:
        if r.get("o_gt") != 1 or r.get("fail", 0) <= 0:
            continue
        item = {
            "family": r["family"],
            "N": r["N"],
            "K": r["K"],
            "fail": r["fail"],
            "dmin": r["dmin"],
            "dmin_ker1": r["dmin_ker1"],
            "deg1F": r["deg1F"],
            "rankF": r["rankF"],
            "M": r["M"],
            "vacuous": r["vacuous"],
            "exhaustive": r["exhaustive"],
            "ker1": r["ker1"],
        }
        if r["dmin"] > r["K"]:
            kills.append(item)
        else:
            survivors.append(item)

    elapsed = time.time() - t0
    verdict = "KILL: deg_alpha(f_alpha) <= K IS FALSE" if kills else "NO_KILL_ON_SCANNED_ROWS"
    out = {
        "elapsed_s": elapsed,
        "n_rows": len(rows),
        "verdict": verdict,
        "kills": kills,
        "survivors": survivors,
        "rows": rows,
        "dumps": dumps,
    }
    (ART / "part2.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"PART2_DONE rows={len(rows)} kills={len(kills)} elapsed={elapsed:.2f}", flush=True)
    print(verdict, flush=True)
    if len(rows) < 80:
        print("PART2_INCOMPLETE", flush=True)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
