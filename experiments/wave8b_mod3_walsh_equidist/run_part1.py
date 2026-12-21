#!/usr/bin/env python3
"""Wave 8B Part 1: mod-3 Walsh moment equidistribution versus p_rand."""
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


def k_list(n: int) -> list[int]:
    # K=2 keeps M small; K=3 is the next Gram cell that still fits the cap.
    if n <= 12:
        return [2, 3]
    if n == 14:
        return [2, 3]
    return [2, 3]


def prand_samples(n: int, K: int) -> int:
    if n <= 12:
        return 0  # exhaustive
    if n == 14 and K == 2:
        return 0  # exhaustive: M=106 is cheap
    if n == 14:
        return 512
    return 192


def baseline_trials(n: int, K: int) -> int:
    M_est = { (10, 2): 56, (10, 3): 176, (12, 2): 79, (12, 3): 299,
              (14, 2): 106, (14, 3): 470, (16, 2): 137, (16, 3): 697 }
    M = M_est.get((n, K), 200)
    if M <= 140:
        return 800
    if M <= 320:
        return 240
    if M <= 500:
        return 80
    return 36


def main() -> int:
    t0 = time.time()
    deadline = t0 + DEADLINE_S
    compile_engine()
    ART.mkdir(parents=True, exist_ok=True)

    rows = []
    baselines = []
    hashes = {}

    for n in (10, 12, 14, 16):
        for K in k_list(n):
            if time.time() > deadline:
                break
            base_out = run_engine(
                ["baseline", str(n), str(K), str(baseline_trials(n, K)), "20261221"],
                None,
                remaining(deadline),
            )
            base = parse_kv(base_out.splitlines()[0])
            base.update({"N": n, "K": K})
            baselines.append(base)
            print(base["raw"], flush=True)

            for name in FAMILIES:
                if time.time() > deadline:
                    break
                q = load_family(name, n)
                hashes[f"{name}_N{n}"] = qhash(q)
                ar = parse_kv(run_engine(["arank", str(n)], q, remaining(deadline)).splitlines()[0])
                polar = parse_kv(run_engine(["polar", str(n)], q, remaining(deadline)).splitlines()[0])
                ev = parse_kv(run_engine(["eval", str(n), str(K)], q, remaining(deadline)).splitlines()[0])
                wal = parse_kv(
                    run_engine(["walsh", str(n), str(K), "64"], q, remaining(deadline)).splitlines()[0]
                )
                ns = prand_samples(n, K)
                pr = parse_kv(
                    run_engine(
                        ["prand", str(n), str(K), str(ns), "20261221"],
                        q,
                        remaining(deadline),
                    ).splitlines()[0]
                )
                row = {
                    "family": name,
                    "N": n,
                    "K": K,
                    "qhash": hashes[f"{name}_N{n}"],
                    "arank": ar["arank"],
                    "bias": ar["bias"],
                    "polar_self": polar["self"],
                    "polar_med": polar["med"],
                    "polar_avg": polar["avg"],
                    "M": ev["M"],
                    "rankE": ev["rankE"],
                    "rankE_frac": ev["rankE"] / ev["M"],
                    "rankE_full": int(ev["rankE"] == ev["M"]),
                    "o_gt": ev["o_gt"],
                    "zeros": ev["zeros"],
                    "nU": wal["nU"],
                    "tv_max": wal["tv_max"],
                    "tv_mean": wal["tv_mean"],
                    "linf_max": wal["linf_max"],
                    "linf_mean": wal["linf_mean"],
                    "worstU": wal["worstU"],
                    "worst_counts": [wal["worst"].split(",")[0] if isinstance(wal.get("worst"), str) else None],
                    "corr_max": wal["corr_max"],
                    "corr_mean": wal["corr_mean"],
                    "corr_n": wal["corr_n"],
                    "p_rand": pr["p_rand"],
                    "p_full": pr["p_full"],
                    "prand_samples": pr["samples"],
                    "prand_exhaustive": pr["exhaustive"],
                    "p_sym": base["p_sym"],
                    "p_hankel": base["p_hankel"],
                    "p_full_sym": base["p_full_sym"],
                    "p_full_hankel": base["p_full_hankel"],
                    "walsh_raw": wal["raw"],
                    "prand_raw": pr["raw"],
                }
                # worst counts are printed as worst=c0,c1,c2
                for tok in wal["raw"].split():
                    if tok.startswith("worst="):
                        row["worst_counts"] = [int(x) for x in tok.split("=", 1)[1].split(",")]
                rows.append(row)
                print(
                    f"ROW {name} N={n} K={K} arank={row['arank']} rankE={row['rankE']}/{row['M']} "
                    f"o_gt={row['o_gt']} tv_max={row['tv_max']:.4f} tv_mean={row['tv_mean']:.4f} "
                    f"corr_mean={row['corr_mean']:.4f} p_rand={row['p_rand']:.4f} "
                    f"p_hankel={row['p_hankel']:.4f} p_sym={row['p_sym']:.4f}",
                    flush=True,
                )

    elapsed = time.time() - t0
    out = {
        "elapsed_s": elapsed,
        "n_rows": len(rows),
        "hashes": hashes,
        "baselines": baselines,
        "rows": rows,
    }
    (ART / "part1.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"PART1_DONE rows={len(rows)} elapsed={elapsed:.2f}", flush=True)
    if len(rows) < 64:
        print("PART1_INCOMPLETE", flush=True)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
