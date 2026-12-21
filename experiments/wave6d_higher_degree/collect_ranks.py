#!/usr/bin/env python3
"""Collect exact rank / kernel rows for the locked Wave 6D grid."""
from __future__ import annotations

import json
import subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = "/tmp/wave6d_engine"


def origins() -> dict[tuple[str, int, int, int], int]:
    out = {}
    for ln in (ART / "origins.tsv").read_text().splitlines()[1:]:
        fam, d, n, seed, deg, o, status = ln.split("\t")
        if status == "EXACT":
            out[(fam, int(d), int(n), int(seed))] = int(o)
    return out


def jobs(omap):
    items = []
    for (fam, d, n, seed), o in omap.items():
        if n == 12:
            ks = range(1, 8)
        elif n == 14:
            ks = range(1, 7)
        elif n == 16:
            ks = range(1, 5)
        else:
            continue
        for K in ks:
            items.append((fam, d, n, seed, K, o))
    # N=16 K=5 and N=18/20 K=4 probes
    for d in range(2, 6):
        items.append(("rand", d, 16, 1000 * d + 16, 5, omap.get(("rand", d, 16, 1000 * d + 16), -1)))
        items.append(("sym", d, 16, 0, 5, omap.get(("sym", d, 16, 0), -1)))
    for d in (4, 5):
        for fam, seed in (("rand", 1000 * d + 18), ("lowcube", 3000 * d + 18), ("gl", 4000 * d + 18)):
            items.append((fam, d, 18, seed, 4, -1))
        items.append(("rand", d, 20, 1000 * d + 20, 4, -1))
    return items


def run_one(job):
    fam, d, n, seed, K, o = job
    proc = subprocess.run(
        [ENGINE, "one", str(n), fam, str(d), str(K), str(seed)],
        check=True,
        capture_output=True,
        text=True,
        timeout=90,
    )
    lines = proc.stdout.splitlines()
    meta = lines[0].split()
    info = dict(zip(meta[0::2], meta[1::2]))
    return job, info, lines


def main() -> None:
    omap = origins()
    rows = [
        "family\td\tN\tseed\tK\tM\trankE\trankG\tdelta\tker\tsep\tker_trapped\to"
    ]
    kernels = []
    todo = jobs(omap)
    with ThreadPoolExecutor(max_workers=4) as pool:
        futs = [pool.submit(run_one, job) for job in todo]
        done = 0
        for fut in as_completed(futs):
            job, info, lines = fut.result()
            fam, d, n, seed, K, o = job
            rows.append(
                "\t".join(
                    map(
                        str,
                        [
                            fam,
                            d,
                            n,
                            seed,
                            K,
                            info["M"],
                            info["rankE"],
                            info["rankG"],
                            info["delta"],
                            info["ker"],
                            info["sep"],
                            info["trapped"],
                            o,
                        ],
                    )
                )
            )
            if info["trapped"] == "1":
                kernels.append(
                    {
                        "family": fam,
                        "d": d,
                        "N": n,
                        "seed": seed,
                        "K": K,
                        "o": o,
                        "lines": lines,
                    }
                )
            done += 1
            if done % 40 == 0:
                print(f"done {done}/{len(todo)}", flush=True)
    # stable order
    body = rows[1:]
    body.sort(key=lambda ln: (ln.split("\t")[0], int(ln.split("\t")[1]), int(ln.split("\t")[2]), int(ln.split("\t")[3]), int(ln.split("\t")[4])))
    (ART / "ranks.tsv").write_text(rows[0] + "\n" + "\n".join(body) + "\n")
    (ART / "kernels.json").write_text(json.dumps(kernels, indent=2))
    print(f"rank_rows {len(body)} trapped {len(kernels)}")


if __name__ == "__main__":
    main()
