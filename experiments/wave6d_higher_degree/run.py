#!/usr/bin/env python3
"""Wave 6D driver: higher-degree scaling and vanishing-ideal ranks."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave6d_engine")
SRC = ROOT / "engine.cpp"


def build() -> None:
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(SRC)]
    )


def run_engine(args: list[str], timeout: int = 170) -> str:
    proc = subprocess.run(
        [str(ENGINE), *args],
        check=True,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    return proc.stdout


def parse_tsv(text: str) -> list[dict[str, str]]:
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if not lines:
        return []
    header = lines[0].split("\t")
    rows = []
    for ln in lines[1:]:
        parts = ln.split("\t")
        rows.append(dict(zip(header, parts)))
    return rows


def kmax_for(n: int) -> int:
    return {12: 7, 14: 6, 16: 5, 18: 4, 20: 4}[n]


def instances() -> list[tuple[str, int, int, int]]:
    out: list[tuple[str, int, int, int]] = []
    for d in range(2, 6):
        for n in (12, 14, 16):
            out.append(("sym", d, n, 0))
    for n in (12, 14, 16):
        out.append(("e2", 2, n, 0))
    for d in range(2, 6):
        for n in (12, 14, 16, 18):
            out.append(("rand", d, n, 1000 * d + n))
            out.append(("lowcube", d, n, 3000 * d + n))
            out.append(("gl", d, n, 4000 * d + n))
        if d >= 4:
            out.append(("rand", d, 20, 1000 * d + 20))
            out.append(("lowcube", d, 20, 3000 * d + 20))
            out.append(("gl", d, 20, 4000 * d + 20))
    return out


def main() -> None:
    t0 = time.time()
    ART.mkdir(parents=True, exist_ok=True)
    build()

    print("== symmetric tables ==", flush=True)
    sym = run_engine(["sym"], timeout=170)
    (ART / "symmetric.tsv").write_text(sym)
    # pair ceilings are on stderr of sym; recompute quickly here via engine text
    print(sym.splitlines()[0], "rows", len(sym.splitlines()) - 1, flush=True)

    print("== origins ==", flush=True)
    origin_rows = ["family\td\tN\tseed\tdeg\to\tstatus"]
    origin_jobs = []
    for d in range(2, 6):
        for n in (12, 14, 16):
            origin_jobs.append(("sym", d, n, 0))
    origin_jobs += [("e2", 2, 10, 0), ("e2", 2, 11, 0), ("sym", 2, 10, 0), ("sym", 2, 11, 0)]
    for d in range(2, 6):
        for n in (12, 14, 16):
            origin_jobs.append(("rand", d, n, 1000 * d + n))
            origin_jobs.append(("lowcube", d, n, 3000 * d + n))
            origin_jobs.append(("gl", d, n, 4000 * d + n))
            if n <= 14:
                origin_jobs.append(("rand", d, n, 2000 * d + n))

    origins = {}
    for fam, d, n, seed in origin_jobs:
        if time.time() - t0 > 900:
            origin_rows.append(f"{fam}\t{d}\t{n}\t{seed}\t-1\t-1\tSKIP_BUDGET")
            continue
        out = run_engine(["origin", str(n), fam, str(d), str(seed)], timeout=170).strip()
        o, deg = out.split()
        origin_rows.append(f"{fam}\t{d}\t{n}\t{seed}\t{deg}\t{o}\tEXACT")
        origins[(fam, d, n, seed)] = int(o)
        print(f"origin {fam} d={d} N={n} seed={seed} o={o}", flush=True)
    (ART / "origins.tsv").write_text("\n".join(origin_rows) + "\n")

    print("== N=18 separator lower bounds ==", flush=True)
    bound_rows = ["family\td\tN\tseed\tK\tsep"]
    for d in (4, 5):
        for fam, seed in (("rand", 1000 * d + 18), ("lowcube", 3000 * d + 18), ("gl", 4000 * d + 18)):
            for K in (5, 6, 7):
                if time.time() - t0 > 1000:
                    break
                try:
                    out = run_engine(
                        ["sep", "18", fam, str(d), str(K), str(seed)], timeout=40
                    ).strip()
                    sep = out.split()[0]
                    bound_rows.append(f"{fam}\t{d}\t18\t{seed}\t{K}\t{sep}")
                    print(f"sep {fam} d={d} N=18 K={K} sep={sep}", flush=True)
                except subprocess.TimeoutExpired:
                    bound_rows.append(f"{fam}\t{d}\t18\t{seed}\t{K}\tTIMEOUT")
                    print(f"sep {fam} d={d} N=18 K={K} TIMEOUT", flush=True)
                    break
    (ART / "n18_sep_bounds.tsv").write_text("\n".join(bound_rows) + "\n")

    print("== ranks ==", flush=True)
    rank_rows = [
        "family\td\tN\tseed\tK\tM\tzeros\trankE\trankG\tdelta\tker\tsep\tker_trapped\to"
    ]
    kernel_notes = []
    for fam, d, n, seed in instances():
        if time.time() - t0 > 1050:
            print("rank budget exhausted", flush=True)
            break
        o = origins.get((fam, d, n, seed), -1)
        for K in range(1, kmax_for(n) + 1):
            out = run_engine(
                ["one", str(n), fam, str(d), str(K), str(seed)], timeout=170
            )
            lines = out.splitlines()
            meta = lines[0].split()
            # M .. rankE .. rankG .. delta .. ker .. sep .. trapped
            info = dict(zip(meta[0::2], meta[1::2]))
            rank_rows.append(
                "\t".join(
                    [
                        fam,
                        str(d),
                        str(n),
                        str(seed),
                        str(K),
                        info["M"],
                        "",
                        info["rankE"],
                        info["rankG"],
                        info["delta"],
                        info["ker"],
                        info["sep"],
                        info["trapped"],
                        str(o),
                    ]
                )
            )
            if info["trapped"] == "1":
                kernel_notes.append(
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
        print(f"ranks {fam} d={d} N={n} seed={seed}", flush=True)

    # A few N=18 K=5 ranks, where M=12616 stayed feasible.
    for d in (4, 5):
        if time.time() - t0 > 1080:
            break
        fam, n, seed, K = "rand", 18, 1000 * d + 18, 5
        out = run_engine(["one", str(n), fam, str(d), str(K), str(seed)], timeout=170)
        meta = out.splitlines()[0].split()
        info = dict(zip(meta[0::2], meta[1::2]))
        rank_rows.append(
            "\t".join(
                [
                    fam,
                    str(d),
                    str(n),
                    str(seed),
                    str(K),
                    info["M"],
                    "",
                    info["rankE"],
                    info["rankG"],
                    info["delta"],
                    info["ker"],
                    info["sep"],
                    info["trapped"],
                    "-1",
                ]
            )
        )
        print(f"ranks {fam} d={d} N=18 K=5", flush=True)

    (ART / "ranks.tsv").write_text("\n".join(rank_rows) + "\n")
    (ART / "kernels.json").write_text(json.dumps(kernel_notes, indent=2))

    elapsed = time.time() - t0
    summary = {"elapsed_sec": round(elapsed, 2), "rank_rows": len(rank_rows) - 1,
               "trapped_cases": len(kernel_notes)}
    (ART / "run_summary.json").write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
