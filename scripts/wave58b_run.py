#!/usr/bin/env python3
"""Wave 58B driver: cool SA extension, CP-SAT repair, and lifting."""

from __future__ import annotations

import json
import os
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave58b"
SEEDS = DATA / "seeds"
LOGS = DATA / "logs"
NEAR = DATA / "near"
WITNESS = DATA / "witnesses"
ENGINE = ROOT / "scripts" / "wave58b_engine"

COMPARE = {8: 270, 9: 387, 10: 605, 11: 957, 12: 1211}
MAIN = {
    8: SEEDS / "main_n8_M266.txt",
    9: SEEDS / "main_n9_M387.txt",
    10: SEEDS / "main_n10_M605.txt",
    11: SEEDS / "main_n11_M957.txt",
    12: SEEDS / "main_n12_M1211.txt",
}
# Search targets: one past the stored main witness, and one past the comparison curve.
TARGETS = {
    8: [267, 271],
    9: [388],
    10: [606],
    11: [958],
    12: [1212],
}
STEPS = {8: 60000, 9: 40000, 10: 28000, 11: 18000, 12: 12000}
T0S = (0.18, 0.28, 0.38)


def run(cmd, log_path: Path | None = None, timeout: int | None = None) -> str:
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    out = (proc.stdout or "") + (proc.stderr or "")
    if log_path is not None:
        log_path.write_text(out, encoding="utf-8")
    if proc.returncode not in (0, 2):
        raise RuntimeError(f"command failed {cmd}: {out[-500:]}")
    return out


def compile_engine() -> None:
    run(
        [
            "g++",
            "-O3",
            "-march=native",
            "-fopenmp",
            "-std=c++17",
            "-o",
            str(ENGINE),
            str(ROOT / "scripts" / "wave58b_engine.cpp"),
        ]
    )


def parse_sa(text: str) -> dict:
    rec = {}
    for line in text.splitlines():
        if line.startswith("INSERT"):
            rec.setdefault("inserts", []).append(line)
        if line.startswith("SA "):
            parts = dict(p.split("=") for p in line.split()[1:])
            rec.update({k: (int(v) if v.lstrip("-").isdigit() else v) for k, v in parts.items()})
        if line.startswith("SCAN "):
            parts = dict(p.split("=") for p in line.split()[1:])
            rec.update({k: int(v) for k, v in parts.items()})
    return rec


def main() -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    NEAR.mkdir(parents=True, exist_ok=True)
    WITNESS.mkdir(parents=True, exist_ok=True)
    compile_engine()

    summary = {
        "compare": COMPARE,
        "scans": [],
        "searches": [],
        "repairs": [],
        "hits": [],
        "c_above_half": False,
    }

    # Insertion scans against standing seeds.
    for n, path in MAIN.items():
        samples = 80000 if n <= 9 else 40000
        out = run(
            [str(ENGINE), "scan", str(path), str(samples), str(1000 + n)],
            LOGS / f"scan_n{n}.txt",
        )
        rec = parse_sa(out)
        rec["n"] = n
        rec["seed"] = str(path.relative_to(ROOT))
        summary["scans"].append(rec)
        print(out.strip())

    # Cool warm-start extensions.
    for n, targets in TARGETS.items():
        seed = MAIN[n]
        steps = STEPS[n]
        for target in targets:
            for t_i, t0 in enumerate(T0S):
                near_dir = NEAR / f"n{n}_M{target}_T{t0}"
                near_dir.mkdir(parents=True, exist_ok=True)
                out_path = LOGS / f"sa_n{n}_M{target}_T{t0}.family.txt"
                t0s = time.time()
                out = run(
                    [
                        str(ENGINE),
                        "extend",
                        str(seed),
                        str(target),
                        str(steps),
                        str(58_000 + 10 * n + t_i),
                        str(t0),
                        str(out_path),
                        str(near_dir),
                    ],
                    LOGS / f"sa_n{n}_M{target}_T{t0}.txt",
                )
                rec = parse_sa(out)
                rec.update(
                    {
                        "n": n,
                        "target": target,
                        "T0": t0,
                        "seconds": round(time.time() - t0s, 3),
                        "family": str(out_path.relative_to(ROOT)),
                    }
                )
                summary["searches"].append(rec)
                print(out.strip(), f"seconds={rec['seconds']}")

                # Repair near-miss dumps and the elite family.
                candidates = [out_path]
                near_files = sorted(
                    near_dir.glob("near_*.txt"),
                    key=lambda p: int(p.name.split("_bad")[1].split("_")[0])
                    if "_bad" in p.name
                    else 99,
                )
                candidates.extend(near_files[:2])
                for cand in candidates:
                    if not cand.exists():
                        continue
                    # Skip repair unless the elite/near file is within ten bad pairs.
                    hdr_lines = cand.read_text(encoding="utf-8").strip().splitlines()
                    if len(hdr_lines) < 3:
                        continue
                    repaired = WITNESS / f"repair_n{n}_M{target}_T{t0}_{cand.stem}.txt"
                    proc = subprocess.run(
                        [
                            "python3",
                            str(ROOT / "scripts" / "wave58b_repair.py"),
                            str(cand),
                            str(repaired),
                            "--neighborhood",
                            "2",
                            "--time",
                            "6",
                        ],
                        cwd=ROOT,
                        text=True,
                        capture_output=True,
                    )
                    text = (proc.stdout or "") + (proc.stderr or "")
                    (LOGS / f"repair_{cand.stem}.txt").write_text(text, encoding="utf-8")
                    summary["repairs"].append({"src": str(cand), "out": text.strip()[-500:]})
                    if repaired.exists():
                        chk = subprocess.run(
                            [str(ENGINE), "check", str(repaired)],
                            cwd=ROOT,
                            text=True,
                            capture_output=True,
                        )
                        if chk.returncode == 0:
                            # Parse M from file header.
                            hdr = repaired.read_text().splitlines()[0].split()
                            nn, mm = int(hdr[0]), int(hdr[1])
                            if mm > COMPARE.get(nn, 10**9):
                                dest = WITNESS / f"hit_n{nn}_M{mm}.txt"
                                dest.write_text(repaired.read_text(), encoding="utf-8")
                                summary["hits"].append(
                                    {
                                        "n": nn,
                                        "M": mm,
                                        "witness": str(dest.relative_to(ROOT)),
                                    }
                                )

    # If n=8 climbed past 266 but not the curve, keep the best valid family.
    # Climb sequentially from the best repaired/valid n=8 family if any search
    # reached bad=0 at M>266.
    best_n8 = MAIN[8]
    best_m8 = 266
    for search in summary["searches"]:
        if search.get("n") == 8 and search.get("best_bad") == 0:
            fam = ROOT / search["family"]
            if fam.exists():
                mm = int(fam.read_text().splitlines()[0].split()[1])
                if mm > best_m8:
                    best_m8 = mm
                    best_n8 = fam
                    dest = WITNESS / f"n8_M{mm}.txt"
                    dest.write_text(fam.read_text(), encoding="utf-8")

    print("=== lifting ===")
    lift = subprocess.run(
        ["python3", str(ROOT / "scripts" / "wave58b_lift.py")],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )
    (LOGS / "lift.txt").write_text((lift.stdout or "") + (lift.stderr or ""), encoding="utf-8")
    print(lift.stdout)
    if lift.returncode != 0:
        raise RuntimeError(lift.stderr)

    lift_summary = json.loads((DATA / "lift_summary.json").read_text())
    for hit in lift_summary.get("hits") or []:
        summary["hits"].append(
            {
                "n": hit.get("compressed_n"),
                "M": hit.get("M"),
                "witness": hit.get("witness"),
                "source": hit.get("name"),
            }
        )
    summary["lift"] = {
        "n_candidates": lift_summary.get("n_candidates"),
        "n_matching": lift_summary.get("n_matching"),
        "max_implied_c": lift_summary.get("max_implied_c"),
        "c_above_half": lift_summary.get("c_above_half"),
        "best_by_n": lift_summary.get("best_by_n"),
    }
    summary["best_n8_M"] = best_m8
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    ver = subprocess.run(
        ["python3", str(ROOT / "scripts" / "verify_wave58b.py")],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )
    (DATA / "verify_log.txt").write_text((ver.stdout or "") + (ver.stderr or ""), encoding="utf-8")
    print(ver.stdout)
    if ver.returncode != 0:
        raise RuntimeError(ver.stderr or ver.stdout)


if __name__ == "__main__":
    main()
