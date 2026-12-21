#!/usr/bin/env python3
"""Stress-test A_6B and weight-2 characters on Wave 6C hard instances. Hard 180s."""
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


def family(name: str, n: int, r: int = 1) -> str:
    return subprocess.check_output([str(ENGINE), "family", name, str(n), str(r)], text=True).strip()


def parse_scan(stdout: str) -> dict:
    lines = stdout.splitlines()
    rec = {}
    dual = None
    for line in lines:
        if line.startswith("SCAN "):
            parts = line.split()
            kv = {}
            for tok in parts[1:]:
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    kv[k] = v
            rec = kv
        elif line.startswith("DUAL "):
            bits = line.split()
            dual = {"kind": bits[1], "alpha": int(bits[2]), "c": [int(x) for x in bits[3:]]}
    rec["dual"] = dual
    return rec


def scan(n: int, K: int, q: str, mode: str) -> dict:
    remain = max(8, int(DEADLINE - time.time()))
    p = subprocess.run(
        [str(ENGINE), "scan", str(n), str(K), mode, "0"],
        input=q + "\n",
        text=True,
        capture_output=True,
        timeout=remain,
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    return parse_scan(p.stdout)


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    jobs = []
    for n, Ks in ((14, (3, 4, 5)), (16, (3, 4, 5)), (18, (3, 4, 5))):
        for K in Ks:
            jobs.append(("bent_plus_cubic", n, K, 1))
            jobs.append(("e2", n, K, 1))
    for K in (3, 4, 5, 6):
        jobs.append(("dickson", 14, K, 1))
    for n in (14, 16):
        for K in (3, 4, 5):
            jobs.append(("lowrank", n, K, 1))
            jobs.append(("lowrank", n, K, 2))
    for n in (16, 18):
        for K in (3, 4, 5):
            jobs.append(("block_bbr", n, K, 1))
    for K in (3, 4, 5):
        jobs.append(("lowcube", 16, K, 1))

    rows = []
    duals = []
    worst = None
    broken = []
    for name, n, K, r in jobs:
        if time.time() > DEADLINE:
            rows.append({"name": name, "N": n, "K": K, "r": r, "skipped": "deadline"})
            print(f"SKIP {name} N={n} K={K} deadline", flush=True)
            break
        q = family(name, n, r)
        # Full A_6B fail counts when cheap; early certificate otherwise.
        M_est = 1
        c = 1
        for k in range(1, K + 1):
            c = c * (n - k + 1) // k
            M_est += c
        mode = "a6b" if M_est <= 2600 else "early"
        t0 = time.time()
        rec = scan(n, K, q, mode)
        row = {
            "name": name if name != "lowrank" else f"lowrank_r{r}",
            "family": name,
            "N": n,
            "K": K,
            "r": r,
            "mode": mode,
            "scan": rec,
            "seconds": round(time.time() - t0, 3),
        }
        rows.append(row)
        tag = row["name"]
        print(
            f"{tag:18s} N={n} K={K} o_gt={rec.get('o_gt')} a6b_fail={rec.get('a6b_failed')}/"
            f"{rec.get('a6b_tested')} a6b_piv={rec.get('a6b_pivot')} tag={rec.get('a6b_tag')} "
            f"w2_piv={rec.get('w2_pivot')} any={rec.get('any')} t={row['seconds']:.1f}s",
            flush=True,
        )
        if rec.get("dual"):
            duals.append(
                {
                    "name": tag,
                    "N": n,
                    "K": K,
                    "r": r,
                    "family": name,
                    "alpha": rec["dual"]["alpha"],
                    "kind": rec["dual"]["kind"],
                    "c": rec["dual"]["c"],
                    "qbits": q,
                }
            )
        o_gt = int(rec.get("o_gt", "0"))
        any_piv = int(rec.get("any", "0"))
        if o_gt and not any_piv:
            broken.append(row)
        fails = int(rec.get("a6b_failed", "0") or 0)
        tested = int(rec.get("a6b_tested", "0") or 0)
        if o_gt and tested:
            score = (fails, n, K)
            if worst is None or score > worst["score"]:
                worst = {"score": score, "row": row, "qbits": q}

    out = {
        "rows": rows,
        "duals": [{k: v for k, v in d.items() if k != "c"} | {"c_len": len(d["c"])} for d in duals],
        "broken": broken,
        "worst": None if worst is None else {"name": worst["row"]["name"], "N": worst["row"]["N"],
                                            "K": worst["row"]["K"], "fails": worst["score"][0],
                                            "tested": worst["row"]["scan"].get("a6b_tested")},
        "seconds": round(time.time() - T0, 3),
    }
    (ART / "stress.json").write_text(json.dumps(out, indent=2) + "\n")
    (ART / "stress_duals.json").write_text(json.dumps(duals) + "\n")
    print(
        f"STRESS_DONE rows={len(rows)} duals={len(duals)} broken={len(broken)} "
        f"t={time.time()-T0:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
