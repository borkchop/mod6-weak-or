#!/usr/bin/env python3
"""Finish the Wave 6A gates and the remaining fast rows. Hard 170s cap."""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
CERT = ART / "certs"
QDIR = ART / "qbits"
ENGINE = Path("/tmp/wave6a_engine")
sys.path.insert(0, str(ROOT))

from families import bits, e123, gl_cubic, hillclimb_low_cube, random_poly, weight_mod  # noqa: E402

T0 = time.time()
DEADLINE = 165.0


def remaining():
    return DEADLINE - (time.time() - T0)


def run_engine(args, qbits, timeout):
    return subprocess.run(
        [str(ENGINE), *map(str, args)],
        input=qbits,
        text=True,
        capture_output=True,
        timeout=max(1.0, timeout),
    )


def origin_of(n, qbits, prefix=None):
    args = ["origin", n]
    if prefix:
        args.append(str(prefix))
    p = run_engine(args, qbits, min(40.0, remaining() - 2))
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return int(p.stdout.split()[2])


def analyze(name, n, K, o, qbits, weighted=0):
    p = run_engine(["analyze", n, K, o, weighted, name], qbits, min(35.0, remaining() - 2))
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    f = p.stdout.strip().splitlines()[-1].split("\t")
    return {
        "family": f[0], "N": int(f[1]), "K": int(f[2]), "M": int(f[3]),
        "rank_E": int(f[4]), "rank_G": int(f[5]), "Delta": int(f[6]), "o": int(f[7]),
        "zeros": int(f[8]), "det_nonzero": int(f[9]), "g_certifies": int(f[10]),
        "const_in_span": int(f[11]), "weighted_rank": int(f[12]), "weighted_full": int(f[13]),
    }


def append_rows(rows):
    path = ART / "results.tsv"
    with path.open("a") as f:
        for r in rows:
            f.write(
                f"{r['family']}\t{r['N']}\t{r['K']}\t{r['M']}\t{r['rank_E']}\t{r['rank_G']}\t{r['Delta']}\t"
                f"{r['o']}\t{r['zeros']}\t{r['det_nonzero']}\t{r['g_certifies']}\t{r['const_in_span']}\t"
                f"{r['weighted_rank']}\t{r['weighted_full']}\t{r.get('source','finish')}\n"
            )
            print(
                f"{r['family']:28s} N={r['N']:2d} K={r['K']} M={r['M']:5d} rE={r['rank_E']:5d} "
                f"rG={r['rank_G']:5d} D={r['Delta']:4d} o={r['o']} det={r['det_nonzero']} gcert={r['g_certifies']}",
                flush=True,
            )


def main():
    if not ENGINE.exists():
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
            check=True,
        )
    QDIR.mkdir(parents=True, exist_ok=True)
    CERT.mkdir(parents=True, exist_ok=True)
    origins = json.loads((ART / "origins.json").read_text())
    new_rows = []

    # b = sum x_i gate on Z = {3 divides weight}.
    for n, ks in ((9, [1, 2, 3, 4]), (12, [1, 2, 3, 4, 5]), (15, [1, 2, 3, 4, 5])):
        if remaining() < 12:
            break
        name = f"bsum_N{n}"
        qbits = bits(weight_mod(n, 3))
        (QDIR / f"{name}.qbits").write_text(qbits)
        o = origin_of(n, qbits, CERT / name)
        origins[name] = o
        print(f"INSTANCE {name} o={o} bound={n//3+1}", flush=True)
        for K in ks:
            rec = analyze(name, n, K, o, qbits, 0)
            rec["source"] = "bsum"
            new_rows.append(rec)

    # Remaining high-rank N=16 instances, K<=4, using a longer origin timeout.
    extras = [
        ("rand_cubic_N16_s2", bits(random_poly(16, 3, 20261222)), [1, 2, 3, 4]),
        ("rand_cubic_N16_s3", bits(random_poly(16, 3, 20261223)), [1, 2, 3, 4]),
        ("lowcube_cubic_N16", bits(hillclimb_low_cube(16, 9011, 8)), [1, 2, 3, 4]),
        ("gl_cubic_N16", bits(gl_cubic(16)), [1, 2, 3, 4]),
    ]
    for name, qbits, ks in extras:
        if remaining() < 20:
            break
        (QDIR / f"{name}.qbits").write_text(qbits)
        try:
            o = origin_of(16, qbits, CERT / name)
        except Exception as exc:
            print(f"ORIGIN_FAIL {name} {exc}", flush=True)
            o = -1
        origins[name] = o
        print(f"INSTANCE {name} o={o}", flush=True)
        for K in ks:
            if remaining() < 8:
                break
            rec = analyze(name, 16, K, o, qbits, 0)
            rec["source"] = "finish"
            new_rows.append(rec)

    # Fill o for the already scanned random N=16 seed 1 if origin now finishes.
    if remaining() > 25 and origins.get("rand_cubic_N16_s1", -1) < 0:
        qbits = (QDIR / "rand_cubic_N16_s1.qbits").read_text()
        try:
            origins["rand_cubic_N16_s1"] = origin_of(16, qbits, CERT / "rand_cubic_N16_s1")
            print(f"ORIGIN rand_cubic_N16_s1 {origins['rand_cubic_N16_s1']}", flush=True)
        except Exception as exc:
            print(f"ORIGIN_FAIL rand_cubic_N16_s1 {exc}", flush=True)

    # Symmetric N=20 small K, and N=23/24 K<=2.
    for n, ks, known in ((20, [1, 2, 3], 5), (23, [1, 2], 5), (24, [1, 2], -1)):
        if remaining() < 12:
            break
        name = f"e123_N{n}"
        qbits = bits(e123(n))
        (QDIR / f"{name}.qbits").write_text(qbits)
        origins.setdefault(name, known)
        for K in ks:
            if remaining() < 8:
                break
            rec = analyze(name, n, K, known, qbits, 0)
            rec["source"] = "symmetric-large"
            new_rows.append(rec)

    # Adversarial N=14 K=4.
    adv = []
    best = None
    for seed in range(6):
        if remaining() < 8:
            break
        qbits = bits(random_poly(14, 3, 4242 + seed))
        rec = analyze(f"adv_rand_{seed}", 14, 4, -1, qbits, 0)
        adv.append(rec)
        if best is None or rec["Delta"] > best["Delta"]:
            best = rec
    if remaining() > 8:
        qbits = bits(hillclimb_low_cube(14, 9012, 6))
        rec = analyze("adv_lowcube_9012", 14, 4, -1, qbits, 0)
        adv.append(rec)
    (ART / "adversarial.json").write_text(json.dumps({"rows": adv, "best": best}, indent=2) + "\n")

    # Weighted Gram on a few deficient high-rank rows already in the table.
    weighted = []
    for name, n, K in (
        ("lowcube_cubic_N14", 14, 3),
        ("lowcube_cubic_N14", 14, 5),
        ("rand_cubic_N14_s1", 14, 6),
        ("gl_cubic_N12", 12, 5),
        ("trace7_N12", 12, 4),
    ):
        if remaining() < 8:
            break
        qpath = QDIR / f"{name}.qbits"
        if not qpath.exists():
            continue
        o = origins.get(name, -1)
        rec = analyze(name, n, K, o, qpath.read_text(), 1)
        weighted.append(rec)
        print(
            f"WEIGHTED {name} K={K} rankG={rec['rank_G']} weighted={rec['weighted_rank']} rankE={rec['rank_E']}",
            flush=True,
        )
    (ART / "weighted.json").write_text(json.dumps(weighted, indent=2) + "\n")

    append_rows(new_rows)
    (ART / "origins.json").write_text(json.dumps(origins, indent=2) + "\n")
    print(f"FINISH_DONE rows={len(new_rows)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
