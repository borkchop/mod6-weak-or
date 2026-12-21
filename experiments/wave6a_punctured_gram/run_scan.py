#!/usr/bin/env python3
"""Wave 6A exact punctured-Gram sweep on the fast instances. Hard 170s cap."""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
CERT = ART / "certs"
ENGINE = Path("/tmp/wave6a_engine")
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    bits,
    dickson,
    e123,
    elliptic,
    gl_cubic,
    hillclimb_low_cube,
    load_ref,
    pad_zero,
    random_poly,
    restrict_coords,
    symmetric_separator_coeffs,
    symmetric_separator_e123,
    trace_cubic,
    weight_mod,
)

DEADLINE = 168.0
T0 = time.time()


def remaining() -> float:
    return DEADLINE - (time.time() - T0)


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def run_engine(args, qbits: str, timeout: float) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(ENGINE), *map(str, args)],
        input=qbits,
        text=True,
        capture_output=True,
        timeout=max(1.0, timeout),
    )


def origin_of(n: int, qbits: str, prefix: Path | None) -> tuple[int, str]:
    args = ["origin", n]
    if prefix is not None:
        args.append(str(prefix))
    p = run_engine(args, qbits, min(25.0, remaining() - 2))
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    parts = p.stdout.split()
    return int(parts[2]), p.stdout.strip()


def analyze(name: str, n: int, K: int, o: int, qbits: str, weighted: int = 0) -> dict:
    p = run_engine(["analyze", n, K, o, weighted, name], qbits, min(40.0, remaining() - 2))
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    line = p.stdout.strip().splitlines()[-1]
    f = line.split("\t")
    return {
        "family": f[0],
        "N": int(f[1]),
        "K": int(f[2]),
        "M": int(f[3]),
        "rank_E": int(f[4]),
        "rank_G": int(f[5]),
        "Delta": int(f[6]),
        "o": int(f[7]),
        "zeros": int(f[8]),
        "det_nonzero": int(f[9]),
        "g_certifies": int(f[10]),
        "const_in_span": int(f[11]),
        "weighted_rank": int(f[12]),
        "weighted_full": int(f[13]),
    }


def emit_cert(n: int, K: int, qbits: str, prefix: Path) -> str:
    p = run_engine(["cert", n, K, str(prefix)], qbits, min(30.0, remaining() - 2))
    return (p.stdout or "").strip()


def M_of(n: int, K: int) -> int:
    return sum(comb(n, j) for j in range(K + 1))


def build_instances() -> list[dict]:
    inst = []

    def add(name, family, n, q, ks, exact_o=True, source="generated"):
        inst.append(
            {
                "name": name,
                "family": family,
                "N": n,
                "qbits": bits(q) if not isinstance(q, str) else q,
                "Ks": ks,
                "exact_o": exact_o,
                "source": source,
            }
        )

    # Symmetric BBR cubic. Exact o from Wave 5B/5E on N<=20; larger N use separators.
    for n, ks, known in (
        (14, list(range(1, 8)), 3),
        (16, list(range(1, 7)), 4),
    ):
        add(f"e123_N{n}", "e123", n, load_ref(f"e123_N{n}"), ks, True, "wave5b")
        inst[-1]["known_o"] = known
    add("e123_N12", "e123", 12, load_ref("e123_N12"), list(range(1, 7)), True, "wave5b")
    inst[-1]["known_o"] = 3

    # Algebraic / low analytic rank.
    add("elliptic_r6", "elliptic", 12, load_ref("elliptic_r6"), list(range(1, 7)), True, "wave5b")
    add("dickson_r6", "dickson", 12, dickson(6), list(range(1, 7)), True, "wave5b-formula")
    add("trace7_N12", "trace", 12, trace_cubic(12, 7), list(range(1, 7)), True, "trace")
    add("trace7_N15", "trace", 15, trace_cubic(15, 7), list(range(1, 6)), True, "trace")
    add("trace7_N16", "trace", 16, trace_cubic(16, 7), [1, 2, 3, 4], True, "trace")
    add("elliptic_r8_pad15", "elliptic", 15, pad_zero(elliptic(7), 15), list(range(1, 6)), True, "padded")
    add("dickson_r8_pad15", "dickson", 15, pad_zero(dickson(7), 15), list(range(1, 6)), True, "padded")

    # Wave 5B high-rank cubics.
    add("lowcube_cubic_N12", "lowcube", 12, load_ref("lowcube_cubic_N12"), list(range(1, 7)), True, "wave5b")
    add("lowcube_cubic_N14", "lowcube", 14, load_ref("lowcube_cubic_N14"), list(range(1, 7)), True, "wave5b")
    add("gl_cubic_N12", "gltwist", 12, load_ref("gl_cubic_N12"), list(range(1, 7)), True, "wave5b")
    add("rand_cubic_N12_s1", "random", 12, load_ref("rand_cubic_N12_s1"), list(range(1, 7)), True, "wave5b")
    add("rand_cubic_N14_s1", "random", 14, load_ref("rand_cubic_N14_s1"), list(range(1, 7)), True, "wave5b")

    for s in (1, 2, 3):
        add(f"rand_cubic_N14_s{s}", "random", 14, random_poly(14, 3, 20261220 + s), list(range(1, 7)), True, "seed")
        add(f"rand_cubic_N16_s{s}", "random", 16, random_poly(16, 3, 20261220 + s), [1, 2, 3, 4, 5], True, "seed")

    add("lowcube_cubic_N16", "lowcube", 16, hillclimb_low_cube(16, 9011, 10), [1, 2, 3, 4, 5], True, "hillclimb")
    add("gl_cubic_N16", "gltwist", 16, gl_cubic(16), [1, 2, 3, 4, 5], True, "gl")

    # Larger N, small K only.
    add("e123_N20", "e123", 20, e123(20), [1, 2, 3, 4], False, "generated")
    inst[-1]["known_o"] = 5  # Wave 5E exact_o
    add("rand_cubic_N20_s1", "random", 20, random_poly(20, 3, 20261221), [1, 2, 3], False, "seed")
    add("trace7_N16_restrict_from_placeholder", "trace", 16, trace_cubic(16, 7), [], False, "skip")

    # N=24 via 16-variable restriction of a random cubic.
    add("rand_cubic_N24_r16", "random", 16, restrict_coords(bits(random_poly(24, 3, 20261221)), 16), [1, 2, 3, 4], True, "restrict16")
    add("lowcube_N24_r16", "lowcube", 16, restrict_coords(bits(hillclimb_low_cube(16, 9011, 8)), 16), [1, 2, 3, 4], True, "restrict16")

    # b-sum gate zero set: weight divisible by 3, encoded as a synthetic q.
    for n in (9, 12, 15):
        add(f"bsum_N{n}", "bsum", n, weight_mod(n, 3), list(range(1, min(6, n // 3 + 2))), True, "bsum")

    return [x for x in inst if x["Ks"]]


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    CERT.mkdir(parents=True, exist_ok=True)
    compile_engine()
    rows = []
    origins = {}
    instances = build_instances()
    (ART / "instances.json").write_text(
        json.dumps([{k: v for k, v in inst.items() if k != "qbits"} | {"qlen": len(inst["qbits"])} for inst in instances], indent=2)
        + "\n"
    )
    qdir = ART / "qbits"
    qdir.mkdir(exist_ok=True)

    for inst in instances:
        if remaining() < 12:
            print(f"SCAN_TIMEOUT remaining={remaining():.1f}", flush=True)
            break
        name, n, qbits = inst["name"], inst["N"], inst["qbits"]
        (qdir / f"{name}.qbits").write_text(qbits)
        o = inst.get("known_o", -1)
        if inst["exact_o"] and n <= 16 and remaining() > 8:
            try:
                o, _ = origin_of(n, qbits, CERT / name)
                origins[name] = o
            except Exception as exc:
                print(f"ORIGIN_FAIL {name} {exc}", flush=True)
                o = inst.get("known_o", -1)
        elif "known_o" in inst:
            origins[name] = inst["known_o"]
            o = inst["known_o"]
        print(f"INSTANCE {name} N={n} o={o} t={time.time()-T0:.1f}s", flush=True)

        # Certificates at the origin threshold, when cheap.
        if o > 0 and n <= 14 and remaining() > 10:
            emit_cert(n, o, qbits, CERT / f"{name}_K{o}")
            if o >= 1:
                emit_cert(n, o - 1, qbits, CERT / f"{name}_K{o-1}")

        for K in inst["Ks"]:
            if remaining() < 6:
                break
            if M_of(n, K) > 7000:
                continue
            try:
                rec = analyze(name, n, K, o if o >= 0 else -1, qbits, weighted=0)
            except Exception as exc:
                print(f"ANALYZE_FAIL {name} K={K} {exc}", flush=True)
                continue
            rec["analytic"] = inst["family"]
            rec["source"] = inst["source"]
            rows.append(rec)
            print(
                f"{name:28s} N={n:2d} K={K} M={rec['M']:5d} rE={rec['rank_E']:5d} "
                f"rG={rec['rank_G']:5d} D={rec['Delta']:4d} o={rec['o']} det={rec['det_nonzero']}",
                flush=True,
            )

    # Weighted Gram diagnostic on a few deficient high-rank rows.
    weighted_rows = []
    for rec in rows:
        if remaining() < 8:
            break
        if rec["Delta"] > 0 and rec["family"].startswith(("lowcube", "gl_", "rand_", "trace")) and rec["M"] <= 1600:
            qbits = (qdir / f"{rec['family']}.qbits").read_text()
            try:
                w = analyze(rec["family"], rec["N"], rec["K"], rec["o"], qbits, weighted=1)
                weighted_rows.append(w)
            except Exception as exc:
                print(f"WEIGHT_FAIL {rec['family']} {exc}", flush=True)

    # Adversarial: maximize Delta on N=14 cubics at K=4.
    adv = []
    if remaining() > 15:
        best = None
        for seed in range(8):
            if remaining() < 8:
                break
            q = bits(random_poly(14, 3, 4242 + seed))
            rec = analyze(f"adv_rand_{seed}", 14, 4, -1, q, 0)
            adv.append(rec)
            if best is None or rec["Delta"] > best["Delta"] or (rec["Delta"] == best["Delta"] and rec["rank_E"] < best["rank_E"]):
                best = rec
        # One coefficient-flip neighbour of the Wave 5B low-cube cubic.
        qh = bits(hillclimb_low_cube(14, 9012, 6))
        rec = analyze("adv_lowcube_9012", 14, 4, -1, qh, 0)
        adv.append(rec)
        (ART / "adversarial.json").write_text(json.dumps({"rows": adv, "best": best}, indent=2) + "\n")

    # Symmetric large-N Gram via the same engine, K with M<=2500.
    for n, ks, o in ((20, [1, 2, 3], 5), (23, [1, 2, 3], 5), (24, [1, 2, 3], -1)):
        if remaining() < 10:
            break
        qbits = bits(e123(n))
        (qdir / f"e123_N{n}.qbits").write_text(qbits)
        for K in ks:
            if remaining() < 6:
                break
            try:
                rec = analyze(f"e123_N{n}", n, K, o, qbits, 0)
                rec["analytic"] = "e123"
                rec["source"] = "symmetric-large"
                rows.append(rec)
                print(
                    f"{'e123_N'+str(n):28s} N={n:2d} K={K} M={rec['M']:5d} rE={rec['rank_E']:5d} "
                    f"rG={rec['rank_G']:5d} D={rec['Delta']:4d} o={rec['o']} det={rec['det_nonzero']}",
                    flush=True,
                )
            except Exception as exc:
                print(f"LARGE_FAIL e123 N={n} K={K} {exc}", flush=True)

    # BBR separators, stored for the verifier.
    bbr = {}
    for n, expect_max in ((23, 5), (27, 6), (28, 7)):
        D, coeff = symmetric_separator_coeffs(n, expect_max)
        bbr[str(n)] = {"degree": D, "expect_max": expect_max, "coeff": coeff}
        if n == 23:
            _, vals = symmetric_separator_e123(n, expect_max)
            (CERT / f"e123_N{n}_bbr.sep").write_text(
                f"SEP {n} {len(vals)}\n" + "".join(str(v) for v in vals) + "\n"
            )
        else:
            (CERT / f"e123_N{n}_bbr.meta").write_text(json.dumps({"N": n, "degree": D, "coeff": coeff}) + "\n")
    # Also record that degree 6 fails at N=28 by symmetric search.
    D6, _ = symmetric_separator_coeffs(28, 6)
    bbr["28_no_deg6_symmetric"] = D6 is None
    (ART / "bbr_gates.json").write_text(json.dumps(bbr, indent=2) + "\n")

    header = "family\tN\tK\tM\trank_E\trank_G\tDelta\to\tzeros\tdet_nonzero\tg_certifies\tconst_in_span\tweighted_rank\tweighted_full\tsource\n"
    with (ART / "results.tsv").open("w") as f:
        f.write(header)
        for r in rows:
            f.write(
                f"{r['family']}\t{r['N']}\t{r['K']}\t{r['M']}\t{r['rank_E']}\t{r['rank_G']}\t{r['Delta']}\t"
                f"{r['o']}\t{r['zeros']}\t{r['det_nonzero']}\t{r['g_certifies']}\t{r['const_in_span']}\t"
                f"{r['weighted_rank']}\t{r['weighted_full']}\t{r.get('source','')}\n"
            )
    (ART / "origins.json").write_text(json.dumps(origins, indent=2) + "\n")
    (ART / "weighted.json").write_text(json.dumps(weighted_rows, indent=2) + "\n")
    print(f"SCAN_DONE rows={len(rows)} origins={len(origins)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
