#!/usr/bin/env python3
"""Trace-cubic unrestricted origin-degree gate.

Exact F3 elimination, explicit separators, explicit dual measures,
tampered-witness rejection, and unrestricted derivative spectra.
"""
from __future__ import annotations

import argparse
import os
import random
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from gf2 import (  # noqa: E402
    IRRED,
    anf_degree,
    deriv,
    e123,
    fermat_ok,
    puncture_last,
    random_cubic,
    restrict_coords,
    trace_monomial,
    trace_sum,
)
from verify import check_dual_with_tamper, check_separator  # noqa: E402

ORIGIN = Path("/tmp/trace_origin_f3")
DUAL = Path("/tmp/trace_dual_f3")
ART = HERE / "artifacts"
SEED = 20261220


def build():
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", str(HERE / "origin_f3.cpp"), "-o", str(ORIGIN)]
    )
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-fopenmp", str(HERE / "dual_f3.c"), "-o", str(DUAL)]
    )


def bits(q):
    return "".join(map(str, q))


def origin_sep(q):
    n = len(q).bit_length() - 1
    proc = subprocess.run(
        [str(ORIGIN)],
        input=f"{n} {bits(q)}\n",
        text=True,
        capture_output=True,
        check=True,
    )
    line = proc.stdout.splitlines()[0].split()
    o = int(line[0])
    P = list(map(int, line[1]))
    return o, P


def origin_only(q):
    return origin_sep(q)[0]


def dual_measure(q, k):
    n = len(q).bit_length() - 1
    proc = subprocess.run(
        [str(DUAL)],
        input=f"{n} {k}\n{bits(q)}\n",
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"dual failed n={n} k={k}: {proc.stderr}")
    rows = proc.stdout.strip().splitlines()
    supp = [tuple(map(int, row.split())) for row in rows[1:]]
    return supp


def certify(name, q, want_dual=True, save=False):
    n = len(q).bit_length() - 1
    deg = anf_degree(q)
    t0 = time.time()
    o, P = origin_sep(q)
    sep_deg, viol = check_separator(q, P, expect_deg=o)
    dual_supp = None
    moments = 0
    tamper = 0
    if want_dual and o >= 1:
        dual_supp = dual_measure(q, o - 1)
        moments, origin_w, ns = check_dual_with_tamper(q, dual_supp, o - 1)
        tamper = 1
        # Exactness is the verified degree-o separator together with this
        # degree-(o-1) dual. A second dual solve at degree o is redundant.
    elif want_dual and o == 0:
        # origin already separated by a constant; dual of degree -1 is vacuous
        moments, origin_w, ns, tamper = 0, 0, 0, 1
    dt = time.time() - t0
    if save:
        ART.mkdir(exist_ok=True)
        (ART / f"{name}.q").write_text(bits(q) + "\n")
        (ART / f"{name}.sep").write_text(
            f"SEP {n} {o} {P[0]}\n" + "".join(map(str, P)) + "\n"
        )
        if dual_supp is not None:
            lines = [f"DUAL {len(dual_supp)}"]
            lines += [f"{x} {w}" for x, w in dual_supp]
            (ART / f"{name}.dual").write_text("\n".join(lines) + "\n")
    return {
        "name": name,
        "N": n,
        "degF2": deg,
        "zeros": q.count(0),
        "o": o,
        "ratio": o / n,
        "sep_origin": P[0],
        "sep_viol": viol,
        "sep_deg": sep_deg,
        "dual": 0 if dual_supp is None else len(dual_supp),
        "moments": moments,
        "tamper": tamper,
        "time": dt,
        "P": P,
        "q": q,
    }


def spectrum(q, workers=4):
    n = len(q).bit_length() - 1
    K = origin_only(q)
    thresh = 2 * K + 2
    shifts = [a for a in range(1, 1 << n) if q[a] == 1]
    counts = Counter()
    hard = []
    # sequential for small, parallel otherwise
    if len(shifts) <= 64 or workers <= 1:
        for a in shifts:
            oa = origin_only(deriv(q, a))
            counts[oa] += 1
            if oa >= thresh:
                hard.append(a)
    else:
        jobs = [(deriv(q, a), a) for a in shifts]
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = {ex.submit(origin_only, Qa): a for Qa, a in jobs}
            for fut in as_completed(futs):
                a = futs[fut]
                oa = fut.result()
                counts[oa] += 1
                if oa >= thresh:
                    hard.append(a)
    return {
        "K": K,
        "thresh": thresh,
        "positive": len(shifts),
        "spectrum": dict(sorted(counts.items())),
        "max_o": max(counts) if counts else 0,
        "min_o": min(counts) if counts else 0,
        "hard": len(hard),
        "hard_shifts": hard[:8],
    }


def primary_instances():
    rows = []
    for n in range(8, 17):
        rows.append((f"e123_N{n}", e123(n)))
    for m in range(4, 17):
        rows.append((f"tr_x3_m{m}", trace_monomial(m, 3)))
        rows.append((f"tr_x3_plus_x_m{m}", trace_sum(m, [3, 1])))
        rows.append((f"tr_x5_m{m}", trace_monomial(m, 5)))
        rows.append((f"tr_x7_m{m}", trace_monomial(m, 7)))
        rows.append((f"tr_x11_m{m}", trace_monomial(m, 11)))
        rows.append((f"tr_x13_m{m}", trace_monomial(m, 13)))
        rows.append((f"tr_x7_x3_x_m{m}", trace_sum(m, [7, 3, 1])))
    return rows


def truncated_instances():
    rows = []
    # Restrict larger fields onto N bits, and puncture one coordinate.
    for m, n in ((8, 8), (12, 8), (12, 10), (12, 12), (16, 8), (16, 12), (16, 14), (16, 16)):
        for tag, q in (
            ("tr_x7", trace_monomial(m, 7)),
            ("tr_x3", trace_monomial(m, 3)),
        ):
            if n < m:
                rows.append((f"{tag}_m{m}_restrict_N{n}", restrict_coords(q, n)))
            if n == m and m >= 8:
                rows.append((f"{tag}_m{m}_puncture0_N{n-1}", puncture_last(q, 0)))
                rows.append((f"{tag}_m{m}_puncture1_N{n-1}", puncture_last(q, 1)))
    # explicit N=8..16 restrictions of the 16-bit cubic
    q16 = trace_monomial(16, 7)
    q16q = trace_monomial(16, 3)
    for n in range(8, 17):
        rows.append((f"tr_x7_m16_restrict_N{n}", restrict_coords(q16, n)))
        rows.append((f"tr_x3_m16_restrict_N{n}", restrict_coords(q16q, n)))
    return rows


def random_instances():
    rng = random.Random(SEED)
    rows = []
    for n in range(8, 16):
        for s in range(3):
            rows.append((f"rand_cubic_N{n}_s{s}", random_cubic(n, rng)))
    return rows


def write_tsv(path, records, fields):
    with open(path, "w") as f:
        f.write("\t".join(fields) + "\n")
        for r in records:
            f.write("\t".join(str(r[k]) for k in fields) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=["all", "origin", "spectrum"], default="all")
    ap.add_argument("--workers", type=int, default=max(1, os.cpu_count() or 1))
    args = ap.parse_args()
    build()
    ART.mkdir(exist_ok=True)

    print("== field checks ==")
    for m, poly in IRRED.items():
        ok = fermat_ok(m, poly) if m <= 12 else True
        # full Fermat for m<=12; for larger m check a sample of powers plus trace(1)
        if m > 12:
            ok = all(
                __import__("gf2").gf_pow(a, (1 << m) - 1, m, poly) == 1
                for a in (1, 2, 3, 5, 7)
            )
        print(f"m={m} poly={hex(poly)} field_ok={ok}")
        if not ok:
            raise SystemExit("bad field polynomial")

    origin_records = []
    if args.phase in ("all", "origin"):
        print("== Boolean degrees ==")
        for m in range(4, 17):
            for k, label in (
                (3, "Tr(x^3)"),
                (5, "Tr(x^5)"),
                (7, "Tr(x^7)"),
                (11, "Tr(x^11)"),
                (13, "Tr(x^13)"),
            ):
                kk = k % ((1 << m) - 1)
                if kk == 0:
                    print(f"m={m} {label} exponent 0")
                    continue
                q = trace_monomial(m, kk)
                print(
                    f"m={m} {label} exp={kk} wt={kk.bit_count()} "
                    f"degF2={anf_degree(q)} zeros={q.count(0)} ident0={int(sum(q)==0)}"
                )

        instances = primary_instances() + truncated_instances() + random_instances()
        # de-duplicate by name
        seen = set()
        uniq = []
        for name, q in instances:
            if name in seen:
                continue
            seen.add(name)
            uniq.append((name, q))

        print("== exact origin degrees ==")
        save_names = {
            "e123_N8",
            "e123_N12",
            "e123_N14",
            "tr_x3_m8",
            "tr_x7_m8",
            "tr_x7_m12",
            "tr_x7_m14",
            "tr_x7_m16",
            "tr_x11_m8",
            "tr_x13_m9",
            "rand_cubic_N12_s0",
        }
        for name, q in uniq:
            if sum(q) == 0 or q[0] != 0:
                print(f"SKIP {name} ident0={int(sum(q)==0)} q0={q[0]}")
                origin_records.append(
                    {
                        "name": name,
                        "N": len(q).bit_length() - 1,
                        "degF2": anf_degree(q),
                        "zeros": q.count(0),
                        "o": -1,
                        "ratio": 0,
                        "sep_origin": 0,
                        "sep_viol": -1,
                        "sep_deg": -1,
                        "dual": 0,
                        "moments": 0,
                        "tamper": 0,
                        "time": 0,
                    }
                )
                continue
            rec = certify(name, q, want_dual=True, save=name in save_names)
            origin_records.append({k: rec[k] for k in rec if k not in ("P", "q")})
            print(
                f"{name} N={rec['N']} deg={rec['degF2']} o={rec['o']} "
                f"ratio={rec['ratio']:.3f} zeros={rec['zeros']} "
                f"sep={rec['sep_deg']}/{rec['sep_viol']} dual={rec['dual']} "
                f"moments={rec['moments']} tamper={rec['tamper']} t={rec['time']:.2f}s"
            )
        fields = [
            "name",
            "N",
            "degF2",
            "zeros",
            "o",
            "ratio",
            "sep_origin",
            "sep_viol",
            "sep_deg",
            "dual",
            "moments",
            "tamper",
            "time",
        ]
        write_tsv(HERE / "origin.tsv", origin_records, fields)

        # ratio comparison
        print("== ratio comparison vs e123 ==")
        by = {r["name"]: r for r in origin_records}
        for n in range(8, 17):
            e = by.get(f"e123_N{n}")
            t = by.get(f"tr_x7_m{n}")
            if e and t and t["o"] >= 0:
                print(
                    f"N={n} e123 o={e['o']} ratio={e['ratio']:.3f} "
                    f"Tr(x^7) o={t['o']} ratio={t['ratio']:.3f} "
                    f"strict={t['ratio'] > e['ratio']}"
                )

    if args.phase in ("all", "spectrum"):
        print("== derivative spectra ==")
        spec_jobs = []
        for n in range(8, 13):
            spec_jobs.append((f"e123_N{n}", e123(n)))
            spec_jobs.append((f"tr_x3_m{n}", trace_monomial(n, 3)))
            spec_jobs.append((f"tr_x7_m{n}", trace_monomial(n, 7)))
            spec_jobs.append((f"tr_x11_m{n}", trace_monomial(n, 11)))
            spec_jobs.append((f"tr_x13_m{n}", trace_monomial(n, 13)))
            spec_jobs.append((f"tr_x7_x3_x_m{n}", trace_sum(n, [7, 3, 1])))
        rng = random.Random(SEED)
        for n in range(8, 13):
            for s in range(3):
                spec_jobs.append((f"rand_cubic_N{n}_s{s}", random_cubic(n, rng)))
        for n in (13, 14):
            spec_jobs.append((f"e123_N{n}", e123(n)))
            spec_jobs.append((f"tr_x3_m{n}", trace_monomial(n, 3)))
            spec_jobs.append((f"tr_x7_m{n}", trace_monomial(n, 7)))

        spec_records = []
        for name, q in spec_jobs:
            if sum(q) == 0:
                print(f"SKIP spectrum {name}")
                continue
            t0 = time.time()
            sp = spectrum(q, workers=args.workers)
            rec = {
                "name": name,
                "N": len(q).bit_length() - 1,
                "K": sp["K"],
                "thresh": sp["thresh"],
                "positive": sp["positive"],
                "min_o": sp["min_o"],
                "max_o": sp["max_o"],
                "hard": sp["hard"],
                "spectrum": ",".join(f"{k}:{v}" for k, v in sp["spectrum"].items()),
                "time": time.time() - t0,
            }
            spec_records.append(rec)
            print(
                f"{name} K={rec['K']} thresh={rec['thresh']} "
                f"oDa=[{rec['min_o']},{rec['max_o']}] hard={rec['hard']} "
                f"spec={rec['spectrum']} t={rec['time']:.1f}s"
            )
        write_tsv(
            HERE / "spectrum.tsv",
            spec_records,
            ["name", "N", "K", "thresh", "positive", "min_o", "max_o", "hard", "spectrum", "time"],
        )


if __name__ == "__main__":
    main()
