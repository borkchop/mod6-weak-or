#!/usr/bin/env python3
"""Wave 10C scan: gap table and constructive H-gate families."""
from __future__ import annotations

from pathlib import Path
import json
import time

from families import FAMILIES, anf_degree_f2, load_family, qhash
from scanlib import ART, compile_engine, parse_kv, run_engine

ROOT = Path(__file__).resolve().parent
DEADLINE = time.time() + 11 * 60  # leave room for verify/commit inside 18 min


def left() -> float:
    return DEADLINE - time.time()


def save_table(path: Path, q: str) -> None:
    path.write_text(q)


def run_one(family: str, n: int, heavy: bool) -> dict:
    q = load_family(family, n)
    rec = {
        "family": family,
        "N": n,
        "hash": qhash(q),
        "zeros": q.count("0"),
        "deg_q": anf_degree_f2(q) if n <= 16 else 3,
    }
    tag = f"{family}_N{n}"
    (ART / "q").mkdir(exist_ok=True)
    save_table(ART / "q" / f"{tag}.q", q)

    out = run_engine(["dimcoord", n], q + "\n", timeout=30)
    rec["dim_coord"] = parse_kv(out.splitlines()[0])
    rec["dim_coord_mask"] = rec["dim_coord"]["mask"]
    rec["dim_coord"] = rec["dim_coord"]["dim"]

    disj_lim = 8.0 if n <= 16 else (12.0 if n <= 18 else 15.0)
    if n >= 24:
        disj_lim = 10.0
    out = run_engine(["dimdisjoint", n, disj_lim], q + "\n", timeout=disj_lim + 8)
    meta = parse_kv(out.splitlines()[0].split(" blocks=")[0])
    rec["dim_disjoint"] = meta["dim"]
    rec["dim_disjoint_exact"] = meta["exact"]
    rec["dim_disjoint_blocks"] = out.splitlines()[0].split("blocks=")[-1]

    lin_lim = 5.0 if n <= 14 else (6.0 if n <= 16 else 4.0)
    if n >= 20:
        lin_lim = 3.0
    out = run_engine(["dimlinear", n, lin_lim], q + "\n", timeout=lin_lim + 6)
    meta = parse_kv(out.splitlines()[0].split(" basis=")[0])
    rec["dim_F2_linear"] = meta["dim"]
    rec["dim_F2_linear_exact"] = meta["exact"]
    rec["dim_F2_linear_basis"] = out.splitlines()[0].split("basis=")[-1]

    kstart = max(1, rec["dim_disjoint"], rec["dim_coord"])
    interp_timeout = 40 if n <= 16 else (90 if n <= 18 else 120)
    if n >= 24:
        interp_timeout = 20  # skip heavy exact interp unless very fast
    o = None
    sep = ""
    if n <= 20 or family in ("e123", "dickson"):
        try:
            out = run_engine(["interp", n, kstart], q + "\n", timeout=interp_timeout)
            meta = parse_kv(out.splitlines()[0])
            if meta.get("o", -1) > 0:
                o = meta["o"]
                sep = out.splitlines()[1].strip()
                rec["o_status"] = "EXACT"
            else:
                rec["o_status"] = "NOT_FOUND"
        except Exception as exc:
            rec["o_status"] = f"TIMEOUT:{exc.__class__.__name__}"
    else:
        rec["o_status"] = "SKIPPED_LARGE"
    rec["o"] = o
    if sep:
        (ART / "sep").mkdir(exist_ok=True)
        (ART / "sep" / f"{tag}.sep").write_text(sep)
        rec["sep_deg"] = o

    # constructive families
    f1_rst = 3 if n <= 16 else 2
    try:
        out = run_engine(["family1", n, f1_rst, 1], q + "\n", timeout=25 if n <= 16 else 20)
        rec["fam1"] = parse_kv(out.splitlines()[0])
        if rec["fam1"].get("deg", -1) >= 0 and len(out.splitlines()) > 1:
            (ART / "gates").mkdir(exist_ok=True)
            (ART / "gates" / f"{tag}.fam1").write_text(out.splitlines()[1].strip())
    except Exception as exc:
        rec["fam1"] = {"error": str(exc)}

    f2_lim = 10.0 if n <= 16 else 12.0
    try:
        out = run_engine(["family2", n, f2_lim], q + "\n", timeout=f2_lim + 8)
        rec["fam2"] = parse_kv(out.splitlines()[0])
        if rec["fam2"].get("deg", -1) >= 0 and len(out.splitlines()) > 1:
            (ART / "gates").mkdir(exist_ok=True)
            (ART / "gates" / f"{tag}.fam2").write_text(out.splitlines()[1].strip())
    except Exception as exc:
        rec["fam2"] = {"error": str(exc)}

    try:
        out = run_engine(["family3", n, 60 if n <= 16 else 20, 1], q + "\n", timeout=25)
        rec["fam3"] = parse_kv(out.splitlines()[0])
        if rec["fam3"].get("deg", -1) >= 0 and len(out.splitlines()) > 1:
            (ART / "gates").mkdir(exist_ok=True)
            (ART / "gates" / f"{tag}.fam3").write_text(out.splitlines()[1].strip())
    except Exception as exc:
        rec["fam3"] = {"error": str(exc)}

    # certified o lower bound
    olbs = [rec["dim_coord"], rec["dim_disjoint"]]
    for key in ("fam1", "fam2", "fam3"):
        d = rec.get(key) or {}
        if isinstance(d, dict) and d.get("olb", -1) is not None and d.get("olb", -1) >= 0:
            olbs.append(d["olb"])
    rec["o_lower"] = max(olbs) if o is None else o
    if o is None:
        rec["o"] = rec["o_lower"]
        rec["o_status"] = rec.get("o_status", "LOWER_BOUND")
        if rec["o_status"] in ("SKIPPED_LARGE",) or str(rec["o_status"]).startswith("TIMEOUT"):
            rec["o_status"] = "LOWER_BOUND"
    rec["gap_coord"] = (rec["o"] - rec["dim_coord"]) if rec["o"] is not None else None
    rec["gap_disjoint"] = (rec["o"] - rec["dim_disjoint"]) if rec["o"] is not None else None
    print(
        f"{tag} o={rec['o']}({rec['o_status']}) coord={rec['dim_coord']} "
        f"disj={rec['dim_disjoint']}/{rec['dim_disjoint_exact']} "
        f"lin={rec['dim_F2_linear']}/{rec['dim_F2_linear_exact']} "
        f"gapc={rec['gap_coord']} gapd={rec['gap_disjoint']} "
        f"f1={rec.get('fam1',{}).get('olb')} f2={rec.get('fam2',{}).get('olb')} "
        f"f3={rec.get('fam3',{}).get('olb')} left={left():.0f}s",
        flush=True,
    )
    return rec


def main() -> None:
    ART.mkdir(exist_ok=True)
    compile_engine()
    rows = []
    schedule = []
    for n in (10, 12, 14, 16, 18, 20):
        for fam in FAMILIES:
            schedule.append((fam, n, True))
    for n in (24, 28):
        for fam in ("e123", "dickson", "rand_cubic", "tr7"):
            schedule.append((fam, n, False))

    for fam, n, heavy in schedule:
        if left() < 40:
            print(f"STOP cap before {fam} N={n} left={left():.1f}", flush=True)
            break
        # skip expensive large balanced interp if little time
        try:
            rows.append(run_one(fam, n, heavy))
        except Exception as exc:
            print(f"FAIL {fam} N={n} {exc}", flush=True)
            rows.append({"family": fam, "N": n, "error": str(exc)})
        (ART / "scan.json").write_text(json.dumps({"rows": rows}, indent=2))

    print(f"DONE rows={len(rows)} left={left():.1f}s", flush=True)


if __name__ == "__main__":
    main()
