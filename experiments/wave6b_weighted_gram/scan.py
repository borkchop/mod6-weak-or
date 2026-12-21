"""Shared Wave 6B scan helpers."""
from __future__ import annotations

from pathlib import Path
import json
import time

from engine_client import compile_engine, run_batch
from families import bits, e123, elliptic, dickson, gl_cubic, hillclimb_low_cube, random_poly

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"


def load_q(name: str):
    if name == "lowcube_cubic_N14":
        return hillclimb_low_cube(14, 9011, 12)
    if name == "gl_cubic_N12":
        return gl_cubic(12)
    if name == "gl_cubic_N16":
        return gl_cubic(16)
    if name == "rand_cubic_N14":
        return random_poly(14, 3, 20261221)
    if name == "rand_cubic_N16":
        text = (ART / "rand_cubic_N16.qbits").read_text().strip()
        return [1 if c == "1" else 0 for c in text]
    if name == "rand_cubic_N20":
        return random_poly(20, 3, 20261221)
    if name == "elliptic_r4":
        return elliptic(4)
    if name == "elliptic_r6":
        return elliptic(6)
    if name == "dickson_r4":
        return dickson(4)
    if name == "dickson_r6":
        return dickson(6)
    if name.startswith("e123_N"):
        return e123(int(name.split("N")[1]))
    raise KeyError(name)


def alternating(n: int) -> int:
    return sum(1 << i for i in range(n) if i % 2)


def lowmask(n: int, w: int) -> int:
    w = min(w, n)
    return (1 << w) - 1


def random_alpha(n: int) -> int:
    # Fixed odd mask, not a search seed.
    return 0x9E3779B1 & ((1 << n) - 1) or 1


def family_jobs(n: int, weight1: bool, shift: bool, slice_: bool) -> list[str]:
    jobs = [
        "unw 0",
        "parity 0",
        f"char {(1 << n) - 1}",
        "char 1",
        f"char {alternating(n)}",
        f"char {lowmask(n, 6)}",
        f"char {random_alpha(n)}",
    ]
    if weight1:
        for i in range(n):
            jobs.append(f"char {1 << i}")
    if shift:
        jobs.append("shift 1")
    if slice_:
        jobs.append("slice 0")
    # unique, preserve order
    out = []
    seen = set()
    for job in jobs:
        if job not in seen:
            seen.add(job)
            out.append(job)
    return out


def classify(ev, rows):
    o_gt = int(ev["o_gt"])
    rankE = int(ev["rankE"])
    M = int(ev["M"])
    unw = next(r for r in rows if r.get("kind") == "unw")
    certified = []
    zero_def = []
    for r in rows:
        if "pivot" in r and int(r["pivot"]) == 1:
            certified.append(r)
        if "full" in r and int(r["full"]) == 1:
            certified.append(r)
        rank = r.get("rank", r.get("rankG"))
        if rank is not None and int(rank) == M:
            zero_def.append(r)
    unw_delta = rankE - int(unw["rank"])
    return {
        "o_gt": o_gt,
        "rankE": rankE,
        "M": M,
        "unw_rank": int(unw["rank"]),
        "unw_delta": unw_delta,
        "unw_pivot": int(unw["pivot"]),
        "any_pivot": bool(certified),
        "any_zero_deficiency": bool(zero_def),
        "certified_by": [
            {
                "kind": r.get("kind", "shift" if "a" in r and "full" in r else "slice"),
                "alpha": r.get("alpha", r.get("a")),
                "rank": r.get("rank", r.get("rankG")),
            }
            for r in certified
        ],
    }


def scan_instance(name, Ks, weight1, shift, slice_, deadline, results, duals):
    q = load_q(name)
    n = len(q).bit_length() - 1
    qbits = bits(q)
    for K in Ks:
        if time.time() > deadline:
            results.append({"name": name, "N": n, "K": K, "skipped": "deadline"})
            print(f"SKIP {name} K={K} deadline", flush=True)
            break
        jobs = family_jobs(n, weight1=weight1, shift=shift, slice_=slice_)
        t0 = time.time()
        try:
            out = run_batch(n, K, qbits, jobs, timeout=max(5, int(deadline - time.time())))
        except Exception as exc:
            results.append({"name": name, "N": n, "K": K, "error": str(exc)})
            print(f"ERR {name} K={K} {exc}", flush=True)
            continue
        summary = classify(out["eval"], out["rows"])
        rec = {
            "name": name,
            "N": n,
            "K": K,
            "eval": out["eval"],
            "rows": out["rows"],
            "summary": summary,
            "seconds": round(time.time() - t0, 3),
        }
        results.append(rec)
        # Keep one dual when unweighted pivot fails but some weight certifies.
        if summary["o_gt"] and not summary["unw_pivot"] and out["coeffs"]:
            pick = out["coeffs"][0]
            duals.append(
                {
                    "name": name,
                    "N": n,
                    "K": K,
                    "kind": pick["kind"],
                    "alpha": pick["alpha"],
                    "c": pick["c"],
                }
            )
        flag = "CERT" if summary["any_pivot"] else "NOCERT"
        print(
            f"{name:18s} K={K} M={summary['M']} rankE={summary['rankE']} o_gt={summary['o_gt']} "
            f"unw_rank={summary['unw_rank']} unw_d={summary['unw_delta']} unw_piv={summary['unw_pivot']} "
            f"{flag} t={rec['seconds']:.1f}s",
            flush=True,
        )


def write_results(path: Path, results, duals):
    path.write_text(json.dumps({"results": results, "duals": duals}, indent=2) + "\n")
