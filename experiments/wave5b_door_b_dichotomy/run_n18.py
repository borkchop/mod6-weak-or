#!/usr/bin/env python3
"""Finish e123 N=18 slice measurements with separator-existence tests."""
from __future__ import annotations

from pathlib import Path
import json
import signal
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from engine_client import can_sep, compile_engine, stats  # noqa: E402
from families import bits, e123, slice_set, synthetic_from_set  # noqa: E402


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def origin_bounds(q, lo=3, hi=5):
    """Return exact o if it lies in {lo+1,...,hi}, else a bracket."""
    # If degree-lo separator fails, o >= lo+1. If degree-hi succeeds, o <= hi.
    lower = 0
    upper = len(q).bit_length() - 1
    if not can_sep(q, lo):
        lower = lo + 1
    else:
        # fall back to scanning downward
        k = lo
        while k >= 0 and can_sep(q, k):
            upper = k
            k -= 1
        return upper
    k = lower
    while k <= hi:
        if can_sep(q, k):
            return k
        k += 1
    return None  # o > hi


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    compile_engine()
    q = e123(18)
    n = 18
    st = stats(q)
    o = origin_bounds(q, lo=3, hi=5)
    print(f"exact_o {o}", flush=True)

    best_single = 0
    slice_rows = []
    # Two coordinate slices are enough by symmetry of e123.
    for i in (0, 1):
        Sa = slice_set(q, [1 << i])
        qS = synthetic_from_set(Sa, n)
        oa = origin_bounds(qS, lo=3, hi=5)
        slice_rows.append({"a": 1 << i, "size": len(Sa), "o": oa})
        best_single = max(best_single, oa or 0)
        print(f"slice e_{i} size={len(Sa)} o={oa}", flush=True)

    S2 = slice_set(q, [1, 2])
    o2 = origin_bounds(synthetic_from_set(S2, n), lo=2, hi=5)
    print(f"iter (0,1) size={len(S2)} o={o2}", flush=True)

    U = set(slice_set(q, [1])) | set(slice_set(q, [2]))
    ou = origin_bounds(synthetic_from_set(sorted(U), n), lo=3, hi=5)
    print(f"union two slices size={len(U)} o={ou}", flush=True)

    rec = {
        "name": "e123_N18",
        "family": "e123",
        "N": 18,
        "deg": st["degF2"],
        "zeros": st["zeros"],
        "cube_dim": st["cube"],
        "single_Sa_o": best_single,
        "iterated_Sa_o": max(best_single, o2 or 0),
        "iterated_Sa_min": o2,
        "multi_face_o": max(best_single, ou or 0),
        "exact_o": o,
        "gap_over_cube": (o or 0) - st["cube"],
        "exact_gap_over_cube": (o or 0) - st["cube"],
        "slice_rows": slice_rows,
        "qbits": bits(q),
        "separator": None,
        "closes_to_exact": max(best_single, ou or 0) >= (o or 99),
        "dual_file": None,
    }
    print(
        f"e123_N18 cube={st['cube']} Sa={best_single} iter={rec['iterated_Sa_o']} "
        f"multi={rec['multi_face_o']} o={o}",
        flush=True,
    )
    scaling = json.loads((ART / "scaling.json").read_text())
    scaling = [r for r in scaling if r["name"] != "e123_N18"]
    scaling.append(rec)
    (ART / "scaling.json").write_text(json.dumps(scaling, indent=2) + "\n")
    table = json.loads((ART / "scaling_table.json").read_text())
    table = [r for r in table if r["family"] != "e123_N18"]
    table.append(
        {
            "family": "e123_N18",
            "N": 18,
            "cube_dim": rec["cube_dim"],
            "single_Sa_o": rec["single_Sa_o"],
            "iterated_Sa_o": rec["iterated_Sa_o"],
            "multi_face_o": rec["multi_face_o"],
            "exact_o": rec["exact_o"],
            "gap_over_cube": rec["exact_gap_over_cube"],
            "certified_gap": max(rec["single_Sa_o"], rec["iterated_Sa_o"], rec["multi_face_o"])
            - rec["cube_dim"],
            "closes_to_exact": rec["closes_to_exact"],
        }
    )
    (ART / "scaling_table.json").write_text(json.dumps(table, indent=2) + "\n")
    with (ART / "scaling.tsv").open("a") as f:
        f.write(
            f"e123_N18\t18\t{rec['cube_dim']}\t{rec['single_Sa_o']}\t{rec['iterated_Sa_o']}\t"
            f"{rec['multi_face_o']}\t{rec['exact_o']}\t{rec['exact_gap_over_cube']}\t"
            f"{max(rec['single_Sa_o'], rec['iterated_Sa_o'], rec['multi_face_o']) - rec['cube_dim']}\n"
        )
    print("N18_DONE", flush=True)
    signal.alarm(0)
    return 0


if __name__ == "__main__":
    sys.exit(main())
