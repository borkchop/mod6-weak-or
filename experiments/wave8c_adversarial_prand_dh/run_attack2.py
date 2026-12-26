#!/usr/bin/env python3
"""Attack 2: minimise exact o(Z(q)) for degree-3 q. Hard 180s."""
from __future__ import annotations

import sys
import time

ROOT = __import__("pathlib").Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILY_NAMES, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    SEED,
    compile_engine,
    dump_json,
    family,
    origin,
    remaining,
    run_engine,
    septry,
)

T0 = time.time()
DEADLINE = T0 + 170

# Known e123 origin degrees from the interpolator smoke test.
E123_O = {12: 3, 14: 3, 16: 4, 18: 4, 20: 5}


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    qdir = ART / "qbits"
    qdir.mkdir(exist_ok=True)
    rows = []
    champions = {}
    beaters = []

    for n in (12, 14, 16, 18, 20):
        if time.time() > DEADLINE:
            break
        q = family("e123", n, 1)
        t0 = time.time()
        try:
            og = origin(n, q, min(n, 8), 1 if n <= 18 else 0, remaining(DEADLINE))
        except Exception as exc:
            rows.append({"family": "e123", "N": n, "error": str(exc)})
            print(f"fail e123 N={n} {exc}", flush=True)
            continue
        rec = {
            "family": "e123",
            "N": n,
            "o": og.get("o"),
            "dH": og.get("dH"),
            "zeros": og.get("zeros"),
            "arank": og.get("arank"),
            "deg2": og.get("deg2"),
            "seconds": round(time.time() - t0, 3),
            "qhash": qhash(q),
        }
        rows.append(rec)
        champions[n] = rec
        (qdir / f"e123_N{n}.bits").write_text(q + "\n")
        if og.get("sep"):
            (ART / f"e123_N{n}.sep").write_text(og["sep"] + "\n")
        if og.get("gate"):
            (ART / f"e123_N{n}.gate").write_text(og["gate"] + "\n")
        print(f"e123 N={n} o={og.get('o')} dH={og.get('dH')} t={rec['seconds']}", flush=True)

        base_o = og.get("o") if og.get("o", -1) >= 0 else E123_O[n]
        for name in FAMILY_NAMES:
            if name == "e123":
                continue
            if time.time() > DEADLINE:
                break
            seed = SEED + 31 * n + len(name)
            qq = family(name, n, seed)
            rec = {"family": name, "N": n, "seed": seed, "qhash": qhash(qq)}
            try:
                if n >= 18:
                    # Beat e123 only if a separator of degree base_o-1 exists.
                    beat = septry(n, base_o - 1, qq, remaining(DEADLINE))
                    rec["beats_e123_septry"] = int(beat)
                    if not beat:
                        rec["o_ge"] = base_o
                        rows.append(rec)
                        print(f"{name} N={n} o>={base_o} (no deg {base_o-1} sep)", flush=True)
                        continue
                og2 = origin(n, qq, min(n, 9 if n <= 16 else 8), 0, remaining(DEADLINE))
                rec["o"] = og2.get("o")
                rec["zeros"] = og2.get("zeros")
                rec["arank"] = og2.get("arank")
                rec["deg2"] = og2.get("deg2")
                rows.append(rec)
                print(f"{name} N={n} o={og2.get('o')} zeros={og2.get('zeros')}", flush=True)
                if og2.get("o", 99) >= 0 and og2["o"] < base_o:
                    beaters.append(rec)
                    (qdir / f"beat_{name}_N{n}.bits").write_text(qq + "\n")
                    if og2.get("sep"):
                        (ART / f"beat_{name}_N{n}.sep").write_text(og2["sep"] + "\n")
            except Exception as exc:
                rec["error"] = str(exc)
                rows.append(rec)
                print(f"fail {name} N={n} {exc}", flush=True)

    # Hill-climb origin from e123 and a couple of other starts.
    hill_rows = []
    starts = [(12, "e123", 3), (14, "e123", 3), (16, "e123", 4), (18, "e123", 4), (12, "rand", -1), (14, "e123sparse", -1)]
    for n, start, known in starts:
        if time.time() > DEADLINE - 6:
            hill_rows.append({"N": n, "start": start, "skipped": "deadline"})
            break
        budget_ms = min(20000, max(4000, int((DEADLINE - time.time() - 4) * 1000)))
        seed = SEED + 100 + n
        args = ["hillorigin", n, 200, seed, start, budget_ms]
        if known >= 0:
            args.append(known)
        t0 = time.time()
        try:
            p = run_engine(args, timeout=remaining(DEADLINE))
        except Exception as exc:
            hill_rows.append({"N": n, "start": start, "error": str(exc)})
            continue
        best_line = [ln for ln in p.stdout.splitlines() if ln.startswith("HILLBEST")]
        qline = [ln for ln in p.stdout.splitlines() if ln.startswith("QBITS ")]
        rec = {
            "N": n,
            "start": start,
            "seed": seed,
            "seconds": round(time.time() - t0, 3),
            "best": best_line[0] if best_line else None,
            "rc": p.returncode,
        }
        if qline:
            q = qline[0].split()[1]
            (qdir / f"hill2_N{n}_{start}.bits").write_text(q + "\n")
            rec["qhash"] = qhash(q)
            try:
                og = origin(n, q, min(n, 8), 1 if n <= 16 else 0, remaining(DEADLINE))
                rec["o"] = og.get("o")
                rec["dH"] = og.get("dH")
                rec["zeros"] = og.get("zeros")
                rec["arank"] = og.get("arank")
                if og.get("sep"):
                    (ART / f"hill2_N{n}_{start}.sep").write_text(og["sep"] + "\n")
                if og.get("o", 99) >= 0 and og["o"] < E123_O.get(n, 99) and start != "e123":
                    beaters.append(rec)
                if og.get("o", 99) >= 0 and og["o"] < E123_O.get(n, 99):
                    beaters.append({"family": f"hill_{start}", "N": n, "o": og["o"]})
            except Exception as exc:
                rec["error"] = str(exc)
        hill_rows.append(rec)
        print(f"hill2 N={n} start={start} {rec.get('best')} o={rec.get('o')} t={rec['seconds']}", flush=True)

    # Smallest o per N among finished exact rows.
    min_o = {}
    for rec in rows:
        if rec.get("o", -1) is None or rec.get("o", -1) < 0:
            continue
        n = rec["N"]
        if n not in min_o or rec["o"] < min_o[n]["o"]:
            min_o[n] = rec
    for rec in hill_rows:
        if rec.get("o", -1) is None or rec.get("o", -1) < 0:
            continue
        n = rec["N"]
        item = {"family": f"hill_{rec['start']}", "N": n, "o": rec["o"]}
        if n not in min_o or rec["o"] < min_o[n]["o"]:
            min_o[n] = item

    dump_json(
        ART / "attack2.json",
        {
            "rows": rows,
            "hill": hill_rows,
            "e123": {str(k): v for k, v in champions.items()},
            "min_o": {str(k): v for k, v in min_o.items()},
            "beaters": beaters,
            "seconds": round(time.time() - T0, 3),
        },
    )
    print(
        f"ATTACK2_DONE rows={len(rows)} beaters={len(beaters)} min_o="
        f"{ {k: v.get('o') for k, v in min_o.items()} } t={time.time()-T0:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
