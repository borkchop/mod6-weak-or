#!/usr/bin/env python3
"""Maximize rho(q,P) at N=12,14 for K=1,2,3 and K=o-1."""
from __future__ import annotations

from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILIES_N16, anf_degree_f2  # noqa: E402
from scanlib import ART, Timer, compile_engine, dump_json, hill, measure, randmax  # noqa: E402


def run_ns(ns):
    compile_engine()
    timer = Timer()
    seps = {(r["family"], r["N"]): r for r in json.loads((ART / "separators.json").read_text())["rows"]}
    rows = []
    (ART / "hill").mkdir(parents=True, exist_ok=True)
    for n in ns:
        for name in FAMILIES_N16:
            o = int(seps[(name, n)]["o"])
            q = (ART / "seps" / f"{name}_N{n}.q").read_text().strip()
            degq = anf_degree_f2(q)
            ks = []
            for K in (1, 2, 3, o - 1):
                if K >= 1 and K not in ks:
                    ks.append(K)
            for K in ks:
                timer.check(6.0)
                restarts = 5 if n <= 14 else 4
                passes = 3 if n <= 14 else 2
                trials = 64 if n <= 14 else 48
                rmeta, rP = randmax(q, n, K, trials, seed=17 + n + K)
                hmeta, hP = hill(q, n, K, restarts, passes, seed=91 + n + 3 * K)
                champ = hP if hmeta["rho"] >= rmeta["rho_max"] else rP
                source = "hill" if hmeta["rho"] >= rmeta["rho_max"] else "rand"
                rho = max(hmeta["rho"], rmeta["rho_max"])
                meas = measure(q, champ, n, K, degq, 0, 0, seed=1)
                stem = f"{name}_N{n}_K{K}"
                (ART / "hill" / f"{stem}.p").write_text(champ)
                row = {
                    "family": name,
                    "N": n,
                    "K": K,
                    "o": o,
                    "deg_q": degq,
                    "rand_rho": rmeta["rho_max"],
                    "rand_mean": rmeta["rho_mean"],
                    "hill_rho": hmeta["rho"],
                    "champ_rho": rho,
                    "champ_source": source,
                    "champ_sep": meas["sep_ok"],
                    "mu": meas["mu"],
                    "corr_raw": meas["corr_raw"],
                    "max_alpha_corr": meas["max_alpha_corr"],
                    "rho": meas["rho"],
                    "ident_max": meas["ident_max"],
                    "mass0": meas["mass0"],
                    "mass1": meas["mass1"],
                    "mass2": meas["mass2"],
                    "massK": meas["massK"],
                    "bias": meas["bias"],
                    "bias_signed": meas["bias_signed"],
                }
                rows.append(row)
                print(
                    f"HILL {name} N={n} K={K} o={o} rand={rmeta['rho_max']:.5g} "
                    f"hill={hmeta['rho']:.5g} champ={rho:.5g} sep={meas['sep_ok']} "
                    f"maxcorr={meas['max_alpha_corr']:.5g} mu={meas['mu']:.5g}",
                    flush=True,
                )
    return rows, timer.elapsed()


def main() -> int:
    ns = tuple(int(x) for x in sys.argv[1:]) or (12, 14)
    rows, elapsed = run_ns(ns)
    tag = "hill" if ns == (12, 14) else "hill_n" + "_".join(map(str, ns))
    dump_json(ART / f"{tag}.json", {"n_rows": len(rows), "rows": rows, "elapsed_s": elapsed, "N": list(ns)})
    print(f"HILL_DONE rows={len(rows)} elapsed={elapsed:.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
