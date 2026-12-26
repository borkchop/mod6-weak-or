#!/usr/bin/env python3
"""Wave 10A driver: origin separators, exact K=1, strong search through degree o."""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import BALANCED, anf_degree_f2, load_family, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    Timer,
    compile_engine,
    dump_json,
    exact_k1,
    interpolate,
    measure,
    search,
)

NS = (8, 10, 12, 14)


def budget_ms(n: int, K: int, o: int) -> int:
    if n <= 8:
        return 3500 if K == o - 1 else 700
    if n <= 10:
        return 2200 if K == o - 1 else 700
    if n <= 12:
        return 2200 if K == o - 1 else 800
    return 2500 if K == o - 1 else 900


def main() -> int:
    compile_engine()
    timer = Timer(170.0)
    (ART / "seps").mkdir(parents=True, exist_ok=True)
    (ART / "champ").mkdir(parents=True, exist_ok=True)
    (ART / "exact").mkdir(parents=True, exist_ok=True)

    sep_rows = []
    exact_rows = []
    search_rows = []

    for n in NS:
        for name in BALANCED:
            timer.check(8.0)
            q = load_family(name, n)
            o, Psep, sec = interpolate(q, n)
            stem = f"{name}_N{n}"
            (ART / "seps" / f"{stem}.q").write_text(q)
            (ART / "seps" / f"{stem}.sep").write_text(Psep)
            ms = measure(q, Psep, n)
            sep_rows.append(
                {
                    "family": name,
                    "N": n,
                    "deg_q": anf_degree_f2(q),
                    "o": o,
                    "hash": qhash(q),
                    "zeros": q.count("0"),
                    "interp_s": sec,
                    "mu": ms["mu"],
                    "rho": ms["rho"],
                    "absE": ms["absE"],
                    "reW": ms["reW"],
                    "bias_signed": ms["bias_signed"],
                    "sep": ms["sep"],
                }
            )
            print(
                f"SEP {name} N={n} o={o} rho={ms['rho']:.5g} absE={ms['absE']:.5g} mu={ms['mu']:.5g}",
                flush=True,
            )

            timer.check(6.0)
            meta, Prho, Pabs = exact_k1(q, n)
            (ART / "exact" / f"{stem}_K1_rho.p").write_text(Prho)
            (ART / "exact" / f"{stem}_K1_abs.p").write_text(Pabs)
            mr = measure(q, Prho, n)
            ma = measure(q, Pabs, n)
            exact_rows.append(
                {
                    "family": name,
                    "N": n,
                    "K": 1,
                    "o": o,
                    "rho": mr["rho"],
                    "absE_rhochamp": mr["absE"],
                    "absE": ma["absE"],
                    "rho_abschamp": ma["rho"],
                    "mu_rho": mr["mu"],
                    "mu_abs": ma["mu"],
                    "zeros_hit": meta["zeros_hit"],
                    "sep_rho": mr["sep"],
                    "engine_rho": meta["rho"],
                    "engine_absE": meta["absE"],
                    "time": meta["time"],
                    "method": "exact_mitm",
                }
            )
            print(
                f"EXACTK1 {name} N={n} rho={mr['rho']:.5g} absE={ma['absE']:.5g} "
                f"zeros={meta['zeros_hit']} t={meta['time']}",
                flush=True,
            )

            for K in range(1, o + 1):
                timer.check(4.0)
                if K == 1:
                    # exact already locked; still record a search row from the exact champion
                    search_rows.append(
                        {
                            "family": name,
                            "N": n,
                            "K": 1,
                            "o": o,
                            "rho": mr["rho"],
                            "absE": ma["absE"],
                            "mu_rho": mr["mu"],
                            "mu_abs": ma["mu"],
                            "zeros_hit": meta["zeros_hit"],
                            "sep_rho": mr["sep"],
                            "reW_rho": mr["reW"],
                            "method": "exact_mitm",
                            "evals": 3 ** n,
                        }
                    )
                    (ART / "champ" / f"{stem}_K1_rho.p").write_text(Prho)
                    (ART / "champ" / f"{stem}_K1_abs.p").write_text(Pabs)
                    continue
                b = budget_ms(n, K, o)
                smeta, srho, sabs, szero = search(q, n, K, b, seed=1000 + 17 * n + 3 * K, start_p=Psep)
                (ART / "champ" / f"{stem}_K{K}_rho.p").write_text(srho)
                (ART / "champ" / f"{stem}_K{K}_abs.p").write_text(sabs)
                (ART / "champ" / f"{stem}_K{K}_zero.p").write_text(szero)
                rr = measure(q, srho, n)
                aa = measure(q, sabs, n)
                zz = measure(q, szero, n)
                row = {
                    "family": name,
                    "N": n,
                    "K": K,
                    "o": o,
                    "rho": rr["rho"],
                    "absE": aa["absE"],
                    "absE_rhochamp": rr["absE"],
                    "rho_abschamp": aa["rho"],
                    "mu_rho": rr["mu"],
                    "mu_abs": aa["mu"],
                    "zeros_hit": zz["zeros_hit"],
                    "rho_zerochamp": zz["rho"],
                    "sep_rho": rr["sep"],
                    "reW_rho": rr["reW"],
                    "method": "strong_search",
                    "evals": smeta["evals"],
                    "budget_ms": b,
                    "time": smeta["time"],
                }
                search_rows.append(row)
                print(
                    f"SEARCH {name} N={n} K={K} o={o} rho={rr['rho']:.5g} absE={aa['absE']:.5g} "
                    f"zeros={zz['zeros_hit']} sep={rr['sep']} mu={rr['mu']:.5g} t={smeta['time']}",
                    flush=True,
                )

    dump_json(ART / "separators.json", {"n_rows": len(sep_rows), "rows": sep_rows})
    dump_json(ART / "exact_k1.json", {"n_rows": len(exact_rows), "rows": exact_rows})
    dump_json(
        ART / "search.json",
        {"n_rows": len(search_rows), "rows": search_rows, "elapsed_s": timer.elapsed()},
    )
    print(f"RUN_DONE seps={len(sep_rows)} exact={len(exact_rows)} search={len(search_rows)} "
          f"elapsed={timer.elapsed():.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
