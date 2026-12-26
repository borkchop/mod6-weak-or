#!/usr/bin/env python3
"""Wave 11D minimum leak count scan."""
from __future__ import annotations

from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import LEAK_FAMILIES, anf_degree_f2, e_k_mod3, load_family, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    Timer,
    compile_engine,
    dump_json,
    exactmin1,
    interpolate,
    measure,
    minleak,
)

NS = (8, 10, 12, 14)


def budget_ms(n: int, K: int, o: int) -> int:
    if K == o - 1:
        return {8: 1800, 10: 1400, 12: 1600, 14: 2800}[n]
    if n <= 10:
        return 350
    if n <= 12:
        return 400
    return 500


def symmetric_minleak(q: str, n: int, K: int) -> tuple[int, str, list[int]]:
    """Exact min leaks among weight-symmetric degree-<=K polynomials, e123 only."""
    M = 1 << n
    best = M + 1
    bestP = "1" * M
    bestC = [1] + [0] * K
    total = 3 ** K
    for idx in range(total):
        coeff = [1]
        t = idx
        for _ in range(K):
            coeff.append(t % 3)
            t //= 3
        Pchars = []
        leaks = 0
        for x in range(M):
            w = x.bit_count()
            v = 0
            for k, c in enumerate(coeff):
                v = (v + c * e_k_mod3(w, k)) % 3
            Pchars.append(str(v))
            if x and q[x] == "0" and v:
                leaks += 1
        if leaks < best:
            best = leaks
            bestP = "".join(Pchars)
            bestC = coeff
    return best, bestP, bestC


def main() -> int:
    compile_engine()
    timer = Timer(170.0)
    (ART / "seps").mkdir(parents=True, exist_ok=True)
    (ART / "leak").mkdir(parents=True, exist_ok=True)
    (ART / "exact").mkdir(parents=True, exist_ok=True)

    sep_rows = []
    exact_rows = []
    leak_rows = []

    for n in NS:
        for name in LEAK_FAMILIES:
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
                    "zeros": ms["zeros"],
                    "ones": ms["ones"],
                    "interp_s": sec,
                    "sep_leaks_z": ms["leaks_z"],
                    "sep_leaks_1": ms["leaks_1"],
                    "sep_supp": ms["supp"],
                    "mu": ms["mu"],
                    "rho": ms["rho"],
                }
            )
            print(
                f"SEP {name} N={n} o={o} zeros={ms['zeros']} ones={ms['ones']} "
                f"sep_leaks_z={ms['leaks_z']}",
                flush=True,
            )

            timer.check(6.0)
            meta, P1 = exactmin1(q, n)
            (ART / "exact" / f"{stem}_K1.p").write_text(P1)
            m1 = measure(q, P1, n)
            exact_rows.append(
                {
                    "family": name,
                    "N": n,
                    "K": 1,
                    "o": o,
                    "leaks_z": m1["leaks_z"],
                    "leaks_1": m1["leaks_1"],
                    "supp": m1["supp"],
                    "mu": m1["mu"],
                    "rho": m1["rho"],
                    "frac_ones": m1["leaks_z"] / ms["ones"],
                    "frac_zeros": m1["leaks_z"] / max(1, ms["zeros"] - 1),
                    "ratio_supp": m1["leaks_z"] / max(1, m1["supp"]),
                    "method": "exact_k1",
                    "time": meta["time"],
                    "engine_leaks_z": meta["leaks_z"],
                }
            )
            print(
                f"EXACTK1 {name} N={n} leaks_z={m1['leaks_z']} leaks_1={m1['leaks_1']} "
                f"t={meta['time']}",
                flush=True,
            )
            leak_rows.append(exact_rows[-1] | {"method": "exact_k1"})

            start = Psep
            if name == "e123":
                for K in range(1, o):
                    leaks_s, Ps, coeff = symmetric_minleak(q, n, K)
                    if K == 1:
                        continue
                    # keep the better of symmetric exact and later unrestricted search
                    (ART / "leak" / f"{stem}_K{K}_sym.p").write_text(Ps)
                    print(
                        f"SYM {name} N={n} K={K} leaks_z={leaks_s} coeff={coeff}",
                        flush=True,
                    )
                    if leaks_s <= measure(q, start, n)["leaks_z"] or True:
                        start_sym = Ps
                    else:
                        start_sym = start
                    # record later after unrestricted; stash via attribute on start
                    start = start_sym if K == o - 1 else start

            for K in range(2, o):
                timer.check(4.0)
                b = budget_ms(n, K, o)
                seed_p = Psep
                if name == "e123":
                    leaks_s, Ps, coeff = symmetric_minleak(q, n, K)
                    seed_p = Ps
                smeta, Pp = minleak(q, n, K, b, seed=1000 + 19 * n + 5 * K, start_p=seed_p)
                mm = measure(q, Pp, n)
                if name == "e123":
                    leaks_s, Ps, coeff = symmetric_minleak(q, n, K)
                    if leaks_s < mm["leaks_z"]:
                        Pp = Ps
                        mm = measure(q, Pp, n)
                        method = "symmetric_exact"
                    else:
                        method = "strong_search"
                else:
                    method = "strong_search"
                    coeff = None
                (ART / "leak" / f"{stem}_K{K}.p").write_text(Pp)
                row = {
                    "family": name,
                    "N": n,
                    "K": K,
                    "o": o,
                    "leaks_z": mm["leaks_z"],
                    "leaks_1": mm["leaks_1"],
                    "supp": mm["supp"],
                    "mu": mm["mu"],
                    "rho": mm["rho"],
                    "deg": mm["deg"],
                    "frac_ones": mm["leaks_z"] / ms["ones"],
                    "frac_zeros": mm["leaks_z"] / max(1, ms["zeros"] - 1),
                    "ratio_supp": mm["leaks_z"] / max(1, mm["supp"]),
                    "method": method,
                    "evals": smeta["evals"],
                    "budget_ms": b,
                    "time": smeta["time"],
                    "engine_leaks_z": smeta["leaks_z"],
                }
                if coeff is not None:
                    row["sym_coeff"] = coeff
                    row["sym_leaks_z"] = leaks_s
                leak_rows.append(row)
                print(
                    f"MINLEAK {name} N={n} K={K} o={o} leaks_z={mm['leaks_z']} "
                    f"frac_ones={row['frac_ones']:.5f} method={method} t={smeta['time']}",
                    flush=True,
                )

    dump_json(ART / "separators.json", {"n_rows": len(sep_rows), "rows": sep_rows})
    dump_json(ART / "exact_k1.json", {"n_rows": len(exact_rows), "rows": exact_rows})
    dump_json(
        ART / "leak.json",
        {"n_rows": len(leak_rows), "rows": leak_rows, "elapsed_s": timer.elapsed()},
    )
    print(
        f"LEAK_DONE seps={len(sep_rows)} exact={len(exact_rows)} leak={len(leak_rows)} "
        f"elapsed={timer.elapsed():.2f}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
