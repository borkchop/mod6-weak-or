#!/usr/bin/env python3
"""Wave 11D shell-reweighted rho on biased e1+e2+e3."""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import load_family, qhash, shell_weights  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    Timer,
    compile_engine,
    dump_json,
    interpolate,
    measure,
    shellmeas,
    shellsearch,
    shellsym,
)

NS = (12, 16, 20, 23)

# Locked e123 origin separators: weight polynomials with F(0)=1 and F(w)=0
# for every positive multiple of 4. Degrees match Wave 9B.
E123_SEP_COEFF = {
    12: [1, 2, 1, 2],
    16: [1, 1, 2, 2, 1],
    20: [1, 2, 1, 2, 1, 2],
    23: [1, 2, 1, 2, 1, 2],
}


def e123_separator(n: int) -> str:
    from families import e_k_mod3

    coeff = E123_SEP_COEFF[n]
    vals = []
    for w in range(n + 1):
        v = 0
        for k, c in enumerate(coeff):
            v = (v + c * e_k_mod3(w, k)) % 3
        vals.append(v)
    return "".join(str(vals[x.bit_count()]) for x in range(1 << n))


def unweighted_sym_rho(q: str, n: int, K: int):
    import numpy as np
    from families import e_k_mod3

    M = 1 << n
    wt = np.fromiter((x.bit_count() for x in range(M)), dtype=np.int16, count=M)
    qv = np.frombuffer(q.encode(), dtype=np.uint8) - ord("0")
    chi = np.where(qv == 0, 1, -1).astype(np.int16)
    ek = np.zeros((K + 1, n + 1), dtype=np.int16)
    for k in range(K + 1):
        for w in range(n + 1):
            ek[k, w] = e_k_mod3(w, k)
    best = -1.0
    best_leaks = None
    total = 3 ** K
    for idx in range(total):
        coeff = [1]
        t = idx
        for _ in range(K):
            coeff.append(t % 3)
            t //= 3
        vals = np.zeros(n + 1, dtype=np.int16)
        for w in range(n + 1):
            v = 0
            for k, c in enumerate(coeff):
                v = (v + c * int(ek[k, w])) % 3
            vals[w] = v
        P = vals[wt]
        phi = (P * P) % 3
        leaks = int(np.count_nonzero((qv == 0) & (P != 0) & (np.arange(M) != 0)))
        if leaks == 0:
            continue
        mu = float(phi.mean())
        bias = float(chi.mean())
        e = float((chi * phi).mean())
        rho = abs(e - mu * bias) / mu if mu else -1.0
        if rho > best:
            best = rho
            best_leaks = leaks
    return best, best_leaks, 0


def search_budget(n: int) -> int:
    return {12: 1200, 16: 2500, 20: 4000, 23: 7000}[n]


def main() -> int:
    compile_engine()
    timer = Timer(170.0)
    (ART / "shell").mkdir(parents=True, exist_ok=True)
    rows = []
    for n in NS:
        timer.check(10.0)
        q = load_family("e123", n)
        if n <= 20:
            o, Psep, sec = interpolate(q, n)
        else:
            Psep = e123_separator(n)
            o = len(E123_SEP_COEFF[n]) - 1
            sec = 0.0
        chk = measure(q, Psep, n)
        if chk["sep"] != 1 or chk["deg"] != o:
            raise RuntimeError(f"e123 N={n} separator check failed {chk}")
        (ART / "shell" / f"e123_N{n}.q").write_text(q)
        (ART / "shell" / f"e123_N{n}.sep").write_text(Psep)
        ms = measure(q, Psep, n)
        sw = shellmeas(q, Psep, n)
        alpha = shell_weights(n)
        print(
            f"SEP e123 N={n} o={o} rho={ms['rho']:.5g} rho_w={sw['rho']:.5g} "
            f"bias_w={sw['bias']:.3g} mu_w={sw['mu']:.5g}",
            flush=True,
        )
        sep_row = {
            "family": "e123",
            "N": n,
            "o": o,
            "hash": qhash(q),
            "kind": "separator",
            "K": o,
            "rho": ms["rho"],
            "rho_w": sw["rho"],
            "mu": ms["mu"],
            "mu_w": sw["mu"],
            "bias_w": sw["bias"],
            "leaks_z": ms["leaks_z"],
            "sep": ms["sep"],
            "alpha0": alpha[0],
        }
        rows.append(sep_row)

        for K in range(1, o):
            timer.check(6.0)
            smeta, Psym = shellsym(q, n, K)
            (ART / "shell" / f"e123_N{n}_K{K}_sym.p").write_text(Psym)
            mm = measure(q, Psym, n)
            ww = shellmeas(q, Psym, n)
            uw, uw_leaks, _ = unweighted_sym_rho(q, n, K)
            print(
                f"SYM e123 N={n} K={K} rho_w={ww['rho']:.5g} unweighted_sym={uw:.5g} "
                f"leaks={mm['leaks_z']} sep={mm['sep']}",
                flush=True,
            )
            rows.append(
                {
                    "family": "e123",
                    "N": n,
                    "o": o,
                    "kind": "symmetric",
                    "K": K,
                    "rho": mm["rho"],
                    "rho_w": ww["rho"],
                    "mu": mm["mu"],
                    "mu_w": ww["mu"],
                    "leaks_z": mm["leaks_z"],
                    "sep": mm["sep"],
                    "unweighted_sym_rho": uw,
                    "unweighted_sym_leaks": uw_leaks,
                    "coeff": smeta.get("coeff"),
                    "method": "symmetric_exact",
                }
            )

            timer.check(8.0)
            b = search_budget(n) if K == o - 1 else max(400, search_budget(n) // 5)
            umeta, Pu = shellsearch(
                q, n, K, b, seed=4000 + 13 * n + K, start_p=Psym if Psym else Psep
            )
            (ART / "shell" / f"e123_N{n}_K{K}_unres.p").write_text(Pu)
            mu_ = measure(q, Pu, n)
            wu = shellmeas(q, Pu, n)
            # keep the better unrestricted-or-symmetric weighted champion
            if ww["rho"] > wu["rho"] and mm["sep"] == 0:
                champ_rho_w = ww["rho"]
                champ_src = "symmetric"
            else:
                champ_rho_w = wu["rho"]
                champ_src = "unrestricted"
            print(
                f"UNRES e123 N={n} K={K} rho_w={wu['rho']:.5g} champ={champ_rho_w:.5g} "
                f"src={champ_src} leaks={mu_['leaks_z']} t={umeta['time']}",
                flush=True,
            )
            rows.append(
                {
                    "family": "e123",
                    "N": n,
                    "o": o,
                    "kind": "unrestricted",
                    "K": K,
                    "rho": mu_["rho"],
                    "rho_w": wu["rho"],
                    "mu": mu_["mu"],
                    "mu_w": wu["mu"],
                    "leaks_z": mu_["leaks_z"],
                    "sep": mu_["sep"],
                    "champ_rho_w": champ_rho_w,
                    "champ_src": champ_src,
                    "method": "strong_search",
                    "evals": umeta["evals"],
                    "budget_ms": b,
                    "time": umeta["time"],
                }
            )

    dump_json(ART / "shell.json", {"n_rows": len(rows), "rows": rows, "elapsed_s": timer.elapsed()})
    print(f"SHELL_DONE rows={len(rows)} elapsed={timer.elapsed():.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
