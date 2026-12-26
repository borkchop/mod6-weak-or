#!/usr/bin/env python3
"""e1+e2+e3 mixed-modulus scan at N=20,23,27,28."""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from math import comb
import itertools
import random

from families import e123  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    Timer,
    compile_engine,
    dump_json,
    e123_sym,
    hill,
    measure,
    measure_sym,
    polar,
    randmax,
)


def e123_deriv_polar(n: int, a: int) -> int:
    """Polar rank of the derivative of e1+e2+e3 in direction a, from the bilinear form."""
    def q(x: int) -> int:
        return 0 if x.bit_count() % 4 == 0 else 1

    def deriv(x: int) -> int:
        return q(x) ^ q(x ^ a)

    B = [0] * n
    d0 = deriv(0)
    for i in range(n):
        for j in range(i + 1, n):
            bit = deriv(0) ^ deriv(1 << i) ^ deriv(1 << j) ^ deriv((1 << i) | (1 << j))
            # For a quadratic, the polar coefficient is the alternating sum.
            # Constant and linear terms cancel in this combination only when the
            # function is quadratic. Derivatives of cubics are quadratic, so this
            # equals the quadratic coefficient of x_i x_j.
            if bit:
                B[i] |= 1 << j
                B[j] |= 1 << i
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, n):
            if (B[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            continue
        B[rank], B[piv] = B[piv], B[rank]
        for r in range(n):
            if r != rank and ((B[r] >> col) & 1):
                B[r] ^= B[rank]
        rank += 1
    (void := d0)
    return rank


def e123_polar_summary(n: int) -> dict:
    dirs = [1 << i for i in range(n)]
    dirs += [3, 7, (1 << n) - 1]
    ranks = [e123_deriv_polar(n, a) for a in dirs if a]
    ranks.sort()
    return {
        "min": ranks[0],
        "med": ranks[len(ranks) // 2],
        "max": ranks[-1],
        "samples": len(ranks),
        "avg": sum(ranks) / len(ranks),
    }


def symmetric_rho_search(q: str, n: int, K: int):
    """Maximize rho over symmetric degree-<=K polynomials with P(0)=1."""
    # Weight histogram of q and of the cube.
    maxw = n
    zeros = [0] * (maxw + 1)
    ones = [0] * (maxw + 1)
    total = [0] * (maxw + 1)
    for w in range(maxw + 1):
        total[w] = comb(n, w)
    for x, bit in enumerate(q):
        w = x.bit_count()
        if bit == "0":
            zeros[w] += 1
        else:
            ones[w] += 1
    signed = [zeros[w] - ones[w] for w in range(maxw + 1)]
    M = 1 << n
    bias_signed = sum(signed) / M

    def eval_coeff(coeff):
        # value by weight
        val = []
        for w in range(maxw + 1):
            v = 0
            for k, c in enumerate(coeff):
                if k <= w:
                    v = (v + c * (comb(w, k) % 3)) % 3
            val.append(v)
        sum_phi = 0
        sum_chi_phi = 0
        for w in range(maxw + 1):
            phi = 0 if val[w] == 0 else 1
            sum_phi += phi * total[w]
            sum_chi_phi += phi * signed[w]
        if sum_phi == 0:
            return -1.0
        mu = sum_phi / M
        e = sum_chi_phi / M
        return abs(e - mu * bias_signed) / mu

    best = -1.0
    best_coeff = [1] + [0] * K
    # Exhaustive for small K; random + coordinate ascent otherwise.
    if K <= 4:
        ranges = [range(3)] * K
        for tail in itertools.product(*ranges):
            coeff = [1, *tail]
            r = eval_coeff(coeff)
            if r > best:
                best = r
                best_coeff = coeff
    else:
        rng = random.Random(1000 + n + K)
        starts = [[1] + [0] * K]
        for _ in range(40):
            starts.append([1] + [rng.randrange(3) for _ in range(K)])
        for coeff in starts:
            coeff = coeff[:]
            cur = eval_coeff(coeff)
            improved = True
            while improved:
                improved = False
                for i in range(1, K + 1):
                    orig = coeff[i]
                    local_best, local_val = cur, orig
                    for v in range(3):
                        coeff[i] = v
                        r = eval_coeff(coeff)
                        if r > local_best + 1e-15:
                            local_best, local_val = r, v
                    coeff[i] = local_val
                    if local_val != orig:
                        cur = local_best
                        improved = True
            if cur > best:
                best = cur
                best_coeff = coeff[:]
    return best, best_coeff, None


def main() -> int:
    compile_engine()
    timer = Timer()
    rows = []
    (ART / "large").mkdir(parents=True, exist_ok=True)
    ns = tuple(int(x) for x in sys.argv[1:]) or (20, 23, 27, 28)
    for n in ns:
        timer.check(20.0)
        q = e123(n)
        o, coeff, P = e123_sym(n)
        (ART / "large" / f"e123_N{n}.coeff").write_text("".join(map(str, coeff)))
        if n >= 27:
            pol = e123_polar_summary(n)
        else:
            pol = polar(q, n, 16)
        meas = measure_sym(q, coeff, n, o, 3)
        if meas["sep_ok"] != 1 or meas["ident_max"] != 0:
            raise RuntimeError(f"large separator/identity failed N={n}: {meas}")
        print(
            f"LARGE sep N={n} o={o} polar={pol['min']}/{pol['med']}/{pol['max']} "
            f"bias={meas['bias']:.6g} mu={meas['mu']:.6g} rho={meas['rho']:.6g} "
            f"maxcorr={meas['max_alpha_corr']:.6g} ident={meas['ident_max']}",
            flush=True,
        )
        hill_rows = []
        for K in (1, 2, 3, o - 1):
            timer.check(12.0)
            if n <= 20:
                rmeta, rP = randmax(q, n, K, 24, seed=3 + K)
                hmeta, hP = hill(q, n, K, 3, 2, seed=9 + K)
                champ = hP if hmeta["rho"] >= rmeta["rho_max"] else rP
                rho = max(hmeta["rho"], rmeta["rho_max"])
                mode = "unrestricted"
                meas_k = measure(q, champ, n, K, 3, 0, 0, seed=1)
                (ART / "large" / f"e123_N{n}_K{K}.p").write_text(champ)
            else:
                rho, coeff_k, _ = symmetric_rho_search(q, n, K)
                rmeta = {"rho_max": rho}
                hmeta = {"rho": rho}
                mode = "symmetric_weight"
                (ART / "large" / f"e123_N{n}_K{K}.coeff").write_text("".join(map(str, coeff_k)))
                if K == o - 1:
                    meas_k = measure_sym(q, coeff_k, n, K, 3)
                else:
                    meas_k = {
                        "sep_ok": 0,
                        "max_alpha_corr": None,
                        "corr_raw": None,
                        "mu": None,
                    }
            hill_rows.append({
                "K": K,
                "mode": mode,
                "rand_rho": rmeta["rho_max"],
                "hill_rho": hmeta["rho"],
                "champ_rho": rho,
                "champ_sep": meas_k["sep_ok"],
                "mu": meas_k["mu"],
                "max_alpha_corr": meas_k["max_alpha_corr"],
                "corr_raw": meas_k["corr_raw"],
            })
            print(
                f"LARGE hill N={n} K={K} mode={mode} rho={rho:.5g} "
                f"maxcorr={meas_k['max_alpha_corr']:.5g} sep={meas_k['sep_ok']}",
                flush=True,
            )
        rows.append({
            "family": "e123",
            "N": n,
            "o": o,
            "coeff": coeff,
            "polar_min": pol["min"],
            "polar_med": pol["med"],
            "polar_max": pol["max"],
            "polar_samples": pol["samples"],
            "bias": meas["bias"],
            "bias_signed": meas["bias_signed"],
            "mu": meas["mu"],
            "rho": meas["rho"],
            "corr_raw": meas["corr_raw"],
            "max_alpha_corr": meas["max_alpha_corr"],
            "ident_max": meas["ident_max"],
            "mass0": meas["mass0"],
            "massK": meas["massK"],
            "sep_ok": meas["sep_ok"],
            "hills": hill_rows,
        })
    tag = "large" if ns == (20, 23, 27, 28) else "large_n" + "_".join(map(str, ns))
    dump_json(ART / f"{tag}.json", {"n_rows": len(rows), "rows": rows, "elapsed_s": timer.elapsed(), "N": list(ns)})
    print(f"LARGE_DONE elapsed={timer.elapsed():.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
