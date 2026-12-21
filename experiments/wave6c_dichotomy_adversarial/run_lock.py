#!/usr/bin/env python3
"""Lock Wave 6C tables: full-cube baseline, dichotomy map, short adversarial search."""
from __future__ import annotations

import json
import math
import subprocess
import time
from math import comb
from pathlib import Path

from families import ART, e123, random_poly, spectrum

ROOT = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave6c_engine")
T0 = time.time()
DEADLINE = T0 + 170


def left() -> float:
    return DEADLINE - time.time()


def compile_engine() -> None:
    src = ROOT / "engine.cpp"
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-march=native", "-fopenmp", str(src), "-o", str(ENGINE)]
    )


def write_q(name: str, bits: str) -> Path:
    path = Path("/tmp") / f"wave6c_{name}.q"
    path.write_text(bits)
    return path


def run_engine(args: list[str], timeout: float) -> str:
    proc = subprocess.run(
        [str(ENGINE), *args], capture_output=True, text=True, timeout=max(1.0, timeout)
    )
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr[-400:] or proc.stdout[-400:])
    return proc.stdout.strip()


def parse_kv(line: str) -> dict[str, str]:
    parts = line.split()
    out = {"tag": parts[0]}
    i = 1
    while i + 1 < len(parts):
        out[parts[i]] = parts[i + 1]
        i += 2
    return out


def M_of(n: int, k: int) -> int:
    return sum(comb(n, j) for j in range(min(k, n) + 1))


def fullcube_row(n: int, k: int) -> dict:
    m = M_of(n, k)
    if k >= n:
        rank_e = (1 << n) - 1
        return {
            "N": n,
            "K": k,
            "M": m,
            "rankE": rank_e,
            "rankG": rank_e,
            "Delta": 0,
            "det": 0,
            "singular": True,
        }
    sign = 1 if n % 2 == 0 else 2
    sing = (m % 3) == sign
    base = 1 if (n * m) % 2 == 0 else 2
    factor = (1 - sign * (m % 3)) % 3
    det = (base * factor) % 3
    rank_g = m - 1 if sing else m
    return {
        "N": n,
        "K": k,
        "M": m,
        "rankE": m,
        "rankG": rank_g,
        "Delta": 1 if sing else 0,
        "det": det,
        "singular": sing,
    }


def k_budget(n: int) -> int:
    # Exact Gram ranks stay inside the remaining wall clock.
    if n <= 14:
        return 6
    if n == 16:
        return 5
    if n == 18:
        return 4
    return 3


def bias_of(bits: str, n: int, path: Path) -> dict:
    line = run_engine(["bias", str(n), str(path)], 20)
    # format: BIAS num den MAXDER num den ZEROS z
    parts = line.split()
    num = int(parts[1])
    den = int(parts[2])
    maxder = int(parts[4])
    zeros = int(parts[7])
    bias = num / den
    arank = None if num == 0 else -math.log2(bias)
    der_bias = maxder / den
    der_arank = None if maxder == 0 else -math.log2(der_bias)
    return {
        "bias_num": num,
        "bias_den": den,
        "bias": bias,
        "arank": arank,
        "maxder_num": maxder,
        "maxder_bias": der_bias,
        "maxder_arank": der_arank,
        "zeros": zeros,
    }


def origin_of(n: int, path: Path, kmax: int) -> tuple[int | None, str | None]:
    try:
        line = run_engine(["origin", str(n), str(path), str(kmax)], min(25, max(2, left() - 5)))
    except (subprocess.TimeoutExpired, RuntimeError):
        return None, None
    o = int(line.split()[1])
    sep_path = Path(str(path) + ".sep")
    sep = sep_path.read_text() if sep_path.exists() and o <= kmax else None
    return o, sep


def gram_of(n: int, k: int, path: Path) -> dict | None:
    try:
        line = run_engine(["gram", str(n), str(k), str(path)], min(30, max(2, left() - 3)))
    except (subprocess.TimeoutExpired, RuntimeError):
        return None
    kv = parse_kv(line)
    return {
        "M": int(kv["M"]),
        "rankE": int(kv["rankE"]),
        "rankG": int(kv["rankG"]),
        "Delta": int(kv["Delta"]),
        "sep": int(kv["sep"]),
    }


def anf_degree(bits: str) -> int:
    n = len(bits).bit_length() - 1
    a = [int(c) for c in bits]
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] ^= a[m ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def main() -> None:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()

    # Full-cube baseline, closed form, plus engine checks where M is small.
    full_rows = []
    checks = []
    zero_cache = {}
    for n in range(8, 33):
        for k in range(1, 9):
            row = fullcube_row(n, k)
            full_rows.append(row)
            if n <= 12 and row["M"] <= 800 and left() > 20:
                if n not in zero_cache:
                    zero_cache[n] = write_q(f"full{n}", "0" * (1 << n))
                got = gram_of(n, k, zero_cache[n])
                ok = (
                    got is not None
                    and got["rankE"] == row["rankE"]
                    and got["rankG"] == row["rankG"]
                    and got["Delta"] == row["Delta"]
                )
                checks.append({"N": n, "K": k, "ok": ok, "engine": got})
                if not ok:
                    raise SystemExit(f"fullcube engine mismatch N={n} K={k} {got} vs {row}")
    (ART / "fullcube.json").write_text(json.dumps({"rows": full_rows, "engine_checks": checks}, indent=2))
    with (ART / "fullcube.tsv").open("w") as f:
        f.write("N\tK\tM\trankE\trankG\tDelta\tdet\n")
        for r in full_rows:
            f.write(f"{r['N']}\t{r['K']}\t{r['M']}\t{r['rankE']}\t{r['rankG']}\t{r['Delta']}\t{r['det']}\n")

    # Dichotomy map.
    dicho = []
    for n in (12, 14, 16, 18, 20):
        if left() < 25:
            break
        kmax_gram = k_budget(n)
        for name, deg, bits in spectrum(n):
            if left() < 18:
                break
            if bits[0] != "0" or len(bits) != (1 << n):
                raise SystemExit(f"bad family {name} N={n}")
            path = write_q(f"{name}_{n}", bits)
            b = bias_of(bits, n, path)
            kmax_o = 8 if n <= 16 else 6
            o, sep = origin_of(n, path, kmax_o)
            grams = {}
            for k in range(1, kmax_gram + 1):
                if left() < 12:
                    break
                # Skip very large monomial spaces.
                if M_of(n, k) > 7000:
                    continue
                g = gram_of(n, k, path)
                if g:
                    grams[str(k)] = g
            rec = {
                "family": name,
                "degree": deg,
                "N": n,
                "anf_degree": anf_degree(bits),
                "origin": o,
                "origin_kmax": kmax_o,
                **b,
                "grams": grams,
            }
            if sep and o is not None and o <= 6:
                sep_name = f"sep_{name}_{n}.f3"
                (ART / sep_name).write_text(sep)
                rec["separator"] = sep_name
            dicho.append(rec)
            ar = "inf" if b["arank"] is None else f"{b['arank']:.3f}"
            print(
                f"DICHO {name:16s} d={deg} N={n:2d} o={o} bias={b['bias_num']}/{b['bias_den']} ar={ar} grams={len(grams)}",
                flush=True,
            )
    (ART / "dichotomy.json").write_text(json.dumps(dicho, indent=2))

    # Short adversarial search at N=14, degree 3: minimize origin, maximize Delta at K=3.
    adv = {"min_origin": None, "max_delta": None, "trials": []}
    n = 14
    e_bits = e123(n)
    e_path = write_q("adv_e123", e_bits)
    e_o, _ = origin_of(n, e_path, 6)
    e_g = gram_of(n, 3, e_path)
    adv["e123_N14"] = {"origin": e_o, "gramK3": e_g}

    best_o = e_o if e_o is not None else 99
    best_o_bits = e_bits
    best_delta = -1
    best_delta_bits = None
    best_delta_o = None

    seeds = list(range(6))
    for seed in seeds:
        if left() < 20:
            break
        bits = random_poly(n, 3, 9000 + seed)
        # one coordinate-flip local step from the seed, plus the seed itself
        candidates = [bits]
        # flip a single cubic monomial via truth-table rebuild is expensive; mutate by XOR of a random cubic monomial evaluation
        mut = list(bits)
        # evaluate monomial x0 x1 x2 and flip it
        for x in range(1 << n):
            if (x & 1) and (x & 2) and (x & 4):
                mut[x] = "1" if mut[x] == "0" else "0"
        mut[0] = "0"
        candidates.append("".join(mut))
        for ci, cand in enumerate(candidates):
            if left() < 16:
                break
            path = write_q(f"adv_{seed}_{ci}", cand)
            o, sep = origin_of(n, path, 6)
            g = gram_of(n, 3, path)
            bnum = bias_of(cand, n, path)
            trial = {
                "seed": seed,
                "mut": ci,
                "origin": o,
                "DeltaK3": None if g is None else g["Delta"],
                "rankE": None if g is None else g["rankE"],
                "rankG": None if g is None else g["rankG"],
                "bias_num": bnum["bias_num"],
                "arank": bnum["arank"],
            }
            adv["trials"].append(trial)
            if o is not None and o < best_o:
                best_o = o
                best_o_bits = cand
                if sep:
                    (ART / "adv_min_origin.sep").write_text(sep)
            if (
                g is not None
                and o is not None
                and o > 3
                and g["Delta"] > best_delta
            ):
                best_delta = g["Delta"]
                best_delta_bits = cand
                best_delta_o = o
            print(f"ADV seed={seed} mut={ci} o={o} Delta={trial['DeltaK3']} ar={bnum['arank']}", flush=True)

    # Also score e123 and the symmetric baseline already known to be small-origin.
    adv["min_origin"] = {
        "origin": best_o,
        "beats_e123": e_o is not None and best_o < e_o,
        "q": best_o_bits,
    }
    adv["max_delta"] = {
        "DeltaK3": best_delta,
        "origin": best_delta_o,
        "q": best_delta_bits,
    }
    (ART / "adversarial.json").write_text(json.dumps(adv, indent=2))
    if best_delta_bits:
        (ART / "adv_max_delta.bits").write_text(best_delta_bits)
    (ART / "adv_min_origin.bits").write_text(best_o_bits)
    print(f"LOCK_DONE elapsed={time.time()-T0:.1f} dicho={len(dicho)} trials={len(adv['trials'])}", flush=True)


if __name__ == "__main__":
    main()
