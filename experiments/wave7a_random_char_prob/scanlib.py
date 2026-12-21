"""Shared Wave 7A scan helpers."""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import os
import random
import subprocess
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave7a_engine")
DUALCHECK = Path("/tmp/wave7a_dualcheck")


def compile_engine() -> None:
    subprocess.run(
        [
            "g++",
            "-O3",
            "-std=c++17",
            "-march=native",
            "-fopenmp",
            "-o",
            str(ENGINE),
            str(ROOT / "engine.cpp"),
        ],
        check=True,
    )
    subprocess.run(
        [
            "g++",
            "-O3",
            "-std=c++17",
            "-march=native",
            "-o",
            str(DUALCHECK),
            str(ROOT / "dualcheck.cpp"),
        ],
        check=True,
    )


def parse_kv(line: str) -> dict:
    out = {"raw": line}
    for tok in line.split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = int(v) if v.lstrip("-").isdigit() else v
    return out


def remaining(deadline: float) -> int:
    return max(1, int(deadline - time.time()))


def run_eval(n: int, K: int, qbits: str, timeout: int) -> dict:
    try:
        p = subprocess.run(
            [str(ENGINE), "eval", str(n), str(K)],
            input=qbits,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise TimeoutError(f"eval timeout n={n} K={K}") from exc
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return parse_kv(p.stdout.splitlines()[0])


def origin_degree(n: int, qbits: str, kmax: int, deadline: float) -> int | None:
    last_gt = 0
    for K in range(1, kmax + 1):
        if time.time() > deadline:
            return None
        ev = run_eval(n, K, qbits, remaining(deadline))
        if int(ev["o_gt"]) == 0:
            return K
        last_gt = K
    return last_gt + 1 if last_gt == kmax else None


def run_sweep(n: int, K: int, qbits: str, alphas: list[int], timeout: int) -> list[dict]:
    payload = qbits + "\n" + str(len(alphas)) + "\n" + "\n".join(map(str, alphas)) + "\n"
    try:
        p = subprocess.run(
            [str(ENGINE), "sweep", str(n), str(K)],
            input=payload,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise TimeoutError(f"sweep timeout n={n} K={K} samples={len(alphas)}") from exc
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    rows = []
    for line in p.stdout.splitlines():
        if line.startswith("ROW"):
            rows.append(parse_kv(line))
    if len(rows) != len(alphas):
        raise RuntimeError(f"sweep row mismatch {len(rows)} != {len(alphas)}")
    return rows


def run_solve(n: int, K: int, alpha: int, qbits: str, timeout: int) -> list[int] | None:
    try:
        p = subprocess.run(
            [str(ENGINE), "solve", str(n), str(K), str(alpha)],
            input=qbits,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return None
    if p.returncode != 0:
        return None
    for line in p.stdout.splitlines():
        if line.startswith("COEFF"):
            return [int(x) for x in line.split()[1:]]
    return None


def monomial_count(n: int, K: int) -> int:
    return sum(comb(n, j) for j in range(K + 1))


def sample_weight(n: int, w: int, cap: int, rng: random.Random) -> list[int]:
    total = comb(n, w)
    if total <= cap:
        out = []
        idx = list(range(w))
        if w == 0:
            return [0]
        while True:
            mask = 0
            for i in idx:
                mask |= 1 << i
            out.append(mask)
            t = w - 1
            while t >= 0 and idx[t] == n - w + t:
                t -= 1
            if t < 0:
                break
            idx[t] += 1
            for i in range(t + 1, w):
                idx[i] = idx[i - 1] + 1
        return out
    seen = set()
    out = []
    while len(out) < cap:
        bits = rng.sample(range(n), w)
        mask = 0
        for b in bits:
            mask |= 1 << b
        if mask not in seen:
            seen.add(mask)
            out.append(mask)
    return out


def choose_alphas(n: int, M: int, n_rand: int, seed: int, exhaustive: bool, shell_cap: int):
    rng = random.Random(seed)
    L = 1 << n
    rand = []
    shells = {w: [] for w in range(n + 1)}
    if exhaustive and L <= 4096:
        rand = list(range(L))
        for a in rand:
            shells[a.bit_count()].append(a)
        return rand, shells, True
    # uniform random sample, without replacement when cheap
    if n_rand >= L:
        rand = list(range(L))
    elif L <= 1 << 16 and n_rand * 4 >= L:
        rand = rng.sample(range(L), n_rand)
    else:
        seen = set()
        while len(rand) < n_rand:
            a = rng.randrange(L)
            if a not in seen:
                seen.add(a)
                rand.append(a)
    # dedicated Hamming shells, including exhaustive low weights when cheap
    for w in range(n + 1):
        cap = shell_cap
        if comb(n, w) <= max(shell_cap, 64 if M <= 1600 else 24):
            cap = comb(n, w)
        shells[w] = sample_weight(n, w, cap, rng)
    return rand, shells, False


def median(xs: list[int]) -> float | None:
    if not xs:
        return None
    ys = sorted(xs)
    m = len(ys) // 2
    if len(ys) % 2:
        return float(ys[m])
    return 0.5 * (ys[m - 1] + ys[m])


def summarize_rows(rows: list[dict], rankE: int) -> dict:
    if not rows:
        return {
            "samples": 0,
            "pivots": 0,
            "full": 0,
            "p_pivot": None,
            "p_full": None,
            "delta_min": None,
            "delta_med": None,
            "delta_max": None,
        }
    piv = sum(int(r["pivot"]) for r in rows)
    full = sum(int(r["full"]) for r in rows)
    deltas = [rankE - int(r["rank"]) for r in rows]
    return {
        "samples": len(rows),
        "pivots": piv,
        "full": full,
        "p_pivot": piv / len(rows),
        "p_full": full / len(rows),
        "delta_min": min(deltas),
        "delta_med": median(deltas),
        "delta_max": max(deltas),
    }


def measure_instance(
    name: str,
    qbits: str,
    K: int,
    n_rand: int,
    seed: int,
    deadline: float,
    exhaustive: bool = False,
    shell_cap: int = 16,
    compute_origin: bool = False,
    kmax_origin: int | None = None,
) -> dict:
    n = len(qbits).bit_length() - 1
    t0 = time.time()
    try:
        ev = run_eval(n, K, qbits, remaining(deadline))
    except TimeoutError as exc:
        return {
            "name": name,
            "N": n,
            "K": K,
            "error": str(exc),
        }, None
    rankE = int(ev["rankE"])
    M = int(ev["M"])
    o_gt = int(ev["o_gt"])
    origin = None
    if compute_origin:
        origin = origin_degree(n, qbits, kmax_origin or min(n, K + 3), deadline)
    rand, shells, is_exh = choose_alphas(n, M, n_rand, seed, exhaustive, shell_cap)
    # unique alphas for one engine sweep
    ordered = []
    seen = set()
    for a in rand:
        if a not in seen:
            seen.add(a)
            ordered.append(a)
    for w in range(n + 1):
        for a in shells[w]:
            if a not in seen:
                seen.add(a)
                ordered.append(a)
    if deadline - time.time() < 8:
        return {
            "name": name,
            "N": n,
            "K": K,
            "skipped": "deadline",
            "eval": ev,
        }, None
    try:
        rows = run_sweep(n, K, qbits, ordered, remaining(deadline))
    except TimeoutError as exc:
        return {
            "name": name,
            "N": n,
            "K": K,
            "M": M,
            "rankE": rankE,
            "o_gt": o_gt,
            "error": str(exc),
            "eval": ev,
        }, None
    by_alpha = {int(r["alpha"]): r for r in rows}
    rand_rows = [by_alpha[a] for a in rand]
    rand_sum = summarize_rows(rand_rows, rankE)
    shell_stats = []
    w_min = None
    success_alphas = []
    for w in range(n + 1):
        srows = [by_alpha[a] for a in shells[w]]
        st = summarize_rows(srows, rankE)
        st["weight"] = w
        st["exhaustive_shell"] = len(shells[w]) == comb(n, w)
        shell_stats.append(st)
        for r in srows:
            if int(r["pivot"]):
                success_alphas.append(int(r["alpha"]))
                if w_min is None or w < w_min:
                    w_min = w
    for r in rand_rows:
        if int(r["pivot"]):
            success_alphas.append(int(r["alpha"]))
            w = int(r["wt"])
            if w_min is None or w < w_min:
                w_min = w
    # prefer a successful low-weight alpha for the stored dual
    dual = None
    pick = None
    if success_alphas:
        pick = min(set(success_alphas), key=lambda a: (a.bit_count(), a))
        coeff = None
        if deadline - time.time() >= 8:
            coeff = run_solve(n, K, pick, qbits, remaining(deadline))
        if coeff is not None:
            dual = {
                "name": name,
                "N": n,
                "K": K,
                "alpha": pick,
                "wt": pick.bit_count(),
                "c": coeff,
            }
    rec = {
        "name": name,
        "N": n,
        "K": K,
        "M": M,
        "rankE": rankE,
        "o_gt": o_gt,
        "origin": origin,
        "zeros": int(ev["zeros"]),
        "exhaustive": is_exh,
        "p_rand": rand_sum["p_pivot"],
        "p_full": rand_sum["p_full"],
        "rand": rand_sum,
        "shells": shell_stats,
        "w_min": w_min,
        "n_tested": len(ordered),
        "any_pivot": bool(success_alphas),
        "dual_alpha": pick,
        "seconds": round(time.time() - t0, 3),
        "eval": ev,
    }
    flag = "CERT" if rec["any_pivot"] else "NOCERT"
    print(
        f"{name:22s} K={K} M={M} rankE={rankE} o_gt={o_gt} "
        f"p_rand={rec['p_rand']} p_full={rec['p_full']} w_min={w_min} "
        f"exh={int(is_exh)} n={len(ordered)} {flag} t={rec['seconds']:.1f}s",
        flush=True,
    )
    return rec, dual


def write_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2) + "\n")


def set_omp() -> None:
    os.environ.setdefault("OMP_NUM_THREADS", "4")
