"""Constructive non-subcube duals and follow-up Route A/B/C / Muse checks."""
from __future__ import annotations

from pathlib import Path
import json
import random
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/strike8_engine")
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    bbr_layer,
    bits,
    cyclic_consecutive_cubic,
    dickson,
    e123,
    e1234,
    e123_plus_monomial,
    elliptic,
    even_weights,
    random_poly,
)
from verify import check_dual_with_tamper, check_separator_with_tamper  # noqa: E402


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def run_engine(args, qbits, timeout=180):
    signal.alarm(timeout)
    try:
        p = subprocess.run(
            [str(ENGINE), *args],
            input=qbits,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
    finally:
        signal.alarm(0)
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return p.stdout


def origin_and_sep(q):
    n = len(q).bit_length() - 1
    out = run_engine(["origin", str(n)], bits(q)).splitlines()
    o = int(out[0].split()[0])
    sep = [int(c) for c in out[1].strip()]
    return o, sep


def can_separate(q, K):
    n = len(q).bit_length() - 1
    return run_engine(["can", str(n), str(K)], bits(q)).strip() == "1"


def cube_dim(q):
    n = len(q).bit_length() - 1
    L = 1 << n
    full = [False] * L
    full[0] = True
    best = 0
    for m in range(1, L):
        ok = q[m] == 0
        if ok:
            mm = m
            while mm and ok:
                b = mm & -mm
                if not full[m ^ b]:
                    ok = False
                mm ^= b
        full[m] = ok
        if ok:
            best = max(best, m.bit_count())
    return best


def elliptic_two_face_dual(r: int) -> dict[int, int]:
    """Parity on Face A, negative parity on Face B. See README."""
    free = [2 * i for i in range(1, r - 1)]
    an0, an1 = 2 * r - 2, 2 * r - 1
    mu: dict[int, int] = {}
    for mask_free in range(1 << len(free)):
        base = 0
        for j, b in enumerate(free):
            if mask_free >> j & 1:
                base |= 1 << b
        for sw in (0, 1, 2):
            x = base | sw
            mu[x] = 2 if (x.bit_count() & 1) else 1
    for mask_free in range(1 << len(free)):
        base = 0b11
        for j, b in enumerate(free):
            if mask_free >> j & 1:
                base |= 1 << b
        for an in (1, 2, 3):
            x = base
            if an & 1:
                x |= 1 << an0
            if an & 2:
                x |= 1 << an1
            mu[x] = 1 if (x.bit_count() & 1) else 2
    return mu


def apply_linear(q, n, rows):
    out = [0] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, row in enumerate(rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[x] = q[y]
    return out


def random_gl(n, seed):
    rng = random.Random(seed)
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        basis = []
        ok = True
        for v in rows:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                ok = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if ok:
            return rows


def f3_anf_degree(values):
    a = [v % 3 for v in values]
    n = len(values).bit_length() - 1
    N = 1 << n
    b = 1
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] = (a[x] - a[x - b]) % 3
        b *= 2
    deg = 0
    for mask, c in enumerate(a):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def route_b_fixed(q, o):
    n = len(q).bit_length() - 1
    N = 1 << n
    indicator = [1 - v for v in q]
    best = -1
    trials = []

    def moments_zero(mu, k):
        from itertools import combinations

        if sum(mu) % 3:
            return False
        for d in range(1, k + 1):
            for comb in combinations(range(n), d):
                m = 0
                for i in comb:
                    m |= 1 << i
                s = 0
                for x in range(N):
                    if mu[x] and (x & m) == m:
                        s += mu[x]
                if s % 3:
                    return False
        return True

    candidates = {
        "g=1": [1] * N,
        "g=1+x0": [1 + (x & 1) for x in range(N)],
        "g=2^wt": [2 if (x.bit_count() & 1) else 1 for x in range(N)],
        "g=even": [1 if x.bit_count() % 2 == 0 else 0 for x in range(N)],
    }
    rng = random.Random(8)
    for t in range(4):
        vals = []
        for x in range(N):
            s = 1 + rng.randrange(3) * (x & 1) + rng.randrange(3) * ((x >> 1) & 1)
            if n >= 2:
                s += rng.randrange(3) * ((x & 1) & ((x >> 1) & 1))
            vals.append(s % 3)
        candidates[f"rand_deg2_{t}"] = vals

    for label, g in candidates.items():
        mu = [(indicator[x] * g[x]) % 3 for x in range(N)]
        max_k = -1
        if mu[0] % 3:
            for k in range(0, min(o, 6)):
                if moments_zero(mu, k):
                    max_k = k
                else:
                    break
        trials.append({"g": label, "mu0": mu[0], "max_k": max_k, "supp": sum(1 for v in mu if v)})
        best = max(best, max_k)
    return {
        "indicator_f3_degree": f3_anf_degree(indicator),
        "best_k": best,
        "matches_o_minus_1": best >= o - 1,
        "trials": trials,
    }


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    ART.mkdir(parents=True, exist_ok=True)
    (ART / "duals").mkdir(exist_ok=True)
    if not ENGINE.exists():
        subprocess.check_call(
            ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")]
        )

    constructed = []
    print("=== constructed elliptic two-face duals ===", flush=True)
    for r in range(2, 7):
        q = elliptic(r)
        o, sep = origin_and_sep(q)
        check_separator_with_tamper(q, sep, o)
        mu = elliptic_two_face_dual(r)
        supp = sorted(mu.items())
        check_dual_with_tamper(q, supp, o - 1)
        path = ART / "duals" / f"elliptic_r{r}_twoface.dual"
        with path.open("w") as f:
            f.write(f"DUAL {len(supp)}\n")
            for x, w in supp:
                f.write(f"{x} {w}\n")
        rec = {
            "r": r,
            "N": 2 * r,
            "o": o,
            "cube": cube_dim(q),
            "support": len(supp),
            "certified_k": o - 1,
            "beats_cube": (o - 1) >= cube_dim(q),
        }
        constructed.append(rec)
        print(rec, flush=True)
    (ART / "constructed_elliptic.json").write_text(json.dumps(constructed, indent=2) + "\n")

    print("=== GL twists ===", flush=True)
    twists = []
    for kind, q0 in (("elliptic_r4", elliptic(4)), ("dickson_r4", dickson(4))):
        for seed in range(6):
            rows = random_gl(8, 10 + seed if kind.startswith("ell") else 20 + seed)
            qt = apply_linear(q0, 8, rows)
            o, sep = origin_and_sep(qt)
            check_separator_with_tamper(qt, sep, o)
            twists.append(
                {
                    "kind": kind,
                    "seed": seed,
                    "o": o,
                    "cube": cube_dim(qt),
                    "gap": o - cube_dim(qt),
                }
            )
            print(twists[-1], flush=True)
    (ART / "gl_twists.json").write_text(json.dumps(twists, indent=2) + "\n")

    print("=== Route B fixed ===", flush=True)
    b_rows = []
    table = json.loads((ART / "origin_table.json").read_text())
    catalog = {row["name"]: [1 if c == "1" else 0 for c in row["qbits"]] for row in table}
    for name, q in catalog.items():
        n = len(q).bit_length() - 1
        if n > 12:
            continue
        o = next(r["o"] for r in table if r["name"] == name)
        rec = route_b_fixed(q, o)
        rec["name"] = name
        rec["o"] = o
        b_rows.append(rec)
        print(f"B {name} deg1Z={rec['indicator_f3_degree']} best_k={rec['best_k']} match={rec['matches_o_minus_1']}", flush=True)
    (ART / "route_b.json").write_text(json.dumps(b_rows, indent=2) + "\n")

    print("=== Route C ===", flush=True)
    c_rows = []
    jobs = []
    for n, nrand in ((16, 12), (18, 6), (20, 3)):
        jobs.append((f"e123_N{n}", e123(n), 3))
        jobs.append((f"e1234_N{n}", e1234(n), 4))
        jobs.append((f"bbr_mod8_N{n}", bbr_layer(n, 3), 7))
        jobs.append((f"cyclic_N{n}", cyclic_consecutive_cubic(n), 3))
        jobs.append((f"e123_flip_N{n}", e123_plus_monomial(n, 0b111), 3))
        for s in range(nrand):
            jobs.append((f"rand_cubic_N{n}_s{s}", random_poly(n, 3, 3000 + 31 * n + s), 3))
            jobs.append((f"rand_quartic_N{n}_s{s}", random_poly(n, 4, 4000 + 37 * n + s), 4))
    for name, q, deg in jobs:
        n = len(q).bit_length() - 1
        t0 = time.time()
        le2 = can_separate(q, 2)
        le3 = can_separate(q, 3)
        exact = None
        if n <= 16 and not name.startswith("rand_"):
            exact, sep = origin_and_sep(q)
            check_separator_with_tamper(q, sep, exact)
        elif n <= 16 and le3:
            exact, sep = origin_and_sep(q)
            check_separator_with_tamper(q, sep, exact)
        rec = {
            "name": name,
            "N": n,
            "deg": deg,
            "zeros": sum(1 for v in q if v == 0),
            "o_le_2": le2,
            "o_le_3": le3,
            "exact_o": exact,
            "secs": round(time.time() - t0, 3),
        }
        c_rows.append(rec)
        print(f"C {name} le2={le2} le3={le3} exact={exact} t={rec['secs']}", flush=True)
    (ART / "route_c.json").write_text(json.dumps(c_rows, indent=2) + "\n")

    print("=== Muse sanity: BBR / e123 / random / elliptic ===", flush=True)
    # Folding exact derivative duals was measured separately; record the
    # two-face dual against BBR so a quadratic construction cannot kill BBR.
    sanity = []
    for name, q, d in (
        ("e123_N8", e123(8), 3),
        ("e123_N10", e123(10), 3),
        ("e123_N16", e123(16), 3),
        ("bbr_mod8_N8", bbr_layer(8, 3), 7),
        ("bbr_mod8_N16", bbr_layer(16, 3), 7),
        ("rand_cubic_N8", random_poly(8, 3, 20261220), 3),
        ("elliptic_r4", elliptic(4), 2),
        ("even_N8", even_weights(8), 1),
    ):
        o, sep = origin_and_sep(q)
        # linear partner gate: if every nonzero zero has weight not divisible by 3,
        # b = sum x_i is a partner and o <= 2.
        linear_partner = all((x.bit_count() % 3) != 0 for x, v in enumerate(q) if v == 0 and x)
        rec = {
            "name": name,
            "o": o,
            "d": d,
            "linear_partner": linear_partner,
            "bbr_gate_ok": (not linear_partner) or o <= 2,
            "o_le_2d": o <= 2 * d,
        }
        sanity.append(rec)
        print(rec, flush=True)
    (ART / "sanity.json").write_text(json.dumps(sanity, indent=2) + "\n")
    print("DONE", flush=True)


if __name__ == "__main__":
    main()
