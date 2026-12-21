#!/usr/bin/env python3
"""Independent Wave 8B verifier.

Rebuilds reference polynomials, recomputes Walsh moments and one obstruction
from the definition, rejects tampering, rechecks the stored kill row, and
runs the BBR and b-sum gates. Does not import the scan drivers.
"""
from __future__ import annotations

from math import comb, log2
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    e123,
    e_k_mod3,
    load_family,
    monomials_upto,
    qhash,
    weight_mod,
)

ENGINE = Path("/tmp/wave8b_engine")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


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


def run_engine(args, qbits=None, extra="", timeout=60) -> str:
    payload = ""
    if qbits is not None:
        payload = qbits + "\n" + extra
    p = subprocess.run(
        [str(ENGINE), *map(str, args)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    require(p.returncode == 0, f"engine {args} rc={p.returncode} {p.stderr} {p.stdout}")
    return p.stdout


def parse_kv(line: str) -> dict:
    out = {}
    for tok in line.split():
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if v.lstrip("-").isdigit():
            out[k] = int(v)
        else:
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


def walsh_moment(q: str, U: int, alpha: int) -> int:
    acc = 0
    for x, bit in enumerate(q):
        if x == 0 or bit == "1":
            continue
        if (x & U) != U:
            continue
        acc += -1 if (x & alpha).bit_count() & 1 else 1
    return acc % 3


def check_obstruction_python(q: str, K: int, alpha: int, coeff: list[int]) -> None:
    n = len(q).bit_length() - 1
    cols = monomials_upto(n, K)
    require(len(coeff) == len(cols), "obstruction length")
    require(coeff[0] % 3 == 1, "obstruction constant")
    index = {mask: i for i, mask in enumerate(cols)}
    mom = [0] * len(cols)
    for x, bit in enumerate(q):
        if x == 0 or bit == "1":
            continue
        bits_on = [i for i in range(n) if (x >> i) & 1]
        val = coeff[0] % 3
        active = [0]
        stack = [(0, 0, 0)]
        while stack:
            start, mask, pc = stack.pop()
            if mask:
                idx = index.get(mask)
                if idx is not None:
                    val = (val + coeff[idx]) % 3
                    active.append(idx)
            if pc == K:
                continue
            for b in range(start, len(bits_on)):
                stack.append((b + 1, mask | (1 << bits_on[b]), pc + 1))
        w = 2 if (x & alpha).bit_count() & 1 else 1
        mu = (w * val) % 3
        for idx in active:
            mom[idx] = (mom[idx] + mu) % 3
    require(all(v == 0 for v in mom), "G f is not zero")


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def origin_gt(q: str, K: int) -> bool:
    n = len(q).bit_length() - 1
    out = run_engine(["eval", n, K], q, timeout=30)
    return "o_gt=1" in out


def parse_frow(raw: str) -> tuple[int, list[int]]:
    parts = raw.split()
    alpha = int(parts[1].split("=", 1)[1])
    coeff = [int(x) for x in parts[4:]]
    return alpha, coeff


def main() -> int:
    compile_engine()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    part1 = json.loads((ART / "part1.json").read_text())
    part2 = json.loads((ART / "part2.json").read_text())
    require(part1["n_rows"] == 64, "part1 row count")
    ok()
    require(part2["n_rows"] == 88, "part2 row count")
    ok()
    require(part2["verdict"].startswith("KILL:"), "missing kill verdict")
    ok()

    rebuilt = {
        ("rand_cubic", 14): load_family("rand_cubic", 14),
        ("rand_cubic", 16): load_family("rand_cubic", 16),
        ("lowcube", 14): load_family("lowcube", 14),
        ("dickson", 12): load_family("dickson", 12),
        ("e2", 12): load_family("e2", 12),
        ("e123", 12): load_family("e123", 12),
        ("gl_cubic", 12): load_family("gl_cubic", 12),
        ("bsum", 12): load_family("bsum", 12),
    }
    expect = {
        ("rand_cubic", 16): "94e5eebd602d715a",
        ("lowcube", 14): "0f77afa615070c50",
    }
    for key, q in rebuilt.items():
        require(q[0] == "0", f"q(0) {key}")
        if key in expect:
            require(qhash(q) == expect[key], f"hash mismatch {key}")
        stored = part1["hashes"].get(f"{key[0]}_N{key[1]}")
        if stored:
            require(stored == qhash(q), f"stored hash mismatch {key}")
        ok()

    # Independent Walsh moment versus the engine, on three masks.
    q = load_family("dickson", 12)
    for U, alpha in ((0, 0), (1, 7), (3, 21), (15, 100)):
        py = walsh_moment(q, U, alpha)
        eng = parse_kv(run_engine(["moment", 12, U, alpha], q).splitlines()[0])
        require(eng["W"] == py, f"moment mismatch U={U} alpha={alpha}")
        ok()

    # Bias / analytic rank of Dickson is exactly N/2.
    q8 = load_family("dickson", 8)
    s = sum(1 if bit == "0" else -1 for bit in q8)
    require(abs(s) == 16, "dickson N=8 bias numerator")
    require(abs(-log2(abs(s) / 256) - 4.0) < 1e-12, "dickson N=8 arank")
    ok()

    # Wave 7A exact density on Dickson N=8, K=3.
    pr = parse_kv(run_engine(["prand", 8, 3, 0, 1], q8).splitlines()[0])
    require(pr["samples"] == 256 and pr["pivots"] == 194, "dickson N=8 p_rand")
    ok()

    # Stored Part 1 controls.
    rows1 = {(r["family"], r["N"], r["K"]): r for r in part1["rows"]}
    e123_row = rows1[("e123", 12, 2)]
    require(abs(e123_row["p_rand"] - 3938 / 4096) < 1e-7, "e123 N=12 K=2 p_rand")
    ok()
    e2_row = rows1[("e2", 12, 3)]
    require(abs(e2_row["p_rand"] - 1665 / 4096) < 1e-7, "e2 N=12 K=3 p_rand")
    ok()
    for r in part1["rows"]:
        if r["o_gt"] == 0:
            require(r["p_rand"] == 0.0, f"pivot survived o<=K {r['family']} N={r['N']} K={r['K']}")
        require(0.0 <= r["tv_max"] <= 1.0, "tv_max range")
        require(r["rankE"] <= r["M"], "rankE overflow")
    ok()

    rand10 = rows1[("rand_cubic", 10, 2)]["tv_mean"]
    rand16 = rows1[("rand_cubic", 16, 2)]["tv_mean"]
    require(rand16 < rand10, "random cubic tv_mean did not drop")
    ok()
    dick16 = rows1[("dickson", 16, 2)]
    require(dick16["arank"] == 8.0 and dick16["tv_mean"] > 0.4, "dickson high-rank Walsh bias")
    ok()

    # Exact kill row: Dickson N=12, K=2, unique-kernel degree.
    rows2 = {(r["family"], r["N"], r["K"]): r for r in part2["rows"]}
    kill = rows2[("dickson", 12, 2)]
    require(kill["o_gt"] == 1 and kill["exhaustive"] == 1 and kill["vacuous"] == 0, "kill row hypotheses")
    require(kill["dmin"] > kill["K"] and kill["dmin_ker1"] > kill["K"], "dickson D_min")
    ok()
    replay = parse_kv(run_engine(["failscan", 12, 2, 0, 1, 0], load_family("dickson", 12), timeout=60).splitlines()[0])
    for key in ("fail", "ker1", "rankF", "deg1F", "dmin", "dmin_ker1", "vacuous"):
        require(replay[key] == kill[key], f"failscan replay mismatch {key}")
    ok()

    rand_kill = rows2[("rand_cubic", 12, 2)]
    require(rand_kill["dmin_ker1"] > 2 and rand_kill["rankF"] == rand_kill["M"], "random cubic kill/rank")
    require(rand_kill["fail"] > rand_kill["M"], "random cubic failing set exceeds M")
    ok()

    # Unique-kernel kill exists, and at least one exact o>K row has D_min > K.
    unique_kills = [
        r
        for r in part2["rows"]
        if r["o_gt"] == 1
        and r["exhaustive"] == 1
        and r["vacuous"] == 0
        and r["ker1"] == r["fail"]
        and r["fail"] > 0
        and r["dmin_ker1"] > r["K"]
    ]
    require(len(unique_kills) >= 8, f"too few unique-kernel kills {len(unique_kills)}")
    ok()

    dumps = part2["dumps"]
    require(dumps, "no stored obstructions")
    victim = dumps[0]
    alpha, coeff = parse_frow(victim["raw"])
    qv = load_family(victim["family"], victim["N"])
    check_obstruction_python(qv, victim["K"], alpha, coeff)
    ok()
    eng = run_engine(
        ["checkf", victim["N"], victim["K"], alpha],
        qv,
        extra=" ".join(map(str, coeff)) + "\n",
    )
    require("ok=1" in eng, "engine rejected stored obstruction")
    ok()

    bad = list(coeff)
    bad[0] = (bad[0] + 1) % 3
    rejected = False
    try:
        check_obstruction_python(qv, victim["K"], alpha, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered obstruction accepted")
    ok()

    # e1+e2+e3 N=12 K=2 unweighted obstruction is the Wave 7B slice 1-x_0.
    e123_dump = next(d for d in dumps if d["family"] == "e123" and d["N"] == 12 and d["K"] == 2)
    alpha, coeff = parse_frow(e123_dump["raw"])
    require(alpha == 0 and coeff[0] == 1 and coeff[1] == 2 and all(c == 0 for c in coeff[2:]), "e123 slice")
    check_obstruction_python(load_family("e123", 12), 2, 0, coeff)
    ok()

    deg = symmetric_separator(23, [1, 2, 1, 2, 1, 2])
    require(deg <= 5 <= 6, "BBR separator")
    rejected = False
    try:
        symmetric_separator(23, [0, 2, 1, 2, 1, 2])
    except AssertionError:
        rejected = True
    require(rejected, "tampered BBR separator accepted")
    ok()

    for n in (6, 8, 9, 10, 12):
        q = weight_mod(n, 3)
        K = n // 3 - 1
        if K < 0:
            ok()
            continue
        require(origin_gt(q, K), f"B_SUM N={n} admitted degree {K}")
        ok()

    print(f"VERIFIED {verified}/{claimed}", flush=True)
    print("TAMPER_REJECTED", flush=True)
    print("BBR_SANITY_OK", flush=True)
    print("B_SUM_GATE_OK", flush=True)
    report = {
        "verified": verified,
        "claimed": claimed,
        "unique_kills": len(unique_kills),
        "part1_rows": part1["n_rows"],
        "part2_rows": part2["n_rows"],
        "verdict": part2["verdict"],
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
