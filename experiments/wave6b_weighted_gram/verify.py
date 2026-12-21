#!/usr/bin/env python3
"""Independent Wave 6B verifier. Does not import the scan driver.

Rebuilds reference cubics, recomputes selected Gram entries and dual moments
from the definition, rejects tampering, and rechecks the BBR and b-sum gates.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    bits,
    dickson,
    e123,
    e_k_mod3,
    elliptic,
    gl_cubic,
    hillclimb_low_cube,
    qhash,
    random_poly,
    weight_mod,
)

ENGINE = Path("/tmp/wave6b_engine")
DUALCHECK = Path("/tmp/wave6b_dualcheck")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def compile_engine():
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-o", str(DUALCHECK), str(ROOT / "dualcheck.cpp")],
        check=True,
    )


def monomials(n, K):
    cols = [0]
    for d in range(1, K + 1):
        for m in range(1, 1 << n):
            if m.bit_count() == d:
                cols.append(m)
    return cols


def weight(kind, alpha, x):
    if kind == "unw":
        return 1
    if kind == "parity":
        return 2 if x.bit_count() & 1 else 1
    if kind == "char":
        return 2 if (x & alpha).bit_count() & 1 else 1
    raise ValueError(kind)


def gram_entry(q, S, T, kind, alpha):
    U = S | T
    acc = 0
    for x, v in enumerate(q):
        if v or x == 0:
            continue
        if (x & U) == U:
            acc += weight(kind, alpha, x)
    return acc % 3


def check_dual(q, K, kind, alpha, c):
    n = len(q).bit_length() - 1
    cols = monomials(n, K)
    require(len(c) == len(cols), "coefficient length")
    index = {mask: i for i, mask in enumerate(cols)}
    mom = [0] * len(cols)
    total = 0
    for x, v in enumerate(q):
        if v or x == 0:
            continue
        bits_on = [i for i in range(n) if (x >> i) & 1]
        Q = 0
        active = []
        # constant
        Q = (Q + c[0]) % 3
        active.append(0)
        limit_bits = len(bits_on)
        # enumerate submasks of weight <= K
        stack = [(0, 0, 0)]
        while stack:
            start, mask, pc = stack.pop()
            if mask:
                idx = index.get(mask)
                if idx is not None:
                    Q = (Q + c[idx]) % 3
                    active.append(idx)
            if pc == K:
                continue
            for b in range(start, limit_bits):
                stack.append((b + 1, mask | (1 << bits_on[b]), pc + 1))
        mu = (weight(kind, alpha, x) * Q) % 3
        total = (total + mu) % 3
        for idx in active:
            mom[idx] = (mom[idx] + mu) % 3
    require(total != 0, "dual constant moment vanished")
    require(all(v == 0 for v in mom[1:]), "dual nonconstant moment survived")
    require(mom[0] == total, "constant moment mismatch")
    return total


def engine_entry(n, K, S, T, kind, alpha, q):
    p = subprocess.run(
        [str(ENGINE), "entry", str(n), str(K), str(S), str(T), kind, str(alpha)],
        input=bits(q),
        text=True,
        capture_output=True,
        timeout=30,
    )
    require(p.returncode == 0, p.stderr)
    return int(p.stdout.split()[1])


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def exact_o_weight3(n):
    q = weight_mod(n, 3)
    for K in range(1, min(n, 6) + 1):
        p = subprocess.run(
            [str(ENGINE), "eval", str(n), str(K)],
            input=bits(q),
            text=True,
            capture_output=True,
            timeout=30,
        )
        require(p.returncode == 0, p.stderr)
        if "o_gt=0" in p.stdout:
            return K
    return min(n, 6) + 1


def main():
    compile_engine()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    instances = {r["name"]: r for r in json.loads((ART / "instances.json").read_text())}
    rebuilt = {
        "lowcube_cubic_N14": hillclimb_low_cube(14, 9011, 12),
        "gl_cubic_N12": gl_cubic(12),
        "rand_cubic_N14": random_poly(14, 3, 20261221),
        "elliptic_r4": elliptic(4),
        "dickson_r4": dickson(4),
        "e123_N14": e123(14),
        "e123_N23": e123(23),
    }
    for name, q in rebuilt.items():
        require(qhash(q) == instances[name]["qhash"], f"hash mismatch {name}")
        ok()

    # Independent Gram entries against the engine, including a weighted entry.
    q = elliptic(4)
    for S, T, kind, alpha in ((0, 0, "unw", 0), (1, 2, "unw", 0), (3, 5, "parity", 0), (1, 1, "char", 7)):
        mine = gram_entry(q, S, T, kind, alpha)
        theirs = engine_entry(8, 3, S, T, kind, alpha, q)
        require(mine == theirs, f"entry mismatch {S,T,kind,alpha}: {mine}!={theirs}")
        ok()

    core = json.loads((ART / "core.json").read_text())
    # Every finished core row with o>K must carry at least one pivot certificate,
    # and every row with o<=K must have unweighted pivot 0.
    finished = 0
    for row in core["results"]:
        if "summary" not in row:
            continue
        finished += 1
        s = row["summary"]
        if s["o_gt"]:
            require(s["any_pivot"], f"uncertified {row['name']} K={row['K']}")
        else:
            require(not s["unw_pivot"], f"false unweighted pivot {row['name']} K={row['K']}")
            require(not s["any_pivot"], f"false weighted pivot {row['name']} K={row['K']}")
        ok()
    require(finished >= 40, f"too few core rows {finished}")

    # Duals: recompute moments from the definition.
    duals = list(core["duals"])
    supp = json.loads((ART / "supplement.json").read_text())
    for rec in supp:
        for g in rec.get("grams", []):
            if g.get("pivot") and "c" in g and rec["name"].startswith("e123"):
                duals.append(
                    {
                        "name": rec["name"],
                        "N": rec["N"],
                        "K": rec["K"],
                        "kind": g["kind"],
                        "alpha": g["alpha"],
                        "c": g["c"],
                    }
                )
    require(duals, "no dual certificates stored")
    loaders = {
        "dickson_r6": dickson(6),
        "rand_cubic_N14": random_poly(14, 3, 20261221),
        "lowcube_cubic_N14": hillclimb_low_cube(14, 9011, 12),
        "e123_N23": e123(23),
        "e123_N12": e123(12),
        "e123_N16": e123(16),
        "e123_N20": e123(20),
    }
    checked_duals = 0
    kind_code = {"unw": 0, "parity": 1, "char": 2}

    def dual_ok(q, d, coeffs):
        n = len(q).bit_length() - 1
        if n <= 14:
            check_dual(q, d["K"], d["kind"], d["alpha"], coeffs)
            return
        payload = bits(q) + f"\n{d['K']} {kind_code[d['kind']]} {d['alpha']}\n" + " ".join(map(str, coeffs)) + "\n"
        p = subprocess.run([str(DUALCHECK)], input=payload, text=True, capture_output=True, timeout=60)
        require(p.returncode == 0 and "ok=1" in p.stdout, f"dualcheck failed {d['name']} {p.stdout} {p.stderr}")

    for d in duals:
        q = loaders[d["name"]]
        dual_ok(q, d, d["c"])
        checked_duals += 1
        ok()
        bad = list(d["c"])
        bad[0] = (bad[0] + 1) % 3
        rejected = False
        try:
            dual_ok(q, d, bad)
        except AssertionError:
            rejected = True
        require(rejected, f"tampered dual accepted for {d['name']} K={d['K']}")
        ok()

    # BBR gate
    deg = symmetric_separator(23, [1, 2, 1, 2, 1, 2])
    require(deg <= 5 <= 6, "BBR separator")
    rejected = False
    try:
        symmetric_separator(23, [0, 2, 1, 2, 1, 2])
    except AssertionError:
        rejected = True
    require(rejected, "tampered BBR separator accepted")
    ok()

    # b = sum x_i gate
    for n in (6, 8, 9, 10, 12):
        o = exact_o_weight3(n)
        require(o >= n // 3, f"B_SUM N={n} o={o}")
        ok()

    bridge = json.loads((ART / "bridge.json").read_text())
    for row in bridge["checks"]:
        require(row["monomial_walsh_ok"] == row["total"], "bridge mismatch")
        ok()

    print(f"VERIFIED {verified}/{claimed}", flush=True)
    print("TAMPER_REJECTED", flush=True)
    print("BBR_SANITY_OK", flush=True)
    print("B_SUM_GATE_OK", flush=True)
    report = {
        "verified": verified,
        "claimed": claimed,
        "duals": checked_duals,
        "core_rows": finished,
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
