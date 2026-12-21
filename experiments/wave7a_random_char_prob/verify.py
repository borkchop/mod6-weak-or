#!/usr/bin/env python3
"""Independent Wave 7A verifier.

Rebuilds reference cubics, rechecks stored duals from the definition,
rejects a tampered dual, and rechecks the BBR and b-sum gates.
Does not import the scan driver.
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
    e123,
    e_k_mod3,
    load_family,
    qhash,
    weight_mod,
)

ENGINE = Path("/tmp/wave7a_engine")
DUALCHECK = Path("/tmp/wave7a_dualcheck")
SOURCE_FILES = [
    "small.json",
    "mid.json",
    "mid2.json",
    "mid3.json",
    "mid4.json",
    "n16.json",
    "n16b.json",
    "n16c.json",
    "n16d.json",
    "large.json",
    "large3.json",
]


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def compile_engine():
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


def monomials(n, K):
    cols = [0]
    for d in range(1, K + 1):
        for m in range(1, 1 << n):
            if m.bit_count() == d:
                cols.append(m)
    cols = [0] + sorted([m for m in cols if m], key=lambda m: (m.bit_count(), m))
    # engine emits combinations in lex index order, which matches increasing mask
    # within each degree only if combinations are generated in colex/lex index order.
    # Rebuild exactly as engine.cpp: nested index loops.
    cols = [0]
    for d in range(1, K + 1):
        idx = list(range(d))
        while True:
            mask = 0
            for i in idx:
                mask |= 1 << i
            cols.append(mask)
            t = d - 1
            while t >= 0 and idx[t] == n - d + t:
                t -= 1
            if t < 0:
                break
            idx[t] += 1
            for i in range(t + 1, d):
                idx[i] = idx[i - 1] + 1
    return cols


def check_dual_python(q, K, alpha, c):
    n = len(q).bit_length() - 1
    cols = monomials(n, K)
    require(len(c) == len(cols), "coefficient length")
    index = {mask: i for i, mask in enumerate(cols)}
    mom = [0] * len(cols)
    total = 0
    for x, bit in enumerate(q):
        if bit == "1" or x == 0:
            continue
        bits_on = [i for i in range(n) if (x >> i) & 1]
        Q = c[0] % 3
        active = [0]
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
            for b in range(start, len(bits_on)):
                stack.append((b + 1, mask | (1 << bits_on[b]), pc + 1))
        w = 2 if (x & alpha).bit_count() & 1 else 1
        mu = (w * Q) % 3
        total = (total + mu) % 3
        for idx in active:
            mom[idx] = (mom[idx] + mu) % 3
    require(total != 0, "dual constant moment vanished")
    require(all(v == 0 for v in mom[1:]), "dual nonconstant moment survived")
    require(mom[0] == total, "constant moment mismatch")
    return total


def check_dual_cpp(q, K, alpha, c):
    payload = q + f"\n{K} {alpha}\n" + " ".join(map(str, c)) + "\n"
    p = subprocess.run(
        [str(DUALCHECK)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=90,
    )
    require(p.returncode == 0 and "ok=1" in p.stdout, f"dualcheck failed {p.stdout} {p.stderr}")
    return p.stdout.strip()


def dual_ok(q, d, coeffs):
    n = len(q).bit_length() - 1
    if n <= 12 and d["K"] <= 5:
        check_dual_python(q, d["K"], d["alpha"], coeffs)
    else:
        check_dual_cpp(q, d["K"], d["alpha"], coeffs)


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
    last = 0
    for K in range(1, n + 1):
        p = subprocess.run(
            [str(ENGINE), "eval", str(n), str(K)],
            input=q,
            text=True,
            capture_output=True,
            timeout=30,
        )
        require(p.returncode == 0, p.stderr)
        if "o_gt=0" in p.stdout:
            return K
        last = K
    return last + 1


def load_completed():
    rows = []
    duals = []
    seen = set()
    for fn in SOURCE_FILES:
        data = json.loads((ART / fn).read_text())
        for r in data.get("results", []):
            if "p_rand" not in r:
                continue
            key = (r["name"], r["K"])
            if key in seen:
                continue
            seen.add(key)
            rows.append(r)
        for d in data.get("duals") or []:
            if d:
                duals.append(d)
    return rows, duals


def main():
    compile_engine()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    rebuilt = {
        "e123_N23": e123(23),
        "rand_cubic_N16": load_family("rand_cubic_N16"),
        "lowcube_N14": load_family("lowcube_N14"),
        "dickson_N12": load_family("dickson_N12"),
        "e2_N12": load_family("e2_N12"),
        "bsum_N12": load_family("bsum_N12"),
    }
    expect = {
        "e123_N23": "eafcc79611bde5fc",
        "rand_cubic_N16": "94e5eebd602d715a",
        "lowcube_N14": "0f77afa615070c50",
    }
    for name, q in rebuilt.items():
        require(q[0] == "0", f"q(0) {name}")
        if name in expect:
            require(qhash(q) == expect[name], f"hash mismatch {name}")
        ok()

    rows, duals = load_completed()
    require(len(rows) >= 30, f"too few completed rows {len(rows)}")
    for r in rows:
        require(int(r["o_gt"]) == 1, f"row without o>K {r['name']} K={r['K']}")
        require(r.get("any_pivot") or r.get("w_min") is not None, f"no successful alpha {r['name']}")
        require(r["p_rand"] is not None and r["p_rand"] > 0, f"zero p_rand {r['name']} K={r['K']}")
        ok()

    require(duals, "no dual certificates stored")
    dual_keys = {(d["name"], d["K"]) for d in duals}
    for r in rows:
        require((r["name"], r["K"]) in dual_keys, f"missing dual {r['name']} K={r['K']}")
        ok()

    checked = 0
    cache = {}
    for d in duals:
        if d["name"] not in cache:
            cache[d["name"]] = load_family(d["name"])
        q = cache[d["name"]]
        dual_ok(q, d, d["c"])
        checked += 1
        ok()

    victim = duals[0]
    bad = list(victim["c"])
    bad[0] = (bad[0] + 1) % 3
    rejected = False
    try:
        dual_ok(cache[victim["name"]], victim, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered dual accepted")
    ok()

    # Recheck one exhaustive probability from the definition of the engine sweep.
    q = load_family("dickson_N8")
    alphas = list(range(256))
    payload = q + "\n256\n" + "\n".join(map(str, alphas)) + "\n"
    p = subprocess.run(
        [str(ENGINE), "sweep", "8", "3"],
        input=payload,
        text=True,
        capture_output=True,
        timeout=30,
    )
    require(p.returncode == 0, p.stderr)
    piv = 0
    for line in p.stdout.splitlines():
        if line.startswith("ROW") and "pivot=1" in line:
            piv += 1
    stored = next(r for r in rows if r["name"] == "dickson_N8" and r["K"] == 3)
    require(abs(stored["p_rand"] - piv / 256) < 1e-12, "dickson N=8 p_rand mismatch")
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

    for n in (9, 12):
        o = exact_o_weight3(n)
        require(o >= n // 3, f"B_SUM N={n} o={o}")
        ok()

    print(f"VERIFIED {verified}/{claimed}", flush=True)
    print("TAMPER_REJECTED", flush=True)
    print("BBR_SANITY_OK", flush=True)
    print("B_SUM_GATE_OK", flush=True)
    report = {
        "verified": verified,
        "claimed": claimed,
        "duals": checked,
        "rows": len(rows),
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
