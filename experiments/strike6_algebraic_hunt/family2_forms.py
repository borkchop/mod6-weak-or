#!/usr/bin/env python3
"""Family 2: structured quadratic / cubic forms over F2 and F3."""
from __future__ import annotations

import argparse
import time
from itertools import combinations, product

import numpy as np

from common import (
    ART,
    N_SYM,
    WIT,
    Timeout,
    arm_alarm,
    common_zero_full,
    degree_f2,
    degree_f3,
    disarm_alarm,
    dump_json,
)


def bits_table(n):
    X = np.arange(1 << n, dtype=np.uint32)
    return np.stack([(X >> i) & 1 for i in range(n)], axis=1).astype(np.int16)


def eval_form(bits, linear, pairs, triples, p):
    s = np.zeros(bits.shape[0], dtype=np.int16)
    for i, c in enumerate(linear):
        if c:
            s = s + int(c) * bits[:, i]
    for i, j, c in pairs:
        if c:
            s = s + int(c) * bits[:, int(i)] * bits[:, int(j)]
    for i, j, k, c in triples:
        if c:
            s = s + int(c) * bits[:, int(i)] * bits[:, int(j)] * bits[:, int(k)]
    return s % p


def circulant_pairs(n, offsets, coeff=1):
    uniq = {}
    for i in range(n):
        for off in offsets:
            j = (i + off) % n
            a, b = (i, j) if i < j else (j, i)
            if a != b:
                uniq[(a, b)] = uniq.get((a, b), 0) + coeff
    return [(i, j, c) for (i, j), c in uniq.items() if c]


def paley_pairs(n):
    residues = {(k * k) % n for k in range(1, n)}
    offs = sorted(r for r in residues if 0 < r <= n // 2)
    return circulant_pairs(n, offs)


def block_diag_pairs(n, block):
    pairs = []
    for b0 in range(0, n, block):
        ids = list(range(b0, min(n, b0 + block)))
        for i, j in combinations(ids, 2):
            pairs.append((i, j, 1))
    return pairs


def symplectic(n):
    return [(i, i + 1, 1) for i in range(0, n - 1, 2)]


def cubic_cycle(n):
    uniq = {}
    for i in range(n):
        t = tuple(sorted((i, (i + 1) % n, (i + 2) % n)))
        uniq[t] = uniq.get(t, 0) + 1
    return [(i, j, k, c) for (i, j, k), c in uniq.items() if c]


def try_pair(n, d, qspec, bspec, bits):
    q = eval_form(bits, qspec[1], qspec[2], qspec[3], 2).astype(np.uint8)
    b = eval_form(bits, bspec[1], bspec[2], bspec[3], 3)
    if int(q[0]) or int(b[0]):
        return None
    if common_zero_full(q, b):
        return None
    dq = int(degree_f2(q, n))
    db = int(degree_f3(b, n))
    if 0 <= dq <= d and 0 <= db <= d:
        return {"deg_q": dq, "deg_b": db}
    return None


def structured_qs(n):
    out = [
        ("symplectic", [0] * n, symplectic(n), []),
        ("cycle", [0] * n, circulant_pairs(n, [1]), []),
        ("cycle+lin", [1] * n, circulant_pairs(n, [1]), []),
        ("e2", [0] * n, [(i, j, 1) for i, j in combinations(range(n), 2)], []),
        ("e2+e1", [1] * n, [(i, j, 1) for i, j in combinations(range(n), 2)], []),
        ("cycle_cubic", [0] * n, [], cubic_cycle(n)),
        ("cycle_cubic+quad", [0] * n, circulant_pairs(n, [1]), cubic_cycle(n)),
    ]
    if n % 2 == 1 and n >= 5:
        out.append(("paley", [0] * n, paley_pairs(n), []))
        out.append(("paley+lin", [1] * n, paley_pairs(n), []))
    for blk in (2, 3, 4):
        if n >= blk:
            out.append((f"block{blk}", [0] * n, block_diag_pairs(n, blk), []))
    return out


def structured_bs(n):
    out = [
        ("cycle", [0] * n, circulant_pairs(n, [1], 1), []),
        ("cycle2", [0] * n, circulant_pairs(n, [1], 2), []),
        ("cycle+lin", [1] * n, circulant_pairs(n, [1], 1), []),
        ("lin_all", [1] * n, [], []),
        ("lin_alt", [1 if i % 2 == 0 else 2 for i in range(n)], [], []),
        ("e2", [0] * n, [(i, j, 1) for i, j in combinations(range(n), 2)], []),
        ("symplectic", [0] * n, symplectic(n), []),
        ("cycle_cubic", [0] * n, [], cubic_cycle(n)),
    ]
    if n % 2 == 1 and n >= 5:
        out.append(("paley", [0] * n, paley_pairs(n), []))
    for blk in (2, 3, 4):
        if n >= blk:
            out.append((f"block{blk}", [0] * n, block_diag_pairs(n, blk), []))
    return out


def circulant_b_search(n, d, q, bits, deadline):
    """Search circulant ternary quadratics as partners of a fixed q."""
    max_off = n // 2
    # coefficients in {0,1,2} for each offset, plus constant-free linear modes
    linears = [
        [0] * n,
        [1] * n,
        [2] * n,
        [1 if i % 2 == 0 else 2 for i in range(n)],
    ]
    checked = 0
    for lin in linears:
        for coeffs in product(range(3), repeat=max_off):
            if time.time() > deadline:
                return None, checked
            pairs = []
            for off, c in enumerate(coeffs, start=1):
                if c:
                    pairs.extend(circulant_pairs(n, [off], c))
            b = eval_form(bits, lin, pairs, [], 3)
            checked += 1
            if int(b[0]) != 0:
                continue
            if common_zero_full(q, b):
                continue
            db = int(degree_f3(b, n))
            if db <= d:
                return {"deg_b": db, "linear": lin, "pairs": pairs}, checked
    return None, checked


def hunt(deadline):
    summary = {}
    for d in range(2, 8):
        # Full-cube forms: N<=12 always; d=2 also N=9,10,11 because N_sym=8.
        n_hi = 11 if d == 2 else 12
        best = None
        checked = 0
        for n in range(n_hi, 1, -1):
            if time.time() > deadline:
                break
            bits = bits_table(n)
            found = None
            for qspec in structured_qs(n):
                q = eval_form(bits, qspec[1], qspec[2], qspec[3], 2).astype(np.uint8)
                if int(q[0]) != 0:
                    continue
                dq = int(degree_f2(q, n))
                if dq > d or dq < 0:
                    continue
                for bspec in structured_bs(n):
                    checked += 1
                    res = try_pair(n, d, qspec, bspec, bits)
                    if res:
                        found = {"N": n, "d": d, "q": qspec[0], "b": bspec[0],
                                 "qspec": qspec, "bspec": bspec, **res}
                        break
                if found is None and n <= 10 and d <= 3:
                    hit, c = circulant_b_search(n, d, q, bits, deadline)
                    checked += c
                    if hit:
                        found = {"N": n, "d": d, "q": qspec[0], "b": "circulant_search",
                                 "qspec": qspec,
                                 "bspec": ("circulant_search", hit["linear"], hit["pairs"], []),
                                 "deg_q": dq, "deg_b": hit["deg_b"]}
                if found:
                    break
            if found:
                best = found
                break
        summary[str(d)] = {
            "N_sym": N_SYM[d],
            "n_hi": n_hi,
            "family_max": 0 if best is None else best["N"],
            "beat_sym": bool(best and best["N"] > N_SYM[d]),
            "best": None if best is None else {k: best[k] for k in ("N", "d", "q", "b", "deg_q", "deg_b")},
            "checked": checked,
        }
        print(f"d={d} forms {summary[str(d)]}", flush=True)
        if best is not None:
            qspec, bspec = best["qspec"], best["bspec"]
            dump_json(WIT / f"family2_d{d}_N{best['N']}.json", {
                "kind": "form",
                "N": best["N"],
                "d": d,
                "q_linear": qspec[1],
                "b_linear": bspec[1],
                "q_pairs": [list(t) for t in qspec[2]],
                "b_pairs": [list(t) for t in bspec[2]],
                "q_triples": [list(t) for t in qspec[3]],
                "b_triples": [list(t) for t in bspec[3]],
                "verify_mode": "full",
                "family": "forms",
                "q_name": best["q"],
                "b_name": best["b"],
                "deg_q": best["deg_q"],
                "deg_b": best["deg_b"],
            })
    return summary


def run(alarm=180):
    arm_alarm(alarm)
    t0 = time.time()
    try:
        summary = hunt(t0 + alarm - 3)
        out = {"family": 2, "elapsed_s": round(time.time() - t0, 3), "summary": summary}
        dump_json(ART / "family2.json", out)
        print("FAMILY2 done", out["elapsed_s"], "s", flush=True)
        return out
    except Timeout as e:
        dump_json(ART / "family2.json", {"family": 2, "timeout": str(e)})
        print("FAMILY2 TIMEOUT", e, flush=True)
        return None
    finally:
        disarm_alarm()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--alarm", type=int, default=180)
    args = ap.parse_args()
    run(args.alarm)
