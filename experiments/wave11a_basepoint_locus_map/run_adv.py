#!/usr/bin/env python3
"""Adversarial origin-trapping search on degree-3 cubics, N = 8, 10, 12."""
from __future__ import annotations

from math import comb
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import anf_degree_f2, anf_to_truth, e123, qhash  # noqa: E402
from scanlib import ART, compile_engine, hist_text, run_omap, write_q  # noqa: E402

QDIR = ART / "qbits"
ADV_NS = (8, 10, 12)


def anf_of(q: str, n: int) -> list[int]:
    v = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                v[x] ^= v[x ^ bit]
    return v


def stats(n: int, q: str) -> dict:
    path = Path("/tmp/wave11a_adv.q")
    write_q(path, q)
    return run_omap(n, path, timeout=30)


def named_candidates(n: int) -> list[tuple[str, str]]:
    out = [("e123", e123(n))]
    base = anf_of(e123(n), n)
    anf = base[:]
    anf[1] ^= 1
    out.append(("e123_plus_x0", anf_to_truth(n, anf)))
    anf = base[:]
    anf[1] ^= 1
    anf[2] ^= 1
    out.append(("e123_plus_x0_x1", anf_to_truth(n, anf)))
    # elementary symmetric cubics, excluding the zero polynomial
    for c1, c2, c3 in (
        (0, 0, 1),
        (0, 1, 1),
        (1, 0, 1),
        (1, 1, 0),
        (1, 1, 1),
    ):
        bits = []
        for x in range(1 << n):
            w = x.bit_count()
            v = 0
            if c1:
                v ^= comb(w, 1) & 1
            if c2:
                v ^= comb(w, 2) & 1
            if c3:
                v ^= comb(w, 3) & 1
            bits.append(str(v))
        bits[0] = "0"
        q = "".join(bits)
        if anf_degree_f2(q) == 3:
            out.append((f"sym_{c1}{c2}{c3}", q))
    return out


def hillclimb(n: int, restarts: int, steps: int, seed: int) -> tuple[str, dict, str]:
    rng = random.Random(seed)
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= 3]
    tops = [m for m in mons if m.bit_count() == 3]
    best_q = None
    best_rec = None
    best_tag = ""
    starts = [anf_of(e123(n), n)]
    for r in range(restarts):
        if r < len(starts):
            anf = starts[r][:]
        else:
            anf = [0] * (1 << n)
            for m in rng.sample(mons, rng.randint(4, min(28, len(mons)))):
                anf[m] = 1
            if all(anf[t] == 0 for t in tops):
                anf[rng.choice(tops)] = 1
        q = anf_to_truth(n, anf)
        rec = stats(n, q)
        key = (rec["gap"], -rec["o0"], rec["med"])
        for _ in range(steps):
            m = rng.choice(mons)
            anf[m] ^= 1
            if all(anf[t] == 0 for t in tops):
                anf[m] ^= 1
                continue
            q2 = anf_to_truth(n, anf)
            rec2 = stats(n, q2)
            key2 = (rec2["gap"], -rec2["o0"], rec2["med"])
            if key2 > key or (key2 == key and rng.random() < 0.25):
                q, rec, key = q2, rec2, key2
            else:
                anf[m] ^= 1
        if best_rec is None or key > (best_rec["gap"], -best_rec["o0"], best_rec["med"]):
            best_q, best_rec, best_tag = q, rec, f"hill_r{r}"
    assert best_q is not None and best_rec is not None
    return best_q, best_rec, best_tag


def main() -> int:
    t0 = time.time()
    compile_engine()
    ART.mkdir(parents=True, exist_ok=True)
    QDIR.mkdir(parents=True, exist_ok=True)
    rows = [
        "N\tkind\ttag\tdeg\tqhash\to0\tmin\tmed\tmax\tgap\tZ\td_empty\thist"
    ]
    # Search budget stays inside the 3-minute script cap.
    budget = {8: (18, 70, 11), 10: (10, 40, 13), 12: (6, 18, 17)}
    for n in ADV_NS:
        best_gap = None
        best_o0 = None
        for tag, q in named_candidates(n):
            rec = stats(n, q)
            rows.append(
                "\t".join(
                    [
                        str(n),
                        "named",
                        tag,
                        str(anf_degree_f2(q)),
                        qhash(q),
                        str(rec["o0"]),
                        str(rec["min"]),
                        str(rec["med"]),
                        str(rec["max"]),
                        str(rec["gap"]),
                        str(rec["Z"]),
                        str(rec["d_empty"]),
                        hist_text(rec["hist"]),
                    ]
                )
            )
            gap_key = (rec["gap"], -rec["o0"], rec["med"])
            o0_key = (rec["o0"], -rec["gap"], -rec["med"])
            if best_gap is None or gap_key > best_gap[0]:
                best_gap = (gap_key, tag, q, rec)
            if best_o0 is None or o0_key < best_o0[0]:
                best_o0 = (o0_key, tag, q, rec)
            print(f"named N={n} {tag} o0={rec['o0']} med={rec['med']} gap={rec['gap']}", flush=True)
        restarts, steps, seed = budget[n]
        qh, rech, tagh = hillclimb(n, restarts, steps, seed)
        rows.append(
            "\t".join(
                [
                    str(n),
                    "hill",
                    tagh,
                    str(anf_degree_f2(qh)),
                    qhash(qh),
                    str(rech["o0"]),
                    str(rech["min"]),
                    str(rech["med"]),
                    str(rech["max"]),
                    str(rech["gap"]),
                    str(rech["Z"]),
                    str(rech["d_empty"]),
                    hist_text(rech["hist"]),
                ]
            )
        )
        gap_key = (rech["gap"], -rech["o0"], rech["med"])
        o0_key = (rech["o0"], -rech["gap"], -rech["med"])
        if gap_key > best_gap[0]:
            best_gap = (gap_key, tagh, qh, rech)
        if o0_key < best_o0[0]:
            best_o0 = (o0_key, tagh, qh, rech)
        print(
            f"hill N={n} {tagh} o0={rech['o0']} med={rech['med']} gap={rech['gap']}",
            flush=True,
        )
        for kind, packed in (("gap_champ", best_gap), ("o0_champ", best_o0)):
            _, tag, q, rec = packed
            write_q(QDIR / f"{kind}_N{n}.q", q)
            rows.append(
                "\t".join(
                    [
                        str(n),
                        kind,
                        tag,
                        str(anf_degree_f2(q)),
                        qhash(q),
                        str(rec["o0"]),
                        str(rec["min"]),
                        str(rec["med"]),
                        str(rec["max"]),
                        str(rec["gap"]),
                        str(rec["Z"]),
                        str(rec["d_empty"]),
                        hist_text(rec["hist"]),
                    ]
                )
            )
            print(
                f"{kind} N={n} tag={tag} o0={rec['o0']} med={rec['med']} gap={rec['gap']}",
                flush=True,
            )
        if time.time() - t0 > 170:
            print("TIME_CAP", flush=True)
            return 1
    (ART / "adv.tsv").write_text("\n".join(rows) + "\n")
    print(f"ADV_DONE {time.time()-t0:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
