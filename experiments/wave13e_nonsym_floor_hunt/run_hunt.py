#!/usr/bin/env python3
"""Wave 13E non-symmetric o(Z(q)) floor hunt. Hard internal deadline."""
from __future__ import annotations

import json
import random
import subprocess
import time
from itertools import combinations
from pathlib import Path

from blocklib import (
    binom2,
    e2_zero_weight,
    o_block,
    o_sym_from_zero_weights,
    symmetric_e_zero,
)

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave13e_engine")
T0 = time.time()
DEADLINE = T0 + 165
SEED = 20261221


def remain() -> float:
    return DEADLINE - time.time()


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def write_q(path: Path, q: str) -> None:
    path.write_text(q)


def run_engine(args, timeout=60) -> str:
    p = subprocess.run([str(ENGINE), *map(str, args)], text=True, capture_output=True, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout or f"engine failed {args}")
    return p.stdout


def origin_degree(n: int, q: str, timeout=40) -> int:
    path = ART / "tmp.q"
    write_q(path, q)
    return int(run_engine(["odeg", n, path], timeout=timeout).strip())


def origin_le(n: int, q: str, k: int, timeout=30) -> bool:
    path = ART / "tmp.q"
    write_q(path, q)
    return run_engine(["ole", n, path, k], timeout=timeout).strip() == "1"


def reconstruct(n: int, q: str, timeout=40) -> tuple[int, str]:
    qpath = ART / "tmp.q"
    ppath = ART / "tmp.p"
    write_q(qpath, q)
    o = int(run_engine(["sep", n, qpath, ppath], timeout=timeout).strip())
    return o, ppath.read_text().strip()


def binom2_local(n, k):
    if k < 0 or k > n:
        return 0
    return 1 if (k & ~n) == 0 else 0


def monomials_upto(n, d, mindeg=1):
    out = []
    for deg in range(mindeg, d + 1):
        for comb in combinations(range(n), deg):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def eval_anf(n, mons) -> str:
    bits = ["0"] * (1 << n)
    # flip via truth table accumulation
    acc = [0] * (1 << n)
    for m in mons:
        # add monomial m
        # iterate all x with bits of m set
        # use standard: for x, check
        pass
    # faster bit method
    L = 1 << n
    q = [0] * L
    for m in mons:
        # set q[x] ^= 1 for x supersets of m
        step = m
        # Gosper-like supersets
        x = m
        while True:
            q[x] ^= 1
            if x == L - 1:
                break
            # next superset of m
            # standard loop
            break
        # fallback clear loop
    # recompute cleanly
    q = [0] * L
    mons = list(mons)
    for x in range(L):
        s = 0
        for m in mons:
            if (x & m) == m:
                s ^= 1
        q[x] = s
    return "".join(str(v) for v in q)


def eval_anf_fast(n, mons) -> str:
    L = 1 << n
    q = [0] * L
    for m in mons:
        # all supersets of m
        complement = (L - 1) ^ m
        sub = complement
        while True:
            q[sub | m] ^= 1
            if sub == 0:
                break
            sub = (sub - 1) & complement
    return "".join(str(v) for v in q)


def anf_degree_f2(q: str) -> int:
    n = len(q).bit_length() - 1
    a = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def e_mask_mons(n, mask, offset=0, width=None):
    if width is None:
        width = n
    mons = []
    for j in range(1, 17):
        if mask & (1 << (j - 1)):
            if j > width:
                continue
            for comb in combinations(range(width), j):
                m = 0
                for i in comb:
                    m |= 1 << (offset + i)
                mons.append(m)
    return mons


def q_sym(n, mask) -> str:
    return eval_anf_fast(n, e_mask_mons(n, mask))


def is_symmetric_q(q: str) -> bool:
    n = len(q).bit_length() - 1
    seen = {}
    for x, ch in enumerate(q):
        w = x.bit_count()
        if w not in seen:
            seen[w] = ch
        elif seen[w] != ch:
            return False
    return True


def block_sum_mons(n, cuts, mask):
    mons = []
    for i in range(len(cuts) - 1):
        a, b = cuts[i], cuts[i + 1]
        mons.extend(e_mask_mons(n, mask, offset=a, width=b - a))
    return mons


class Hunt:
    def __init__(self):
        self.rows = []
        self.best = {}
        self.witnesses = []
        self.seen = set()
        self.evals = 0
        self.captures = []

    def floor_sym(self, d, n):
        # Wave 12B locked unrestricted symmetric floors through N=16.
        table = {
            (3, 12): 3, (3, 14): 3, (3, 16): 4, (3, 18): 4, (3, 20): 5,
            (4, 12): 2, (4, 14): 2, (4, 15): 3, (4, 16): 4, (4, 18): 4, (4, 20): 5,
            (5, 16): 2, (5, 18): 2, (5, 20): 2,
        }
        if (d, n) in table:
            return table[(d, n)]
        if d == 3:
            return n // 4
        return None

    def consider(self, d, n, name, q, exact=True, target=None):
        if remain() < 2.5:
            return None
        if q[0] != "0" or len(q) != (1 << n):
            return None
        key = (n, q)
        if key in self.seen:
            return None
        self.seen.add(key)
        deg = anf_degree_f2(q)
        if deg == 0 or deg > d:
            return None
        rec = {
            "d": d,
            "N": n,
            "name": name,
            "deg": deg,
            "Z": q.count("0"),
            "symmetric": is_symmetric_q(q),
            "o": None,
            "screen": None,
        }
        floor = self.floor_sym(d, n)
        beat_k = None if floor is None else floor - 1
        if target is not None:
            beat_k = target
        try:
            if n >= 16 and not exact:
                cap = beat_k if beat_k is not None else 3
                ok = origin_le(n, q, cap, timeout=min(20, max(3, remain() - 1)))
                self.evals += 1
                rec["screen"] = f"ole<={cap}:{int(ok)}"
                if not ok:
                    rec["o"] = None
                    self.rows.append(rec)
                    return rec
            o = origin_degree(n, q, timeout=min(35, max(4, remain() - 1)))
            self.evals += 1
            rec["o"] = o
            rec["screen"] = "exact"
        except Exception as exc:
            rec["screen"] = f"fail:{exc}"
            self.rows.append(rec)
            return rec
        self.rows.append(rec)
        cur = self.best.get((d, n))
        if rec["o"] is not None and (cur is None or rec["o"] < cur["o"] or (
            rec["o"] == cur["o"] and (not rec["symmetric"]) and cur.get("symmetric")
        )):
            self.best[(d, n)] = {**rec, "q": q}
        if (
            rec["o"] is not None
            and floor is not None
            and rec["o"] < floor
            and not rec["symmetric"]
        ):
            self.captures.append({**rec, "q": q, "floor": floor})
            print(f"CAPTURE d={d} N={n} o={rec['o']} floor={floor} {name}", flush=True)
        elif rec["o"] is not None and (cur is None or rec["o"] <= (cur["o"] if cur else 99)):
            print(
                f"BEST d={d} N={n} o={rec['o']} deg={deg} sym={int(rec['symmetric'])} {name} t={time.time()-T0:.1f}s",
                flush=True,
            )
        return rec

    def seed_baselines(self, d, n):
        for mask in range(1, 1 << min(d, 6)):
            q = q_sym(n, mask)
            self.consider(d, n, f"sym_{mask}", q, exact=True)

    def seed_blocks(self, d, n):
        masks = []
        if d >= 3:
            masks.append((0b111, "e123"))
            masks.append((0b100, "e3"))
            masks.append((0b110, "e2e3"))
        if d >= 4:
            masks.append((0b1001, "e14"))
        if d >= 5:
            masks.append((0b11001, "e145"))
        for mask, tag in masks:
            for a in range(2, n - 1):
                if remain() < 4:
                    return
                q = eval_anf_fast(n, block_sum_mons(n, [0, a, n], mask))
                self.consider(d, n, f"2blk_{tag}_{a}+{n-a}", q, exact=(n <= 14))
            if n >= 9:
                a = n // 3
                b = n // 3
                cuts = [0, a, a + b, n]
                q = eval_anf_fast(n, block_sum_mons(n, cuts, mask))
                self.consider(d, n, f"3blk_{tag}_{cuts}", q, exact=(n <= 14))
            if n >= 12:
                w = n // 4
                cuts = [0, w, 2 * w, 3 * w, n]
                q = eval_anf_fast(n, block_sum_mons(n, cuts, mask))
                self.consider(d, n, f"4blk_{tag}_{cuts}", q, exact=(n <= 14))

    def seed_perturb(self, d, n):
        if d >= 3:
            base = set(e_mask_mons(n, 0b111))
            # drop each linear / one quadratic / one cubic of a few kinds
            for m in list(base):
                if remain() < 4:
                    return
                s = set(base)
                s.remove(m)
                self.consider(d, n, f"e123_drop_{m}", eval_anf_fast(n, s), exact=(n <= 14))
            # add each monomial of deg<=d not already present, but only a sample at large n
            mons = monomials_upto(n, d)
            step = 1 if n <= 12 else (3 if n <= 14 else 11)
            for i, m in enumerate(mons):
                if i % step:
                    continue
                if remain() < 4:
                    return
                s = set(base)
                if m in s:
                    continue
                s.add(m)
                self.consider(d, n, f"e123_add_{m}", eval_anf_fast(n, s), exact=(n <= 14))
        if d >= 4:
            base = set(e_mask_mons(n, 0b1001))
            mons = monomials_upto(n, min(d, 4))
            step = 1 if n <= 12 else 7
            for i, m in enumerate(mons):
                if i % step:
                    continue
                if remain() < 4:
                    return
                s = set(base)
                if m in s:
                    s.remove(m)
                    tag = f"e14_drop_{m}"
                else:
                    s.add(m)
                    tag = f"e14_add_{m}"
                self.consider(d, n, tag, eval_anf_fast(n, s), exact=(n <= 14))

    def seed_hybrids(self, d, n):
        if d >= 3:
            mons = [(1 << i) | (1 << ((i + 1) % n)) | (1 << ((i + 2) % n)) for i in range(n)]
            self.consider(d, n, "cyclic_triples", eval_anf_fast(n, mons), exact=(n <= 14))
            mons = [(1 << i) | (1 << (i + 1)) | (1 << (i + 2)) for i in range(0, n - 2, 3)]
            self.consider(d, n, "disjoint_triples", eval_anf_fast(n, mons), exact=True)
            # star cubics through bit 0
            star = []
            for i, j in combinations(range(1, n), 2):
                star.append((1 << 0) | (1 << i) | (1 << j))
            self.consider(d, n, "star_cubics", eval_anf_fast(n, star), exact=(n <= 14))
            # two different symmetric cubics on halves
            if n >= 8:
                a = n // 2
                mons = e_mask_mons(n, 0b111, 0, a) + e_mask_mons(n, 0b100, a, n - a)
                self.consider(d, n, "e123|e3", eval_anf_fast(n, mons), exact=(n <= 14))
                mons = e_mask_mons(n, 0b111, 0, a) + e_mask_mons(n, 0b110, a, n - a)
                self.consider(d, n, "e123|e2e3", eval_anf_fast(n, mons), exact=(n <= 14))
            # XOR-recombined: e3 on linear forms x_i + x_{i+1}
            if d >= 3:
                # cubic from products of overlapping pairs: already cyclic
                pass
            # linear shift of coordinates: q(x XOR e_0) xor q(e_0) keeps q(0)=0; for symmetric q this stays almost symmetric
            q0 = q_sym(n, 0b111 if d >= 3 else 0b1001)
            # translate by weight-1 vector
            bits = []
            q0v = q0
            shift = 1
            qshift_at_shift = q0v[shift]
            for x in range(1 << n):
                bits.append(str(int(q0v[x ^ shift]) ^ int(qshift_at_shift)))
            self.consider(d, n, "e123_translate_e0" if d >= 3 else "sym_translate", "".join(bits), exact=(n <= 14))
        if d >= 4:
            # products of two quadratics
            half = n // 2
            def q_from_edges(edges, linears=()):
                mons = [1 << i for i in linears]
                for i, j in edges:
                    mons.append((1 << i) | (1 << j))
                return eval_anf_fast(n, mons)

            def product(qa, qb):
                return "".join("1" if qa[i] == "1" and qb[i] == "1" else "0" for i in range(1 << n))

            e2 = q_sym(n, 0b10)
            e1 = q_sym(n, 0b1)
            e12 = q_sym(n, 0b11)
            self.consider(4, n, "e1_times_e2", product(e1, e2), exact=(n <= 14))
            self.consider(4, n, "e2_times_e2", product(e2, e2), exact=(n <= 14))
            # matching quadratics
            ea = [(i, i + 1) for i in range(0, n - 1, 2)]
            eb = [(i, i + 1) for i in range(1, n - 1, 2)]
            self.consider(4, n, "match_product", product(q_from_edges(ea), q_from_edges(eb, linears=range(n))), exact=(n <= 14))
            # block e2 product
            if n >= 8:
                a = n // 2
                qa = eval_anf_fast(n, e_mask_mons(n, 0b10, 0, a))
                qb = eval_anf_fast(n, e_mask_mons(n, 0b10, a, n - a))
                self.consider(4, n, "e2A_times_e2B", product(qa, qb), exact=(n <= 14))
                self.consider(4, n, "e2A_xor_e2B", eval_anf_fast(n, e_mask_mons(n, 0b10, 0, a) + e_mask_mons(n, 0b10, a, n - a)), exact=(n <= 14))
        if d >= 5:
            base = set(e_mask_mons(n, 0b11001))
            mons = monomials_upto(n, 5)
            step = 1 if n <= 12 else 13
            for i, m in enumerate(mons):
                if i % step:
                    continue
                if remain() < 4:
                    return
                s = set(base)
                if m in s:
                    s.remove(m)
                    tag = f"e145_drop_{m}"
                else:
                    s.add(m)
                    tag = f"e145_add_{m}"
                qq = eval_anf_fast(n, s)
                self.consider(d, n, tag, qq, exact=(n <= 14))

    def local_search(self, d, n, steps):
        rng = random.Random(SEED + 19 * d + n)
        mons = monomials_upto(n, d)
        if d == 3:
            cur = set(e_mask_mons(n, 0b111))
        elif d == 4:
            cur = set(e_mask_mons(n, 0b1001))
        else:
            cur = set(e_mask_mons(n, 0b11001))
        q = eval_anf_fast(n, cur)
        rec = self.consider(d, n, "ls_start", q, exact=True)
        cur_o = rec["o"] if rec and rec["o"] is not None else 10**9
        tabu = []
        for step in range(steps):
            if remain() < 3:
                break
            m = rng.choice(mons)
            if m in tabu and rng.random() < 0.7:
                continue
            nxt = set(cur)
            if m in nxt:
                nxt.remove(m)
            else:
                nxt.add(m)
            q2 = eval_anf_fast(n, nxt)
            rec = self.consider(d, n, f"ls_{step}", q2, exact=(n <= 14))
            if rec and rec.get("o") is not None and rec["o"] <= cur_o:
                cur = nxt
                cur_o = rec["o"]
                tabu.append(m)
                if len(tabu) > 12:
                    tabu.pop(0)
            elif rec and rec.get("o") is None and rec.get("screen", "").endswith(":1"):
                cur = nxt
                tabu.append(m)

    def random_samples(self, d, n, count):
        rng = random.Random(SEED + 1009 * d + 3 * n)
        mons = monomials_upto(n, d)
        for s in range(count):
            if remain() < 3:
                break
            dens = 0.08 + 0.55 * rng.random()
            chosen = [m for m in mons if rng.random() < dens]
            if not chosen:
                continue
            self.consider(d, n, f"rand_{s}", eval_anf_fast(n, chosen), exact=(n <= 14))


def highN_block_hunt():
    rows = []
    # 2-block and 3-block lattices
    jobs = []
    for N in [20, 24, 28, 32, 40, 48, 64]:
        jobs.append((N, (N // 2, N - N // 2)))
        a = N // 3
        jobs.append((N, (a, a, N - 2 * a)))
        if N <= 32:
            b = N // 4
            jobs.append((N, (b, b, b, N - 3 * b)))

    families = []
    # cubic block sums of e123 / e3 / e2+e3
    families.append(("e123_blocks", 3, lambda sizes: (lambda t: (sum(binom2(w, 1) ^ binom2(w, 2) ^ binom2(w, 3) for w in t) % 2) == 0)))
    families.append(("e3_blocks", 3, lambda sizes: (lambda t: (sum(binom2(w, 3) for w in t) % 2) == 0)))
    families.append(("e2e3_blocks", 3, lambda sizes: (lambda t: (sum(binom2(w, 2) ^ binom2(w, 3) for w in t) % 2) == 0)))
    families.append(("e14_blocks", 4, lambda sizes: (lambda t: (sum(binom2(w, 1) ^ binom2(w, 4) for w in t) % 2) == 0)))
    families.append(("e145_blocks", 5, lambda sizes: (lambda t: (sum(binom2(w, 1) ^ binom2(w, 4) ^ binom2(w, 5) for w in t) % 2) == 0)))
    # mixed 2-block: e123 on A, e14 on B
    families.append(("e123A_e14B", 4, lambda sizes: (lambda t: ((binom2(t[0], 1) ^ binom2(t[0], 2) ^ binom2(t[0], 3)) ^ ((binom2(t[1], 1) ^ binom2(t[1], 4)) if len(t) > 1 else 0)) == 0)))
    # quadratic 2-block e2
    families.append(("e2_blocks", 2, lambda sizes: (lambda t: (sum(binom2(w, 2) for w in t) % 2) == 0)))
    families.append(("e2A_xor_e1B", 2, lambda sizes: (lambda t: (binom2(t[0], 2) ^ (binom2(t[1], 1) if len(t) > 1 else 0)) == 0)))
    families.append(("e1A_e2B", 2, lambda sizes: (lambda t: ((binom2(t[0], 1) ^ (binom2(t[1], 2) if len(t) > 1 else 0))) == 0)))

    for N, sizes in jobs:
        if remain() < 8:
            break
        # comparison symmetric floors via o_sym
        o_e123 = o_sym_from_zero_weights(N, [w for w in range(N + 1) if symmetric_e_zero(0b111, w)])
        o_e14 = o_sym_from_zero_weights(N, [w for w in range(N + 1) if symmetric_e_zero(0b1001, w)])
        o_e2 = o_sym_from_zero_weights(N, [w for w in range(N + 1) if e2_zero_weight(w)])
        for name, d, pred_factory in families:
            if name.endswith("e14B") and len(sizes) != 2:
                continue
            if name in ("e2A_xor_e1B", "e1A_e2B") and len(sizes) != 2:
                continue
            pred = pred_factory(sizes)
            t1 = time.time()
            ob = o_block(sizes, pred, kmax=min(N, 24 if N >= 40 else N))
            rows.append({
                "N": N,
                "sizes": list(sizes),
                "name": name,
                "d": d,
                "o_block": ob,
                "o_sym_e123": o_e123,
                "o_sym_e14": o_e14,
                "o_sym_e2": o_e2,
                "floor_N4": N // 4,
                "beats_N4": int(d >= 3 and ob < N // 4),
                "beats_e2": int(d == 2 and ob < o_e2),
                "sec": round(time.time() - t1, 4),
            })
            print(f"BLOCK N={N} sizes={sizes} {name} o_block={ob} floorN4={N//4} e2={o_e2} t={time.time()-T0:.1f}s", flush=True)
    return rows


def muse_e2_curve():
    rows = []
    for N in range(10, 101):
        zs = [w for w in range(N + 1) if e2_zero_weight(w)]
        o = o_sym_from_zero_weights(N, zs)
        rows.append({"N": N, "o_sym_e2": o, "zero_weights": zs})
    return rows


def save_witness(hunt: Hunt, rec, tag):
    n = rec["N"]
    q = rec["q"]
    o, P = reconstruct(n, q, timeout=min(40, max(5, remain() - 0.5)))
    wit = {
        "id": tag,
        "kind": "unrestricted",
        "d": rec["d"],
        "N": n,
        "name": rec["name"],
        "deg_q": rec["deg"],
        "o": o,
        "K": o,
        "symmetric": rec["symmetric"],
        "Z": rec["Z"],
        "q": q,
        "P": P,
        "floor_sym": hunt.floor_sym(rec["d"], n),
    }
    hunt.witnesses.append(wit)
    return wit


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    hunt = Hunt()
    print(f"START remain={remain():.1f}", flush=True)

    jobs = [
        (3, 12, True),
        (4, 12, True),
        (3, 14, True),
        (4, 15, False),
        (3, 16, False),
        (4, 16, False),
        (5, 16, False),
        (3, 18, False),
        (4, 18, False),
        (3, 20, False),
        (4, 20, False),
    ]
    for d, n, exact in jobs:
        if remain() < 12:
            print(f"STOP before d={d} N={n}", flush=True)
            break
        print(f"JOB d={d} N={n} remain={remain():.1f}", flush=True)
        hunt.seed_baselines(d, n)
        hunt.seed_blocks(d, n)
        hunt.seed_perturb(d, n)
        hunt.seed_hybrids(d, n)
        if n <= 12:
            hunt.local_search(d, n, 180)
            hunt.random_samples(d, n, 40)
        elif n <= 14:
            hunt.local_search(d, n, 60)
            hunt.random_samples(d, n, 16)
        elif n <= 16:
            hunt.local_search(d, n, 18)
            hunt.random_samples(d, n, 8)
        else:
            # N=18,20: only a few exact checks of champions / screens
            hunt.random_samples(d, n, 3)
        print(f"JOB_DONE d={d} N={n} evals={hunt.evals} t={time.time()-T0:.1f}s", flush=True)

    # exact unrestricted for e2 at small N and a few 2-block quadratics
    e2_unres = []
    for n in [10, 12, 14, 16]:
        if remain() < 8:
            break
        q = q_sym(n, 0b10)
        o = origin_degree(n, q)
        e2_unres.append({"N": n, "o": o, "o_sym": o_sym_from_zero_weights(n, [w for w in range(n + 1) if e2_zero_weight(w)])})
        print(f"E2_UNRES N={n} o={o}", flush=True)
        hunt.consider(2, n, "e2", q, exact=True)
        if n >= 8:
            a = n // 2
            q2 = eval_anf_fast(n, e_mask_mons(n, 0b10, 0, a) + e_mask_mons(n, 0b10, a, n - a))
            rec = hunt.consider(2, n, f"e2_{a}+e2_{n-a}", q2, exact=True)
            if rec:
                e2_unres.append({"N": n, "name": rec["name"], "o": rec["o"]})

    print("HIGHN_BLOCK", flush=True)
    block_rows = highN_block_hunt() if remain() > 10 else []
    print("MUSE_CURVE", flush=True)
    muse = muse_e2_curve()

    # save champions as witnesses
    witnesses = []
    for (d, n), rec in sorted(hunt.best.items()):
        if remain() < 6:
            break
        if rec.get("q") is None or rec.get("o") is None:
            continue
        if n > 16:
            continue
        try:
            witnesses.append(save_witness(hunt, rec, f"best_d{d}_N{n}"))
            print(f"WITNESS best_d{d}_N{n} o={rec['o']}", flush=True)
        except Exception as exc:
            print(f"WITNESS_FAIL {d} {n} {exc}", flush=True)

    # always store symmetric baselines of interest
    for d, n, mask, name in [
        (3, 12, 0b111, "e123"),
        (3, 14, 0b111, "e123"),
        (3, 16, 0b111, "e123"),
        (4, 12, 0b1001, "e14"),
        (4, 14, 0b1001, "e14"),
        (4, 16, 0b1001, "e14"),
        (5, 16, 0b11001, "e145"),
        (2, 10, 0b10, "e2"),
        (2, 16, 0b10, "e2"),
    ]:
        if remain() < 5:
            break
        q = q_sym(n, mask)
        try:
            o, P = reconstruct(n, q)
            witnesses.append({
                "id": f"sym_{name}_N{n}",
                "kind": "unrestricted",
                "d": d,
                "N": n,
                "name": name,
                "deg_q": anf_degree_f2(q),
                "o": o,
                "K": o,
                "symmetric": True,
                "Z": q.count("0"),
                "q": q,
                "P": P,
                "floor_sym": hunt.floor_sym(d, n),
            })
        except Exception as exc:
            print(f"SYM_WITNESS_FAIL {name} {n} {exc}", flush=True)

    # capture witnesses
    for i, rec in enumerate(hunt.captures):
        if rec["N"] > 16 or remain() < 5:
            continue
        try:
            witnesses.append(save_witness(hunt, rec, f"capture_{i}"))
        except Exception as exc:
            print(f"CAPTURE_WITNESS_FAIL {exc}", flush=True)

    payload = {
        "wave": "13E",
        "seed": SEED,
        "evals": hunt.evals,
        "elapsed_s": round(time.time() - T0, 3),
        "captures": [
            {k: v for k, v in c.items() if k != "q"} | {"qhash_len": len(c.get("q", ""))}
            for c in hunt.captures
        ],
        "best": {
            f"d{d}_N{n}": {k: v for k, v in rec.items() if k != "q"}
            for (d, n), rec in hunt.best.items()
        },
        "rows": hunt.rows,
        "e2_unres": e2_unres,
        "block_rows": block_rows,
        "muse_e2_osym": muse,
        "witnesses": witnesses,
        "muse_checks": {
            "o_sym_26": next(r["o_sym_e2"] for r in muse if r["N"] == 26),
            "o_sym_53": next(r["o_sym_e2"] for r in muse if r["N"] == 53),
            "o_sym_80": next(r["o_sym_e2"] for r in muse if r["N"] == 80),
        },
    }
    (ART / "hunt.json").write_text(json.dumps(payload))
    # lighter summary without huge row dump of q
    summary = {
        "evals": hunt.evals,
        "elapsed_s": payload["elapsed_s"],
        "n_captures": len(hunt.captures),
        "captures": payload["captures"],
        "best": payload["best"],
        "e2_unres": e2_unres,
        "muse_checks": payload["muse_checks"],
        "block_beats": [r for r in block_rows if r["beats_N4"] or r["beats_e2"]],
        "n_witnesses": len(witnesses),
        "n_block_rows": len(block_rows),
    }
    (ART / "summary.json").write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary, indent=2), flush=True)
    print(f"HUNT_DONE t={time.time()-T0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
