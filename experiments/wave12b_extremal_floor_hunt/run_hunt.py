#!/usr/bin/env python3
"""Non-symmetric adversarial floor hunt. Hard 170s."""
from __future__ import annotations

import random
import time
from pathlib import Path

from scanlib import (
    ART,
    anf_degree_f2,
    compile_engine,
    e123_anf,
    eval_anf,
    mask_name,
    monomials_upto,
    origin_degree,
    origin_le,
    parse_anatomy,
    q_sym_mask,
    qhash,
    run_engine,
    weight_mod_zero,
    write_q,
)

T0 = time.time()
DEADLINE = T0 + 170
SEED = 20261221


def remain() -> float:
    return DEADLINE - time.time()


def product_q(n: int, mons_a, mons_b) -> str:
    qa = eval_anf(n, mons_a)
    qb = eval_anf(n, mons_b)
    return "".join("1" if qa[i] == "1" and qb[i] == "1" else "0" for i in range(1 << n))


def restrict_vars(n: int, mons, offset: int, width: int) -> list[int]:
    out = []
    for m in mons:
        mm = 0
        ok = True
        for i in range(width):
            # local monomial bits remapped? here mons are already global
            pass
        out.append(m)
    return out


def block_poly(n: int, blocks: list[tuple[int, int, list[int]]]) -> str:
    """Sum of polynomials on disjoint coordinate blocks. Each item is (start, width, local monomials)."""
    global_mons = []
    for start, width, local in blocks:
        for m in local:
            gm = 0
            for i in range(width):
                if m & (1 << i):
                    gm |= 1 << (start + i)
            global_mons.append(gm)
    return eval_anf(n, global_mons)


def local_e123(width: int) -> list[int]:
    return monomials_upto(width, 3)


def local_e14(width: int) -> list[int]:
    mons = []
    for i in range(width):
        mons.append(1 << i)
    from itertools import combinations

    for comb in combinations(range(width), 4):
        m = 0
        for i in comb:
            m |= 1 << i
        mons.append(m)
    return mons


def quadratic_anf(n: int, edges, linears=()) -> list[int]:
    mons = [1 << i for i in linears]
    for i, j in edges:
        mons.append((1 << i) | (1 << j))
    return mons


class Hunter:
    def __init__(self):
        self.rows = []
        self.best = {}  # (d,n) -> rec
        self.qdir = ART / "qbits"
        self.qdir.mkdir(parents=True, exist_ok=True)
        self.seen = set()
        self.evals = 0

    def consider(self, d: int, n: int, name: str, q: str, exact: bool = True) -> dict | None:
        if remain() < 3:
            return None
        if q[0] != "0" or len(q) != 1 << n:
            return None
        key = (n, q)
        if key in self.seen:
            return None
        self.seen.add(key)
        deg = anf_degree_f2(q)
        if deg > d or deg == 0:
            return None
        path = self.qdir / f"tmp_N{n}.q"
        write_q(path, q)
        target = self.best.get((d, n), {}).get("o")
        # Screen: if we already have a champion, first test whether this can beat or tie it.
        o = None
        if n >= 16 and not exact:
            # cheap beat-screen against current champion, else skip exact o
            cap = 3 if target is None else target - 1
            if cap >= 0 and not origin_le(n, path, cap, timeout=min(20, remain() - 1)):
                # cannot beat current champion; record a screened row without exact o
                rec = {
                    "d": d,
                    "N": n,
                    "name": name,
                    "deg": deg,
                    "Z": q.count("0"),
                    "o": "",
                    "screen": f"o>{cap}",
                    "qhash": qhash(q),
                    "q": q,
                }
                self.rows.append(rec)
                self.evals += 1
                return rec
        o = origin_degree(n, path, timeout=min(40, max(4, remain() - 1)))
        self.evals += 1
        rec = {
            "d": d,
            "N": n,
            "name": name,
            "deg": deg,
            "Z": q.count("0"),
            "o": o,
            "screen": "exact",
            "qhash": qhash(q),
            "q": q,
        }
        self.rows.append(rec)
        cur = self.best.get((d, n))
        if cur is None or o < cur["o"] or (o == cur["o"] and rec["Z"] < cur["Z"]):
            self.best[(d, n)] = rec
            write_q(self.qdir / f"best_d{d}_N{n}.q", q)
            print(f"BEST d={d} N={n} o={o} Z={rec['Z']} {name} t={time.time()-T0:.2f}s", flush=True)
        return rec

    def seed_symmetric(self, d: int, n: int) -> None:
        for mask in range(1, 1 << d):
            q = q_sym_mask(mask, n)
            self.consider(d, n, mask_name(mask), q, exact=True)

    def seed_named(self, d: int, n: int) -> None:
        if d >= 3:
            self.consider(d, n, "wt_mod_4", weight_mod_zero(n, 4), exact=True)
            # e123 + one linear
            mons = e123_anf(n) + [1]
            # e123 already contains x0; adding x0 cancels it
            mons = [m for m in e123_anf(n) if m != 1]
            self.consider(d, n, "e123_drop_x0", eval_anf(n, mons), exact=True)
            self.consider(d, n, "e123_plus_x0x1", eval_anf(n, e123_anf(n) + [3]), exact=True)
            # cancel one cubic
            cubic = 7  # x0 x1 x2
            mons = [m for m in e123_anf(n) if m != cubic]
            self.consider(d, n, "e123_drop_x0x1x2", eval_anf(n, mons), exact=True)
        if d >= 4:
            self.consider(d, n, "wt_mod_8", weight_mod_zero(n, 8), exact=True)
            self.consider(d, n, "e1+e4", q_sym_mask(0b1001, n), exact=True)

    def seed_blocks(self, d: int, n: int) -> None:
        if d >= 3:
            for a in range(3, n - 2):
                b = n - a
                if b < 3:
                    continue
                q = block_poly(n, [(0, a, local_e123(a)), (a, b, local_e123(b))])
                self.consider(d, n, f"e123_{a}+e123_{b}", q, exact=(n < 16))
            # one unused bit
            if n >= 4:
                q = block_poly(n, [(0, n - 1, local_e123(n - 1))])
                self.consider(d, n, "e123_unused1", q, exact=True)
        if d >= 4:
            for a in range(4, n - 3):
                b = n - a
                q = block_poly(n, [(0, a, local_e14(a)), (a, b, local_e14(b))])
                self.consider(d, n, f"e14_{a}+e14_{b}", q, exact=(n < 16))

    def seed_products(self, d: int, n: int) -> None:
        if d < 4:
            return
        # two quadratics on halves / interleaved
        half = n // 2
        edges1 = [(i, i + 1) for i in range(0, half - 1)]
        edges2 = [(i, i + 1) for i in range(half, n - 1)]
        q1 = quadratic_anf(n, edges1, linears=range(half))
        q2 = quadratic_anf(n, edges2, linears=range(half, n))
        self.consider(4, n, "Qpath_half_product", product_q(n, q1, q2), exact=True)
        # complete-ish matchings
        edges_a = [(i, (i + 1) % n) for i in range(0, n, 2)]
        edges_b = [(i, (i + 1) % n) for i in range(1, n, 2)]
        self.consider(
            4,
            n,
            "Qmatch_product",
            product_q(n, quadratic_anf(n, edges_a), quadratic_anf(n, edges_b)),
            exact=True,
        )
        # (e1+e2) * (e1+e2) is degree 4 and equals 0 when either factor vanishes? product over F2
        e12 = monomials_upto(n, 2)
        self.consider(4, n, "e12_square", product_q(n, e12, e12), exact=True)
        # L * C
        linear = [1]  # x0
        cubic = e123_anf(n)
        self.consider(4, n, "x0_times_e123", product_q(n, linear, cubic), exact=True)
        linear_all = [1 << i for i in range(n)]  # e1
        self.consider(4, n, "e1_times_e123", product_q(n, linear_all, cubic), exact=True)
        self.consider(4, n, "e1_times_e14", product_q(n, linear_all, local_e14(n)), exact=True)
        # two e123? degree up to 6, skip if deg>4
        # quadratic * quadratic random
        rng = random.Random(SEED + n)
        for s in range(8):
            edges = []
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.35:
                        edges.append((i, j))
            qa = quadratic_anf(n, edges, linears=[i for i in range(n) if rng.random() < 0.4])
            edges = []
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.35:
                        edges.append((i, j))
            qb = quadratic_anf(n, edges, linears=[i for i in range(n) if rng.random() < 0.4])
            self.consider(4, n, f"Qrand_product_{s}", product_q(n, qa, qb), exact=(n < 16))

    def seed_hybrids(self, d: int, n: int) -> None:
        # mod-4 vanishing on a prefix, free bits on the rest: still symmetric-ish
        if d >= 3 and n >= 8:
            pref = n - 2
            mons = []
            for m in monomials_upto(pref, 3):
                mons.append(m)
            self.consider(d, n, "e123_prefix", eval_anf(n, mons), exact=True)
        # two mod-4 blocks already covered
        # cyclic consecutive cubic
        if d >= 3:
            mons = []
            for i in range(n):
                mons.append((1 << i) | (1 << ((i + 1) % n)) | (1 << ((i + 2) % n)))
            self.consider(d, n, "cyclic_triples", eval_anf(n, mons), exact=(n < 16))
        # disjoint triples
        if d >= 3:
            mons = []
            for i in range(0, n - 2, 3):
                mons.append((1 << i) | (1 << (i + 1)) | (1 << (i + 2)))
            self.consider(d, n, "disjoint_triples", eval_anf(n, mons), exact=True)

    def local_search(self, d: int, n: int, steps: int) -> None:
        rng = random.Random(SEED + 17 * d + n)
        mons = monomials_upto(n, d)
        # start from current best ANF if possible; else e123 / e1+e4
        if d == 3:
            start = set(e123_anf(n))
        else:
            start = set(local_e14(n))
        cur_set = set(start)
        q = eval_anf(n, cur_set)
        rec = self.consider(d, n, "ls_start", q, exact=True)
        cur_o = rec["o"] if rec and rec["o"] != "" else 10**9
        for step in range(steps):
            if remain() < 4:
                break
            m = rng.choice(mons)
            nxt = set(cur_set)
            if m in nxt:
                nxt.remove(m)
            else:
                nxt.add(m)
            q2 = eval_anf(n, nxt)
            if n >= 16:
                # only accept a move if it can beat or tie current o
                path = self.qdir / f"tmp_N{n}.q"
                write_q(path, q2)
                if cur_o < 10**9 and not origin_le(n, path, cur_o, timeout=min(15, remain() - 1)):
                    continue
            rec = self.consider(d, n, f"ls_{step}", q2, exact=True)
            if rec and rec["o"] != "" and rec["o"] <= cur_o:
                cur_set = nxt
                cur_o = rec["o"]

    def random_samples(self, d: int, n: int, count: int) -> None:
        rng = random.Random(SEED + 1000 * d + n)
        mons = monomials_upto(n, d)
        for s in range(count):
            if remain() < 4:
                break
            dens = 0.15 + 0.7 * rng.random()
            chosen = [m for m in mons if rng.random() < dens]
            if not chosen:
                continue
            q = eval_anf(n, chosen)
            self.consider(d, n, f"rand_{s}", q, exact=(n < 16))


def anatomy_for(d: int, n: int, hunter: Hunter) -> str:
    rec = hunter.best[(d, n)]
    qpath = hunter.qdir / f"best_d{d}_N{n}.q"
    seppath = ART / "seps" / f"best_d{d}_N{n}.sep"
    seppath.parent.mkdir(parents=True, exist_ok=True)
    text = run_engine(
        ["anatomy", str(n), str(qpath), str(seppath), "6"],
        timeout=min(40, max(8, remain() - 1)),
    )
    (ART / "anatomy_raw" ).mkdir(parents=True, exist_ok=True)
    (ART / "anatomy_raw" / f"best_d{d}_N{n}.txt").write_text(text)
    parsed = parse_anatomy(text)
    return (
        f"{d}\t{n}\t{rec['name']}\t{parsed['deg']}\t{parsed['Z']}\t{parsed['o']}\t"
        f"{parsed['dim_coord']}\t{parsed['dim_disjoint']}\t{parsed['disjoint_exact']}\t"
        f"{parsed['sep']['deg']}\t{parsed['sep']['supp']}\t{parsed['sep']['n2']}\t"
        f"{parsed['sep']['symmetric']}\t{parsed['anfterms']}\t{rec['qhash']}"
    )


def main() -> None:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    hunter = Hunter()
    jobs = [(3, 12), (3, 14), (3, 16), (4, 10), (4, 12), (4, 14)]
    for d, n in jobs:
        if remain() < 8:
            print(f"HUNT_STOP before d={d} N={n}", flush=True)
            break
        print(f"JOB d={d} N={n} remain={remain():.1f}s", flush=True)
        hunter.seed_symmetric(d, n)
        hunter.seed_named(d, n)
        hunter.seed_blocks(d, n)
        hunter.seed_products(d, n)
        hunter.seed_hybrids(d, n)
        # local search / random budgets by cost
        if n <= 12:
            hunter.local_search(d, n, 250)
            hunter.random_samples(d, n, 80)
        elif n <= 14:
            hunter.local_search(d, n, 80)
            hunter.random_samples(d, n, 30)
        else:
            hunter.local_search(d, n, 25)
            hunter.random_samples(d, n, 20)
        print(f"JOB_DONE d={d} N={n} best_o={hunter.best[(d,n)]['o']} evals={hunter.evals} t={time.time()-T0:.2f}s", flush=True)

    # write hunt log
    lines = ["d\tN\tname\tdeg\tZ\to\tscreen\tqhash"]
    for rec in hunter.rows:
        lines.append(
            f"{rec['d']}\t{rec['N']}\t{rec['name']}\t{rec['deg']}\t{rec['Z']}\t{rec['o']}\t{rec['screen']}\t{rec['qhash']}"
        )
    (ART / "hunt.tsv").write_text("\n".join(lines) + "\n")

    best_lines = ["d\tN\tname\tdeg\tZ\to\tqhash"]
    for d, n in jobs:
        if (d, n) not in hunter.best:
            continue
        rec = hunter.best[(d, n)]
        best_lines.append(
            f"{d}\t{n}\t{rec['name']}\t{rec['deg']}\t{rec['Z']}\t{rec['o']}\t{rec['qhash']}"
        )
    (ART / "best.tsv").write_text("\n".join(best_lines) + "\n")

    anat = [
        "d\tN\tname\tdeg\tZ\to\tdim_coord\tdim_disjoint\tdisjoint_exact\tsep_deg\tsep_supp\tsep_n2\tsep_sym\tsep_anfterms\tqhash"
    ]
    for d, n in jobs:
        if (d, n) not in hunter.best or remain() < 8:
            continue
        try:
            anat.append(anatomy_for(d, n, hunter))
            print(f"ANATOMY d={d} N={n} t={time.time()-T0:.2f}s", flush=True)
        except Exception as exc:
            print(f"ANATOMY_FAIL d={d} N={n} {exc}", flush=True)
    (ART / "anatomy.tsv").write_text("\n".join(anat) + "\n")
    print(f"HUNT_DONE evals={hunter.evals} t={time.time()-T0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
