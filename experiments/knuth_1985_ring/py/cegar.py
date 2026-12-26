#!/usr/bin/env python3
"""CEGAR search: SAT finds a live rule family (and optionally a marked
good cycle); the exhaustive graph checker returns a bad cycle or sink;
blocking clauses forbid that exact rule assignment; repeat.

Two modes:
  rules   only rule one-hot + liveness.  Fast models, many iterations.
  cycle   also encode a marked good set with ME, closure, predecessor,
          fairness, and the 0^n / root normalisation.  Convergence is
          left to CEGAR.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import sys
import time

from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify import verify  # noqa: E402


def parse_ms(s):
    return tuple(int(x) for x in s.split(","))


class Enc:
    def __init__(self, ms, mode="cycle", root=0):
        self.ms = ms
        self.n = len(ms)
        self.mode = mode
        self.root = root
        self.nv = 0
        self.clauses = []
        self.R = {}  # (i,a,x,b,y) -> var
        self._build()

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, cl):
        self.clauses.append(cl)

    def _build(self):
        ms, n = self.ms, self.n
        for i in range(n):
            ml, mr = ms[(i - 1) % n], ms[(i + 1) % n]
            for a, x, b in itertools.product(range(ml), range(ms[i]), range(mr)):
                vs = []
                for y in range(ms[i]):
                    v = self.new()
                    self.R[(i, a, x, b, y)] = v
                    vs.append(v)
                self.add(vs)
                for p in range(len(vs)):
                    for q in range(p + 1, len(vs)):
                        self.add([-vs[p], -vs[q]])
        configs = list(itertools.product(*[range(m) for m in ms]))
        self.configs = configs
        self.index = {c: i for i, c in enumerate(configs)}
        # liveness
        for c in configs:
            stay = [self.R[(i, c[i - 1], c[i], c[(i + 1) % n], c[i])] for i in range(n)]
            self.add([-s for s in stay])
        if self.mode != "cycle":
            return
        P = len(configs)
        self.g0 = self.nv + 1
        self.nv += P
        g = lambda ci: self.g0 + ci
        base = tuple([0] * n)
        bidx = self.index[base]
        self.add([g(bidx)])
        # root normalisation
        for i in range(n):
            tl, tx, tr = base[i - 1], base[i], base[(i + 1) % n]
            if i == self.root:
                self.add([self.R[(i, tl, tx, tr, 1)]])
            else:
                self.add([self.R[(i, tl, tx, tr, tx)]])
        preds = [[] for _ in range(P)]
        fair = [[] for _ in range(n)]
        for ci, c in enumerate(configs):
            gc = g(ci)
            stay = [self.R[(i, c[i - 1], c[i], c[(i + 1) % n], c[i])] for i in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    self.add([-gc, stay[i], stay[j]])
            for i in range(n):
                a, x, b = c[i - 1], c[i], c[(i + 1) % n]
                for y in range(ms[i]):
                    if y == x:
                        continue
                    e = self.R[(i, a, x, b, y)]
                    dest = list(c)
                    dest[i] = y
                    di = self.index[tuple(dest)]
                    self.add([-gc, -e, g(di)])
                    pe = self.new()
                    self.add([-pe, gc])
                    self.add([-pe, e])
                    preds[di].append(pe)
                    fair[i].append(pe)
        for ci in range(P):
            self.add([-g(ci)] + preds[ci])
        for i in range(n):
            self.add(fair[i])

    def decode(self, model):
        tru = set(v for v in model if v > 0)
        rules = []
        ms, n = self.ms, self.n
        for i in range(n):
            d = {}
            ml, mr = ms[(i - 1) % n], ms[(i + 1) % n]
            for a, x, b in itertools.product(range(ml), range(ms[i]), range(mr)):
                chosen = None
                for y in range(ms[i]):
                    if self.R[(i, a, x, b, y)] in tru:
                        chosen = y
                        break
                d[(a, x, b)] = chosen
            rules.append(d)
        return rules

    def block_moves(self, rules, steps):
        """Block a list of (cfg, mover) steps.  mover < 0 means a sink:
        every site stays.  The clause forbids the conjunction of the
        responsible rule outputs."""
        n = self.n
        lits = []
        seen = set()
        for c, mover in steps:
            sites = range(n) if mover < 0 else [mover]
            for i in sites:
                a, x, b = c[i - 1], c[i], c[(i + 1) % n]
                y = rules[i][(a, x, b)]
                key = (i, a, x, b, y)
                if key not in seen:
                    seen.add(key)
                    lits.append(-self.R[key])
        return lits or None


def find_blocking_steps(ms, rules, limit=12):
    """Return a list of step-lists to block.  Each step is (cfg, mover).
    A sink is [(cfg, -1)].  Empty means the rule family is valid."""
    n = len(ms)
    configs = list(itertools.product(*[range(m) for m in ms]))

    def priv(cfg):
        out = []
        for i in range(n):
            y = rules[i][(cfg[i - 1], cfg[i], cfg[(i + 1) % n])]
            if y != cfg[i]:
                out.append(i)
        return out

    def mv(cfg, i):
        y = rules[i][(cfg[i - 1], cfg[i], cfg[(i + 1) % n])]
        lst = list(cfg)
        lst[i] = y
        return tuple(lst)

    succ = {}
    move_of = {}
    for cfg in configs:
        p = priv(cfg)
        if not p:
            return [[(cfg, -1)]]
        succ[cfg] = []
        for i in p:
            d = mv(cfg, i)
            succ[cfg].append(d)
            move_of[(cfg, d)] = i

    # Iterative DFS with an explicit stack; extract up to `limit` cycles.
    WHITE, GRAY, BLACK = 0, 1, 2
    color = {c: WHITE for c in configs}
    cycles = []

    for root in configs:
        if color[root] != WHITE:
            continue
        stack = [(root, 0)]
        color[root] = GRAY
        while stack and len(cycles) < limit:
            u, idx = stack[-1]
            if idx >= len(succ[u]):
                color[u] = BLACK
                stack.pop()
                continue
            stack[-1] = (u, idx + 1)
            v = succ[u][idx]
            if color[v] == GRAY:
                # Cycle v -> ... -> u -> v along the current DFS stack.
                nodes = []
                for w, _ in stack:
                    if nodes or w == v:
                        nodes.append(w)
                steps = []
                for a, b in zip(nodes, nodes[1:] + nodes[:1]):
                    steps.append((a, move_of[(a, b)]))
                cycles.append(steps)
            elif color[v] == WHITE:
                color[v] = GRAY
                stack.append((v, 0))
        if len(cycles) >= limit:
            break
    return cycles


def rules_to_witness(ms, rules, path, provenance):
    tables = []
    n = len(ms)
    for i in range(n):
        tables.append({f"{a},{x},{b}": y for (a, x, b), y in sorted(rules[i].items())})
    P = 1
    for m in ms:
        P *= m
    w = {
        "ms": list(ms),
        "product": P,
        "rules": tables,
        "provenance": provenance,
    }
    with open(path, "w") as f:
        json.dump(w, f, indent=2)
        f.write("\n")


def run(ms, mode="cycle", root=0, timeout=60, max_iter=100000, solver_name="cadical195",
        out_witness=None, log_every=50):
    enc = Enc(ms, mode=mode, root=root)
    t0 = time.time()
    n_block = 0
    with Solver(name=solver_name, bootstrap_with=enc.clauses) as sat:
        it = 0
        while it < max_iter and (time.time() - t0) < timeout:
            it += 1
            if not sat.solve():
                return {
                    "ms": list(ms), "mode": mode, "root": root, "status": "UNSATISFIABLE",
                    "iters": it, "blocks": n_block, "time_s": round(time.time() - t0, 3),
                    "complete_unsat": mode == "rules",
                    "note": (
                        "UNSAT in rules-mode CEGAR means no live rule family exists, "
                        "which is stronger than no valid system.  UNSAT in cycle-mode "
                        "means no valid system with the 0^n/root normalisation."
                    ),
                }
            model = sat.get_model()
            rules = enc.decode(model)
            vr = verify(ms, rules)
            if vr["ok"]:
                rec = {
                    "ms": list(ms), "mode": mode, "root": root, "status": "SATISFIABLE",
                    "verified": True, "cycle_length": vr["cycle_length"],
                    "iters": it, "blocks": n_block, "time_s": round(time.time() - t0, 3),
                }
                if out_witness:
                    rules_to_witness(ms, rules, out_witness, "cegar.py " + mode)
                    rec["witness"] = out_witness
                return rec
            blocks = find_blocking_steps(ms, rules)
            blocked = 0
            if not blocks:
                # verify failed for another reason; freeze the whole rule table
                steps = []
                configs = list(itertools.product(*[range(m) for m in ms]))
                for cfg in configs:
                    steps.append((cfg, -1))
                cl = enc.block_moves(rules, steps)
                if cl:
                    sat.add_clause(cl)
                    blocked += 1
            else:
                for steps in blocks:
                    cl = enc.block_moves(rules, steps)
                    if cl:
                        sat.add_clause(cl)
                        blocked += 1
            n_block += blocked
            if it % log_every == 0:
                print(
                    f"  iter {it} blocks {n_block} last={vr['msg'][:80]} "
                    f"t={time.time()-t0:.1f}s",
                    flush=True,
                )
        return {
            "ms": list(ms), "mode": mode, "root": root, "status": "UNKNOWN",
            "iters": it, "blocks": n_block, "time_s": round(time.time() - t0, 3),
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ms")
    ap.add_argument("--mode", default="cycle", choices=["cycle", "rules"])
    ap.add_argument("--root", type=int, default=0)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--max-iter", type=int, default=100000)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default="")
    ap.add_argument("--witness", default="")
    args = ap.parse_args()
    ms = parse_ms(args.ms)
    rec = run(ms, args.mode, args.root, args.timeout, args.max_iter, args.solver,
              args.witness or None)
    print(json.dumps(rec))
    if args.out:
        with open(args.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
    sys.exit(0 if rec.get("verified") or rec["status"] == "UNSATISFIABLE" else 1)


if __name__ == "__main__":
    main()
