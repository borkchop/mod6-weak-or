#!/usr/bin/env python3
"""Template-guided SAT hunt on n=7 products 576 and 648.

Templates are firing orders taken from the published n=6 product-288 and
n=7 product-864 good cycles.  The search realises each firing order as a
closed fair walk on the target alphabets, freezes the rule entries used on
that walk, and asks the complete encoder to fill the remaining rules.

A verified SAT model is a witness.  UNSAT or timeout excludes only the
templates that were tried.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
sys.path.insert(0, HERE)
from complete_sat import decide  # noqa: E402
from verify import load_witness, privileged, move  # noqa: E402

WITNESS_N6 = "/tmp/minimum-state-product/witnesses/witness_n6_p288.json"
WITNESS_N7 = "/tmp/minimum-state-product/witnesses/witness_n7_p864.json"

CLASSES_576 = [
    (2, 2, 2, 3, 2, 2, 6),
    (2, 2, 2, 3, 2, 3, 4),
    (2, 2, 2, 3, 2, 4, 3),
    (2, 2, 2, 3, 3, 2, 4),
    (2, 2, 3, 2, 2, 3, 4),
    (2, 2, 3, 2, 3, 2, 4),
    (2, 2, 3, 2, 4, 2, 3),
    (2, 2, 3, 3, 2, 2, 4),
]
CLASSES_648 = [
    (2, 2, 2, 3, 3, 3, 3),
    (2, 2, 3, 2, 3, 3, 3),
    (2, 2, 3, 3, 2, 3, 3),
    (2, 3, 2, 3, 2, 3, 3),
]


def recover_movers(ms, rules):
    n = len(ms)
    start = tuple([0] * n)
    c = start
    movers = []
    seen = set()
    while c not in seen:
        seen.add(c)
        priv = privileged(ms, rules, c)
        if len(priv) != 1:
            raise RuntimeError(f"witness cycle broken at {c}")
        i = priv[0]
        movers.append(i)
        c = move(ms, rules, c, i)
    if c != start:
        raise RuntimeError("witness walk did not close")
    return movers


def realise(ms, movers, max_solutions=8, node_limit=200000):
    """Find closed walks that follow `movers` from 0^n, branching on new values."""
    n = len(ms)
    start = tuple([0] * n)
    solutions = []
    nodes = 0

    def dfs(step, cfg, rules, path):
        nonlocal nodes
        nodes += 1
        if nodes > node_limit or len(solutions) >= max_solutions:
            return
        if step == len(movers):
            if cfg == start and len(set(movers)) == n:
                solutions.append((list(path), dict(rules)))
            return
        i = movers[step]
        a, x, b = cfg[i - 1], cfg[i], cfg[(i + 1) % n]
        key = (i, a, x, b)
        choices = [rules[key]] if key in rules else [y for y in range(ms[i]) if y != x]
        for y in choices:
            # other sites must be allowed to stay if their triple is already set
            ok = True
            new_rules = rules
            copied = False
            for j in range(n):
                if j == i:
                    continue
                aa, xx, bb = cfg[j - 1], cfg[j], cfg[(j + 1) % n]
                kj = (j, aa, xx, bb)
                if kj in rules and rules[kj] != xx:
                    ok = False
                    break
            if not ok:
                continue
            if not copied:
                new_rules = dict(rules)
                copied = True
            new_rules[key] = y
            for j in range(n):
                if j == i:
                    continue
                aa, xx, bb = cfg[j - 1], cfg[j], cfg[(j + 1) % n]
                new_rules[(j, aa, xx, bb)] = xx
            nxt = list(cfg)
            nxt[i] = y
            path.append((cfg, i, y))
            dfs(step + 1, tuple(nxt), new_rules, path)
            path.pop()

    dfs(0, start, {}, [])
    return solutions, nodes


def freeze_and_solve(ms, rules, timeout, solver, witness_path):
    lines = [f"{i} {a} {x} {b} {y}" for (i, a, x, b), y in sorted(rules.items())]
    fd, path = tempfile.mkstemp(prefix="tmpl_", suffix=".txt")
    os.close(fd)
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")
    try:
        return decide(ms, timeout=timeout, solver=solver, witness_out=witness_path, fixed=path)
    finally:
        os.remove(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--node-limit", type=int, default=100000)
    args = ap.parse_args()
    log_path = os.path.join(ROOT, "logs", "template_hunt_576_648.jsonl")
    os.makedirs(os.path.join(ROOT, "witnesses"), exist_ok=True)

    ms6, rules6, _ = load_witness(WITNESS_N6)
    ms7, rules7, _ = load_witness(WITNESS_N7)
    mov6 = recover_movers(ms6, rules6)
    mov7 = recover_movers(ms7, rules7)
    # Lift the n=6 firing order onto 7 sites by inserting the new site
    # once per occurrence gap: after the original cycle, fire site 6.
    templates = {
        "n7_864_movers": mov7,
        "n6_288_movers_plus_site6": mov6 + [6],
        "token_pass_7": list(range(7)),
        "token_pass_14": list(range(7)) + list(range(7)),
    }
    print("templates", {k: v for k, v in templates.items()}, flush=True)

    targets = CLASSES_576 + CLASSES_648
    for ms in targets:
        for name, movers in templates.items():
            if any(m >= 7 for m in movers):
                continue
            print(f"=== {ms} template {name} ===", flush=True)
            sols, nodes = realise(ms, movers, max_solutions=4, node_limit=args.node_limit)
            rec = {
                "ms": list(ms),
                "template": name,
                "movers": movers,
                "solutions": len(sols),
                "nodes": nodes,
            }
            print(json.dumps(rec), flush=True)
            for k, (path, rules) in enumerate(sols):
                wit = os.path.join(
                    ROOT, "witnesses",
                    f"template_{'_'.join(map(str, ms))}_{name}_{k}.json",
                )
                sat = freeze_and_solve(ms, rules, args.timeout, args.solver, wit)
                row = dict(rec)
                row["solution"] = k
                row["sat_status"] = sat.get("status")
                row["verified"] = sat.get("verified", False)
                row["complete"] = sat.get("complete")
                with open(log_path, "a") as f:
                    f.write(json.dumps(row) + "\n")
                print(json.dumps({x: row[x] for x in row if x != "movers"}), flush=True)
                if sat.get("verified"):
                    print("FOUND", wit, flush=True)
                    return 0
            if not sols:
                with open(log_path, "a") as f:
                    f.write(json.dumps(rec) + "\n")
    print("no template witness", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
