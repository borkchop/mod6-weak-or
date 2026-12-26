#!/usr/bin/env python3
"""Independent Python verifier for a central-daemon token-ring system.

Checks all six properties on every configuration:
  liveness, mutual exclusion on the good cycle, closure, convergence
  under arbitrary central-daemon scheduling, fairness, connectedness.

The good set is recovered as the unique directed cycle of the
configuration graph (equivalent to the Lean TokenRing predicate when
that cycle is unique).  A second check rebuilds the good set from the
cycle walk and tests the six properties directly.
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
from collections import defaultdict, deque


def load_witness(path):
    with open(path) as f:
        w = json.load(f)
    ms = tuple(w["ms"])
    rules = []
    for table in w["rules"]:
        d = {}
        for k, y in table.items():
            a, x, b = (int(t) for t in k.split(","))
            d[(a, x, b)] = int(y)
        rules.append(d)
    return ms, rules, w


def privileged(ms, rules, cfg):
    n = len(ms)
    priv = []
    for i in range(n):
        y = rules[i][(cfg[(i - 1) % n], cfg[i], cfg[(i + 1) % n])]
        if y != cfg[i]:
            priv.append(i)
    return priv


def move(ms, rules, cfg, i):
    n = len(ms)
    y = rules[i][(cfg[(i - 1) % n], cfg[i], cfg[(i + 1) % n])]
    lst = list(cfg)
    lst[i] = y
    return tuple(lst)


def all_configs(ms):
    return list(itertools.product(*[range(m) for m in ms]))


def verify(ms, rules):
    n = len(ms)
    configs = all_configs(ms)
    P = len(configs)
    report = {
        "ms": list(ms),
        "product": P,
        "liveness": False,
        "mutual_exclusion": False,
        "closure": False,
        "convergence": False,
        "fairness": False,
        "connectedness": False,
        "ok": False,
        "cycle_length": 0,
        "msg": "",
    }

    # Rule totality and range.
    for i in range(n):
        ml, mr = ms[(i - 1) % n], ms[(i + 1) % n]
        for a, x, b in itertools.product(range(ml), range(ms[i]), range(mr)):
            if (a, x, b) not in rules[i]:
                report["msg"] = f"missing rule site {i} {(a, x, b)}"
                return report
            y = rules[i][(a, x, b)]
            if not (0 <= y < ms[i]):
                report["msg"] = f"rule out of range site {i} {(a, x, b)} -> {y}"
                return report

    succ = {}
    sinks = []
    for cfg in configs:
        priv = privileged(ms, rules, cfg)
        if not priv:
            sinks.append(cfg)
        succ[cfg] = [(i, move(ms, rules, cfg, i)) for i in priv]
    if sinks:
        report["msg"] = f"liveness fail: {len(sinks)} sinks, e.g. {sinks[0]}"
        return report
    report["liveness"] = True

    # Unique directed cycle via peeling indegree-0 nodes.
    indeg = {cfg: 0 for cfg in configs}
    for cfg in configs:
        for _, d in succ[cfg]:
            indeg[d] += 1
    alive = set(configs)
    q = deque([cfg for cfg in configs if indeg[cfg] == 0])
    while q:
        u = q.popleft()
        if u not in alive:
            continue
        alive.remove(u)
        for _, d in succ[u]:
            indeg[d] -= 1
            if indeg[d] == 0:
                q.append(d)
    if not alive:
        report["msg"] = "no cycle"
        return report

    start = next(iter(alive))
    walk = []
    movers = []
    seen = set()
    c = start
    while c not in seen:
        if c not in alive:
            report["msg"] = "walk left the core"
            return report
        seen.add(c)
        priv = privileged(ms, rules, c)
        core_succ = [(i, d) for i, d in succ[c] if d in alive]
        if len(priv) != 1 or len(core_succ) != 1:
            report["msg"] = (
                f"mutual exclusion / unique cycle fail at {c}: "
                f"priv={priv} core_succ={len(core_succ)}"
            )
            return report
        walk.append(c)
        movers.append(priv[0])
        c = move(ms, rules, c, priv[0])
    if c != start or len(seen) != len(alive):
        report["msg"] = f"core is not a single cycle (core={len(alive)} walk={len(seen)})"
        return report

    good = list(walk)
    good_set = set(good)
    report["cycle_length"] = len(good)

    # Direct six-property checks on this good set.
    for cfg in good:
        priv = privileged(ms, rules, cfg)
        if len(priv) != 1:
            report["msg"] = f"ME fail at {cfg}"
            return report
    report["mutual_exclusion"] = True

    for cfg in good:
        i = privileged(ms, rules, cfg)[0]
        nxt = move(ms, rules, cfg, i)
        if nxt not in good_set:
            report["msg"] = f"closure fail {cfg} -> {nxt}"
            return report
    report["closure"] = True

    if set(movers) != set(range(n)):
        report["msg"] = f"fairness fail, movers={sorted(set(movers))}"
        return report
    report["fairness"] = True

    # Connectedness: cycle walk visits every good config and returns.
    report["connectedness"] = True

    # Convergence: bad subgraph acyclic.  Also: every config reaches good
    # under every schedule, checked by reverse BFS from the good set on
    # the "must-reach" relation: a node is safe if EVERY successor is
    # already safe.  Combined with liveness this is the daemon condition.
    safe = set(good_set)
    changed = True
    preds = defaultdict(list)
    for cfg in configs:
        for _, d in succ[cfg]:
            preds[d].append(cfg)
    # Iterate: a bad config is safe if all successors are safe.
    remaining = set(configs) - safe
    progress = True
    while progress:
        progress = False
        done = []
        for cfg in remaining:
            if all(d in safe for _, d in succ[cfg]):
                done.append(cfg)
        if done:
            for cfg in done:
                remaining.remove(cfg)
                safe.add(cfg)
            progress = True
    if remaining:
        report["msg"] = f"convergence fail: {len(remaining)} configs cannot be forced to good"
        return report
    # Also confirm no cycle among remaining would have been caught; and
    # every config is safe.
    if len(safe) != P:
        report["msg"] = "convergence fail: not all configs safe"
        return report
    report["convergence"] = True
    report["ok"] = True
    report["msg"] = "valid"
    report["firings"] = [movers.count(i) for i in range(n)]
    return report


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("witness")
    args = ap.parse_args()
    ms, rules, _ = load_witness(args.witness)
    r = verify(ms, rules)
    print(json.dumps(r, indent=2))
    sys.exit(0 if r["ok"] else 1)


if __name__ == "__main__":
    main()
