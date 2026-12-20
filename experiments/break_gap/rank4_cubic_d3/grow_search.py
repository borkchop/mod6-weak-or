#!/usr/bin/env python3
"""Grow valid rank-r cubic weak-OR pairs by adding columns / local mutation."""
from __future__ import annotations

import argparse
import itertools
import random
import subprocess
from pathlib import Path


def parse_instance(text: str):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip() and not ln.startswith("q_")]
    N, R = map(int, lines[0].split())
    B = list(map(int, lines[1].split()))
    cols = [tuple(map(int, ln.split())) for ln in lines[2 : 2 + N]]
    return N, R, B, cols


def format_instance(N, R, B, cols) -> str:
    out = [f"{N} {R}", " ".join(map(str, B))]
    out += [" ".join(map(str, c)) for c in cols]
    return "\n".join(out) + "\n"


def solve(N, R, B, cols, dump=False):
    inp = format_instance(N, R, B, cols)
    cmd = ["./solve_pair"] + (["--dump"] if dump else [])
    p = subprocess.run(cmd, input=inp.encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    line = p.stdout.decode().strip().splitlines()[0]
    parts = dict(tok.split("=") for tok in line.split())
    return int(parts["q_exists"]) == 1, parts, p.stdout.decode()


def all_columns(R, nonzero=True):
    cols = []
    for v in itertools.product(range(3), repeat=R):
        if nonzero and all(x == 0 for x in v):
            continue
        cols.append(v)
    return cols


def grow_once(N, R, B, cols, beam):
    parents = [(cols, None)]
    # beam of valid column lists
    found = []
    candidates = all_columns(R)
    scored = []
    for c in candidates:
        ok, parts, _ = solve(N + 1, R, B, cols + [c])
        if ok:
            found.append(cols + [c])
            scored.append((int(parts["zeros_b"]), cols + [c]))
    scored.sort()
    return found, scored[:beam]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--instance", required=True)
    ap.add_argument("--target", type=int, required=True)
    ap.add_argument("--beam", type=int, default=12)
    ap.add_argument("--mutate", type=int, default=0, help="extra local mutations at target N")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", default="grown_witness.txt")
    args = ap.parse_args()
    random.seed(args.seed)

    N, R, B, cols = parse_instance(Path(args.instance).read_text())
    ok, parts, _ = solve(N, R, B, cols)
    print(f"start N={N} ok={ok} {parts}", flush=True)
    if not ok:
        raise SystemExit("start instance invalid")

    beam_states = [cols]
    while N < args.target:
        next_states = []
        seen = set()
        for parent in beam_states:
            found, scored = grow_once(N, R, B, parent, args.beam)
            print(f"  grow {N}->{N+1} parent_ok extensions={len(found)}", flush=True)
            for z, st in scored:
                key = tuple(sorted(st))
                if key in seen:
                    continue
                seen.add(key)
                next_states.append(st)
        if not next_states:
            print(f"NO extension to N={N+1}", flush=True)
            Path(args.out).write_text(format_instance(N, R, B, beam_states[0]))
            return
        # keep a diverse beam: unique up to sorted columns, cap
        beam_states = next_states[: args.beam]
        N += 1
        print(f"reached N={N} beam={len(beam_states)}", flush=True)
        Path(args.out).write_text(format_instance(N, R, B, beam_states[0]))

    # optional mutation hillclimb at target
    cols = beam_states[0]
    if args.mutate:
        candidates = all_columns(R)
        for it in range(args.mutate):
            i = random.randrange(N)
            c = random.choice(candidates)
            new = list(cols)
            new[i] = c
            ok, parts, _ = solve(N, R, B, new)
            if ok:
                cols = new
        Path(args.out).write_text(format_instance(N, R, B, cols))

    ok, parts, dump = solve(N, R, B, cols, dump=True)
    print("FINAL", parts, flush=True)
    print(dump)
    Path(args.out).write_text(format_instance(N, R, B, cols))


if __name__ == "__main__":
    main()
