#!/usr/bin/env python3
"""SAT-screen random high-rank h at given N,d. Logs data/random_screen.jsonl."""
import os, sys, json, random, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sat_fixed_h import solve_fixed_h, polar_rank

def random_h(N, d, rng, rankmin=4):
    mons = []
    for r in range(1, d + 1):
        dens = 0.45 if r <= 2 else (0.18 if r == 3 else 0.08)
        for comb in itertools.combinations(range(N), r):
            if rng.random() < dens:
                mons.append(sum(1 << i for i in comb))
    if d >= 2 and polar_rank(N, mons) < rankmin:
        # force a matching of rank >= 4
        for i in range(0, min(N - 1, 8), 2):
            mons.append((1 << i) | (1 << (i + 1)))
    return sorted(set(mons))

def main():
    N = int(sys.argv[1]); d = int(sys.argv[2]); n = int(sys.argv[3])
    tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 20.0
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    rng = random.Random(seed)
    logp = os.path.join(HERE, 'data', f'random_screen_N{N}_d{d}.jsonl')
    os.makedirs(os.path.join(HERE, 'data'), exist_ok=True)
    hits = 0
    with open(logp, 'a') as log:
        for i in range(n):
            masks = random_h(N, d, rng, 4 if d >= 2 else 0)
            rec, w = solve_fixed_h(N, d, masks, time_limit=tlim)
            rec['i'] = i; rec['seed'] = seed
            print(json.dumps(rec), flush=True)
            log.write(json.dumps(rec) + '\n'); log.flush()
            if w:
                hits += 1
                path = os.path.join(HERE, 'witnesses', f'HIT_rand_N{N}_d{d}_{seed}_{i}.json')
                json.dump(w, open(path, 'w'))
                print('HIT', path, flush=True)
    print(json.dumps({'done': True, 'N': N, 'd': d, 'n': n, 'hits': hits}))

if __name__ == '__main__':
    main()
