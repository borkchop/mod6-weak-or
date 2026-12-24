#!/usr/bin/env python3
"""Screen structured h families: local F-search, then exact SAT for F.

Writes data/family_screen.jsonl
"""
import os, sys, json, time, subprocess, glob

HERE = os.path.dirname(os.path.abspath(__file__))
ENGINE = os.path.join(HERE, 'engine')
HFAM = os.path.join(HERE, 'data', 'hfam')
LOG = os.path.join(HERE, 'data', 'family_screen.jsonl')

def load_masks(path):
    return [int(t) for t in open(path).read().split() if t.strip()]

def main():
    man = json.load(open(os.path.join(HERE, 'data', 'hfam_manifest.json')))
    sat_time = float(sys.argv[1]) if len(sys.argv) > 1 else 45.0
    ls_time = float(sys.argv[2]) if len(sys.argv) > 2 else 2.0
    onlyN = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    sys.path.insert(0, HERE)
    from sat_fixed_h import solve_fixed_h
    out = open(LOG, 'a')
    best = {}
    for rec in man:
        N, d, name = rec['N'], rec['d'], rec['name']
        if onlyN and N != onlyN:
            continue
        path = os.path.join(HFAM, name + '.txt')
        masks = load_masks(path)
        t0 = time.time()
        # local search F
        r = subprocess.run([ENGINE, 'hfile', str(N), str(d), path, str(ls_time), '1'],
                           cwd='/tmp', capture_output=True, text=True)
        ls_line = (r.stdout or '').strip().split('\n')[-1] if r.stdout else r.stderr
        ls_esc = None
        if 'escapes=' in ls_line:
            try:
                ls_esc = int(ls_line.split('escapes=')[1].split()[0])
            except Exception:
                pass
        sat_rec, w = solve_fixed_h(N, d, masks, time_limit=sat_time)
        row = dict(name=name, N=N, d=d, rank=rec['rank'], nmasks=rec['nmasks'],
                   ls_escapes=ls_esc, ls_line=ls_line, sat=sat_rec,
                   secs=round(time.time() - t0, 2))
        print(json.dumps(row), flush=True)
        out.write(json.dumps(row) + '\n'); out.flush()
        key = (N, d)
        if ls_esc is not None:
            best[key] = min(best.get(key, 10**9), ls_esc)
        if w:
            hit = os.path.join(HERE, 'witnesses', f'HIT_family_{name}.json')
            json.dump(w, open(hit, 'w'))
            print('FAMILY_HIT', hit, flush=True)
    out.close()
    print('BEST_LS', {str(k): v for k, v in best.items()})

if __name__ == '__main__':
    main()
