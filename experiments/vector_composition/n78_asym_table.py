"""Build the N = 78 asymmetric-shape table from results/n78_asym/{summary.tsv,*.txt}."""
import json, os, sys
D = 'results/n78_asym'
rows = []
for line in open(f'{D}/summary.tsv'):
    name, rc, wall, args = line.rstrip('\n').split('\t')
    log = open(f'{D}/{name}.txt').read()
    res = None
    for l in log.splitlines():
        if l.startswith('{') and '"result"' in l:
            res = json.loads(l)
    rcv = rc.split('=')[1]
    if res:
        status = {'UNSAT': 'UNSAT (gadget-restricted, CMS, no proof)', 'UNKNOWN': 'UNKNOWN (170 s internal limit)'}.get(res['result'], res['result'])
        extra = f"{res['rounds']} rounds, {res['tuples']} tuples"
    elif rcv in ('124', '137'):
        status, extra = 'UNKNOWN (180 s cap)', ''
    elif 'ASSERTION FAILURE' in log:
        status, extra = 'ERROR: CryptoMiniSat internal crash (gaussian.cpp assertion)', ''
    elif 'AssertionError' in log:
        status, extra = 'ERROR: finder gave non-separating gadget (pre-patch)', ''
    else:
        status, extra = f'ERROR rc={rcv}', ''
    rows.append((name, args, wall.split('=')[1], status, extra))
print('| run | args (d, specs, flags) | wall | result | detail |')
print('|---|---|---|---|---|')
for r in rows:
    print('| ' + ' | '.join(r) + ' |')
