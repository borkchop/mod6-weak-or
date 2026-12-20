"""Summaries from results/bench.jsonl and results/search.jsonl (markdown)."""
import json, collections
B = [json.loads(l) for l in open('results/bench.jsonl')]
print(f'rows={len(B)}  all primal ok={all(r["primal_ok"] for r in B)}  all dual ok={all(r["dual_ok"] for r in B)}  '
      f'tampered q rejected={sum(1 for r in B if r["tamper_q_rejected"])}/{sum(1 for r in B if r["tamper_q_rejected"] is not None)}  '
      f'tampered u rejected={sum(1 for r in B if r["tamper_u_rejected"])}/{sum(1 for r in B if r["tamper_u_rejected"] is not None)}')
print()
fams = sorted({r['family'] for r in B}, key=lambda f: (not f.startswith('sym'), f))
Ns = sorted({r['N'] for r in B})
print('| family | ' + ' | '.join(f'N={n}' for n in Ns) + ' |')
print('|---|' + '---|' * len(Ns))
for f in fams:
    cells = []
    for n in Ns:
        v = sorted({r['d2'] for r in B if r['family'] == f and r['N'] == n})
        cells.append('-' if not v else (str(v[0]) if len(v) == 1 else f'{v[0]}..{v[-1]}'))
    print(f'| {f} | ' + ' | '.join(cells) + ' |')
print()
for deg in (2, 3):
    sy = [r for r in B if r['family'].startswith(f'sym{deg}')]
    if sy:
        best = {n: min((r['d2'], r['family']) for r in sy if r['N'] == n) for n in sorted({r['N'] for r in sy})}
        print(f'best symmetric degree-{deg}: ' + ', '.join(f'N={n}: {d} ({f.split("=")[1]})' for n, (d, f) in best.items()))
        mx = max([n for n, (d, f) in best.items() if d <= 2], default=None)
        print(f'  max N with some symmetric degree-{deg} b having d_2 <= 2: {mx}')
try:
    Sr = [json.loads(l) for l in open('results/search.jsonl')]
    print()
    print('| N | deg b | start | seed | iters | best d_2 | abs S | verified (primal, dual) | abs u | u weight histogram |')
    print('|---|---|---|---|---|---|---|---|---|---|')
    for r in sorted(Sr, key=lambda r: (r['degb'], r['N'])):
        print(f"| {r['N']} | {r['degb']} | {r['start']} | {r['seed']} | {r['iters']} | {r['best_d2']} | {r['best_S']} | "
              f"{r['primal_ok']}, {r['dual_ok']} | {r['u_size']} | {r['u_weights']} |")
except FileNotFoundError:
    pass
print()
print('Dual obstructions u for the best symmetric degree-2 b = e1 - e2 (weight histogram of u, at k = d_2 - 1):')
for r in sorted(B, key=lambda r: r['N']):
    if r['family'] == 'sym2:a=(1, 2)':
        print(f"  N={r['N']}: d_2={r['d2']}, |S|={r['S']}, |u|={r['u_size']}, weights={r['u_weights']}")
