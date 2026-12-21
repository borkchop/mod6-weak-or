#!/usr/bin/env python3
"""rho = (W+1) / ((W3(d3)+1)(d2+1)) per row; rho > 1 violates the product
inequality that wave33b's lambda < 2 argument assumes."""
import sys
rows = [l.split("\t") for l in open(sys.argv[1]) if l.strip()]
W = {(int(a), int(b)): int(c) for a, b, c, *_ in rows}
viol, best = [], (0, None)
for (d2, d3), w in sorted(W.items()):
    if (0, d3) not in W:
        continue
    rho = (w + 1) / ((W[(0, d3)] + 1) * (d2 + 1))
    if rho > best[0]:
        best = (rho, (d2, d3, w))
    if rho > 1 + 1e-12:
        viol.append((rho, d2, d3, w, W[(0, d3)]))
lam = max(((w + 1) / ((d2 + 1) * (d3 + 1)), d2, d3, w) for (d2, d3), w in W.items())
print(f"rows={len(W)} max_lambda={lam[0]:.6f} at d2={lam[1]} d3={lam[2]} W={lam[3]}")
print(f"max_rho={best[0]:.6f} at d2,d3,W={best[1]} violations={len(viol)}")
for v in sorted(viol, reverse=True)[:15]:
    print("  rho=%.6f d2=%d d3=%d W=%d W3=%d" % v)
