"""Codex flip-cascade / closed-neighbourhood face bounds (experiments/break_gap/cegar_d3 on
branch codex/gated-cegar-d3, BOUND.md + bounds.py) generalised to any degree, N and symmetric
seed, for every face (s, delta, beta) != (s, 0, 0).  Standard library only.  See ../d4_n37_rigidity_probe.md.
"""
from itertools import product
from math import comb
import sys, itertools
TYPES = tuple(product(range(2), range(3)))

def make(qc, bc):
    Q = lambda w: sum(a*comb(w, j) for j, a in enumerate(qc, 1)) % 2
    B = lambda w: sum(c*comb(w, j) for j, c in enumerate(bc, 1)) % 3
    return Q, B

class Seed:
    def __init__(s, qc, bc, N):
        s.Q, s.B = make(qc, bc); s.N = N
    def forbidden(self, s, dl, beta, counts, corr=(0, 0)):
        w = s + sum(counts)
        dq = dl + corr[0] + sum(c*a for c, (a, _) in zip(counts, TYPES))
        db = beta + corr[1] + sum(c*b for c, (_, b) in zip(counts, TYPES))
        return (self.Q(w) + dq) % 2 == 0 and (self.B(w) + db) % 3 == 0
    def permitted(self, s, dl, beta):
        layer = {(0,)*6}
        if self.forbidden(s, dl, beta, (0,)*6):
            return
        yield (0,)*6
        for size in range(1, self.N + 1 - s):
            ch = set()
            for p in layer:
                for i in range(6):
                    v = p[:i] + (p[i]+1,) + p[i+1:]
                    if v in ch or self.forbidden(s, dl, beta, v):
                        continue
                    if all(v[:j] + (r-1,) + v[j+1:] in layer for j, r in enumerate(v) if r):
                        ch.add(v)
            if not ch:
                return
            yield from ch
            layer = ch
    def charge(self, s, dl, beta, counts):
        costs = [(a != 0) + (b != 0) for cnt, (a, b) in zip(counts, TYPES) for _ in range(cnt)]
        extra = self.N - s - len(costs)
        if extra < 0: return float('inf')
        if not costs:  # graph nonempty but no vertex selected -> impossible unless N==s
            return float('inf') if extra > 0 else (dl != 0) + (beta != 0)
        marg = sorted(c + j for c in costs for j in range(1, extra+1))
        return (dl != 0) + (beta != 0) + sum(costs) + sum(marg[:extra])
    def short(self, s, dl, beta):
        for w in range(s, self.N + 1):
            if (self.Q(w) + dl) % 2 == 0 and (self.B(w) + beta) % 3 == 0:
                if w == s: return 0, w
                return (dl != 0) + (beta != 0) + self.N + 1 - w, w
        return None, None
    def face(self, s, dl, beta):
        best = float('inf'); arg = []
        allp = list(self.permitted(s, dl, beta))
        if not allp: return 'immediate', [], 0
        for p in allp:
            c = self.charge(s, dl, beta, p)
            if c < best: best, arg = c, [p]
            elif c == best: arg.append(p)
        return best, arg, len(allp)

def hist_str(p):
    return ' '.join(f"{TYPES[i]}x{c}" for i, c in enumerate(p) if c)

def histogram(labels): return tuple(labels.count(i) for i in range(6))

def single_repair(sd, s, dl, beta, labels, i, d):
    """Can one flip on edge vw (v,w both of label i) repair all subsets of reps + {v,w}?
    The flip's outside support is {v,w} plus up to d-2 representatives; it is active on a
    subset iff all of those representatives are present.  Subsets are enumerated by label
    histogram; only existence of a subset with/without the extra reps matters."""
    prev = histogram(labels)
    ranges = [range(c+1) for c in prev]
    subs = list(itertools.product(*ranges))
    exs = [()]
    for r in range(1, max(0, d-2)+1):
        exs += list(itertools.combinations_with_replacement(range(6), r))
    for delta in ((0,0),(1,0),(0,1),(0,2)):
        for ex in exs:
            exc = [ex.count(l) for l in range(6)]
            if any(exc[l] > prev[l] for l in range(6)): continue
            ok = True
            for h in subs:
                hv = tuple(h[l] + (2 if l == i else 0) for l in range(6))
                act = all(h[l] >= exc[l] for l in range(6))
                inact = (not ex) or any(exc[l] and h[l] <= prev[l]-1 for l in range(6))
                if not ex: act, inact = True, False
                if (act and sd.forbidden(s, dl, beta, hv, delta)) or (inact and sd.forbidden(s, dl, beta, hv)):
                    ok = False; break
            if ok: return True
    return False

def refined(sd, s, dl, beta, p, allowed, d):
    labels = [i for i, c in enumerate(p) for _ in range(c)]
    base = sd.charge(s, dl, beta, p)
    out = base
    best_i = None
    worst = float('inf')
    for i in set(labels):
        prev = labels.copy(); prev.remove(i)
        possible = [j for j in range(6) if histogram(prev + [j]) in allowed]
        if possible != [i] or single_repair(sd, s, dl, beta, prev, i, d):
            worst = min(worst, base); continue
        c = sum(t != 0 for t in TYPES[i])
        # last group of size m costs C(m,2)+c*m+(m-1); remaining groups charged as before on N-s-m sites
        sub = Seed.__new__(Seed); sub.Q, sub.B, sub.N = sd.Q, sd.B, sd.N
        cost = min(sd.charge(s+m, dl, beta, histogram(prev)) + comb(m,2) + c*m + (m-1)
                   for m in range(1, sd.N - s - len(prev) + 1))
        worst = min(worst, cost)
    return worst

SEEDS = {
    'd3 Q3 (Codex)': ([1, 1, 1], [0, 2, 1]),
    'd4 b0 = e2+e3+e4': ([1, 1, 1, 1], [0, 1, 1, 1]),
    "d4 b0' = 2e2+e3+e4": ([1, 1, 1, 1], [0, 2, 1, 1]),
}

def table(name, N, T=60):
    qc, bc = SEEDS[name]; d = len(qc); sd = Seed(qc, bc, N)
    viol = [w for w in range(1, N+1) if sd.Q(w) == 0 and sd.B(w) == 0]
    print(f"\n### {name}, N = {N}; seed violations at weights {viol}")
    print("| s | delta | beta | short (w) | face raw | face refined | cheapest histograms |")
    print("|--:|--:|--:|--:|--:|--:|:--|")
    out = {}
    for s in range(1, d+1):
        for dl in range(2):
            for beta in range(3):
                if (dl, beta) == (0, 0): continue
                sh, w = sd.short(s, dl, beta)
                allowed = set(sd.permitted(s, dl, beta))
                if not allowed:
                    print(f"| {s} | {dl} | {beta} | immediate (w={w}) | - | - | - |"); continue
                cheap = {p: sd.charge(s, dl, beta, p) for p in allowed}
                raw = min(cheap.values())
                ref = min(min((refined(sd, s, dl, beta, p, allowed, d) for p, c in cheap.items() if c <= T), default=float('inf')),
                          min([c for c in cheap.values() if c > T], default=float('inf')))
                tight = sorted((c, hist_str(p)) for p, c in cheap.items() if c <= raw + 1)[:3]
                out[(s, dl, beta)] = (sh, raw, ref)
                print(f"| {s} | {dl} | {beta} | {sh} (w={w}) | {raw} | {ref} | {'; '.join(h for _, h in tight)} |")
    for lab, keep in (('all faces', lambda k: True), ('delta=1 faces', lambda k: k[1] == 1),
                      ('odd s, delta=1', lambda k: k[1] == 1 and k[0] % 2)):
        vals = [v for k, v in out.items() if keep(k)]
        print(f"min over {lab}: short {min(v[0] for v in vals)}, face raw {min(v[1] for v in vals)}, refined {min(v[2] for v in vals)}")
    return out

if __name__ == '__main__':
    table('d3 Q3 (Codex)', 28, T=80)
    for N in (37, 38):
        table('d4 b0 = e2+e3+e4', N)
        table("d4 b0' = 2e2+e3+e4", N)
