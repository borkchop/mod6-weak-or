"""Cyclic (Z_N) / dihedral (D_N) invariant pairs: coefficients of q (F_2) and b (F_3) are constant on
rotation (and reflection) orbits of monomials S, 1 <= |S| <= d.  Exact CEGAR: constraints are added
for input orbits; a candidate is accepted only if zeta_check finds 0 violations over ALL 2^N inputs.
Usage: cyclic.py d N [--dihedral]"""
import argparse, itertools, json, os, random, subprocess, sys, time
from pysat.solvers import Solver
from res_cnf import Enc

ZC = os.environ.get("ZETA_CHECK", "zeta_check")
HERE = os.path.dirname(os.path.abspath(__file__))


def canon(S, N, dih):
    best = None
    for r in range(N):
        for sgn in ((1, -1) if dih else (1,)):
            t = tuple(sorted((sgn * s + r) % N for s in S))
            if best is None or t < best:
                best = t
    return best


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("d", type=int); ap.add_argument("N", type=int)
    ap.add_argument("--dihedral", action="store_true"); a = ap.parse_args()
    d, N, dih = a.d, a.N, a.dihedral
    t0 = time.time()
    mons = [S for k in range(1, d + 1) for S in itertools.combinations(range(N), k)]
    orb = {S: canon(S, N, dih) for S in mons}
    O = sorted(set(orb.values()))
    e = Enc()
    X = {o: e.new() for o in O}; Y = {o: e.tri() for o in O}
    s = Solver(name="cadical195", bootstrap_with=e.cl)
    done_e = len(e.cl)
    added = set()

    def add_x(m):
        sup = [i for i in range(N) if m >> i & 1]
        rep = canon(sup, N, dih)
        if rep in added:
            return
        added.add(rep)
        cnt = {}
        for k in range(1, d + 1):
            for S in itertools.combinations(rep, k):
                o = orb[S]; cnt[o] = cnt.get(o, 0) + 1
        qn = e.xor([X[o] for o, c in cnt.items() if c % 2])
        bn = e.tsum([(c % 3, Y[o]) for o, c in cnt.items() if c % 3])
        cl = ([qn] if qn else []) if bn is None else ([-bn[0]] if qn is None else [qn, -bn[0]])
        e.cl.append(cl)
    random.seed(1)
    seeds = [sum(1 << i for i in S) for k in range(1, min(N, 4) + 1) for S in itertools.combinations(range(N), k)]
    seeds += [random.getrandbits(N) or 1 for _ in range(3000)]
    seeds += [(1 << N) - 1]
    for m in seeds:
        add_x(m)
    it = 0
    while True:
        it += 1
        if any(len(c) == 0 for c in e.cl):
            status = "UNSAT"; break
        for c in e.cl[done_e:]:
            s.add_clause(c)
        done_e = len(e.cl)
        ts = time.time()
        if not s.solve():
            status = "UNSAT"; break
        ts = time.time() - ts
        model = set(l for l in s.get_model() if l > 0)
        qc = {o: 1 for o in O if X[o] in model}
        bc = {o: v for o in O for v in (1, 2) if Y[o][v] in model}
        lines = [f"{sum(1 << i for i in S)} {qc.get(orb[S], 0)} {bc.get(orb[S], 0)}" for S in mons
                 if qc.get(orb[S], 0) or bc.get(orb[S], 0)]
        r = subprocess.run([ZC, "300"], input=f"{N} {len(lines)}\n" + "\n".join(lines) + "\n",
                           capture_output=True, text=True)
        out = r.stdout.split()
        print(f"  iter {it}: input orbits {len(added)}, solve {ts:.1f}s, violations {out[0]}, t={time.time() - t0:.0f}s",
              file=sys.stderr, flush=True)
        if int(out[0]) == 0:
            status = "SAT"
            fn = os.path.join(HERE, "witnesses", f"{'dihedral' if dih else 'cyclic'}_d{d}_N{N}.json")
            os.makedirs(os.path.dirname(fn), exist_ok=True)
            json.dump({"N": N, "d": d, "group": "D_N" if dih else "Z_N",
                       "q": [[list(S), 1] for S in mons if qc.get(orb[S], 0)],
                       "b": [[list(S), bc[orb[S]]] for S in mons if bc.get(orb[S], 0)]}, open(fn, "w"))
            break
        for m in out[1:]:
            add_x(int(m))
    res = {"group": "D_N" if dih else "Z_N", "d": d, "N": N, "orbits_per_side": len(O), "status": status,
           "cegar_iterations": it, "input_orbits_used": len(added), "seconds": round(time.time() - t0, 1)}
    print(json.dumps(res), flush=True)
    with open(os.path.join(HERE, "results_cyclic.jsonl"), "a") as f:
        f.write(json.dumps(res) + "\n")


if __name__ == "__main__":
    main()
