"""Exact q-independent filter: if some (D+1)-set S of variables contains no monomial support of b,
then b vanishes on the whole subcube {x : supp(x) subset of S}, so q would be 1 on its 2^(D+1)-1 nonzero
points and 0 at the origin, i.e. sum_{x subset S} q(x) = 1; but that sum is the coefficient of x^S in q,
which is 0 when deg q <= D.  Counts the uncovered (D+1)-sets of a dumped b.
usage: python3 fiveset.py bfile [D]"""
import sys, itertools
fn = sys.argv[1]; D = int(sys.argv[2]) if len(sys.argv) > 2 else 4
lines = open(fn).read().split('\n'); N = int(lines[0].split()[1])
mons = []
for l in lines:
    if ':' in l:
        mons.append(sum(1 << int(v) for v in l.split(':')[1].split()))
mons = list(set(mons))
unc = 0; ex = None
for S in itertools.combinations(range(N), D + 1):
    m = sum(1 << v for v in S)
    if not any(t & m == t for t in mons):
        unc += 1; ex = ex or S
deg = [bin(t).count('1') for t in mons]
print(f"{fn}: N={N} |b|={len(mons)} by degree {[deg.count(k) for k in range(1, D+1)]}: uncovered {D+1}-sets {unc} / {sum(1 for _ in itertools.combinations(range(N), D+1))}  e.g. {ex}")
