"""Classify minimal odd circuits S (from coupled.c output): C = S u {0} is a codeword of RM(N-d-1,N).
For d=2 every such C is a symmetric difference of 3-flats; find the fewest 3-flats (<=3) whose
symmetric difference is C, among flats spanned by 4 affinely independent points of C."""
import sys, itertools, re, collections
def flat(pts):
    b=pts[0]; dirs=[p^b for p in pts[1:]]; basis=[]
    for v in dirs:
        for u in basis: v=min(v,v^u)
        if v: basis.append(v)
    if len(basis)!=3: return None
    span={0}
    for u in basis: span|={s^u for s in span}
    return frozenset(b^s for s in span)
def decompose(C):
    C=frozenset(C); cand={}
    for q in itertools.combinations(sorted(C),4):
        F=flat(list(q))
        if F is not None and F not in cand: cand[F]=len(F&C)
    fl=list(cand)
    if C in cand: return 1,[C]
    for F1,F2 in itertools.combinations(fl,2):
        if F1^F2==C: return 2,[F1,F2]
    def isflat(R):
        if len(R)!=8: return False
        r=list(R); b=r[0]; T={x^b for x in r}
        return all((x^y) in T for x in T for y in T)
    for F1,F2 in itertools.combinations(fl,2):
        R=F1^F2^C
        if isflat(R) and R not in (F1,F2): return 3,[F1,F2,frozenset(R)]
    return None,[]
def main(fn):
    stats=collections.Counter(); ex={}
    for line in open(fn):
        if line.startswith('  S:'):
            S=[int(t,16) for t in line.split()[1:]]; C=set(S)|{0}
            k,Fs=decompose(C)
            meet=None
            if k==2: I=Fs[0]&Fs[1]; meet=len(I)
            if k==3: meet=tuple(sorted(len(a&b) for a,b in itertools.combinations(Fs,2)))
            key=(len(C),k,meet); stats[key]+=1; ex.setdefault(key,(S,Fs))
    for key,c in sorted(stats.items(),key=lambda t:(t[0][0],str(t[0][1]))):
        print(f"|C|={key[0]:3d}  #3-flats={key[1]}  pairwise meets={key[2]}  count={c}")
    return stats,ex
if __name__=="__main__":
    for fn in sys.argv[1:]: print(fn); main(fn)
