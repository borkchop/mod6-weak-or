# Zero-twin / many-block perturbations of b = 2e2+e3 at N=28, each decided by exact CEGAR (cegar3).
import itertools, random, subprocess, sys, re, os
N=28
def twins(delta):
    # i,j twins iff transposition (ij) fixes delta (base is symmetric)
    D={T:c for T,c in delta.items() if c%3}
    out=[]
    for i,j in itertools.combinations(range(N),2):
        def sw(T):
            bi,bj=T>>i&1,T>>j&1
            T&=~((1<<i)|(1<<j)); return T|(bj<<i)|(bi<<j)
        if all(D.get(sw(T),0)==c for T,c in D.items()): out.append((i,j))
    return out
def bone(delta): return sum(delta.values())%3   # base b(1^28) = 0
def mk(*terms):
    d={}
    for T,c in terms: d[T]=(d.get(T,0)+c)%3
    return d
def bit(*idx): return sum(1<<(i%N) for i in idx)
cands=[]
for s in [1,2,3,5,9,13]:
    for c in [1,2]:
        cands.append(("circ2_s%d_c%d"%(s,c), mk(*[(bit(i,i+s),c) for i in range(N)])))
for s in [2,3,5]:
    for c in [1,2]:
        cands.append(("circ3_1_%d_c%d"%(s,c), mk(*[(bit(i,i+1,i+s),c) for i in range(N)])))
for (s,t) in [(1,3),(1,5),(2,5)]:
    cands.append(("circ2_%d_%d"%(s,t), mk(*([(bit(i,i+s),1) for i in range(N)]+[(bit(i,i+t),2) for i in range(N)]))))
random.seed(2026)
for k in [28,56,112]:
    for r in range(3):
        while True:
            terms=[]
            for _ in range(k):
                deg=random.choice([2,3]); idx=random.sample(range(N),deg)
                terms.append((bit(*idx),random.choice([1,2])))
            d=mk(*terms)
            if bone(d) and not twins(d): break
        cands.append(("rand_k%d_r%d"%(k,r),d))
# 8 blocks: sizes 4,4,4,4,3,3,3,3 ; block-dependent e2 coefficients (core <= 4)
sizes=[4,4,4,4,3,3,3,3]; blocks=[];p=0
for s in sizes: blocks.append(list(range(p,p+s))); p+=s
for r in range(4):
    cf=[random.choice([0,1,2]) for _ in blocks]; cf1=[random.choice([0,1,2]) for _ in blocks]
    d=mk(*([(bit(i,j),cf[k]) for k,B in enumerate(blocks) for i,j in itertools.combinations(B,2)]+[(bit(i),cf1[k]) for k,B in enumerate(blocks) for i in B]))
    if bone(d): cands.append(("blk8_r%d"%r,d))
which=int(sys.argv[1]); nw=int(sys.argv[2])
os.makedirs("runs/zt",exist_ok=True)
for idx,(name,d) in enumerate(cands):
    if idx%nw!=which: continue
    tw=len(twins(d)); b1=bone(d)
    args=["./cegar3",str(N),"0","2","1"]+["%x:%d"%(T,c) for T,c in d.items() if c]
    out=subprocess.run(args,capture_output=True,text=True).stdout
    open("runs/zt/%s.log"%name,"w").write(out)
    L=out.strip().split("\n"); dens=re.search(r"density=([0-9.]+)",out).group(1)
    last=[l for l in L if l.startswith("iter")][-1] if any(l.startswith("iter") for l in L) else ""
    print("%-16s terms=%3d twins=%3d b(1)=%d dens=%s | %s | %s"%(name,len(d),tw,b1,dens,last,L[-1]),flush=True)
