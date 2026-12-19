import sys, itertools, random
def tt_from_monos(N, monos):
    out=[]
    for x in range(1<<N):
        v=0
        for m in monos:
            if all((x>>i)&1 for i in m): v^=1
        out.append(str(v))
    return ''.join(out)
def bent(N):  # N even: sum x_{2i} x_{2i+1}
    return [(2*i,2*i+1) for i in range(N//2)]
if __name__=="__main__":
    kind=sys.argv[1]; N=int(sys.argv[2])
    if kind=="bent": monos=bent(N)
    elif kind=="randd":
        d=int(sys.argv[3]); random.seed(int(sys.argv[4]))
        monos=[m for k in range(1,d+1) for m in itertools.combinations(range(N),k) if random.random()<0.5]
    print(tt_from_monos(N,monos))
