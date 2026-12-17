"""Search for proper same-degree binary words, then score ternary separation."""
from functools import lru_cache
from math import comb
from random import Random
from cubic_design import masks, transform
from embedding_search import OUT, column_degree


def host(n,d,seed):
    rng = Random(seed)
    return [t for t in masks(n,d)[1:] if rng.getrandbits(1)]


def placement(n,m,rng):
    labels = list(range(m)) + [rng.randrange(m) for _ in range(n-m)]
    rng.shuffle(labels)
    return labels


def restrict(terms,labels):
    m = max(labels)+1
    c = [0]*(1<<m)
    link = [1<<j for j in labels]
    for t in terms:
        s = 0
        while t:
            s |= link[(t&-t).bit_length()-1]
            t &= t-1
        c[s] ^= 1
    return transform(c,2,True)


@lru_cache(maxsize=3)
def checks(m,d):
    # The *high* bits are the low-degree columns, ending in the constant.
    cols = list(reversed(masks(m,d)))
    allow = [sum(1<<j for j,t in enumerate(cols) if not t>>i&1) for i in range(m)]
    return cols,allow


def kernel(q,m,d):
    cols,allow = checks(m,d)
    size = len(cols)
    basis = {}
    for x,y in enumerate(q):
        if not y:
            continue
        row = (1<<size)-1
        missing = ((1<<m)-1)^x
        while missing:
            row &= allow[(missing&-missing).bit_length()-1]
            missing &= missing-1
        while row:
            i = row.bit_length()-1
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
        if len(basis)==size-1:
            break   # 1+q is always in the kernel
    free = [j for j in range(size) if j not in basis]
    low = sum(cols[j].bit_count()<d for j in free)
    assert low == sum(comb(m,i) for i in range(d))-sum(cols[j].bit_count()<d for j in basis)
    if len(free)==1:
        return low,1,None
    # To obtain a proper support through zero, toggle one nonempty kernel
    # support missing zero. If the chosen vector contains zero already,
    # take that support unless it equals the host.
    for j in free[:2]:
        w = 1<<j
        for i,row in sorted(basis.items()):
            if (w&row).bit_count()%2:
                w |= 1<<i
        c = [0]*(1<<m)
        for i,t in enumerate(cols):
            c[t] = (w>>i)&1
        v = transform(c,2,True)
        if not v[0]:
            v = [x^y^1 for x,y in zip(v,q)]
        assert v[0] and not any(x&y for x,y in zip(v,q))
        if sum(v)+sum(q)<1<<m:
            return low,len(free),v
    raise AssertionError('A second independent support must be proper')


@lru_cache(maxsize=1)
def ternary(m):
    # Column for t is 1 at every superset of t.
    cols = []
    for t in masks(m,m):
        c = 0
        y = ((1<<m)-1)^t
        while True:
            c |= 1<<(t|y)
            if not y:
                break
            y = (y-1)&(((1<<m)-1)^t)
        cols.append((t.bit_count(),c,0))
    return cols


def controls():
    """Compare kernel dimension and ternary degree on symmetric inputs."""
    rows = ['M\td\tzeros\tkernel_d_minus_one\tkernel_d\thost_origin']
    for m,d in [(12,2),(12,3),(12,4),(12,7),(10,3),(10,4)]:
        q = [sum(comb(x.bit_count(),k) for k in range(1,d+1))%2
             for x in range(1<<m)]
        low,dim,_ = kernel(q,m,d)
        degree = column_degree(sum((1-y)<<x for x,y in enumerate(q)),ternary(m))
        if ((d+1) & d) == 0:
            assert degree==m//(d+1) and dim==1
        rows.append('\t'.join(map(str,(m,d,len(q)-sum(q),low,dim,degree))))
    (OUT/'word_controls.tsv').write_text('\n'.join(rows)+'\n')


def main():
    rng = Random(171226)
    rows=['d\tN\tM\tseed\tlabels\tzeros\tkernel_d_minus_one\tkernel_d\tproper_size\tproper_origin\thost_origin']
    for d,m,reps in [(3,7,24),(3,8,12),(4,9,20),(4,10,20),(4,11,16),(4,12,12),
                     (5,11,6),(5,15,3)]:
        n=1<<d
        found, scores = 0,[]
        for j in range(reps):
            seed = 21100+100*d+j
            terms = host(n,d,seed)
            labels = placement(n,m,rng)
            q = restrict(terms,labels)
            low,nullity,v = kernel(q,m,d)
            score,full,volume = '-','-','-'
            if m<=12:
                full = column_degree(sum((1-a)<<i for i,a in enumerate(q)),ternary(m))
            if v is not None:
                found+=1
                volume=sum(v)
                if m<=12:
                    score = column_degree(sum(a<<i for i,a in enumerate(v)),ternary(m))
                    assert score<=full
                    scores.append((score,full))
            rows.append('\t'.join(map(str,(d,n,m,seed,','.join(map(str,labels)),len(q)-sum(q),
                                            low,nullity,volume,score,full))))
        print((d,n,m),found,'of',reps,'proper',scores,flush=True)
    (OUT/'word_search.tsv').write_text('\n'.join(rows)+'\n')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
    controls()
