"""Paired random and adaptive block placement at the apparent transition."""
from random import Random
from word_search import host, placement, kernel, restrict, ternary
from embedding_search import OUT, column_degree


def neighbors(labels,rng):
    for _ in range(64):
        t = labels.copy()
        i,j = rng.sample(range(len(t)),2)
        if t[i]==t[j]:
            continue
        if t.count(t[i])>1 and rng.randrange(2):
            t[i]=t[j]
        else:
            t[i],t[j]=t[j],t[i]
        return t
    raise RuntimeError('No move found')


def run(seed,m,adaptive,trials):
    d,n=4,16
    terms = host(n,d,seed)
    rng = Random(20261217+seed)
    # Same first placement in both arms. Use a new random placement at
    # each restart. Break nullity ties by minimizing nonzero host rows.
    seen=set()
    successes=0
    labels=None
    best = (-1,0)
    for j in range(trials):
        if j%32==0:
            current=(-1,0)
        for _ in range(128):
            if adaptive and j%32:
                test = neighbors(labels,rng)
            else:
                test = placement(n,m,rng)
            key = tuple(sorted(sum(1<<i for i,x in enumerate(test) if x==k) for k in range(m)))
            if key not in seen:
                break
        assert key not in seen
        seen.add(key)
        q = restrict(terms,test)
        low,nullity,v = kernel(q,m,d)
        score=(nullity,-sum(q))
        successes += int(nullity>1)
        if score>best:
            best,winner,word = score,test,v
        if score>=current:
            current,labels=score,test
    origin='-'
    if word is not None:
        origin=str(column_degree(sum(b<<i for i,b in enumerate(word)),ternary(m)))
    return [seed,m,'adaptive' if adaptive else 'random',len(seen),successes,
            best[0],-best[1],origin,','.join(map(str,winner))]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    rows=['seed\tM\tarm\tplacements\thits\tbest_kernel_dim\tnonzero_rows\tproper_origin\tlabels']
    for m in [9,10]:
        for seed in range(21500,21508):
            for arm in [False,True]:
                res=run(seed,m,arm,128)
                print(*res[:-1],flush=True)
                rows.append('\t'.join(map(str,res)))
    (OUT/'adaptive_placement.tsv').write_text('\n'.join(rows)+'\n')
