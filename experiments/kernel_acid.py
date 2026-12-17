"""Test the kernel-one conjecture by exact elimination, without assuming uniqueness.

Test the ternary inequality first. Check the binary nullity on all would-be
violations and on one random control for each arity/degree pair.
"""
from math import comb
from random import Random
from pathlib import Path
from cubic_design import masks, transform, add3
from word_search import kernel


def row_data(n,k):
    cols=masks(n,k)
    full=(1<<len(cols))-1
    miss=[sum(1<<j for j,t in enumerate(cols) if not t>>i&1) for i in range(n)]
    return full,miss


def violates(q,full,miss):
    # A pivot at bit zero is the origin row in the span of non-origin rows.
    basis={}
    for x,y in enumerate(q):
        if not x or y:
            continue
        a,b=full,0
        z=(len(q)-1)^x
        while z:
            a &= miss[(z&-z).bit_length()-1]
            z &= z-1
        while a|b:
            i=(a|b).bit_length()-1
            if not i:
                return False
            if b>>i&1:
                a,b=b,a
            if i not in basis:
                basis[i]=b,a
                break
            a,b=add3((a,b),basis[i])
    return True


def inputs(n,d,rng):
    table=[sum((comb(w,i)%2)<<(i-1) for i in range(1,d+1)) for w in range(n+1)]
    for mask in range(1<<d):
        yield 'symmetric',[(table[x.bit_count()]&mask).bit_count()%2 for x in range(1<<n)]
    terms=masks(n,d)[1:]
    for trial in range(16):
        c=[0]*(1<<n)
        for t in terms:
            c[t]=rng.getrandbits(1) if trial<8 else int(t.bit_count()<=min(d,3))
        if trial>=8:
            for t in rng.sample(terms,1+trial-8):
                c[t]^=1
        yield 'random' if trial<8 else 'perturbed',transform(c,2,True)


def main():
    rng=Random(17122603)
    rows=['M\td\tthreshold\ttrials\tternary_violations\tcontrol_nullity\tcounterexamples']
    for d in (2,3,4):
        for n in range(2*(d+1),17):
            threshold=n//(d+1)
            data=row_data(n,threshold-1)
            bad=hits=0
            control=None
            for j,(family,q) in enumerate(inputs(n,d,rng),1):
                assert q[0]==0
                fail=violates(q,*data)
                if fail or (control is None and family=='random'):
                    dim=kernel(q,n,d)[1]
                    if control is None and family=='random':
                        control=dim
                    if fail:
                        bad+=1
                        if dim==1:
                            hits+=1
                            print('COUNTEREXAMPLE',n,d,j,family,
                                  [x for x,t in enumerate(transform(q,2)) if t],flush=True)
            rows.append('\t'.join(map(str,(n,d,threshold,j,bad,control,hits))))
            print(rows[-1],flush=True)
    Path(__file__).with_suffix('.tsv').write_text('\n'.join(rows)+'\n')


if __name__=='__main__':
    main()
