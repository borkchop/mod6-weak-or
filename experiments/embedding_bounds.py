"""Integer evaluations of the sufficient tests in the Lean files."""
from math import comb
from pathlib import Path


def budget(m,d):
    return sum(comb(m,i) for i in range(1,min(d,m)+1))


def first(n,predicate):
    # Report the first sufficient value. No assumption of monotonicity.
    return next((str(m) for m in range(1,n+1) if predicate(m)), '-')


def size_test(n,m,d):
    """A sufficient condition for SizeTest, using dyadic support bins.

    Only the integer inequalities are evaluated, even for N=2^64.
    """
    if m<d or d<2:
        return False
    overhead = 2*m+2+n.bit_length()+n*m.bit_length()
    L = 1+budget(m,d)
    for t in range(2,d+1):
        # Upper bounds for binary entropy on the t-th bin.
        a,b = (551,600) if t==2 else (13,16) if t==3 else (t+1,2**(t-1))
        if b*overhead+a*L >= b*(1+budget(m-t,d)):
            return False
    return True


def thresholds(d):
    n = 1<<d
    k = next(i for i in range(1,2*d+2) if budget(i,d)>(d+2)*(n+1))
    def lower(e):
        return first(n, lambda m: budget(m,e)+n*m.bit_length() < budget(m-e,d))
    def same(m):
        if m<=d:
            return False
        b = 1+budget(m,d)
        return 600*(1+m+m.bit_length()*n)+551*b < 600*budget(m-d,d)
    return [str(d),str(n),str(k-1),lower(d//2),lower(d-1),first(n,same),
            first(n,lambda m: size_test(n,m,d))]


if __name__ == '__main__':
    rows = ['d\tN\tlayer_origin_cap\tfirst_M_half_degree\tfirst_M_d_minus_one\tfirst_M_same_degree\tfirst_M_support_rank']
    for d in (3,4,5,6,8,10,12,16,20,24,32,48,64):
        rows.append('\t'.join(thresholds(d)))
    out = '\n'.join(rows)+'\n'
    print(out,end='')
    Path(__file__).with_name('embedding_bounds.tsv').write_text(out)
