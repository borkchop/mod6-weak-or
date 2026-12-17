"""Generate the block census, check every reported minimum, and scan arbitrary ANFs.

Run from the repository root with python3 -B experiments/embedding_search.py.
The only additional dependency is a C++17 compiler. Results are deterministic.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random
import subprocess
from cubic_design import add3, transform, masks

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'experiments'
BINARY = ROOT / '.lake' / 'work' / 'origin_search'
SHAPES = [(5,5), (8,8), (17,5), (26,5), (26,8), (17,17), (26,17), (26,26)]


def residue_column(values):
    a = b = 0
    for i,x in enumerate(values):
        if x%3 == 1:
            a |= 1<<i
        if x%3 == 2:
            b |= 1<<i
    return a,b


def reduce3(v, basis):
    a,b = v
    while a|b:
        pivot = (a|b).bit_length()-1
        if pivot not in basis:
            break
        x,y = basis[pivot]
        a,b = add3((a,b), (y,x) if a>>pivot else (x,y))
    return a,b


def column_degree(zero_mask, columns):
    """Insert columns in increasing degree. Detect exactly when e0 enters.

    This is the dual computation to the row elimination in origin_search.cpp.
    """
    assert zero_mask&1
    basis = {}
    target = (1,0)
    for deg,a,b in columns:
        x,y = reduce3((a & zero_mask,b & zero_mask),basis)
        if x|y:
            pivot = (x|y).bit_length()-1
            basis[pivot] = (x,y) if x>>pivot else (y,x)
            # The origin is bit zero. It enters iff it becomes a pivot.
            if pivot == 0:
                assert reduce3(target,basis)==(0,0)
                return deg
    raise AssertionError('Incomplete evaluation matrix')


@lru_cache(maxsize=3)
def grid_tables(sizes):
    # Normalize the layer average of each squarefree monomial.
    assert all(comb(n,k)%3 for n in sizes for k in range(n+1))
    grid = sorted(product(*(range(n+1) for n in sizes)),key=lambda a:(sum(a),a))
    # A row of weight w only uses columns indexed by sub-multiindices of w.
    ternary = [[0,0] for _ in grid]
    idx = {t:i for i,t in enumerate(grid)}
    for i,w in enumerate(grid):
        for t in product(*(range(a+1) for a in w)):
            val = prod(comb(a,b) for a,b in zip(w,t))%3
            if val:
                ternary[idx[t]][val-1] |= 1<<i
    return grid,[(sum(t),a,b) for t,(a,b) in zip(grid,ternary)]


def verify_line(line,strict):
    n,shape,d,method,count,k,mask,details = line.split('\t')
    sizes = tuple(map(int,shape.split(',')))
    n,d,k,mask = map(int,(n,d,k,mask))
    grid,columns = grid_tables(sizes)
    terms = [t for i,t in enumerate(grid[1:]) if mask>>i&1]
    assert sum(sizes)==n and max(map(sum,terms))==d
    zeros = [i for i,w in enumerate(grid) if
             sum(prod(comb(a,b) for a,b in zip(w,t)) for t in terms)%2==0]
    actual = column_degree(sum(1<<i for i in zeros),columns)
    assert actual==k, (line,actual)
    if strict:
        assert all(any(grid[i][j] for i in zeros) for j in range(len(sizes)))
        termset = set(terms)
        for a,b in combinations(range(len(sizes)),2):
            def distinguished(t):
                if not t[a] or t[b]==sizes[b]:
                    return False
                v = list(t)
                v[a] -= 1
                v[b] += 1
                return (t in termset)!=(tuple(v) in termset)
            assert any(distinguished(t) for t in grid if sum(t)<=d)
    return ' | '.join(''.join(map(str,t)) for t in terms)


def run_census():
    BINARY.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',
                    str(OUT/'origin_search.cpp'),'-o',str(BINARY)],check=True)
    header = 'N\tblocks\td\tmode\trows_solved\tminimum\tmask\tdetails\tstrict\tANF_indices'
    result = [header]

    def run(sizes,*opts):
        cmd = list(map(str,[BINARY,*sizes,*opts]))
        lines = subprocess.check_output(cmd,text=True).splitlines()
        strict = '--strict' in opts
        for line in lines:
            result.append(f'{line}\t{int(strict)}\t{verify_line(line,strict)}')
        print(' '.join(cmd[1:]), [int(x.split('\t')[5]) for x in lines],flush=True)

    run((1,)*4)
    for n in (5,6):
        run((1,)*n,'--degree',2)
    for shape in SHAPES:
        run(shape)
        run(shape+(1,),'--lift')
        run(shape+(1,),'--lift','--strict')
    for shape in [(26,2,2,2),(26,5,1)]:
        run(shape,'--sample',5000,'--strict')
    (OUT/'origin_census.tsv').write_text('\n'.join(result)+'\n')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    run_census()
