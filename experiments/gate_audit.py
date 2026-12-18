"""Run the coordinate and shear attacks and then the full orbit search.

Every accepted orbit representative is rechecked by ternary column
elimination. The C++ search itself eliminates rows. The two procedures
use separate integer encodings, term orderings and pivot logic.
"""
import subprocess
from pathlib import Path
from gate_witness import verify, generate
from word_search import ternary
from embedding_search import column_degree

HERE=Path(__file__).resolve().parent
TMP=HERE.parent/'.lake'/'work'
EXE=TMP/'gate_strike'
TMP.mkdir(parents=True,exist_ok=True)


def run(*args, data=''):
    p=subprocess.run([EXE,*map(str,args)],input=data,capture_output=True,
                     check=True,text=True)
    return p.stdout,p.stderr.strip().splitlines()


def verify_reps(text,m):
    terms=[1<<i for i in range(m)]+[(1<<i)|(1<<j) for i in range(m) for j in range(i)]
    val=[sum(1<<i for i,s in enumerate(terms) if s&x==s) for x in range(1<<m)]
    marked=0
    for line in text.splitlines():
        q,*rad=map(int,line.split())
        v=[(q&r).bit_count()%2 for r in val]
        Z=sum((1-y)<<x for x,y in enumerate(v))
        assert column_degree(Z,ternary(m))<=3
        actual=[a for a in range(1,len(v)) if not v[a] and
                all(v[x^a]==v[x] for x in range(len(v)))]
        assert sorted(rad)==actual
        marked+=bool(actual)
    return marked


def main():
    if not __debug__:
        raise RuntimeError('Please run without -O')
    subprocess.run(['c++','-O3','-Wall','-Wextra','-std=c++17',HERE/'gate_strike.cpp','-o',EXE],check=True)
    assert generate(verify())==(HERE.parent/'Mod6WeakOR'/'BadLine.lean').read_text()
    summary=[]
    def record(line):
        print(line,flush=True)
        summary.append(line)
    out,_=run(40000)
    for row in out.splitlines():
        record(row)
    reps,log=run('all',8,3)
    assert [int(r.split()[2]) for r in log[:-1]]==[2,4,11,34,156,1044,12346]
    for m in range(8,12):
        if m>8:
            reps,log=run('extend',m,3,data=reps)
        record(log[-1])
        record(f'marked {m} {verify_reps(reps,m)}')
        if reps:
            result,_=run('join',m,data=reps)
            for row in result.splitlines():
                record(row)
        else:
            record(f'empty {m}')
    (HERE/'gate_audit.txt').write_text('\n'.join(summary)+'\n')


if __name__=='__main__':
    main()
