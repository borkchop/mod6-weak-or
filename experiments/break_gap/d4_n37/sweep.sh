#!/bin/sh
# usage: sweep.sh k N d timeout_sec -> run blocksat.py on all partitions of N into k parts, 4 in parallel
k=$1; N=$2; d=$3; to=$4
export d to
python3 -c "
def parts(n,k,lo):
    if k==1:
        if n>=lo: yield (n,)
        return
    for a in range(lo, n//k+1):
        for r in parts(n-a,k-1,a): yield (a,)+r
for p in parts($N,$k,1): print(' '.join(map(str,p)))
" | xargs -P 4 -I{} sh -c 'o=$(timeout $to python3 blocksat.py $d {} | head -1); [ -n "$o" ] && echo "$o" || echo "d=$d sizes={} TIMEOUT(${to}s)"'
