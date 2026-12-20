#!/bin/bash
# perturbations of b = 2e2+e3 at N=28; run each through exact CEGAR
N=28
run(){ tag=$1; shift; echo "== $tag $*"; ./cegar3 $N 0 2 1 "$@" | grep -E "INCONS|FOUND|density" ; ./cegar3_last_viol 2>/dev/null; }
case $1 in
A) for c in 1 2; do run lin$c 1:$c; run quad$c 3:$c; run cub$c 7:$c; done ;;
B) for a in 0 1 2; do for b in 0 1 2; do for c in 0 1 2; do [ "$a$b$c" = "000" ] && continue; [ $a$b$c \> 111 ] && continue;
     run tri$a$b$c 1:$a 2:$a 4:$a 3:$b 5:$b 6:$b 7:$c; done; done; done ;;
C) for a in 0 1 2; do for b in 0 1 2; do for c in 0 1 2; do [ "$a$b$c" = "000" ] && continue; [ $a$b$c \< 112 ] && continue;
     run tri$a$b$c 1:$a 2:$a 4:$a 3:$b 5:$b 6:$b 7:$c; done; done; done ;;
D) for c in 1 2; do args=""; for j in $(seq 0 26); do args="$args $(printf %x $(( (1<<27)|(1<<j) ))):$c"; done; run vtxpair$c $args; done ;;
esac
