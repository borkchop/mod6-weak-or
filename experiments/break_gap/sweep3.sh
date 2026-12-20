#!/bin/bash
# all 3-block splits n1>=n2>=n3>=1 of N, q symmetric mask, db
q=$1; db=$2; N=$3
for c in $(seq 1 $((N/3))); do for b in $(seq $c $(( (N-c)/2 ))); do a=$((N-b-c)); ./fixq_blocks $q $db $a $b $c L200000000 | head -2; done; done
