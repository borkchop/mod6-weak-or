#!/bin/bash
# r_min / m_min of every valid N = 10 orbit representative of the m = 4 classes (dumps of rd_m4_driver.py).
# b = G(Hx) with the unique G (up to scalar) of each class (runs/d2m4_G_reps.txt).  Chunks of 600 b per
# rd_highrank process (each well under 60 s), 4 in parallel.  Output: runs/d2m4_valid10_ranks.txt
cd "$(dirname "$0")"; T=$(mktemp -d); out=runs/d2m4_valid10_ranks.txt; : > $out
while read m z lab; do
  g=$(grep "^$lab:" runs/d2m4_G_reps.txt | awk '{print $2}'); d=runs/d2m4_exh_dump10_$lab.txt
  [ -s $d ] || { echo "$lab: no valid N=10 multisets" >> $out; continue; }
  python3 rd_gh2b.py 4 $z G=$g < $d > $T/b_$lab.txt
  split -l 600 $T/b_$lab.txt $T/c_${lab}_
  ls $T/c_${lab}_* | xargs -P 4 -I{} sh -c 'timeout 59 ./rd_highrank stdin 10 < {} > {}.out'
  cat $T/c_${lab}_*.out > $T/r_$lab.txt
  echo "$lab: $(wc -l < $T/r_$lab.txt)/$(wc -l < $d) orbit reps ranked; $(grep -o ' rmin=[0-9]*' $T/r_$lab.txt | sort | uniq -c | tr -s ' ' | tr '\n' ' ')| $(grep -o 'mmin=[0-9]*' $T/r_$lab.txt | sort | uniq -c | tr -s ' ' | tr '\n' ' ')| cons=1: $(grep -c 'cons=1' $T/r_$lab.txt)" >> $out
  paste -d' ' $T/b_$lab.txt $T/r_$lab.txt | grep 'mmin=4' | head -3 | sed "s/^/  $lab m_min=4 example (c m | report): /" >> $out
done < runs/d2m4_classes.txt
rm -rf $T; cat $out
