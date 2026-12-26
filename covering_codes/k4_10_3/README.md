# K_4(10,3) covering-code search

Self-contained search for a quaternary covering code of length 10 and radius 3.

## Verify a witness

```
python3 verify_covering.py --self-test
python3 verify_covering.py witness_M747.txt
python3 verify_covering.py --negative-control witness_M747.txt
```

The verifier checks all `4^10 = 1,048,576` words in two independent ways:
radius-3 ball marking, and multi-source BFS distances.

## Build the C++ engine

```
make
./engine yates-self-test
./engine local-self-test
```

The engine implements Marosi-style focused local search, truncated-Yates LNS,
octacode suffix deletion, and a greedy Yates constructor.

## Search lanes

```
./engine direct-sum data/direct_sum_1024.txt
./engine suffix 90 2 data/suffix_try.txt
python3 pattern_search.py --time 180 --out data/pattern_search.txt
python3 suffix_cpsat.py --time 120 --target 767
python3 orbit_search.py --kind C10 --max-m 900
python3 composition_search.py --max-m 2000
./engine lns data/pattern_search.txt 746 8 1 data/lns_out.txt
```

See `REPORT.md` for the verified bound and the literature context.
