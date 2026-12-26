# Covering code \(K_4(10,5)\)

Search and verification for a quaternary covering code of length 10 and radius 5.

The standing literature upper bound is \(K_4(10,5) \le 54\) (Rivas–Soriano, 2006).
This directory contains a verified 52-word covering, which gives
\(K_4(10,5) \le 52\).

## Witness

`witness_q4_n10_R5_M52.txt` lists 52 distinct words over `{0,1,2,3}`.
The code is the union of 13 cosets of the quaternary repetition code
`{0000000000, 1111111111, 2222222222, 3333333333}`.

The same 52 words were previously posted as an \(F_2\)-additive coset-union
certificate in [nondoli11/covering-code-records](https://github.com/nondoli11/covering-code-records)
(`codes/k4/K4_10_5_M52.json`). The files here are an independent expansion and
audit of that construction, together with the search programs used to look for
a smaller code.

Exact covering data for the 52-word code:

- space size \(4^{10} = 1{,}048{,}576\)
- covering radius 5
- distance histogram: 52, 1560, 21012, 164464, 599216, 262272
- every codeword is essential: deleting any one word leaves 178 to 445 holes

## Verification

Three independent checks:

```bash
bash verify_all.sh witness_q4_n10_R5_M52.txt
```

1. C++ ball-marking and BFS (`solver verify`)
2. Python tuple BFS and all-pairs Hamming scan (`verify_independent.py`)
3. 1-word deletion sensitivity (`verify_deletion.py`)

## Search for \(M = 51\)

The programs in this directory also search for a 51-word covering:

- `solver.cpp`: simulated annealing, tabu, drop-repair, coset search
- `focus.cpp`: focused local search
- `repair.cpp`: reverse-voting 1-opt / 2-opt
- `lns.cpp`: ruin-and-recreate

The best 51-word code found is `near_miss_q4_n10_R5_M51_holes7.txt`.
It has covering radius 6 and exactly 7 uncovered words. Exact 1-opt and
greedy 2-opt from that code did not reach 0 holes.

Leaps in Bounds certificate: `covering-code-4-10-5-upper-52.yml`.
