# Interchangeable-core runs at degree three

**An interchangeable core of 14 or more is excluded at N = 28.**
Both methods timed out on 13+15. No N = 28 pair passed the search.
The [model, finite checks and replay commands](CORE.md) explain the
scope. In particular, an interchangeable core is preserved by every
permutation of its sites in both polynomials, including in all mixed
terms. This differs from freezing core-only coefficients.

## Full ordered search

All special interactions are free, and the three pure-core coefficients
per field are also free. No cap on flips is imposed. Each method has
an independent 180 s limit from 18+10 onward. Continue if either method
decides a split. Timings include any small delay in returning from the
interrupt. A completed enumeration counts as a decision even when SAT
times out. The C++ scan is independent of SAT and the 72-flip cut.

| Core + specials | Coeffs per field | Ordered SAT | SAT s | Mod 6 | Scan s | Nodes in completed cases |
|:--|--:|:--|--:|:--|--:|--:|
| 21+7 | 101 | see fixed run | – | UNSAT | 0.000297 | 1,679 |
| 20+8 | 139 | see fixed run | – | UNSAT | 0.000510 | 6,098 |
| 19+9 | 186 | UNSAT | 1.3717 | UNSAT | 0.004577 | 34,755 |
| 18+10 | 243 | UNSAT | 9.0487 | UNSAT | 0.007475 | 227,264 |
| 17+11 | 311 | UNSAT | 71.2504 | UNSAT | 0.031538 | 1,577,585 |
| 16+12 | 391 | TIMEOUT | 180.0059 | UNSAT | 0.339721 | 11,143,200 |
| 15+13 | 484 | TIMEOUT | 180.0015 | UNSAT | 1.058760 | 86,242,011 |
| 14+14 | 591 | TIMEOUT | 180.0076 | UNSAT | 19.421300 | 1,494,914,289 |
| 13+15 | 713 | TIMEOUT | 180.0059 | TIMEOUT | 180.014000 | 8,736,414,523 |

The ordered CEGAR counts are given below. The 21+7 and 20+8 SAT
runs fixed the core-only seed. The scan covered all pure-core choices
there as well. The original uncapped 19+9 SAT runs used 300 s limits.
At 13+15 the scan finished roots (1,1,1), (1,3,1) and (3,3,1) and
stopped during (3,5,1). The coordinates are B(0), H(0), g modulo 6.
An incomplete branch gives no UNSAT conclusion.

The Python checker without singleton sorting confirmed 21+7, 20+8
and 19+9. With sorting it confirmed 18+10, 17+11 and 16+12 in
14.13 s combined and 15+13 in 120.93 s. The 14+14 C++ audit completed
all ten roots, including two handled by the residue test.

## Joint SAT ledger

Each row uses the cubic seed (e₁+e₂+e₃, 2e₂+e₃) for flip accounting.
“open” means the full coefficient range. Iterations include the final
UNSAT decision, and exclude interrupted solves. Rows count active
points, modulo core permutations when applicable. CNF counts submitted
clauses, excluding native cardinality constraints.

* **symmetric** freezes the core-only seed and ties the core in mixed
  terms. Every special remains independent.
* **full** also frees the core-only coefficients.
* **ordered** is full with a lossless sort of singleton profiles.
* **free** freezes the core-only seed but lets every mixed coefficient
  vary independently. The 21+7 model has 4,242 free field coefficients
  including the special-only terms. The count 4,248 includes the six
  fixed pure-core profile coefficients. It does not have an interchangeable
  core in general.

The first row is the 60 s validation gate at N = 26. The separate
C++ verifier checked all 67,108,863 nonzero inputs of
[GATE_19_7.json](GATE_19_7.json) with zero violations. The other
rows have N = 28. The fixed-core sweeps had 180 s limits except the
19+9 seed control, which had 300 s.

| Mode | Split | k | Status | Iterations | Rows | CNF | Wall s |
|:--|:--|--:|:--|--:|--:|--:|--:|
| symmetric | 19+7 | 601 | SAT | 6 | 1760 | 48,044 | 9.0853 |
| symmetric | 21+7 | 72 | UNSAT | 3 | 880 | 44,978 | 0.2136 |
| symmetric | 21+7 | 84 | UNSAT | 3 | 880 | 45,284 | 0.1704 |
| symmetric | 21+7 | 96 | UNSAT | 3 | 880 | 45,522 | 0.1566 |
| symmetric | 21+7 | 120 | UNSAT | 3 | 880 | 46,083 | 0.1587 |
| symmetric | 21+7 | 150 | UNSAT | 3 | 880 | 46,083 | 0.1501 |
| symmetric | 21+7 | open | UNSAT | 6 | 1870 | 51,067 | 0.8529 |
| symmetric | 20+8 | 72 | UNSAT | 4 | 1197 | 49,418 | 0.7682 |
| symmetric | 20+8 | 84 | UNSAT | 4 | 1197 | 51,288 | 0.2301 |
| symmetric | 20+8 | 96 | UNSAT | 4 | 1197 | 51,288 | 0.2256 |
| symmetric | 20+8 | 120 | UNSAT | 4 | 1197 | 49,520 | 0.2599 |
| symmetric | 20+8 | 150 | UNSAT | 4 | 1197 | 49,503 | 0.2634 |
| symmetric | 20+8 | open | UNSAT | 8 | 2541 | 62,384 | 3.8445 |
| free | 21+7 | 72 | TIMEOUT | 11 | 299 | 412,495 | 180.0038 |
| free | 21+7 | 84 | TIMEOUT | 15 | 395 | 419,411 | 180.0033 |
| free | 21+7 | 96 | TIMEOUT | 10 | 275 | 408,825 | 180.0068 |
| free | 21+7 | 120 | TIMEOUT | 12 | 323 | 412,836 | 180.5966 |
| free | 21+7 | 150 | TIMEOUT | 7 | 203 | 403,193 | 180.0513 |
| free | 21+7 | open | TIMEOUT | 7 | 203 | 403,964 | 180.0627 |
| free | 20+8 | open | stopped at pivot | 3 | 108 | – | – |
| symmetric | 19+9 | open | UNSAT | 13 | 4040 | 92,011 | 19.4867 |
| full | 19+9 | open | UNSAT | 12 | 3739 | 549,502 | 12.8203 |
| ordered | 19+9 | open | UNSAT | 11 | 3359 | 683,415 | 1.3717 |
| ordered | 18+10 | open | UNSAT | 16 | 4787 | 973,247 | 9.0487 |
| ordered | 17+11 | open | UNSAT | 23 | 6569 | 1,363,824 | 71.2504 |
| ordered | 16+12 | open | TIMEOUT | 34 | 9485 | 2,023,899 | 180.0059 |
| ordered | 15+13 | open | TIMEOUT | 33 | 8687 | 2,031,070 | 180.0015 |
| ordered | 14+14 | open | TIMEOUT | 38 | 9359 | 2,404,227 | 180.0076 |
| ordered | 13+15 | open | TIMEOUT | 36 | 8301 | 2,430,378 | 180.0059 |

The extra untied 20+8 probe was stopped on the pivot to 19+9. Its
row count is inferred from the 36 starting points plus three batches of 24.
The probe did not reach a terminal decision. The one-active-special
slice calculation is described in [CORE.md](CORE.md).

## Scanner trace

For each root, the count is the number of partial mask visits. A unit
entry means the origin-indicator obstruction applied before branching.
A timeout count omits the unfinished root. For 13+15, negating the
polynomial accounts for the complementary sign.

```text
root 351 profiles=6 nodes=885
root 315 profiles=6 nodes=794
scan 21+7 UNSAT roots=2 completed_nodes=1679 wall=0.000297
root 351 profiles=7 nodes=3200
root 315 profiles=7 nodes=2898
scan 20+8 UNSAT roots=2 completed_nodes=6098 wall=0.000509958
root 331 profiles=8 nodes=744
root 351 profiles=8 nodes=16869
root 315 profiles=8 nodes=16411
root 335 profiles=8 nodes=731
scan 19+9 UNSAT roots=4 completed_nodes=34755 wall=0.00457729
root 331 profiles=10 nodes=8710
root 351 profiles=10 nodes=108698
root 312 profiles=27 nodes=0 unit
root 354 profiles=27 nodes=0 unit
root 315 profiles=10 nodes=101683
root 335 profiles=10 nodes=8173
scan 18+10 UNSAT roots=6 completed_nodes=227264 wall=0.00747496
root 331 profiles=12 nodes=90893
root 351 profiles=12 nodes=717395
root 312 profiles=28 nodes=0 unit
root 354 profiles=28 nodes=0 unit
root 315 profiles=12 nodes=683416
root 335 profiles=12 nodes=85881
scan 17+11 UNSAT roots=6 completed_nodes=1577585 wall=0.0315383
root 331 profiles=14 nodes=768126
root 351 profiles=14 nodes=4944807
root 312 profiles=29 nodes=0 unit
root 354 profiles=29 nodes=0 unit
root 315 profiles=14 nodes=4768660
root 335 profiles=14 nodes=661607
scan 16+12 UNSAT roots=6 completed_nodes=11143200 wall=0.339721
root 111 profiles=16 nodes=1379391
root 131 profiles=16 nodes=1288016
root 331 profiles=16 nodes=6888499
root 351 profiles=16 nodes=35751659
root 312 profiles=30 nodes=0 unit
root 354 profiles=30 nodes=0 unit
root 315 profiles=16 nodes=33148023
root 335 profiles=16 nodes=5109411
root 535 profiles=16 nodes=1242683
root 555 profiles=16 nodes=1434329
scan 15+13 UNSAT roots=10 completed_nodes=86242011 wall=1.05876
root 111 profiles=20 nodes=75179935
root 131 profiles=20 nodes=69932842
root 331 profiles=20 nodes=112327944
root 351 profiles=20 nodes=400377497
root 312 profiles=31 nodes=0 unit
root 354 profiles=31 nodes=0 unit
root 315 profiles=20 nodes=559366646
root 335 profiles=20 nodes=116909247
root 535 profiles=20 nodes=77441168
root 555 profiles=20 nodes=83379010
scan 14+14 UNSAT roots=10 completed_nodes=1494914289 wall=19.4213
root 111 profiles=24 nodes=2888836882
root 131 profiles=24 nodes=2796177630
root 331 profiles=24 nodes=3051400011
scan 13+15 TIMEOUT roots=4 completed_nodes=8736414523 wall=180.014
```
