# Enlarged dual measures

Exact unrestricted `F_3` gate for dual measures on `Z(q) ∪ S(q, K)`.

```sh
python3 -B experiments/enlarged_dual_measure/verify.py
python3 -B experiments/enlarged_dual_measure/run.py --nmin 8 --nmax 12 --random-samples 2 --workers 4
```

`origin_tool.cpp` computes unrestricted origin degrees and separator
existence for `N ≤ 16`. `dual_engine.c` computes ranks, origin-span
tests, dual measures, and disjoint cubes. `verify.py` rechecks every
stored dual by zeta moments and rejects tampered witnesses.

`results.tsv` is the completed table. Duals through degree `K-1` are in
`artifacts/`. A degree-`K` dual on `Z ∪ S` was never found on a completed
row with nonempty `S`.
