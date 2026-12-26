# Knuth Exercise 7.2.2.4–225

Hamiltonian cycles in the shift-and-save-or-bump digraph `SB(m, n)`.

## What is proved here

- Every bump set defines a permutation (`PROOF.md`, Lemma 1).
- Every fiber meets `m` distinct necklaces (Lemma 2).
- Constant suffixes are bumped in every Hamiltonian cycle (Lemma 3).
- For `m = 2`, the binary PCR3 rule gives a Hamiltonian cycle of `SB(2, n)` for every `n ≥ 2` (Theorem 4).

## What is checked, and not yet proved for every parameter

- A length-3 bump rule is implemented in `verify_sb_mn.py` and `sb_core`. The walk from `000` is a single cycle for every `m` from 2 through 100. `PROOF_SB_m_3.md` proves that the rule always takes legal arcs, that the successor is bijective, and that every orbit meets the section `x = 0`. It does not yet contain the return traces and section itinerary needed for a proof at arbitrary `m`. The Lean development in `lean/` checks the edge and bijection statements, and checks the single-cycle claim for `m = 2, 3, 4, 5`.
- Knuth's counts `(2, 12, 88, 7510)` for `SB(m, 3)`, `m = 2..5`, are reproduced.
- Finite bump-set witnesses for a grid of odd lengths are stored in `witnesses/`. The covered pairs are listed in `RESULTS.md`. Those witnesses are not a uniform construction for all `m > 1` and all odd `n > 2`.

## Commands

```bash
g++ -O3 -std=c++17 -o sb_core sb_core.cpp
./sb_core count 2 3
./sb_core count 5 3
python3 verify_sb_mn.py --counts
python3 verify_sb_mn.py --rule n3 --m-max 100
python3 verify_sb_mn.py --rule binary --n 9
```

`verify_sb_mn.py --counts` enumerates `m ≤ 4` in Python. The `m = 5` count is the `sb_core count 5 3` run, because `2^25` walks are slow in pure Python.
