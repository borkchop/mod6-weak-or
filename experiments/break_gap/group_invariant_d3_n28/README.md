# Group-invariant `d = 3`, `N = 28` hunt

Exact joint search for a degree-`≤ 3` mod-6 weak-OR pair `(q, b)` that is
invariant under a prescribed permutation group `G ≤ S_N`.

A pair is valid when every nonzero point `x ∈ {0,1}^N` has `q(x) ≠ 0` or
`b(x) ≠ 0`. Here `q` is multilinear over `F_2` and `b` is multilinear over
`F_3`, both with zero constant term.

## Method

1. Compute the `G`-orbits of monomials of degree `1,2,3`. An invariant pair
   is determined by `M` binary coefficients of `q` and `M` ternary
   coefficients of `b`.
2. Seed the master with low-weight evaluation profiles and with forced
   profiles on which every invariant `q` vanishes or every invariant `b`
   vanishes.
3. CaDiCaL searches the invariant coefficient space.
4. `check_fast` evaluates a candidate on all `2^N` points. Because `q` and
   `b` are `G`-invariant, one representative per violated profile is enough.
5. A SAT model with zero checker violations is accepted only after
   `verify.c` independently scans all `2^N - 1` nonzero points.

UNSAT runs write the blocking profile list to `proofs/*.unsat.json`.

## Build

```sh
cd experiments/break_gap/group_invariant_d3_n28
g++ -std=c++17 -O3 -fopenmp check_fast.cpp -o check_fast
cc -O3 verify.c -o verify
g++ -std=c++17 -O3 enum_profiles.cpp -o enum_profiles
# optional standalone solver; otherwise PySAT CaDiCaL is used
# git clone --depth 1 https://github.com/arminbiere/cadical.git /tmp/cadical
# make -C /tmp/cadical && mkdir -p bin && cp /tmp/cadical/build/cadical bin/cadical
```

Python needs `python-sat`.

## Run

```sh
python3 -B census.py
python3 -B cegar.py S27 --n 27
python3 -B cegar.py AGL127 --n 27
python3 -B cegar.py PSL27_pairs --n 28
python3 -B run_batch.py --n 28 --max-M 46
```

`verify poly.txt` is the independent certificate checker. Exit code 0 means
zero violations on every nonzero point.
