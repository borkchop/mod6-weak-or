# Wave 28P: direct `Z/6Z`, Hensel lifts, and block SAT

Attack on the Barrington–Beigel–Rudich `O(√N)` degree for mod-6 weak-OR.
The finite targets were an explicit `bad = 0` pair at degree `3` on
`N ≥ 28` or degree `4` on `N ≥ 37`. No such witness was found.

A weak-OR pair `(q, F)` is exactly a multilinear polynomial `H` over
`Z/6Z` with `H(0) = 0` and `H(x) ≢ 0 (mod 6)` for every nonzero Boolean
`x`. The coupled lift is `H = 3q + 2F`. `bad` counts nonzero Boolean
inputs at which both `q` and `F` vanish, equivalently at which `H ≡ 0
(mod 6)`.

## Equivalence and Hensel lifts

`3a + 2b ≡ 0 (mod 6)` with `a ∈ {0,1}` and `b ∈ {0,1,2}` forces
`a = b = 0`. Leading terms of `q` and `F` therefore cannot cancel in
`H`, so a direct `Z/6Z` polynomial has degree `max(deg q, deg F)`.
The identity is checked by `./search cancel`.

On the Boolean cube every function `{0,1}^N → Z/6Z` has a unique
multilinear representative, recovered by Möbius inversion over `Z`.
Lifting coefficients from `Z/6Z` to `Z/12Z`, `Z/18Z` or `Z/36Z` does
not change values modulo `6`. Symmetric exhaustive scans:

| degree | `Z/6Z` max `N` | mod 12 | mod 18 | mod 36 |
|---|---|---|---|---|
| 1 | 5 | 5 | 5 | 5 |
| 2 | 8 | 8 | 8 | 8 |
| 3 | 27 | 27 | 27 | 27 |
| 4 | 36 | 36 | 36 | (skipped: `36^4` enumeration) |
| 5 | 53 | | | |
| 6 | 62 | | | |

These match the known symmetric ceilings, including `N = 27` at
degree `3` and `N = 36` at degree `4`. Direct two-block search over
`Z/6Z` and the CRT pair search agree at degree `2` (`max N = 10`).

## Structured searches with no witness

Every split below was decided UNSAT by CaDiCaL. Two-block degree `3`
at `N = 28` was also exhausted in C++ (`2^9 · 3^9` per split). Kissat
re-solved every two-block split at `(d,N) = (3,28)` and `(4,37)`, and
every three-block split at `(3,28)`.

| family | degree | `N` | splits | verdict |
|---|---|---|---|---|
| symmetric | 3 | 28 | 1 | UNSAT (`bad = 1` on the known seed) |
| symmetric | 4 | 37 | 1 | UNSAT (symmetric max `N = 36`) |
| two-block | 3 | 28 | 14 | all UNSAT |
| three-block | 3 | 28 | 65 | all UNSAT |
| four-block | 3 | 28 | 169 | all UNSAT |
| two-block | 4 | 37 | 18 | all UNSAT |
| three-block | 4 | 37 | 114 | all UNSAT |
| four-block probes | 4 | 37 | 8 selected splits | all UNSAT |

Kissat independently reconfirmed four sample four-block splits at
degree `3`, `N = 28`, including the balanced split `(7,7,7,7)`.

Two-block degree `4` still reaches `N = 36` on the split `(1, 35)`,
so the `N = 37` two-block failure is a one-point miss of a live family.

Integer two-block cubics with coefficients in `{-1,…,4}` reach `N = 27`
and miss `N = 28` on every split. Products of block-weighted linear
forms with coefficients in `{-2,…,3}` stop at `N = 5`, the same
ceiling as `weight^d`.

## Unrestricted and cyclic CEGAR

Unrestricted CEGAR at degree `3`, `N = 28` ran 22 iterations / 163 s.
Each candidate was checked on all `2^28` inputs by the independent
C++ zeta evaluator `check_unrestricted`. The last candidate still had
`bad = 42815811`. The same loop is inconclusive at `N = 27`, where a
witness exists, so a timeout is not an UNSAT certificate.

Cyclic (`C_N`-invariant) CEGAR uses 123 orbits at `N = 27` and 132
orbits at `N = 28`. Both runs timed out with tens of millions of
remaining bad inputs.

The unrestricted degree-`3`, `N = 28` question, and the unrestricted
degree-`4`, `N = 37` question, remain open. No `o(√N)` family was
produced: BBR-style block composition still multiplies degrees.

## Reproduce

```
g++ -O3 -march=native -std=c++17 -o search search.cpp
g++ -O3 -march=native -std=c++17 -o check_unrestricted check_unrestricted.cpp
g++ -O3 -march=native -std=c++17 -o quad_int_scan quad_int_scan.cpp
./search cancel
./search sym
./search hensel
./search equiv
./search twoblock3
./search product
./quad_int_scan
python3 kblock_sat.py --d 3 --N 28 --k 2 --timeout 150
python3 kblock_sat.py --d 3 --N 28 --k 3 --timeout 150
python3 kblock_sat.py --d 4 --N 37 --k 2 --timeout 150
python3 verify.py witness_d3n27_k2.json
```

The degree-`3`, `N = 27` two-block witness in
`witness_d3n27_k2.json` is a control, not a record. After the
wall-clock stop, `python3 verify.py` rechecks the locked controls
and prints `VERIFIED X/X`, `TAMPER_REJECTED`, `BBR_SANITY_OK` and
`B_SUM_GATE_OK`. See `LOCKED.md`.
