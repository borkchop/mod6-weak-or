# Wave 30A: prime-N Dickson / trace-sum search

Verdict: **NO_CAPTURE**.

No weak-OR pair was found strictly past the standing ceilings
`d=3 N>=28`, `d=4 N>=37`, `d=5 N>=54`, `d=6 N>=67`, `d=7 N>=78`.
No Lean file is added.

## Standing ceilings

| d | standing N | first target |
|---:|---:|---:|
| 2 | 10 | — |
| 3 | 27 | 28 |
| 4 | 36 | 37 |
| 5 | 53 | 54 |
| 6 | 66 | 67 |
| 7 | 77 | 78 |

## What was implemented

`engine.cpp` is a compiled C++ searcher (`-O3 -march=native -fopenmp`) for
prime lengths `N` on `F_{2^N}`:

- sparse trace sums `Tr(a1 z^{k1} + a2 z^{k2} + ...)`
- Dickson polynomials `Tr(D_m(z,a))`
- linearized products followed by the absolute trace
- partner search by symmetric `F_3` enumeration, cyclic-orbit interpolation,
  and MiniSat CEGAR

Self-test on `N=5,7,29,37` checked field multiplication, normal-basis
conversion, Dickson `D_3(z,0)=z^3`, and `deg Tr(z^k) = wt(k)`.

## Exact coverage

The 18-minute search campaign was not completed. Implementation and
evaluation-speed work consumed the wall clock, and the later stop order
ended the run.

Completed computational checks:

- Engine self-test: passed.
- Partial `d=3`, `N=29` monomial scan, one timed slice:
  - `Tr(z^1)` skipped as linear (`N > 4d+1`).
  - `Tr(z^3)`, `Tr(z^5)`, `Tr(z^7)`, `Tr(z^9)`, `Tr(z^11)`, `Tr(z^13)` each
    had `268435456 = 2^{28}` zeros and no symmetric `F_3` partner of degree
    at most 3. Best symmetric bad counts were about `6.46e7`.
  - The slice timed out while filling `Tr(z^17)`.
- Not completed: two-term and three-term trace sums, general-coefficient
  traces, Dickson family, linearized compositions, and the targets
  `N=31,37,41,43,59,61`.

These partial monomial checks do not exhaust the prime-N families named in
the attack, and they do not prove that the standing ceilings are optimal.

## Replay

```
g++ -O3 -march=native -std=c++17 experiments/wave30a_prime_n_dickson/verify.cpp -o /tmp/wave30a_verify
/tmp/wave30a_verify
```

The verifier independently recomputes the standing witnesses
`d=2 N=10` (matching and two-block), `d=3 N=27`, and `d=4 N=36`,
checks exact degrees and origin zeros, confirms the symmetric seeds fail
at `N=28` and `N=37`, and rejects five one-coefficient tampers.

Expected tail:

```
VERIFIED 8/8
BBR_SANITY_OK
TAMPER_REJECTED
NO_CAPTURE
```
