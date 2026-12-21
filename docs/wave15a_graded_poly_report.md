# Wave 15A: graded polynomials mod M and the N/(dK) ratio

Base: `main` @ `08f772ab2feb0364dfe5addfb2e2bfa7e1a2b9f3`.
Branch: `wave15a/d3-d4-modM-bbr-breaker`.
No Lean formalizations. Every number below was recomputed by
`scripts/verify_wave15a.py`.

Verifier output:

```
VERIFIED 21/21
TAMPER_REJECTED 21/21
BBR_SANITY_OK
B_SUM_GATE_OK
```

The verifier loads `experiments/wave15a/witnesses.json`. For a mod-M
witness it checks `Q(w) % M != 0` on every nonzero block-weight state,
recomputes the exact indicator degrees by a factored binomial Möbius
transform, and, when `N <= 18`, repeats the check and the Möbius degree
on all `2^N` Boolean inputs. For an explicit pair it checks every
`2^N` input and recomputes both degrees by the Boolean Möbius transform.
Each witness is then zeroed and must be rejected.

## Verified ratios

The claimed benchmark is the symmetric pair `e1+e4` at `N = 14`,
`d = 4`, `K = 2`, with `N/(dK) = 14/8 = 1.75`. That pair is in the
witness file as `e1e4_N14` and verifies: `q = e1+e4` over `F_2`, and a
degree-2 polynomial over `F_3` equal to 1 on every zero of `q` except
the origin.

A smaller pair beats that ratio.

| witness | N | d | K | N/(dK) | what was checked |
|---|---:|---:|---:|---:|---|
| `sum_pair_N5` | 5 | 1 | 1 | 5 | `q = e1` over `F_2`, `P = e1` over `F_3`, all 32 inputs |
| `sum_pair_N4` | 4 | 1 | 1 | 4 | same pair on 16 inputs |
| `bbr_weight_M6_N5` | 5 | 1 | 2 | 5/2 | `Q(w) = w`, `M = 6`; indicators of `2 ∤ w` and `3 ∤ w` |
| `maxN_M18_L7` | 17 | 1 | 8 | 17/8 | `Q(w) = w`, `M = 18` |
| `maxN_M12_L4` | 11 | 3 | 2 | 11/6 | `Q(w) = w`, `M = 12` |
| `maxN_M24_L10` | 23 | 7 | 2 | 23/14 | `Q(w) = w`, `M = 24` |
| `maxN_M36_L25` | 24 | 2 | 8 | 3/2 | 2-block quadratic, `M = 36` |
| `maxN_M36_L13` | 30 | 3 | 8 | 5/4 | `Q(w) = w`, `M = 36` |
| `capped_M12_L18` | 13 | 3 | 4 | 13/12 | 2-block, `M = 12`, `d <= 3`, `K <= 4` |
| `maxN_M12_L16` | 19 | 3 | 6 | 19/18 | 2-block cubic, `M = 12` |
| `maxN_M24_L22` | 25 | 7 | 4 | 25/28 | 2-block quadratic, `M = 24` |
| `e1e4_N14` | 14 | 4 | 2 | 7/4 | benchmark pair |

The `N = 5` sum pair is a weak-OR pair because a nonempty set of size
at most 5 cannot have weight divisible by both 2 and 3. Its degrees are
exactly 1 and 1, so the ratio is exactly 5. This is the best verified
ratio in the file.

The `M = 6` weight witness is the same zero pattern with the 0-1
indicator of `3 ∤ w`. That indicator has exact `F_3` degree 2, so the
indicator ratio is `5/2 = 2.5`. `BBR_SANITY_OK` is this witness.
`B_SUM_GATE_OK` is the degree-1 sum pair.

An exhaustive enumeration of linear forms over `F_2` and `F_3`, run
before the stop, found no degree-`(1,1)` pair at `N = 6` or `N = 7`.
That negative result is not rechecked by the verifier. The positive
`N = 5` pair is.

## Graded search

`scripts/wave15a_graded_search.cpp` enumerates 1-block and 2-block
polynomials

`Q = c1 e1 + c2 e2 + c3 e3 + ...`

with 2-adic coefficients restricted to the graded steps `2, 4` on the
higher terms, combined by CRT with a 3-adic side. For every retained
hit the C++ code records exact indicator degrees. The verifier then
recomputes those degrees from the stored coefficients.

Search coverage that actually finished:

| side | M | tried | max N | best indicator ratio | best N with `d <= 2^k-1` and `K <= 2(3^r-1)` |
|---|---:|---:|---:|---:|---:|
| 1-block | 6 | 432 | 5 | 2.5 | 5 (`d=1,K=2`) |
| 1-block | 12 | 6912 | 11 | 2.5 | 11 (`d=3,K=2`) |
| 1-block | 18 | 11664 | 17 | 2.5 | 17 (`d=1,K=8`) |
| 1-block | 24 | 110592 | 23 | 2.5 | 23 (`d=7,K=2`) |
| 1-block | 36 | 186624 | 30 | 2.5 | 30 (`d=3,K=8`) |
| 2-block | 12 | 279936 | 19 | 2.5 | 13 (`d=3,K=4`) |
| 2-block | 18 | 8748 | 17 | 2.5 | 17 (`d=1,K=8`) |
| 2-block | 24 | 3981312 | 25 | 2.5 | 25 (`d=7,K=4`) |
| 2-block | 36 | 279936 | 24 | 2.5 | 24 (`d=2,K=8`) |

The best indicator ratio inside this search is `2.5`, attained by the
weight polynomial at `N = 5`. No captured graded witness has indicator
ratio above `2.5`.

### N versus M

Targets were `N >= M+1` with `d <= 2^k-1` and `K <= 2(3^r-1)`.

- `M = 12`. Degree-capped 2-block maximum in the finished menu: `N = 13`,
  `d = 3`, `K = 4`, blocks `(2, 11)`. That equals `M+1` and does not
  reach `N >= 14`. Without the cap `K <= 4`, the same menu reaches
  `N = 19` on blocks `(15, 4)` with exact degrees `d = 3`, `K = 6`.
  The terms are `9 e1(B0) + e1(B1) + 8 e2(B0) + 6 e1(B0)e1(B1) + 4 e3(B0)`.
  The verifier confirms `Q != 0 mod 12` on all 80 nonzero weight states
  of that block grid. `K = 6` is larger than `2(3-1) = 4`.
- `M = 18`. Finished maximum `N = 17`, which is `M-1`, not `N >= 20`.
- `M = 24`. Degree-capped 2-block maximum `N = 25`, `d = 7`, `K = 4`,
  blocks `(11, 14)`. That equals `M+1` and does not reach `N >= 26`.
- `M = 36`. Finished maximum `N = 30` from the weight polynomial,
  with `d = 3`, `K = 8`. The 2-block menu reached `N = 24` with
  `d = 2`, `K = 8`. Neither reaches `N >= 38`.
- `M = 48` and `M = 72`, and the 3-block and 4-block ranges up to
  `N = 60`, were not searched. The run was stopped at the time cap
  before those loops.

These maxima are maxima of the coefficient menus that finished. They
are not impossibility proofs for the missing coefficient ranges.

## Files

- `scripts/wave15a_graded_search.cpp` — search that produced the mod-M hits.
- `scripts/verify_wave15a.py` — standalone verifier.
- `experiments/wave15a/witnesses.json` — witnesses loaded by the verifier.
- `experiments/wave15a/graded_hits.jsonl` — raw search output, including repeated hits that the verifier file deduplicates.

Reproduce:

```
g++ -O3 -std=c++17 -o /tmp/wave15a_graded scripts/wave15a_graded_search.cpp
python3 -B scripts/verify_wave15a.py
```
