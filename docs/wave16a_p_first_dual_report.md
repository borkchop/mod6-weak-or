# Wave 16A: P-first dual search

Base: `main` at `08f772ab2feb0364dfe5addfb2e2bfa7e1a2b9f3`.
Branch: `wave16a/exact-sat-n12-d3-k2-breaker`.

No Lean files were added.

## Convention checked on main

`Mod6WeakOR/CoupledEquiv.lean` is the repo's exact pair:

- `q` is an `F2` polynomial of degree at most `d` with `q(0) = 0`.
- `P` is an `F3` polynomial of degree at most `K` with `P(0) = 1`.
- For every nonzero Boolean point `x`, `q(x) = 1` or `P(x) = 0`.

That is an origin separator of `Z(q)`. `origin_sep_to_weakOR` sends it to the weak-OR partner `F = 1 - P`, still of degree `K`. Given `P`, a degree-`<= d` partner `q` exists exactly when the `F2` system `q(0) = 0` and `q = 1` on `supp(P) \ {0}` is consistent. The search code solves that system by `uint64_t` XOR elimination, and solves the dual `F3` system (degree `<= K`, `P(0) = 1`, vanish on `Z(q) \ {0}`) the other way.

## What was run

`experiments/wave16a/p_first_search.cpp` (`g++ -O3`) implements both oracles, a P-coefficient anneal with tabu and joint local search, and a symmetric-plus-monomial scan around `e1+e2+e3` and `e1+e4`. The search was stopped on the watchdog. Counts below are the runs that finished. Logs: `experiments/wave16a/probe_n*.log`.

## Verified witness

One captured pair passes the exhaustive Python verifier on all `2^12` points.

| N | d | K | deg q | deg P | violations | `N/(dK)` | source |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 12 | 4 | 2 | 4 | 2 | 0 | 1.50 | `σ1+σ4` with `P = 1 + 2σ1 + σ2` |

File: `experiments/wave16a/witnesses/n12_d4_k2_sym.json`.

This pair is the separator already proved on `main` for every `7 <= M <= 14` (`symQuartic_origin_degree_eq_two`). It is a calibration of the oracle and the verifier. It is not a new bound. The ratio `1.50` does not beat the `1.75` BBR benchmark, and the degree is `4`, so it does not reach the cubic target.

The same `P` does not admit a degree-`3` `q`: the `F2` system at `d = 3` has rank `298` and defect `1` on a support of `1365`.

## Targets

No witness was found for any target. No ratio improvement is claimed.

### `(N = 12, d = 3, K = 2)`, ratio `2.00`

| check | result |
| --- | --- |
| `F3` oracle on `e1+e2+e3` | inconsistent, `991` nonzero zeros, rank `78`, defect `1` |
| all `7` nonzero symmetric cubics | no degree-`2` separator |
| all `298` single monomial flips of `e1+e2+e3` | no degree-`2` separator |
| `16599` random 2–4 monomial flips | no degree-`2` separator |
| P-first anneal, `10933` trials | best heuristic violations `424`, exact hits `0` |

### `(N = 15, d = 4, K = 2)`, ratio `1.875`

| check | result |
| --- | --- |
| explicit `1+2σ1+σ2` on `e1+e4` | `1` violation (weight `15`) |
| `F3` oracle on `e1+e4` | inconsistent, `19087` nonzero zeros, rank `120`, defect `1` |
| `F2` oracle on that `P` at `d = 4` | inconsistent, support `10921`, rank `1940`, defect `1` |
| all `15` nonzero symmetric quartics | no degree-`2` separator |
| all `1940` single monomial flips of `e1+e4` | no degree-`2` separator |
| `207` further random multi-flips | no degree-`2` separator |

### `(N = 16, d = 4, K = 2)`, ratio `2.00`

| check | result |
| --- | --- |
| explicit `1+2σ1+σ2` on `e1+e4` | `16` violations |
| `F3` oracle on `e1+e4` | inconsistent, `37383` nonzero zeros, rank `136`, defect `16` |
| `F2` oracle on that `P` at `d = 4` | inconsistent, support `21844`, rank `2516`, defect `16` |
| all `15` nonzero symmetric quartics | no degree-`2` separator |
| single monomial flips of `e1+e4` | `357` of `2516` checked, all failed; scan stopped |

`F3` on the symmetric cubic at these arities is also inconsistent (defects `455` at `N = 15` and `1820` at `N = 16`).

## Verdict

The three target records are not broken by any pair verified in this wave. The only exhaustive witness is the known degree-`4` separator at `N = 12`, with `0` violations on `4096` points.
