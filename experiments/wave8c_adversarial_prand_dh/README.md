# Wave 8C — Adversarial `p_rand -> 0` and max-`d_H` kill search

**KILL-GATE 1 HIT. KILL-GATE 2 HOLDS.**

A degree-3 polynomial at `N = 10` with `o(Z(q)) = 3 > 2`, `rank(E) = M = 56`, and analytic rank `5` has exact

```
p_rand(q, 2) = 36/1024 = 0.03515625.
```

That is below `0.10` and below `0.05`. It is not below `0.01`, and it is not `0`. No searched degree-3 polynomial beat `e1+e2+e3` downward on origin degree.

No Lean file was added. No pull request was merged.

## Attack 1 — minimum `p_rand`

`p_rand(q, K)` is the fraction of characters `alpha` for which the Wave 7A Gram

```
G^(alpha)_{S,T} = sum_{x in Z'(q)} (-1)^{<alpha,x>} x^{S union T}  (mod 3)
```

admits a solution of `G^(alpha) c = e_empty`. Every reported row has `o(Z(q)) > K`.

Family scan, exact for `N <= 12` and 256-sample for `N >= 14` on the cells that finished: 140 rows, worst family density `117/256 = 0.457` on `e123 + sparse cubic` at `N = 16`, `K = 4`. Sampled hill-climbing from named starts never went below `0.628`.

Exact hill-climbing from the family-scan worst rows then dropped the density:

| instance | N | K | o | rank(E)/M | arank | p_rand | exhaustive |
|---|---:|---:|---:|---|---:|---:|---|
| climbed `e123+sparse`, `rank(E)=M` | 10 | 2 | 3 | 56/56 | 5.00 | **36/1024 = 0.0352** | yes |
| climbed `e123+sparse` | 10 | 2 | — | 56/56 | — | 183/1024 = 0.1787 | yes |
| climbed `e123+sparse` | 12 | 3 | 4 | 299/299 | 6.00 | 1042/4096 = 0.2544 | yes |
| family `e123+sparse` | 16 | 4 | 5 | 2517/2517 | 2.02 | 117/256 = 0.4570 | 256-sample |

The `N = 10` champion is the locked extremal. Continued exact hill-climbing from that polynomial, including four extra seeds, stayed at `36/1024`. The last `N = 16`, `K = 4`, `rank(E)=M` remeasure was cut off at wrap-up and is not locked.

So Kill-Gate 1 answers:

* Can any degree-3 `q` with `o(Z(q)) > K` achieve `p_rand < 0.10`? **Yes.**
* `< 0.01`? **Not in this scan.**
* `= 0`? **Not in this scan.** At least one character still certifies `o > 2` on the champion.

The champion also sits on the high-analytic-rank / full-evaluation-rank side of the dichotomy: `arank = 5` and `rank(E) = M`.

## Attack 2 — minimum `o(Z(q))`

Exact unrestricted origin degrees of `e1+e2+e3`:

| N | o | d_H | o + d_H |
|---:|---:|---:|---:|
| 12 | 3 | 9 | 12 |
| 14 | 3 | 11 | 14 |
| 16 | 4 | 12 | 16 |
| 18 | 4 | 14 | 18 |
| 20 | 5 | 15* | 20* |

`*` At `N = 20` the separator of degree 5 was stored. The gate degree `15` is the Wave 7C identity value `N - o`; the gate interpolator was not finished before the cap.

No searched non-symmetric degree-3 family beat those values. Closest rows: `e123+sparse` has `o = 4, 5, 5` at `N = 12, 14, 16`. At `N = 18` every non-`e123` family had no degree-3 separator, so `o >= 4`. At `N = 20` every non-`e123` family had no degree-4 separator, so `o >= 5`. Hill-climbing from `e123` stayed at `o = 3, 3, 4, 4` for `N = 12, 14, 16, 18`. A random-cubic climb at `N = 12` stayed at `o = 6`.

Locked extremal lower bounds on the searched degree-3 adversaries:

```
o(Z(q)) >= 3, 3, 4, 4, 5    at N = 12, 14, 16, 18, 20
d_H(q)  <= 9, 11, 12, 14, 15
```

Kill-Gate 2: **no degree-3 beater**. The searched extremal remains `e1+e2+e3`.

The user-facing BBR slogan `o = 4` at `N = 12..19` is the later wall. The unrestricted interpolator gives the smaller exact values `o = 3` at `N = 12, 14` and `o = 4` at `N = 16, 18`.

## What this does not prove

* `p_rand = 0.035` is a finite kill of the `0.10` density gate. It does not show that successful characters become exponentially rare, and it does not empty the character set.
* The Attack 2 census is a finished family scan plus a short hill climb, not an exhaustive degree-3 classification through `N = 20`.
* Search stopped at the 18-minute cap. One `N = 16` rank-constrained remeasure and the `N = 20` gate interpolant were unfinished.

## Gates and verifier

```
python3 -B experiments/wave8c_adversarial_prand_dh/verify.py
```

Expected tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 141/141
```

The verifier rebuilds `e1+e2+e3`, rechecks the locked champion separator, gate, dual, exact origin degree, `rank(E) = M`, and exhaustive `p_rand`, rejects a tampered dual and a tampered separator, checks the degree-5 symmetric separator of `e1+e2+e3` at `N = 23`, and checks the `b = sum x_i` origin-degree gate.
