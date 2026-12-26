# Wave 11D — minimum leak count and shell-reweighted coset rho

**VERDICT: KILL the density/counting-leak route. DO NOT ADVANCE shell-reweighted `rho_w` as a separator gap on biased `e1+e2+e3`.**

A degree-`o-1` polynomial can leak on a single point of `Z(q)`. That happens exactly, at `K = 1`, for `e1+e2+e3` at `N = 8`, and it happens again at `N = 12`, `K = 2`. Counting or density lower bounds therefore cannot prove `o_{F_3}(Z(q)) = omega(log N)` in general. On the balanced cubics the searched leak counts at `K = o-1` stay large (`5` to `18` at `N = 8`, hundreds at `N = 12`, about `2900` at `N = 14`), but those figures are search upper bounds, and the kill gate is triggered by `e1+e2+e3`.

Shell reweighting does restore separator `rho_w ≈ 1` on `e1+e2+e3`. It does not restore a gap: at every scanned arity the exact symmetric `K = o-1` champion already has `rho_w > 0.98`, against the advance threshold `0.85`.

No Lean file was added. No pull request was merged.

## Definitions

Origin degree `o = o_{F_3}(Z(q))` is the least `F_3` degree of a separator `P` with `P(0) = 1` that vanishes on `Z(q) \ {0}`. Wave 10A zero-hits are the same leaks:

```
L_min(q, K) := min_{deg_{F_3}(P) <= K, P(0)=1} |{x != 0 : q(x)=0 and P(x) != 0}|.
```

Then `o(Z(q)) > K` if and only if `L_min(q, K) >= 1`. The Wave 11D prompt wrote the leak set as `{q = 1}`. That set is the support of a separator, not the obstruction to being a separator: every stored separator has `L_Z = 0` and a large `{q = 1}` support. The identity, the Wave 10A cliff, and the kill gate all use leaks on `Z(q)`. The tables also record `L_1 = |{q = 1 and P != 0}|` for the same champion.

`K = 1` minima are exact, by meet-in-the-middle enumeration of all `3^N` affine polynomials. For `K >= 2` the recorded `L_min` is a search upper bound from multi-start coordinate descent, simulated annealing, tabu search, pair flips, greedy `F_3` max-vanish, and truncated-separator perturbations. On `e1+e2+e3` the weight-symmetric slice is enumerated exactly and kept whenever it beats the unrestricted search.

Shell weights put mass `1/2` on the zero shells `wt ≡ 0 (mod 4)` and mass `1/2` on the one shells, each half proportional to binomial size. Every point has positive weight and `E_w[(-1)^q] = 0`. Then

```
rho_w(q, P) = |E_w[(-1)^{q(x)} (phi_P(x) - mu_w)]| / mu_w,
```

with `phi_P = P^2 mod 3` and `mu_w = E_w[phi_P]`.

## `K = o-1` leak counts

`K = 1` is exact. Higher degrees are searched upper bounds. `frac = L_Z / |{q = 1}|`.

| family | N | o | K | L_Z | L_1 | \|{q=1}\| | frac | method |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| random cubic | 8 | 4 | 3 | 10 | 89 | 140 | 0.07143 | search |
| Tr(x^7) | 8 | 4 | 3 | 18 | 87 | 128 | 0.14062 | search |
| Dickson | 8 | 4 | 3 | 5 | 102 | 120 | 0.04167 | search |
| bent+cubic | 8 | 4 | 3 | 8 | 81 | 120 | 0.06667 | search |
| e1+e2+e3 | 8 | 2 | 1 | 1 | 168 | 184 | 0.00543 | exact |
| random cubic | 10 | 5 | 4 | 67 | 346 | 520 | 0.12885 | search |
| Tr(x^7) | 10 | 5 | 4 | 75 | 362 | 512 | 0.14648 | search |
| Dickson | 10 | 5 | 4 | 81 | 329 | 496 | 0.16331 | search |
| bent+cubic | 10 | 5 | 4 | 86 | 339 | 496 | 0.17339 | search |
| e1+e2+e3 | 10 | 2 | 1 | 45 | 637 | 768 | 0.05859 | exact |
| random cubic | 12 | 6 | 5 | 665 | 1065 | 2032 | 0.32726 | search |
| Tr(x^7) | 12 | 6 | 5 | 667 | 1065 | 2072 | 0.32191 | search |
| Dickson | 12 | 6 | 5 | 731 | 1137 | 2016 | 0.36260 | search |
| bent+cubic | 12 | 6 | 5 | 684 | 1058 | 2016 | 0.33929 | search |
| e1+e2+e3 | 12 | 3 | 2 | 1 | 1364 | 3104 | 0.00032 | search / symmetric |
| random cubic | 14 | 7 | 6 | 2877 | 4367 | 8144 | 0.35327 | search |
| Tr(x^7) | 14 | 7 | 6 | 2875 | 4313 | 8192 | 0.35095 | search |
| Dickson | 14 | 7 | 6 | 2917 | 4449 | 8128 | 0.35888 | search |
| bent+cubic | 14 | 7 | 6 | 2965 | 4322 | 8128 | 0.36479 | search |
| e1+e2+e3 | 14 | 3 | 2 | 91 | 5369 | 12288 | 0.00741 | symmetric exact slice |

The `e1+e2+e3` witnesses at `N = 8` and `N = 12` have `L_Z = 1`. Because `K = o-1`, the true minimum is exactly `1`. The `N = 12` fraction `0.00032` is also below `0.001`. Either clause of the kill gate fires.

Dickson at `N = 8`, `K = 3` reached `5` leaks, one above the `<= 4` kill line. That cubic figure is not a certified minimum.

## Exact `K = 1` leak counts

| family | N=8 | N=10 | N=12 | N=14 |
|---|---:|---:|---:|---:|
| random cubic | 47 | 239 | 991 | 4047 |
| Tr(x^7) | 55 | 231 | 967 | 4015 |
| Dickson | 63 | 255 | 1023 | 4095 |
| bent+cubic | 63 | 255 | 1023 | 4095 |
| e1+e2+e3 | 1 | 45 | 331 | 1092 |

## Full searched leak table

| family | N | K=1 | K=2 | K=3 | K=4 | K=5 | K=6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 47 | 27 | 10 |  |  |  |
| Tr(x^7) | 8 | 55 | 40 | 18 |  |  |  |
| Dickson | 8 | 63 | 48 | 5 |  |  |  |
| bent+cubic | 8 | 63 | 31 | 8 |  |  |  |
| e1+e2+e3 | 8 | 1 |  |  |  |  |  |
| random cubic | 10 | 239 | 165 | 175 | 67 |  |  |
| Tr(x^7) | 10 | 231 | 165 | 159 | 75 |  |  |
| Dickson | 10 | 255 | 210 | 188 | 81 |  |  |
| bent+cubic | 10 | 255 | 201 | 180 | 86 |  |  |
| e1+e2+e3 | 10 | 45 |  |  |  |  |  |
| random cubic | 12 | 991 | 697 | 1041 | 1138 | 665 |  |
| Tr(x^7) | 12 | 967 | 679 | 951 | 1079 | 667 |  |
| Dickson | 12 | 1023 | 645 | 1070 | 1126 | 731 |  |
| bent+cubic | 12 | 1023 | 543 | 1072 | 1131 | 684 |  |
| e1+e2+e3 | 12 | 331 | 1 |  |  |  |  |
| random cubic | 14 | 4047 | 2730 | 4599 | 4566 | 3088 | 2877 |
| Tr(x^7) | 14 | 4015 | 2761 | 4667 | 4282 | 2454 | 2875 |
| Dickson | 14 | 4095 | 2457 | 4843 | 4414 | 4081 | 2917 |
| bent+cubic | 14 | 4095 | 2574 | 4172 | 4513 | 3749 | 2965 |
| e1+e2+e3 | 14 | 1092 | 91 |  |  |  |  |

On the balanced cubics the searched `K = o-1` leak fraction stays between `0.32` and `0.36` at `N = 12, 14`. That is a finite search observation, not a lower bound, and it does not survive the `e1+e2+e3` collapse to one leak.

## Shell-reweighted rho on `e1+e2+e3`

Unweighted separator `rho` stays near `0.50` because `|E[(-1)^q]| ≈ 1/2`. After shell reweighting the same separators have `rho_w ≈ 1`. The `K = o-1` champions follow them.

| N | o | sep rho | sep rho_w | K=o-1 sym rho | K=o-1 sym rho_w | K=o-1 unres rho_w | K=o-1 leaks |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 3 | 0.48368 | 0.99783 | 0.48145 | 0.99087 | 0.99087 | 1 |
| 16 | 4 | 0.50384 | 0.99981 | 0.50382 | 0.99975 | 0.99975 | 1 |
| 20 | 5 | 0.49901 | 0.99997 | 0.49901 | 0.99997 | 0.99997 | 1 |
| 23 | 5 | 0.50024 | 1.00000 | 0.49927 | 0.99709 | 0.99709 | 1771 |

Symmetric `rho_w` is exact. The unrestricted search did not beat the symmetric champion at `K = o-1`. At `N = 23`, `K = 4`, the unweighted symmetric maximum is `0.51010`, matching the Wave 9B non-separator that already exceeded the separator value `0.50024`. Reweighting lifts both numbers to about `1` and erases the gap.

Lower degrees do stay lower at some arities: `N = 23`, `K = 2` has symmetric `rho_w = 0.47465`. The gate asked for a clean `K = o-1` versus `K = o` gap, and that gap is absent.

## Kill / advance gate

1. **KILL** the density/counting-leak route. `L_min(e1+e2+e3, o-1) = 1` at `N = 8` and at `N = 12`, and the `N = 12` leak fraction is `0.00032 < 0.001`.
2. **DO NOT ADVANCE** shell-reweighted `rho_w`. Separators reach `rho_w ≈ 1`, and the exact `K = o-1` symmetric champions reach `0.99087`, `0.99975`, `0.99997`, `0.99709` at `N = 12, 16, 20, 23`, all above `0.85`.
3. Balanced-cubic searched leaks at `K = o-1` remain large on `N = 10, 12, 14`. That does not rescue a global counting argument.

## What this does not prove

* Except at `K = 1`, and except for the symmetric slice of `e1+e2+e3`, the leak counts are upper bounds.
* A large searched leak count on one cubic family is not a proof that `L_min` stays large.
* No `omega(log N)` origin-degree bound is claimed.

## Replay

```sh
python3 -B experiments/wave11d_min_leak_and_coset_rho/run_leak.py
python3 -B experiments/wave11d_min_leak_and_coset_rho/run_shell.py
python3 -B experiments/wave11d_min_leak_and_coset_rho/verify.py
```

The locked tables are `artifacts/separators.json`, `artifacts/exact_k1.json`, `artifacts/leak.json`, and `artifacts/shell.json`.
