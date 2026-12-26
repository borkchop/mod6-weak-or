# Wave 9B — mixed-modulus spectrum, centered correlation, Gowers test

**VERDICT: KILL the polar-rank gap as a mixed-modulus separator test. ADVANCE only the finite observation that hill-climbed `rho(q,P)` at `K = o-1` stays far below the separator value on every balanced family scanned.**

The mixed-modulus identity holds on every verified separator: `ident_max = 0` on all `21/21` rows at `N = 12, 14, 16`, and on the locked `e1+e2+e3` separators at `N = 20, 23, 27`. A separator does **not** force `rho ≈ 1` in general. It forces `rho ≈ 1` only when `|E[(-1)^q]|` is small. High derivative polar rank is not what produces that value: Dickson (`polar max = 0`) and bent+cubic (`polar max = 2`) have separator `rho` between `0.980` and `1.014`, the same range as the random and trace cubics.

At `K = o-1`, adversarial hill-climbing never reached the separator threshold. On the balanced families the champion `rho` fell from about `0.10–0.23` at `N = 12` to about `0.044–0.049` at `N = 16` for random cubics, traces, Dickson, and bent+cubic. That gap is real on these sizes, and it is **not** governed by polar rank: at `N = 16`, `K = 7`, Dickson champion `rho = 0.0439` matches random-cubic `0.0448`.

No Lean file was added. No pull request was merged.

## Definitions

`P` is a degree-`<= K` polynomial over `F_3` with `P(0) = 1`. Then `phi_P(x) = P(x)^2 mod 3`, `mu_P = E[phi_P]`, and `tilde phi_P = phi_P - mu_P`.

```
rho(q, P) = |E[ (-1)^{q(x)} tilde phi_P(x) ]| / mu_P
```

Walsh transforms are exact and normalized by `2^{-N}`. The separator identity is

```
hat phi_P(alpha) + hat( (-1)^q phi_P )(alpha) = 2^{1-N}
```

for every `alpha`. `ident_max` is the maximum unnormalized residual `|sum phi + sum (-1)^q phi - 2|`.

`polar_min/med/max` is the derivative polar rank. For `N <= 14` every nonzero direction was used. For `N = 16` the reported ranks are from `256` directions. Bias is `|E[(-1)^q]|`.

Gowers norms: `U^2` is exact from the Walsh `4`-norm. At `N = 12`, `U^3` and `U^4` are exact. At `N = 14`, the locked refresh has exact `U^3` and pair-Monte-Carlo `U^4` with `100000` pair samples. The first `N = 16` `U^4` pass used a high-variance estimator and returned `0` on several rows; those `N = 16` `U^4` numbers are not used in the verdict. Centered norms are written `U^{d+1}c`.

Hill-climbing maximizes `rho` by random restarts and coordinate ascent over degree-`<= K` polynomials with `P(0) = 1`. The champion value is a lower bound on `max rho`, not a certified maximum.

## Identity and separator correlation

Every stored separator has `P(0) = 1`, vanishes on `Z'(q)`, and satisfies the identity with residual `0`.

| family | N | o | polar max | bias | mu | SZ `2^{-o}` | rho | max_alpha corr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 12 | 6 | 10 | 0.00781 | 0.2556 | 0.0156 | 1.0059 | 0.2551 |
| Tr(x^7) | 12 | 6 | 10 | 0.01172 | 0.2664 | 0.0156 | 0.9864 | 0.2659 |
| Tr(x^3+x^7) | 12 | 6 | 10 | 0.01953 | 0.2563 | 0.0156 | 1.0176 | 0.2559 |
| Dickson | 12 | 6 | 0 | 0.01563 | 0.2568 | 0.0156 | 1.0137 | 0.2563 |
| bent+cubic | 12 | 6 | 2 | 0.01563 | 0.2478 | 0.0156 | 1.0137 | 0.2473 |
| e1+e2+e3 | 12 | 3 | 10 | 0.5156 | 0.7043 | 0.1250 | 0.4837 | 0.7039 |
| e2 | 12 | 6 | 0 | 0.01563 | 0.1155 | 0.0156 | 0.9801 | 0.1150 |
| random cubic | 14 | 7 | 12 | 0.00586 | 0.2686 | 0.00781 | 1.0054 | 0.2684 |
| Tr(x^7) | 14 | 7 | 12 | 0 | 0.2610 | 0.00781 | 0.9995 | 0.2609 |
| Tr(x^3+x^7) | 14 | 7 | 12 | 0 | 0.2628 | 0.00781 | 0.9995 | 0.2626 |
| Dickson | 14 | 7 | 0 | 0.00781 | 0.2589 | 0.00781 | 1.0073 | 0.2587 |
| bent+cubic | 14 | 7 | 2 | 0.00781 | 0.2626 | 0.00781 | 1.0074 | 0.2625 |
| e1+e2+e3 | 14 | 3 | 12 | 0.5000 | 0.7270 | 0.1250 | 0.4998 | 0.7269 |
| e2 | 14 | 8 | 0 | 0.00781 | 0.0289 | 0.00391 | 0.9880 | 0.0287 |
| random cubic | 16 | 8 | 14 | 0.00879 | 0.2709 | 0.00391 | 1.0087 | 0.2708 |
| Tr(x^7) | 16 | 8 | 14 | 0 | 0.2671 | 0.00391 | 0.9999 | 0.2670 |
| Tr(x^3+x^7) | 16 | 8 | 14 | 0.01563 | 0.2675 | 0.00391 | 0.9843 | 0.2675 |
| Dickson | 16 | 8 | 0 | 0.00391 | 0.2406 | 0.00391 | 1.0038 | 0.2406 |
| bent+cubic | 16 | 8 | 2 | 0.00391 | 0.2660 | 0.00391 | 1.0038 | 0.2659 |
| e1+e2+e3 | 16 | 4 | 14 | 0.4961 | 0.4794 | 0.0625 | 0.5038 | 0.4794 |
| e2 | 16 | 10 | 0 | 0.00391 | 0.0209 | 0.00098 | 1.0025 | 0.0209 |

`mu_P` on the cubic separators stays near `0.25–0.27`, far above Schwartz–Zippel `2^{-o}`. The non-vanishing set of a separator is essentially `{q = 1} union {0}`, so `mu` tracks the one-density of `q`, not `2^{-K}`.

On every separator, `max_alpha |hat( (-1)^q phi_P )(alpha)|` equals `corr_raw` up to the displayed digits and sits next to `mu_P`. It does not decay like `2^{-c K}`. From `N = 12` to `N = 16`, random-cubic separator max-correlation is `0.255`, `0.268`, `0.271`.

Low-weight Fourier mass of `hat phi_P` is not concentrated on `|alpha| <= 2`. For the random cubic at `N = 16`, the mass fractions at weights `<= 0, 1, 2, K` are `0.271, 0.301, 0.314, 0.723`.

## Centered Gowers norms of separator indicators

Exact at `N = 12`:

| family | d+1 | `||tilde phi||_{U^{d+1}}` |
|---|---:|---:|
| random cubic | 4 | 0.3087 |
| Tr(x^7) | 4 | 0.3130 |
| Tr(x^3+x^7) | 4 | 0.3092 |
| Dickson | 3 | 0.2644 |
| bent+cubic | 4 | 0.3057 |
| e1+e2+e3 | 4 | 0.3992 |
| e2 | 3 | 0.2301 |

`N = 14` refresh, exact `U^3` and pair-MC `U^4`:

| family | `U^{d+1}c` | stderr | exact |
|---|---:|---:|---|
| random cubic | 0.2971 | 0.0055 | no |
| Tr(x^7) | 0.2933 | 0.0063 | no |
| Tr(x^3+x^7) | 0.2939 | 0.0061 | no |
| Dickson | 0.2627 | 0 | yes, `U^3` |
| bent+cubic | 0.2946 | 0.0059 | no |
| e1+e2+e3 | 0.4043 | 0.0010 | no |
| e2 | 0.1205 | 0 | yes, `U^3` |

Centered `U^4` of the cubic separators stays near `0.30` for both high polar rank and bent+cubic. It does not separate those families.

## Kill-gate: `K = o-1` versus the separator threshold

Champion `rho` after random sampling and hill-climbing. None of these champions is a separator.

| family | N=12 `K=o-1` | N=14 `K=o-1` | N=16 `K=o-1` | separator rho at N=16 |
|---|---:|---:|---:|---:|
| random cubic | 0.1114 | 0.0771 | 0.0448 | 1.0087 |
| Tr(x^7) | 0.1037 | 0.0698 | 0.0456 | 0.9999 |
| Tr(x^3+x^7) | 0.1196 | 0.0694 | 0.0468 | 0.9843 |
| Dickson | 0.2269 | 0.0745 | 0.0439 | 1.0038 |
| bent+cubic | 0.1759 | 0.1370 | 0.0493 | 1.0038 |
| e2 | 0.1897 | 0.0904 | 0.1264 | 1.0025 |
| e1+e2+e3 | 0.0495 | 0.0238 | 0.0394 | 0.5038 |

At `K = 1, 2, 3` the same search stays lower still on the high-polar-rank cubics. Random-cubic champions:

| N | K=1 | K=2 | K=3 | K=o-1 |
|---:|---:|---:|---:|---:|
| 12 | 0.0314 | 0.0548 | 0.0850 | 0.1114 |
| 14 | 0.0200 | 0.0324 | 0.0445 | 0.0771 |
| 16 | 0.0111 | 0.0163 | 0.0222 | 0.0448 |

The separator threshold `1 - |E[(-1)^q]|` is about `0.99` on these cubics. The climbed maximum at `K = o-1` is `0.045` at `N = 16`. That is a gap of about `0.95`, and the climbed value is falling with `N` on this range.

The same gap appears for Dickson. Polar rank therefore does not control `max_{deg P <= o-1} rho(q, P)` on the scanned rows.

`e1+e2+e3` is the biased control. Its separator `rho` is about `0.50`, not `1`. Unrestricted hill-climbing at `N = 20`, `K = 4 = o-1` reached only `rho = 0.0314`. Symmetric weight polynomials are a different adversary: at `N = 23`, a degree-`4` symmetric polynomial reached `rho = 0.5101` without separating. For this family, `rho` near the separator value is already available below degree `o` inside the symmetric algebra.

## Large `e1+e2+e3` rows

| N | o | mu | rho | max_alpha corr | ident | status |
|---:|---:|---:|---:|---:|---:|---|
| 20 | 5 | 0.2121 | 0.4990 | 0.2121 | 0 | exact Walsh, unrestricted hill through `K=4` |
| 23 | 5 | 0.1719 | 0.5002 | 0.1719 | 0 | exact Walsh, symmetric search through `K=4` |
| 27 | 6 | 0.2994 | 0.4999 | 0.2994 | 0 | separator locked; only `K=1` symmetric rho `0.1805` locked |
| 28 | 7 |  |  |  |  | not locked; stopped at the wall-clock cap |

## Muse kill-gate

1. **`max_alpha |hat( (-1)^q phi_P )|` decay.** On verified separators the maximum stays at the scale of `mu_P`, which is `Theta(1)` for the cubic families. **KILL** the claim that this maximum decays like `2^{-c K}` on separators. At `K = o-1`, champion max-correlation on the `N = 16` cubics is `0.027–0.041`, smaller than the separator value but still far above `2^{-c K}` for the scanned `K`.
2. **Centered Gowers and `max rho` versus polar rank.** Separator `rho ≈ 1` occurs for polar rank `0` and for polar rank `N-2` alike, whenever the bias is small. Centered `U^4` of those separators is about `0.30` in both regimes. **KILL** a clean polar-rank separation of separator `rho` or of separator `||tilde phi||_{U^{d+1}}`.
3. **Gap below the separator threshold.** **ADVANCE, finite range only:** on every balanced family at `N = 12, 14, 16`, the climbed `max rho` at `K = o-1` stays below `0.23`, while the separator value is about `1`. This is a measured gap for the hill-climb adversary, not a proof that the true maximum stays bounded away from `1`.

## What this does not prove

* Hill-climbing is incomplete. At `K = o` the same search often missed the separator, so a low champion `rho` at `K = o-1` is evidence about this adversary, not a matching upper bound.
* `N = 16` centered `U^4` from the first Monte Carlo pass is not reliable and is excluded.
* `N = 28` and the remaining `N = 27` degrees were not locked.
* No `omega(log N)` origin-degree bound is claimed.

## Replay

```sh
python3 -B experiments/wave9b_mixed_modulus_spectrum/run_sep.py
python3 -B experiments/wave9b_mixed_modulus_spectrum/run_spectrum.py
python3 -B experiments/wave9b_mixed_modulus_spectrum/run_hill.py 12 14
python3 -B experiments/wave9b_mixed_modulus_spectrum/run_hill.py 16
python3 -B experiments/wave9b_mixed_modulus_spectrum/verify.py
```

The locked tables are `artifacts/separators.json`, `artifacts/spectrum.json`, `artifacts/hill.json`, `artifacts/hill_n16.json`, `artifacts/gowers_sep_n14.json`, and `artifacts/large.json`.
