# Wave 23B: ternary period lift for mod-6 weak-OR

## Result

There is an infinite symmetric family that strictly improves the Barrington–Beigel–Rudich degree on every checked arity and on an infinite set of arities.

For integers `a ≥ 1` and `b ≥ 1`, put

- `N = 2^a · 3^b − 1`,
- binary degree `d2 = 2^a − 1`,
- ternary degree `d3 = 2 · 3^{b−1} − 1`.

The BBR construction uses the same `N` and the same binary degree, but ternary degree `3^b − 1`. The new ternary degree is smaller for every `b ≥ 2`:

| b | period `3^b` | BBR `d3` | new `d3` |
|---|---|---|---|
| 1 | 3 | 2 | 1 |
| 2 | 9 | 8 | 5 |
| 3 | 27 | 26 | 17 |
| 4 | 81 | 80 | 53 |
| 5 | 243 | 242 | 161 |

The weak-OR degree is `d = max(d2, d3)`.

Balanced samples:

| N | new d | new `d/√N` | BBR envelope d |
|---|---|---|---|
| 71 | 7 | 0.831 | 8 |
| 431 | 17 | 0.819 | 26 |
| 5183 | 63 | 0.875 | 80 |
| 31103 | 161 | 0.913 | 242 |

Along parameters with `2^a` comparable to `2·3^{b−1}`, one has `N ≈ (3/2) d^2`, so `d ≈ 0.816 √N`. The BBR balanced scale is `d ≈ √N`.

The envelope that, for each `N`, takes the least degree among these pairs with capacity at least `N` was compared with the BBR envelope for every `N ≤ 10^6`:

- never larger than BBR,
- strictly smaller on 589911 values in `50..10^6`,
- largest `d/√N` for `N ≥ 50`: `1.9445` at `N=62208` (`d=485`), against BBR `2.3767` at `N=10368` (`d=242`).

This does **not** improve the exponent. The period barrier still forces symmetric covering length `O(d^2)`, so `d = Θ(√N)`. No super-quadratic family was found.

## Construction

The binary polynomial is the BBR polynomial

`Q_a = Σ_{k=1}^{2^a−1} e_k` over `F_2`.

It vanishes on a weight `w` if and only if `2^a` divides `w`.

The ternary polynomial `P_b` over `F_3` has explicit coefficients:

- `coeff(e_1) = 1`,
- for each `p = 3^m` with `1 ≤ m < b`, `coeff(e_p) = 1` and `coeff(e_{p+j}) = 2` for odd `j` and `1` for even `j`, `1 ≤ j < p`.

It vanishes if and only if `3^b` divides `w`.

The mod-6 polynomial is the CRT combination

`F(x) = 3 Q_a(|x|) + 4 P_b(|x|) (mod 6)`.

Then `F(x) ≡ 0 (mod 6)` if and only if both components vanish, hence if and only if `2^a 3^b` divides `|x|`. On `N = 2^a 3^b − 1` variables this is a weak-OR representation of degree `max(2^a−1, 2·3^{b−1}−1)`.

## Lift

The ternary polynomials satisfy the functional equation

`P_{b+1}(w) ≡ P_b(w) + (1 − P_b(w)^2) · C(w, 3^b) (mod 3)`.

Proof sketch, by Lucas’ theorem.

Write `p = 3^b` and `Q(w) = P_{b+1}(w) − P_b(w)`. The new coefficients are `c_p = 1` and `c_{p+j} = (−1)^j` in `F_3` for `1 ≤ j < p`.

- If `p` divides `w`, then `C(w, p+j) ≡ 0 (mod 3)` for `1 ≤ j < p`, so `Q(w) ≡ C(w, p) (mod 3)`.
- If `w = w0 + p t` with `1 ≤ w0 < p`, Lucas gives `C(w, p+j) ≡ (t mod 3) C(w0, j) (mod 3)`. The inner sum is `Σ_{j=0}^{w0} (−1)^j C(w0, j) = 0` for `w0 ≥ 1`. So `Q(w) ≡ 0`.

The zero-set claim follows by induction from `P_1(w) = w mod 3`. The same identity is the tripling lift: the period multiplies by 3 and the degree grows from `2·3^{b−1}−1` to `2·3^b−1`.

Binary period doubling is the classical BBR step and does not lower `d2` below `2^a−1` for `a ≤ 4`.

## What the λ-lift claim does not do

Exact symmetric census:

| seed | degrees | W | `λ = W/(d2 d3)` |
|---|---|---|---|
| `(e1+e2+e3, 2 e2+e3)` | `(3,3)` | 27 | 3 |
| `(e1+e4, e1)` | `(4,2)` | 14 | 1.75 |

Lucas doubling and tripling of those seeds do not preserve `λ`. Exhaustive covering after doubling `(3,3)` to degrees `(6,3)` reaches only `W=46`, not `54`. The constant `λ = 1.75` is a finite seed, not an invariant of an infinite lift.

Census records used for comparison, with `D = max(d2,d3)`:

| D | W | `d/√W` |
|---|---|---|
| 6 | 62 | 0.762 |
| 7 | 71 | 0.831 |
| 8 | 80 | 0.894 |
| 9 | 151 | 0.732 |
| 10 | 184 | 0.737 |
| 11 | 227 | 0.730 |
| 12 | 270 | 0.730 |

## Verification

```
gcc -O2 -o /tmp/wave23b_verify experiments/wave23b/verify.c
/tmp/wave23b_verify
```

The verifier checks ternary zero sets for `b ≤ 5`, binary zero sets for `a ≤ 8`, every weight of the CRT family for `a ≤ 6` and `b ≤ 4`, the full cube at `N=11`, the two seeds above, and the lift identity. Each check has a coefficient tamper that must be rejected.

## Lean

Lean 4 / `lake` is not installed in this environment, so `Mod6WeakOR/BBRBreaker/` was not built. The infinite family above is the candidate theorem; it is checked by `verify.c`, not by a Lean kernel proof.
