# Wave 5C: algebraic dissection of the N=14 core and elliptic r=4 square-form gap

Verdict: **ALGEBRAIC MECHANISM FOUND**. The two finite separations have explicit identities. Neither identity is an asymptotic lower bound.

## `e1+e2+e3` at N=14

`Z = {x : |x| ≡ 0 (mod 4)}`. The degree-≤4 separator space is exactly

```
P_t(x) = s(|x|) + g(|x|) t(x),    t(x) = Σ t_i x_i,
s(w) = 1 + C(w,2) + 2 C(w,3)  (mod 3),
g(w) = 2w + C(w-1,3)          (mod 3).
```

`s` is the unique degree-3 separator. Each `K_i(x) = x_i g(|x|)` has degree 4 and vanishes on `Z`. These 14 functions are independent, and `dim A_4 = 14`, so they span the kernel.

A `{0,1}`-separator exists iff some `t ∈ F_3^14` makes `P_t` avoid the value 2. The layers with `g(w)=0` already lie in `{0,1}`. On the other layers the forbidden value of `t(x)` is forced:

| w | 1 | 2 | 5 | 6 | 7 | 9 | 10 | 11 | 14 |
|---|---|---|---|---|---|---|----|----|----|
| forbidden `t(x)` | 2 | 0 | 2 | 0 | 0 | 2 | 2 | 0 | 2 |

Weight 1 forces every `t_i ∈ {0,1}`. Weight 2 then forbids two zero coefficients. The remaining assignments are killed by weight 6: the all-ones form has `t=0` on every 6-set, and a single zero coordinate `z` has `t=0` on every 6-set missing `z`. Exhaustive enumeration of all `3^14` forms finds no survivor.

The published 32-point core is irredundant but not minimum. Its weights are `2,5,6^10,7^10,9^7,10^2,11`. It is not a union of `S_14`-orbits: coordinate occupancies range from 14 to 22. An irredundant core of size 19 exists, with weights `1^9,2,5^5,6^3,7`.

The same closed form, with the same `g`, describes N=15 (`dim A_4=15`) and N=16 (`dim A_4=15`, with the extra relation `Σ t_i = 0` because `g(16)≠0` and the full vector lies in `Z`). In both cases every admissible form hits value 2. At N=17 and N=18 the space collapses to the single symmetric separator

```
s(w) = 1 + 2 C(w,1) + 2 C(w,2) + 2 C(w,3) + C(w,4)  (mod 3),
```

which takes the value 2. At N=20 that formula fails on weight 20, so the collapse is a finite-range statement. At N=12 and N=13, `dim A_4` is 77 and 78, the closed form is not the whole space, and degree-2 partners exist.

`e1+e2+e3+e4` does not inherit this linear-correction form. For N=9..12 its degree-≤4 separator is unique and already takes the value 2.

## Elliptic Dickson r=4

`N=8`, `|Z|=120`, `o = d_3^{01} = 4`, `d_3^{sq} = 3`. A degree-4 `{0,1}` separator exists, so the square-form gap is not a `{0,1}` gap. No degree-2 `b` is nonzero on `Z\{0}`.

Twelve points of `Z` lie in every UNSAT core of the full zero set: the six weight-1 zeros on coordinates `0..5`, and the six weight-3 zeros consisting of one hyperbolic pair plus one elliptic bit. The zeros of weight ≤6 are degree-2 SAT. Adding the antipode `255`, or either weight-7 zero `127` or `191`, makes the system UNSAT. Releasing all three of `{127,191,255}` is SAT, and the escaping witness vanishes on `Z` exactly at those three points.

An irredundant UNSAT core of size 93 was extracted: weights `1^6, 2^10, 3^14, 4^24, 5^34, 6^4, 8`. Deleting any one core point admits a stored degree-2 witness. The same degree-2 search is UNSAT for elliptic r=5 and r=6, so the square-form obstruction persists, but the r=4 antipode is not a zero for odd r and the three-point switch does not copy verbatim.

## BBR gates

- N=12 and N=13: stored degree-2 partners, nonzero on `Z\{0}`.
- N=8: `b(x) = |x| mod 3`.
- N=23: `b = 2 e_2 + e_3` is nonzero at weights 4,8,12,16,20.

## Replay

```sh
python3 -B experiments/wave5c_obstruction_core/verify.py
```

Expected tail:

```
VERIFIED 5/5
TAMPER_REJECTED
BBR_SANITY_OK
```
