# Wave 5E — Union of 1-step slices

**SPARSE SCALING WIN**

The Wave 5B `+5` gap is produced by unions of one-step slices, and the same
constructive rule scales past the BBR gate. On the Wave 5B cubics the minimum
number of coordinate slices is `m = 3` to certify `o = 7` at `N = 14` and
`o = 6` on the `GL`-twisted cubic at `N = 12`. Any three coordinate slices
already work at `N = 14`. The extracted duals have support about `4300` at
`N = 14` and about `4200` on 16-variable restrictions of random and
`GL`-twisted cubics at `N = 24, 28, 32`. Those duals certify `o ≥ 7 > 2d = 6`.
The winning measures do **not** decompose as `{x, x ⊕ a_i}` pair cancellations:
translation invariance of `S_a` holds only when `q(a) = 0`, and the stored
supports are closed under the winning directions on only about 20–50% of
points, with mixed pair signs.

No Lean file was added. No pull request.

## Minimal unions

Search directions: all weight-1 vectors `e_i`, plus the all-ones vector.
`S_a = {x : q(x) = 0, D_a q(x) = 0}` with the affine derivative
`D_a q(x) = q(x ⊕ a) ⊕ q(x) ⊕ q(a)`.

| instance | target | min `m` | min `|U|` | `|supp(μ)|` | winning directions |
|---|---:|---:|---:|---:|---|
| `GL` cubic `N = 12` | `o = 6` | 3 | 1700 | 1047 | `e_0, e_2, e_8` (`q = 1,0,0`) |
| low-cube cubic `N = 12` | `o = 6` | 2 | 1528 | 1027 | `e_5, e_7` (both `q = 0`) |
| random cubic `N = 12` | `o = 6` | 2 | 1508 | 1002 | `e_1, e_2` (both `q = 0`) |
| low-cube cubic `N = 14` | `o = 7` | 3 | 6928 | 4287 | `e_4, e_6, e_13` (all `q = 0`) |
| random cubic `N = 14` | `o = 7` | 3 | 7112 | 4296 | `e_7, e_10, e_12` (`q = 0,1,1`) |

At `N = 14`, every pair of candidate slices stalls at `o = 6`, and all `455`
triples reach `o = 7`. Weight-1 directions are enough. The winning set is not
forced to satisfy `q(a_i) = 0`, and three distinct coordinates are linearly
independent. Single slices stay at `o = 6` at `N = 14` and `o = 5` at `N = 12`.
The non-coordinate zero-flat dimension of the `N = 14` low-cube cubic is `5`,
above the coordinate cube dimension `2`, but still below `7`.

## Pairing test

The identity `D_a q(x) = q(x ⊕ a) ⊕ q(x)` is the plain derivative. Wave 5B
slices use the affine derivative, so

* `q(a) = 0` ⇒ `S_a = Z(q) ∩ (Z(q) ⊕ a)` and `x ∈ S_a ⇔ x ⊕ a ∈ S_a`;
* `q(a) = 1` ⇒ `S_a = {q(x) = 0, q(x ⊕ a) = 1}`, which is **not** translation
  invariant and does **not** contain the pair `{x, x ⊕ a}`.

On the low-cube `N = 14` dual of support `4287`, closure under the three
winning directions is `1710`, `1632`, and `1554` points. Pair signs are mixed.
About `1803` support points lie in only one of the three slices. The dual is a
measure on the union, not a sum of paired differences along `{a_1, a_2, a_3}`.
The extra degree appears only after the third slice is added.

## Scaling

The constructive rule is: take `U = S_{e_0} ∪ S_{e_1} ∪ S_{e_2}` and certify
`o(U) ≥ 7` by a dual orthogonal to every monomial of degree `≤ 6`. For
`N > 16` the same rule is applied to the restriction of `q` to the first 16
coordinates; a dual on that restriction embeds into `Z(q)`.

| family | N | method | certified `o` | `|supp(μ)|` |
|---|---:|---|---:|---:|
| random cubic | 14 | 3-slice union | 7 | 4296 |
| random cubic | 16 | 3-slice union | 7 (exact `o = 8`) | 4114 |
| random cubic | 18, 20 | 3-slice union, no deg-6 separator | ≥ 7 | — |
| `GL` cubic | 16, 18, 20 | 3-slice union | ≥ 7 | — |
| low-cube cubic | 14, 16 | 3-slice union | ≥ 7 | 4287 at `N = 14` |
| random cubic | 24, 28, 32 | restrict to 16, 3-slice dual | ≥ 7 | 4203, 4198, 4211 |
| `GL` cubic | 24, 28, 32 | restrict to 16, 3-slice dual | ≥ 7 | 4259, 4231, 4152 |
| random quartic | 16 | full zero set | 8 (`= 2d`) | 10942 for `o ≥ 8` |
| `e_2` | 10 | BBR gate | 4 | 146 |
| `e_1+e_2+e_3` | 16, 18 | 3-slice union = full zero set | 4 | 502 |
| `e_1+e_2+e_3` | 20 | full zero set | 5 | — |
| `e_1+e_2+e_3` | 23 | symmetric separator | `o ≤ 5` | — |
| `e_1+e_2+e_3` | 28 | symmetric separator | `o ≤ 7` | — |

Degree-4 slice unions at `N = 16` reach `o = 8` and do not beat `2d = 8`.
A degree-8 separator search at `N = 18, 20` exceeded the 180-second cap.

`e_1+e_2+e_3` stays small because its 3-slice union is the entire zero set, so
the rule cannot inflate the origin degree. The verified symmetric separators
have degrees `4, 4, 5, 5, 6, 7, 8` at `N = 16, 18, 20, 23, 27, 28, 32`. The
BBR member at `N = 23` therefore stays at `o ≤ 5 ≤ 6`. At `N = 28`, above
`N_sym(3) = 27`, the same symmetric search only gives `o ≤ 7`.

## Candidate theorem

**Constructive slice-union certificate.** Let `q` be a binary cubic with
`q(0) = 0`. If three coordinate one-step slices have union `U` admitting an
`F_3` dual orthogonal to all monomials of degree `≤ 6` and nonzero at the
origin, then `o(Z(q)) ≥ 7`. The same statement after restriction to 16
coordinates certifies `o ≥ 7` for the random and `GL`-twisted cubics tested
at `N = 24, 28, 32`, with dual support below `4300`.

This does **not** yet beat the Tardos–Barrington `Ω(log N)` barrier. A barrier
break needs a uniform lower bound `o(Z(q)) = ω(log N)` for every cubic, or at
least for every cubic that still has a degree-3 partner above the BBR gate.
The present rule fires on random, `GL`-twisted, and low-cube cubics, and it
correctly stays at the true small origin degree of `e_1+e_2+e_3`. The missing
step is a proof that every cubic with `o ≤ 6` is forced into a symmetric or
otherwise rigid list once `N` is large, together with a matching lower bound
on that list. Degree 4 still needs a certificate of `o ≥ 9` at `N = 16, 20`.

## Independent verifier

`verify.py` rebuilds every stored dual from the support, checks
`supp(μ) ⊂ Z(q)` from the truth table or from the stored ANF, checks
`μ(0) ≠ 0`, and checks orthogonality over `F_3` to every monomial of degree
`≤ k`. Tampered origin weights are rejected. The `N = 23` symmetric witness
is re-evaluated on every weight divisible by 4.

```
VERIFIED 16/16
TAMPER_REJECTED
BBR_SANITY_OK
```

## Replay

Each script is capped at 180 seconds. The `N = 14` slice search is one
instance per run.

```sh
g++ -O3 -std=c++17 -fopenmp -o /tmp/wave5e_engine experiments/wave5e_union_slices/engine.cpp
python3 -B experiments/wave5e_union_slices/verify.py
```
