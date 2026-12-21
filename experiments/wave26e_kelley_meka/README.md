# Wave 26E: Kelley–Meka / Sanders on `Z(q)`

## Verdict

The Kelley–Meka / Sanders attack does **not** prove `omega(log N)` for unrestricted mod-6 weak-OR pairs. Sanders’ lemma does produce a huge subspace `V ⊆ 4Z(q)`, but weak-OR only forces `F` to be nonzero on `Z(q) \ {0}`. On every nonlinear pair checked here, `F` vanishes on `4Z(q) \ Z(q)`, and the composed polynomial `F(x ⊕ y)` vanishes on many pairs from `Z(q) × Z(q)`. The counting engine therefore cannot be applied to `V`. No Lean lemma is added: a universal bound strictly stronger than Tardos–Barrington `Ω(log N)` was not proved.

## Setup

A weak-OR pair on `N` Boolean variables is a pair `(q, F)` with `q` over `F_2`, `F` over `F_3`, `q(0) = F(0) = 0`, and no nonzero common zero. Write `d ≥ max(deg q, deg F)` and

```
Z(q) = { x in F_2^N : q(x) = 0 }.
```

The counting engine of the paper says: if a linear subspace `V` of dimension `k` lies in `Z(q)` and `deg F ≤ d`, then

```
2^k ≤ sum_{j ≤ 2d} binom(N, j).
```

The same inequality uses only `F`, not `q`: if `F` is nonzero on every nonzero point of a subspace `V`, the translated functions `1 - F(y ⊕ c)^2` are the delta functions of `V`.

## Density of `Z(q)`

The claim `|Z(q)| ≥ 2^{N-d}` is true, but it is Reed–Muller minimum distance rather than Warning’s divisibility theorem. If `q(0) = 0`, then `q` is not the constant `1`, so `1 + q` is a nonzero polynomial of degree at most `d`. A nonzero function in `RM(d, N)` has weight at least `2^{N-d}`, and that weight is exactly `|Z(q)|`. Warning’s theorem only says that `|Z(q)|` is even when `d < N`.

Thus `Z(q)` has density `α ≥ 2^{-d}`. The computational census confirms the bound on random degree-`d` polynomials and on every recorded pair.

## What Sanders and Kelley–Meka actually give

In characteristic 2, `2A - 2A = 4A`. Sanders’ quasi-polynomial Bogolyubov–Ruzsa lemma says that a set `A ⊆ F_2^N` of density `α` has a subspace

```
V ⊆ 4A,    codim(V) = O( log^{O(1)} (1/α) ).
```

With `α ≥ 2^{-d}` this is `codim(V) = O(d^4)`, hence `dim(V) ≥ N - O(d^4)`. Kelley–Meka’s sifting argument is the later engine behind the quasi-polynomial 3-AP and Bogolyubov–Ruzsa bounds; the input used here is the subspace conclusion, not the integer 3-AP theorem itself. Classical Bogolyubov only gives codimension `O(α^{-2}) = O(2^{2d})`, which is already larger than `N` on the Tardos–Barrington scale `d ~ log N`. The quasi-polynomial improvement is essential if one hopes to reach dimension `N - o(N)`.

The hoped-for lift was:

1. Warning/RM gives density `2^{-d}`.
2. Sanders gives `V ⊆ 4Z(q)` of dimension `N - O(d^4)`.
3. Some transfer makes `F` nonzero on `V \ {0}`.
4. Counting forces `N - O(d^4) = O(d log N)`, hence `d = Ω(N^{1/4})`.

Step 3 is false.

## The exact obstacle

`Z(q)` is contained in `4Z(q)`, because `0 ∈ Z(q)` and `x = x ⊕ 0 ⊕ 0 ⊕ 0`. The inclusion is usually proper. Weak-OR constrains `F` only on `Z(q)`: if `x ∉ Z(q)`, then `F(x)` may be zero. Points of `4Z(q) \ Z(q)` are exactly such unconstrained points.

The counting converse makes the failure quantitative. If `F` has degree at most `d` and `F(0) = 0`, then no subspace of dimension larger than the counting budget can have `F` nonzero off the origin. On the scale `d = Θ(log N)`, Sanders produces dimension `N - O(log^4 N)`, while the counting budget is `O(d log N) = O(log^2 N)`. Therefore **every** degree-`O(log N)` polynomial `F` vanishes at a nonzero point of **every** subspace of Sanders dimension. The proposed non-vanishing transfer is impossible in precisely the regime where it would beat `Ω(log N)`.

Choosing the Sanders subspace inside `Z(q)` is a different statement: it asks for a linear zero subspace of dimension `N - O(d^4)`. The counting engine would then already give `d = Ω(N / log N)`. Cohen–Tal supplies only dimension about `N^{1/(d-1)}`, and the joint-subspace problem remains open. Kelley–Meka does not place `V` inside `Z(q)`.

The intersection `Z(q) ∩ 4Z(q)` equals `Z(q)`, so the largest subspace in that intersection is the largest subspace already contained in `Z(q)`. Sumset enlargement does not create a new zero subspace.

## XOR composition over `F_3`

On bits, `x ⊕ y ≡ x + y + xy (mod 3)`, because `-2 ≡ 1 (mod 3)`. By induction, the `k`-fold XOR, read as a `{0,1}`-valued function into `F_3`, has degree `k`. Consequently

```
deg_{F_3} F(x_1 ⊕ ⋯ ⊕ x_k) ≤ k d.
```

The census checks degrees `2,3,4,5` for the XOR map, degree `4` for `F(x ⊕ y)` on the degree-2 Tardos–Barrington pair at `N = 4`, and degree `8` for the 4-fold composition at `N = 3`.

The degree bound is real, and it does not transfer non-vanishing. For `x, y ∈ Z(q)` with `x ≠ y`, the sum `x ⊕ y` need not lie in `Z(q)`. When it lies outside `Z(q)`, weak-OR permits `F(x ⊕ y) = 0`. The same holds for four-fold sums landing in `V ⊆ 4Z(q)`. Composition raises the degree from `d` to `2d` or `4d` and produces a low-degree function on a product set; it does not produce a subspace inside `Z(q)`.

A derivative or polynomial-phase restriction of `Z(q)` has the same gap. Higher-order Fourier analysis can find a structured factor on which a dense polynomial level set remains dense, but the structured piece still sits in a sumset or in a restricted copy of `Z(q)`, and `F` remains free to vanish off `Z(q)`. Random restriction is the Tardos–Barrington method, which yields `Ω(log N)`.

## Why density plus Bogolyubov is not enough

The subspace `V ⊆ 4A` exists for every dense set `A`, including a random set of density `1/4`. In the census, random sets and random polynomial zero sets of the tested sizes already have `4A` equal to the whole cube. Any argument that uses only `|Z(q)| ≥ 2^{N-d}` and `V ⊆ 4Z(q)` never sees the algebra of `F`. The algebra that is present, namely `deg F ≤ d`, forces `F` to vanish on every sufficiently large subspace.

## Computational record

Replay:

```
g++ -O3 -std=c++17 experiments/wave26e_kelley_meka/analyze.cpp -o /tmp/wave26e_analyze
/tmp/wave26e_analyze
python3 -B experiments/wave26e_kelley_meka/verify.py
```

The independent checker prints `VERIFIED` and `TAMPER_REJECTED`. Raw output is in `results.txt`.

### Control: linear zero set

The pair `(parity, weight mod 3)` on `N = 5` is weak-OR. Here `Z(q)` is the even-weight hyperplane, a linear subspace, so `4Z(q) = Z(q)`. `F` is nonzero on `Z(q) \ {0}`, and `F(x ⊕ y)` never vanishes for distinct `x, y ∈ Z(q)`. Bogolyubov recovers the already-known linear case. The counting cap at `N = 5`, `d_F = 2` is dimension `4`, matching the even hyperplane.

### Nonlinear weak-OR pairs

On every nonlinear weak-OR pair in the census, `4Z(q)` properly contains `Z(q)`, `F` vanishes on `4Z(q) \ Z(q)`, and `F(x ⊕ y)` vanishes on some pairs from `Z(q)`.

| pair | `N` | `deg q` | `deg F` | `|Z(q)|` | `|4Z(q)|` | max subspace in `Z(q)` | max subspace in `4Z(q)` | `F`-zeros on `4Z(q) \ Z(q)` | pairs in `Z(q)^2` with `F(x⊕y)=0` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| TB quadratic | 5 | 2 | 2 | 16 | 32 | 2 | 5 | 9 | 72 |
| TB quadratic | 8 | 2 | 2 | 136 | 256 | 4 | 8 | 108 | 7776 |
| TB quadratic | 10 | 2 | 2 | 496 | 1024 | 4 | 10 | 270 | 64800 |
| weight `0 mod 4` / `0 mod 3` | 8 | 3 | 2 | 72 | 128 | 4 | 7 | 28 | 1120 |
| weight `0 mod 4` / `0 mod 3` | 10 | 3 | 2 | 256 | 512 | 4 | 9 | 210 | 26880 |
| BBR `2^3 · 3` | 12 | 7 | 2 | 496 | 2048 | — | 12 | 925 | 110880 |
| BBR `2^3 · 3` | 16 | 7 | 2 | 12872 | 32768 | — | 15 | 9828 | 50450400 |

The Tardos–Barrington quadratic is `sum_i x_i + 5 sum_i x_i x_{N-1-i}` over `Z/6`. At `N = 10` one has `2Z(q) = 4Z(q) = F_2^{10}`, so the Sanders subspace may be the whole cube. `F` vanishes at `271` points, including `270` points outside `Z(q)`. The even-weight hyperplane has dimension `9` and `131` zeros of `F`. The counting budget for degree `2` is `sum_{j≤4} binom(10,j) = 386 < 512`, so no degree-2 ternary polynomial can stay nonzero off the origin on a 9-dimensional subspace.

Classical Bogolyubov, with spectrum threshold `α^2 |G|`, recovers the full cube on the dense Tardos–Barrington pairs and the even hyperplane on the weight-mod-4 pairs. On the BBR pair at `N = 12` the same classical threshold collapses to `{0}`, while `4Z(q)` is still the full cube and `F` still vanishes at `925` points of `4Z(q) \ Z(q)`. The obstruction is the vanishing of `F` off `Z(q)`, independent of which Bogolyubov bound locates `V`.

### Arithmetic of a successful lift

The optimistic envelope `codim(V) ≤ 8 d^4` is already smaller than `N/2` at `N = 2^{24}` and `d = 24`, and the resulting dimension exceeds the counting envelope `O(d log N)`. A successful transfer of non-vanishing would therefore contradict every weak-OR pair of degree `floor(log_2 N)` at that scale. The transfer fails, so the contradiction is unavailable. The same envelope is vacuous once `d` reaches `N^{1/4}`, which is the largest degree this route could have forced.

## Comparison with `Ω(log N)`

| result | scope | comparison |
|---|---|---|
| Tardos–Barrington | every weak-OR pair | `d = Ω(log N)`, still the unrestricted baseline |
| counting engine on a zero subspace of `q` | pairs with a large linear zero set | beats `Ω(log N)` only when such a subspace exists |
| Sanders / Kelley–Meka on `Z(q)` | every degree-`d` binary zero set | produces `V ⊆ 4Z(q)` of dimension `N - O(d^4)`, not a zero subspace |
| XOR composition over `F_3` | `F(x_1 ⊕ ⋯ ⊕ x_k)` | degree `≤ k d`, with no non-vanishing on `4Z(q)` |
| this wave | unrestricted pairs | no improvement |

The remaining joint question is whether weak-OR forces a linear subspace inside `Z(q)` itself of dimension `ω(d log N)`. Bogolyubov–Ruzsa on the sumset does not answer that question.
