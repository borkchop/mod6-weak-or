# Wave 28B: classical analytic-rank dichotomy on `Z(q)`

## Verdict

The unrestricted mod-6 weak-OR degree is **not** improved from
Tardos–Barrington `Ω(log N)` to `ω(log N)`. The classical-versus-nonclassical
analytic-rank dichotomy does not force a larger origin degree, and it does
not beat the Wave 24F ceiling `N ≤ d(2^{d+1}+1)`.

No Lean module is added. A claimed `ω(log N)` theorem was not proved.

## Attack that was tested

Bhowmick–Lovett (2014) show that the Tardos–Barrington restriction argument
extends to nonclassical polynomials, for which degree `O(log N)` is tight.
The proposed repair was to use three facts that hold for classical `F_2`
polynomials and fail for nonclassical ones:

1. exact multilinear ANF;
2. Schmidt / analytic / partition-rank regularization;
3. iterated derivatives `D_h q` remaining classical of degree `≤ d-1`.

Regularization on `Z(q)` was supposed to return either

* a large affine subspace `V ⊆ Z(q)`, forcing `deg_{F_3}(F) ≥ dim(V)/2`, or
* a high-rank variety whose `F_3` moment matrix has full rank through
  `K = ω(log N)`.

## Why the dichotomy does not raise the degree

**Branch A is capped by Cohen–Tal.** A degree-`d` classical polynomial is
constant on a subspace of dimension `Θ(d · N^{1/(d-1)})`, and this is tight:
degree-`d` affine extractors exist at that scale. Through the origin the
constant value is `0`, so the same bound is the largest guaranteed zero
subspace. For `d = Θ(log N)` the guaranteed dimension is `N^{o(1)}`. The
counting engine needs dimension `ω((log N)^2)` to push past `Ω(log N)`.
Classical rank regularization does not beat the tight Cohen–Tal ceiling.

**Branch B uses the wrong rank direction, and high rank does not control
origin degree.** Full rank of the degree-`K` evaluation matrix on `Z(q)`
means the monomials are independent as functions on `Z(q)`. A larger span
makes the origin indicator easier to interpolate, so it cannot force origin
degree `> K`. Independently, high analytic rank coexists with origin degree
`2`:

* Exhaustive census of all `2,097,088` degree-`2` polynomials on `N = 6`:
  minimum origin degree `2`, including among the `2,055,424` forms of polar
  rank at least `4`. Explicit witness, polar rank `4`, origin degree `2`:

  `q = x4 + x5 + x0 x1 + x0 x2 + x1 x2 + x0 x3 + x1 x3 + x2 x3`.

* `e1+e4` has a nonzero 4-fold polar derivative on about `0.44` of random
  direction tuples, and unrestricted `F_3` origin degree exactly `2` for
  every `N = 8,10,12,14`. At `N = 10` and `N = 14` the zero-subspace
  dimension is below `N/3` and the evaluation matrix through
  `K = ceil(log2 N)` is not full, so neither dichotomy branch fires.

**The classical derivative drop is real and already used by
Tardos–Barrington.** Every tested classical witness satisfied
`deg(D_h q) ≤ deg(q) - 1` and a constant `d`-fold derivative. The
nonclassical polynomial `wt(x)/2^k` with `2^k > N` weakly represents OR,
and its first derivative takes the value `±1/2^k`, which is not a classical
`{0, 1/2}`-valued derivative. That distinguishes the two classes. It does
not improve the block sizes in the restriction argument: those sizes are
forced by the number of inclusion-exclusion combinations, which is the
same count Bhowmick–Lovett extend to the nonclassical setting.

## Extremal witnesses

`Klog = ceil(log2 N)`. Evaluation rank is over `F_3` on `Z(q)`, including
the constant monomial. Origin degree is unrestricted.

| witness | `N` | `deg q` | `\|Z(q)\|` | zero subspace | origin degree | eval rank at `Klog` | branch |
|---|---:|---:|---:|---:|---:|---|---|
| matching pair | 10 | 2 | 496 | 4 | 4 | 386/386 full | A+B |
| `e1+e2` | 12 | 2 | 2016 | 5 | 5 | 794/794 full | A+B |
| `e1+e2+e3` | 10 | 3 | 256 | 4 | 2 | 256/386 | A |
| `e1+e2+e3` | 14 | 3 | 4096 | 6 | 3 | 1457/1471 | A |
| `e1+e4` | 10 | 4 | 464 | 3 | 2 | 342/386 | neither |
| `e1+e4` | 14 | 4 | 9544 | 4 | 2 | 1381/1471 | neither |
| Dickson quadratic | 12 | 2 | 2080 | 6 | 6 | 794/794 full | A+B |
| Dickson cubic | 12 | 3 | 2088 | 7 | 6 | 794/794 full | A+B |
| bent quadratic | 12 | 2 | 2080 | 6 | 6 | 794/794 full | A+B |
| random cubic, 5 seeds | 10 | 3 | ~500 | 4–5 | 5 | full | A+B |
| random quartic, 3 seeds | 10 | 4 | ~500 | 4 | 5 | full | A+B |

The matching pair is a weak-OR pair of degree `2` at `N = 10`. The seed
`e1+e2+e3` with partner `e2+2 e3` is a weak-OR pair of degree `3` at
`N = 10`. Dickson and bent forms have large zero subspaces and origin
degree about `N/2`; they are the easy side of the dichotomy, not the
extremal side.

Random samples of `300` cubics and quartics at `N = 8`, and `150` at
`N = 10`, all had origin degree `4` and `5` respectively. The small origin
degrees sit on the structured seeds, which is exactly where a lower-bound
argument has to work.

## Comparison with the existing ceilings

| result | scope | comparison |
|---|---|---|
| Tardos–Barrington | every weak-OR pair | `d = Ω(log N)` |
| Wave 24F / PR #99 | every weak-OR pair | `N ≤ d(2^{d+1}+1)`, still `2^{Θ(d)}` |
| Cohen–Tal zero subspace | every degree-`d` `q` | dimension `Θ(N^{1/(d-1)})`, tight |
| this wave | classical analytic-rank dichotomy | no `ω(log N)` bound |

No checked inequality yields `d = ω(log N)`, `d = Ω((log N)^{1+ε})`, or a
universal ceiling strictly below `d(2^{d+1}+1)` for every `d ≥ 2`.

## Reproduction

```
g++ -O3 -std=c++17 -o /tmp/wave28b_engine experiments/wave28b_analytic_rank/engine.cpp
g++ -O3 -std=c++17 -o /tmp/wave28b_census experiments/wave28b_analytic_rank/census.cpp
/tmp/wave28b_engine selftest
/tmp/wave28b_engine witnesses
/tmp/wave28b_engine nonclassical
/tmp/wave28b_census
python3 -B experiments/wave28b_analytic_rank/verify.py
```

The verifier recomputes the matching pair, the `e1+e4` and `e1+e2+e3`
origin degrees, the Dickson origin degrees, and the nonclassical
distinguisher in pure Python. It prints `VERIFIED` and `TAMPER_REJECTED`.
Raw engine tables are in `witnesses.txt`, `nonclassical.txt`, and
`census.txt`.
