# Wave 23C: slice-rank attack on the Tardos–Barrington bound

## Verdict

The slice-rank / partition-rank / cap-set reductions proposed for
`Z(q) ∩ Z(F) = {0}` do **not** prove a general lower bound
`d = ω(log N)`. Each reduction fails a hypothesis once Boolean
addition, `F_3` addition, and XOR are kept distinct. The
Tardos–Barrington bound `d = Ω(log N)` remains the best verified
general lower bound in this wave.

A bound that beats `Ω(log N)` is recovered only on restricted classes
already present in the literature and in this repository: symmetric
pairs, and pairs with one side of bounded degree. Those class bounds
are recorded below and compared with Tardos–Barrington. They are not
a break of the unrestricted `Ω(log N)` theorem.

No Lean file is added: the mission formalizes a core lemma only after
a general or broad-class bound strictly stronger than `Ω(log N)` is
proved, and that bound was not proved.

## Setup

A mod-6 weak-OR pair on `N` Boolean variables is a pair
`(q, F)` with `q ∈ F_2[x_1,…,x_N]`, `F ∈ F_3[x_1,…,x_N]`, both of
degree at most `d`, `q(0) = F(0) = 0`, and no nonzero Boolean common
zero. Equivalently `Z(q) ∩ Z(F) = {0}` on `{0,1}^N`.

Tardos–Barrington (1998) prove `d = Ω(log N)`. The exponential loss
is in Lemma 3: after `j` blocks have been chosen, the next block must
be a common zero of `2^j` restricted polynomials. The proof multiplies
those restrictions, so the fresh-variable budget grows like `2^j d`.
The resulting recurrence, implemented in `verify.py`, gives

| `d` | TB `N_max(d)` |
|---:|---:|
| 1 | 5 |
| 2 | 20 |
| 3 | 59 |
| 4 | 154 |
| 5 | 377 |
| 6 | 888 |
| 8 | 4598 |
| 10 | 22516 |
| 12 | 106482 |

On `N = 6..30` this forces only `d ≥ 2` for `N ≤ 20` and `d ≥ 3` for
`21 ≤ N ≤ 30`.

Bhowmick–Lovett (arXiv:1412.4719) show that the same restriction
argument extends to nonclassical polynomials, for which degree
`O(log N)` is tight. A proof that uses only directional derivatives
therefore cannot beat `O(log N)`. Slice rank uses the monomial
expansion of a classical polynomial, so it is not automatically
blocked by that barrier. The reductions below still fail for a
different reason: the tensors they build are either diagonal for
every Boolean set, or not diagonal at all.

## Hypothesis checks

Boolean inputs are embedded in `F_3^N` by `0 ↦ 0`, `1 ↦ 1`. Three
additions must not be identified:

| operation | meaning on one bit |
|---|---|
| `F_3` sum | `1+1+1 ≡ 0 (mod 3)`, `1+1+0 ≡ 2` |
| XOR | `1 XOR 1 XOR 1 = 1`, `1 XOR 1 XOR 0 = 0` |
| disjoint union | defined only when supports are pairwise disjoint |

Verified witnesses:

* `1 XOR 1 XOR 0 = 0` while `1+1+0 ≢ 0 (mod 3)`.
* `1+1+1 ≡ 0 (mod 3)` while `1 XOR 1 XOR 1 = 1`.

So XOR-zero and `F_3`-sum-zero are incomparable on `{0,1}^N`.

### Reduction A — cap-set tensor on `Z(q) ⊂ F_3^N`

For `x,y,z ∈ {0,1}^N`, the coordinatewise `F_3` sum is zero if and
only if `x = y = z`. Proof: in one coordinate the number of ones is
`0,1,2,` or `3`, and only `0` and `3` are `0 mod 3`.

Consequences, all checked in `verify.py`:

1. Every subset of the Boolean cube is a cap set in `F_3^N`.
2. The tensor `T(x,y,z) = 1_{x+y+z = 0 in F_3^N}` restricted to any
   `S ⊆ {0,1}^N` is the diagonal tensor, so slice-rank`(T) = |S|`.
3. The Ellenberg–Gijswijt envelope `3 · (2.755)^N` is larger than
   `2^N` for every `N = 6..30`. The resulting size bound ignores
   `deg q` and `deg F`.

The same tensor on the zero set of the weak-OR pair `(e_1, e_1)` at
`N = 5` is diagonal of size `16`. Slice rank sees `|Z(q)|` and does
not see `d = 1`.

### Reduction B — the matrix `F(x − y)`

`F` is constrained only on Boolean inputs. The difference `x − y` in
`F_3^N` leaves the cube: `(1,0,…) − (0,1,…) = (1,2,…)`. The matrix
`F(x − y)` is therefore not defined on `Z(q)` by the weak-OR
hypothesis.

The XOR matrix `1 − F(x XOR y)^2` is the identity only when `Z(q)` is
closed under XOR, i.e. when `Z(q)` is a linear subspace. That is the
existing counting engine, and it needs a large zero subspace. A
general degree-`d` zero set need not be XOR-closed: `Z(x_0 x_1)` on
three bits is a counter-example, checked in the script.

### Reduction C — disjoint-support triples

The tensor that fires on pairwise disjoint `x,y,z ∈ Z(q)` with
`x ∪ y ∪ z ∈ Z(q)` is not diagonal. On the `N = 4` cube it has
support `256`, while the diagonal tensor has support `16`. Slice rank
of this tensor is not `|Z(q)|`, so a slice-rank upper bound coming
from a low-degree encoding of disjointness does not bound `|Z(q)|`.

Pairwise disjoint Boolean triples have `F_3` sum zero only at the
origin, so the cap-set tensor and the disjoint-union tensor are
different objects.

### Dual certificates

Origin degree is not a function of `|Z(q)|`. The even 4-cube and a
3-flat both have size 8, but origin degrees `2` and `3`. A measure
with vanishing moments through degree `K` certifies origin degree
`> K` for one zero set; partition rank of that moment tensor does
not transfer the certificate to a different zero set of the same size.

Partner degree can be strictly smaller than origin degree:
`(e_1, e_1)` at `N = 5` has partner degree `1` and origin degree `2`,
because the separator is `1 − F^2`.

## What the restriction experiment shows

Random trials compare the chance that `2^j` restrictions of one
degree-`d` polynomial over `F_3` have a common nonzero zero, against
`2^j` independent degree-`d` polynomials. On the small parameters
tested, the structured family does not acquire common zeros
substantially more often than the arbitrary family. The trials do not
prove that the `2^j` product is necessary, and the script rejects that
inference. They do show that the Tardos–Barrington loss is still
visible for restrictions of a single polynomial.

## Finite bounds, `N = 6..30`

`d_sym(N)` is the least `d` such that a symmetric pair of degree at
most `d` exists, by exhaustive enumeration of elementary-symmetric
coefficients. `d_TB(N)` is the Tardos–Barrington lower bound read off
from the recurrence above. The unrestricted minimum `d(N)` satisfies
`d_TB(N) ≤ d(N) ≤ d_sym(N)`.

| `N` | `d_TB` | `d_sym` | unrestricted `d(N)` |
|---:|---:|---:|---|
| 6–8 | 2 | 2 | **2** |
| 9–10 | 2 | 3 | **2** |
| 11–20 | 2 | 3 | 2 or 3 |
| 21–27 | 3 | 3 | **3** |
| 28–30 | 3 | 4 | 3 or 4 |

Exact unrestricted values:

* `N = 6,7,8`: degree `1` is UNSAT by exhaustive enumeration of all
  degree-`≤ 1` pairs; a symmetric degree-`2` pair exists.
* `N = 9,10`: Tardos–Barrington already forces `d ≥ 2`, and the
  quadratic shape `∑ x_i + 5 ∑_{i < N/2} x_i x_{N-1-i}` is a weak-OR
  pair of degree `2`.
* `N = 21..27`: Tardos–Barrington forces `d ≥ 3`, and a symmetric
  degree-`3` pair exists.

The same quadratic shape fails at `N = 11` and `N = 12`. That does
not prove that every quadratic fails.

Symmetric degree stays at `3` from `N = 9` through `N = 27` and
becomes `4` at `N = 28`. On this range the symmetric class already
sits above the Tardos–Barrington floor, which is the finite form of
the classical symmetric `Θ(√N)` degree. The unrestricted problem can
only be easier than the symmetric problem, so `d_sym` is an upper
bound, not a general lower bound.

## Comparison with Tardos–Barrington

| theorem | scope | bound | vs `Ω(log N)` |
|---|---|---|---|
| Tardos–Barrington 1998 | every weak-OR pair | `d = Ω(log N)` | baseline |
| slice-rank cap-set reduction | every `Z(q)` | only `|Z(q)| ≤ 2^N` | no degree bound |
| `F(x−y)` diagonalization | XOR-closed `Z(q)` only | counting engine | not general |
| disjoint-union slice rank | every `Z(q)` | tensor not diagonal | no `\|Z(q)\|` bound |
| symmetric exhaustive, `N=6..30` | symmetric pairs | `d_sym(N)` as in the table | class bound, `Θ(√N)` |
| linear / quadratic repo bounds | `deg q` bounded | `N ≤ 4d+1`, `N ≤ 20d+9` | beats `Ω(log N)` for fixed `deg q` |
| this wave, unrestricted | every weak-OR pair | no improvement | `Ω(log N)` stands |

The sharpest unrestricted statement verified here is the sandwich
`d_TB(N) ≤ d(N) ≤ d_sym(N)` for `N = 6..30`, together with the exact
values listed above. None of these statements is a general lower
bound `d = ω(log N)`.

## Replay

```
python3 experiments/wave23c_slice_rank/verify.py
python3 experiments/wave23c_slice_rank/replay.py
```

`verify.py` prints `VERIFIED` for each accepted check and
`TAMPER_REJECTED` for each deliberate corruption, then `ALL_VERIFIED`.
`replay.py` recomputes the embedding, the diagonal tensor, the
Tardos–Barrington recurrence, and the symmetric table without
importing `verify.py`.
