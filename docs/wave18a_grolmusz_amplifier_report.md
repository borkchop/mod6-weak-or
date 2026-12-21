# Wave 18A: Grolmusz amplifier search

## Captures

Every family below was rebuilt from its JSON witness and checked on all `L^2` inner products by `scripts/verify_wave18a.py`. The verifier printed `VERIFIED 18/18` and `TAMPER_REJECTED 18/18`.

Ratios use the natural logarithm: `ln(L) / sqrt(m * ln(m))`.

| Family | Modulus | L | m | Off-diagonal residues | Ratio |
|---|---:|---:|---:|---|---:|
| Symmetric clique, unrestricted | 6 | 80 | 6 | `{1,2,3,4,5}` | 1.336471 |
| Symmetric clique, `S={1,3,4}` | 6 | 35 | 6 | `{1,3,4}` | 1.084343 |
| Symmetric clique, `S={1,2,3}` | 6 | 22 | 6 | `{1,2,3}` | 0.942735 |
| Symmetric clique, `S={1,3,5}` | 6 | 5 | 6 | `{1,3,5}` | 0.490861 |
| Symmetric clique, `S={1,3,4}` | 6 | 25 | 5 | `{1,3,4}` | 1.134703 |
| Symmetric clique, `S={1,2,3}` | 6 | 20 | 5 | `{1,2,3}` | 1.056041 |
| Symmetric clique, `S={1,3,5}` | 6 | 5 | 5 | `{1,3,5}` | 0.567351 |
| Symmetric clique, `S={1,3,5}` | 6 | 7 | 8 | `{1,3,5}` | 0.477095 |
| Symmetric clique, `S={1,3,5}` | 6 | 9 | 10 | `{1,3,5}` | 0.457896 |
| Sampled clique, `S={1,3,5}` | 6 | 11 | 12 | `{1,3,5}` | 0.439121 |
| Sampled clique, `S={1,3,5}` | 6 | 12 | 16 | `{1,3,5}` | 0.373085 |
| Sampled clique, `S={1,3,5}` | 6 | 12 | 20 | `{1,3,5}` | 0.321028 |
| Uniform, `f(t)=5-t`, `h=12`, `w=5` | 6 | 792 | 13 | `{1,2,3,4,5}` | 1.155877 |
| Full cube, `S={1,3,4}`, `n=8`, degree 2 | 6 | 256 | 37 | `{1,3,4}` | 0.479740 |
| Gadget amplification of the size-35 family | 6 | 1225 | 48 | `{1,3,4}` | 0.521637 |
| Uniform, `S={1,3,4}`, `h=12`, `w=8`, degree 2 | 6 | 495 | 79 | `{1,3,4}` | 0.333952 |
| Full cube, degree 3, `n=10` | 6 | 1024 | 176 | `{1,2,3,4}` | 0.229775 |
| Full cube over `Z/12Z`, degree 2, `n=10` | 12 | 1024 | 56 | `{2,3,5,6,8,9,11}` | 0.461668 |

The unrestricted `m=6` family has size **80**. The Wave 13D family at the same dimension had size 68.

The uniform family of size **792** in dimension **13** is the degree-1 construction with intersection polynomial `f(t) = 5 - t`. Its compact dimension is `h+1 = 13`.

## Amplifying gadget

On the canonical set `S={1,3,4}`, the bilinear map

`f(a,b) = a + b + 5ab  (mod 6)`

satisfies `f(0,0)=0` and `f(a,b) ∈ {1,3,4}` for every other pair in `({0} ∪ S)^2`. The image stays inside `{1,3,4}`, so the gadget iterates.

The vector realization uses dimension `m(m+2)`: the two base blocks, plus the tensor block scaled by 5 on one side. Starting from the verified size-35 family in dimension 6, one application produced the verified family of size **1225** in dimension **48**.

The same scan found no bilinear gadget `αa + βb + γab` that stays nonzero on the full residue set `{1,2,3,4,5}`.

## Restricted-S lower bounds

These are verified lower bounds. Zero-padding preserves every inner product, so a family found in dimension `m` remains a family in every larger dimension. The `S={1,3,5}` column also has the rank cap `L ≤ m+1`, because every residue in that set is odd and the mod-2 Gram matrix is `J+I`.

| m | `S={1,3,4}` | `S={1,2,3}` | `S={1,3,5}` | unrestricted stored |
|---:|---:|---:|---:|---:|
| 6 | 35 | 22 | 5 | 80 |
| 8 | 35 | 22 | 7 | 80 |
| 10 | 35 | 22 | 9 | 80 |
| 12 | 35 | 22 | 11 | 80 |
| 16 | 35 | 22 | 12 | 792 |
| 20 | 35 | 22 | 12 | 792 |

The size-792 unrestricted family lives in dimension 13, so it pads into dimensions 16 and 20. The `S={1,3,4}` polynomial family of size 256 needs dimension 37.

Symmetric polynomials with image in `{1,3,4}` reach the following largest cube sizes: degree 2 through `n=8`, degree 3 through `n=11`, degree 4 through `n=14`, degree 5 through `n=17`.

## Polynomial certificates

A symmetric polynomial `sum_k c_k binom(w,k)` that vanishes at weight 0 and at no weight in `1..n` yields a matching-vector family of size `2^n` in compact dimension `sum_{k≤d} binom(n,k)`. The verifier re-evaluated every claimed weight and re-ran the exhaustive symmetric search for modulus 6 and degrees 1 through 4.

Largest `n` for a symmetric weak-OR polynomial modulo 6:

| degree | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| max n | 5 | 8 | 27 | 36 | 53 | 62 | 71 |

The degree-3 coefficients `(0, 3, 1, 5)` work through `n=27` and evaluate to 0 at weight 28. Barrington–Beigel–Rudich degree is 7 at `n=12` and 8 at `n=27`. The degree-3 certificate therefore gives:

| n | L | compact dimension | classical L at that dimension |
|---:|---:|---:|---:|
| 12 | 4096 | 299 | 2048 |
| 16 | 65536 | 697 | 2048 |
| 20 | 1048576 | 1351 | 2048 |
| 27 | 134217728 | 3304 | 4096 |

Those four rows are polynomial certificates. The stored vector witnesses stop at the families in the capture table, whose pair counts fit an exhaustive inner-product check.

Modulo 12, the same symmetric search reaches `n=11, 20, 55, 100` in degrees 1 through 4. Modulo 18, it reaches `n=17, 26, 99, 126`. A nonzero value modulo 12 can still be 0 modulo 6, so a `Z/12Z` certificate is a matching-vector family over `Z/12Z`.

Non-symmetric polynomials were not exhaustively searched in this run. Wave 13D already recorded a degree-2 non-symmetric polynomial through `n=10`, while the symmetric degree-2 maximum is `n=8`.

## Comparison with the classical explicit curve

The classical baseline used here is the linear weight family for `n ≤ 5` and the compact Barrington–Beigel–Rudich family otherwise. At the dimensions of the stored families:

| m | stored L | classical L | stored ratio | classical ratio |
|---:|---:|---:|---:|---:|
| 6 | 80 | 32 | 1.336471 | 1.057012 |
| 13 | 792 | 32 | 1.155877 | 0.600184 |
| 37 | 256 | 32 | 0.479740 | 0.299837 |
| 48 | 1225 | 64 | 0.521637 | 0.305094 |
| 79 | 495 | 128 | 0.333952 | 0.261154 |
| 176 | 1024 | 1024 | 0.229775 | 0.229775 |

The published Grolmusz theorem is a superpolynomial size bound. In Dvir's notes the matching-vector form is `l^{C log l / (log log l)^2}` with `C = 1/81`. The set-system form is `exp(c (log h)^2 / log log h)`. The finite families above exceed the explicit classical construction on the dimensions listed in the comparison table. The measured symmetric cutoffs are `n=27, 36, 53, 62, 71` in degrees 3 through 7, and symmetric weak-OR degree is `Ω(√n)`, so this run leaves the published asymptotic exponent in place.

## `M=68` lift tests

The Wave 13D family of size 68 in dimension 6 was rechecked: every diagonal inner product is 0 and the off-diagonal residues are `{1,2,3,4,5}`.

- The largest subfamily with off-diagonal residues in `{1,3,4}` has size 14. The dedicated `m=6` search found a larger `{1,3,4}` family of size 35.
- Replacing each length-6 vector by its degree-at-most-2 monomials gives dimension 27. The lifted family is not a matching-vector family: the first diagonal inner product is 3.
- The gadget `a+b+5ab` vanishes at `(a,b)=(2,2)`.
- Zero bilinear gadgets work on the full residue set `{1,2,3,4,5}`.

The product size `68^2 = 4624` was therefore not obtained.

## Files

- `experiments/wave18a/build_wave18a.py` — witness builder
- `experiments/wave18a/search_clique.cpp` — restricted clique search
- `experiments/wave18a/artifacts/` — JSON witnesses, certificates, and the comparison table
- `scripts/verify_wave18a.py` — standalone verifier
