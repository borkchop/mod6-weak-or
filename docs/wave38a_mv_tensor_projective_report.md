# Wave 38A: tensor, projective, and code constructions for Z/6Z matching vectors

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The asymptotic normalization used here is

```
|F| = exp( (c - o(1)) (log m)^2 / log log m ).
```

The standing wall is `c = 1/2`. The finite comparison sizes are the
translated-orbit records

| m | standing M |
|---:|---:|
| 17 | 8228 |
| 18 | 9844 |
| 19 | 14554 |
| 20 | 19114 |
| 21 | 24360 |
| 22 | 33649 |
| 23 | 38962 |
| 24 | 45357 |

Single-block `S_m` orbits were not searched. The constructions below are
multi-block direct sums, Kronecker products, projective CRT incidence,
punctured Reed-Muller and Goppa lifts, quadratic-form evaluations, and
the multilinear Grolmusz linearization.

## Verdict

**NO_CAPTURE.** No verified family beat a standing size at `m = 17..24`.
No verified recursive family has asymptotic exponent strictly above `1/2`.
No Lean file was added.

The C++ checker `experiments/wave38a/verify` and the Python checker
`scripts/verify_wave38a.py` reload raw vectors and recompute every ordered
inner product modulo 6. Both printed `VERIFIED`, `TAMPER_REJECTED`, and
`NO_CAPTURE`.

## Direct-sum tensor products

If two families are concatenated, the inner product is the sum of the
block inner products. A pair that changes only one block index remains
legal, because the matched block contributes `0` and the other block
contributes a nonzero residue. A pair that changes both indices is legal
only when the two off-diagonal residues do not cancel modulo 6.

Every standing family used as a block, from dimension 8 through 16, has
all five nonzero residues among its off-diagonal products. The full
Cartesian product is therefore not a matching-vector family.

A slice with one block index held fixed is a matching-vector family, of
size equal to the other block. Greedy expansion from that slice added
only a few extra pairs. The best direct-sum sizes at the target
dimensions are:

| m | best tensor M | standing M | construction |
|---:|---:|---:|---|
| 17 | 957 | 8228 | slice of dimensions 6 and 11 |
| 18 | 1214 | 9844 | slice of dimensions 6 and 12 |
| 19 | 2161 | 14554 | slice of dimensions 6 and 13 |
| 20 | 3185 | 19114 | slice of dimensions 6 and 14 |
| 21 | 4383 | 24360 | slice of dimensions 6 and 15 |
| 22 | 6188 | 33649 | slice of dimensions 6 and 16 |
| 23 | 4383 | 38962 | slice of dimensions 8 and 15 |
| 24 | 6188 | 45357 | slice of dimensions 8 and 16 |

These sizes are the padded component families. They do not grow faster
than the standing orbit records.

Restricted searches found small families whose off-diagonal residues lie
in `{1,2}`: size 6 or 7 in dimensions 4 through 8. The two-fold direct
sum of such a family is again a matching-vector family, of size 36 or 49.
The three-fold sum is not: the square already produces residue 3, and
`3+3 ≡ 0 (mod 6)`. Unit-residue families with off-diagonal residues in
`{1,5}` reached size 5 in dimension 5 and size 7 in dimension 6.

## Kronecker products

The Kronecker product satisfies
`<u ⊗ u', v ⊗ v'> = <u, v> <u', v'>`. If exactly one factor index
changes, one factor of the product is `0`, so the Kronecker inner product
is `0` even though the pair index has changed. The Kronecker square of
the dimension-5 unit family, size 25, and the Kronecker square of the
dimension-6 unit family, size 49, both failed the off-diagonal test.
Unit residues do not repair that collision.

## Projective CRT incidence

Hyperplane incidence vectors of `PG(r,q)` were lifted to `Z/6Z` by three
coordinate maps, including the CRT lift of a binary bit and a ternary
digit. Products `PG(r,2) × PG(s,3)` were built on the product point set
and punctured to dimensions 17 through 24.

The largest projective family in this run is the 31 lines of `PG(2,5)`,
taken as `0-1` vectors in dimension 31. Distinct lines meet in one point
and each line has six points, so the family is a matching-vector family.
After fitting to dimensions 17 through 24, the best sizes were between 4
and 27. Those sizes are linear in the number of flats and stay far below
the standing records. A polynomial-size flat family cannot raise the
asymptotic constant.

## Reed-Muller, Goppa, and quadratic forms

Second-order Reed-Muller codewords, punctured to the target lengths and
lifted by three maps, produced greedy matching-vector subfamilies of size
at most 99 at dimension 17 and at most 76 at dimension 24.

The Goppa samples used length 16 and length 32 with a trace evaluation
against `1/g(L)`. Greedy subfamilies had size at most 11.

Quadratic evaluation families on `F_2^n` and `F_3^n`, padded or punctured
into the target dimensions, had greedy size at most 6.

None of these code families has weight or size that scales past the
standing records.

## Multilinear Grolmusz baseline

The Barrington-Beigel-Rudich weight polynomial was linearized on the
multilinear monomials of degree at most the construction degree. Dropping
monomials that vanish on every coefficient vector removed no coordinate
for `h = 4..9`. The verified instances are:

| h | degree | m | M |
|---:|---:|---:|---:|
| 4 | 2 | 11 | 16 |
| 5 | 2 | 16 | 32 |
| 6 | 3 | 42 | 64 |
| 7 | 3 | 64 | 128 |
| 8 | 3 | 93 | 256 |
| 9 | 3 | 130 | 512 |

The average support grows with `h`. For the same degree rule, the finite
ratio `log(M) * log(log m) / (log m)^2` stays near `0.25` once the degree
is 7, which is the classical Barrington-Beigel-Rudich range. The
quotient-ring constructions that approach `c = 1/2` use a smaller degree
for the same first common zero. This run did not produce a covering pair
or a linearization with leading constant above `1/2`.

## Insertion

Random isotropic insertion and a two-block random insertion were applied
to the standing families at `m = 17..24`. Both passes added zero pairs.

## Replay

```bash
bash experiments/wave38a/run.sh
python3 scripts/verify_wave38a.py \
  data/wave38a/standing_m17.txt \
  data/wave38a/grolmusz_h8.txt \
  data/wave38a/pg25_lines.txt \
  data/wave38a/tensor_m17.txt \
  data/wave38a/rm_m17.txt
```

Each search mode is capped at 180 seconds, and the driver stops at a
900-second wall clock.

Do not merge.
