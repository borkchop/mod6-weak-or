# Wave 43C: off-orbit shells on the Z/6Z orbit core

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standalone checker is `experiments/wave43c/verify.cpp`. It reloads the
stored vectors, recomputes every ordered inner product modulo 6, and rejects a
one-coordinate tamper. It does not call the search program.

## Verifier output

```
experiments/wave43c/family_m12.txt m=12 M=1223 OK
TAMPER_REJECTED experiments/wave43c/family_m12.txt
experiments/wave43c/family_m16.txt m=16 M=6188 OK
TAMPER_REJECTED experiments/wave43c/family_m16.txt
experiments/wave43c/family_m17.txt m=17 M=8245 OK
TAMPER_REJECTED experiments/wave43c/family_m17.txt
experiments/wave43c/family_m18.txt m=18 M=9862 OK
TAMPER_REJECTED experiments/wave43c/family_m18.txt
experiments/wave43c/family_m20.txt m=20 M=19114 OK
TAMPER_REJECTED experiments/wave43c/family_m20.txt
experiments/wave43c/family_m24.txt m=24 M=45381 OK
TAMPER_REJECTED experiments/wave43c/family_m24.txt
VERIFIED
TAMPER_REJECTED
CAPTURE yes
```

## Finite sizes

| m | orbit core | shell | verified M | standing M |
|---:|---:|---:|---:|---:|
| 12 | 1211 | 12 | **1223** | 1211 |
| 16 | 6188 | 0 | 6188 | 6188 |
| 17 | 8228 | 17 | **8245** | 8244 |
| 18 | 9844 | 18 | **9862** | 9846 |
| 20 | 19114 | 0 | 19114 | 19114 |
| 24 | 45357 | 24 | **45381** | 45357 |
| 30 | 147872 | 30 | 147902 | — |
| 36 | 386023 | 36 | 386059 | — |

The dimension-30 and dimension-36 sizes are the orbit core plus the explicit
shell. The shell was checked against the core and against itself. Those two
families were not written out for a full `M^2` reload, because the stored
dimension-24 witness is already the largest exhaustive check in this run.

No stored family at dimension 16 or 20 exceeds the standing size.

## Why the shells miss the orbit core

The orbit core is the residue-class union indexed by `m mod 6`. Its coordinate
symmetry means that compatibility of a candidate vector with the core depends
only on the candidate's value histogram.

### Dimension congruent to 5 modulo 6

At `m = 17` the core is

```
[1, 2, five marks (1,1)]
[2, 5, marks (1,1), (1,1), (5,5)]
```

Every binary left vector of weight `15` misses every core right vector. For a
weight-5 core right vector `v = 2 + 1_S`,

```
<u, v> = 2·15 + |S ∩ supp(u)| ∈ {33, 34, 35},
```

and none of those residues is `0` modulo 6. The second core pattern likewise
gives a residue in `{2, 3, 4, 5}`. The all-ones left vector also misses the
core, but it has inner product congruent to `4 + 3 n_5` against every right
vector in `{2,5}^17`, which is never `0` modulo 6.

Every right vector in `{2,5}^17` misses every core left vector. Writing a core
left vector from the first pattern as `1 + 1_S` gives

```
<u_S, v> ≡ 2 + 3 (n_5 + |S ∩ F|) (mod 6),
```

which is `2` or `5`. The second core pattern gives residue `1` or `4`.

The same two facts hold for the other tested dimension congruent to 5 modulo 6
in the probe, including `m = 11`. They fail at the tested dimensions in the
other residue classes: no binary left weight then misses the core.

### Dimension congruent to 0 modulo 6

At `m = 12, 18, 24, 30, 36` the histogram scan finds left vectors that are `1`
everywhere except for a single coordinate equal to `2`, and right vectors that
are `3` everywhere except for two coordinates equal to `2`. Those histograms
are absent from the core, and the explicit shell below pairs them.

## The two shells

### Shell for `m ≡ 5 (mod 6)`

The left vectors are binary of weight `m - 2`. Their zero sets are the star of
pairs through coordinate `0`, together with the pair `{1, 2}`. For a left
support `L` and a right vector `2 + 3e`,

```
<u, 2 + 3e> ≡ 3 · |L ∩ supp(e)| (mod 6)
```

when the left weight is congruent to `0` modulo 3. The diagonal condition is
therefore even overlap, and the off-diagonal condition is odd overlap. The
right masks are the solutions of that `F_2` system. At `m = 17` the system has
a solution of size `17`. Exhaustive extension of every star-plus-one set, and
`20000` random `18`-sets, found no shell of size `18`.

The six pairs recorded at dimension 17 in the earlier asymmetric scan, and the
later star of size `16`, are subsets of this shell. The extra pair that raises
the star from `16` to `17` is the pair with zero set `{1, 2}`.

### Shell for `m ≡ 0 (mod 6)`

Fix the anchor coordinate `r = m - 1`. For each `p ≠ r` the shell contains

```
u: 1 everywhere, except 2 at p
v: 3 everywhere, except 2 at p and at r
```

and one further pair

```
u: 3 everywhere, except 1 at r
v: 3 everywhere, except 1 at r - 1
```

This adds `m` pairs. The construction was checked against the core and against
itself at `m = 12, 18, 24, 30, 36`. The stored families at `m = 12, 18, 24`
were then rechecked on every ordered inner product.

## Stacking and the asymptotic ratio

A second `{0,1} × {2,5}` insertion into the dimension-17 family of size `8245`
found no further right vector that missed every left vector already present.
The same two-letter scan found no insertable pair beside the dimension-16 core.

The orbit core has size `Θ(m^5)`. Each shell constructed here has size `O(m)`.
Even if `k(m)` mutually compatible shells of that size could be stacked, the
family would remain polynomial unless `k(m)` itself grew faster than every
power of `m`. The constructions in this run do not produce such a stack.

Consequently

```
log_2(M(m)) / sqrt(m) → 0.
```

The search output records the finite ratios and the same quotient for the
leading term `m^5 / 120`:

| m | log_2(M) / sqrt(m) |
|---:|---:|
| 12 | 2.960712 |
| 16 | 3.148814 |
| 17 | 3.155220 |
| 18 | 3.127219 |
| 20 | 3.180212 |
| 24 | 3.157760 |
| 30 | 3.135581 |
| 36 | 3.093077 |
| 10^3 | 1.357314 |
| 10^4 | 0.595317 |
| 10^5 | 0.240780 |
| 10^6 | 0.092751 |

The finite ratios near `3` are an artifact of polynomial size at small `m`.
They are not a positive limiting exponent. No verified family in this run has
`c > 1/2` in the normalization `M(m) = 2^{(c - o(1)) sqrt(m)}`, and the
Grolmusz quotient `log |F(m)| / ((log m)^2 / log log m)` is likewise `0`
because the family is polynomial.

## Replay

```bash
g++ -O3 -std=c++17 -o /tmp/wave43c_search experiments/wave43c/search.cpp
/tmp/wave43c_search experiments/wave43c
g++ -O3 -std=c++17 -o /tmp/wave43c_verify experiments/wave43c/verify.cpp
/tmp/wave43c_verify \
  experiments/wave43c/family_m12.txt \
  experiments/wave43c/family_m16.txt \
  experiments/wave43c/family_m17.txt \
  experiments/wave43c/family_m18.txt \
  experiments/wave43c/family_m20.txt \
  experiments/wave43c/family_m24.txt
```

No Lean certificate is included. The new finite sizes are the independently
checked witnesses above.

Do not merge unless separately requested.
