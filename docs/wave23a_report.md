# Wave 23A: covering-pair lifts and the Kutin constant

## Verdict

No asymptotic break of Kutin's leading constant is verified.

Under the normalization

```
M(m) = exp( (c - o(1)) (log m)^2 / log log m )
```

Kutin (2002) gives every constant `c < 1/4` for infinitely many dimensions `m`. The same leading constant applies to `Z/6Z` matching-vector families obtained from those set systems. This wave does not certify any `c > 1/4`.

Lean 4 formalization was not started: the lifting-map claim does not survive the exact degree and range audit.

## Normalization

Kutin starts from a modulus-6 polynomial `Q` of degree `d` that vanishes at `0` and at a period `t`, and is nonzero on `1, ..., t-1`. The ground set has size `t^a`, the family consists of the `(t-1)`-subsets, and Frankl's map sends a set of size `x` to a block of size `Q(x+1)`. Then

```
ln M ~ (a - 1) t ln t
ln m ~ d (a - 1/2) ln t
```

with `d` the CRT degree `max(d_2, d_3)`, not `d_2 + d_3` and not `d_2 d_3`. The logarithm base cancels as long as `exp` and `log` are inverse and the displayed formula uses that same pair. Kutin already chooses `t = 2^e 3^f` with `2^e` and `3^f` both within `1+eps` of `sqrt(t)`, so the published construction already uses powers of 2 and 3.

If `d = sqrt(t / rho)`, the same optimization `a = 3/2` gives

```
c = rho / 4.
```

Barrington-Beigel-Rudich degrees are `d_2 = 2^e - 1` and `d_3 = 3^f - 1`, so balanced parameters have `rho -> 1` and `c -> 1/4`. A constant `c = 7/16` would require an infinite family with `rho -> 7/4`.

The ratio `lambda = W / (d_2 d_3)` equals `rho` only when `d_2 = d_3`. An unbalanced lift can keep `lambda` fixed while `rho = W / max(d_2, d_3)^2` falls.

## Seeds

Symmetric pairs are stored by binomial coefficients, constant term zero.

| seed | actual degrees | W | first common zero | lambda | rho |
|---|---:|---:|---:|---:|---:|
| `e_1` mod 2, `e_1` mod 3 | (1, 1) | 5 | 6 | 5 | 5 |
| `e_1 + e_4` mod 2, `e_1` mod 3 | (4, 1) | 14 | 15 | 3.5 | 0.875 |
| same binary seed, ternary degree cap 2 | (4, 1) | 14 | 15 | 3.5 | 0.875 |
| `e_1+e_2+e_3` mod 2, `2 e_2 + e_3` mod 3 | (3, 3) | 27 | 28 | 3 | 3 |
| `e_1+...+e_4` mod 2, `e_3` mod 3 | (4, 3) | 28 | 29 | 2.333 | 1.75 |

The repository seed `e_1 + e_4` with covering length 14 has actual ternary degree 1. Counting the ternary degree cap as 2 produces the quoted `lambda = 14/8 = 1.75`, but the CRT degree is still 4 and `rho = 14/16 = 0.875`. The pair `(3, 3)` has `lambda = rho = 3`, not 1.75.

## Candidate lifts

Lucas gives

```
C(2a+b, 2c+d) ≡ C(a,c) C(b,d) (mod 2)
C(3a+b, 3c+d) ≡ C(a,c) C(b,d) (mod 3).
```

Placing the old coefficients on even, respectively triple, binomial indices produces

```
P2_double(s) = P2(floor(s/2))    degree 2 d_2
P3_triple(s) = P3(floor(s/3))    degree 3 d_3.
```

Those identities check. The covering ranges do not double or triple:

| seed | map | new degrees | new W | target W for fixed lambda |
|---|---|---:|---:|---:|
| `e_1+e_4` / `e_1` | Lucas-double `P2`, keep `P3` | (8, 1) | 14 | 28 |
| `(3, 3)` | Lucas-double `P2`, keep `P3` | (6, 3) | 0 | 54 |
| `(3, 3)` | keep `P2`, Lucas-triple `P3` | (3, 9) | 3 | 81 |

The pullback of the other prime's polynomial, `P3(floor(s/2))` or `P2(floor(s/3))`, does not stay inside the old degree. On the tested range its binomial degree grows with the evaluation cutoff.

An exhaustive search rules out every repair that keeps the doubled or tripled degree caps:

| degree caps | maximum W | range required by the claimed lift |
|---|---:|---:|
| (8, 2) | 26 | 28 |
| (8, 1) | 26 | 28 |
| (6, 3) | 46 | 54 |
| (3, 9) | 75 | 81 |

So no covering pair of those degrees reaches the range that a lambda-preserving double or triple of the cited seeds would need. There is therefore no verified chain of lifted pairs out to `W >= 1000`.

## Finite search

`scripts/wave23a_search.c` enumerates every symmetric pair with degree caps at most 12. The largest `lambda` and the largest `rho` in that range are both 5, attained by the degree `(1, 1)` seed. Balanced witnesses with `rho` near 1.87 exist:

| actual degrees | W | rho |
|---|---:|---:|
| (10, 10) | 184 | 1.840 |
| (11, 11) | 227 | 1.876 |
| (12, 12) | 270 | 1.875 |

These are finite covering lengths. Every symmetric pair is periodic, with period `2^{ceil(log2(d_2+1))} 3^{ceil(log3(d_3+1))}`, and both components vanish at that period. A finite `rho > 1` does not produce an infinite family, and it does not change the leading constant in Kutin's formula.

Degrees 13 through 16 were not exhaustively closed inside the wave budget. The period bound allows `lambda` up to about 6 on that range, so the degree-12 maximum `lambda = 5` is not yet a proved maximum through degree 16.

## Explicit matching vectors

The verifier builds two `Z/6Z` families from the Frankl map `g(x) = Q(x+1)` and checks every pair by the identity `<u_E, v_F> = g(|E cap F|)`.

* Seed `(e_1, e_1)`, first common zero 6, ground set 8: every diagonal value is `0 mod 6` and every off-diagonal value is nonzero mod 6.
* Seed `(3, 3)`, first common zero 28, ground set 30: the same check on all pairs of 27-subsets.

## What was not certified

* The Codex reports of a size-49 family at dimension 6, closed-set candidates on `{1, 3, 4, 5}`, and an orbit of size `1,732,985` at dimension 48 are not in this checkout and were not reconstructed.
* No Lean development was added.

## Reproduction

```
python3 scripts/verify_wave23a.py
gcc -O3 -std=c11 scripts/wave23a_search.c -o /tmp/wave23a_search && /tmp/wave23a_search 12 12
```

The verifier prints `VERIFIED` and `TAMPER_REJECTED`.
