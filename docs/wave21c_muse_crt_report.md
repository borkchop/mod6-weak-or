# Wave 21C: Muse Part 3 direct CRT factorization

This note records the exact CRT captures for Z/6Z matching-vector families and mod-6 weak-OR polynomials. No Lean formalization was used.

The standalone checker is `scripts/verify_wave21c.py`. On the stored witnesses it printed:

```
VERIFIED 20/20
TAMPER_REJECTED 20/20
MV_VERIFIED 15/15
WEAKOR_VERIFIED 5/5
```

## CRT dimension drop

A family `(U, V)` over `Z/6Z` splits by CRT into an `F_2` part and an `F_3` part. Wave 15B's stored ranks for `m = 9..14` have `rank(U mod 3) = m-1` and `rank(V mod 2) = m-1`. After a CRT change of basis that preserves every inner product, the last coordinate of every `u_i` is `0 mod 3` and the last coordinate of every `v_i` is `0 mod 2`. The last-coordinate products are therefore `0 mod 6`, the Gram matrix is unchanged, and the coordinate drops.

That compression sends the six Wave 15B families to:

| compressed m | L | Wave 15B L at this m | classic Grolmusz L |
|---:|---:|---:|---:|
| 8 | 238 | 147 | 7 |
| 9 | 378 | 238 | 8 |
| 10 | 570 | 378 | 9 |
| 11 | 825 | 570 | 10 |
| 12 | 1155 | 825 | 11 |
| 13 | 1573 | 1155 | 12 |

The same drop applies to the square-orbit lift of patterns `(5,1,1)` and `(1,1,1,1)` on `N` coordinates: both patterns have coordinate sum `1 mod 3`, so the lifted family in dimension `N+1` compresses to dimension `N`. For `N = 8..13` this reproduces the table above. For `N = 14,15,16` it beats Wave 15B:

| m | L | Wave 15B L | classic Grolmusz L |
|---:|---:|---:|---:|
| 14 | 2093 | 1573 | 13 |
| 15 | 2730 | 2184 | 14 |
| 16 | 3500 | 3213 | 15 |

Every stored family was checked on all `L^2` inner products. After compression the `F_2` and `F_3` ranks of `U` and `V` are full, so this kernel drop does not iterate.

The elementary `m0 = 5` shell does not have the same kernels: `U` is full rank over `F_3` and `V` is full rank over `F_3`. For `m = 17..32` that shell remains larger than the compressed `(5,1,1)+(1,1,1,1)` orbit.

## Direct CRT weak-OR pairs

A symmetric pair is stored by elementary-symmetric coefficients: `A_2 = sum c2_k e_k` over `GF(2)` and `A_3 = sum c3_k e_k` over `GF(3)`, both with zero constant term. The mod-6 polynomial is the CRT combination. Exhaustive enumeration of symmetric coefficients gives the maximum `N` at each degree:

| degree d | max symmetric N | previous verified N | BBR `sqrt(N)` |
|---:|---:|---:|---:|
| 3 | 27 | 15 | 5.20 |
| 4 | 36 | 36 | 6.00 |
| 5 | 53 | — | 7.28 |
| 6 | 62 | — | 7.87 |
| 7 | 71 | 77 | 8.43 |

The degree-3 witness is

```
c2 = (1,1,1)
c3 = (0,1,2)
```

and was checked on all `2^27 = 134217728` inputs. The only zero is the origin. The same pair isolates the origin on every requested slice for `n = 12..24`: the full cube, the even-weight slice, `{0}` union the middle weight, and the block-balanced slice with equal weight in two halves.

The degree-4 pair matches the previous `N = 36` record. The degree-7 symmetric maximum is `N = 71`, which does not beat the previous verified `N = 77`. Extra-bit gadgets that keep degree 7 did not extend `N = 71` to `N = 72` in the searched ansatz. Symmetric mod-6 OR degree remains `Theta(sqrt(N))` on this range, matching BBR's symmetric lower bound. The finite degree-3 record `N = 27` improves the previous verified `N = 15`.

Witness coefficients for the other degrees:

| name | c2 | c3 | N |
|---|---|---|---:|
| sym-d4-N36 | 1,1,1,1 | 0,1,1,1 | 36 |
| sym-d5-N53 | 1,1,1,1,1 | 1,0,1,2,1 | 53 |
| sym-d6-N62 | 1,1,1,1,1,1 | 1,0,1,2,1,0 | 62 |
| sym-d7-N71 | 1,1,1,1,1,1,1 | 1,0,1,0,1,0,1 | 71 |

For `N > 27` the stored polynomials are symmetric, so vanishing on weights `1..N` is equivalent to vanishing on the full cube. The checker still enumerates every `n`-cube for `n = 12..24`.

## Reproduce

```bash
python3 scripts/wave21c_search.py
python3 scripts/verify_wave21c.py
```
