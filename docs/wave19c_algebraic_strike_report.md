# Wave 19C: algebraic strike on the mod-6 weak-OR ratio

**Verdict: no new capture.** The standing ratio `N/(d*K) = 14/(4*2) = 1.75` from `e1+e4` was not beaten. No Lean code was added.

Convention, matching the origin-separator checks already used in this repository: `q` is multilinear over `F2` of degree at most `d`, `P` is multilinear over `F3` of degree at most `K`, `q(0)=0`, `P(0)=1`, and `q(x)=0` implies `P(x)=0` for every nonzero Boolean `x`.

## Verified witnesses

| id | N | d | K | zeros | ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| `e1+e4` | 14 | 4 | 2 | 9544 | 1.75 |
| `e1+e4+e5` | 17 | 5 | 2 | 43912 | 1.70 |

Both use the separator `P = 1 + 2*e1 + e2` over `F3`. The same separator fails at the next arity: one bad point for `e1+e4` at `N=15`, and one bad point for `e1+e4+e5` at `N=18`. The bit-packed `F3` oracle also rejects every symmetric mask of degree at most 4 at `N=15` for `K=2`, and every symmetric mask of degree at most 5 at `N=18` for `K=2`.

## Target attacks

A ratio above `1.75` needs `N >= 18` at `(d,K)=(5,2)`, `N >= 22` at `(6,2)`, and `N >= 22` at `(4,3)`.

The unrestricted separator test found no witness in these families:

- every symmetric mask of degree at most `d`, at each listed arity that finished inside the per-script cap;
- one-bit extensions `q = a(w) + x_last * b(w)`;
- two-block sums of record seeds, with and without a cross term `e_i e_j`;
- padded record seeds with up to four extra bits;
- trace-block, Maiorana–McFarland, and bent-plus-symmetric Reed–Muller pullbacks.

`(d,K)=(7,2)` at `N=25` also had no symmetric witness. The `N=26` symmetric scan hit the 3-minute cap with no hit in the masks it finished. A candidate Golay generator failed the minimum-distance check, so no Golay pullback was accepted.

## Multi-modulus fold

Symmetric binomial weak-OR polynomials were recomputed modulo 6, 12, 18, and 30. A larger modulus makes the zero condition weaker, so the symmetric degree drops. Examples:

| N | deg mod 6 | deg mod 12 | deg mod 18 | deg mod 30 |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 2 | 1 | 1 | 1 |
| 14 | 3 | 2 | 1 | 1 |
| 24 | 3 | 3 | 2 | 1 |

The minimum-degree mod-12, mod-18, and mod-30 polynomials usually fail to reduce to a mod-6 weak-OR polynomial: some nonzero weight is `0 mod 6`. Higher-degree witnesses sometimes do fold. In the checked range, through degree 4 mod 12, degree 3 mod 18, and degree 2 mod 30, every successful fold has mod-6 degree at least the direct symmetric mod-6 degree. At `N=14,18,24` that folded degree is `3`. The fold does not undercut the Barrington–Beigel–Rudich `O(sqrt(N))` curve.

## Verifier

```
python3 -B scripts/verify_wave19c.py
```

The verifier rebuilds both standing witnesses, the two next-arity failures, and the multi-modulus table.
