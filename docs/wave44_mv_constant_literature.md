# Matching-vector constant: literature check (Row 3)

Question: in one normalization, is the repository's `c = 0.475` above every
published value, or below prior art?

## Normalization

```
|F| = exp( (c − o(1)) (log n)^2 / log log n ),   F ⊂ Z_6^n an MV family.
```

Dvir–Gopalan–Yekhanin, *Matching Vector Codes* (FOCS 2010), Lemma 11 and its
appendix proof (Corollary 38, Lemma 36) give the published pipeline: a
symmetric polynomial of degree `< D` over `Z_6` that is `0` at weight `w` and
nonzero at every weight `< w` yields an MV family of size `C(h, w)` in
dimension `n = C(h, ≤ D)`, for any `h ≥ w`. A weak-OR covering pair nonzero on
`[1, W]` gives such a polynomial with `w = W` (substitute `s → w − s`; by
Vandermonde, `binom(w − s, k)` is an integer combination of `binom(s, i)`,
`i ≤ k`, so degree is preserved).

Write `W + 1 = λ (D2)(D3)`, where `D2 = d2 + 1` and `D3 = d3 + 1`, with `D2 ≈ D3 ≈ D`. Take `h = D^a`.
Then `log n ≈ (a − 1) D ln D`, `log log n ≈ ln D`, `log |F| ≈ λ (a − 2) D^2 ln D`, so

```
c = λ (a − 2) / (a − 1)^2,   maximized at a = 3:   c = λ / 4.
```

This confirms the repository's `c = λ/4` (derived here independently from the
DGY lemma). The balance `D2 ≈ D3` holds only along a subsequence of
dimensions (powers of 2 vs powers of 3), so every value below is "along a
sequence".

## Values in that normalization

| Source | Construction | λ | c | Printed by the authors? |
|---|---|---:|---:|---|
| BBR 1994 → Grolmusz 2000 / DGY 2010 Lemma 11 | `f_i` of degree `p_i^{e_i} − 1` (Gopalan 2006, Thm 2.16), cover `2^a 3^b − 1` | 1 | 1/4 | No explicit `c` in Grolmusz or DGY (both write `exp(c (log n)^2 / log log n)` with an unspecified constant). Dvir's lecture notes state `C = 1/81` in a cruder form. |
| Bhowmick–Lovett 2014, Appendix A, Thm A.1 | degree `max_i 2 p_i^{e_i − 1}` via `z1^2 − q z2^2` (`z1^2 + z1 z2 + z2^2` at `p = 2`) | 3/2 | 3/8 | No. BL state only the degree bound `2⌈n^{1/r}⌉`. `3/8` is this conversion. |
| Repository, `QuotientMVLift.liftFamily` | degrees `(2^i − 1, 10·3^j − 1)` cover `19·2^i·3^j − 1` | 19/10 | 19/40 = 0.475 | Lean core on branch `claude/muse-quotient-mv-breaker`; the `λ → c` conversion is not formalized. |
| Repository, pure ternary seeds + the same doubling/tripling lifts | seed degree `3^b`, cover `2·3^b`; λ = 2 − 1/(3^b + 1) | → 2 (from below) | → 1/2 (from below) | Only b = 3 (which gives 19/10) is in Lean. b = 2..5 are checked numerically (`verify_seeds_lifts.py` on the quotient-MV branch). Cloud PRs #174 (λ = 4375/2188, b = 7) and #178 (λ = 1.998630, degree 729) are further members of this known family. wave33b proves `λ < 2` for symmetric pairs, so `c < 1/2` on this route. |

## Verdict

* `c = 0.475` is **above** every published-route value found: `1/4`
  (BBR/Grolmusz/DGY) and `3/8` (implied by BL14 Appendix A, not printed by
  them). It is not below prior art.
* The phrase "the Grolmusz value 1/2" in `docs/wave33b_lambda_barrier.md`
  (line 151) is wrong. `1/2` is the limit of the repository's own seed route,
  not a published value. That line should say so.
* Strongest supported statement: the repository's lifted seed family gives
  `c` arbitrarily close to `1/2` from below (19/40 Lean-checked at the seed
  level, larger seeds numerical). That is a constant improvement inside the
  DGY pipeline. It is **not** `c > 1/2` and does not break the `λ < 2`
  barrier.
* Honest framing: *"In the Grolmusz–DGY matching-vector pipeline, the
  exponent constant improves from 1/4 (3/8 implied by Bhowmick–Lovett 2014)
  to 19/40, along a sequence of dimensions. The covering family is
  Lean-checked; the conversion to `c` is a written argument."* It is a
  constant improvement inside a known pipeline, and the same pipeline is
  capped at `c < 1/2` by the repository's own `λ < 2` theorem.

## Caveats

* Bhatnagar–Gopalan–Lipton (JCSS 2006, doi:10.1016/j.jcss.2005.06.007; ECCC
  TR03-047) could not be read in full, because ECCC was down on two attempts.
  Its abstract proves an equivalence between symmetric polynomials over `Z_m`
  and simultaneous communication protocols, and uses it for linear degree
  lower bounds for weakly representing `Mod_r`. It gives no OR construction
  that could beat these constants, but the full text is unread.
* Kutin (2002, CPC 11(5)) is closed access. Its abstract (Frankl-type set
  systems plus BBR polynomials) matches the λ = 1, c = 1/4 baseline.
* The sequence that matters for c is the lifted family. The `λ` of a bare
  pure-ternary seed (d2 = 0) does not convert to `c` by itself; `c = λ/4`
  needs the balanced lift D2 ≈ D3.
* The pure mod-3 seed (degree `n/2` covering `n`) is classical (degree
  `n/(p−1)` is optimal for one prime). Novelty is in the composite lift.
* No search can prove absence. An expert in matching-vector codes should
  confirm that no later paper optimized the constant.

## Sources

* Bhowmick, Lovett, *Nonclassical polynomials as a barrier to polynomial lower bounds*, [arXiv:1412.4719](https://arxiv.org/abs/1412.4719), Appendix A.
* Dvir, Gopalan, Yekhanin, *Matching Vector Codes*, [PDF](https://www.cs.princeton.edu/~zdvir/papers/DvirGopalanYekhanin10.pdf), Lemmas 11–13, 36–37, Corollary 38.
* Dvir, LDC lecture notes 5, [PDF](https://www.cs.princeton.edu/~zdvir/LDCnotes/LDC5.pdf), Theorem 5.3.
* Bhowmick, Dvir, Lovett, *New bounds for matching vector families*, [arXiv:1204.1367](https://arxiv.org/abs/1204.1367).
* Bhatnagar, Gopalan, Lipton, ECCC [TR03-047](https://eccc.weizmann.ac.il/report/2003/047) (abstract only).
* Grolmusz, *Superpolynomial size set-systems with restricted intersections mod 6 and explicit Ramsey graphs*, Combinatorica 20 (2000) (not read directly; cited via DGY).
