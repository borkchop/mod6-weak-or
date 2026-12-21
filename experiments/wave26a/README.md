# Wave 26A: nested CRT tensor-composition and non-symmetric trees

**Verdict: no `o(sqrt N)` family, and no new finite record.** Nested
composition of the degree-2 pairing gadgets is real and fully verified, but
every closed iteration either raises degree linearly or stops because the
gadget outputs leave the Boolean alphabet. The standing records remain
`d=2: N=10`, `d=3: N=27`, `d=4: N=36`, `d=5: N=53`, `d=6: N=66`,
`d=7: N=77`, `d=8: N=84`. The improved symmetric BBR envelope of Wave 23B
is still `Theta(sqrt N)`.

No Lean file was added.

## What was tried

Barrington–Beigel–Rudich represent OR modulo 6 by a polynomial that vanishes
only at the origin. Wave 23B already improved the symmetric constant to
about `0.816 sqrt(N)` without changing the exponent. This wave asked whether
nesting the non-symmetric degree-2 pairing

```
P = sum_i x_i + 5 sum_i x_i x_{N-1-i}
```

or replacing block sums by trees, matchings, or circulants can make
`N(d) = omega(d^2)`.

The pairing is a weak-OR polynomial of degree 2 for every `N <= 10`, and it
fails at `N=11`. On two bits it is the Boolean OR

```
x + y + 5xy  in  {0,1}.
```

On ten bits it hits every residue in `{1,2,3,4,5}`.

## Combiner obstruction

A nested construction needs a combiner `C` such that `C(g_1,...,g_k) = 0`
only when every gadget output `g_i` is 0.

* Multilinear substitution of the ten-bit pairing into itself fails. Two
  blocks with residues `(2,2)` already give outer value 0.
* On the full residue alphabet `{0,1,2,3,4,5}` there is **no** multilinear
  degree-2 combiner of two inputs. Exhaustive search of all `6^3`
  coefficient triples finds none.
* The square combiner

  ```
  C(u,v) = u^2 + 5 v^2 + u v
  ```

  *does* vanish on `Z/6 x Z/6` only at `(0,0)`. It therefore composes any
  two weak-OR gadgets. After Boolean reduction the square of a degree-`d`
  gadget has degree `2d`, so each binary nesting doubles both `N` and `d`.
* For three inputs, every combiner whose monomials have substitution degree
  at most 4 was enumerated: `6^9 = 10,077,696` coefficient tuples, **zero**
  hits on the full alphabet. A local search found a valid three-input
  combiner of substitution degree 8, for example

  ```
  C = u^2 + v^2 + w^2 + 3(u^2 v^2 + u^2 w^2 + v^2 w^2) + uvw.
  ```

  Three degree-2 gadgets then produce degree 8, not degree 4.

Boolean pair gadgets avoid the residue problem, because each pair outputs
`{0,1}`. Ten pair-ORs feed the outer ten-bit pairing and give a verified
degree-4 weak-OR on `N=20`. That is below the standing `d=4` record `N=36`.
The outer pairing is not Boolean, so the tree cannot be iterated without
returning to the square combiner.

A `{0,1}`-valued mod-6 representation of OR is an exact representation, and
its reduction modulo 2 is OR over `F_2`, which needs degree `N`. Low-degree
gadgets on more than two bits therefore cannot keep Boolean outputs.

## Verified nested witnesses, all below the records

| construction | N | degree | standing record at that degree |
|---|---:|---:|---:|
| TB pairing | 10 | 2 | 10 |
| Boolean pair tree, outer TB | 20 | 4 | 36 |
| two TB-10 gadgets + square combiner | 20 | 4 | 36 |
| linear `N=5` sum, square-combined twice | 20 | 4 | 36 |
| two nested `N=20` gadgets + square combiner | 40 | 8 | 84 |
| `N=20` nested gadget square-combined with TB-4 | 24 | 8 | 84 |

The `N=20` rows were checked on all `2^20` inputs. The `N=40` degree comes
from sparse polynomial multiplication of the composed monomials. The `N=24`
row was checked on all `2^24` inputs.

Iterating the square combiner from the ten-bit pairing therefore produces
the scalable non-symmetric family

```
N = 10 * 2^L,    d = 2^{L+1} = N/5.
```

The degree is linear in `N`, which is worse than `sqrt(N)`.

## Alternating modulus trees

A coarse tree that takes block-weight parity modulo 2 and the sum of block
weights modulo 3 is weak-OR only in tiny cases such as two blocks of size 2.
Larger blocks leave a nonempty common zero. This does not compete with the
BBR period construction.

## Finite hunts

Degree 3 at `N=28`:

* path, star, alternating matching, TB-plus-cubic, and nested TB links all
  have a nonempty common zero;
* 338 circulant variants, no witness; the longest run before a common zero
  checked 63 inputs;
* 400 random sparse cubics, no witness.

Degree 4 at `N=37`:

* the symmetric seed `q = e1+e2+e3+e4`, `F = e2+e3+e4` works at `N=36` and
  fails at `N=37`;
* every two-block partition of 37 was searched exhaustively over the
  degree-`<= 4` two-block monomial basis. All 18 partitions are UNSAT. The
  same search recovers a witness at `N=36`.

Wave 5F already recorded that two-block degree 3 is impossible at `N=28`.
Codex recorded that all 378 four-block symmetric profiles at `d=4`, `N=37`
are UNSAT. The two-block exhaustion above is the unrestricted two-block
statement for that wall.

## Replay

Each command is capped at 180 seconds.

```
gcc -O3 -std=c11 -o /tmp/wave26a_verify experiments/wave26a/verify.c
/tmp/wave26a_verify
gcc -O3 -std=c11 -o /tmp/wave26a_combiner experiments/wave26a/combiner.c
/tmp/wave26a_combiner
gcc -O3 -std=c11 -o /tmp/wave26a_compose experiments/wave26a/compose.c
/tmp/wave26a_compose
gcc -O3 -std=c11 -o /tmp/wave26a_trees experiments/wave26a/trees.c
/tmp/wave26a_trees
gcc -O3 -std=c11 -o /tmp/wave26a_hunt experiments/wave26a/hunt.c
/tmp/wave26a_hunt
```

The standalone verifier prints

```
SUMMARY VERIFIED 16
SUMMARY TAMPER_REJECTED 15/15
SUMMARY FAIL 0
```

Stored logs: `verify.out`, `combiner.out`, `compose.out`, `trees.out`,
`hunt.out`.
