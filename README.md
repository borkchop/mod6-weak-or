# mod6-weak-or

Lean 4 formalizations of results on mod-6 weak-OR pairs.

Authors: Daniel M. Borkhus

## Setting

A weak-OR pair consists of a polynomial `q` over `Z/2` of degree at most `d`
and a polynomial `F` over `Z/3` of degree at most `d`, both multilinear with
zero constant term, such that no nonempty subset of the points is a common
zero of `q` and `F`. The largest number of points in such a pair is tied to
the degree of representing the OR function by polynomials modulo 6.

That degree lies between `Omega(log n)` (Tardos and Barrington, 1998) and
`O(sqrt n)` (Barrington, Beigel and Rudich, 1994). Closing this gap is open.

## Main results

All theorems below are in the namespace `Mod6Statements`.

* `qLinear_card_le`: a weak-OR pair (`q` over `Z/2`, `F` over `Z/3`, both of
  degree at most `d`, no nonempty common zero) in which `q` is linear has at
  most `6d + 1` points.
* `qLinear_zeroCoeff_card_le` and `qLinear_oneCoeff_card_le`: the two halves
  of that bound. The points where the linear coefficient of `q` is `0` number
  at most `2d`, and the points where it is `1` number at most `4d + 1`.
* `evenCubeOriginIndicator_degree_ge`: any multilinear representation over
  `Z/3` of the origin indicator on the even-weight cube in `m` variables has
  degree at least `floor(m / 2)`.
* `countVector_reduction`: if the points are partitioned into swap classes
  for both `q` and `F`, then the evaluations of `q` and `F` on a subset depend
  only on how many points the subset takes from each class.
* `class_size_cap`: no swap class of a weak-OR pair has size
  `L(a, b) = lcm(P2(a), P3(b))`, where `P2(a)` is the least power of 2 greater
  than `a` and `P3(b)` is the least power of 3 greater than `b`.
* `cube_lemma_P2` and `cube_lemma_P3`: at most `2b` swap classes of a
  weak-OR pair have size at least `P2(a)`, and at most `a` swap classes
  have size at least `P3(b)`.
* `base_N_zero_left` and `base_N_zero_right`: if `q` has degree `0`, a
  weak-OR pair on `n` points has `n <= 2b`; if `F` has degree `0`, it has
  `n <= a`.

## Files

* `Mod6WeakOR/Basic.lean`: definitions (`Poly`, `eval`, `WeakORPair`,
  `SwapInvariant`, `IsClassPartition`, `nextPow`, `L`).
* `Mod6WeakOR/CountVector.lean`: helper lemmas and `countVector_reduction`.
* `Mod6WeakOR/ClassCap.lean`: `class_size_cap`.
* `Mod6WeakOR/EvenCube.lean`: `IsLinear`,
  `RepresentsEvenCubeOriginIndicator`, the indicator degree lemmas and
  `evenCubeOriginIndicator_degree_ge`.
* `Mod6WeakOR/CubeLemmas.lean`: helper lemmas, `cube_lemma_P2`,
  `cube_lemma_P3`, `base_N_zero_left` and `base_N_zero_right`.
* `Mod6WeakOR/QLinear.lean`: the coefficients of `1 - F^2` and the three
  q-linear theorems.
* `Mod6WeakOR/Axioms.lean`: prints the axioms used by the ten theorems.

## Build

Requires [elan](https://github.com/leanprover/elan). The Lean toolchain is
pinned in `lean-toolchain`.

```
lake exe cache get
lake build
```

## Pinned versions

* Lean: `leanprover/lean4:v4.37.0`
* Mathlib: tag `v4.37.0`, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
  (see `lake-manifest.json`)

## Axiom check

```
lake env lean Mod6WeakOR/Axioms.lean
```

Expected output, one line per theorem:

```
'Mod6Statements.countVector_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.class_size_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.evenCubeOriginIndicator_degree_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.qLinear_zeroCoeff_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.qLinear_oneCoeff_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.qLinear_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.cube_lemma_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.cube_lemma_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.base_N_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mod6Statements.base_N_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The sources contain no `sorry` or `native_decide`.

## License

Apache License 2.0. See `LICENSE`.
