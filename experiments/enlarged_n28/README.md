# Adjoining every degree-16 crossing at N = 28

**Option 1 gives KILL for both families.** Write E(q) = Z(q) ∪ S₁₆(q),
where S₁₆ contains the positive shifts of derivative origin degree at least
16. The unrestricted F₃ origin degree of each E(q) is **exactly 7**. Even
the union of the two enlarged sets has degree 7. Round 2 requires a lower
bound of 8, so it was not run.

| Family | Z(q) | S₁₆(q) | E(q), including 0 | Verdict |
|---|---:|---:|---:|---|
| e₁ + e₂ + e₃ | 67,100,672 | 45,316,440 | 112,417,112 | KILL |
| e₁ + e₂ + e₃ + x₀ Σᵢ xᵢ | 134,209,536 | 43,178,853 | 177,388,389 | KILL |

## A single explicit separator

Write b = x₀ and let t be the weight of the other 27 bits. For the binary
cubics use F₂. All separator coefficients and values below are in F₃.

* On b = 1 the perturbed cubic is positive exactly at t ≡ 1 mod 4.
  Every one of these classes is in its S₁₆, so its enlarged set contains
  this entire face.
* On b = 0 the two cubics agree. Both vanish at t ≡ 0 mod 4. The symmetric
  crossing weights are 7, 11, 17, 21. The perturbed list on this face is
  7, 17, 21.

Thus the union contains 190,426,284 points. It consists of the b = 1 face
and the b = 0 layers at weights 0, 4, 7, 8, 11, 12, 16, 17, 20, 21, 24.
With eⱼ on the 27 tail variables and e₀ = 1, use

```
P = (1 − b) (1 − (2e₂ + e₃)²)
  = (1 − b) (1 + 2e₂ + 2e₃ + 2e₅ + e₆).
```

The equality is on Boolean inputs. The degree-seven coefficients of b e₆
are all 2. The polynomial is 1 at zero and vanishes on the whole b = 1 face.
On b = 0 its support is precisely t ≡ 0, 1, 5 mod 9, by the residue test
for 2e₂ + e₃ in [Deg3SymKill.lean](../../Mod6WeakOR/Deg3SymKill.lean).
Among the required weights only zero has one of those residues.

There is also a fully permutation-invariant separator for the symmetric case.
Here the elementary symmetric polynomials use all 28 bits.

```
P_sym = 1 + 2e₁ + e₂ + 2e₃ + e₄ + e₅ + e₆ + 2e₇.
```

The lower bound of 7 follows from the seven disjoint four-block cube in
Z(q_sym). It also lies in Z(q_pert) because total parity is zero there.

## Why the dual cannot exist

For any μ supported on the combined set, the pairing Σₓ μ(x)P(x) equals
μ(0). If the squarefree moments through degree 7 vanish, expansion of P
makes that same pairing zero. This argument applies to all 1,683,218
monomials through degree 7, including the constant, and needs no symmetry
assumption on μ.

[EnlargedSeparatorN28.lean](../../Mod6WeakOR/EnlargedSeparatorN28.lean)
proves the common certificate, the three exact degrees and the impossibility
of the pointed dual. It also proves `shared_intrinsic` using the derivative
degree definition of S₁₆ directly. Indeed, once P separates Z(q), the
active-shift reduction forces P to vanish at every crossing. This latter
argument is independent of the numerical shell classification.

## Independent replay

```sh
python3 -B experiments/enlarged_n28/verify.py
lake build
lake env lean Mod6WeakOR/Axioms.lean
```

[verify.py](verify.py) reads the two N = 28 base coefficient arrays from
[PR #36](../exact_derivatives/certificates.jsonl) and its
[degree table](../exact_derivatives/degrees.tsv). It imports no search
or previous verification code. It checks the positive classes, their
multiplicities and the exact crossing lists before evaluating the two
witnesses. Each elementary symmetric polynomial eⱼ evaluates as C(t,j)
on a tail of weight t. The 29 symmetric shells and 56 distinguished-bit
profiles each account for all 2²⁸ inputs, with no sampling or division by
orbit size. The checker also compares the common coefficient expansion
to the factored formula on every profile.

Both checks give zero violations. Changing the coefficient of e₇ to 1
preserves normalization and degree but fails at weight 7 in each case.
The altered symmetric witness fails on 56,188,080 required points and
the altered common witness on 49,164,948 points of the union.
