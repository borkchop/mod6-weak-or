import Mod6WeakOR.DerivativeBlockLower

open Finset

namespace Mod6Statements

/-!
# Enlarging the vanishing set by hard derivative shifts

A degree-`K` separator `P` of `q` produces, at every positive shift `a`
with `P(a) ≠ 0`, a separator of the normalized derivative of degree at
most `2K+1`. Consequently `P` vanishes at every positive shift whose
derivative admits no separator of degree `2K+1`.

The same finite-difference argument that bounds a separator on a
disjoint zero cube applies to an arbitrary vanishing set: if `P(0) ≠ 0`
and `P` vanishes on every nonempty subset sum of `m` disjoint blocks,
then `m ≤ deg P`. Adjoining the hard shifts therefore enlarges the set
on which every separator is forced to vanish. A disjoint cube of
dimension `K+1` inside that enlarged set would contradict degree `K`.
-/

/-- If `P(a) ≠ 0` at a positive shift, the normalized derivative has a
separator of degree at most `2K+1`. -/
theorem shift_separator_of_nonzero {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K)
    (hsep : F3Sep P q) {a : Fin N → ZMod 2}
    (ha : polyEval q a = 1) (hPa : bpEval P a ≠ 0) :
    ∃ i : Fin N, F3Sep (shiftSeparator P a i) (derivPoly q a) := by
  classical
  have ha0 : a ≠ 0 := by
    intro h
    have : polyEval q a = 0 := by simpa [h] using polyEval_zero q
    exact zero_ne_one (this.symm.trans ha)
  obtain ⟨i, hi⟩ := exists_one_coord ha0
  refine ⟨i, ?_, ?_⟩
  · have hG := bpEval_shiftSeparator P a i 0
    simp only [zero_add] at hG
    have hfac : bpEval (bpOneSubVar i) 0 = 1 := by simp [bpEval_oneSubVar]
    rw [hG, hfac, mul_one]
    exact mul_ne_zero hsep.1 hPa
  · intro x hx hQx
    rw [bpEval_shiftSeparator, bpEval_oneSubVar]
    have hpoly := polyEval_derivPoly q a x
    rw [hQx, ha] at hpoly
    have hdiff : polyEval q (x + a) + polyEval q x = 1 := by
      have hcancel : ∀ b : ZMod 2, b + 1 = 0 → b = 1 := by decide
      exact hcancel _ hpoly.symm
    by_cases hxa : x = a
    · simp [hxa, hi]
    · have hxa0 : x + a ≠ 0 := by
        intro h
        apply hxa
        have hdouble : ∀ c : ZMod 2, c + c = 0 := by decide
        have hback : (x + a) + a = x := by
          funext j
          rw [add_assoc]
          simp [hdouble (a j)]
        rw [← hback, h, zero_add]
      have hsplit : polyEval q x = 0 ∨ polyEval q (x + a) = 0 := by
        have hbit : ∀ u v : ZMod 2, u + v = 1 → u = 0 ∨ v = 0 := by decide
        exact hbit _ _ (by rw [add_comm]; exact hdiff)
      rcases hsplit with hq0 | hqa0
      · have hP : bpEval P x = 0 := hsep.2 x hx hq0
        simp [hP]
      · have hP : bpEval P (x + a) = 0 := hsep.2 _ hxa0 hqa0
        simp [hP]

/-- Every degree-`K` separator vanishes at a positive shift whose
normalized derivative has no separator of degree `2K+1`. -/
theorem hard_shift_vanishes {N d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K)
    (hsep : F3Sep P q) {a : Fin N → ZMod 2}
    (ha : polyEval q a = 1)
    (hhard : ∀ G : BoolPoly N (2 * K + 1), ¬ F3Sep G (derivPoly q a)) :
    bpEval P a = 0 := by
  by_contra hPa
  obtain ⟨i, hG⟩ := shift_separator_of_nonzero q P hsep ha hPa
  exact hhard _ hG

/-- Finite-difference bound on an arbitrary vanishing set. If `P` is
nonzero at the origin and vanishes on every nonempty subset sum of `m`
disjointly supported nonzero blocks, then `m ≤ deg P`. -/
theorem disjoint_vanishing_subcube_degree_ge {N m d : ℕ}
    (v : Fin m → Fin N → ZMod 2)
    (_hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (P : BoolPoly N d) (h0 : bpEval P 0 ≠ 0)
    (hvan : ∀ T : Finset (Fin m), T.Nonempty → bpEval P (blockSum v T) = 0) :
    m ≤ d := by
  classical
  by_contra hlt
  have hd : d < m := Nat.lt_of_not_ge hlt
  let mobiusSum := ∑ T : Finset (Fin m),
    (-1 : ZMod 3) ^ (m - T.card) * bpEval P (blockSum v T)
  have hval : mobiusSum = (-1) ^ m * bpEval P 0 := by
    unfold mobiusSum
    rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin m)) (Finset.mem_univ _)]
    · simp [blockSum]
    · intro T _ hne
      have hTn : T.Nonempty := Finset.nonempty_of_ne_empty hne
      have hP : bpEval P (blockSum v T) = 0 := hvan T hTn
      simp [hP]
  have hzeroMob : mobiusSum = 0 := by
    dsimp [mobiusSum]
    rw [block_mobius_eq P v hdisj]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : supportCovered v s ∧ blocksOf v s = Finset.univ
    · rw [ite_eq_left hs]
      have hcard : m ≤ s.card := by
        have hle := blocksOf_card_le v hdisj s
        simpa [hs.2, Finset.card_univ, Fintype.card_fin] using hle
      exact P.deg_le s (by omega)
    · rw [ite_eq_right hs]
  have hne : ((-1 : ZMod 3) ^ m * bpEval P 0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) h0
  exact hne (hval.symm.trans hzeroMob)

/-- Degree contradiction from a forced disjoint cube. The hypothesis
`hvan` is the output of `hard_shift_vanishes` together with the original
zero set of `q`. -/
theorem separator_degree_ge_of_forced_cube {N m K : ℕ}
    (v : Fin m → Fin N → ZMod 2)
    (_hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (P : BoolPoly N K) (h0 : bpEval P 0 ≠ 0)
    (hvan : ∀ T : Finset (Fin m), T.Nonempty → bpEval P (blockSum v T) = 0) :
    m ≤ K :=
  disjoint_vanishing_subcube_degree_ge v _hv hdisj P h0 hvan

end Mod6Statements
