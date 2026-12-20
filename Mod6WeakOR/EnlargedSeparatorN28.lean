import Mod6WeakOR.DerivativeCrossing

/-!
# A common degree-seven separator after adjoining the crossing shells

On the face xᵢ = 0 the symmetric and perturbed cubics agree. The ternary
partner 2e₂ + e₃ on 27 bits is nonzero on every required nonzero layer of
this face, including all four symmetric crossing weights. Multiplying its
separator by 1 − xᵢ takes care of the entire opposite face.
-/

open Finset

namespace Mod6Statements.EnlargedSeparatorN28

open DerivativeCrossing

abbrev Point := Fin 28 → ZMod 2

def sym : Set Point := {x | polyEval (e1e2e3 28) x = 0 ∨ Crossing x}

/-- The perturbed crossing list, expressed in total weight. On xᵢ = 1
the tail weight is 1 mod 4 precisely when the total weight is 2 mod 4. -/
def pertS16 (i : Fin 28) (x : Point) : Prop :=
  (x i = 0 ∧ ((bSupp x).card = 7 ∨ (bSupp x).card = 17 ∨ (bSupp x).card = 21)) ∨
  (x i ≠ 0 ∧ (bSupp x).card % 4 = 2)

def pert (i : Fin 28) : Set Point := {x | polyEval (perturbed i) x = 0 ∨ pertS16 i x}

def Separates (E : Set Point) {d : ℕ} (P : BoolPoly 28 d) : Prop :=
  bpEval P 0 = 1 ∧ ∀ x, x ≠ 0 → x ∈ E → bpEval P x = 0

/-- The union of both enlarged sets adds the entire xᵢ = 1 face to sym. -/
theorem union_iff (i : Fin 28) (x : Point) :
    x ∈ sym ∪ pert i ↔ x ∈ sym ∨ x i ≠ 0 := by
  by_cases hi : x i = 0
  · have heq : polyEval (perturbed i) x = polyEval (e1e2e3 28) x := by
      simp [perturbed_eval, polyEval_e1e2e3_card, mem_bSupp, hi]
    suffices sub : x ∈ pert i → x ∈ sym by
      simp [hi, or_iff_left_of_imp sub]
    rintro (hz | ⟨_, hw⟩ | ⟨hne, _⟩)
    · exact Or.inl (heq.symm.trans hz)
    · right
      unfold Crossing
      omega
    · exact absurd hi hne
  · have hp : x ∈ pert i := by
      by_cases h2 : (bSupp x).card % 4 = 2
      · exact Or.inr (Or.inr ⟨hi, h2⟩)
      left
      rw [perturbed_eval, ite_eq_left (mem_bSupp.mpr hi)]
      by_cases h4 : (bSupp x).card % 4 = 0
      · rw [ite_eq_left h4, zero_add, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
        omega
      · have ho : ((bSupp x).card : ZMod 2) = 1 :=
          zmod2_eq_one_of_ne_zero (fun h => by
            have := Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp h)
            omega)
        rw [ite_eq_right h4, ho, zmod2_add_one_one]
    simp [hp, hi]

/-- On the Boolean cube this is (1 − xᵢ)(1 − (2e₂ + e₃)²). -/
def witness (i : Fin 28) : BoolPoly 28 7 :=
  bpMul (bpOneSubVar i) (separatorOf (twoE2PlusE3 28))

lemma witness_eval (i : Fin 28) (x : Point) :
    bpEval (witness i) x = (if x i = 0 then 1 else 0) *
      (1 - eval (twoE2PlusE3 28) (bSupp x) ^ 2) := by
  rw [witness, bpEval_mul, bpEval_oneSubVar]
  exact congrArg (_ * ·) (sum_oneSubSqCoeff (twoE2PlusE3 28) (bSupp x))

theorem shared_separator (i : Fin 28) : Separates (sym ∪ pert i) (witness i) := by
  refine ⟨by simp [witness_eval, bSupp_zero, eval_empty], ?_⟩
  intro x hx h
  rw [witness_eval]
  by_cases hi : x i = 0
  · have hs := ((union_iff i x).mp h).resolve_right (not_not.mpr hi)
    have hpos : 1 ≤ (bSupp x).card := by
      obtain ⟨j, hj⟩ := exists_one_coord hx
      exact card_pos.mpr ⟨j, by simp [mem_bSupp, hj]⟩
    have hlt : bSupp x ≠ univ := fun he =>
      (mem_bSupp.mp (show i ∈ bSupp x by rw [he]; exact mem_univ _)) hi
    have hcard := card_lt_card (ssubset_univ_iff.mpr hlt)
    rw [card_univ, Fintype.card_fin] at hcard
    have hn : eval (twoE2PlusE3 28) (bSupp x) ≠ 0 := by
      intro hz
      have h9 := (eval_twoE2PlusE3_eq_zero_iff _ _).mp hz
      rcases hs with hq | hc
      · have h4 : (bSupp x).card % 4 = 0 := by
          by_contra h4
          simp [polyEval_e1e2e3_card, h4] at hq
        exact four_dvd_not_mod9_015 hpos (by omega) h4 h9
      · unfold Crossing at hc
        omega
    rw [sq, zmod3_mul_self_eq_one hn, sub_self, mul_zero]
  · rw [ite_eq_right hi, zero_mul]

/-- Define the enlargement directly by derivative degree, without a shell list. -/
def enlarged (q : Cubic 28) : Set Point :=
  {x | polyEval q x = 0 ∨
    (polyEval q x = 1 ∧ 16 ≤ CoupledEquiv.originDegree (derivPoly q x))}

/-- The same witness handles the actual derivative threshold independently
of the numerical identification of the shells. -/
theorem shared_intrinsic (i : Fin 28) :
    Separates (enlarged (e1e2e3 28) ∪ enlarged (perturbed i)) (witness i) := by
  have h := shared_separator i
  have extend (q : Cubic 28) (hz : ∀ x, polyEval q x = 0 → x ∈ sym ∪ pert i) :
      Separates (enlarged q) (witness i) := by
    have hp : OriginSep (witness i) q := by
      refine ⟨h.1, fun x hx hq => h.2 x hx (hz x ?_)⟩
      simpa [polyEval, ← bSupp_eq_quadSupport] using hq
    refine ⟨h.1, ?_⟩
    rintro x hx (hq | ⟨_, hd⟩)
    · exact h.2 x hx (hz x hq)
    · exact hard_shift_originDegree q hx hd _ hp
  refine ⟨h.1, ?_⟩
  rintro x hx (hs | ht)
  · exact (extend (e1e2e3 28) (fun _ hq => Or.inl (Or.inl hq))).2 x hx hs
  · exact (extend (perturbed i) (fun _ hq => Or.inr (Or.inl hq))).2 x hx ht

private lemma sym_zeros_in_pert (i : Fin 28) (x : Point)
    (hz : polyEval (e1e2e3 28) x = 0) : x ∈ pert i := by
  have h4 : (bSupp x).card % 4 = 0 := by
    by_contra h4
    simp [polyEval_e1e2e3_card, h4] at hz
  have he : ((bSupp x).card : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
    omega
  exact Or.inl (by simp [perturbed_eval, h4, he])

/-- The minimum is unrestricted, even if the set is specified by weight shells. -/
def ExactSeven (E : Set Point) : Prop :=
  IsLeast {d : ℕ | ∃ P : BoolPoly 28 d, Separates E P} 7

private lemma exact_of_between (i : Fin 28) (E : Set Point)
    (lo : ∀ x, polyEval (e1e2e3 28) x = 0 → x ∈ E) (hi : E ⊆ sym ∪ pert i) :
    ExactSeven E := by
  have h := shared_separator i
  refine ⟨⟨witness i, h.1, fun x hx he => h.2 x hx (hi he)⟩, ?_⟩
  rintro d ⟨P, hp⟩
  apply e1e2e3_separator_degree_ge_seven P
  refine ⟨hp.1, fun x hx hq => hp.2 x hx (lo x ?_)⟩
  simpa [polyEval, ← bSupp_eq_quadSupport] using hq

theorem sym_exact : ExactSeven sym :=
  exact_of_between 0 sym (fun _ h => Or.inl h) Set.subset_union_left

theorem pert_exact (i : Fin 28) : ExactSeven (pert i) :=
  exact_of_between i (pert i) (sym_zeros_in_pert i) Set.subset_union_right

theorem union_exact (i : Fin 28) : ExactSeven (sym ∪ pert i) :=
  exact_of_between i _ (fun _ h => Or.inl (Or.inl h)) (Set.Subset.rfl)

/-- No measure on even the union can have nonzero origin mass and annihilate
every squarefree monomial through degree seven. No invariance is assumed. -/
theorem no_pointed_dual (i : Fin 28) (μ : Point → ZMod 3)
    (hs : ∀ x, μ x ≠ 0 → x ∈ sym ∪ pert i)
    (hm : OriginSeparator.Annihilates μ 7) : μ 0 = 0 := by
  have h := shared_separator i
  have hsum : ∑ x, μ x * bpEval (witness i) x = 0 :=
    OriginSeparator.sum_eval μ (witness i).coeff (witness i).deg_le (fun T hT _ => hm T hT)
  rw [sum_eq_single_of_mem 0 (mem_univ _), h.1, mul_one] at hsum
  · exact hsum
  intro x _ hx
  by_cases hz : μ x = 0
  · rw [hz, zero_mul]
  · rw [h.2 x hx (hs x hz), mul_zero]

end Mod6Statements.EnlargedSeparatorN28
