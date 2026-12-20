import Mod6WeakOR.UnrestrictedDerivativeN28
import Mod6WeakOR.ActiveShiftReduction
import Mod6WeakOR.SliceCombination

/-!
# Crossing the degree-15 derivative threshold

On a shift of weight 7 or 11, put a polynomial on the shift support A
supported in residues 0,3 mod 4, and one on its complement B supported in
residues 0,1. Their product H has degree at most 12 and H(0) = 1. Its
support lies in the derivative zeros. Thus H times *any* separator is a
nonzero multiple of the point mass at zero. Complementing the shift gives
the same derivative. The four small coefficient tables are checked here
by kernel reduction, independently of the search code.
-/

open Finset

namespace Mod6Statements
namespace DerivativeCrossing

variable {N : ℕ}

private def elem (A : Finset (Fin N)) (k : ℕ) : BoolPoly N k where
  coeff s := if s ⊆ A ∧ s.card = k then 1 else 0
  deg_le _ hs := ite_eq_right (fun h => (ne_of_gt hs) h.2)

private lemma elem_eval (A : Finset (Fin N)) (k : ℕ) (x : Fin N → ZMod 2) :
    bpEval (elem A k) x = (((bSupp x ∩ A).card.choose k : ℕ) : ZMod 3) := by
  unfold bpEval elem
  simp only [sum_boole]
  have he : (bSupp x).powerset.filter (fun s => s ⊆ A ∧ s.card = k) =
      powersetCard k (bSupp x ∩ A) := by
    ext s
    simp [subset_inter_iff, and_assoc]
  rw [he, card_powersetCard]

-- A triple (i,j,c) contributes c e_i(X) e_j(Y).
private abbrev Terms := List (ℕ × ℕ × ℕ)

private def table (d : ℕ) (X Y : Finset (Fin N)) : Terms → BoolPoly N d
  | [] => bpZero
  | (i,j,c) :: ts =>
    if h : i + j ≤ d then
      let p := bpScale (c : ZMod 3) (bpMul (elem X i) (elem Y j))
      bpAdd ⟨p.coeff, fun s hs => p.deg_le s (lt_of_le_of_lt h hs)⟩ (table d X Y ts)
    else table d X Y ts

private def bin (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private def value (d u v : ℕ) : Terms → ℕ
  | [] => 0
  | (i,j,c) :: ts =>
    if i + j ≤ d then c * (bin u i * bin v j) + value d u v ts else value d u v ts

private lemma table_eval (d : ℕ) (X Y : Finset (Fin N)) (x : Fin N → ZMod 2) (ts : Terms) :
    bpEval (table d X Y ts) x =
      (value d (bSupp x ∩ X).card (bSupp x ∩ Y).card ts : ZMod 3) := by
  induction ts with
  | nil => simp [table, value, bpEval_zero_poly]
  | cons t ts ih =>
    rcases t with ⟨i,j,c⟩
    by_cases h : i + j ≤ d
    · rw [table, dite_eq_left h, value, ite_eq_left h, bpEval_add, ih]
      change bpEval (bpScale (c : ZMod 3) (bpMul (elem X i) (elem Y j))) x + _ = _
      rw [bpEval_scale, bpEval_mul, elem_eval, elem_eval]
      simp only [bin, Nat.choose_eq_descFactorial_div_factorial, Nat.cast_add, Nat.cast_mul]
    · rw [table, dite_eq_right h, value, ite_eq_right h, ih]

private def Supported (A : Finset (Fin N)) (d r : ℕ) : Prop :=
  ∃ P : BoolPoly N d, bpEval P 0 = 1 ∧ ∀ x, bpEval P x ≠ 0 →
    (bSupp x ∩ A).card % 4 = 0 ∨ (bSupp x ∩ A).card % 4 = r

private lemma supported_of_table (A : Finset (Fin N)) {m n : ℕ} (ha : A.card = m + n)
    (d r : ℕ) (ts : Terms) (h0 : (value d 0 0 ts : ZMod 3) = 1)
    (h : ∀ i : Fin (m+1), ∀ j : Fin (n+1), (value d i j ts : ZMod 3) ≠ 0 →
      (i.val + j.val) % 4 = 0 ∨ (i.val + j.val) % 4 = r) :
    Supported A d r := by
  obtain ⟨X, hx, hX⟩ := exists_subset_card_eq (show m ≤ A.card by omega)
  have hY : (A \ X).card = n := by rw [card_sdiff_of_subset hx]; omega
  refine ⟨table d X (A \ X) ts, by simpa [table_eval, bSupp_zero] using h0, ?_⟩
  intro x hne
  rw [table_eval] at hne
  have hi := card_le_card (inter_subset_right (s₁ := bSupp x) (s₂ := X))
  have hj := card_le_card (inter_subset_right (s₁ := bSupp x) (s₂ := A \ X))
  have hs := card_inter_add_card_sdiff (bSupp x ∩ A) X
  rw [inter_assoc, inter_eq_right.mpr hx, inter_sdiff_assoc] at hs
  rw [← hs]
  rw [hX] at hi
  rw [hY] at hj
  exact h ⟨_, Nat.lt_succ_of_le hi⟩ ⟨_, Nat.lt_succ_of_le hj⟩ hne

private def left7 : Terms :=
  [(0,0,1), (0,1,2), (1,0,2), (0,2,1), (1,1,1), (2,0,1), (1,2,2), (2,1,2)]

private def left11 : Terms :=
  [(0,0,1), (0,1,2), (1,0,2), (0,2,1), (1,1,1), (2,0,1),
   (0,3,2), (0,4,2), (1,3,2), (0,6,1)]

private def right17 : Terms :=
  [(0,0,1), (0,1,2), (0,2,1), (0,3,2), (0,4,2), (0,6,1)]

private def right21 : Terms :=
  [(0,0,1), (0,1,2), (1,0,2), (0,2,1), (1,1,1), (2,0,1),
   (0,3,2), (1,2,2), (2,1,2), (3,0,2), (0,4,2), (1,3,1),
   (2,2,1), (3,1,1), (1,4,1), (2,3,2), (3,2,2), (0,6,1),
   (2,4,2), (3,3,1), (1,6,2), (3,4,1), (2,6,1), (3,6,2)]

set_option maxHeartbeats 2000000 in
private lemma factors (A : Finset (Fin 28)) (ha : A.card = 7 ∨ A.card = 11) :
    ∃ d e, d + e = 12 ∧ Supported A d 3 ∧ Supported Aᶜ e 1 := by
  have hc : Aᶜ.card = 28 - A.card := by rw [card_compl, Fintype.card_fin]
  rcases ha with ha | ha
  · refine ⟨3, 9, rfl, ?_, ?_⟩
    · exact supported_of_table (m := 2) (n := 5) A ha 3 3 left7
        (by decide +kernel) (by decide +kernel)
    · exact supported_of_table (m := 4) (n := 17) Aᶜ (by omega) 9 1 right21
        (by decide +kernel) (by decide +kernel)
  · refine ⟨6, 6, rfl, ?_, ?_⟩
    · exact supported_of_table (m := 3) (n := 8) A ha 6 3 left11
        (by decide +kernel) (by decide +kernel)
    · exact supported_of_table (m := 0) (n := 17) Aᶜ (by omega) 6 1 right17
        (by decide +kernel) (by decide +kernel)

private lemma shift_card (x a : Fin N → ZMod 2) :
    (bSupp (x+a)).card + 2 * (bSupp x ∩ bSupp a).card =
      (bSupp x).card + (bSupp a).card := by
  have hs : bSupp (x+a) = (bSupp x \ bSupp a) ∪ (bSupp a \ bSupp x) := by
    ext i
    simp only [mem_bSupp, Pi.add_apply, mem_union, mem_sdiff, not_not]
    exact (by decide : ∀ u v : ZMod 2, u + v ≠ 0 ↔
      u ≠ 0 ∧ v = 0 ∨ v ≠ 0 ∧ u = 0) _ _
  have hd : Disjoint (bSupp x \ bSupp a) (bSupp a \ bSupp x) :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1)
  rw [hs, card_union_of_disjoint hd]
  have h := card_inter_add_card_sdiff (bSupp x) (bSupp a)
  have h' := card_inter_add_card_sdiff (bSupp a) (bSupp x)
  rw [inter_comm] at h'
  omega

private lemma zero_on_support (A : Finset (Fin 28)) (ha : A.card = 7 ∨ A.card = 11)
    (a : Fin 28 → ZMod 2) (hs : bSupp a = A ∨ bSupp a = Aᶜ)
    (x : Fin 28 → ZMod 2)
    (hu : (bSupp x ∩ A).card % 4 = 0 ∨ (bSupp x ∩ A).card % 4 = 3)
    (hv : (bSupp x ∩ Aᶜ).card % 4 = 0 ∨ (bSupp x ∩ Aᶜ).card % 4 = 1) :
    polyEval (derivPoly (e1e2e3 28) a) x = 0 := by
  have hp := card_inter_add_card_sdiff (bSupp x) A
  rw [sdiff_eq_inter_compl] at hp
  have hc : Aᶜ.card = 28 - A.card := by rw [card_compl, Fintype.card_fin]
  have ht := shift_card x a
  have hqa : (bSupp a).card % 4 ≠ 0 := by rcases hs with h | h <;> rw [h] <;> omega
  have hxor : ((bSupp (x+a)).card % 4 = 0 ∧ (bSupp x).card % 4 ≠ 0) ∨
      ((bSupp (x+a)).card % 4 ≠ 0 ∧ (bSupp x).card % 4 = 0) := by
    rcases hs with h | h <;> rw [h] at ht <;> omega
  rw [polyEval_derivPoly, polyEval_e1e2e3_card, polyEval_e1e2e3_card,
    polyEval_e1e2e3_card, ite_eq_right hqa]
  rcases hxor with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', zmod2_add_one_one]

/-- The four positive weight classes that cross the threshold. -/
def Crossing (a : Fin 28 → ZMod 2) : Prop :=
  (bSupp a).card = 7 ∨ (bSupp a).card = 11 ∨
  (bSupp a).card = 17 ∨ (bSupp a).card = 21

/-- A low-degree multiplier supported on the derivative zeros. -/
theorem multiplier {a : Fin 28 → ZMod 2} (ha : Crossing a) :
    ∃ H : BoolPoly 28 12, bpEval H 0 = 1 ∧ ∀ x, bpEval H x ≠ 0 →
      polyEval (derivPoly (e1e2e3 28) a) x = 0 := by
  obtain ⟨A, hA, hs⟩ : ∃ A : Finset (Fin 28), (A.card = 7 ∨ A.card = 11) ∧
      (bSupp a = A ∨ bSupp a = Aᶜ) := by
    by_cases h : (bSupp a).card = 7 ∨ (bSupp a).card = 11
    · exact ⟨bSupp a, h, Or.inl rfl⟩
    · refine ⟨(bSupp a)ᶜ, ?_, Or.inr (by simp)⟩
      unfold Crossing at ha
      rw [card_compl, Fintype.card_fin]
      omega
  obtain ⟨d,e,hde,⟨P,hP,hp⟩,⟨Q,hQ,hq⟩⟩ := factors A hA
  refine ⟨bpCast hde (bpMul P Q), by rw [bpEval_cast, bpEval_mul, hP, hQ, one_mul], ?_⟩
  intro x hx
  rw [bpEval_cast, bpEval_mul] at hx
  exact zero_on_support A hA a hs x (hp x (left_ne_zero_of_mul hx))
    (hq x (right_ne_zero_of_mul hx))

theorem separator_ge_sixteen {a : Fin 28 → ZMod 2} (ha : Crossing a)
    {d : ℕ} (P : BoolPoly 28 d) (hp : F3Sep P (derivPoly (e1e2e3 28) a)) : 16 ≤ d := by
  obtain ⟨H,h0,hs⟩ := multiplier ha
  have h : 28 ≤ d + 12 := by
    apply boolPoly_delta_degree (bpMul P H)
    · rw [bpEval_mul, h0, mul_one]
      exact hp.1
    · intro x hx
      rw [bpEval_mul]
      by_cases h : bpEval H x = 0
      · rw [h, mul_zero]
      · rw [hp.2 x hx (hs x h), zero_mul]
  omega

theorem positive_and_hard {a : Fin 28 → ZMod 2} (ha : Crossing a) :
    polyEval (e1e2e3 28) a = 1 ∧
    16 ≤ CoupledEquiv.originDegree (derivPoly (e1e2e3 28) a) := by
  obtain ⟨P,hp⟩ := CoupledEquiv.originDegree_spec (derivPoly (e1e2e3 28) a)
  refine ⟨?_, separator_ge_sixteen ha P (f3Sep_of_originSep hp)⟩
  unfold Crossing at ha
  rw [polyEval_e1e2e3_card, ite_eq_right (by omega)]

theorem forced_vanishing {a : Fin 28 → ZMod 2} (ha : Crossing a)
    (P : BoolPoly 28 7) (hp : OriginSep P (e1e2e3 28)) : bpEval P a = 0 := by
  have hne : a ≠ 0 := by
    rintro rfl
    simp [Crossing, bSupp_zero] at ha
  exact hard_shift_originDegree _ hne (positive_and_hard ha).2 P hp

private def base : Terms :=
  [(0,0,1), (0,1,2), (0,2,1), (0,3,2), (0,4,1), (0,5,1), (0,6,1), (0,7,2)]

/-- The active-shift cutoff here is genuinely 2·7+1. -/
theorem base_degree : CoupledEquiv.originDegree (e1e2e3 28) = 7 := by
  refine le_antisymm (originDegree_le_of_f3Sep _ (table 7 ∅ univ base) ?_)
    e1e2e3_originDegree_ge_seven
  constructor
  · rw [table_eval, bSupp_zero, empty_inter, empty_inter, card_empty]
    decide +kernel
  · intro x hx hq
    have hpos : 0 < (bSupp x).card := by
      obtain ⟨i, hi⟩ := exists_one_coord hx
      exact card_pos.mpr ⟨i, by simp [mem_bSupp, hi]⟩
    have hb := card_le_univ (bSupp x)
    rw [Fintype.card_fin] at hb
    have h4 : (bSupp x).card % 4 = 0 := by
      by_contra h
      simp [polyEval_e1e2e3_card, h] at hq
    rw [table_eval, inter_empty, inter_univ, card_empty]
    exact (by decide +kernel : ∀ i : Fin 29, 0 < i.val → i.val % 4 = 0 →
      (value 7 0 i.val base : ZMod 3) = 0) ⟨_, Nat.lt_succ_of_le hb⟩ hpos h4

/-! ## A rank-two perturbation with a uniform linear lower bound -/

/-- Add xᵢ times the total parity. The j=i summand contributes xᵢ. -/
def perturbed (i : Fin N) : Poly (ZMod 2) (Fin N) 3 where
  coeff s := (e1e2e3 N).coeff s + ∑ j : Fin N, if s = {i,j} then 1 else 0
  coeff_eq_zero := by
    intro s hs
    rw [(e1e2e3 N).coeff_eq_zero s hs, zero_add]
    apply sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro rfl
    by_cases h : i = j
    · simp [h] at hs
    · rw [card_pair h] at hs
      omega

private lemma perturbed_eval (i : Fin N) (x : Fin N → ZMod 2) :
    polyEval (perturbed i) x =
      (if (bSupp x).card % 4 = 0 then 0 else 1) +
      (if i ∈ bSupp x then ((bSupp x).card : ZMod 2) else 0) := by
  rw [← polyEval_e1e2e3_card]
  simp only [polyEval, ← bSupp_eq_quadSupport, eval, perturbed, sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [sum_ite_eq', mem_powerset, insert_subset_iff, singleton_subset_iff]
  by_cases hi : i ∈ bSupp x <;> simp [hi]

private lemma perturbed_positive {i : Fin N} {a : Fin N → ZMod 2}
    (ha : (bSupp a).card = 2) : polyEval (perturbed i) a = 1 := by
  rw [perturbed_eval, ha]
  split_ifs <;> first | decide | contradiction

private lemma perturbed_zero {i : Fin N} {a : Fin N → ZMod 2}
    (ha : (bSupp a).card = 2) (hi : i ∈ bSupp a) (x : Fin N → ZMod 2)
    (hu : (bSupp x ∩ bSupp a).card ≠ 1) :
    polyEval (derivPoly (perturbed i) a) x = 0 := by
  have hub : (bSupp x ∩ bSupp a).card ≤ 2 := ha ▸ card_le_card inter_subset_right
  have hw := shift_card x a
  have hflip : i ∈ bSupp (x+a) ↔ i ∉ bSupp x := by
    have hai := zmod2_eq_one_of_ne_zero (mem_bSupp.mp hi)
    simp only [mem_bSupp, Pi.add_apply, hai]
    exact (by decide : ∀ u : ZMod 2, u + 1 ≠ 0 ↔ ¬ u ≠ 0) _
  have heq : ((bSupp (x+a)).card : ZMod 2) = ((bSupp x).card : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
  rw [polyEval_derivPoly, perturbed_positive ha, perturbed_eval, perturbed_eval, heq]
  simp only [hflip]
  by_cases he : (bSupp x).card % 2 = 0
  · have hz : ((bSupp x).card : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr he)
    rw [hz]
    split_ifs <;> first | decide | omega
  · have ho : ((bSupp x).card : ZMod 2) = 1 :=
      zmod2_eq_one_of_ne_zero (fun h => he (Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp h)))
    rw [ho, ite_eq_right (show (bSupp (x+a)).card % 4 ≠ 0 by omega),
      ite_eq_right (show (bSupp x).card % 4 ≠ 0 by omega)]
    by_cases hx : i ∈ bSupp x <;> simp [hx, zmod2_add_one_one]

/-- For every N, shifting the special bit and one other bit forces degree
at least N-1. The multiplier 1 - e₁ on those two bits vanishes at overlap 1. -/
theorem perturbed_hard {i : Fin N} {a : Fin N → ZMod 2}
    (ha : (bSupp a).card = 2) (hi : i ∈ bSupp a) :
    polyEval (perturbed i) a = 1 ∧
    N - 1 ≤ CoupledEquiv.originDegree (derivPoly (perturbed i) a) := by
  refine ⟨perturbed_positive ha, ?_⟩
  obtain ⟨P,hP⟩ := CoupledEquiv.originDegree_spec (derivPoly (perturbed i) a)
  have hp := f3Sep_of_originSep hP
  let H := table 1 ∅ (bSupp a) [(0,0,1), (0,1,2)]
  have h0 : bpEval H 0 = 1 := by
    unfold H
    rw [table_eval, bSupp_zero, empty_inter, empty_inter, card_empty]
    decide +kernel
  apply Nat.sub_le_iff_le_add.mpr
  apply boolPoly_delta_degree (bpMul P H)
  · rw [bpEval_mul, h0, mul_one]
    exact hp.1
  intro x hx
  rw [bpEval_mul]
  by_cases hu : (bSupp x ∩ bSupp a).card = 1
  · unfold H
    rw [table_eval, inter_empty, card_empty, hu, show
      (value 1 0 1 [(0,0,1), (0,1,2)] : ZMod 3) = 0 by decide +kernel, mul_zero]
  · rw [hp.2 x hx (perturbed_zero ha hi x hu), zero_mul]

end DerivativeCrossing
end Mod6Statements
