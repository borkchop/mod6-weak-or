import Mod6WeakOR.CubicDesign
import Mod6WeakOR.BiasedBarrier

open Finset

namespace Mod6Statements.Design

/-! A quadratic separator forces a large polar support in every active
direction. Three active directions summing to zero cannot all be heavy. -/

variable {N k : ℕ}

lemma mixed_product {l : ℕ} {f g : Point N → ZMod 3} (hf : f ∈ low N k) (hg : g ∈ low N l) :
    f * g ∈ low N (k + l) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T, hT, he⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨U, hU, he'⟩ := h
      refine Submodule.subset_span ⟨T ∪ U, (card_union_le _ _).trans
        (add_le_add hT hU), ?_⟩
      intro x y hxy
      exact congrArg₂ (· * ·) (he x y fun i hi => hxy i (mem_union_left _ hi))
        (he' x y fun i hi => hxy i (mem_union_right _ hi))
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

abbrev Quad (N : ℕ) := Poly (ZMod 2) (Fin N) 2

def polarSet (q : Quad N) (a : Point N) : Finset (Fin N) :=
  univ.filter fun i => quadBilin q a (Pi.single i 1) ≠ 0

lemma polar_sum (q : Quad N) (a x : Point N) :
    quadBilin q x a = ∑ i ∈ polarSet q a, x i := by
  have he : x = ∑ i, x i • (Pi.single i 1 : Point N) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [quadBilin_symm,he,map_sum]
  unfold polarSet
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  simp
  exact (by decide : ∀ u v : ZMod 2, u * v = if v = 0 then 0 else u) _ _

def signSum (T : Finset (Fin N)) (x : Point N) : ZMod 3 :=
  if ∑ i ∈ T, x i = 0 then 1 else -1

lemma sign_low {T : Finset (Fin N)} (ht : T.card ≤ k) : signSum T ∈ low N k := by
  refine Submodule.subset_span ⟨T, ht, fun x y h => ?_⟩
  simp only [signSum, sum_congr (s₁ := T) rfl h]

lemma parity_gate (T : Finset (Fin N)) :
    ∃ g ∈ low N ((T.card+1)/2), g 0 ≠ 0 ∧
      ∀ x : Point N, (∑ i ∈ T, x i) ≠ 0 → g x = 0 := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show T.card/2 ≤ T.card by omega)
  have hv : (T \ U).card ≤ (T.card+1)/2 := by rw [card_sdiff_of_subset hu]; omega
  refine ⟨signSum U + signSum (T \ U), Submodule.add_mem _ (sign_low (by omega))
    (sign_low hv), ?_, ?_⟩
  · simp [signSum]; decide
  intro x hx
  rw [← sum_sdiff hu] at hx
  exact (by decide : ∀ a b : ZMod 2, b + a ≠ 0 →
    (if a = 0 then (1 : ZMod 3) else -1) + (if b = 0 then 1 else -1) = 0) _ _ hx

lemma polar_triangle (q : Quad N) (a b : Point N) :
    (polarSet q a).card + (polarSet q b).card + (polarSet q (b+a)).card ≤ 2*N := by
  simp only [polarSet,card_filter,← sum_add_distrib]
  have he : 2*N = ∑ _i : Fin N, (2 : ℕ) := by simp [mul_comm]
  rw [he]
  apply sum_le_sum
  intro i _
  rw [map_add,LinearMap.add_apply]
  exact (by decide : ∀ x y : ZMod 2, (if x ≠ 0 then 1 else 0 : ℕ) +
    (if y ≠ 0 then 1 else 0) + (if y+x ≠ 0 then 1 else 0) ≤ 2) _ _

variable {q : Quad N} {f : Point N → ZMod 3}

/-- Erasing a single pivot bit leaves only the origin after multiplication
by the parity gate. The gate costs half of the polar support. -/
lemma active_weight (hf : f ∈ low N k) (h : Isolates univ (quadEval q) f)
    {a : Point N} (ha : a ≠ 0) (hfa : f a ≠ 0) :
    N - 1 ≤ k+k+((polarSet q a).card+1)/2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hu : OnFace univ a := by simp [OnFace]
  have hd := h.descend hu ha hfa hi
  have hqa : quadEval q a ≠ 0 := fun e => hfa (h.vanishes a hu ha e)
  obtain ⟨g,hg,h0,hg0⟩ := parity_gate (polarSet q a)
  have hl := mixed_product (product hf (translate a hf)) hg
  have hs : ((univ : Finset (Fin N)).erase i).card = N-1 := by simp
  rw [← hs]
  apply delta_bound hl (mul_ne_zero hd.value h0)
  intro x hx hn
  rw [Pi.mul_apply]
  by_cases hb : (∑ j ∈ polarSet q a, x j) = 0
  · apply mul_eq_zero_of_left
    apply hd.vanishes x hx hn
    rw [dd,quadEval_add,polar_sum,hb]
    exact (by decide : ∀ u v : ZMod 2, v ≠ 0 → u+v+0-u+1 = 0) _ _ hqa
  exact mul_eq_zero_of_right _ (hg0 x hb)

/-- A low degree nonzero function at the origin has a second nonzero
point on any sufficiently large coordinate face. -/
lemma next_point {U : Finset (Fin N)} (hf : f ∈ low N k) (h0 : f 0 ≠ 0)
    (hk : k < U.card) : ∃ a, OnFace U a ∧ a ≠ 0 ∧ f a ≠ 0 := by
  by_contra! hn
  exact hk.not_ge (delta_bound hf h0 hn)

/-- Unconditional quadratic case of the kernel-one conjecture. -/
theorem quadratic_separator (hf : f ∈ low N k) (h : Isolates univ (quadEval q) f) :
    N / 3 ≤ k := by
  by_contra! hk
  obtain ⟨a,_,ha,hfa⟩ := next_point hf h.value
    (U := univ) (by simp; omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have h0 : (f * fun x => f (x + a)) 0 ≠ 0 := by simpa using mul_ne_zero h.value hfa
  obtain ⟨b,hb,hb0,hfb⟩ := next_point (product hf (translate a hf)) h0
    (U := univ.erase i) (by simp; omega)
  have hba : b+a ≠ 0 := by
    intro e
    apply hi
    simpa [hb i (notMem_erase _ _)] using congrFun e i
  rw [Pi.mul_apply] at hfb
  have wa := active_weight hf h ha hfa
  have wb := active_weight hf h hb0 (left_ne_zero_of_mul hfb)
  have wc := active_weight hf h hba (right_ne_zero_of_mul hfb)
  have ht := polar_triangle q a b
  omega

end Mod6Statements.Design

namespace Mod6Statements.Embedding

variable {N d k : ℕ} {S T : Family N}

/-- Lift a column combination to the ternary functions used in XOR descent. -/
lemma lift_origin_columns {v : S → ZMod 3} (h : v ∈ columns S k) :
    ∃ f ∈ Design.low N k, ∀ x : Design.Point N, ∀ hx : quadSupport x ∈ S,
      f x = v ⟨quadSupport x,hx⟩ := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨T,ht,rfl⟩ := hv
    exact ⟨Design.mon T,Design.mon_low ht,fun _ _ => rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add v w _ _ hv hw =>
    obtain ⟨f,hf,he⟩ := hv
    obtain ⟨g,hg,hg'⟩ := hw
    exact ⟨f+g,Submodule.add_mem _ hf hg,fun x hx => congrArg₂ (· + ·) (he x hx) (hg' x hx)⟩
  | smul c v _ hv =>
    obtain ⟨f,hf,he⟩ := hv
    exact ⟨c • f,Submodule.smul_mem _ c hf,fun x hx => congrArg (c • ·) (he x hx)⟩

theorem quadratic_origin (q : Poly (ZMod 2) (Fin N) 2)
    (ho : OriginLE (zeros q) k) : N / 3 ≤ k := by
  obtain ⟨f,hf,he⟩ := lift_origin_columns ho
  apply Design.quadratic_separator hf (q := q)
  refine ⟨quadEval_zero q,?_,?_⟩
  · have hz : quadSupport (0 : Design.Point N) ∈ zeros q :=
      mem_filter.mpr ⟨mem_univ _,quadEval_zero q⟩
    rw [he 0 hz]
    simp [quadSupport]
  intro x _ hx hq
  have hn : quadSupport x ≠ ∅ := by
    intro heq
    apply hx
    ext i
    by_contra h
    have hi : i ∈ quadSupport x := mem_filter.mpr ⟨mem_univ _,h⟩
    simp [heq] at hi
  rw [he x (mem_filter.mpr ⟨mem_univ _,hq⟩)]
  simp [hn]

/-- The degree-d binary evaluation kernel on the ones is spanned by 1+q
iff its only support containing the origin is the full zero set. -/
def MinimalZeros (q : Poly (ZMod 2) (Fin N) d) : Prop :=
  ∀ p : Poly (ZMod 2) (Fin N) d, zeros p ⊆ zeros q → zeros p = zeros q

lemma origin_restrict (hst : S ⊆ T) (h : OriginLE T k) : OriginLE S k := by
  let r : S → T := fun x => ⟨x.val,hst x.property⟩
  suffices ∀ v ∈ columns T k, (fun x : S => v (r x)) ∈ columns S k from this _ h
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨A,ha,rfl⟩ := hv
    exact Submodule.subset_span ⟨A,ha,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add v w _ _ hv hw => exact Submodule.add_mem _ hv hw
  | smul c v _ hv => exact Submodule.smul_mem _ c hv

/-- Shrink the zeros through zero. Any separator of the original
instance still works for the smaller set, with no loss in degree. -/
theorem minimal_reduction (q : Poly (ZMod 2) (Fin N) d) :
    ∃ p : Poly (ZMod 2) (Fin N) d, MinimalZeros p ∧ zeros p ⊆ zeros q ∧
      ∀ k, OriginLE (zeros q) k → OriginLE (zeros p) k := by
  classical
  let candidates := univ.filter (fun S : Family N => S ⊆ zeros q ∧
    ∃ p : Poly (ZMod 2) (Fin N) d, S = zeros p)
  have hn : zeros q ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _,Subset.refl _,q,rfl⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image candidates Finset.card ⟨_,hn⟩
  obtain ⟨hst,p,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨p,?_,hst,fun _ => origin_restrict hst⟩
  intro u hu
  exact eq_of_subset_of_card_le hu (hmin _ (mem_filter.mpr
    ⟨mem_univ _,hu.trans hst,u,rfl⟩))

end Mod6Statements.Embedding
