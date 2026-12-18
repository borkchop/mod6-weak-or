import Mod6WeakOR.WittIsotropic
import Mod6WeakOR.FanoTwo

open Finset Module

namespace Mod6Statements.Design

/-! Preserve a designated zero vector in a Witt reduction. This gives a
zero column when the designated vector is a coordinate unit. -/

noncomputable section
open scoped Classical

variable {N m : ℕ} {q : Point N → ZMod 2}

/-- The rank used by the derivative hypotheses, with the same radical as
in FanoRank. -/
def polarRank (hq : DegLE 3 q) (a : Point N) : ℕ :=
  finrank (ZMod 2) (Point N) - finrank (ZMod 2) (bilinRadical (shiftBilin hq a))

lemma quotient_forms (K : Submodule (ZMod 2) (Point N))
    (hc : N ≤ finrank (ZMod 2) K + m) :
    ∃ L : Fin m → Form N, ∀ x, (∀ i, L i x = 0) ↔ x ∈ K := by
  have hd : finrank (ZMod 2) (Point N ⧸ K) ≤ finrank (ZMod 2) (Point m) := by
    have he := K.finrank_quotient_add_finrank
    simp only [Point,finrank_fintype_fun_eq_card,Fintype.card_fin] at hc he ⊢
    omega
  obtain ⟨A,ha⟩ := finrank_le_iff_exists_linearMap.mp hd
  refine ⟨fun i => (LinearMap.proj i).comp (A.comp K.mkQ),fun x => ?_⟩
  change (∀ i, A (K.mkQ x) i = 0) ↔ x ∈ K
  rw [← Submodule.Quotient.mk_eq_zero K]
  constructor
  · intro h
    exact ha ((funext h : A (K.mkQ x) = 0).trans (map_zero A).symm)
  intro h i
  rw [K.mkQ_apply,h,map_zero]
  rfl

lemma pin_isotropic (hq : DegLE 3 q) (a v : Point N) (W : Submodule (ZMod 2) (Point N))
    (hw : ∀ x ∈ W, ∀ y ∈ W, shiftBilin hq a x y = 0) :
    ∃ U : Submodule (ZMod 2) (Point N), v ∈ U ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) U ∧
      ∀ x ∈ U, ∀ y ∈ U, shiftBilin hq a x y = 0 := by
  by_cases hv : v ∈ W
  · exact ⟨W,hv,le_rfl,hw⟩
  let B := shiftBilin hq a
  let T := W ⊓ LinearMap.ker (B v)
  let U := T ⊔ Submodule.span (ZMod 2) {v}
  have hvU : v ∈ U := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have ht : finrank (ZMod 2) T < finrank (ZMod 2) U := by
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_not_ge le_sup_left (fun h => hv (h hvU).1)
  have hdim : finrank (ZMod 2) W ≤ finrank (ZMod 2) U := by
    have hk := finrank_ker_ge (B v)
    rw [Module.finrank_self] at hk
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker (B v))
    have hl := Submodule.finrank_le (W ⊔ LinearMap.ker (B v))
    unfold T at ht
    omega
  refine ⟨U,hvU,hdim,?_⟩
  intro x hx y hy
  obtain ⟨p,hp,s,hs,rfl⟩ := mem_sup_span_singleton_cases hx
  obtain ⟨r,hr,t,ht',rfl⟩ := mem_sup_span_singleton_cases hy
  have hpr := hw p hp.1 r hr.1
  have hvr : shiftBilin hq a v r = 0 := hr.2
  have hpv : shiftBilin hq a p v = 0 := (shiftBilin_symm hq a p v).trans hp.2
  rcases hs with rfl | rfl <;> rcases ht' with rfl | rfl <;>
    simp [map_add,LinearMap.add_apply,hpr,hvr,hpv,shiftBilin_self]

/-- The derivative vanishes on a kernel of at most r+1 forms passing
through any one of its zeros, for polar rank at most 2r. -/
theorem pinned_deriv_forms (hq : DegLE 3 q) (h0 : q 0 = 0) (a v : Point N)
    (hv : polarD q a v = 0) (hr : polarRank hq a + 2 ≤ 2*m) :
    ∃ L : Fin m → Form N, (∀ i, L i v = 0) ∧
      ∀ x, (∀ i, L i x = 0) → polarD q a x = 0 := by
  obtain ⟨s,hs⟩ := deriv_polar_rank_even hq a
  have he : polarRank hq a = 2*s := by rw [polarRank,hs,two_mul]
  obtain ⟨W,_,hd,hw⟩ := witt_deriv_isotropic hq a s he
  obtain ⟨U,hvU,hu,hiso⟩ := pin_isotropic hq a v W hw
  obtain ⟨ℓ,hℓ,hz,hk,_⟩ := isotropic_deriv_linear hq h0 U hiso
  obtain ⟨L,hL⟩ := quotient_forms (m := m) (U ⊓ LinearMap.ker ℓ) (by omega)
  exact ⟨L,(hL v).mpr ⟨hvU,LinearMap.mem_ker.mpr ((hℓ v hvU).trans hv)⟩,
    fun x hx => hz x ((hL x).mp hx)⟩


/-- The same conclusion applies to all forms L*R+S even when the
linear summand is independent of both factors. -/
theorem pinned_two_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a ≤ 2) {i : Fin N} (hi : polarD q a (Pi.single i 1) = 0) :
    GateAt (polarD q a) (gateBudget N) := by
  obtain ⟨L,hl,hz⟩ := pinned_deriv_forms (m := 2) hq h0 a _ hi (by omega)
  apply two_form_gate (L 0) (L 1) (hl 0) (hl 1)
  intro x hx hy
  apply hz
  intro j
  fin_cases j
  · exact hx
  · exact hy

theorem pinned_four_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a ≤ 4) (h4 : ¬ 4 ∣ N) {i : Fin N}
    (hi : polarD q a (Pi.single i 1) = 0) : GateAt (polarD q a) (gateBudget N) := by
  obtain ⟨L,hl,hz⟩ := pinned_deriv_forms (m := 3) hq h0 a _ hi (by omega)
  refine three_parity_gate L _ hz (.inr ⟨?_,h4⟩)
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,funext hl⟩⟩

/-- Either rank at most two in all arities, or rank at most four off
multiples of four, suffices at every positive shift. -/
theorem pinned_separator (hq : DegLE 3 q)
    (hr : ∀ a, q a = 1 → polarRank hq a ≤ 2 ∨ (polarRank hq a ≤ 4 ∧ ¬ 4 ∣ N))
    {k : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N k) (h : Isolates univ q f) :
    N/4 ≤ k := by
  by_contra! hk
  obtain ⟨a,b,c,hp⟩ := active_plane hf h.value (by omega)
  let i : Fin N := ⟨0,by omega⟩
  apply fano_cover h.origin hq a b c (Pi.single i 1)
  apply plane_mono hp
  intro v hv he
  apply (active_costly hf h hk v hv).2
  rcases hr v (active_one h hv) with ht | ⟨ht,h4⟩
  · exact pinned_two_gate hq h.origin v ht he
  exact pinned_four_gate hq h.origin v ht h4 he

/-- Across all N, the rank-two result has no exceptional residue and
requires no hypothesis on the derivative's linear part. -/
theorem polar_rank_two_weakOR {k : ℕ} {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 2) :
    N ≤ 8*k+3 := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  have := pinned_separator (degLE_polyEval Q) (fun a ha => .inl (hr a ha)) hf hi
  omega

theorem polar_rank_four_off_four {k : ℕ} {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) (h4 : ¬ 4 ∣ N)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 4) :
    N ≤ 8*k+3 := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  have := pinned_separator (degLE_polyEval Q) (fun a ha => .inr ⟨hr a ha,h4⟩) hf hi
  omega

end
end Mod6Statements.Design
