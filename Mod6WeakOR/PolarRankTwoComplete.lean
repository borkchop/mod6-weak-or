import Mod6WeakOR.PinnedWitt
import Mod6WeakOR.PolarRankFour
import Mod6WeakOR.CoupledEquiv

open Finset Module
namespace Mod6Statements.Design

/-! Individual gates and the arity reduction for rank four. -/

variable {N M k : ℕ} {q : Point N → ZMod 2}

lemma gate_on_kernel {g : Point N → ZMod 2} (hg : GateAt g k)
    (hz : ∀ x, g x = 0 → q x = 0) : GateAt q k := by
  obtain ⟨f,hf,h0,h⟩ := hg
  exact ⟨f,hf,h0,fun x hx => h x fun e => hx (hz x e)⟩

/-- Even if S is outside the span, the two equations L=S=0 suffice. -/
theorem one_product_off_four (hn : ¬ 4 ∣ N) (hp : oneProduct q) :
    GateAt q (gateBudget N) := by
  obtain ⟨L,R,S,h⟩ := hp
  apply gate_on_kernel (orTwo_not_multiple hn L S)
  intro x hx
  obtain ⟨hl,hs⟩ := (orTwo_eq_zero_iff L S x).mp hx
  rw [h,hl,hs,zero_mul,zero_add]

theorem polar_rank_two_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (hn : ¬ 4 ∣ N)
    (a : Point N) (hr : polarRank hq a ≤ 2) :
    GateAt (polarD q a) (gateBudget N) := by
  obtain ⟨L,_,hz⟩ := pinned_deriv_forms (m := 2) hq h0 a 0 (polarD_origin h0 a) (by omega)
  apply gate_on_kernel (orTwo_not_multiple hn (L 0) (L 1))
  intro x hx
  obtain ⟨hl,hr'⟩ := (orTwo_eq_zero_iff _ _ x).mp hx
  apply hz
  intro j
  fin_cases j
  · exact hl
  · exact hr'

/-- For residues two and three, even a kernel with no free column works. -/
theorem three_forms_large_residue (hn : 2 ≤ N%4) (L : Fin 3 → Form N)
    (hz : ∀ x, (∀ j, L j x = 0) → q x = 0) : GateAt q (gateBudget N) := by
  obtain ⟨ε,hpm,hw⟩ := exists_signs (oddTypes L) (filter_subset _ _)
  apply parity_gate_of_signs L q hz ε hpm
  intro u
  have hpar := (odd_parity L).2.2.1
  have hb : 2 + (oddTypes L).card % 2 ≤ (typeSet L 0).card + N%4 := by omega
  exact (hw u).trans (Nat.cast_le.mpr hb)

theorem polar_rank_four_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a ≤ 4) (hn : 2 ≤ N%4) :
    GateAt (polarD q a) (gateBudget N) := by
  obtain ⟨L,hL,_⟩ := witt_rank_le_four_forms hq h0 a hr
  exact three_forms_large_residue hn L hL

/-- A convenient normal form for the individual quadratic test. -/
def twoProducts (q : Point N → ZMod 2) :=
  ∃ A B C D E : Form N, ∀ x, q x = A x * B x + C x * D x + E x

theorem two_products_large_residue (hn : 2 ≤ N%4) (hp : twoProducts q) :
    GateAt q (gateBudget N) := by
  obtain ⟨A,B,C,D,E,h⟩ := hp
  apply three_forms_large_residue hn ![A,C,E]
  intro x hx
  have ha : A x = 0 := hx 0
  have hc : C x = 0 := hx 1
  have he : E x = 0 := hx 2
  simp [h,ha,hc,he]

lemma pin_product (A B : Form N) (v : Point N) :
    ∃ L S : Form N, L v = 0 ∧ ∀ x, L x = 0 → A x * B x = S x := by
  by_cases ha : A v = 0
  · exact ⟨A,0,ha,by intro x hx; simp [hx]⟩
  by_cases hb : B v = 0
  · exact ⟨B,0,hb,by intro x hx; simp [hx]⟩
  refine ⟨A+B,A,?_,?_⟩
  · rw [LinearMap.add_apply,(zmod2_cases _).resolve_left ha,
      (zmod2_cases _).resolve_left hb]
    decide
  intro x hx
  exact (by decide : ∀ a b : ZMod 2, a+b=0 → a*b=a) _ _ hx

/-- Off multiples of four, only a quadratic that is one at every
coordinate unit could require a different argument. -/
theorem two_products_zero_unit (hn : ¬ 4 ∣ N) (hp : twoProducts q)
    {i : Fin N} (hi : q (Pi.single i 1) = 0) : GateAt q (gateBudget N) := by
  obtain ⟨A,B,C,D,E,h⟩ := hp
  let v : Point N := Pi.single i 1
  obtain ⟨L,S,hL,hs⟩ := pin_product A B v
  obtain ⟨R,T,hR,ht⟩ := pin_product C D v
  let U := S+T+E
  have he (x) (hl : L x = 0) (hr : R x = 0) : q x = U x := by
    rw [h,hs _ hl,ht _ hr]
    rfl
  let F : Fin 3 → Form N := ![L,R,U]
  have hu : U v = 0 := (he v hL hR).symm.trans hi
  apply three_parity_gate F
  · intro x hx
    exact (he x (hx 0) (hx 1)).trans (hx 2)
  refine .inr ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,hn⟩
  funext j
  fin_cases j
  · exact hL
  · exact hR
  · exact hu

theorem two_products_remaining (hn : ¬ 4 ∣ N) (hp : twoProducts q)
    (hg : ¬ GateAt q (gateBudget N)) :
    N % 4 = 1 ∧ ∀ i : Fin N, q (Pi.single i 1) = 1 := by
  have hlt : ¬ 2 ≤ N%4 := fun h => hg (two_products_large_residue h hp)
  exact ⟨by omega,fun _ => (zmod2_cases _).resolve_left fun h =>
    hg (two_products_zero_unit hn hp h)⟩

/-- Rank cannot increase when both arguments of the polar form are
restricted by the same linear map. Injectivity is unnecessary. -/
lemma polarRank_pullback {p : Point M → ZMod 2} (hq : DegLE 3 q) (hp : DegLE 3 p)
    (T : Point M →ₗ[ZMod 2] Point N) (he : ∀ x, p x = q (T x)) (a : Point M) :
    polarRank hp a ≤ polarRank hq (T a) := by
  let R := bilinRadical (shiftBilin hq (T a))
  let A := R.mkQ.comp T
  have hs : LinearMap.ker A ≤ bilinRadical (shiftBilin hp a) := by
    intro x hx
    have hmem : T x ∈ R := (Submodule.Quotient.mk_eq_zero R).mp hx
    intro y
    change T3 p a x y = 0
    have hy : T3 q (T a) (T x) (T y) = 0 := hmem (T y)
    simpa only [T3,dd,he,map_add,map_zero] using hy
  have ht := Submodule.finrank_mono hs
  have hk := finrank_ker_ge A
  have heq := R.finrank_quotient_add_finrank
  unfold polarRank
  change _ ≤ _ - finrank (ZMod 2) R
  omega

open CoupledEquiv

def padFirst (M : ℕ) : Point M →ₗ[ZMod 2] Point (M+1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

lemma eval_padFirst (Q : Cubic (M+1)) (x : Point M) :
    polyEval (pullPoly (Fin.succEmb M) Q) x = polyEval Q (padFirst M x) := by
  rw [polyEval,eval_pullPoly,polyEval]
  congr 1
  ext i
  simp only [quadSupport,mem_filter,mem_map,mem_univ,true_and]
  cases i using Fin.cases <;> simp [padFirst,Fin.succEmb]

/-- Drop one coordinate in the exceptional residue. Only positive shifts
in the original ambient space are subject to a rank bound. -/
theorem polar_rank_four_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 4) :
    N ≤ 8*k+4 := by
  by_cases h4 : 4 ∣ N
  · cases N with
    | zero => omega
    | succ M =>
      have hp := weakOR_monotone (Fin.succEmb M) Q F h
      have hb : M ≤ 8*k+3 := by
        apply polar_rank_four_off_four hp (by omega)
        intro a ha
        have hm := polarRank_pullback (degLE_polyEval Q)
          (degLE_polyEval (pullPoly (Fin.succEmb M) Q)) (padFirst M) (eval_padFirst Q) a
        exact hm.trans (hr _ ((eval_padFirst Q a).symm.trans ha))
      omega
  have := polar_rank_four_off_four h h4 hr
  omega

end Mod6Statements.Design
