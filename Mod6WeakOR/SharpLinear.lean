import Mod6WeakOR.QLinear

open Finset

namespace Mod6Statements

/-! ## Sharp degree of a linear separator

A linear `q` is the parity of a coordinate block `support`, with the
remaining points free.  The origin indicator on its zero set
(over `ZMod 3`) has degree at least `|free| + ⌊|support| / 2⌋`.
Combined with `1 - F²` this replaces the split bound `N ≤ 6d + 1`
by the sharp `N ≤ 4d + 1`, and gives the separator form `N ≤ 2K + 1`.
-/

/-- `c` is an origin indicator, of degree at most `D`, on the zero set of
the parity of `support`: evaluation is `1` at `∅` and `0` on every other
set whose intersection with `support` is even.  Sets are restricted to
`free ∪ support` by the caller. -/
def RepresentsLinearParityIndicator {ι : Type} [DecidableEq ι]
    (free support : Finset ι) (D : ℕ) (c : Finset ι → ZMod 3) : Prop :=
  (∀ s : Finset ι, D < s.card → c s = 0) ∧
    ∀ V : Finset ι, V ⊆ free ∪ support → Even (V ∩ support).card →
      (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0

lemma linearParity_degree_ge_aux {ι : Type} [DecidableEq ι] :
    ∀ (n : ℕ) (free support : Finset ι) (D : ℕ) (c : Finset ι → ZMod 3),
      Disjoint free support →
      free.card = n →
      RepresentsLinearParityIndicator free support D c →
      n + support.card / 2 ≤ D := by
  intro n
  induction n with
  | zero =>
      intro free support D c _ hcard hc
      have hfree : free = ∅ := Finset.card_eq_zero.mp hcard
      subst hfree
      have h := card_div_two_le_of_even_indicator support.card support D c
        rfl hc.1
        (by
          intro V hVT hEven
          have hsub : V ⊆ ∅ ∪ support := by
            simpa using hVT
          have hinter : V ∩ support = V := Finset.inter_eq_left.mpr hVT
          have hE : Even (V ∩ support).card := by rwa [hinter]
          simpa using hc.2 V hsub hE)
      simpa using h
  | succ n ih =>
      intro free support D c hdisj hcard hc
      obtain ⟨y, hy⟩ : free.Nonempty := by
        rw [← Finset.card_pos, hcard]
        exact Nat.succ_pos n
      have hy_support : y ∉ support := (Finset.disjoint_left.mp hdisj) hy
      set free' := free.erase y with hfree'
      have hcard' : free'.card = n := by
        rw [hfree', Finset.card_erase_of_mem hy, hcard]
        rfl
      have hdisj' : Disjoint free' support :=
        Finset.disjoint_of_subset_left (Finset.erase_subset y free) hdisj
      set c' : Finset ι → ZMod 3 :=
        fun s => if y ∈ s then 0 else -c (insert y s) with hc'
      have hc'deg : ∀ s : Finset ι, D - 1 < s.card → c' s = 0 := by
        intro s hs
        by_cases hys : y ∈ s
        · simp [hc', hys]
        · simp only [hc', hys, ite_false]
          rw [hc.1 (insert y s) (by
            rw [Finset.card_insert_of_notMem hys]
            omega)]
          simp
      have hc'eval : RepresentsLinearParityIndicator free' support (D - 1) c' := by
        refine ⟨hc'deg, ?_⟩
        intro W hW hEven
        have hyW : y ∉ W := by
          intro hyW
          have hyfree' : y ∈ free' ∪ support := hW hyW
          simp [hfree', hy_support] at hyfree'
        have hW0 : W ⊆ free ∪ support := by
          intro x hx
          have hx' := hW hx
          simp only [Finset.mem_union, hfree', Finset.mem_erase] at hx'
          rcases hx' with ⟨_, hxfree⟩ | hxs
          · exact Finset.mem_union_left _ hxfree
          · exact Finset.mem_union_right _ hxs
        have hinsert_sub : insert y W ⊆ free ∪ support :=
          Finset.insert_subset (Finset.mem_union_left _ hy) hW0
        have hcap : (insert y W) ∩ support = W ∩ support := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxy | hxW, hxs⟩
            · exact absurd hxs (hxy ▸ hy_support)
            · exact ⟨hxW, hxs⟩
          · rintro ⟨hxW, hxs⟩
            exact ⟨Or.inr hxW, hxs⟩
        have hEven' : Even ((insert y W) ∩ support).card := by rwa [hcap]
        have hsplit := sum_powerset_insert c hyW
        have hWval := hc.2 W hW0 hEven
        have hIval := hc.2 (insert y W) hinsert_sub hEven'
        have hsum : ∑ s ∈ W.powerset, c' s
            = -∑ s ∈ W.powerset, c (insert y s) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          have hys : y ∉ s := fun h => hyW ((Finset.mem_powerset.mp hs) h)
          simp [hc', hys]
        rw [hsum]
        have hdiff : ∑ s ∈ W.powerset, c (insert y s)
            = (∑ s ∈ (insert y W).powerset, c s) - ∑ s ∈ W.powerset, c s := by
          rw [hsplit]
          abel
        rw [hdiff, hIval, hWval]
        by_cases hWempty : W = ∅
        · subst hWempty
          simp
        · have hne : insert y W ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨y, Finset.mem_insert_self y W⟩
          simp [hWempty, hne]
      have hD : 1 ≤ D := by
        by_contra hD
        push Not at hD
        interval_cases D
        have h0 := hc'eval.2 ∅ (by simp) (by simp)
        simp only [Finset.powerset_empty, Finset.sum_singleton, ite_true] at h0
        have hcy : c {y} = 0 := hc.1 {y} (by simp)
        simp [hc', hcy] at h0
      have ih' := ih free' support (D - 1) c' hdisj' hcard' hc'eval
      omega

/-- **Linear separator degree.** An origin indicator on the zero set of a
parity of `support`, with `free` coordinates disjoint from `support`,
has degree at least `|free| + ⌊|support| / 2⌋`. -/
theorem linearParity_separator_degree_ge {ι : Type} [DecidableEq ι]
    {D : ℕ} (free support : Finset ι) (c : Finset ι → ZMod 3)
    (hdisj : Disjoint free support)
    (hc : RepresentsLinearParityIndicator free support D c) :
    free.card + support.card / 2 ≤ D :=
  linearParity_degree_ge_aux free.card free support D c hdisj rfl hc

/-- **Sharp linear separator bound.** If a degree-`≤ K` polynomial over
`ZMod 3` is `1` at the empty set and `0` on every other zero of a linear
parity, then the number of points is at most `2K + 1`. -/
theorem linearParity_card_le {ι : Type} [DecidableEq ι]
    {K : ℕ} (free support : Finset ι) (c : Finset ι → ZMod 3)
    (hdisj : Disjoint free support)
    (hc : RepresentsLinearParityIndicator free support K c) :
    free.card + support.card ≤ 2 * K + 1 := by
  have hK := linearParity_separator_degree_ge free support c hdisj hc
  have hdiv : support.card = 2 * (support.card / 2) + support.card % 2 :=
    (Nat.div_add_mod _ _).symm
  have hmod : support.card % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
  omega

/-- **Sharp q-linear theorem.** A weak-OR pair with linear `q` and `F` of
degree `≤ d` has at most `4d + 1` points. -/
theorem qLinear_card_le_sharp
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) (hq : IsLinear q) :
    Fintype.card ι ≤ 4 * d + 1 := by
  classical
  set support := Finset.univ.filter (fun i => q.coeff {i} = 1) with hsupport
  set free := Finset.univ.filter (fun i => q.coeff {i} = 0) with hfree
  have hdisj : Disjoint free support := by
    rw [Finset.disjoint_left]
    intro i hi hf
    rw [hfree, Finset.mem_filter] at hi
    rw [hsupport, Finset.mem_filter] at hf
    rw [hf.2] at hi
    exact one_ne_zero hi.2
  have hcover : free ∪ support = Finset.univ := by
    ext i
    constructor
    · intro _
      exact Finset.mem_univ i
    · intro _
      have hbits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hbits (q.coeff {i}) with h0 | h1
      · exact Finset.mem_union_left _ (by
          rw [hfree, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h0⟩)
      · exact Finset.mem_union_right _ (by
          rw [hsupport, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h1⟩)
  have hzero : ∀ V : Finset ι, Even (V ∩ support).card → eval q V = 0 := by
    intro V hEven
    rw [eval_linear hq V]
    have hfun : ∀ i ∈ V, q.coeff {i} =
        if i ∈ support then (1 : ZMod 2) else 0 := by
      intro i _
      by_cases hs : i ∈ support
      · have hcoeff : q.coeff {i} = 1 := by
          rw [hsupport, Finset.mem_filter] at hs
          exact hs.2
        simp [hs, hcoeff]
      · have hbits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hbits (q.coeff {i}) with h0 | h1
        · simp [hs, h0]
        · exact absurd (by
            rw [hsupport, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, h1⟩) hs
    have hsum : ∑ i ∈ V, q.coeff {i}
        = ∑ i ∈ V ∩ support, (1 : ZMod 2) := by
      rw [Finset.sum_congr rfl hfun]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext i
        simp [Finset.mem_filter, Finset.mem_inter]
      · intro i hi
        simp [Finset.mem_filter] at hi
        simp [hi.2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hEven
    rw [hk, ← two_mul, Nat.cast_mul]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 from by decide, zero_mul]
  have hc : RepresentsLinearParityIndicator free support (2 * d)
      (oneSubSqCoeff F) := by
    refine ⟨fun s hs => oneSubSqCoeff_eq_zero_of_lt F hs, ?_⟩
    intro V hV hEven
    exact sum_oneSubSqCoeff_eq_indicator hpair (Or.inr (hzero V hEven))
  have hdeg := linearParity_separator_degree_ge free support
    (oneSubSqCoeff F) hdisj hc
  have hN : Fintype.card ι = free.card + support.card := by
    rw [← Finset.card_univ, ← hcover, Finset.card_union_of_disjoint hdisj]
  have hdiv : support.card = 2 * (support.card / 2) + support.card % 2 :=
    (Nat.div_add_mod _ _).symm
  have hmod : support.card % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
  omega

end Mod6Statements
