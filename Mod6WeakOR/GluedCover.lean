import Mod6WeakOR.OriginSeparator

/-!
# Support cost of a glued certificate

Slicing on a coordinate that varies on the support loses one moment
degree on each side. This argument works for arbitrary weights on the
pieces and allows overlaps.
-/

open Finset
namespace Mod6Statements.OriginSeparator

variable {N k : ℕ}

private lemma support_bound {R : Type} [CommRing R] (m : ℕ)
    (μ : Cube N → R) (S : Finset (Cube N))
    (hs : ∀ x, μ x ≠ 0 → x ∈ S) (hne : ∃ x, μ x ≠ 0)
    (hm : ∀ T : Finset (Fin N), T.card < m →
      ∑ x, (if T ⊆ bSupp x then μ x else 0) = 0) : 2^m ≤ S.card := by
  classical
  induction m generalizing μ S with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    simpa using (card_pos.mpr (show S.Nonempty from ⟨x,hs x hx⟩))
  | succ m ih =>
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hd⟩ : ∃ y, μ y ≠ 0 ∧ y ≠ x := by
      by_contra! h
      have hz : ∑ z, μ z = 0 := by simpa using hm ∅ (by simp)
      rw [sum_eq_single_of_mem x (mem_univ _)] at hz
      · exact hx hz
      · exact fun z _ he => Classical.byContradiction (fun hn => he (h z hn))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
    let p := fun z : Cube N => i ∈ bSupp z
    have diff : ¬ (p y ↔ p x) := by
      intro h
      simp only [p, mem_bSupp] at h
      exact hi ((by decide : ∀ u v : ZMod 2, (u ≠ 0 ↔ v ≠ 0) → u = v) _ _ h)
    let ν := fun z => if p z then μ z else 0
    have hν (T : Finset (Fin N)) (ht : T.card < m) :
        ∑ z, (if T ⊆ bSupp z then ν z else 0) = 0 := by
      have hb : (insert i T).card < m+1 := by have := card_insert_le i T; omega
      simpa only [insert_subset_iff, ν, p, ← ite_and, and_comm] using hm (insert i T) hb
    have hleft : ∃ z, ν z ≠ 0 := by
      by_cases h : p x
      · exact ⟨x,by simp [ν,h,hx]⟩
      have h' : p y := by tauto
      exact ⟨y,by simp [ν,h',hy]⟩
    have hright : ∃ z, μ z - ν z ≠ 0 := by
      by_cases h : p x
      · have h' : ¬p y := by tauto
        exact ⟨y,by simp [ν,h',hy]⟩
      exact ⟨x,by simp [ν,h,hx]⟩
    have hl := ih ν (S.filter p) (by
      intro z hz
      simp only [ν, ne_eq, ite_eq_right_iff, not_imp] at hz
      exact mem_filter.mpr ⟨hs z hz.2,hz.1⟩) hleft hν
    have hr := ih (fun z => μ z - ν z) (S.filter fun z => ¬p z) (by
      intro z hz
      by_cases h : p z
      · simp [ν,h] at hz
      · exact mem_filter.mpr ⟨hs z (by simpa [ν,h] using hz),h⟩) hright (by
        intro T ht
        have sub := congrArg₂ (· - ·) (hm T (by omega)) (hν T ht)
        rw [← sum_sub_distrib, sub_zero] at sub
        exact Eq.trans (sum_congr rfl (fun z _ => by by_cases h : T ⊆ bSupp z <;> simp [h])) sub)
    rw [pow_succ, mul_two, ← card_filter_add_card_filter_not (s := S) p]
    exact Nat.add_le_add hl hr

theorem Annihilates.support_card_lower {R : Type} [CommRing R] {μ : Cube N → R}
    (hm : Annihilates μ k) (hne : ∃ x, μ x ≠ 0) (S : Finset (Cube N))
    (hs : ∀ x, μ x ≠ 0 → x ∈ S) : 2^(k+1) ≤ S.card :=
  support_bound (k+1) μ S hs hne (fun T ht => hm T (by omega))

/-- A cover by t affine flats of dimension at most r has at most t * 2^r
points. The necessary inequality holds even for arbitrary sets of this size. -/
theorem Certificate.cover_bound {a r : ℕ} {q : Poly (ZMod 2) (Fin N) a}
    {μ : Cube N → ZMod 3} (h : Certificate q k μ) {ι : Type}
    (I : Finset ι) (A : ι → Finset (Cube N)) (hsize : ∀ i ∈ I, (A i).card ≤ 2^r)
    (hc : ∀ x, μ x ≠ 0 → ∃ i ∈ I, x ∈ A i) : 2^(k+1) ≤ I.card * 2^r := by
  classical
  calc
    2^(k+1) ≤ (I.biUnion A).card :=
      h.moments.support_card_lower ⟨0,h.origin⟩ _ (fun x hx => mem_biUnion.mpr (hc x hx))
    _ ≤ ∑ i ∈ I, (A i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ I, 2^r := sum_le_sum hsize
    _ = _ := by simp

end Mod6Statements.OriginSeparator
