import Mod6WeakOR.FlatWeight

open Finset

namespace Mod6Statements.Design

/-! ## Degree-1 deletion on the monomial support

Setting `x_i = 0` preserves ternary degree. If a coordinate set `C` meets
every monomial of `q`, the coordinate face complementary to `C` lies in
the zero set. `delta_bound` then charges the separator degree for that
face and never builds the `2^{d-1}` translate product from `flat_weight`.

For the sum of `ν` disjoint degree-`d` monomials the hitting set has size
`ν` and the ambient cube has size `ν * d`, so `(d - 1) * N ≤ d * K`.
For `d ≥ 2` this is `N ≤ 2K`. A weak-OR pair on the same polynomial
satisfies `N ≤ 4b`.
-/

/-- A coordinate set that meets every monomial is a separator lower bound. -/
theorem cover_separator {N d k : ℕ} {q : Poly (ZMod 2) (Fin N) d}
    {C : Finset (Fin N)}
    (hC : ∀ s, q.coeff s ≠ 0 → ∃ i ∈ s, i ∈ C)
    {f : Point N → ZMod 3} (hf : f ∈ low N k)
    (h : Isolates univ (polyEval q) f) : N - C.card ≤ k := by
  let U := Cᶜ
  have hcard : U.card = N - C.card := by
    simp [U, card_compl, Fintype.card_fin]
  rw [← hcard]
  apply delta_bound hf h.value
  intro x hx hn
  apply h.vanishes x (by simp [OnFace]) hn
  unfold polyEval
  rw [eval]
  apply sum_eq_zero
  intro s hs
  have hsub : s ⊆ quadSupport x := mem_powerset.mp hs
  have hcoeff : q.coeff s = 0 := by
    by_contra hc
    obtain ⟨i, his, hiC⟩ := hC s hc
    have hxi : x i = 0 := hx i (by simp [U, hiC])
    have hmem : i ∈ quadSupport x := hsub his
    simp [quadSupport] at hmem
    exact hmem hxi
  simp [hcoeff]

/-! ### Disjoint degree-d monomials -/

/-- Coordinate `j` of block `t`, packed as `d * t + j` in `Fin (ν * d)`. -/
def blockIndex {ν d : ℕ} (t : Fin ν) (j : Fin d) : Fin (ν * d) :=
  ⟨d * t + j, by
    have ht : t.val + 1 ≤ ν := Nat.succ_le_of_lt t.isLt
    have hj : j.val < d := j.isLt
    have h1 : d * t.val + j.val < d * t.val + d := Nat.add_lt_add_left hj _
    have h2 : d * t.val + d = d * (t.val + 1) := by rw [Nat.mul_succ]
    have h3 : d * (t.val + 1) ≤ d * ν := Nat.mul_le_mul_left _ ht
    have h4 : d * ν = ν * d := Nat.mul_comm _ _
    omega⟩

lemma blockIndex_right {ν d : ℕ} (t : Fin ν) {j₁ j₂ : Fin d}
    (h : blockIndex t j₁ = blockIndex t j₂) : j₁ = j₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [blockIndex, Fin.val_mk] at hv
  omega

lemma blockIndex_left {ν d : ℕ} (hd : 0 < d) {t₁ t₂ : Fin ν}
    (h : blockIndex t₁ ⟨0, hd⟩ = blockIndex t₂ ⟨0, hd⟩) : t₁ = t₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [blockIndex, Fin.val_mk] at hv
  exact Nat.eq_of_mul_eq_mul_left hd (by omega)

/-- The `d` coordinates of block `t`. -/
def pureBlock {ν d : ℕ} (t : Fin ν) : Finset (Fin (ν * d)) :=
  (univ : Finset (Fin d)).image (blockIndex t)

lemma pureBlock_card {ν d : ℕ} (t : Fin ν) : (pureBlock (d := d) t).card = d := by
  unfold pureBlock
  rw [card_image_of_injective _ (fun j₁ j₂ h => blockIndex_right t h)]
  simp

lemma pureBlock_zero_mem {ν d : ℕ} (hd : 1 ≤ d) (t : Fin ν) :
    blockIndex t ⟨0, hd⟩ ∈ pureBlock (d := d) t := by
  unfold pureBlock
  exact mem_image.mpr ⟨⟨0, hd⟩, mem_univ _, rfl⟩

/-- Sum of `ν` disjoint degree-`d` monomials. Requires `d ≥ 1` so the
empty monomial stays zero. -/
def pureMatchPoly (ν d : ℕ) (hd : 1 ≤ d) : Poly (ZMod 2) (Fin (ν * d)) d where
  coeff s := ∑ t : Fin ν, if s = pureBlock (d := d) t then 1 else 0
  coeff_eq_zero := by
    intro s hs
    apply sum_eq_zero
    intro t _
    by_cases h : s = pureBlock (d := d) t
    · have hc : (pureBlock (d := d) t).card = d := pureBlock_card t
      rcases hs with h0 | hgt
      · rw [h, hc] at h0
        omega
      · rw [h, hc] at hgt
        omega
    · simp [h]

/-- One coordinate from each block. -/
def pureHit {ν d : ℕ} (hd : 1 ≤ d) : Finset (Fin (ν * d)) :=
  (univ : Finset (Fin ν)).image (fun t => blockIndex t ⟨0, hd⟩)

lemma pureHit_card {ν d : ℕ} (hd : 1 ≤ d) : (pureHit (ν := ν) hd).card = ν := by
  unfold pureHit
  rw [card_image_of_injective _ (fun t₁ t₂ h => blockIndex_left (by omega) h)]
  simp

lemma pureMatch_coeff_block {ν d : ℕ} (hd : 1 ≤ d) {s : Finset (Fin (ν * d))}
    (hs : (pureMatchPoly ν d hd).coeff s ≠ 0) : ∃ t, s = pureBlock (d := d) t := by
  by_contra hne
  apply hs
  simp only [pureMatchPoly]
  apply sum_eq_zero
  intro t _
  have ht : ¬ s = pureBlock t := fun h => hne ⟨t, h⟩
  simp [ht]

lemma pureMatch_hits {ν d : ℕ} (hd : 1 ≤ d) {s : Finset (Fin (ν * d))}
    (hs : (pureMatchPoly ν d hd).coeff s ≠ 0) :
    ∃ i ∈ s, i ∈ pureHit (ν := ν) hd := by
  obtain ⟨t, rfl⟩ := pureMatch_coeff_block hd hs
  refine ⟨blockIndex t ⟨0, hd⟩, pureBlock_zero_mem hd t, ?_⟩
  unfold pureHit
  exact mem_image.mpr ⟨t, mem_univ _, rfl⟩

theorem pure_matching_separator {ν d k : ℕ} (hd : 1 ≤ d)
    {f : Point (ν * d) → ZMod 3} (hf : f ∈ low (ν * d) k)
    (h : Isolates univ (polyEval (pureMatchPoly ν d hd)) f) :
    (d - 1) * (ν * d) ≤ d * k := by
  have hface := cover_separator (q := pureMatchPoly ν d hd)
    (fun s hs => pureMatch_hits hd hs) hf h
  rw [pureHit_card hd] at hface
  have hsub : ν * d - ν = ν * (d - 1) := by
    have hmul := (Nat.mul_sub_left_distrib ν d 1).symm
    simpa [Nat.mul_one] using hmul
  have hface' : ν * (d - 1) ≤ k := by
    simpa [hsub] using hface
  have hre : (d - 1) * (ν * d) = d * (ν * (d - 1)) := by
    calc
      (d - 1) * (ν * d) = (d - 1) * (d * ν) := by rw [Nat.mul_comm ν d]
      _ = ((d - 1) * d) * ν := by rw [Nat.mul_assoc]
      _ = (d * (d - 1)) * ν := by rw [Nat.mul_comm (d - 1) d]
      _ = d * ((d - 1) * ν) := by rw [Nat.mul_assoc]
      _ = d * (ν * (d - 1)) := by rw [Nat.mul_comm (d - 1) ν]
  rw [hre]
  exact Nat.mul_le_mul_left d hface'

/-- For every `d ≥ 2` the same face has ratio at most `2`, with no `2^d`. -/
theorem pure_matching_linear {ν d k : ℕ} (hd : 2 ≤ d)
    {f : Point (ν * d) → ZMod 3} (hf : f ∈ low (ν * d) k)
    (h : Isolates univ (polyEval (pureMatchPoly ν d (by omega : 1 ≤ d))) f) :
    ν * d ≤ 2 * k := by
  have hr := pure_matching_separator (by omega : 1 ≤ d) hf h
  have hpos : 0 < d - 1 := by omega
  have hcmp : d ≤ 2 * (d - 1) := by omega
  have hineq : (d - 1) * (ν * d) ≤ (d - 1) * (2 * k) := by
    calc
      (d - 1) * (ν * d) ≤ d * k := hr
      _ ≤ (2 * (d - 1)) * k := Nat.mul_le_mul_right k hcmp
      _ = (d - 1) * (2 * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 2 (d - 1) k]
  exact Nat.le_of_mul_le_mul_left hineq hpos

theorem pure_matching_weakOR {ν d b : ℕ} (hd : 1 ≤ d)
    {F : Poly (ZMod 3) (Fin (ν * d)) b}
    (h : WeakORPair (pureMatchPoly ν d hd) F) :
    (d - 1) * (ν * d) ≤ 2 * d * b := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have hr := pure_matching_separator hd hf hi
  have heq : d * (2 * b) = 2 * d * b := by ring
  exact hr.trans_eq heq

theorem pure_matching_weakOR_linear {ν d b : ℕ} (hd : 2 ≤ d)
    {F : Poly (ZMod 3) (Fin (ν * d)) b}
    (h : WeakORPair (pureMatchPoly ν d (by omega : 1 ≤ d)) F) :
    ν * d ≤ 4 * b := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have hr := pure_matching_linear hd hf hi
  have heq : 2 * (2 * b) = 4 * b := by ring
  exact hr.trans_eq heq

/-- Quartic blocks: `3N ≤ 4K`, against the uniform `11N ≤ 120K + 49`. -/
theorem pure_quartic_separator {ν k : ℕ}
    {f : Point (ν * 4) → ZMod 3} (hf : f ∈ low (ν * 4) k)
    (h : Isolates univ (polyEval (pureMatchPoly ν 4 (by decide))) f) :
    3 * (ν * 4) ≤ 4 * k := by
  simpa using pure_matching_separator (d := 4) (by decide) hf h

/-- Quartic blocks, weak-OR: `3N ≤ 8b`, against `11N ≤ 240b + 49`. -/
theorem pure_quartic_weakOR {ν b : ℕ}
    {F : Poly (ZMod 3) (Fin (ν * 4)) b}
    (h : WeakORPair (pureMatchPoly ν 4 (by decide)) F) :
    3 * (ν * 4) ≤ 8 * b := by
  simpa using pure_matching_weakOR (ν := ν) (d := 4) (by decide) h

end Mod6Statements.Design
