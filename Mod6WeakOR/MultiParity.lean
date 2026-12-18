import Mod6WeakOR.PolarRankFour

open Finset
open scoped symmDiff

namespace Mod6Statements.Design.MultiParity

/-! Parity gates for an arbitrary number of binary linear equations.

Equal nonzero columns are paired, and a subset `T` of the odd column types
balances every character. With `z` zero columns the resulting gate has degree
at most `⌊(N - z + C)/2⌋`. The empty shift gives `C = 2^(m-1)`. For five
equations the binomial tail on the `32` characters improves this to `C = 9`. -/

section Generic
variable {m N : ℕ}

def row (L : Point N →ₗ[ZMod 2] (Point m)) (u : Point m) : Idx N :=
  univ.filter fun j => dotL u (L (Pi.single j 1)) = 1

lemma char_cancel {w : Point m} (hw : w ≠ 0) :
    (∑ u : Point m, if dotL u w = 0 then (1 : ZMod 3) else -1) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hi' : w i = 1 := (zmod2_cases _).resolve_left hi
  let p := fun u : Point m => if dotL u w = 0 then (1 : ZMod 3) else -1
  have he : (∑ u, p u) = ∑ u, -p u := by
    apply Fintype.sum_equiv (Equiv.addRight (Pi.single i 1))
    intro u
    have hs : dotL (u + Pi.single i 1) w = dotL u w + 1 := by
      simp [dotL, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, hi']
    simp only [p, Equiv.coe_addRight, hs]
    exact (by decide : ∀ c : ZMod 2, (if c = 0 then (1 : ZMod 3) else -1) =
      -(if c + 1 = 0 then 1 else -1)) _
  rw [sum_neg_distrib] at he
  exact (by decide : ∀ a : ZMod 3, a = -a → a = 0) _ he

lemma gate_from_rows (L : Point N →ₗ[ZMod 2] (Point m)) (Q : Point N → ZMod 2)
    (hz : ∀ x, L x = 0 → Q x = 0) (H : Idx N) {k : ℕ}
    (hd : ∀ u, (H ∆ row L u).card ≤ k) : GateAt Q k := by
  let f := fun x => ∑ u : Point m, signSum (H ∆ row L u) x
  have hf : f ∈ low N k := by
    have : f = ∑ u : Point m, signSum (H ∆ row L u) := by
      funext x
      simp [f, Finset.sum_apply]
    rw [this]
    exact sum_mem fun u _ => sign_low (hd u)
  refine ⟨f, hf, ?_, ?_⟩
  · have h0 : f 0 = ∑ u : Point m, (1 : ZMod 3) := by
      simp [f, signSum]
    rw [h0, sum_const, card_univ, card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow]
    exact pow_ne_zero m (by decide : (2 : ZMod 3) ≠ 0)
  intro x hx
  have hw : L x ≠ 0 := fun h => hx (hz x h)
  have he (u : Point m) : signSum (H ∆ row L u) x = signSum H x *
      (if dotL u (L x) = 0 then 1 else -1) := by
    have h := form_coords ((dotL u).comp L) x
    rw [← sign_mul]
    exact congrArg (fun b : ZMod 2 => signSum H x * (if b = 0 then 1 else -1)) h.symm
  simp only [f, he, ← mul_sum, char_cancel hw, mul_zero]

def col (L : Point N →ₗ[ZMod 2] (Point m)) (i : Fin N) := L (Pi.single i 1)

def fiber (L : Point N →ₗ[ZMod 2] (Point m)) (v : Point m) :=
  univ.filter fun i => col L i = v

def oddSet (L : Point N →ₗ[ZMod 2] (Point m)) :=
  univ.filter fun v => v ≠ 0 ∧ (fiber L v).card % 2 = 1

lemma fiber_sum (L : Point N →ₗ[ZMod 2] (Point m)) (D : Idx N) :
    ∑ v, (D ∩ fiber L v).card = D.card := by
  have h (v) : D ∩ fiber L v = D.filter fun i => col L i = v := by
    ext i
    simp [fiber]
  simp only [h]
  exact (card_eq_sum_card_fiberwise (f := col L) (t := univ)
    (s := D) (fun _ _ => mem_univ _)).symm

def takeCount (L : Point N →ₗ[ZMod 2] (Point m)) (T : Finset (Point m)) (v : Point m) : ℕ :=
  if v = 0 then 0 else (fiber L v).card / 2 + if v ∈ T then 1 else 0

lemma split_fibers (L : Point N →ₗ[ZMod 2] (Point m)) {T : Finset (Point m)}
    (ht : T ⊆ oddSet L) :
    ∃ H : Idx N, ∀ v, (H ∩ fiber L v).card = takeCount L T v := by
  have hw (v) : takeCount L T v ≤ (fiber L v).card := by
    unfold takeCount
    by_cases h : v ∈ T
    · obtain ⟨hv, ho⟩ := (mem_filter.mp (ht h)).2
      rw [ite_eq_right hv, ite_eq_left h]
      omega
    rw [ite_eq_right h]
    split <;> omega
  choose P hp hc using fun v => exists_subset_card_eq (hw v)
  refine ⟨univ.filter fun i => i ∈ P (col L i), fun v => ?_⟩
  rw [← hc]
  apply congrArg Finset.card
  ext i
  constructor
  · intro h
    obtain ⟨hi, hv⟩ := mem_inter.mp h
    have he := (mem_filter.mp hv).2
    exact he ▸ (mem_filter.mp hi).2
  intro h
  have hv := hp v h
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
  rwa [(mem_filter.mp hv).2]

lemma shifted_piece (L : Point N →ₗ[ZMod 2] (Point m)) (H : Idx N) (u v : Point m) :
    (H ∆ row L u) ∩ fiber L v =
      if dotL u v = 1 then fiber L v \ H else H ∩ fiber L v := by
  ext i
  by_cases hv : col L i = v
  · have hi : i ∈ row L u ↔ dotL u v = 1 := by
      change i ∈ univ.filter (fun j => dotL u (col L j) = 1) ↔ _
      simp [hv]
    split <;> simp_all [mem_symmDiff, fiber]
  split <;> simp [fiber, hv]

def hit (O : Finset (Point m)) (u : Point m) := O.filter fun v => dotL u v = 1

lemma hit_card_le (hm : 0 < m) (O : Finset (Point m)) (u : Point m) :
    (hit O u).card ≤ 2 ^ (m - 1) := by
  by_cases hu : u = 0
  · simp [hit, hu, dotL]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have he : dotL u (Pi.single i 1) ≠ 0 := by simpa [dotL, Pi.single_apply] using hi
  apply le_trans _ (balanced_count hm _ (map_add (dotL u)) he).2.le
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hv).2]; exact one_ne_zero⟩

lemma piece_count (L : Point N →ₗ[ZMod 2] (Point m)) {T : Finset (Point m)}
    (ht : T ⊆ oddSet L) {H : Idx N}
    (hs : ∀ v, (H ∩ fiber L v).card = takeCount L T v) (u v : Point m) :
    2 * ((H ∆ row L u) ∩ fiber L v).card + (if v ∈ oddSet L then 1 else 0) +
      (if v = 0 then (fiber L v).card else 0) =
      (fiber L v).card + 2 * (if v ∈ T ∆ hit (oddSet L) u then 1 else 0) := by
  have hdiff : (fiber L v \ H).card = (fiber L v).card - takeCount L T v := by
    rw [card_sdiff, hs]
  rw [shifted_piece]
  by_cases hv : v = 0
  · subst v
    have hn : (0 : Point m) ∉ T := fun h => (mem_filter.mp (ht h)).2.1 rfl
    simp [hn, hit, oddSet, mem_symmDiff, hs, takeCount]
  have hh : v ∈ oddSet L ↔ (fiber L v).card % 2 = 1 := by simp [oddSet, hv]
  have he : v ∈ T → (fiber L v).card % 2 = 1 := fun h => hh.mp (ht h)
  by_cases ht' : v ∈ T
  · have ho := he ht'
    by_cases hb : dotL u v = 1 <;>
      simp [hv, hb, hs, hdiff, mem_symmDiff, hit, ht', hh, ho, takeCount] <;> omega
  by_cases hb : dotL u v = 1 <;> by_cases ho : (fiber L v).card % 2 = 1 <;>
    simp [hv, hb, hs, hdiff, mem_symmDiff, hit, ht', hh, ho, takeCount] <;> omega

/-- A shift whose symmetric differences stay within `|O| + C` produces the gate. -/
theorem parity_gate_of_shift {C : ℕ} (hm : 0 < m)
    (hshift : ∀ (O : Finset (Point m)) (B : Point m → Finset (Point m)),
      (∀ u, B u ⊆ O) → (∀ u, (B u).card ≤ 2 ^ (m - 1)) →
        ∃ T ⊆ O, ∀ u, 2 * (T ∆ B u).card ≤ O.card + C)
    (L : Point N →ₗ[ZMod 2] (Point m)) {Q : Point N → ZMod 2}
    (hz : ∀ x, L x = 0 → Q x = 0) :
    GateAt Q ((N + C - (fiber L 0).card) / 2) := by
  obtain ⟨T, ht, hgood⟩ := hshift (oddSet L) (hit (oddSet L))
    (fun _ => filter_subset _ _) (fun u => hit_card_le hm _ u)
  obtain ⟨H, hs⟩ := split_fibers L ht
  apply gate_from_rows L Q hz H
  intro u
  have he := sum_congr (s₁ := univ) rfl (fun v _ => piece_count L ht hs u v)
  have hsum : ∑ v, (fiber L v).card = N := by simpa using fiber_sum L univ
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    fiber_sum, hsum, sum_ite_eq', ite_eq_left (mem_univ _)] at he
  have hu (s : Finset (Point m)) : univ.filter (fun i => i ∈ s) = s := by ext; simp
  simp only [sum_boole, hu, Nat.cast_id] at he
  have := hgood u
  omega

/-- The empty shift meets imbalance `2^(m-1)`, since every character section
has size at most half the label space and at most `|O|`. -/
theorem half_shift (O : Finset (Point m)) (B : Point m → Finset (Point m))
    (hb : ∀ u, B u ⊆ O) (hw : ∀ u, (B u).card ≤ 2 ^ (m - 1)) :
    ∃ T ⊆ O, ∀ u, 2 * (T ∆ B u).card ≤ O.card + 2 ^ (m - 1) := by
  refine ⟨∅, empty_subset _, fun u => ?_⟩
  have he : (∅ : Finset (Point m)) ∆ B u = B u := by ext; simp [mem_symmDiff]
  rw [he]
  have h1 := card_le_card (hb u)
  have h2 := hw u
  omega

/-- Any `m` binary equations, with `z` zero columns, admit a gate of degree
`⌊(N - z + 2^(m-1))/2⌋`. -/
theorem multi_parity_gate (hm : 0 < m) (L : Point N →ₗ[ZMod 2] (Point m))
    {Q : Point N → ZMod 2} (hz : ∀ x, L x = 0 → Q x = 0) :
    GateAt Q ((N + 2 ^ (m - 1) - (fiber L 0).card) / 2) :=
  parity_gate_of_shift hm half_shift L hz

/-- The gate supplied to the polar-rank ladder: degree
`⌊(N - z + C)/2⌋` for every tuple of `m` forms. -/
def ParityGate (m C : ℕ) : Prop :=
  ∀ ⦃N : ℕ⦄ (L : Point N →ₗ[ZMod 2] (Point m)) (Q : Point N → ZMod 2),
    (∀ x, L x = 0 → Q x = 0) →
      GateAt Q ((N + C - (fiber L 0).card) / 2)

theorem multi_parity_spec (hm : 0 < m) : ParityGate m (2 ^ (m - 1)) := by
  intro _ L _ hQ
  exact multi_parity_gate hm L hQ

end Generic

/-! Five equations. Thirty-two characters and sections of size at most 16
leave a shift of imbalance 9: the binomial tail covers up to 22 odd types,
and the empty shift covers the rest. -/

def tailCount (s : ℕ) : ℕ :=
  ∑ j ∈ range (s + 1), s.choose j * (if s + 9 < 2 * j then 1 else 0)

theorem tail_small (s : ℕ) (hs : s ≤ 22) : 32 * tailCount s < 2 ^ s := by
  interval_cases s <;> decide

def bad (O B : Finset (Point 5)) :=
  O.powerset.filter fun T => O.card + 9 < 2 * (T ∆ B).card

lemma bad_card {O B : Finset (Point 5)} (hb : B ⊆ O) : (bad O B).card ≤ tailCount O.card := by
  let A := O.powerset.filter fun T => O.card + 9 < 2 * T.card
  have ha : A.card = tailCount O.card := by
    unfold A
    rw [card_filter]
    exact sum_powerset_apply_card (x := O)
      (fun j => if O.card + 9 < 2 * j then (1 : ℕ) else 0)
  rw [← ha]
  apply card_le_card_of_injOn (fun T => T ∆ B)
  · intro T ht
    obtain ⟨hs, hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (symmDiff_subset_union.trans (union_subset (mem_powerset.mp hs) hb)), hd⟩
  intro T _ U _ he
  simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ B) he

theorem five_shift (O : Finset (Point 5)) (B : Point 5 → Finset (Point 5))
    (hb : ∀ u, B u ⊆ O) (hw : ∀ u, (B u).card ≤ 16) :
    ∃ T ⊆ O, ∀ u, 2 * (T ∆ B u).card ≤ O.card + 9 := by
  by_cases hs : O.card ≤ 22
  · have hlt : (univ.biUnion fun u => bad O (B u)).card < O.powerset.card := by
      apply lt_of_le_of_lt card_biUnion_le
      apply lt_of_le_of_lt (sum_le_card_nsmul _ _ (tailCount O.card)
        (fun u _ => bad_card (hb u)))
      rw [card_univ, card_bool, smul_eq_mul, card_powerset]
      exact tail_small _ hs
    obtain ⟨T, ht, hg⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨T, mem_powerset.mp ht, fun u => ?_⟩
    exact le_of_not_gt fun e => hg (mem_biUnion.mpr ⟨u, mem_univ _, mem_filter.mpr ⟨ht, e⟩⟩)
  refine ⟨∅, empty_subset _, fun u => ?_⟩
  have he : (∅ : Finset (Point 5)) ∆ B u = B u := by ext; simp [mem_symmDiff]
  rw [he]
  have := hw u
  omega

/-- Five binary equations, with `z` zero columns, admit a gate of degree
`⌊(N - z + 9)/2⌋`. -/
theorem five_parity_gate {N : ℕ} (L : Point N →ₗ[ZMod 2] (Point 5))
    {Q : Point N → ZMod 2} (hz : ∀ x, L x = 0 → Q x = 0) :
    GateAt Q ((N + 9 - (fiber L 0).card) / 2) :=
  parity_gate_of_shift (m := 5) (by decide) five_shift L hz

theorem five_parity_spec : ParityGate 5 9 := by
  intro _ L _ hQ
  exact five_parity_gate L hQ

end Mod6Statements.Design.MultiParity
