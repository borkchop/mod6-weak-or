import Mod6WeakOR.MultiParity
import Mod6WeakOR.PinnedWitt

open Finset
open scoped Classical

namespace Mod6Statements.Design.RankLadder
open Mod6Statements.Design
open MultiParity

/-! Polar rank at most `2*m - 2`.

Witt's lemma supplies `m` binary equations. `ParityGate m C` turns their
common kernel into a gate of degree `⌊(N - z + C)/2⌋`. The `2^m` label
classes then repeat the rank-six second shift: one class costs a single
allowance, and each of the other classes costs `2^(m+1)` allowances because
a large class splits across two active derivatives. -/

variable {m C N k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

def positiveRank (m : ℕ) (hq : DegLE 3 q) : Prop :=
  ∀ a, q a = 1 → polarRank hq a + 2 ≤ 2 * m

/-- Allowance `4k + C + 2 - N` coming from a gate of imbalance `C`. -/
def allowance (k C N : ℕ) : ℕ := 4 * k + C + 2 - N

lemma kernel_capacity (hgate : ParityGate m C) (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] (Point m))
    (ho : ∀ b, active f b → active f (b + a) → L b ≠ 0) :
    N + (fiber L 0).card ≤ 4 * k + C + 2 := by
  obtain ⟨g, hg, hg0, hzero⟩ := hgate L (fun x => if L x = 0 then 0 else 1)
    (by intro x hx; simp [hx])
  have hz : (f * fun x => f (x + a)) 0 ≠ 0 := by
    simpa using mul_ne_zero h.value ha.2
  have hs : ({0, a} : Finset (Point N)).card ≤ 2 ^ 1 := by simp [ha.1.symm]
  have hb := low_small_support (mixed_product (product hf (translate a hf)) hg)
    (mul_ne_zero hz hg0) hs
  have he : N ≤ k + k + (N + C - (fiber L 0).card) / 2 + 1 := by
    apply hb
    intro b hv
    simp only [Pi.mul_apply, mul_ne_zero_iff] at hv
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    have hba : b + a ≠ 0 := fun e => hn.2 (by
      simpa [add_assoc, bit_cancel] using congrArg (· + a) e)
    have ht := ho b ⟨hn.1, hv.1.1⟩ ⟨hba, hv.1.2⟩
    exact hv.2 (hzero b (by simp [ht]))
  have hdiv : 2 * ((N + C - (fiber L 0).card) / 2) ≤ N + C - (fiber L 0).card :=
    Nat.mul_div_le _ _
  have hzle : (fiber L 0).card ≤ N := by simpa using card_le_univ (fiber L 0)
  omega

lemma active_derivative_one (h : Isolates univ q f) {a b : Point N}
    (ha : active f a) (hb : active f b) (hba : active f (b + a)) : polarD q a b = 1 := by
  rw [polarD, active_one h ha, active_one h hb, active_one h hba]
  decide

lemma zero_capacity (hgate : ParityGate m C) (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] (Point m))
    (hz : ∀ x, L x = 0 → polarD q a x = 0) :
    N + (fiber L 0).card ≤ 4 * k + C + 2 := by
  apply kernel_capacity hgate hf h ha
  intro b hb hba he
  exact one_ne_zero ((active_derivative_one h ha hb hba).symm.trans (hz b he))

def repivot (L : Point N →ₗ[ZMod 2] (Point m)) (u : Point m) (j : Fin m) (s : Form N) :
    Point N →ₗ[ZMod 2] (Point m) :=
  L + (((LinearMap.proj j).comp L + s).smulRight u)

lemma repivot_zero {L : Point N →ₗ[ZMod 2] (Point m)} {u : Point m} {j : Fin m} {s : Form N}
    {x : Point N} (hu : u j = 1) (hx : L x = u) (hs : s x = 0) :
    repivot L u j s x = 0 := by
  change L x + (L x j + s x) • u = 0
  rw [hx, hs, hu, add_zero, one_smul, bit_cancel]

lemma repivot_cases {L : Point N →ₗ[ZMod 2] (Point m)} {u : Point m} {j : Fin m} {s : Form N}
    {x : Point N} (hu : u j = 1) (hx : repivot L u j s x = 0) :
    L x = 0 ∨ (L x = u ∧ s x = 0) := by
  change L x + (L x j + s x) • u = 0 at hx
  rcases zmod2_cases (L x j + s x) with he | he
  · left
    simpa [he] using hx
  rw [he, one_smul] at hx
  have ht : L x = u := by simpa [add_assoc, bit_cancel] using congrArg (· + u) hx
  rw [ht, hu] at he
  exact .inr ⟨ht, add_left_cancel (he.trans (add_zero _).symm)⟩

lemma value_on_fiber (hq : DegLE 3 q) (h0 : q 0 = 0) {a v x : Point N}
    {L : Point N →ₗ[ZMod 2] (Point m)} (hz : ∀ y, L y = 0 → polarD q a y = 0)
    (hv : polarD q a v = 0) (hx : L x = L v) :
    shiftBilin hq a v x = polarD q a x := by
  change T3 q a v x = _
  rw [← polarD_second h0, polarD, hv, hz (x + v) (by rw [map_add, hx, bit_cancel]),
    zero_add, add_zero]

lemma zero_fiber_capacity (hgate : ParityGate m C) (hq : DegLE 3 q) (hf : f ∈ low N k)
    (h : Isolates univ q f) {a : Point N} (ha : active f a)
    (L : Point N →ₗ[ZMod 2] (Point m))
    (hz : ∀ x, L x = 0 → polarD q a x = 0) (u : Point m) :
    ((zeroBits (polarD q a)).filter fun i => col L i = u).card ≤ allowance k C N := by
  by_cases hu : u = 0
  · subst u
    have hc := zero_capacity hgate hf h ha L hz
    apply le_trans _ (show (fiber L 0).card ≤ allowance k C N by
      simpa [allowance] using (by omega : (fiber L 0).card ≤ 4 * k + C + 2 - N))
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  by_cases he : ((zeroBits (polarD q a)).filter fun i => col L i = u).Nonempty
  · obtain ⟨i, hi⟩ := he
    have hv : polarD q a (Pi.single i 1) = 0 := (mem_filter.mp (mem_filter.mp hi).1).2
    have hvu : L (Pi.single i 1) = u := (mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have huj : u j = 1 := (zmod2_cases _).resolve_left hj
    let R := repivot L u j (shiftBilin hq a (Pi.single i 1))
    have hr (x) (hx : R x = 0) : polarD q a x = 0 := by
      rcases repivot_cases huj hx with ht | ⟨ht, hs⟩
      · exact hz x ht
      exact (value_on_fiber hq h.origin hz hv (ht.trans hvu.symm)).symm.trans hs
    have hc := zero_capacity hgate hf h ha R hr
    apply le_trans _ (show (fiber R 0).card ≤ allowance k C N by
      simpa [allowance] using (by omega : (fiber R 0).card ≤ 4 * k + C + 2 - N))
    apply card_le_card
    intro r hmem
    have hx : L (Pi.single r 1) = u := (mem_filter.mp hmem).2
    have hx0 : polarD q a (Pi.single r 1) = 0 := (mem_filter.mp (mem_filter.mp hmem).1).2
    exact mem_filter.mpr ⟨mem_univ _, repivot_zero huj hx
      ((value_on_fiber hq h.origin hz hv (hx.trans hvu.symm)).trans hx0)⟩
  simp [allowance, not_nonempty_iff_eq_empty.mp he]

lemma kernel_forms (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a + 2 ≤ 2 * m) :
    ∃ L : Point N →ₗ[ZMod 2] (Point m), ∀ x, L x = 0 → polarD q a x = 0 := by
  obtain ⟨L, _, hl⟩ := pinned_deriv_forms (m := m) hq h0 a 0 (polarD_origin h0 a) hr
  exact ⟨LinearMap.pi L, fun x hx => hl x (fun i => congrFun hx i)⟩

theorem zero_bits_bound (hgate : ParityGate m C) (hq : DegLE 3 q) (hr : positiveRank m hq)
    (hf : f ∈ low N k) (h : Isolates univ q f) {a : Point N} (ha : active f a) :
    (zeroBits (polarD q a)).card ≤ 2 ^ m * allowance k C N := by
  obtain ⟨L, hz⟩ := kernel_forms hq h.origin a (hr a (active_one h ha))
  have hm : Set.MapsTo (col L) ↑(zeroBits (polarD q a)) ↑(univ : Finset (Point m)) :=
    fun i _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans (sum_le_card_nsmul _ _ (allowance k C N)
    (fun u _ => zero_fiber_capacity hgate hq hf h ha L hz u))
  rw [card_univ, card_bool, smul_eq_mul]

lemma hit_large_fiber (hgate : ParityGate m C) (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] (Point m))
    (hz : ∀ x, L x = 0 → polarD q a x = 0) {u : Point m}
    (hu : u ≠ 0) (hl : allowance k C N < (fiber L u).card) :
    ∃ b, active f b ∧ active f (b + a) ∧ L b = u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have huj : u j = 1 := (zmod2_cases _).resolve_left hj
  let R := repivot L u j 0
  have hs : fiber L u ⊆ fiber R 0 := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, repivot_zero huj (mem_filter.mp hi).2 rfl⟩
  by_contra! hn
  have hc : N + (fiber R 0).card ≤ 4 * k + C + 2 := by
    apply kernel_capacity hgate hf h ha
    intro b hb hba he
    rcases repivot_cases huj he with ht | ⟨ht, _⟩
    · exact one_ne_zero ((active_derivative_one h ha hb hba).symm.trans (hz b ht))
    exact hn b hb hba ht
  have := card_le_card hs
  simp only [allowance] at hl
  omega

lemma fiber_cover (h : Isolates univ q f) {a b : Point N}
    (ha : active f a) (hb : active f b) (hba : active f (b + a))
    (L : Point N →ₗ[ZMod 2] (Point m)) (hz : ∀ x, L x = 0 → polarD q a x = 0) :
    fiber L (L b) ⊆ zeroBits (polarD q b) ∪ zeroBits (polarD q (b + a)) := by
  intro i hi
  let x : Point N := Pi.single i 1
  have he : L x = L b := (mem_filter.mp hi).2
  have ht := hz (x + b) (by rw [map_add, he, bit_cancel])
  rw [polarD, active_one h ha, add_assoc x b a] at ht
  have hc : polarD q b x = 0 ∨ polarD q (b + a) x = 0 := by
    rw [polarD, polarD, active_one h hb, active_one h hba]
    exact (by decide : ∀ r s t : ZMod 2, t + s + 1 = 0 → s + r + 1 = 0 ∨ t + r + 1 = 0) _ _ _ ht
  exact hc.elim (fun e => mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩))
    (fun e => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e⟩))

/-- One nonzero label costs two full zero-bit budgets, hence `2^(m+1)` allowances. -/
theorem fiber_bound (hgate : ParityGate m C) (hq : DegLE 3 q) (hr : positiveRank m hq)
    (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] (Point m))
    (hz : ∀ x, L x = 0 → polarD q a x = 0) {u : Point m} (hu : u ≠ 0) :
    (fiber L u).card ≤ 2 ^ (m + 1) * allowance k C N := by
  by_cases hl : allowance k C N < (fiber L u).card
  · obtain ⟨b, hb, hba, he⟩ := hit_large_fiber hgate hf h ha L hz hu hl
    rw [← he]
    calc
      (fiber L (L b)).card
          ≤ (zeroBits (polarD q b) ∪ zeroBits (polarD q (b + a))).card :=
        card_le_card (fiber_cover h ha hb hba L hz)
      _ ≤ (zeroBits (polarD q b)).card + (zeroBits (polarD q (b + a))).card :=
        card_union_le _ _
      _ ≤ 2 ^ m * allowance k C N + 2 ^ m * allowance k C N :=
        add_le_add (zero_bits_bound hgate hq hr hf h hb)
          (zero_bits_bound hgate hq hr hf h hba)
      _ = 2 ^ (m + 1) * allowance k C N := by
        rw [← two_mul, ← mul_assoc, mul_comm 2 (2 ^ m), ← pow_succ]
  · calc
      (fiber L u).card ≤ allowance k C N := by omega
      _ ≤ 2 ^ (m + 1) * allowance k C N :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- `1 + (2^m - 1) * 2^(m+1)` allowances cover every coordinate. -/
def classConst (m : ℕ) : ℕ := 1 + (2 ^ m - 1) * 2 ^ (m + 1)

theorem density_separator (hgate : ParityGate m C) (_hm : 0 < m) (hq : DegLE 3 q)
    (hr : positiveRank m hq) (hf : f ∈ low N k) (h : Isolates univ q f) :
    (classConst m + 1) * N ≤ classConst m * (4 * k + C + 2) := by
  by_cases hn : k < N
  · obtain ⟨a, _, ha, hf'⟩ := next_point hf h.value (U := univ) (by simpa)
    have hv : active f a := ⟨ha, hf'⟩
    obtain ⟨L, hz⟩ := kernel_forms hq h.origin a (hr a (active_one h hv))
    have hc := zero_capacity hgate hf h hv L hz
    let S := univ.erase (0 : Point m)
    have hs : S.card = 2 ^ m - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, card_bool]
    let H := 4 * k + C + 2
    have ht : ∑ u ∈ S, (fiber L u).card ≤
        (2 ^ m - 1) * (2 ^ (m + 1) * allowance k C N) := by
      apply le_trans (sum_le_card_nsmul _ _ (2 ^ (m + 1) * allowance k C N) ?_)
        (by rw [hs, smul_eq_mul])
      intro u hu
      exact fiber_bound hgate hq hr hf h hv L hz (mem_erase.mp hu).1
    have hallow : allowance k C N = H - N := by
      unfold allowance H
      rfl
    have he : (∑ u ∈ S, (fiber L u).card) + (fiber L 0).card = N := by
      unfold S
      rw [sum_erase_add _ _ (mem_univ _)]
      simpa using fiber_sum L univ
    set s := ∑ u ∈ S, (fiber L u).card
    set z := (fiber L 0).card
    have hcoef : (2 ^ m - 1) * 2 ^ (m + 1) = classConst m - 1 := by
      unfold classConst
      rw [Nat.add_sub_cancel_left]
    have hsle : s ≤ (classConst m - 1) * (H - N) := by
      have ht' : s ≤ ((2 ^ m - 1) * 2 ^ (m + 1)) * allowance k C N := by
        have : (2 ^ m - 1) * (2 ^ (m + 1) * allowance k C N) =
            ((2 ^ m - 1) * 2 ^ (m + 1)) * allowance k C N := by ring
        simpa [s, this] using ht
      rw [hcoef, hallow] at ht'
      exact ht'
    have hNleH : N ≤ H := by
      have hc' : N + z ≤ H := by simpa [H, z] using hc
      exact (Nat.le_add_right N z).trans hc'
    have hzle : z ≤ H - N := by
      have hc' : N + z ≤ H := by simpa [H, z] using hc
      exact Nat.le_sub_of_add_le (by simpa [add_comm] using hc')
    have hback : classConst m - 1 + 1 = classConst m :=
      Nat.sub_add_cancel (by unfold classConst; omega)
    have hsum : N ≤ classConst m * (H - N) := by
      have hN : N = s + z := by simpa [s, z] using he.symm
      calc
        N = s + z := hN
        _ ≤ (classConst m - 1) * (H - N) + (H - N) := Nat.add_le_add hsle hzle
        _ = (classConst m - 1 + 1) * (H - N) := by ring
        _ = classConst m * (H - N) := by rw [hback]
    calc
      (classConst m + 1) * N = N + classConst m * N := by ring
      _ ≤ classConst m * (H - N) + classConst m * N := Nat.add_le_add_right hsum _
      _ = classConst m * ((H - N) + N) := by ring
      _ = classConst m * H := by rw [Nat.sub_add_cancel hNleH]
      _ = classConst m * (4 * k + C + 2) := by simp [H]
  have hNk : N ≤ k := by omega
  have hpos : 1 ≤ classConst m := by simp [classConst]
  have h4 : classConst m + 1 ≤ 4 * classConst m := by omega
  have hleft : (classConst m + 1) * N ≤ (classConst m + 1) * k :=
    Nat.mul_le_mul_left _ hNk
  have hmid : (classConst m + 1) * k ≤ (4 * classConst m) * k :=
    Nat.mul_le_mul_right _ h4
  have hfour : (4 * classConst m) * k = classConst m * (4 * k) := by ring
  have hrest : classConst m * (4 * k) ≤ classConst m * (4 * k + C + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem pinned_gate (hgate : ParityGate m C) (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a + 2 ≤ 2 * m) {i : Fin N} (hi : polarD q a (Pi.single i 1) = 0) :
    GateAt (polarD q a) ((N + C - 1) / 2) := by
  obtain ⟨L, hL, hz⟩ := pinned_deriv_forms (m := m) hq h0 a _ hi hr
  let A := LinearMap.pi L
  have hzA (x) (hx : A x = 0) : polarD q a x = 0 := hz x (fun j => congrFun hx j)
  have hone : 1 ≤ (fiber A 0).card :=
    Nat.succ_le_of_lt (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, funext hL⟩⟩)
  have hle : (N + C - (fiber A 0).card) / 2 ≤ (N + C - 1) / 2 := by
    apply Nat.div_le_div_right
    have : (fiber A 0).card ≤ N := by simpa using card_le_univ (fiber A 0)
    omega
  exact gateAt_mono hle (hgate A (polarD q a) hzA)

theorem pinned_separator (hgate : ParityGate m C) (hC : 1 ≤ C) (hq : DegLE 3 q)
    (hr : positiveRank m hq) (hf : f ∈ low N k) (h : Isolates univ q f) :
    N ≤ 4 * k + C + 1 := by
  by_contra! ht
  obtain ⟨a, b, c, hp⟩ := active_plane hf h.value (by omega)
  let i : Fin N := ⟨0, by omega⟩
  apply fano_cover h.origin hq a b c (Pi.single i 1)
  apply plane_mono hp
  intro v hv he
  have hg := pinned_gate hgate hq h.origin v (hr v (active_one h hv)) he
  have hs := (active_short hf h (Nat.lt_succ_self k) v hv).2
  have hdiv : 2 * ((N + C - 1) / 2) ≤ N + C - 1 := Nat.mul_div_le _ _
  have := gate_obstruction hg hs
  omega

/-- Every normalized binary cubic of polar rank at most `2r` satisfies
`N ≤ 8k + 2^r + 1`. -/
theorem polar_rank_general_weakOR {r : ℕ} {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 2 * r) :
    N ≤ 8 * k + 2 ^ r + 1 := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have hsep := pinned_separator (multi_parity_spec (m := r + 1) (Nat.succ_pos _))
      (Nat.one_le_two_pow) (degLE_polyEval Q)
      (fun a ha => by have := hr a ha; omega) hf hi
  rw [Nat.add_sub_cancel, show 4 * (2 * k) = 8 * k by ring] at hsep
  exact hsep

/-- The same hypothesis strictly beats slope 8. The leading ratio is
`8 * M / (M + 1)` with `M = classConst (r + 1)`. -/
theorem polar_rank_general_density_weakOR {r : ℕ} {Q : Cubic N}
    {F : Poly (ZMod 3) (Fin N) k} (h : WeakORPair Q F)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 2 * r) :
    (classConst (r + 1) + 1) * N ≤ classConst (r + 1) * (8 * k + 2 ^ r + 2) := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have hden := density_separator (multi_parity_spec (m := r + 1) (Nat.succ_pos _))
      (Nat.succ_pos _) (degLE_polyEval Q)
      (fun a ha => by have := hr a ha; omega) hf hi
  rw [Nat.add_sub_cancel, show 4 * (2 * k) = 8 * k by ring] at hden
  exact hden

theorem polar_rank_general_beats_eight (r : ℕ) :
    classConst (r + 1) * 8 < (classConst (r + 1) + 1) * 8 := by
  have : classConst (r + 1) * 8 + 8 = (classConst (r + 1) + 1) * 8 := by ring
  omega

end Mod6Statements.Design.RankLadder
