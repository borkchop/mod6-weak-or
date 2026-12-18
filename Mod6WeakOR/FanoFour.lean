import Mod6WeakOR.FanoColumns

open Finset
open scoped symmDiff

namespace Mod6Statements.Design

/-! Three parity constraints, and the Fano planes they remove.

The character imbalance of an odd set of column types in `F₂³` is at most
`2 + (|O| mod 2)`. Eight characters times the half-selecting character sum
to `2` on the common kernel and to `0` off it. Twice the degree is
`N - z + b(O)`, inside `gateBudget` when `z ≥ 2`, and when `z ≥ 1` unless
`4 ∣ N`. Types lying in a coordinate `2`-flat improve an odd imbalance to
`1`, so one zero column fits at every arity.

`gated_separator` and `gated_weakOR` do not read the degree of `Q`. They
give `N / 4 ≤ K` and `N ≤ 8k + 3` once every positive derivative admits
a gate. Feeding a polar form of rank `≤ 2` or `≤ 4` into these three
forms is not proved here. A zero unit of rank at most four sits in an
isotropic subspace of codimension at most two, and the quadratic is
linear there, so the kernel has codimension at most three. Until that
subspace is constructed, `12, 16, 20, 24, 28, 32` stay open at polar
rank four: one zero column does not feed the gate when `4 ∣ N`. -/

variable {N : ℕ}

abbrev V3 := Fin 3 → ZMod 2

def dot3 (u v : V3) : ZMod 2 := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def chiZ (u v : V3) : ℤ := if dot3 u v = 0 then 1 else -1

def walsh (ε : V3 → ℤ) (O : Finset V3) (u : V3) : ℤ :=
  ∑ v ∈ O, ε v * chiZ u v

def b0 : V3 := ![1, 0, 0]
def b1 : V3 := ![0, 1, 0]
def b2 : V3 := ![0, 0, 1]

def nz3 : Finset V3 := univ.filter (fun v => v ≠ 0)

lemma chiZ_pm (u v : V3) : chiZ u v = 1 ∨ chiZ u v = -1 := by
  unfold chiZ; split_ifs <;> simp

lemma chiZ_le_one (u v : V3) : chiZ u v ≤ 1 := by
  unfold chiZ; split_ifs <;> norm_num

lemma chiZ_add (u v w : V3) : chiZ u (v + w) = chiZ u v * chiZ u w := by
  revert u v w; decide

lemma add_self_v (x : V3) : x + x = 0 := by
  ext i; exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

lemma add_swap (x y : V3) : (x + y) + y = x := by
  ext i; exact (by decide : ∀ a b : ZMod 2, (a + b) + b = a) _ _

lemma nz_card : nz3.card = 7 := by
  decide

lemma plane3_card : ({b0, b1, b0 + b1} : Finset V3).card = 3 := by
  decide

set_option maxHeartbeats 2000000 in
lemma sum_chi_nz (u : V3) :
    (∑ v ∈ nz3, chiZ u v) = if u = 0 then (7 : ℤ) else -1 := by
  revert u; decide

lemma nz_in_plane (v : V3) (hv : v ≠ 0) (h2 : v 2 = 0) :
    v = b0 ∨ v = b1 ∨ v = b0 + b1 := by
  revert v; decide

lemma budget_le {z s N : ℕ} (hzN : z ≤ N) (hp : s % 2 = (N - z) % 2)
    (h : 2 ≤ z ∨ 1 ≤ z ∧ ¬ 4 ∣ N) : 2 + s % 2 ≤ z + N % 4 := by
  have hN := Nat.div_add_mod N 4
  have hz := Nat.div_add_mod z 2
  have hs := Nat.div_add_mod (N - z) 2
  have hsub : N - z + z = N := Nat.sub_add_cancel hzN
  have h4 : N % 4 < 4 := Nat.mod_lt _ (by decide)
  have hs2 : s % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs0 <;>
    rcases h with h2 | ⟨h1, h4d⟩ <;>
    interval_cases N % 4 <;> omega

lemma flat_budget_le {z s N : ℕ} (hz : 1 ≤ z) (hzN : z ≤ N)
    (hp : s % 2 = (N - z) % 2) :
    (if s % 2 = 1 then 1 else 2) ≤ z + N % 4 := by
  have hN := Nat.div_add_mod N 4
  have hz2 := Nat.div_add_mod z 2
  have hs := Nat.div_add_mod (N - z) 2
  have hsub : N - z + z = N := Nat.sub_add_cancel hzN
  rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs0
  · rw [hs0]
    simp
    have hpar : (N - z) % 2 = 0 := by rw [← hp, hs0]
    have h4 : N % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hmod : N % 4
    · have hNeven : N % 2 = 0 := by omega
      have hz2le : 2 ≤ z := by omega
      omega
    · omega
    · omega
    · omega
  · rw [hs0]
    simp
    omega

/-- Nonzero cube, in a fixed order, so the signing below is computable. -/
def nzList : List V3 := [b0, b1, b0 + b1, b2, b0 + b2, b1 + b2, b0 + b1 + b2]

def firstOf (O : Finset V3) : V3 :=
  match nzList.filter (fun v => v ∈ O) with
  | v :: _ => v
  | [] => 0

def compOf (O : Finset V3) : List V3 :=
  nzList.filter (fun v => v ∉ O)

/-- One signing per odd-type set. Cardinality at most 3 uses all `+1`,
cardinality at least 5 uses all `-1`, and cardinality 4 uses the complement
coset sign when that complement sums to zero. -/
def epsOf (O : Finset V3) : V3 → ℤ :=
  if O.card ≤ 3 then fun _ => 1
  else if 5 ≤ O.card then fun _ => -1
  else
    match compOf O with
    | v1 :: v2 :: v3 :: _ =>
        if v1 + v2 + v3 = 0 then
          fun v => if v = firstOf O + v3 then -1 else 1
        else fun _ => -1
    | _ => fun _ => -1

def epsPlane (O : Finset V3) : V3 → ℤ :=
  if O.card = 3 then fun v => if v = b0 + b1 then -1 else 1 else fun _ => 1

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma sign_bound : ∀ O : Finset V3, O ⊆ nz3 → ∀ u : V3,
    walsh (epsOf O) O u ≤ (2 + O.card % 2 : ℤ) := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma sign_bound_plane : ∀ O : Finset V3, O ⊆ ({b0, b1, b0 + b1} : Finset V3) → ∀ u : V3,
    walsh (epsPlane O) O u ≤ (if O.card % 2 = 1 then 1 else 2 : ℤ) := by
  decide

lemma epsOf_pm (O : Finset V3) (v : V3) : epsOf O v = 1 ∨ epsOf O v = -1 := by
  unfold epsOf
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · cases h : compOf O with
      | nil => exact Or.inr rfl
      | cons v1 t =>
        cases t with
        | nil => exact Or.inr rfl
        | cons v2 t =>
          cases t with
          | nil => exact Or.inr rfl
          | cons v3 _ =>
            by_cases hs : v1 + v2 + v3 = 0
            · by_cases hv : v = firstOf O + v3 <;> simp [h, hs, hv]
            · simp [h, hs]

lemma epsPlane_pm (O : Finset V3) (v : V3) : epsPlane O v = 1 ∨ epsPlane O v = -1 := by
  unfold epsPlane; by_cases h : O.card = 3 <;> by_cases hv : v = b0 + b1 <;> simp [h, hv]

lemma exists_signs (O : Finset V3) (hO : O ⊆ nz3) :
    ∃ ε : V3 → ℤ, (∀ v, ε v = 1 ∨ ε v = -1) ∧
      ∀ u, walsh ε O u ≤ (2 + O.card % 2 : ℤ) :=
  ⟨epsOf O, epsOf_pm O, fun u => sign_bound O hO u⟩

lemma exists_signs_plane (O : Finset V3)
    (hO : O ⊆ ({b0, b1, b0 + b1} : Finset V3)) :
    ∃ ε : V3 → ℤ, (∀ v, ε v = 1 ∨ ε v = -1) ∧
      ∀ u, walsh ε O u ≤ (if O.card % 2 = 1 then 1 else 2 : ℤ) :=
  ⟨epsPlane O, epsPlane_pm O, fun u => sign_bound_plane O hO u⟩

lemma two_gateBudget (M : ℕ) : 2 * gateBudget M = M + M % 4 := by
  unfold gateBudget
  have h := Nat.div_add_mod M 4
  omega

lemma sign_mul (A B : Finset (Fin N)) (x : Point N) :
    signSum A x * signSum B x = signSum (A ∆ B) x := by
  have hsum : (∑ i ∈ A ∆ B, x i) = (∑ i ∈ A, x i) + (∑ i ∈ B, x i) := by
    have hdis : Disjoint (A \ B) (B \ A) := by
      rw [disjoint_left]
      intro a ha hb
      exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    rw [symmDiff_def, sum_union hdis]
    have hAdis : Disjoint (A \ B) (A ∩ B) := by
      rw [disjoint_left]
      intro a ha hb
      exact (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
    have hBdis : Disjoint (B \ A) (A ∩ B) := by
      rw [disjoint_left]
      intro a ha hb
      exact (mem_sdiff.mp ha).2 (mem_inter.mp hb).1
    have hA := sum_union (f := fun i => x i) hAdis
    have hB := sum_union (f := fun i => x i) hBdis
    have hAu : (A \ B) ∪ (A ∩ B) = A := by
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
      · intro hA
        by_cases hB : i ∈ B
        · exact Or.inr ⟨hA, hB⟩
        · exact Or.inl ⟨hA, hB⟩
    have hBu : (B \ A) ∪ (A ∩ B) = B := by
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro (⟨hB, _⟩ | ⟨_, hB⟩) <;> exact hB
      · intro hB
        by_cases hA : i ∈ A
        · exact Or.inr ⟨hA, hB⟩
        · exact Or.inl ⟨hB, hA⟩
    rw [hAu] at hA
    rw [hBu] at hB
    have hinter : (∑ i ∈ A ∩ B, x i) + (∑ i ∈ A ∩ B, x i) = 0 := by
      have : ∀ a : ZMod 2, a + a = 0 := by
        intro a
        revert a
        decide
      exact this _
    have : (∑ i ∈ A, x i) + (∑ i ∈ B, x i) =
        ((∑ i ∈ A \ B, x i) + (∑ i ∈ B \ A, x i)) +
          ((∑ i ∈ A ∩ B, x i) + (∑ i ∈ A ∩ B, x i)) := by
      rw [hA, hB]
      abel
    rw [this, hinter, add_zero]
  unfold signSum
  rw [hsum]
  exact (by decide : ∀ a b : ZMod 2,
    (if a = 0 then (1 : ZMod 3) else -1) * (if b = 0 then 1 else -1) =
      if a + b = 0 then 1 else -1) _ _

lemma charSum3 (w : V3) :
    (∑ u : V3, if dot3 u w = 0 then (1 : ZMod 3) else -1) =
      if w = 0 then 2 else 0 := by
  revert w; decide

noncomputable def halfPack (T : Finset (Fin N)) :
    {U : Finset (Fin N) // U ⊆ T ∧ U.card = T.card / 2} :=
  let h := exists_subset_card_eq (s := T) (n := T.card / 2) (Nat.div_le_self T.card 2)
  ⟨Classical.choose h, Classical.choose_spec h⟩

lemma sdiffHalf_card (T : Finset (Fin N)) :
    (T \ (halfPack T).1).card = T.card - T.card / 2 := by
  rw [card_sdiff_of_subset (halfPack T).2.1, (halfPack T).2.2]

lemma sdiffHalf_nonempty (T : Finset (Fin N)) (hodd : T.card % 2 = 1) :
    (T \ (halfPack T).1).Nonempty := by
  rw [← card_pos, sdiffHalf_card]
  omega

noncomputable def leftPack (T : Finset (Fin N)) (hodd : T.card % 2 = 1) : Fin N :=
  Classical.choose (sdiffHalf_nonempty T hodd)

lemma leftPack_mem (T : Finset (Fin N)) (hodd : T.card % 2 = 1) :
    leftPack T hodd ∈ T \ (halfPack T).1 :=
  Classical.choose_spec (sdiffHalf_nonempty T hodd)

def colVec (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (i : Fin N) : V3 :=
  fun r => L r (Pi.single i 1)

def typeSet (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (v : V3) : Finset (Fin N) :=
  univ.filter fun i => colVec L i = v

def oddTypes (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) : Finset V3 :=
  nz3.filter fun v => (typeSet L v).card % 2 = 1

lemma types_card (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) :
    ∑ v : V3, (typeSet L v).card = N := by
  classical
  have h := card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin N))) (t := (univ : Finset V3)) (f := colVec L)
    (fun i _ => mem_univ _)
  simp only [card_univ, Fintype.card_fin] at h
  exact h.symm

lemma odd_parity (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) :
    ∑ v ∈ nz3, (typeSet L v).card = N - (typeSet L 0).card ∧
    ∑ v ∈ nz3, (typeSet L v).card % 2 = (oddTypes L).card ∧
    (oddTypes L).card % 2 = (N - (typeSet L 0).card) % 2 ∧
    (typeSet L 0).card ≤ N := by
  classical
  have htot := types_card L
  have hfilter := sum_filter_add_sum_filter_not (s := (univ : Finset V3))
    (p := fun v => v ≠ 0) (f := fun v => (typeSet L v).card)
  have hzero : univ.filter (fun v : V3 => ¬ v ≠ 0) = {0} := by
    ext v; simp
  have hnz : univ.filter (fun v : V3 => v ≠ 0) = nz3 := rfl
  rw [hzero, sum_singleton, hnz] at hfilter
  have hrest : ∑ v ∈ nz3, (typeSet L v).card = N - (typeSet L 0).card := by
    have : ∑ v ∈ nz3, (typeSet L v).card + (typeSet L 0).card = N := by
      simpa [htot, add_comm] using hfilter
    omega
  have hmod : (∑ v ∈ nz3, (typeSet L v).card) % 2 =
      (∑ v ∈ nz3, (typeSet L v).card % 2) % 2 := by
    have hrepr : ∀ v ∈ nz3, (typeSet L v).card =
        2 * ((typeSet L v).card / 2) + (typeSet L v).card % 2 := by
      intro v _
      have := Nat.div_add_mod (typeSet L v).card 2
      omega
    rw [sum_congr rfl hrepr, sum_add_distrib, ← mul_sum]
    have he : (2 * ∑ v ∈ nz3, (typeSet L v).card / 2) % 2 = 0 := by
      rw [Nat.mul_comm]; exact Nat.mul_mod_left _ 2
    rw [Nat.add_mod, he, zero_add, Nat.mod_mod]
  have hodd : (∑ v ∈ nz3, (typeSet L v).card % 2) = (oddTypes L).card := by
    have hbit : ∀ v ∈ nz3, (typeSet L v).card % 2 =
        if (typeSet L v).card % 2 = 1 then 1 else 0 := by
      intro v _; rcases Nat.mod_two_eq_zero_or_one ((typeSet L v).card) with h | h <;> simp [h]
    rw [sum_congr rfl hbit, sum_boole]
    simp [oddTypes, nz3, filter_filter]
  have hle : (typeSet L 0).card ≤ N := by
    simpa using card_le_card (subset_univ (typeSet L 0))
  refine ⟨hrest, hodd, ?_, hle⟩
  rw [← hrest, hmod, hodd]

noncomputable def chosen (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ) (v : V3) :
    Finset (Fin N) :=
  if hv : v = 0 then ∅
  else if h : (typeSet L v).card % 2 = 1 ∧ ε v = 1 then
    insert (leftPack (typeSet L v) h.1) (halfPack (typeSet L v)).1
  else (halfPack (typeSet L v)).1

lemma chosen_subset (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ) (v : V3) :
    chosen L ε v ⊆ typeSet L v := by
  classical
  intro i hi
  unfold chosen at hi
  split at hi
  · simp at hi
  · rename_i hv
    split at hi
    · rename_i h
      simp only [mem_insert] at hi
      rcases hi with rfl | hi
      · exact (mem_sdiff.mp (leftPack_mem _ h.1)).1
      · exact (halfPack _).2.1 hi
    · exact (halfPack _).2.1 hi

lemma chosen_card (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ) {v : V3} (hv : v ≠ 0) :
    (chosen L ε v).card =
      (typeSet L v).card / 2 +
        if (typeSet L v).card % 2 = 1 ∧ ε v = 1 then 1 else 0 := by
  classical
  unfold chosen
  split
  · rename_i hv0
    exact absurd hv0 hv
  · split
    · rename_i h
      have hnot : leftPack (typeSet L v) h.1 ∉ (halfPack (typeSet L v)).1 :=
        (mem_sdiff.mp (leftPack_mem _ h.1)).2
      rw [card_insert_of_notMem hnot, (halfPack (typeSet L v)).2.2]
    · rename_i h
      rw [(halfPack (typeSet L v)).2.2]
      simp [h]

noncomputable def halfSet (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ) : Finset (Fin N) :=
  nz3.biUnion (chosen L ε)

def suppCols (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (u : V3) : Finset (Fin N) :=
  univ.filter fun i => dot3 u (colVec L i) = 1

lemma dot_type (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (u : V3) (i : Fin N) :
    dot3 u (colVec L i) = dot3 u (colVec L i) := rfl

lemma supp_type (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (u v : V3) :
    typeSet L v ∩ suppCols L u = if dot3 u v = 1 then typeSet L v else ∅ := by
  ext i
  by_cases hv : colVec L i = v <;> by_cases hd : dot3 u v = 1 <;>
    simp [typeSet, suppCols, hv, hd]

lemma mul_pm (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = if a = b then 1 else -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma walsh_agree (ε : V3 → ℤ) (hpm : ∀ v, ε v = 1 ∨ ε v = -1)
    (O : Finset V3) (u : V3) :
    walsh ε O u = 2 * ((O.filter (fun v => ε v = chiZ u v)).card : ℤ) - O.card := by
  classical
  let A := O.filter (fun v => ε v = chiZ u v)
  let B := O.filter (fun v => ¬ ε v = chiZ u v)
  have hU : A ∪ B = O := by
    ext v
    simp only [mem_union, mem_filter, A, B]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩)
      · exact hv
      · exact hv
    · intro hv
      by_cases h : ε v = chiZ u v
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
  have hD : Disjoint A B := by
    rw [disjoint_left]
    intro v hvA hvB
    exact (mem_filter.mp hvB).2 (mem_filter.mp hvA).2
  have hA : ∀ v ∈ A, ε v * chiZ u v = 1 := by
    intro v hv
    have heq : ε v = chiZ u v := (mem_filter.mp hv).2
    rw [heq]
    rcases chiZ_pm u v with h | h <;> simp [h]
  have hB : ∀ v ∈ B, ε v * chiZ u v = -1 := by
    intro v hv
    have hne := (mem_filter.mp hv).2
    rcases hpm v with hp | hp <;> rcases chiZ_pm u v with hc | hc
    · simp [hp, hc] at hne
    · simp [hp, hc]
    · simp [hp, hc]
    · simp [hp, hc] at hne
  have hcard : A.card + B.card = O.card := by
    rw [← card_union_of_disjoint hD, hU]
  have hwalsh : walsh ε O u = (A.card : ℤ) - B.card := by
    have hsplit : walsh ε O u = ∑ v ∈ A, ε v * chiZ u v + ∑ v ∈ B, ε v * chiZ u v := by
      rw [← hU, walsh, sum_union hD]
    have hAs : ∑ v ∈ A, ε v * chiZ u v = A.card := by
      rw [sum_congr rfl hA, sum_const, nsmul_one]
    have hBs : ∑ v ∈ B, ε v * chiZ u v = - (B.card : ℤ) := by
      rw [sum_congr rfl hB, sum_const]; simp
    rw [hsplit, hAs, hBs]
    ring
  have hBcard : (B.card : ℤ) = (O.card : ℤ) - A.card := by
    have hle : A.card ≤ O.card := by omega
    have : B.card = O.card - A.card := by omega
    rw [this, Nat.cast_sub hle]
  rw [hwalsh, hBcard]
  ring

lemma half_inter (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ) (v : V3) :
    halfSet L ε ∩ typeSet L v = chosen L ε v := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp (mem_of_mem_inter_left hi)
    have htype : colVec L i = w := (mem_filter.mp (chosen_subset L ε w hiw)).2
    have hvty : colVec L i = v := (mem_filter.mp (mem_of_mem_inter_right hi)).2
    have hwv : w = v := htype.symm.trans hvty
    simpa [hwv] using hiw
  · intro hi
    by_cases hv : v = 0
    · simp [chosen, hv] at hi
    · refine mem_inter.mpr ⟨?_, chosen_subset L ε v hi⟩
      exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, hi⟩

lemma inter_symmDiff {α : Type} [DecidableEq α] (s t u : Finset α) :
    (s ∆ t) ∩ u = (s ∩ u) ∆ (t ∩ u) := by
  ext a
  constructor
  · intro h
    obtain ⟨hst, hu⟩ := mem_inter.mp h
    rcases mem_symmDiff.mp hst with ⟨hs, hnt⟩ | ⟨ht, hns⟩
    · exact mem_symmDiff.mpr (Or.inl ⟨mem_inter.mpr ⟨hs, hu⟩,
        fun htu => hnt (mem_of_mem_inter_left htu)⟩)
    · exact mem_symmDiff.mpr (Or.inr ⟨mem_inter.mpr ⟨ht, hu⟩,
        fun hsu => hns (mem_of_mem_inter_left hsu)⟩)
  · intro h
    rcases mem_symmDiff.mp h with ⟨hsu, hntu⟩ | ⟨htu, hnsu⟩
    · have hu : a ∈ u := (mem_inter.mp hsu).2
      exact mem_inter.mpr ⟨mem_symmDiff.mpr (Or.inl ⟨(mem_inter.mp hsu).1,
        fun ht => hntu (mem_inter.mpr ⟨ht, hu⟩)⟩), hu⟩
    · have hu : a ∈ u := (mem_inter.mp htu).2
      exact mem_inter.mpr ⟨mem_symmDiff.mpr (Or.inr ⟨(mem_inter.mp htu).1,
        fun hs => hnsu (mem_inter.mpr ⟨hs, hu⟩)⟩), hu⟩

lemma piece_of (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ) (u v : V3) :
    ((halfSet L ε) ∆ (suppCols L u) ∩ typeSet L v) =
      (chosen L ε v) ∆ (typeSet L v ∩ suppCols L u) := by
  rw [inter_symmDiff, half_inter]
  exact congrArg (fun s => (chosen L ε v) ∆ s) (inter_comm _ _)

lemma piece_card (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (ε : V3 → ℤ)
    (hpm : ∀ v, ε v = 1 ∨ ε v = -1) (u v : V3) :
    ((halfSet L ε) ∆ (suppCols L u) ∩ typeSet L v).card =
      if v = 0 then 0 else
        (typeSet L v).card / 2 +
          if (typeSet L v).card % 2 = 1 ∧ ε v = chiZ u v then 1 else 0 := by
  classical
  rw [piece_of]
  by_cases hv : v = 0
  · subst hv
    have hne : dot3 u 0 ≠ 1 := by simp [dot3]
    rw [supp_type, if_neg hne]
    simp [chosen, symmDiff_def]
  · rw [if_neg hv]
    have hsub := chosen_subset L ε v
    have hc := chosen_card L ε hv
    by_cases hd : dot3 u v = 1
    · have hchi : chiZ u v = -1 := by simp [chiZ, hd]
      rw [supp_type, if_pos hd]
      have hempty : chosen L ε v \ typeSet L v = ∅ :=
        sdiff_eq_empty_iff_subset.mpr hsub
      rw [symmDiff_def, hempty, empty_union, card_sdiff_of_subset hsub, hc]
      have hdiv := Nat.div_add_mod (typeSet L v).card 2
      rcases Nat.mod_two_eq_zero_or_one ((typeSet L v).card) with hp | hp <;>
        rcases hpm v with hε | hε <;> simp [hp, hε, hchi, hdiv] <;> omega
    · have hdot0 : dot3 u v = 0 := by
        rcases zmod2_cases (dot3 u v) with h | h
        · exact h
        · exact absurd h hd
      have hchi : chiZ u v = 1 := by simp [chiZ, hdot0]
      have hempty : (chosen L ε v) ∆ (∅ : Finset (Fin N)) = chosen L ε v := by
        ext i; simp [mem_symmDiff]
      rw [supp_type, if_neg hd, hempty, hc]
      rcases Nat.mod_two_eq_zero_or_one ((typeSet L v).card) with hp | hp <;>
        rcases hpm v with hε | hε <;> simp [hp, hε, hchi]

lemma covered_card (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (D : Finset (Fin N)) :
    D.card = ∑ v : V3, (D ∩ typeSet L v).card := by
  classical
  have hdis : Set.PairwiseDisjoint (↑(univ : Finset V3)) (fun v => D ∩ typeSet L v) := by
    intro a _ b _ hne
    change Disjoint (D ∩ typeSet L a) (D ∩ typeSet L b)
    rw [disjoint_left]
    intro i hiA hiB
    exact hne (((mem_filter.mp (mem_of_mem_inter_right hiA)).2).symm.trans
      (mem_filter.mp (mem_of_mem_inter_right hiB)).2)
  have hU : univ.biUnion (fun v => D ∩ typeSet L v) = D := by
    ext i
    simp only [mem_biUnion, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨_, hiD, _⟩
      exact hiD
    · intro hiD
      refine ⟨colVec L i, hiD, ?_⟩
      simp [typeSet]
  conv_lhs => rw [← hU]
  exact card_biUnion hdis

lemma point_coords (x : Point N) :
    x = ∑ i, x i • (Pi.single i (1 : ZMod 2)) := by
  ext j
  simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro i hi
    simp [Pi.single_apply, hi, mul_zero]

lemma dot_on_basis (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (u : V3) (j : Fin N) :
    dot3 u (fun r => L r (Pi.single j 1)) =
      ∑ i ∈ suppCols L u, (Pi.single j (1 : ZMod 2)) i := by
  classical
  have hsum : ∑ i ∈ suppCols L u, (Pi.single j (1 : ZMod 2)) i =
      if j ∈ suppCols L u then 1 else 0 := by
    by_cases hj : j ∈ suppCols L u
    · rw [sum_eq_single j, if_pos hj]
      · simp [Pi.single_eq_same]
      · intro i _ hne
        simp [Pi.single_apply, hne.symm]
      · intro h
        exact absurd hj h
    · rw [if_neg hj]
      apply sum_eq_zero
      intro i hi
      have hne : i ≠ j := by
        rintro rfl
        exact hj hi
      simp [Pi.single_apply, hne]
  rw [hsum]
  by_cases hj : j ∈ suppCols L u
  · have hd : dot3 u (colVec L j) = 1 := (mem_filter.mp hj).2
    rw [if_pos hj]
    change dot3 u (colVec L j) = 1
    exact hd
  · have hd : dot3 u (colVec L j) = 0 := by
      rcases zmod2_cases (dot3 u (colVec L j)) with h | h
      · exact h
      · exact absurd (mem_filter.mpr ⟨mem_univ j, h⟩) hj
    rw [if_neg hj]
    change dot3 u (colVec L j) = 0
    exact hd

lemma dot_support (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2) (u : V3) (x : Point N) :
    dot3 u (fun r => L r x) = ∑ i ∈ suppCols L u, x i := by
  classical
  conv_lhs => rw [point_coords x]
  have hL : (fun r => L r (∑ i, x i • Pi.single i (1 : ZMod 2))) =
      fun r => ∑ i, x i * L r (Pi.single i 1) := by
    ext r
    rw [map_sum]
    simp [mul_comm]
  rw [hL]
  have hdot : dot3 u (fun r => ∑ i, x i * L r (Pi.single i 1)) =
      ∑ i, x i * dot3 u (fun r => L r (Pi.single i 1)) := by
    simp only [dot3, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdot]
  simp only [dot_on_basis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single j]
  · simp [Pi.single_apply]
  · intro i hi
    simp [Pi.single_apply, hi, mul_zero]

set_option maxHeartbeats 4000000 in
/-- Three linear forms and a Walsh cap of size `z + (N mod 4)` give a gate. -/
theorem parity_gate_of_signs (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2)
    (Q : Point N → ZMod 2)
    (hQ : ∀ x, (∀ r, L r x = 0) → Q x = 0)
    (ε : V3 → ℤ) (hpm : ∀ v, ε v = 1 ∨ ε v = -1)
    (hwall : ∀ u, walsh ε (oddTypes L) u ≤ ((typeSet L 0).card + N % 4 : ℤ)) :
    GateAt Q (gateBudget N) := by
  classical
  let z := (typeSet L 0).card
  let O := oddTypes L
  let H := halfSet L ε
  let D : V3 → Finset (Fin N) := fun u => H ∆ suppCols L u
  have hbal := odd_parity L
  have hdeg (u : V3) : (D u).card ≤ gateBudget N := by
    let A := O.filter (fun v => ε v = chiZ u v)
    have hpiece (v : V3) (hv : v ∈ nz3) :
        2 * (D u ∩ typeSet L v).card =
          (typeSet L v).card - (typeSet L v).card % 2 +
            2 * (if (typeSet L v).card % 2 = 1 ∧ ε v = chiZ u v then 1 else 0) := by
      have hv0 : v ≠ 0 := (mem_filter.mp hv).2
      rw [piece_card L ε hpm u v, if_neg hv0]
      have hdiv := Nat.div_add_mod (typeSet L v).card 2
      by_cases hb : (typeSet L v).card % 2 = 1 ∧ ε v = chiZ u v <;> simp [hb] <;> omega
    have hsum2 : 2 * (D u).card =
        ∑ v ∈ nz3, (2 * (D u ∩ typeSet L v).card) := by
      have hzero : (D u ∩ typeSet L 0).card = 0 := by
        simpa using piece_card L ε hpm u 0
      have hall := covered_card L (D u)
      have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset V3))
        (p := fun v => v ≠ 0) (f := fun v => (D u ∩ typeSet L v).card)
      have hnzs : univ.filter (fun v : V3 => v ≠ 0) = nz3 := rfl
      have hzeros : univ.filter (fun v : V3 => ¬ v ≠ 0) = {(0 : V3)} := by
        ext v; simp
      rw [hnzs, hzeros, sum_singleton, hzero, add_zero] at hsplit
      rw [hall, ← hsplit, mul_sum]
    have hmass : ∑ v ∈ nz3, ((typeSet L v).card - (typeSet L v).card % 2) =
        (N - z) - O.card := by
      have hsub : ∑ v ∈ nz3, ((typeSet L v).card - (typeSet L v).card % 2) =
          ∑ v ∈ nz3, (typeSet L v).card - ∑ v ∈ nz3, (typeSet L v).card % 2 := by
        have hle : ∀ v ∈ nz3, (typeSet L v).card % 2 ≤ (typeSet L v).card :=
          fun v _ => Nat.mod_le _ _
        -- sum (a - b) = sum a - sum b when b ≤ a pointwise
        have := Finset.sum_tsub_distrib _ hle
        simpa using this
      rw [hsub, hbal.1, hbal.2.1]
    have hbit : ∑ v ∈ nz3, (if (typeSet L v).card % 2 = 1 ∧ ε v = chiZ u v then 1 else 0) =
        A.card := by
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [A, O, oddTypes, nz3, mem_filter, and_assoc, and_left_comm, and_comm]
    have hnat : 2 * (D u).card = (N - z - O.card) + 2 * A.card := by
      rw [hsum2, sum_congr rfl hpiece, sum_add_distrib, hmass, ← mul_sum, hbit]
    have hZ : (2 * (D u).card : ℤ) = (N : ℤ) - z + walsh ε O u := by
      have hsub1 : z ≤ N := hbal.2.2.2
      have hsub2 : O.card ≤ N - z := by
        have hle : O.card ≤ ∑ v ∈ nz3, (typeSet L v).card := by
          rw [← hbal.2.1]
          exact sum_le_sum fun v _ => Nat.mod_le _ _
        omega
      have hcast : (2 * (D u).card : ℤ) = ((N - z - O.card + 2 * A.card : ℕ) : ℤ) :=
        congrArg Nat.cast hnat
      rw [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsub2, Nat.cast_sub hsub1,
        walsh_agree ε hpm O u]
      simp only [sub_eq_add_neg]
      ac_rfl
    have hle : (2 * (D u).card : ℤ) ≤ (N : ℤ) + (N % 4 : ℤ) := by
      have hw : walsh ε O u ≤ (z : ℤ) + (N % 4 : ℤ) := hwall u
      calc
        (2 * (D u).card : ℤ) = (N : ℤ) - z + walsh ε O u := hZ
        _ ≤ (N : ℤ) - z + ((z : ℤ) + (N % 4 : ℤ)) := by
          rw [add_comm ((N : ℤ) - z) (walsh ε O u), add_comm ((N : ℤ) - z)]
          exact add_le_add_left hw ((N : ℤ) - z)
        _ = (N : ℤ) + (N % 4 : ℤ) := by rw [← add_assoc, sub_add_cancel]
    have htwice : 2 * (D u).card ≤ 2 * gateBudget N := by
      have hg : (2 * gateBudget N : ℤ) = (N : ℤ) + (N % 4 : ℤ) := by
        exact_mod_cast two_gateBudget N
      have : (2 * (D u).card : ℤ) ≤ (2 * gateBudget N : ℤ) := by
        rw [hg]
        exact hle
      exact Nat.cast_le.mp this
    exact Nat.le_of_mul_le_mul_left htwice (by decide)
  let f : Point N → ZMod 3 := fun x => ∑ u : V3, signSum (D u) x
  have hf : f ∈ low N (gateBudget N) := by
    unfold f
    change (∑ u : V3, signSum (D u)) ∈ low N (gateBudget N)
    exact sum_mem fun u _ => sign_low (hdeg u)
  have hfac (x : Point N) : f x = signSum H x *
      ∑ u : V3, (if dot3 u (fun r => L r x) = 0 then (1 : ZMod 3) else -1) := by
    have hmul : ∀ u, signSum (D u) x = signSum H x * signSum (suppCols L u) x :=
      fun u => (sign_mul H (suppCols L u) x).symm
    unfold f
    rw [sum_congr rfl (fun u _ => hmul u), ← Finset.mul_sum]
    refine congrArg (signSum H x * ·) ?_
    refine sum_congr rfl fun u _ => ?_
    rw [signSum, dot_support L u x]
  refine ⟨f, hf, ?_, ?_⟩
  · have h0 : f 0 = ∑ u : V3, (1 : ZMod 3) := by
      simp [f, signSum]
    rw [h0, sum_const, card_univ]
    have hc : Fintype.card V3 = 8 := by decide
    have : (8 : ZMod 3) ≠ 0 := by decide
    simpa [hc, nsmul_eq_mul] using this
  · intro x hx
    have hw : (fun r => L r x) ≠ 0 := by
      intro h
      exact hx (hQ x fun r => congrFun h r)
    rw [hfac, charSum3, if_neg hw, mul_zero]

/-- Generic three-parity gate: `z ≥ 2`, or one zero column unless `4 ∣ N`. -/
theorem three_parity_gate (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2)
    (Q : Point N → ZMod 2)
    (hQ : ∀ x, (∀ r, L r x = 0) → Q x = 0)
    (hz : 2 ≤ (typeSet L 0).card ∨ 1 ≤ (typeSet L 0).card ∧ ¬ 4 ∣ N) :
    GateAt Q (gateBudget N) := by
  obtain ⟨ε, hpm, hwall⟩ := exists_signs (oddTypes L) (filter_subset _ _)
  have hpar := odd_parity L
  have hbud : ∀ u, walsh ε (oddTypes L) u ≤ ((typeSet L 0).card + N % 4 : ℤ) := by
    intro u
    have hcap := hwall u
    have hnum : 2 + (oddTypes L).card % 2 ≤ (typeSet L 0).card + N % 4 :=
      budget_le hpar.2.2.2 hpar.2.2.1 hz
    exact hcap.trans (Nat.cast_le.mpr hnum)
  exact parity_gate_of_signs L Q hQ ε hpm hbud

/-- One zero column is enough when every column type lies in a fixed `2`-flat. -/
theorem flat_parity_gate (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2)
    (Q : Point N → ZMod 2)
    (hQ : ∀ x, (∀ r, L r x = 0) → Q x = 0)
    (hflat : ∀ i, colVec L i 2 = 0)
    (hz : 1 ≤ (typeSet L 0).card) :
    GateAt Q (gateBudget N) := by
  have hO : oddTypes L ⊆ ({b0, b1, b0 + b1} : Finset V3) := by
    intro v hv
    have hv1 : v ∈ nz3 := (mem_filter.mp hv).1
    have hv0 : v ≠ 0 := (mem_filter.mp hv1).2
    have hodd : (typeSet L v).card % 2 = 1 := (mem_filter.mp hv).2
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (typeSet L v).card)
    have hlast : v 2 = 0 := by
      rw [← (mem_filter.mp hi).2]
      exact hflat i
    rcases nz_in_plane v hv0 hlast with h | h | h <;> simp [h]
  obtain ⟨ε, hpm, hwall⟩ := exists_signs_plane (oddTypes L) hO
  have hpar := odd_parity L
  have hbud : ∀ u, walsh ε (oddTypes L) u ≤ ((typeSet L 0).card + N % 4 : ℤ) := by
    intro u
    have hcap := hwall u
    have hnum : (if (oddTypes L).card % 2 = 1 then 1 else 2) ≤
        (typeSet L 0).card + N % 4 :=
      flat_budget_le hz hpar.2.2.2 hpar.2.2.1
    have hineq : (if (oddTypes L).card % 2 = 1 then (1 : ℤ) else 2) ≤
        ((typeSet L 0).card : ℤ) + (N : ℤ) % 4 := by
      by_cases hb : (oddTypes L).card % 2 = 1
      · have h1 : (1 : ℕ) ≤ (typeSet L 0).card + N % 4 := by simpa [hb] using hnum
        have h1Z : (1 : ℤ) ≤ ((typeSet L 0).card : ℤ) + (N % 4 : ℤ) := by
          exact_mod_cast h1
        simpa [hb] using h1Z
      · have h2 : (2 : ℕ) ≤ (typeSet L 0).card + N % 4 := by simpa [hb] using hnum
        have h2Z : (2 : ℤ) ≤ ((typeSet L 0).card : ℤ) + (N % 4 : ℤ) := by
          exact_mod_cast h2
        simpa [hb] using h2Z
    exact hcap.trans hineq
  exact parity_gate_of_signs L Q hQ ε hpm hbud

/-- A positive derivative that always admits a gate forces the quarter bound,
with no restriction on the degree of `q`. -/
theorem gated_separator {q : Point N → ZMod 2}
    (hg : ∀ a, q a = 1 → GateAt (polarD q a) (gateBudget N))
    {k : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N k) (h : Isolates univ q f) :
    N / 4 ≤ k := by
  by_contra! hk
  have hlt : 4 * k + 2 < N := by omega
  obtain ⟨a, b, c, hp⟩ := active_plane hf h.value hlt
  exact (active_costly hf h (by omega) a hp.1).2 (hg a (active_one h hp.1))

theorem gated_weakOR {d k : ℕ} {Q : Poly (ZMod 2) (Fin N) d}
    {F : Poly (ZMod 3) (Fin N) k} (h : WeakORPair Q F)
    (hc : ∀ a, polyEval Q a = 1 →
      GateAt (polarD (polyEval Q) a) (gateBudget N)) :
    N ≤ 8 * k + 3 := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have := gated_separator hc hf hi
  omega

end Design
end Mod6Statements
