import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Finite Z/6Z matching-vector records

A matching-vector family in dimension `m` is a pair of maps
`U, V : ι → (Z/6Z)^m` such that `⟨U i, V i⟩ = 0` and
`⟨U i, V j⟩ ≠ 0` whenever `i ≠ j`.

This file records two verified families:

* dimension `6` and size `116`, from an explicit table;
* dimension `16` and size `6188`, from two translated coordinate orbits.
-/

open Finset

namespace Mod6Statements
namespace MatchingVectorsZ6

/-- Inner product of two coordinate functions. -/
def ip {m : ℕ} (u v : Fin m → ZMod 6) : ZMod 6 :=
  ∑ i, u i * v i

/-- A matching-vector family indexed by `ι`. -/
def IsMV {ι : Type} {m : ℕ} (U V : ι → Fin m → ZMod 6) : Prop :=
  (∀ i, ip (U i) (V i) = 0) ∧ ∀ i j, i ≠ j → ip (U i) (V j) ≠ 0

/-! ## Explicit dimension-6 family of size 116 -/

/-- Raw left coordinates. -/
def U6raw : Fin 116 → Fin 6 → Nat :=
  ![
    ![1, 1, 3, 0, 0, 0],
    ![1, 1, 0, 3, 0, 0],
    ![1, 1, 0, 0, 3, 0],
    ![1, 1, 0, 0, 0, 3],
    ![1, 0, 1, 3, 0, 0],
    ![1, 0, 1, 0, 3, 0],
    ![1, 0, 1, 0, 0, 3],
    ![1, 0, 0, 1, 3, 0],
    ![1, 0, 0, 1, 0, 3],
    ![1, 0, 0, 0, 1, 3],
    ![0, 1, 1, 3, 0, 0],
    ![0, 1, 1, 0, 3, 0],
    ![0, 1, 1, 0, 0, 3],
    ![0, 1, 0, 1, 3, 0],
    ![0, 1, 0, 1, 0, 3],
    ![0, 1, 0, 0, 1, 3],
    ![0, 0, 1, 1, 3, 0],
    ![0, 0, 1, 1, 0, 3],
    ![0, 0, 1, 0, 1, 3],
    ![1, 3, 1, 0, 0, 0],
    ![1, 3, 0, 1, 0, 0],
    ![1, 3, 0, 0, 1, 0],
    ![1, 3, 0, 0, 0, 1],
    ![1, 0, 3, 1, 0, 0],
    ![1, 0, 3, 0, 1, 0],
    ![1, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 1, 0],
    ![1, 0, 0, 3, 0, 1],
    ![1, 0, 0, 0, 3, 1],
    ![0, 1, 3, 1, 0, 0],
    ![0, 1, 3, 0, 1, 0],
    ![0, 1, 3, 0, 0, 1],
    ![0, 1, 0, 3, 1, 0],
    ![0, 1, 0, 3, 0, 1],
    ![0, 1, 0, 0, 3, 1],
    ![0, 0, 1, 3, 1, 0],
    ![0, 0, 1, 3, 0, 1],
    ![0, 0, 1, 0, 3, 1],
    ![0, 0, 0, 1, 3, 1],
    ![3, 1, 1, 0, 0, 0],
    ![3, 1, 0, 1, 0, 0],
    ![3, 1, 0, 0, 1, 0],
    ![3, 1, 0, 0, 0, 1],
    ![3, 0, 1, 1, 0, 0],
    ![3, 0, 1, 0, 1, 0],
    ![3, 0, 1, 0, 0, 1],
    ![3, 0, 0, 1, 1, 0],
    ![3, 0, 0, 1, 0, 1],
    ![3, 0, 0, 0, 1, 1],
    ![0, 3, 1, 1, 0, 0],
    ![0, 3, 1, 0, 1, 0],
    ![0, 3, 1, 0, 0, 1],
    ![0, 3, 0, 1, 1, 0],
    ![0, 3, 0, 1, 0, 1],
    ![0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 1, 1, 0],
    ![0, 0, 3, 1, 0, 1],
    ![0, 0, 3, 0, 1, 1],
    ![0, 0, 0, 3, 1, 1],
    ![4, 1, 3, 3, 3, 3],
    ![4, 3, 1, 3, 3, 3],
    ![4, 3, 3, 1, 3, 3],
    ![4, 3, 3, 3, 1, 3],
    ![4, 3, 3, 3, 3, 1],
    ![3, 4, 1, 3, 3, 3],
    ![3, 4, 3, 1, 3, 3],
    ![3, 4, 3, 3, 1, 3],
    ![3, 4, 3, 3, 3, 1],
    ![3, 3, 4, 1, 3, 3],
    ![3, 3, 4, 3, 1, 3],
    ![3, 3, 4, 3, 3, 1],
    ![3, 3, 3, 4, 3, 1],
    ![3, 3, 3, 3, 4, 1],
    ![1, 4, 3, 3, 3, 3],
    ![1, 3, 4, 3, 3, 3],
    ![1, 3, 3, 4, 3, 3],
    ![1, 3, 3, 3, 4, 3],
    ![1, 3, 3, 3, 3, 4],
    ![3, 1, 4, 3, 3, 3],
    ![3, 1, 3, 4, 3, 3],
    ![3, 1, 3, 3, 4, 3],
    ![3, 1, 3, 3, 3, 4],
    ![3, 3, 1, 4, 3, 3],
    ![3, 3, 1, 3, 4, 3],
    ![3, 3, 1, 3, 3, 4],
    ![3, 3, 3, 1, 4, 3],
    ![3, 3, 3, 1, 3, 4],
    ![3, 3, 3, 3, 1, 4],
    ![3, 3, 1, 1, 1, 1],
    ![3, 1, 3, 1, 1, 1],
    ![3, 1, 1, 3, 1, 1],
    ![3, 1, 1, 1, 3, 1],
    ![3, 1, 1, 1, 1, 3],
    ![1, 3, 3, 1, 1, 1],
    ![1, 3, 1, 3, 1, 1],
    ![1, 3, 1, 1, 3, 1],
    ![1, 3, 1, 1, 1, 3],
    ![1, 1, 3, 3, 1, 1],
    ![1, 1, 3, 1, 3, 1],
    ![1, 1, 3, 1, 1, 3],
    ![1, 1, 1, 3, 3, 1],
    ![1, 1, 1, 3, 1, 3],
    ![1, 1, 1, 1, 3, 3],
    ![4, 1, 1, 1, 1, 1],
    ![1, 4, 1, 1, 1, 1],
    ![1, 1, 4, 1, 1, 1],
    ![1, 1, 1, 4, 1, 1],
    ![1, 1, 1, 1, 4, 1],
    ![1, 1, 1, 1, 1, 4],
    ![1, 1, 1, 1, 1, 1],
    ![1, 1, 4, 5, 1, 1],
    ![1, 4, 4, 4, 4, 2],
    ![5, 5, 5, 5, 5, 3],
    ![2, 5, 2, 1, 2, 5],
    ![5, 5, 5, 1, 2, 5],
    ![1, 5, 5, 2, 5, 5]
  ]

/-- Raw right coordinates. -/
def V6raw : Fin 116 → Fin 6 → Nat :=
  ![
    ![0, 0, 2, 5, 5, 5],
    ![0, 0, 5, 2, 5, 5],
    ![0, 0, 5, 5, 2, 5],
    ![0, 0, 5, 5, 5, 2],
    ![0, 5, 0, 2, 5, 5],
    ![0, 5, 0, 5, 2, 5],
    ![0, 5, 0, 5, 5, 2],
    ![0, 5, 5, 0, 2, 5],
    ![0, 5, 5, 0, 5, 2],
    ![0, 5, 5, 5, 0, 2],
    ![5, 0, 0, 2, 5, 5],
    ![5, 0, 0, 5, 2, 5],
    ![5, 0, 0, 5, 5, 2],
    ![5, 0, 5, 0, 2, 5],
    ![5, 0, 5, 0, 5, 2],
    ![5, 0, 5, 5, 0, 2],
    ![5, 5, 0, 0, 2, 5],
    ![5, 5, 0, 0, 5, 2],
    ![5, 5, 0, 5, 0, 2],
    ![0, 2, 0, 5, 5, 5],
    ![0, 2, 5, 0, 5, 5],
    ![0, 2, 5, 5, 0, 5],
    ![0, 2, 5, 5, 5, 0],
    ![0, 5, 2, 0, 5, 5],
    ![0, 5, 2, 5, 0, 5],
    ![0, 5, 2, 5, 5, 0],
    ![0, 5, 5, 2, 0, 5],
    ![0, 5, 5, 2, 5, 0],
    ![0, 5, 5, 5, 2, 0],
    ![5, 0, 2, 0, 5, 5],
    ![5, 0, 2, 5, 0, 5],
    ![5, 0, 2, 5, 5, 0],
    ![5, 0, 5, 2, 0, 5],
    ![5, 0, 5, 2, 5, 0],
    ![5, 0, 5, 5, 2, 0],
    ![5, 5, 0, 2, 0, 5],
    ![5, 5, 0, 2, 5, 0],
    ![5, 5, 0, 5, 2, 0],
    ![5, 5, 5, 0, 2, 0],
    ![2, 0, 0, 5, 5, 5],
    ![2, 0, 5, 0, 5, 5],
    ![2, 0, 5, 5, 0, 5],
    ![2, 0, 5, 5, 5, 0],
    ![2, 5, 0, 0, 5, 5],
    ![2, 5, 0, 5, 0, 5],
    ![2, 5, 0, 5, 5, 0],
    ![2, 5, 5, 0, 0, 5],
    ![2, 5, 5, 0, 5, 0],
    ![2, 5, 5, 5, 0, 0],
    ![5, 2, 0, 0, 5, 5],
    ![5, 2, 0, 5, 0, 5],
    ![5, 2, 0, 5, 5, 0],
    ![5, 2, 5, 0, 0, 5],
    ![5, 2, 5, 0, 5, 0],
    ![5, 2, 5, 5, 0, 0],
    ![5, 5, 2, 0, 0, 5],
    ![5, 5, 2, 0, 5, 0],
    ![5, 5, 2, 5, 0, 0],
    ![5, 5, 5, 2, 0, 0],
    ![3, 0, 2, 2, 2, 2],
    ![3, 2, 0, 2, 2, 2],
    ![3, 2, 2, 0, 2, 2],
    ![3, 2, 2, 2, 0, 2],
    ![3, 2, 2, 2, 2, 0],
    ![2, 3, 0, 2, 2, 2],
    ![2, 3, 2, 0, 2, 2],
    ![2, 3, 2, 2, 0, 2],
    ![2, 3, 2, 2, 2, 0],
    ![2, 2, 3, 0, 2, 2],
    ![2, 2, 3, 2, 0, 2],
    ![2, 2, 3, 2, 2, 0],
    ![2, 2, 2, 3, 2, 0],
    ![2, 2, 2, 2, 3, 0],
    ![0, 3, 2, 2, 2, 2],
    ![0, 2, 3, 2, 2, 2],
    ![0, 2, 2, 3, 2, 2],
    ![0, 2, 2, 2, 3, 2],
    ![0, 2, 2, 2, 2, 3],
    ![2, 0, 3, 2, 2, 2],
    ![2, 0, 2, 3, 2, 2],
    ![2, 0, 2, 2, 3, 2],
    ![2, 0, 2, 2, 2, 3],
    ![2, 2, 0, 3, 2, 2],
    ![2, 2, 0, 2, 3, 2],
    ![2, 2, 0, 2, 2, 3],
    ![2, 2, 2, 0, 3, 2],
    ![2, 2, 2, 0, 2, 3],
    ![2, 2, 2, 2, 0, 3],
    ![5, 5, 3, 3, 3, 3],
    ![5, 3, 5, 3, 3, 3],
    ![5, 3, 3, 5, 3, 3],
    ![5, 3, 3, 3, 5, 3],
    ![5, 3, 3, 3, 3, 5],
    ![3, 5, 5, 3, 3, 3],
    ![3, 5, 3, 5, 3, 3],
    ![3, 5, 3, 3, 5, 3],
    ![3, 5, 3, 3, 3, 5],
    ![3, 3, 5, 5, 3, 3],
    ![3, 3, 5, 3, 5, 3],
    ![3, 3, 5, 3, 3, 5],
    ![3, 3, 3, 5, 5, 3],
    ![3, 3, 3, 5, 3, 5],
    ![3, 3, 3, 3, 5, 5],
    ![5, 2, 2, 2, 2, 2],
    ![2, 5, 2, 2, 2, 2],
    ![2, 2, 5, 2, 2, 2],
    ![2, 2, 2, 5, 2, 2],
    ![2, 2, 2, 2, 5, 2],
    ![2, 2, 2, 2, 2, 5],
    ![1, 1, 1, 1, 1, 1],
    ![5, 5, 5, 2, 0, 2],
    ![4, 4, 1, 0, 1, 1],
    ![1, 5, 1, 1, 1, 1],
    ![5, 2, 2, 2, 2, 0],
    ![3, 1, 4, 4, 1, 4],
    ![5, 2, 2, 3, 2, 5]
  ]

/-- Left vectors of the dimension-6 family. -/
def U6 (i : Fin 116) : Fin 6 → ZMod 6 :=
  fun k => (U6raw i k : ZMod 6)

/-- Right vectors of the dimension-6 family. -/
def V6 (i : Fin 116) : Fin 6 → ZMod 6 :=
  fun k => (V6raw i k : ZMod 6)

/-- Boolean checker for the explicit dimension-6 table. -/
def check6 : Bool :=
  (List.finRange 116).all fun i =>
    decide (ip (U6 i) (V6 i) = 0) &&
      (List.finRange 116).all fun j =>
        i == j || decide (ip (U6 i) (V6 j) ≠ 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
lemma check6_true : check6 = true := by
  decide

lemma U6V6_isMV : IsMV U6 V6 := by
  constructor
  · intro i
    have h := check6_true
    simp [check6, List.all_eq_true] at h
    exact (h i).1
  · intro i j hij
    have h := check6_true
    simp [check6, List.all_eq_true] at h
    have hj := (h i).2 j
    have hne : ¬ i = j := hij
    simp [hne] at hj
    exact hj

/-- There is a matching-vector family of size `116` in dimension `6`. -/
theorem exists_mv_m6_M116 :
    ∃ U V : Fin 116 → Fin 6 → ZMod 6, IsMV U V :=
  ⟨U6, V6, U6V6_isMV⟩

/-! ## Dimension-16 orbit family of size 6188 -/

/-- Five-mark left vectors on the zero background. -/
def uA (S : Finset (Fin 16)) : Fin 16 → ZMod 6 :=
  fun i => if i ∈ S then 1 else 0

/-- Partners of the five-mark orbit. -/
def vA (S : Finset (Fin 16)) : Fin 16 → ZMod 6 :=
  fun i => if i ∈ S then 0 else 5

/-- Four-mark left vectors on the constant-5 background. -/
def uB (W : Finset (Fin 16)) : Fin 16 → ZMod 6 :=
  fun i => if i ∈ W then 0 else 5

/-- Partners of the four-mark orbit. -/
def vB (W : Finset (Fin 16)) : Fin 16 → ZMod 6 :=
  fun i => if i ∈ W then 0 else 5

lemma ip_uA_vA (S T : Finset (Fin 16)) :
    ip (uA S) (vA T) = (5 : ZMod 6) * ((S \ T).card : ZMod 6) := by
  classical
  unfold ip uA vA
  have hterm :
      ∀ i : Fin 16,
        (if i ∈ S then (1 : ZMod 6) else 0) * (if i ∈ T then 0 else 5) =
          if i ∈ S \ T then 5 else 0 := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht, mem_sdiff]
  simp_rw [hterm]
  rw [sum_ite]
  have hcard : #{x | x ∈ S ∧ x ∉ T} = #(S \ T) := by
    congr 1
    ext x
    simp [mem_sdiff]
  simp [sum_const, nsmul_eq_mul, mul_comm, hcard]

lemma ip_uA_vB (S W : Finset (Fin 16)) :
    ip (uA S) (vB W) = (5 : ZMod 6) * ((S \ W).card : ZMod 6) := by
  classical
  unfold ip uA vB
  have hterm :
      ∀ i : Fin 16,
        (if i ∈ S then (1 : ZMod 6) else 0) * (if i ∈ W then 0 else 5) =
          if i ∈ S \ W then 5 else 0 := by
    intro i
    by_cases hs : i ∈ S <;> by_cases hw : i ∈ W <;> simp [hs, hw, mem_sdiff]
  simp_rw [hterm]
  rw [sum_ite]
  have hcard : #{x | x ∈ S ∧ x ∉ W} = #(S \ W) := by
    congr 1
    ext x
    simp [mem_sdiff]
  simp [sum_const, nsmul_eq_mul, mul_comm, hcard]

lemma ip_uB_vB (W Z : Finset (Fin 16)) :
    ip (uB W) (vB Z) = ((univ \ (W ∪ Z)).card : ZMod 6) := by
  classical
  unfold ip uB vB
  have hterm :
      ∀ i : Fin 16,
        (if i ∈ W then (0 : ZMod 6) else 5) * (if i ∈ Z then 0 else 5) =
          if i ∈ W ∪ Z then 0 else 1 := by
    intro i
    by_cases hw : i ∈ W <;> by_cases hz : i ∈ Z <;> simp [hw, hz, mem_union]
    decide
  simp_rw [hterm]
  rw [sum_ite]
  have hcard : #{x | x ∉ W ∧ x ∉ Z} = #(univ \ (W ∪ Z)) := by
    congr 1
    ext x
    simp [mem_sdiff, mem_union]
  simp [sum_const, nsmul_eq_mul, hcard]

lemma ip_uB_vA (W S : Finset (Fin 16)) :
    ip (uB W) (vA S) = ((univ \ (W ∪ S)).card : ZMod 6) := by
  classical
  unfold ip uB vA
  have hterm :
      ∀ i : Fin 16,
        (if i ∈ W then (0 : ZMod 6) else 5) * (if i ∈ S then 0 else 5) =
          if i ∈ W ∪ S then 0 else 1 := by
    intro i
    by_cases hw : i ∈ W <;> by_cases hs : i ∈ S <;> simp [hw, hs, mem_union]
    decide
  simp_rw [hterm]
  rw [sum_ite]
  have hcard : #{x | x ∉ W ∧ x ∉ S} = #(univ \ (W ∪ S)) := by
    congr 1
    ext x
    simp [mem_sdiff, mem_union]
  simp [sum_const, nsmul_eq_mul, hcard]

lemma five_mul_card_ne_zero {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    (5 : ZMod 6) * (n : ZMod 6) ≠ 0 := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn with h | h | h | h | h <;> subst h <;> decide

lemma card_sdiff_pos_of_same_card {S T : Finset (Fin 16)}
    (hcard : S.card = T.card) (hne : S ≠ T) : 1 ≤ (S \ T).card := by
  have hne' : (S \ T).Nonempty := by
    rw [sdiff_nonempty]
    intro hsub
    exact hne (eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
  exact Nat.succ_le_of_lt (card_pos.mpr hne')

lemma card_sdiff_le_five {S T : Finset (Fin 16)} (hS : S.card = 5) :
    (S \ T).card ≤ 5 :=
  (card_le_card sdiff_subset).trans_eq hS

lemma not_subset_of_card_five_four {S W : Finset (Fin 16)}
    (hS : S.card = 5) (hW : W.card = 4) : ¬ S ⊆ W := by
  intro hsub
  have := card_le_card hsub
  omega

lemma card_compl_union_four {W Z : Finset (Fin 16)}
    (hW : W.card = 4) (hZ : Z.card = 4) :
    (univ \ (W ∪ Z)).card = 8 + (W ∩ Z).card := by
  have hU : (W ∪ Z).card + (W ∩ Z).card = 8 := by
    simpa [hW, hZ] using card_union_add_card_inter W Z
  have hle : (W ∪ Z).card ≤ 16 := card_le_univ _
  rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ]
  omega

lemma card_compl_union_four_five {W S : Finset (Fin 16)}
    (hW : W.card = 4) (hS : S.card = 5) :
    (univ \ (W ∪ S)).card = 7 + (W ∩ S).card := by
  have hU : (W ∪ S).card + (W ∩ S).card = 9 := by
    simpa [hW, hS] using card_union_add_card_inter W S
  have hle : (W ∪ S).card ≤ 16 := card_le_univ _
  rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ]
  omega

lemma zmod6_ne_zero_of_mod {n : ℕ} (h : n % 6 ≠ 0) : (n : ZMod 6) ≠ 0 := by
  intro hz
  exact h (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff n 6).mp hz))

/-- Index type of the dimension-16 orbit family. -/
abbrev Left16 := {S : Finset (Fin 16) // S.card = 5}
abbrev Right16 := {W : Finset (Fin 16) // W.card = 4}
abbrev Idx16 := Left16 ⊕ Right16

/-- Left vectors of the dimension-16 family. -/
def U16 : Idx16 → Fin 16 → ZMod 6
  | .inl S => uA S.1
  | .inr W => uB W.1

/-- Right vectors of the dimension-16 family. -/
def V16 : Idx16 → Fin 16 → ZMod 6
  | .inl S => vA S.1
  | .inr W => vB W.1

lemma U16V16_diag (i : Idx16) : ip (U16 i) (V16 i) = 0 := by
  cases i with
  | inl S =>
    simp [U16, V16, ip_uA_vA, sdiff_self]
  | inr W =>
    have hcard : (univ \ W.1).card = 12 := by
      rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ, W.2]
    simp [U16, V16, ip_uB_vB, hcard]
    decide

lemma U16V16_off (i j : Idx16) (hij : i ≠ j) : ip (U16 i) (V16 j) ≠ 0 := by
  cases i with
  | inl S =>
    cases j with
    | inl T =>
      have hne : S.1 ≠ T.1 := by
        intro h
        apply hij
        exact congrArg Sum.inl (Subtype.ext h)
      have hpos := card_sdiff_pos_of_same_card (S.2.trans T.2.symm) hne
      have hle := card_sdiff_le_five (T := T.1) S.2
      simpa [U16, V16, ip_uA_vA] using five_mul_card_ne_zero hpos hle
    | inr W =>
      have hnot := not_subset_of_card_five_four S.2 W.2
      have hpos : 1 ≤ (S.1 \ W.1).card := by
        have : (S.1 \ W.1).Nonempty := sdiff_nonempty.mpr hnot
        exact Nat.succ_le_of_lt (card_pos.mpr this)
      have hle := card_sdiff_le_five (T := W.1) S.2
      simpa [U16, V16, ip_uA_vB] using five_mul_card_ne_zero hpos hle
  | inr W =>
    cases j with
    | inl S =>
      have hcard := card_compl_union_four_five W.2 S.2
      have hmod : ((univ \ (W.1 ∪ S.1)).card) % 6 ≠ 0 := by
        have hinter : (W.1 ∩ S.1).card ≤ 4 :=
          (card_le_card inter_subset_left).trans_eq W.2
        have : 7 ≤ (univ \ (W.1 ∪ S.1)).card ∧
            (univ \ (W.1 ∪ S.1)).card ≤ 11 := by
          constructor <;> omega
        omega
      simpa [U16, V16, ip_uB_vA] using zmod6_ne_zero_of_mod hmod
    | inr Z =>
      have hne : W.1 ≠ Z.1 := by
        intro h
        apply hij
        exact congrArg Sum.inr (Subtype.ext h)
      have hinter : (W.1 ∩ Z.1).card ≤ 3 := by
        have hle : (W.1 ∩ Z.1).card ≤ 4 :=
          (card_le_card inter_subset_left).trans_eq W.2
        have hnecard : (W.1 ∩ Z.1).card ≠ 4 := by
          intro hc
          have hWsub : W.1 ⊆ Z.1 := by
            have : W.1 ∩ Z.1 = W.1 :=
              eq_of_subset_of_card_le inter_subset_left (by simp [hc, W.2])
            intro x hx
            have : x ∈ W.1 ∩ Z.1 := by simp [this, hx]
            exact (mem_inter.mp this).2
          have : W.1 = Z.1 := eq_of_subset_of_card_le hWsub (by simp [W.2, Z.2])
          exact hne this
        omega
      have hcard := card_compl_union_four W.2 Z.2
      have hmod : ((univ \ (W.1 ∪ Z.1)).card) % 6 ≠ 0 := by
        have : 8 ≤ (univ \ (W.1 ∪ Z.1)).card ∧
            (univ \ (W.1 ∪ Z.1)).card ≤ 11 := by
          constructor <;> omega
        omega
      simpa [U16, V16, ip_uB_vB] using zmod6_ne_zero_of_mod hmod

lemma U16V16_isMV : IsMV U16 V16 :=
  ⟨U16V16_diag, U16V16_off⟩

lemma card_idx16 : Fintype.card Idx16 = 6188 := by
  have hL : Fintype.card Left16 = Nat.choose 16 5 := Fintype.card_finset_len 5
  have hR : Fintype.card Right16 = Nat.choose 16 4 := Fintype.card_finset_len 4
  simp [Idx16, hL, hR]
  decide

/-- There is a matching-vector family of size `6188` in dimension `16`. -/
theorem exists_mv_m16_M6188 :
    ∃ (U V : Idx16 → Fin 16 → ZMod 6),
      Fintype.card Idx16 = 6188 ∧ IsMV U V :=
  ⟨U16, V16, card_idx16, U16V16_isMV⟩

end MatchingVectorsZ6
end Mod6Statements
