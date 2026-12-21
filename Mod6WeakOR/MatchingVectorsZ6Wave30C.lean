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

* dimension `6` and size `123`, from an explicit table;
* dimension `17` and size `6341`, from three constant-weight orbits.
-/

open Finset

namespace Mod6Statements
namespace MatchingVectorsZ6Wave30C

/-- Inner product of two coordinate functions. -/
def ip {m : ℕ} (u v : Fin m → ZMod 6) : ZMod 6 :=
  ∑ i, u i * v i

/-- A matching-vector family indexed by `ι`. -/
def IsMV {ι : Type} {m : ℕ} (U V : ι → Fin m → ZMod 6) : Prop :=
  (∀ i, ip (U i) (V i) = 0) ∧ ∀ i j, i ≠ j → ip (U i) (V j) ≠ 0

/-! ## Explicit dimension-6 family of size 123 -/

/-- Raw left coordinates. -/
def U6raw : Fin 123 → Fin 6 → Nat :=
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
    ![1, 5, 5, 2, 5, 5],
    ![1, 3, 1, 1, 1, 1],
    ![1, 4, 4, 1, 2, 1],
    ![2, 2, 5, 2, 5, 1],
    ![5, 5, 2, 2, 1, 2],
    ![1, 5, 5, 2, 2, 2],
    ![0, 0, 0, 1, 1, 3],
    ![3, 3, 3, 4, 1, 3]
  ]

/-- Raw right coordinates. -/
def V6raw : Fin 123 → Fin 6 → Nat :=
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
    ![5, 2, 2, 3, 2, 5],
    ![5, 5, 5, 5, 5, 1],
    ![2, 5, 2, 2, 2, 0],
    ![5, 2, 2, 0, 2, 2],
    ![5, 5, 5, 0, 2, 2],
    ![5, 5, 2, 0, 5, 2],
    ![5, 5, 5, 0, 0, 2],
    ![2, 2, 2, 3, 0, 2]
  ]

/-- Left vectors of the dimension-6 family. -/
def U6 (i : Fin 123) : Fin 6 → ZMod 6 :=
  fun k => (U6raw i k : ZMod 6)

/-- Right vectors of the dimension-6 family. -/
def V6 (i : Fin 123) : Fin 6 → ZMod 6 :=
  fun k => (V6raw i k : ZMod 6)

/-- Boolean checker for the explicit dimension-6 table. -/
def check6 : Bool :=
  (List.finRange 123).all fun i =>
    decide (ip (U6 i) (V6 i) = 0) &&
      (List.finRange 123).all fun j =>
        i == j || decide (ip (U6 i) (V6 j) ≠ 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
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

/-- There is a matching-vector family of size `123` in dimension `6`. -/
theorem exists_mv_m6_M123 :
    ∃ U V : Fin 123 → Fin 6 → ZMod 6, IsMV U V :=
  ⟨U6, V6, U6V6_isMV⟩

/-! ## Dimension-17 family of size 6341 -/

/-- Two-level vector: `xin` on `S` and `xout` off `S`. -/
def twoLevel {m : ℕ} (S : Finset (Fin m)) (xin xout : ZMod 6) : Fin m → ZMod 6 :=
  fun i => if i ∈ S then xin else xout

lemma ip_twoLevel {m : ℕ} (S T : Finset (Fin m)) (ui uo vi vo : ZMod 6) :
    ip (twoLevel S ui uo) (twoLevel T vi vo) =
      ((S ∩ T).card : ZMod 6) * (ui * vi) +
        ((S \ T).card : ZMod 6) * (ui * vo) +
          ((T \ S).card : ZMod 6) * (uo * vi) +
            ((univ \ (S ∪ T)).card : ZMod 6) * (uo * vo) := by
  classical
  unfold ip twoLevel
  have hterm :
      ∀ i : Fin m,
        (if i ∈ S then ui else uo) * (if i ∈ T then vi else vo) =
          (if i ∈ S ∩ T then ui * vi else 0) +
            (if i ∈ S \ T then ui * vo else 0) +
              (if i ∈ T \ S then uo * vi else 0) +
                (if i ∈ univ \ (S ∪ T) then uo * vo else 0) := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht, mem_sdiff, mem_union,
      mem_inter]
  simp_rw [hterm, sum_add_distrib]
  have hsum (P : Finset (Fin m)) (c : ZMod 6) :
      (∑ i : Fin m, if i ∈ P then c else 0) = (P.card : ZMod 6) * c := by
    rw [sum_ite]
    simp [sum_const, nsmul_eq_mul]
  have hinter :
      (∑ i : Fin m, if i ∈ S ∧ i ∈ T then ui * vi else 0) =
        ((S ∩ T).card : ZMod 6) * (ui * vi) := by
    have hfun :
        (fun i : Fin m => if i ∈ S ∧ i ∈ T then ui * vi else 0) =
          fun i => if i ∈ S ∩ T then ui * vi else 0 := by
      funext i; simp [mem_inter]
    rw [hfun, hsum]
  have hsdiff :
      (∑ i : Fin m, if i ∈ S ∧ i ∉ T then ui * vo else 0) =
        ((S \ T).card : ZMod 6) * (ui * vo) := by
    have hfun :
        (fun i : Fin m => if i ∈ S ∧ i ∉ T then ui * vo else 0) =
          fun i => if i ∈ S \ T then ui * vo else 0 := by
      funext i; simp [mem_sdiff]
    rw [hfun, hsum]
  have htdiff :
      (∑ i : Fin m, if i ∈ T ∧ i ∉ S then uo * vi else 0) =
        ((T \ S).card : ZMod 6) * (uo * vi) := by
    have hfun :
        (fun i : Fin m => if i ∈ T ∧ i ∉ S then uo * vi else 0) =
          fun i => if i ∈ T \ S then uo * vi else 0 := by
      funext i; simp [mem_sdiff]
    rw [hfun, hsum]
  have hneither :
      (∑ i : Fin m, if i ∉ S ∧ i ∉ T then uo * vo else 0) =
        ((univ \ (S ∪ T)).card : ZMod 6) * (uo * vo) := by
    have hfun :
        (fun i : Fin m => if i ∉ S ∧ i ∉ T then uo * vo else 0) =
          fun i => if i ∈ univ \ (S ∪ T) then uo * vo else 0 := by
      funext i; simp [mem_sdiff, mem_union]
    rw [hfun, hsum]
  simp [hinter, hsdiff, htdiff, hneither]

lemma card_sdiff_eq {m : ℕ} {S T : Finset (Fin m)} :
    (S \ T).card = S.card - (S ∩ T).card := by
  rw [card_sdiff, inter_comm]

lemma card_neither {m : ℕ} (S T : Finset (Fin m)) :
    (univ \ (S ∪ T)).card = m - (S ∪ T).card := by
  rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ]

lemma card_union_add_inter' {α : Type*} [DecidableEq α] (S T : Finset α) :
    (S ∪ T).card + (S ∩ T).card = S.card + T.card :=
  card_union_add_card_inter S T

lemma zmod6_ne_zero_of_mod {n : ℕ} (h : n % 6 ≠ 0) : (n : ZMod 6) ≠ 0 := by
  intro hz
  exact h (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff n 6).mp hz))

abbrev Set5 := {S : Finset (Fin 17) // S.card = 5}
abbrev Set2 := {S : Finset (Fin 17) // S.card = 2}
abbrev Set16 := {S : Finset (Fin 17) // S.card = 16}
abbrev Idx17 := Set5 ⊕ Set2 ⊕ Set16

def UA (S : Finset (Fin 17)) : Fin 17 → ZMod 6 := twoLevel S 3 4
def VA (S : Finset (Fin 17)) : Fin 17 → ZMod 6 := twoLevel S 4 5
def UB (S : Finset (Fin 17)) : Fin 17 → ZMod 6 := twoLevel S 5 0
def VB (S : Finset (Fin 17)) : Fin 17 → ZMod 6 := twoLevel S 0 1
def UC (S : Finset (Fin 17)) : Fin 17 → ZMod 6 := twoLevel S 3 2
def VC (S : Finset (Fin 17)) : Fin 17 → ZMod 6 := twoLevel S 4 3

def U17 : Idx17 → Fin 17 → ZMod 6
  | .inl S => UA S.1
  | .inr (.inl S) => UB S.1
  | .inr (.inr S) => UC S.1

def V17 : Idx17 → Fin 17 → ZMod 6
  | .inl S => VA S.1
  | .inr (.inl S) => VB S.1
  | .inr (.inr S) => VC S.1

lemma ip_AA (S T : Finset (Fin 17)) (hS : S.card = 5) (hT : T.card = 5) :
    ip (UA S) (VA T) = (((S ∩ T).card + 1 : Nat) : ZMod 6) := by
  have hinter : (S ∩ T).card ≤ 5 := (card_le_card inter_subset_left).trans_eq hS
  have hST : (S \ T).card = 5 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 5 - (S ∩ T).card := by
    simp [card_sdiff_eq, hT, inter_comm]
  have hU : (S ∪ T).card + (S ∩ T).card = 10 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hN : (univ \ (S ∪ T)).card = 7 + (S ∩ T).card := by
    rw [card_neither]; omega
  simp [UA, VA, ip_twoLevel, hST, hTS, hN]
  have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 ∨
      (S ∩ T).card = 3 ∨ (S ∩ T).card = 4 ∨ (S ∩ T).card = 5 := by omega
  rcases hk with h | h | h | h | h | h <;> simp [h] <;> decide

lemma ip_BB (S T : Finset (Fin 17)) (hS : S.card = 2) (hT : T.card = 2) :
    ip (UB S) (VB T) = (5 : ZMod 6) * ((2 - (S ∩ T).card : Nat) : ZMod 6) := by
  have hinter : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hS
  have hST : (S \ T).card = 2 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 2 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hU : (S ∪ T).card + (S ∩ T).card = 4 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hN : (univ \ (S ∪ T)).card = 13 + (S ∩ T).card := by
    rw [card_neither]; omega
  simp [UB, VB, ip_twoLevel, hST, hTS, hN]
  have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  rcases hk with h | h | h <;> simp [h] <;> decide

lemma ip_CC (S T : Finset (Fin 17)) (hS : S.card = 16) (hT : T.card = 16) :
    ip (UC S) (VC T) =
      if S = T then 0 else 5 := by
  by_cases hEq : S = T
  · subst hEq
    have hN : (univ \ S).card = 1 := by
      rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ, hS]
    simp [UC, VC, ip_twoLevel, hS, hN]
    decide
  · have hinter : (S ∩ T).card = 15 := by
      have hle : (S ∩ T).card ≤ 16 := (card_le_card inter_subset_left).trans_eq hS
      have hne : (S ∩ T).card ≠ 16 := by
        intro hc
        have hSsub : S ⊆ T := by
          have : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by simp [hc, hS])
          intro x hx
          have : x ∈ S ∩ T := by simp [this, hx]
          exact (mem_inter.mp this).2
        have : S = T := eq_of_subset_of_card_le hSsub (by simp [hS, hT])
        exact hEq this
      have hU : (S ∪ T).card + (S ∩ T).card = 32 := by
        simpa [hS, hT] using card_union_add_card_inter S T
      have hUnion : (S ∪ T).card ≤ 17 := card_le_univ _
      omega
    have hST : (S \ T).card = 1 := by simp [card_sdiff_eq, hS, hinter]
    have hTS : (T \ S).card = 1 := by simp [card_sdiff_eq, hT, hinter, inter_comm]
    have hN : (univ \ (S ∪ T)).card = 0 := by
      have hU : (S ∪ T).card + (S ∩ T).card = 32 := by
        simpa [hS, hT] using card_union_add_card_inter S T
      rw [card_neither]; omega
    simp [UC, VC, ip_twoLevel, hST, hTS, hN, hinter, hEq]
    decide

lemma ip_AB (S T : Finset (Fin 17)) (hS : S.card = 5) (hT : T.card = 2) :
    ip (UA S) (VB T) = ((1 + (S ∩ T).card : Nat) : ZMod 6) := by
  have hinter : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hT
  have hST : (S \ T).card = 5 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 2 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hU : (S ∪ T).card + (S ∩ T).card = 7 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hN : (univ \ (S ∪ T)).card = 10 + (S ∩ T).card := by
    rw [card_neither]; omega
  simp [UA, VB, ip_twoLevel, hST, hTS, hN]
  have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  rcases hk with h | h | h <;> simp [h] <;> decide

lemma ip_BA (S T : Finset (Fin 17)) (hS : S.card = 2) (hT : T.card = 5) :
    ip (UB S) (VA T) = (5 : ZMod 6) * ((10 - (S ∩ T).card : Nat) : ZMod 6) := by
  have hinter : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hS
  have hST : (S \ T).card = 2 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 5 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hU : (S ∪ T).card + (S ∩ T).card = 7 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hN : (univ \ (S ∪ T)).card = 10 + (S ∩ T).card := by
    rw [card_neither]; omega
  simp [UB, VA, ip_twoLevel, hST, hTS, hN]
  have hk : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  rcases hk with h | h | h <;> simp [h] <;> decide

lemma ip_AC (S T : Finset (Fin 17)) (hS : S.card = 5) (hT : T.card = 16) :
    ip (UA S) (VC T) ≠ 0 := by
  have hU : (S ∪ T).card + (S ∩ T).card = 21 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hUnion : (S ∪ T).card ≤ 17 := card_le_univ _
  have hinter_ge : 4 ≤ (S ∩ T).card := by omega
  have hinter_le : (S ∩ T).card ≤ 5 := (card_le_card inter_subset_left).trans_eq hS
  have hk : (S ∩ T).card = 4 ∨ (S ∩ T).card = 5 := by omega
  have hST : (S \ T).card = 5 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 16 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hN : (univ \ (S ∪ T)).card = (S ∩ T).card - 4 := by
    rw [card_neither]; omega
  simp [UA, VC, ip_twoLevel, hST, hTS, hN]
  rcases hk with h | h <;> simp [h] <;> decide

lemma ip_CA (S T : Finset (Fin 17)) (hS : S.card = 16) (hT : T.card = 5) :
    ip (UC S) (VA T) ≠ 0 := by
  have hU : (S ∪ T).card + (S ∩ T).card = 21 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hUnion : (S ∪ T).card ≤ 17 := card_le_univ _
  have hinter_ge : 4 ≤ (S ∩ T).card := by omega
  have hinter_le : (S ∩ T).card ≤ 5 := (card_le_card inter_subset_right).trans_eq hT
  have hk : (S ∩ T).card = 4 ∨ (S ∩ T).card = 5 := by omega
  have hST : (S \ T).card = 16 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 5 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hN : (univ \ (S ∪ T)).card = (S ∩ T).card - 4 := by
    rw [card_neither]; omega
  simp [UC, VA, ip_twoLevel, hST, hTS, hN]
  rcases hk with h | h <;> simp [h] <;> decide

lemma ip_BC (S T : Finset (Fin 17)) (hS : S.card = 2) (hT : T.card = 16) :
    ip (UB S) (VC T) ≠ 0 := by
  have hU : (S ∪ T).card + (S ∩ T).card = 18 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hUnion : (S ∪ T).card ≤ 17 := card_le_univ _
  have hinter_ge : 1 ≤ (S ∩ T).card := by omega
  have hinter_le : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hS
  have hk : (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  have hST : (S \ T).card = 2 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 16 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hN : (univ \ (S ∪ T)).card = (S ∩ T).card - 1 := by
    rw [card_neither]; omega
  simp [UB, VC, ip_twoLevel, hST, hTS, hN]
  rcases hk with h | h <;> simp [h] <;> decide

lemma ip_CB (S T : Finset (Fin 17)) (hS : S.card = 16) (hT : T.card = 2) :
    ip (UC S) (VB T) ≠ 0 := by
  have hU : (S ∪ T).card + (S ∩ T).card = 18 := by
    simpa [hS, hT] using card_union_add_card_inter S T
  have hUnion : (S ∪ T).card ≤ 17 := card_le_univ _
  have hinter_ge : 1 ≤ (S ∩ T).card := by omega
  have hinter_le : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hT
  have hk : (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  have hST : (S \ T).card = 16 - (S ∩ T).card := by simp [card_sdiff_eq, hS]
  have hTS : (T \ S).card = 2 - (S ∩ T).card := by simp [card_sdiff_eq, hT, inter_comm]
  have hN : (univ \ (S ∪ T)).card = (S ∩ T).card - 1 := by
    rw [card_neither]; omega
  simp [UC, VB, ip_twoLevel, hST, hTS, hN]
  rcases hk with h | h <;> simp [h] <;> decide

lemma ne_of_subtype {α : Type*} {p : α → Prop} {x y : Subtype p} (h : x.1 ≠ y.1) : x ≠ y :=
  fun eq => h (congrArg Subtype.val eq)

lemma U17V17_diag (i : Idx17) : ip (U17 i) (V17 i) = 0 := by
  cases i with
  | inl S =>
    simp [U17, V17]
    rw [ip_AA S.1 S.1 S.2 S.2]
    simp [S.2]
    decide
  | inr i =>
    cases i with
    | inl S =>
      have := ip_BB S.1 S.1 S.2 S.2
      simpa [U17, V17, inter_self, S.2] using this
    | inr S =>
      have := ip_CC S.1 S.1 S.2 S.2
      simpa [U17, V17] using this

lemma U17V17_off (i j : Idx17) (hij : i ≠ j) : ip (U17 i) (V17 j) ≠ 0 := by
  cases i with
  | inl S =>
    cases j with
    | inl T =>
      have hne : S.1 ≠ T.1 := fun h => hij (congrArg Sum.inl (Subtype.ext h))
      have hinter : (S.1 ∩ T.1).card ≤ 4 := by
        have hle : (S.1 ∩ T.1).card ≤ 5 := (card_le_card inter_subset_left).trans_eq S.2
        have hnecard : (S.1 ∩ T.1).card ≠ 5 := by
          intro hc
          have hSsub : S.1 ⊆ T.1 := by
            have : S.1 ∩ T.1 = S.1 :=
              eq_of_subset_of_card_le inter_subset_left (by simp [hc, S.2])
            intro x hx
            have : x ∈ S.1 ∩ T.1 := by simp [this, hx]
            exact (mem_inter.mp this).2
          exact hne (eq_of_subset_of_card_le hSsub (by simp [S.2, T.2]))
        omega
      have hip := ip_AA S.1 T.1 S.2 T.2
      have : ((S.1 ∩ T.1).card + 1) % 6 ≠ 0 := by omega
      simpa [U17, V17, hip] using zmod6_ne_zero_of_mod this
    | inr j =>
      cases j with
      | inl T =>
        have hip := ip_AB S.1 T.1 S.2 T.2
        have hinter : (S.1 ∩ T.1).card ≤ 2 := (card_le_card inter_subset_right).trans_eq T.2
        have : (1 + (S.1 ∩ T.1).card) % 6 ≠ 0 := by omega
        simpa [U17, V17, hip] using zmod6_ne_zero_of_mod this
      | inr T =>
        simpa [U17, V17] using ip_AC S.1 T.1 S.2 T.2
  | inr i =>
    cases i with
    | inl S =>
      cases j with
      | inl T =>
        have hip := ip_BA S.1 T.1 S.2 T.2
        have hinter : (S.1 ∩ T.1).card ≤ 2 := (card_le_card inter_subset_left).trans_eq S.2
        have hk : (S.1 ∩ T.1).card = 0 ∨ (S.1 ∩ T.1).card = 1 ∨ (S.1 ∩ T.1).card = 2 := by
          omega
        have hne : (5 : ZMod 6) * ((10 - (S.1 ∩ T.1).card : Nat) : ZMod 6) ≠ 0 := by
          rcases hk with h | h | h <;> simp [h] <;> decide
        simpa [U17, V17, hip] using hne
      | inr j =>
        cases j with
        | inl T =>
          have hne : S.1 ≠ T.1 := fun h =>
            hij (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext h))
          have hinter : (S.1 ∩ T.1).card ≤ 1 := by
            have hle : (S.1 ∩ T.1).card ≤ 2 := (card_le_card inter_subset_left).trans_eq S.2
            have hnecard : (S.1 ∩ T.1).card ≠ 2 := by
              intro hc
              have hSsub : S.1 ⊆ T.1 := by
                have : S.1 ∩ T.1 = S.1 :=
                  eq_of_subset_of_card_le inter_subset_left (by simp [hc, S.2])
                intro x hx
                have : x ∈ S.1 ∩ T.1 := by simp [this, hx]
                exact (mem_inter.mp this).2
              exact hne (eq_of_subset_of_card_le hSsub (by simp [S.2, T.2]))
            omega
          have hip := ip_BB S.1 T.1 S.2 T.2
          have : (5 * (2 - (S.1 ∩ T.1).card)) % 6 ≠ 0 := by
            have : (S.1 ∩ T.1).card = 0 ∨ (S.1 ∩ T.1).card = 1 := by omega
            rcases this with h | h <;> simp [h]
          simpa [U17, V17, hip] using zmod6_ne_zero_of_mod (n := 5 * (2 - (S.1 ∩ T.1).card)) this
        | inr T =>
          simpa [U17, V17] using ip_BC S.1 T.1 S.2 T.2
    | inr S =>
      cases j with
      | inl T =>
        simpa [U17, V17] using ip_CA S.1 T.1 S.2 T.2
      | inr j =>
        cases j with
        | inl T =>
          simpa [U17, V17] using ip_CB S.1 T.1 S.2 T.2
        | inr T =>
          have hne : S.1 ≠ T.1 := fun h =>
            hij (congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext h))
          have hip := ip_CC S.1 T.1 S.2 T.2
          simp [U17, V17, hip, hne]
          decide

lemma U17V17_isMV : IsMV U17 V17 :=
  ⟨U17V17_diag, U17V17_off⟩

lemma card_idx17 : Fintype.card Idx17 = 6341 := by
  have h5 : Fintype.card Set5 = Nat.choose 17 5 := Fintype.card_finset_len 5
  have h2 : Fintype.card Set2 = Nat.choose 17 2 := Fintype.card_finset_len 2
  have h16 : Fintype.card Set16 = Nat.choose 17 16 := Fintype.card_finset_len 16
  simp [Idx17, h5, h2, h16]
  decide

/-- There is a matching-vector family of size `6341` in dimension `17`. -/
theorem exists_mv_m17_M6341 :
    ∃ (U V : Idx17 → Fin 17 → ZMod 6),
      Fintype.card Idx17 = 6341 ∧ IsMV U V :=
  ⟨U17, V17, card_idx17, U17V17_isMV⟩

end MatchingVectorsZ6Wave30C
end Mod6Statements

