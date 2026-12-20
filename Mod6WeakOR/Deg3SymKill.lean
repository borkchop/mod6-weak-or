import Mod6WeakOR.CubicConstant
import Mod6WeakOR.NormFormCap
import Mod6WeakOR.QuadTwoSided

/-!
# Exact `d = 3` symmetric boundary: `N = 27` versus `N = 28`

The symmetric degree-`3` pair
`q = e₁ + e₂ + e₃` over `ZMod 2` and `F = 2 e₂ + e₃` over `ZMod 3`
is a weak-OR pair on `27` points. Both sides die at `N = 28`:

* `F = 2 e₂ + e₃` vanishes on every set whose cardinality is `0`, `1` or
  `5` modulo `9`. The `{1} + 9 + 9 + 9` partition of `Fin 28` therefore
  produces a `4`-dimensional block cube on which `F` is identically zero
  off the origin, so no degree-`3` binary `q` can complete a weak-OR pair.
* `q = e₁ + e₂ + e₃` vanishes whenever `4` divides the cardinality. Seven
  disjoint `4`-blocks in `Fin 28` produce a `7`-cube on which `q` is
  identically zero. The square of any degree-`3` partner then has
  multilinear degree at most `6 < 7`, so its alternating sum vanishes,
  while a weak-OR partner would make that sum equal to `-1`.

The `N = 27` witness is elementary arithmetic: the two vanishing criteria
are disjoint on `{1, …, 27}`.
-/

open Finset

namespace Mod6Statements

/-! ## Symmetric polynomials `e₁ + e₂ + e₃` and `2 e₂ + e₃` -/

/-- `q = e₁ + e₂ + e₃` over `ZMod 2`: every monomial of size `1`, `2` or
`3` has coefficient `1`. -/
def e1e2e3 (N : ℕ) : Poly (ZMod 2) (Fin N) 3 where
  coeff s := if 1 ≤ s.card ∧ s.card ≤ 3 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    have hnot : ¬ (1 ≤ s.card ∧ s.card ≤ 3) := by
      rcases hs with h0 | hgt
      · omega
      · omega
    rw [ite_eq_right hnot]

/-- `F = 2 e₂ + e₃` over `ZMod 3`: pair coefficients `2`, triple
coefficients `1`. -/
def twoE2PlusE3 (N : ℕ) : Poly (ZMod 3) (Fin N) 3 where
  coeff s := if s.card = 2 then 2 else if s.card = 3 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    have h2 : s.card ≠ 2 := by
      rcases hs with h0 | hgt <;> omega
    have h3 : s.card ≠ 3 := by
      rcases hs with h0 | hgt <;> omega
    simp [h2, h3]

lemma e1e2e3_is (N : ℕ) : IsE1PlusE2PlusE3 (e1e2e3 N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [e1e2e3, card_singleton]
  · intro i j hij
    simp [e1e2e3, card_pair hij]
  · intro i j k hij hik hjk
    have hcard : ({i, j, k} : Finset (Fin N)).card = 3 :=
      (card_triple_eq_three_iff).mpr ⟨hij, hik, hjk⟩
    simp [e1e2e3, hcard]

/-- Evaluation of `e₁ + e₂ + e₃` is `|V| + C(|V|, 2) + C(|V|, 3)` in
`ZMod 2`. -/
lemma eval_e1e2e3 (N : ℕ) (V : Finset (Fin N)) :
    eval (e1e2e3 N) V =
      ((V.card + V.card.choose 2 + V.card.choose 3 : ℕ) : ZMod 2) := by
  have hq := e1e2e3_is N
  rw [eval_cubic_by_card, sum_powersetCard_one_allOnes hq,
    sum_powersetCard_two_allOnes hq, sum_powersetCard_three_allOnes hq]
  simp [Nat.cast_add, add_assoc]

lemma eval_e1e2e3_eq_zero_iff (N : ℕ) (V : Finset (Fin N)) :
    eval (e1e2e3 N) V = 0 ↔ V.card % 4 = 0 := by
  rw [eval_e1PlusE2PlusE3 (e1e2e3_is N)]
  split_ifs with h <;> simp [h]

lemma eval_e1e2e3_eq_zero_of_four_dvd {N : ℕ} {V : Finset (Fin N)}
    (h : 4 ∣ V.card) : eval (e1e2e3 N) V = 0 :=
  (eval_e1e2e3_eq_zero_iff N V).mpr (Nat.mod_eq_zero_of_dvd h)

lemma eval_twoE2PlusE3 (N : ℕ) (V : Finset (Fin N)) :
    eval (twoE2PlusE3 N) V =
      (2 : ZMod 3) * (V.card.choose 2 : ZMod 3) +
        (V.card.choose 3 : ZMod 3) := by
  classical
  unfold eval twoE2PlusE3
  have hsplit :
      ∑ s ∈ V.powerset,
          (if s.card = 2 then (2 : ZMod 3) else if s.card = 3 then 1 else 0) =
        ∑ s ∈ V.powerset, (if s.card = 2 then (2 : ZMod 3) else 0) +
          ∑ s ∈ V.powerset, (if s.card = 3 then (1 : ZMod 3) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro s _
    by_cases h2 : s.card = 2
    · simp [h2]
    · simp [h2]
  have h2 :
      ∑ s ∈ V.powerset, (if s.card = 2 then (2 : ZMod 3) else 0) =
        (2 : ZMod 3) * (V.card.choose 2 : ZMod 3) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hfilt : V.powerset.filter (fun s => s.card = 2) = V.powersetCard 2 := by
      rw [powersetCard_eq_filter]
    rw [hfilt, card_powersetCard]
  have h3 :
      ∑ s ∈ V.powerset, (if s.card = 3 then (1 : ZMod 3) else 0) =
        (V.card.choose 3 : ZMod 3) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hfilt : V.powerset.filter (fun s => s.card = 3) = V.powersetCard 3 := by
      rw [powersetCard_eq_filter]
    rw [hfilt, card_powersetCard]
  rw [hsplit, h2, h3]

/-! ## Lucas reductions modulo `3` and the residue criterion mod `9` -/

lemma choose_cast_zmod3 (n k : ℕ) :
    (n.choose k : ZMod 3) =
      ((n % 3).choose (k % 3) * (n / 3).choose (k / 3) : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)

lemma choose_two_cast_zmod3 (n : ℕ) :
    (n.choose 2 : ZMod 3) = if n % 3 = 2 then 1 else 0 := by
  rw [choose_cast_zmod3]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases hmod with h | h | h <;> simp [h]

lemma choose_three_cast_zmod3 (n : ℕ) :
    (n.choose 3 : ZMod 3) = ((n / 3 : ℕ) : ZMod 3) := by
  rw [choose_cast_zmod3]
  have h0 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases h0 with h | h | h <;> simp [h, Nat.choose_one_right]

lemma mod_nine_mod_three (n : ℕ) : n % 3 = n % 9 % 3 :=
  (Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)).symm

lemma div_three_mod_three (n : ℕ) : n / 3 % 3 = n % 9 / 3 := by
  have hn : n = 9 * (n / 9) + n % 9 := (Nat.div_add_mod n 9).symm
  have hdiv : n / 3 = 3 * (n / 9) + n % 9 / 3 := by
    conv_lhs => rw [hn]
    have h9 : 9 * (n / 9) = 3 * (3 * (n / 9)) := by ring
    rw [h9, Nat.mul_add_div (by decide : 0 < 3)]
  rw [hdiv, add_comm, Nat.add_mul_mod_self_left]
  have hr : n % 9 < 9 := Nat.mod_lt n (by decide)
  have : n % 9 / 3 < 3 := Nat.div_lt_of_lt_mul (by omega)
  exact Nat.mod_eq_of_lt this

lemma div_three_cast_eq_mod_nine (n : ℕ) :
    ((n / 3 : ℕ) : ZMod 3) = ((n % 9 / 3 : ℕ) : ZMod 3) := by
  rw [← ZMod.natCast_mod (n / 3) 3, div_three_mod_three]

/-- `2 C(k, 2) + C(k, 3)` vanishes in `ZMod 3` if and only if
`k % 9 ∈ {0, 1, 5}`. The value depends only on `k % 9`. -/
lemma two_e2_plus_e3_weight_eq_zero_iff (k : ℕ) :
    (2 : ZMod 3) * (k.choose 2 : ZMod 3) + (k.choose 3 : ZMod 3) = 0 ↔
      k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 5 := by
  rw [choose_two_cast_zmod3, choose_three_cast_zmod3, mod_nine_mod_three,
    div_three_cast_eq_mod_nine]
  have hr : k % 9 < 9 := Nat.mod_lt k (by decide)
  interval_cases k % 9 <;> decide

lemma eval_twoE2PlusE3_eq_zero_iff (N : ℕ) (V : Finset (Fin N)) :
    eval (twoE2PlusE3 N) V = 0 ↔
      V.card % 9 = 0 ∨ V.card % 9 = 1 ∨ V.card % 9 = 5 := by
  rw [eval_twoE2PlusE3, two_e2_plus_e3_weight_eq_zero_iff]

/-! ## The two vanishing criteria are disjoint on `{1, …, 27}` -/

lemma four_mul_mod_nine_not_015 {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6) :
    ¬ ((4 * m) % 9 = 0 ∨ (4 * m) % 9 = 1 ∨ (4 * m) % 9 = 5) := by
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma four_dvd_not_mod9_015 {k : ℕ} (hk1 : 1 ≤ k) (hk27 : k ≤ 27)
    (h4 : k % 4 = 0) :
    ¬ (k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 5) := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h4
  have hm1 : 1 ≤ m := by omega
  have hm6 : m ≤ 6 := by omega
  exact four_mul_mod_nine_not_015 hm1 hm6

/-! ## Exact `N = 27` witness -/

/-- Symmetric binary cubic on `27` points. -/
def symQ27 : Poly (ZMod 2) (Fin 27) 3 := e1e2e3 27

/-- Symmetric ternary cubic on `27` points. -/
def symF27 : Poly (ZMod 3) (Fin 27) 3 := twoE2PlusE3 27

/-- Symmetric binary cubic on `28` points. -/
def symQ28 : Poly (ZMod 2) (Fin 28) 3 := e1e2e3 28

/-- Symmetric ternary cubic on `28` points. -/
def symF28 : Poly (ZMod 3) (Fin 28) 3 := twoE2PlusE3 28

/-- **Exact `d = 3` symmetric witness at `N = 27`.** For every nonempty
`V ⊆ Fin 27`, the weights at which `q = e₁ + e₂ + e₃` vanishes
(`|V| % 4 = 0`) and the weights at which `F = 2 e₂ + e₃` vanishes
(`|V| % 9 ∈ {0, 1, 5}`) are disjoint. -/
theorem deg3_sym_witness_27 : WeakORPair symQ27 symF27 := by
  intro V hV hboth
  have hcard1 : 1 ≤ V.card := card_pos.mpr hV
  have hcard27 : V.card ≤ 27 := by
    simpa using card_le_univ V
  have h4 : V.card % 4 = 0 :=
    (eval_e1e2e3_eq_zero_iff 27 V).mp hboth.1
  have h9 : V.card % 9 = 0 ∨ V.card % 9 = 1 ∨ V.card % 9 = 5 :=
    (eval_twoE2PlusE3_eq_zero_iff 27 V).mp hboth.2
  exact four_dvd_not_mod9_015 hcard1 hcard27 h4 h9

/-! ## `{1} + 9 + 9 + 9` partition of `Fin 28` -/

/-- The four blocks of sizes `1, 9, 9, 9`. -/
def block1999 (j : Fin 4) : Finset (Fin 28) :=
  if j.val = 0 then {(0 : Fin 28)}
  else if j.val = 1 then univ.filter fun x : Fin 28 => 1 ≤ x.val ∧ x.val ≤ 9
  else if j.val = 2 then univ.filter fun x : Fin 28 => 10 ≤ x.val ∧ x.val ≤ 18
  else univ.filter fun x : Fin 28 => 19 ≤ x.val

lemma mem_block1999_zero {x : Fin 28} :
    x ∈ block1999 0 ↔ x = 0 := by
  simp [block1999]

lemma mem_block1999_one {x : Fin 28} :
    x ∈ block1999 1 ↔ 1 ≤ x.val ∧ x.val ≤ 9 := by
  simp [block1999]

lemma mem_block1999_two {x : Fin 28} :
    x ∈ block1999 2 ↔ 10 ≤ x.val ∧ x.val ≤ 18 := by
  simp [block1999]

lemma mem_block1999_three {x : Fin 28} :
    x ∈ block1999 3 ↔ 19 ≤ x.val := by
  simp [block1999]

lemma block1999_card_zero : (block1999 0).card = 1 := by
  simp [block1999]

lemma card_filter_Icc_fin28 {a b : ℕ} (hb : b < 28) (hab : a ≤ b) :
    ((univ : Finset (Fin 28)).filter fun x => a ≤ x.val ∧ x.val ≤ b).card =
      b + 1 - a := by
  let f : Fin (b + 1 - a) → Fin 28 := fun t =>
    ⟨a + t.val, by
      have ht := t.isLt
      omega⟩
  have himage :
      (univ : Finset (Fin 28)).filter (fun x => a ≤ x.val ∧ x.val ≤ b) =
        (univ : Finset (Fin (b + 1 - a))).image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      refine ⟨⟨x.val - a, by omega⟩, ?_⟩
      apply Fin.ext
      simp [f]
      omega
    · rintro ⟨t, rfl⟩
      have ht := t.isLt
      simp [f]
      omega
  rw [himage, card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    apply Fin.ext
    have := congrArg Fin.val h
    simp [f] at this
    omega

lemma block1999_card_one : (block1999 1).card = 9 := by
  simp only [block1999]
  exact card_filter_Icc_fin28 (by decide) (by decide)

lemma block1999_card_two : (block1999 2).card = 9 := by
  simp only [block1999]
  exact card_filter_Icc_fin28 (by decide) (by decide)

lemma block1999_card_three : (block1999 3).card = 9 := by
  have : block1999 3 =
      (univ : Finset (Fin 28)).filter fun x => 19 ≤ x.val ∧ x.val ≤ 27 := by
    ext x
    simp [block1999]
    omega
  rw [this]
  exact card_filter_Icc_fin28 (by decide) (by decide)

lemma block1999_card (j : Fin 4) :
    (block1999 j).card = if j = 0 then 1 else 9 := by
  fin_cases j
  · simp [block1999_card_zero]
  · simp [block1999_card_one]
  · simp [block1999_card_two]
  · simp [block1999_card_three]

lemma block1999_nonempty (j : Fin 4) : (block1999 j).Nonempty := by
  rw [← card_pos, block1999_card]
  split_ifs <;> decide

lemma block1999_disjoint {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (block1999 i) (block1999 j) := by
  rw [disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hx0 : x = 0 := (mem_block1999_zero).mp hxi
    have hx1 := (mem_block1999_one).mp hxj
    simp [hx0] at hx1
  · have hx0 : x = 0 := (mem_block1999_zero).mp hxi
    have hx2 := (mem_block1999_two).mp hxj
    simp [hx0] at hx2
  · have hx0 : x = 0 := (mem_block1999_zero).mp hxi
    have hx3 := (mem_block1999_three).mp hxj
    simp [hx0] at hx3
  · have hx1 := (mem_block1999_one).mp hxi
    have hx0 : x = 0 := (mem_block1999_zero).mp hxj
    simp [hx0] at hx1
  · exact hij rfl
  · have hx1 := (mem_block1999_one).mp hxi
    have hx2 := (mem_block1999_two).mp hxj
    omega
  · have hx1 := (mem_block1999_one).mp hxi
    have hx3 := (mem_block1999_three).mp hxj
    omega
  · have hx2 := (mem_block1999_two).mp hxi
    have hx0 : x = 0 := (mem_block1999_zero).mp hxj
    simp [hx0] at hx2
  · have hx2 := (mem_block1999_two).mp hxi
    have hx1 := (mem_block1999_one).mp hxj
    omega
  · exact hij rfl
  · have hx2 := (mem_block1999_two).mp hxi
    have hx3 := (mem_block1999_three).mp hxj
    omega
  · have hx3 := (mem_block1999_three).mp hxi
    have hx0 : x = 0 := (mem_block1999_zero).mp hxj
    simp [hx0] at hx3
  · have hx3 := (mem_block1999_three).mp hxi
    have hx1 := (mem_block1999_one).mp hxj
    omega
  · have hx3 := (mem_block1999_three).mp hxi
    have hx2 := (mem_block1999_two).mp hxj
    omega
  · exact hij rfl

lemma block1999_union_card (T : Finset (Fin 4)) :
    (T.biUnion block1999).card =
      (if (0 : Fin 4) ∈ T then 1 else 0) + 9 * (T.erase 0).card := by
  have hpw : (T : Set (Fin 4)).PairwiseDisjoint block1999 := by
    intro a _ b _ hab
    exact block1999_disjoint hab
  rw [card_biUnion hpw]
  by_cases h0 : (0 : Fin 4) ∈ T
  · have hsplit : T = insert 0 (T.erase 0) := (insert_erase h0).symm
    rw [hsplit, sum_insert (notMem_erase 0 T), block1999_card_zero]
    have hrest : ∑ j ∈ T.erase 0, (block1999 j).card =
        ∑ _j ∈ T.erase 0, 9 := by
      refine sum_congr rfl ?_
      intro j hj
      have hj0 : j ≠ 0 := (mem_erase.mp hj).1
      simp [block1999_card, hj0]
    rw [hrest, sum_const, nsmul_eq_mul, mul_comm]
    simp [h0]
  · have herase : T.erase 0 = T := erase_eq_of_notMem h0
    have hrest : ∑ j ∈ T, (block1999 j).card = ∑ _j ∈ T, 9 := by
      refine sum_congr rfl ?_
      intro j hj
      have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
      simp [block1999_card, hj0]
    rw [hrest, sum_const, nsmul_eq_mul, mul_comm, herase]
    simp [h0]

lemma block1999_union_mod_nine (T : Finset (Fin 4)) (hT : T.Nonempty) :
    (T.biUnion block1999).card % 9 = 0 ∨
      (T.biUnion block1999).card % 9 = 1 := by
  rw [block1999_union_card]
  by_cases h0 : (0 : Fin 4) ∈ T
  · simp [h0, Nat.add_mul_mod_self_left]
  · have hne : (T.erase 0).Nonempty := by
      obtain ⟨j, hj⟩ := hT
      have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
      exact ⟨j, mem_erase.mpr ⟨hj0, hj⟩⟩
    have hpos : 1 ≤ (T.erase 0).card := card_pos.mpr hne
    simp [h0, Nat.mul_mod_right]

lemma twoE2PlusE3_vanishes_on_block1999
    (T : Finset (Fin 4)) (hT : T.Nonempty) :
    eval (twoE2PlusE3 28) (T.biUnion block1999) = 0 := by
  rw [eval_twoE2PlusE3_eq_zero_iff]
  rcases block1999_union_mod_nine T hT with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **`F = 2 e₂ + e₃` is killed at `N = 28`.** For every degree-`3`
binary polynomial `q`, the pair `(q, 2 e₂ + e₃)` fails to be a weak-OR
pair on `28` points. The obstruction is the `{1} + 9 + 9 + 9` block cube:
`F` vanishes on all `15` nonempty unions, while a degree-`3` polynomial
cannot equal `1` on all of them. -/
theorem twoE2PlusE3_no_weakORPair_N28
    (q : Poly (ZMod 2) (Fin 28) 3) :
    ¬ WeakORPair q (twoE2PlusE3 28) :=
  NormFormCap.no_weakORPair_of_disjoint_zerosums
    block1999 block1999_nonempty (fun _ _ hij => block1999_disjoint hij)
    q (twoE2PlusE3 28) twoE2PlusE3_vanishes_on_block1999

theorem symF28_no_weakORPair
    (q : Poly (ZMod 2) (Fin 28) 3) :
    ¬ WeakORPair q symF28 :=
  twoE2PlusE3_no_weakORPair_N28 q

/-! ## `7 × 4` blocks and the alternating-sum obstruction -/

lemma fourBlock_covers_fin28 :
    (univ : Finset (Fin 28)) =
      univ.biUnion (QuadTwoSided.blockCoords (M := 28)) := by
  ext x
  constructor
  · intro _
    have hx : x.val < 28 := x.isLt
    have hdiv : x.val / 4 < 7 := Nat.div_lt_of_lt_mul (by omega)
    refine mem_biUnion.mpr ⟨⟨x.val / 4, hdiv⟩, mem_univ _, ?_⟩
    rw [QuadTwoSided.mem_blockCoords]
    have hval : (⟨x.val / 4, hdiv⟩ : Fin 7).val = x.val / 4 := rfl
    constructor
    · rw [hval]
      exact Nat.div_mul_le_self x.val 4
    · rw [hval]
      have hdecomp : x.val = 4 * (x.val / 4) + x.val % 4 :=
        (Nat.div_add_mod x.val 4).symm
      have hmod : x.val % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
  · intro _
    exact mem_univ _

lemma e1e2e3_vanishes_on_fourBlocks
    (T : Finset (Fin 7)) :
    eval (e1e2e3 28) (QuadTwoSided.activeSupport (M := 28) T) = 0 := by
  apply eval_e1e2e3_eq_zero_of_four_dvd
  rw [QuadTwoSided.activeSupport_card]
  exact dvd_mul_right 4 T.card

lemma activeSupport_nonempty {T : Finset (Fin 7)} (hT : T.Nonempty) :
    (QuadTwoSided.activeSupport (M := 28) T).Nonempty := by
  rw [← card_pos, QuadTwoSided.activeSupport_card]
  have : 0 < T.card := card_pos.mpr hT
  omega

/-- The square of a ternary evaluation, pulled back to the `7`-cube of
`4`-blocks. -/
def fourBlockSq (F : Poly (ZMod 3) (Fin 28) 3)
    (T : Finset (Fin 7)) : ZMod 3 :=
  (eval F (QuadTwoSided.activeSupport (M := 28) T)) ^ 2

lemma eval_eq_sum_support (F : Poly (ZMod 3) (Fin 28) 3)
    (T : Finset (Fin 7)) :
    eval F (QuadTwoSided.activeSupport (M := 28) T) =
      ∑ s ∈ (univ : Finset (Fin 28)).powerset,
        if s ⊆ QuadTwoSided.activeSupport (M := 28) T then F.coeff s else 0 := by
  unfold eval
  have hsub : (QuadTwoSided.activeSupport (M := 28) T).powerset ⊆
      (univ : Finset (Fin 28)).powerset :=
    powerset_mono.mpr (subset_univ _)
  rw [← sum_subset hsub]
  · refine sum_congr rfl ?_
    intro s hs
    have hs' : s ⊆ QuadTwoSided.activeSupport (M := 28) T := mem_powerset.mp hs
    simp [hs']
  · intro s _ hs
    have hs' : ¬ s ⊆ QuadTwoSided.activeSupport (M := 28) T := by
      simpa [mem_powerset] using hs
    simp [hs']

lemma fourBlockSq_eq_double_sum (F : Poly (ZMod 3) (Fin 28) 3)
    (T : Finset (Fin 7)) :
    fourBlockSq F T =
      ∑ s ∈ (univ : Finset (Fin 28)).powerset,
        ∑ t ∈ (univ : Finset (Fin 28)).powerset,
          if s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
              t ⊆ QuadTwoSided.activeSupport (M := 28) T then
            F.coeff s * F.coeff t else 0 := by
  unfold fourBlockSq
  rw [eval_eq_sum_support, pow_two, sum_mul_sum]
  refine sum_congr rfl ?_
  intro s _
  refine sum_congr rfl ?_
  intro t _
  by_cases hs : s ⊆ QuadTwoSided.activeSupport (M := 28) T
  · by_cases ht : t ⊆ QuadTwoSided.activeSupport (M := 28) T
    · simp [hs, ht]
    · simp [hs, ht]
  · simp [hs]

lemma blocksHit_union_ne_univ {s t : Finset (Fin 28)}
    (hs : s.card ≤ 3) (ht : t.card ≤ 3) :
    QuadTwoSided.blocksHit (M := 28) s ∪ QuadTwoSided.blocksHit (M := 28) t ≠
      univ := by
  intro h
  have hM : 0 < 28 := by decide
  have hsle := QuadTwoSided.blocksHit_card_le (M := 28) hM s
  have htle := QuadTwoSided.blocksHit_card_le (M := 28) hM t
  have hcard : (QuadTwoSided.blocksHit (M := 28) s ∪
      QuadTwoSided.blocksHit (M := 28) t).card ≤ 6 := by
    have := card_union_le (QuadTwoSided.blocksHit (M := 28) s)
      (QuadTwoSided.blocksHit (M := 28) t)
    omega
  rw [h] at hcard
  simp at hcard

lemma subset_active_union_iff (s t : Finset (Fin 28)) (T : Finset (Fin 7)) :
    (s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
        t ⊆ QuadTwoSided.activeSupport (M := 28) T) ↔
      QuadTwoSided.blocksHit (M := 28) s ∪ QuadTwoSided.blocksHit (M := 28) t ⊆
        T := by
  have hs : s ⊆ univ.biUnion (QuadTwoSided.blockCoords (M := 28)) := by
    rw [← fourBlock_covers_fin28]
    exact subset_univ _
  have ht : t ⊆ univ.biUnion (QuadTwoSided.blockCoords (M := 28)) := by
    rw [← fourBlock_covers_fin28]
    exact subset_univ _
  rw [union_subset_iff, ← QuadTwoSided.subset_active_iff s T hs,
    ← QuadTwoSided.subset_active_iff t T ht]

lemma sum_finset_eq_powerset {n : ℕ} {R : Type} [AddCommMonoid R]
    (f : Finset (Fin n) → R) :
    ∑ T : Finset (Fin n), f T =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, f T := by
  rw [powerset_univ]

lemma alt_sum_fourBlockSq_eq_zero (F : Poly (ZMod 3) (Fin 28) 3) :
    ∑ T : Finset (Fin 7),
        (-1 : ZMod 3) ^ T.card * fourBlockSq F T = 0 := by
  classical
  have hsum :
      ∑ T : Finset (Fin 7),
          (-1 : ZMod 3) ^ T.card * fourBlockSq F T =
        ∑ s ∈ (univ : Finset (Fin 28)).powerset,
          ∑ t ∈ (univ : Finset (Fin 28)).powerset,
            F.coeff s * F.coeff t *
              ∑ T : Finset (Fin 7),
                if s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
                    t ⊆ QuadTwoSided.activeSupport (M := 28) T then
                  (-1 : ZMod 3) ^ T.card else 0 := by
    simp_rw [fourBlockSq_eq_double_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro s _
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro t _
    refine sum_congr rfl ?_
    intro T _
    by_cases h :
        s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
          t ⊆ QuadTwoSided.activeSupport (M := 28) T
    · simp [h]
      ring
    · simp [h]
  rw [hsum]
  apply sum_eq_zero
  intro s _
  apply sum_eq_zero
  intro t _
  by_cases hsdeg : 3 < s.card
  · simp [F.coeff_eq_zero s (Or.inr hsdeg)]
  · by_cases htdeg : 3 < t.card
    · simp [F.coeff_eq_zero t (Or.inr htdeg)]
    · have hsle : s.card ≤ 3 := le_of_not_gt hsdeg
      have htle : t.card ≤ 3 := le_of_not_gt htdeg
      have hne := blocksHit_union_ne_univ hsle htle
      have hmom :
          ∑ T : Finset (Fin 7),
              (if s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
                  t ⊆ QuadTwoSided.activeSupport (M := 28) T then
                (-1 : ZMod 3) ^ T.card else 0) = 0 := by
        have hrew :
            ∑ T : Finset (Fin 7),
                (if s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
                    t ⊆ QuadTwoSided.activeSupport (M := 28) T then
                  (-1 : ZMod 3) ^ T.card else 0) =
              ∑ T ∈ (univ : Finset (Fin 7)).powerset,
                (if QuadTwoSided.blocksHit (M := 28) s ∪
                    QuadTwoSided.blocksHit (M := 28) t ⊆ T then
                  (-1 : ZMod 3) ^ T.card else 0) := by
          rw [sum_finset_eq_powerset]
          refine sum_congr rfl ?_
          intro T _
          by_cases hsub :
              s ⊆ QuadTwoSided.activeSupport (M := 28) T ∧
                t ⊆ QuadTwoSided.activeSupport (M := 28) T
          · have hU := (subset_active_union_iff s t T).mp hsub
            simp [hsub, hU]
          · have hnot :
                ¬ QuadTwoSided.blocksHit (M := 28) s ∪
                    QuadTwoSided.blocksHit (M := 28) t ⊆ T :=
              fun hU => hsub ((subset_active_union_iff s t T).mpr hU)
            simp [hsub, hnot]
        rw [hrew, ← sum_filter]
        exact QuadTwoSided.cover_moment
          (QuadTwoSided.blocksHit (M := 28) s ∪
            QuadTwoSided.blocksHit (M := 28) t) hne
      rw [hmom, mul_zero]

lemma alt_sum_indicator_eq_neg_one :
    ∑ T : Finset (Fin 7),
        (-1 : ZMod 3) ^ T.card * (if T = ∅ then (0 : ZMod 3) else 1) =
      (-1 : ZMod 3) := by
  have hsplit :
      ∑ T : Finset (Fin 7),
          (-1 : ZMod 3) ^ T.card * (if T = ∅ then (0 : ZMod 3) else 1) =
        ∑ T : Finset (Fin 7), (-1 : ZMod 3) ^ T.card -
          ∑ T : Finset (Fin 7),
            (if T = ∅ then (-1 : ZMod 3) ^ T.card else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro T _
    by_cases hT : T = ∅
    · simp [hT]
    · simp [hT]
  have htot :
      ∑ T : Finset (Fin 7), (-1 : ZMod 3) ^ T.card = 0 := by
    have hne : (univ : Finset (Fin 7)).Nonempty := ⟨0, mem_univ _⟩
    have hZ : ∑ m ∈ (univ : Finset (Fin 7)).powerset, ((-1 : ℤ) ^ m.card) = 0 :=
      sum_powerset_neg_one_pow_card_of_nonempty hne
    have hcast := congrArg QuadTwoSided.zmod3Cast hZ
    rw [QuadTwoSided.zmod3Cast_zero, QuadTwoSided.zmod3Cast_sum] at hcast
    simp only [QuadTwoSided.zmod3Cast_neg_pow] at hcast
    rw [sum_finset_eq_powerset]
    exact hcast
  have hdelta :
      ∑ T : Finset (Fin 7),
          (if T = ∅ then (-1 : ZMod 3) ^ T.card else 0) = 1 := by
    rw [sum_finset_eq_powerset]
    rw [sum_ite_eq' (univ : Finset (Fin 7)).powerset ∅
      (fun T => (-1 : ZMod 3) ^ T.card)]
    simp
  rw [hsplit, htot, hdelta]
  decide

/-- **`q = e₁ + e₂ + e₃` is killed at `N = 28`.** For every degree-`3`
ternary polynomial `F`, the pair `(e₁ + e₂ + e₃, F)` fails to be a
weak-OR pair on `28` points. Seven disjoint `4`-blocks make `q` vanish
on the whole `7`-cube; the square of `F` then has alternating sum `0`,
while a weak-OR partner would force the sum to be `-1`. -/
theorem e1e2e3_no_weakORPair_N28
    (F : Poly (ZMod 3) (Fin 28) 3) :
    ¬ WeakORPair (e1e2e3 28) F := by
  intro hpair
  have hzero := alt_sum_fourBlockSq_eq_zero F
  have hone : ∀ T : Finset (Fin 7),
      fourBlockSq F T = if T = ∅ then 0 else 1 := by
    intro T
    by_cases hT : T = ∅
    · subst hT
      simp [fourBlockSq, QuadTwoSided.activeSupport, eval_empty]
    · have hTne : T.Nonempty := ne_empty_iff_nonempty.mp hT
      have hq0 := e1e2e3_vanishes_on_fourBlocks T
      have hUne := activeSupport_nonempty hTne
      have hFne : eval F (QuadTwoSided.activeSupport (M := 28) T) ≠ 0 := by
        intro hF0
        exact hpair _ hUne ⟨hq0, hF0⟩
      have hsq : (eval F (QuadTwoSided.activeSupport (M := 28) T)) ^ 2 = 1 := by
        have h : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
        exact h _ hFne
      simp [fourBlockSq, hT, hsq]
  have hneg : ∑ T : Finset (Fin 7),
      (-1 : ZMod 3) ^ T.card * fourBlockSq F T = (-1 : ZMod 3) := by
    have hrew :
        ∑ T : Finset (Fin 7),
            (-1 : ZMod 3) ^ T.card * fourBlockSq F T =
          ∑ T : Finset (Fin 7),
            (-1 : ZMod 3) ^ T.card * (if T = ∅ then (0 : ZMod 3) else 1) := by
      refine sum_congr rfl ?_
      intro T _
      rw [hone T]
    rw [hrew]
    exact alt_sum_indicator_eq_neg_one
  rw [hzero] at hneg
  exact absurd hneg (by decide)

theorem symQ28_no_weakORPair
    (F : Poly (ZMod 3) (Fin 28) 3) :
    ¬ WeakORPair symQ28 F :=
  e1e2e3_no_weakORPair_N28 F

end Mod6Statements
