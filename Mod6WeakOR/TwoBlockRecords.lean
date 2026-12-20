import Mod6WeakOR.Basic

/-!
# Two-block mod-6 weak-OR records at degrees 6, 7 and 8

The Barrington–Beigel–Rudich symmetric construction realises a degree-`d`
mod-6 weak-OR on `N_sym(d)` points, with
`N_sym(6) = 62`, `N_sym(7) = 71` and `N_sym(8) = 80`.
The same numbers are the product barrier `P₂(d) · P₃(d) - 1` at `d = 7`.

This file exhibits explicit non-symmetric pairs on two swap blocks that
strictly beat those counts:

* degree `6` on `N = 66` points, blocks `(4, 62)`;
* degree `7` on `N = 77` points, blocks `(6, 71)`;
* degree `8` on `N = 84` points, blocks `(4, 80)`.

Each polynomial is a linear combination of two-block elementary
polynomials `blockElem a b i j`. Evaluation on a Boolean input depends
only on the two block weights, so validity reduces to a finite check
over count-vectors. Binomial coefficients are evaluated by Lucas
recursion so the check is a pure kernel `decide`.
-/

open Finset

namespace Mod6Statements
namespace TwoBlock

/-! ## Two blocks on `Fin (a + b)` -/

/-- First block: indices `< a`. -/
def blockA (a b : ℕ) : Finset (Fin (a + b)) :=
  univ.filter fun k => k.val < a

/-- Second block: indices `≥ a`. -/
def blockB (a b : ℕ) : Finset (Fin (a + b)) :=
  univ.filter fun k => a ≤ k.val

/-- Intersection of `s` with the first block. -/
def partA (a b : ℕ) (s : Finset (Fin (a + b))) : Finset (Fin (a + b)) :=
  s ∩ blockA a b

/-- Intersection of `s` with the second block. -/
def partB (a b : ℕ) (s : Finset (Fin (a + b))) : Finset (Fin (a + b)) :=
  s ∩ blockB a b

lemma mem_blockA {a b : ℕ} {k : Fin (a + b)} : k ∈ blockA a b ↔ k.val < a := by
  simp [blockA]

lemma mem_blockB {a b : ℕ} {k : Fin (a + b)} : k ∈ blockB a b ↔ a ≤ k.val := by
  simp [blockB]

lemma blockA_disjoint_blockB (a b : ℕ) : Disjoint (blockA a b) (blockB a b) := by
  rw [disjoint_left]
  intro k hkA hkB
  have hA := mem_blockA.mp hkA
  have hB := mem_blockB.mp hkB
  omega

lemma blockA_union_blockB (a b : ℕ) : blockA a b ∪ blockB a b = univ := by
  ext k
  simp only [mem_union, mem_blockA, mem_blockB, mem_univ, iff_true]
  omega

lemma blockA_card (a b : ℕ) : (blockA a b).card = a := by
  classical
  let e : Fin a ↪ Fin (a + b) :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩, fun i j h => by
      apply Fin.ext
      exact congrArg (Fin.val : Fin (a + b) → ℕ) h⟩
  have himage : blockA a b = (univ : Finset (Fin a)).map e := by
    ext x
    constructor
    · intro hx
      have hx' : x.val < a := mem_blockA.mp hx
      refine mem_map.mpr ⟨⟨x.val, hx'⟩, mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact mem_blockA.mpr i.isLt
  rw [himage, card_map, card_univ, Fintype.card_fin]

lemma blockB_card (a b : ℕ) : (blockB a b).card = b := by
  have hcard := card_union_of_disjoint (blockA_disjoint_blockB a b)
  rw [blockA_union_blockB, card_univ, Fintype.card_fin, blockA_card] at hcard
  omega

lemma partA_subset_blockA {a b : ℕ} (s : Finset (Fin (a + b))) :
    partA a b s ⊆ blockA a b :=
  inter_subset_right

lemma partB_subset_blockB {a b : ℕ} (s : Finset (Fin (a + b))) :
    partB a b s ⊆ blockB a b :=
  inter_subset_right

lemma parts_disjoint {a b : ℕ} (s : Finset (Fin (a + b))) :
    Disjoint (partA a b s) (partB a b s) :=
  Disjoint.mono (partA_subset_blockA s) (partB_subset_blockB s)
    (blockA_disjoint_blockB a b)

lemma parts_union {a b : ℕ} (s : Finset (Fin (a + b))) :
    partA a b s ∪ partB a b s = s := by
  ext k
  simp only [partA, partB, mem_union, mem_inter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hk
    by_cases h : k.val < a
    · exact Or.inl ⟨hk, mem_blockA.mpr h⟩
    · exact Or.inr ⟨hk, mem_blockB.mpr (Nat.le_of_not_gt h)⟩

lemma parts_card {a b : ℕ} (s : Finset (Fin (a + b))) :
    s.card = (partA a b s).card + (partB a b s).card := by
  have hcard := card_union_of_disjoint (parts_disjoint s)
  rw [parts_union] at hcard
  exact hcard

lemma partA_union {a b : ℕ} {X Y : Finset (Fin (a + b))}
    (hX : X ⊆ blockA a b) (hY : Y ⊆ blockB a b) :
    partA a b (X ∪ Y) = X := by
  ext k
  simp only [partA, mem_inter, mem_union]
  constructor
  · rintro ⟨hk | hk, hkA⟩
    · exact hk
    · exact False.elim <|
        (disjoint_left.mp (blockA_disjoint_blockB a b) hkA (hY hk))
  · intro hk
    exact ⟨Or.inl hk, hX hk⟩

lemma partB_union {a b : ℕ} {X Y : Finset (Fin (a + b))}
    (hX : X ⊆ blockA a b) (hY : Y ⊆ blockB a b) :
    partB a b (X ∪ Y) = Y := by
  ext k
  simp only [partB, mem_inter, mem_union]
  constructor
  · rintro ⟨hk | hk, hkB⟩
    · exact False.elim <|
        (disjoint_left.mp (blockA_disjoint_blockB a b) (hX hk) hkB)
    · exact hk
  · intro hk
    exact ⟨Or.inr hk, hY hk⟩

lemma partA_card_le {a b : ℕ} (s : Finset (Fin (a + b))) :
    (partA a b s).card ≤ a := by
  have := card_le_card (partA_subset_blockA (a := a) (b := b) s)
  rwa [blockA_card] at this

lemma partB_card_le {a b : ℕ} (s : Finset (Fin (a + b))) :
    (partB a b s).card ≤ b := by
  have := card_le_card (partB_subset_blockB (a := a) (b := b) s)
  rwa [blockB_card] at this

lemma nonempty_iff_parts {a b : ℕ} {V : Finset (Fin (a + b))} :
    V.Nonempty ↔ (partA a b V).card ≠ 0 ∨ (partB a b V).card ≠ 0 := by
  constructor
  · intro hV
    by_contra h
    have h' : (partA a b V).card = 0 ∧ (partB a b V).card = 0 := by
      simpa [not_or] using h
    have hA : partA a b V = ∅ := card_eq_zero.mp h'.1
    have hB : partB a b V = ∅ := card_eq_zero.mp h'.2
    have : V = ∅ := by
      rw [← parts_union (a := a) (b := b) V, hA, hB, union_empty]
    exact hV.ne_empty this
  · intro h
    have hcard : 0 < V.card := by
      have := parts_card (a := a) (b := b) V
      omega
    exact card_pos.mp hcard

/-! ## Two-block elementary polynomials -/

/-- The two-block elementary polynomial `∑ ∏_{k ∈ S} X_k` over subsets with
`|S ∩ A| = i` and `|S ∩ B| = j`. The degree bound is `i + j`. -/
def blockElem (R : Type) [Zero R] [One R] (a b i j : ℕ) (hpos : 1 ≤ i + j) :
    Poly R (Fin (a + b)) (i + j) where
  coeff s :=
    if (partA a b s).card = i ∧ (partB a b s).card = j then (1 : R) else 0
  coeff_eq_zero := by
    intro s hs
    have hcard := parts_card (a := a) (b := b) s
    rcases hs with h0 | hgt
    · have : ¬ ((partA a b s).card = i ∧ (partB a b s).card = j) := by
        intro h
        have : i + j = 0 := by omega
        omega
      simp [this]
    · have : ¬ ((partA a b s).card = i ∧ (partB a b s).card = j) := by
        intro h
        omega
      simp [this]

lemma blockElem_coeff {R : Type} [Zero R] [One R] {a b i j : ℕ}
    (hpos : 1 ≤ i + j) (s : Finset (Fin (a + b))) :
    (blockElem R a b i j hpos).coeff s =
      if (partA a b s).card = i ∧ (partB a b s).card = j then (1 : R) else 0 :=
  rfl

/-- Degree bound: every monomial of `blockElem a b i j` has size `i + j`. -/
lemma blockElem_coeff_eq_zero_of_card_ne {R : Type} [Zero R] [One R]
    {a b i j : ℕ} (hpos : 1 ≤ i + j) {s : Finset (Fin (a + b))}
    (hs : s.card ≠ i + j) :
    (blockElem R a b i j hpos).coeff s = 0 := by
  have hcard := parts_card (a := a) (b := b) s
  have : ¬ ((partA a b s).card = i ∧ (partB a b s).card = j) := by
    intro h
    apply hs
    omega
  simp [blockElem, this]

lemma blockElem_totalDegree_le {R : Type} [Zero R] [One R]
    {a b i j : ℕ} (hpos : 1 ≤ i + j) {s : Finset (Fin (a + b))}
    (hs : i + j < s.card) :
    (blockElem R a b i j hpos).coeff s = 0 :=
  blockElem_coeff_eq_zero_of_card_ne hpos (Nat.ne_of_gt hs)

/-- Zero at the origin: a positive-degree two-block elementary polynomial
vanishes on the empty set. -/
lemma eval_blockElem_empty {R : Type} [CommRing R] {a b i j : ℕ}
    (hpos : 1 ≤ i + j) :
    eval (blockElem R a b i j hpos) (∅ : Finset (Fin (a + b))) = 0 := by
  unfold eval
  rw [powerset_empty, sum_singleton]
  exact (blockElem R a b i j hpos).coeff_eq_zero ∅ (Or.inl card_empty)

/-! ## Count-vector evaluation -/

lemma sum_powerset_card {R : Type} [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (g : ℕ → R) :
    ∑ X ∈ S.powerset, g X.card =
      ∑ k ∈ range (S.card + 1), S.card.choose k • g k := by
  classical
  have hmaps : ∀ X ∈ S.powerset, X.card ∈ range (S.card + 1) := by
    intro X hX
    rw [mem_range]
    exact Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hX))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl ?_
  intro k _hk
  have hfiber : S.powerset.filter (fun X => X.card = k) = powersetCard k S := by
    ext X
    simp [mem_powersetCard, mem_filter, mem_powerset, and_comm]
  have hconst : ∀ X ∈ powersetCard k S, g X.card = g k := by
    intro X hX
    rw [(mem_powersetCard.mp hX).2]
  rw [hfiber, sum_congr rfl hconst, sum_const, card_powersetCard]

lemma sum_indicator_card {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (i : ℕ) :
    ∑ X ∈ S.powerset, (if X.card = i then (1 : R) else 0) =
      (S.card.choose i : R) := by
  rw [sum_powerset_card S (fun k => if k = i then (1 : R) else 0)]
  by_cases hi : i ≤ S.card
  · have hi' : i ∈ range (S.card + 1) := mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [sum_eq_single i]
    · simp [nsmul_eq_mul]
    · intro k _hk hki
      simp [hki]
    · intro hnot
      exact False.elim (hnot hi')
  · have hchoose : S.card.choose i = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)
    rw [hchoose, Nat.cast_zero]
    refine sum_eq_zero ?_
    intro k hk
    have hk' : k ≤ S.card := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : k ≠ i := by
      intro hki
      exact hi (hki ▸ hk')
    simp [this]

lemma sum_powerset_two_blocks {R : Type} [AddCommMonoid R] {a b : ℕ}
    (V : Finset (Fin (a + b))) (f : Finset (Fin (a + b)) → R) :
    ∑ s ∈ V.powerset, f s =
      ∑ X ∈ (partA a b V).powerset,
        ∑ Y ∈ (partB a b V).powerset, f (X ∪ Y) := by
  classical
  refine Eq.symm ?_
  refine (sum_product (s := (partA a b V).powerset)
      (t := (partB a b V).powerset)
      (f := fun p : Finset (Fin (a + b)) × Finset (Fin (a + b)) =>
        f (p.1 ∪ p.2))).symm.trans ?_
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hX, hY⟩ := mem_product.mp hp
    refine mem_powerset.mpr ?_
    exact union_subset
      (Subset.trans (mem_powerset.mp hX) inter_subset_left)
      (Subset.trans (mem_powerset.mp hY) inter_subset_left)
  · intro p hp q hq hunion
    obtain ⟨hXp, hYp⟩ := mem_product.mp hp
    obtain ⟨hXq, hYq⟩ := mem_product.mp hq
    have hXpA : p.1 ⊆ blockA a b :=
      Subset.trans (mem_powerset.mp hXp) inter_subset_right
    have hYpB : p.2 ⊆ blockB a b :=
      Subset.trans (mem_powerset.mp hYp) inter_subset_right
    have hXqA : q.1 ⊆ blockA a b :=
      Subset.trans (mem_powerset.mp hXq) inter_subset_right
    have hYqB : q.2 ⊆ blockB a b :=
      Subset.trans (mem_powerset.mp hYq) inter_subset_right
    have hX : p.1 = q.1 := by
      rw [← partA_union hXpA hYpB, ← partA_union hXqA hYqB, hunion]
    have hY : p.2 = q.2 := by
      rw [← partB_union hXpA hYpB, ← partB_union hXqA hYqB, hunion]
    exact Prod.ext hX hY
  · intro s hs
    refine ⟨(partA a b s, partB a b s), ?_, parts_union s⟩
    have hsV : s ⊆ V := mem_powerset.mp hs
    refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩
    · exact inter_subset_inter hsV (Subset.refl _)
    · exact inter_subset_inter hsV (Subset.refl _)
  · intro p hp
    obtain ⟨hX, hY⟩ := mem_product.mp hp
    have hXA : p.1 ⊆ blockA a b :=
      Subset.trans (mem_powerset.mp hX) inter_subset_right
    have hYB : p.2 ⊆ blockB a b :=
      Subset.trans (mem_powerset.mp hY) inter_subset_right
    rfl

/-- Count-vector evaluation: on a set of block weights `(wA, wB)`,
`blockElem a b i j` evaluates to `C(wA, i) * C(wB, j)`. -/
lemma eval_blockElem {R : Type} [CommRing R] {a b i j : ℕ}
    (hpos : 1 ≤ i + j) (V : Finset (Fin (a + b))) :
    eval (blockElem R a b i j hpos) V =
      ((partA a b V).card.choose i * (partB a b V).card.choose j : R) := by
  unfold eval
  simp only [blockElem]
  rw [sum_powerset_two_blocks (a := a) (b := b) V]
  have hsplit :
      ∑ X ∈ (partA a b V).powerset,
          ∑ Y ∈ (partB a b V).powerset,
            (if (partA a b (X ∪ Y)).card = i ∧ (partB a b (X ∪ Y)).card = j
              then (1 : R) else 0) =
        ∑ X ∈ (partA a b V).powerset,
          ∑ Y ∈ (partB a b V).powerset,
            (if X.card = i ∧ Y.card = j then (1 : R) else 0) := by
    refine sum_congr rfl ?_
    intro X hX
    refine sum_congr rfl ?_
    intro Y hY
    have hXA : X ⊆ blockA a b :=
      Subset.trans (mem_powerset.mp hX) inter_subset_right
    have hYB : Y ⊆ blockB a b :=
      Subset.trans (mem_powerset.mp hY) inter_subset_right
    rw [partA_union hXA hYB, partB_union hXA hYB]
  rw [hsplit]
  have hfactor :
      ∑ X ∈ (partA a b V).powerset,
          ∑ Y ∈ (partB a b V).powerset,
            (if X.card = i ∧ Y.card = j then (1 : R) else 0) =
        (∑ X ∈ (partA a b V).powerset, if X.card = i then (1 : R) else 0) *
          (∑ Y ∈ (partB a b V).powerset, if Y.card = j then (1 : R) else 0) := by
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro X _hX
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro Y _hY
    by_cases hXi : X.card = i <;> by_cases hYj : Y.card = j <;> simp [hXi, hYj]
  rw [hfactor, sum_indicator_card, sum_indicator_card]

/-! ## Fast binomial coefficients modulo 2 and 3 -/

lemma choose_mod_two (n k : ℕ) :
    (n.choose k : ZMod 2) =
      ((n % 2).choose (k % 2) * (n / 2).choose (k / 2) : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)

lemma choose_mod_three (n k : ℕ) :
    (n.choose k : ZMod 3) =
      ((n % 3).choose (k % 3) * (n / 3).choose (k / 3) : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)

lemma natCast_mod2 (a : ℕ) : ((a % 2 : ℕ) : ZMod 2) = (a : ZMod 2) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq a 2

lemma natCast_mod3 (a : ℕ) : ((a % 3 : ℕ) : ZMod 3) = (a : ZMod 3) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq a 3

def chooseDigit2 (n k : ℕ) : ℕ :=
  if k = 0 then 1
  else if n = 1 ∧ k = 1 then 1
  else 0

lemma chooseDigit2_eq {n k : ℕ} (hn : n < 2) (hk : k < 2) :
    chooseDigit2 n k = n.choose k := by
  interval_cases n <;> interval_cases k <;> decide

/-- Structural recursion on a fuel argument, so the kernel can evaluate it. -/
def chooseMod2Fuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, k =>
      if k > n then 0
      else if n = 0 then 1
      else (chooseDigit2 (n % 2) (k % 2) * chooseMod2Fuel fuel (n / 2) (k / 2)) % 2

def chooseMod2 (n k : ℕ) : ℕ := chooseMod2Fuel (n + 1) n k

lemma chooseMod2Fuel_eq (fuel n k : ℕ) (h : n < fuel) :
    chooseMod2Fuel fuel n k = n.choose k % 2 := by
  induction fuel generalizing n k with
  | zero => omega
  | succ fuel ih =>
    rw [chooseMod2Fuel]
    by_cases hk : k > n
    · simp [hk, Nat.choose_eq_zero_of_lt hk]
    · simp only [hk, ite_false]
      by_cases hn : n = 0
      · subst hn
        have hk0 : k = 0 := by omega
        simp [hk0, Nat.choose_self]
      · simp only [hn, ite_false]
        have hn2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
        have hk2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
        have hdiv : n / 2 < fuel := by
          have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide : 1 < 2)
          omega
        rw [chooseDigit2_eq hn2 hk2, ih (n / 2) (k / 2) hdiv]
        set a := (n % 2).choose (k % 2)
        set b := (n / 2).choose (k / 2)
        have hZ : ((a * (b % 2) : ℕ) : ZMod 2) = ((n.choose k : ℕ) : ZMod 2) := by
          rw [Nat.cast_mul, natCast_mod2]
          exact (choose_mod_two n k).symm
        rw [ZMod.natCast_eq_natCast_iff] at hZ
        exact hZ

lemma chooseMod2_eq (n k : ℕ) : chooseMod2 n k = n.choose k % 2 := by
  unfold chooseMod2
  exact chooseMod2Fuel_eq (n + 1) n k (by omega)

lemma chooseMod2_cast (n k : ℕ) :
    (chooseMod2 n k : ZMod 2) = (n.choose k : ZMod 2) := by
  rw [chooseMod2_eq, natCast_mod2]

def chooseDigit3 (n k : ℕ) : ℕ :=
  if k = 0 then 1
  else if n = 2 ∧ k = 1 then 2
  else if n = k then 1
  else 0

lemma chooseDigit3_eq {n k : ℕ} (hn : n < 3) (hk : k < 3) :
    chooseDigit3 n k = n.choose k := by
  interval_cases n <;> interval_cases k <;> decide

def chooseMod3Fuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, k =>
      if k > n then 0
      else if n = 0 then 1
      else (chooseDigit3 (n % 3) (k % 3) * chooseMod3Fuel fuel (n / 3) (k / 3)) % 3

def chooseMod3 (n k : ℕ) : ℕ := chooseMod3Fuel (n + 1) n k

lemma chooseMod3Fuel_eq (fuel n k : ℕ) (h : n < fuel) :
    chooseMod3Fuel fuel n k = n.choose k % 3 := by
  induction fuel generalizing n k with
  | zero => omega
  | succ fuel ih =>
    rw [chooseMod3Fuel]
    by_cases hk : k > n
    · simp [hk, Nat.choose_eq_zero_of_lt hk]
    · simp only [hk, ite_false]
      by_cases hn : n = 0
      · subst hn
        have hk0 : k = 0 := by omega
        simp [hk0, Nat.choose_self]
      · simp only [hn, ite_false]
        have hn3 : n % 3 < 3 := Nat.mod_lt _ (by decide)
        have hk3 : k % 3 < 3 := Nat.mod_lt _ (by decide)
        have hdiv : n / 3 < fuel := by
          have hlt : n / 3 < n := Nat.div_lt_self (by omega) (by decide : 1 < 3)
          omega
        rw [chooseDigit3_eq hn3 hk3, ih (n / 3) (k / 3) hdiv]
        set a := (n % 3).choose (k % 3)
        set b := (n / 3).choose (k / 3)
        have hZ : ((a * (b % 3) : ℕ) : ZMod 3) = ((n.choose k : ℕ) : ZMod 3) := by
          rw [Nat.cast_mul, natCast_mod3]
          exact (choose_mod_three n k).symm
        rw [ZMod.natCast_eq_natCast_iff] at hZ
        exact hZ

lemma chooseMod3_eq (n k : ℕ) : chooseMod3 n k = n.choose k % 3 := by
  unfold chooseMod3
  exact chooseMod3Fuel_eq (n + 1) n k (by omega)

lemma chooseMod3_cast (n k : ℕ) :
    (chooseMod3 n k : ZMod 3) = (n.choose k : ZMod 3) := by
  rw [chooseMod3_eq, natCast_mod3]

/-! ## Coefficient tables and two-block polynomials -/

/-- Lookup of the coefficient of type `(i, j)` in parallel lists. -/
def lookupCoeff : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ
  | t :: ts, c :: cs, i, j =>
      if t.1 = i ∧ t.2 = j then c else lookupCoeff ts cs i j
  | _, _, _, _ => 0

def typesDistinct : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: t => t.all (fun q => decide (p ≠ q)) && typesDistinct t

def typesOk (a b d : ℕ) (types : List (ℕ × ℕ)) : Bool :=
  typesDistinct types &&
    types.all fun t =>
      decide (1 ≤ t.1 + t.2) && decide (t.1 + t.2 ≤ d) &&
        decide (t.1 ≤ a) && decide (t.2 ≤ b)

lemma typesDistinct_of_cons {p : ℕ × ℕ} {t : List (ℕ × ℕ)}
    (h : typesDistinct (p :: t) = true) :
    (∀ q ∈ t, p ≠ q) ∧ typesDistinct t = true := by
  simp only [typesDistinct, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

lemma lookupCoeff_eq_zero_of_forall_ne :
    ∀ (types : List (ℕ × ℕ)) (coeffs : List ℕ) (i j : ℕ),
      (∀ t ∈ types, ¬ (t.1 = i ∧ t.2 = j)) →
        lookupCoeff types coeffs i j = 0
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | t :: ts, c :: cs, i, j, h => by
    have ht : ¬ (t.1 = i ∧ t.2 = j) := h t (List.mem_cons_self)
    simp only [lookupCoeff, ht, ite_false]
    exact lookupCoeff_eq_zero_of_forall_ne ts cs i j fun q hq =>
      h q (List.mem_cons_of_mem t hq)

lemma mem_types_of_typesOk {a b d : ℕ} {types : List (ℕ × ℕ)}
    (h : typesOk a b d types = true) {t : ℕ × ℕ} (ht : t ∈ types) :
    1 ≤ t.1 + t.2 ∧ t.1 + t.2 ≤ d ∧ t.1 ≤ a ∧ t.2 ≤ b := by
  simp only [typesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 t ht
  omega

lemma lookup_zero_zero_of_typesOk {a b d : ℕ} {types : List (ℕ × ℕ)}
    {coeffs : List ℕ} (h : typesOk a b d types = true) :
    lookupCoeff types coeffs 0 0 = 0 := by
  apply lookupCoeff_eq_zero_of_forall_ne
  intro t ht h00
  have := mem_types_of_typesOk h ht
  omega

lemma lookup_eq_zero_of_degree {a b d : ℕ} {types : List (ℕ × ℕ)}
    {coeffs : List ℕ} (h : typesOk a b d types = true) {i j : ℕ}
    (hij : d < i + j) :
    lookupCoeff types coeffs i j = 0 := by
  apply lookupCoeff_eq_zero_of_forall_ne
  intro t ht hEq
  have := mem_types_of_typesOk h ht
  omega

lemma lookupCoeff_cons_eq {t : ℕ × ℕ} {ts : List (ℕ × ℕ)} {c : ℕ} {cs : List ℕ}
    {i j : ℕ} (h : t.1 = i ∧ t.2 = j) :
    lookupCoeff (t :: ts) (c :: cs) i j = c := by
  simp [lookupCoeff, h]

lemma lookupCoeff_cons_ne {t : ℕ × ℕ} {ts : List (ℕ × ℕ)} {c : ℕ} {cs : List ℕ}
    {i j : ℕ} (h : ¬ (t.1 = i ∧ t.2 = j)) :
    lookupCoeff (t :: ts) (c :: cs) i j = lookupCoeff ts cs i j := by
  simp [lookupCoeff, h]

/-- Two-block polynomial whose monomial coefficients depend only on the
block type `( |S ∩ A|, |S ∩ B| )`. -/
def twoBlockPoly (R : Type) [CommRing R] (a b d : ℕ)
    (types : List (ℕ × ℕ)) (coeffs : List ℕ)
    (hzero : lookupCoeff types coeffs 0 0 = 0)
    (hdeg : ∀ i j, d < i + j → lookupCoeff types coeffs i j = 0) :
    Poly R (Fin (a + b)) d where
  coeff s := (lookupCoeff types coeffs (partA a b s).card (partB a b s).card : R)
  coeff_eq_zero := by
    intro s hs
    have hcard := parts_card (a := a) (b := b) s
    rcases hs with h0 | hgt
    · have hA : (partA a b s).card = 0 := by omega
      have hB : (partB a b s).card = 0 := by omega
      simp [hA, hB, hzero]
    · have : d < (partA a b s).card + (partB a b s).card := by omega
      simp [hdeg _ _ this]

lemma twoBlockPoly_coeff {R : Type} [CommRing R] {a b d : ℕ}
    {types : List (ℕ × ℕ)} {coeffs : List ℕ}
    {hzero : lookupCoeff types coeffs 0 0 = 0}
    {hdeg : ∀ i j, d < i + j → lookupCoeff types coeffs i j = 0}
    (s : Finset (Fin (a + b))) :
    (twoBlockPoly R a b d types coeffs hzero hdeg).coeff s =
      (lookupCoeff types coeffs (partA a b s).card (partB a b s).card : R) :=
  rfl

/-- Degree bound for a combination of two-block elementary polynomials of
types with `i + j ≤ d`. -/
lemma twoBlockPoly_degree {R : Type} [CommRing R] {a b d : ℕ}
    {types : List (ℕ × ℕ)} {coeffs : List ℕ}
    {hzero : lookupCoeff types coeffs 0 0 = 0}
    {hdeg : ∀ i j, d < i + j → lookupCoeff types coeffs i j = 0}
    {s : Finset (Fin (a + b))} (hs : d < s.card) :
    (twoBlockPoly R a b d types coeffs hzero hdeg).coeff s = 0 :=
  (twoBlockPoly R a b d types coeffs hzero hdeg).coeff_eq_zero s (Or.inr hs)

lemma eval_twoBlockPoly_empty {R : Type} [CommRing R] {a b d : ℕ}
    {types : List (ℕ × ℕ)} {coeffs : List ℕ}
    {hzero : lookupCoeff types coeffs 0 0 = 0}
    {hdeg : ∀ i j, d < i + j → lookupCoeff types coeffs i j = 0} :
    eval (twoBlockPoly R a b d types coeffs hzero hdeg)
      (∅ : Finset (Fin (a + b))) = 0 := by
  unfold eval
  rw [powerset_empty, sum_singleton]
  exact (twoBlockPoly R a b d types coeffs hzero hdeg).coeff_eq_zero ∅
    (Or.inl card_empty)

/-! ## Evaluation as a binomial list sum -/

def zipData (types : List (ℕ × ℕ)) (coeffs : List ℕ) : List ((ℕ × ℕ) × ℕ) :=
  types.zip coeffs

lemma mem_left_of_mem_zip {α β : Type} :
    ∀ {l₁ : List α} {l₂ : List β} {p : α × β}, p ∈ l₁.zip l₂ → p.1 ∈ l₁
  | [], _, _, hp => by simp at hp
  | _ :: _, [], _, hp => by simp at hp
  | a :: as, b :: bs, p, hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_left_of_mem_zip hp)

lemma list_sum_eq_zero_of_forall {α : Type} [AddMonoid α] :
    ∀ {l : List α}, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x = 0 := h x List.mem_cons_self
    have hxs : xs.sum = 0 :=
      list_sum_eq_zero_of_forall fun y hy => h y (List.mem_cons_of_mem x hy)
    simp [hx, hxs]

lemma lookupCoeff_eq_zip_sum :
    ∀ (types : List (ℕ × ℕ)) (coeffs : List ℕ) (i j : ℕ),
      types.length = coeffs.length →
      typesDistinct types = true →
        lookupCoeff types coeffs i j =
          ((zipData types coeffs).map fun p =>
            if p.1.1 = i ∧ p.1.2 = j then p.2 else 0).sum
  | [], [], _, _, _, _ => by simp [lookupCoeff, zipData]
  | [], _c :: _cs, _, _, hlen, _ => by simp at hlen
  | _t :: _ts, [], _, _, hlen, _ => by simp at hlen
  | t :: ts, c :: cs, i, j, hlen, hdist => by
    have hlen' : ts.length = cs.length := by
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨hnot, hdist'⟩ := typesDistinct_of_cons hdist
    simp only [zipData, List.zip_cons_cons, List.map_cons, List.sum_cons]
    by_cases ht : t.1 = i ∧ t.2 = j
    · rw [lookupCoeff_cons_eq ht]
      have htail :
          ((ts.zip cs).map fun p =>
            if p.1.1 = i ∧ p.1.2 = j then p.2 else 0).sum = 0 := by
        apply list_sum_eq_zero_of_forall
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have hp' : p.1 ∈ ts := mem_left_of_mem_zip hp
        have hne : t ≠ p.1 := hnot p.1 hp'
        have : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
          intro hpij
          apply hne
          exact Prod.ext (ht.1.trans hpij.1.symm) (ht.2.trans hpij.2.symm)
        simp [this]
      simp [ht, htail]
    · rw [lookupCoeff_cons_ne ht]
      simp [ht]
      exact lookupCoeff_eq_zip_sum ts cs i j hlen' hdist'

lemma sum_lookup_eq_binom {R : Type} [CommRing R] {a b : ℕ}
    (V : Finset (Fin (a + b))) (types : List (ℕ × ℕ)) (coeffs : List ℕ)
    (hlen : types.length = coeffs.length)
    (hdist : typesDistinct types = true) :
    ∑ s ∈ V.powerset,
        (lookupCoeff types coeffs (partA a b s).card (partB a b s).card : R) =
      ((zipData types coeffs).map fun p =>
        (p.2 : R) * ((partA a b V).card.choose p.1.1 : R) *
          ((partB a b V).card.choose p.1.2 : R)).sum := by
  classical
  have hre :
      ∑ s ∈ V.powerset,
          (lookupCoeff types coeffs (partA a b s).card (partB a b s).card : R) =
        ∑ X ∈ (partA a b V).powerset,
          ∑ Y ∈ (partB a b V).powerset,
            (lookupCoeff types coeffs X.card Y.card : R) := by
    rw [sum_powerset_two_blocks (a := a) (b := b) V]
    refine sum_congr rfl ?_
    intro X hX
    refine sum_congr rfl ?_
    intro Y hY
    have hXA : X ⊆ blockA a b :=
      Subset.trans (mem_powerset.mp hX) inter_subset_right
    have hYB : Y ⊆ blockB a b :=
      Subset.trans (mem_powerset.mp hY) inter_subset_right
    rw [partA_union hXA hYB, partB_union hXA hYB]
  rw [hre]
  have hlookup : ∀ (X Y : Finset (Fin (a + b))),
      (lookupCoeff types coeffs X.card Y.card : R) =
        ((zipData types coeffs).map fun p =>
          if p.1.1 = X.card ∧ p.1.2 = Y.card then (p.2 : R) else 0).sum := by
    intro X Y
    rw [lookupCoeff_eq_zip_sum types coeffs X.card Y.card hlen hdist]
    induction zipData types coeffs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      split_ifs <;> simp
  simp_rw [hlookup]
  -- Expand the list sum and integrate termwise against the double powerset sum.
  induction zipData types coeffs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit :
        ∑ X ∈ (partA a b V).powerset,
            ∑ Y ∈ (partB a b V).powerset,
              (((if p.1.1 = X.card ∧ p.1.2 = Y.card then (p.2 : R) else 0) +
                ((ps.map fun q =>
                  if q.1.1 = X.card ∧ q.1.2 = Y.card then (q.2 : R) else 0).sum))) =
          ∑ X ∈ (partA a b V).powerset,
              ∑ Y ∈ (partB a b V).powerset,
                (if p.1.1 = X.card ∧ p.1.2 = Y.card then (p.2 : R) else 0) +
            ∑ X ∈ (partA a b V).powerset,
              ∑ Y ∈ (partB a b V).powerset,
                ((ps.map fun q =>
                  if q.1.1 = X.card ∧ q.1.2 = Y.card then (q.2 : R) else 0).sum) := by
      simp_rw [sum_add_distrib]
    rw [hsplit, ih]
    congr 1
    have hterm :
        ∑ X ∈ (partA a b V).powerset,
            ∑ Y ∈ (partB a b V).powerset,
              (if p.1.1 = X.card ∧ p.1.2 = Y.card then (p.2 : R) else 0) =
          (p.2 : R) *
            (∑ X ∈ (partA a b V).powerset,
              if X.card = p.1.1 then (1 : R) else 0) *
            (∑ Y ∈ (partB a b V).powerset,
              if Y.card = p.1.2 then (1 : R) else 0) := by
      have hfactor :
          ∑ X ∈ (partA a b V).powerset,
              ∑ Y ∈ (partB a b V).powerset,
                (if X.card = p.1.1 ∧ Y.card = p.1.2 then (p.2 : R) else 0) =
            (p.2 : R) *
              ((∑ X ∈ (partA a b V).powerset,
                  if X.card = p.1.1 then (1 : R) else 0) *
                (∑ Y ∈ (partB a b V).powerset,
                  if Y.card = p.1.2 then (1 : R) else 0)) := by
        have hite : ∀ (X Y : Finset (Fin (a + b))),
            (if X.card = p.1.1 ∧ Y.card = p.1.2 then (p.2 : R) else 0) =
              (p.2 : R) * (if X.card = p.1.1 then (1 : R) else 0) *
                (if Y.card = p.1.2 then (1 : R) else 0) := by
          intro X Y
          by_cases hXi : X.card = p.1.1 <;> by_cases hYj : Y.card = p.1.2 <;>
            simp [hXi, hYj]
        simp_rw [hite]
        let indA : Finset (Fin (a + b)) → R :=
          fun X => if X.card = p.1.1 then (1 : R) else 0
        let indB : Finset (Fin (a + b)) → R :=
          fun Y => if Y.card = p.1.2 then (1 : R) else 0
        calc
          ∑ X ∈ (partA a b V).powerset,
              ∑ Y ∈ (partB a b V).powerset, ((p.2 : R) * indA X) * indB Y
              = ∑ X ∈ (partA a b V).powerset,
                  ((p.2 : R) * indA X) *
                    ∑ Y ∈ (partB a b V).powerset, indB Y := by
                refine sum_congr rfl ?_
                intro X _hX
                rw [← mul_sum]
          _ = (∑ X ∈ (partA a b V).powerset, (p.2 : R) * indA X) *
                ∑ Y ∈ (partB a b V).powerset, indB Y := by
                rw [← sum_mul]
          _ = ((p.2 : R) * ∑ X ∈ (partA a b V).powerset, indA X) *
                ∑ Y ∈ (partB a b V).powerset, indB Y := by
                rw [← mul_sum]
          _ = (p.2 : R) *
                ((∑ X ∈ (partA a b V).powerset, indA X) *
                  ∑ Y ∈ (partB a b V).powerset, indB Y) := by
                rw [mul_assoc]
      -- The indicator uses `p.1.1 = X.card`; commute the equality.
      have hcomm :
          ∑ X ∈ (partA a b V).powerset,
              ∑ Y ∈ (partB a b V).powerset,
                (if p.1.1 = X.card ∧ p.1.2 = Y.card then (p.2 : R) else 0) =
            ∑ X ∈ (partA a b V).powerset,
              ∑ Y ∈ (partB a b V).powerset,
                (if X.card = p.1.1 ∧ Y.card = p.1.2 then (p.2 : R) else 0) := by
        refine sum_congr rfl ?_
        intro X _hX
        refine sum_congr rfl ?_
        intro Y _hY
        simp [eq_comm]
      rw [hcomm, hfactor, ← mul_assoc]
    rw [hterm, sum_indicator_card, sum_indicator_card]

lemma eval_twoBlockPoly {R : Type} [CommRing R] {a b d : ℕ}
    {types : List (ℕ × ℕ)} {coeffs : List ℕ}
    {hzero : lookupCoeff types coeffs 0 0 = 0}
    {hdeg : ∀ i j, d < i + j → lookupCoeff types coeffs i j = 0}
    (hlen : types.length = coeffs.length)
    (hdist : typesDistinct types = true)
    (V : Finset (Fin (a + b))) :
    eval (twoBlockPoly R a b d types coeffs hzero hdeg) V =
      ((zipData types coeffs).map fun p =>
        (p.2 : R) * ((partA a b V).card.choose p.1.1 : R) *
          ((partB a b V).card.choose p.1.2 : R)).sum := by
  unfold eval
  simp only [twoBlockPoly]
  exact sum_lookup_eq_binom V types coeffs hlen hdist

/-! ## Fast count-vector checkers -/

def binomListEval2 (wA wB : ℕ) (data : List ((ℕ × ℕ) × ℕ)) : ℕ :=
  (data.map fun p => p.2 * chooseMod2 wA p.1.1 * chooseMod2 wB p.1.2).sum % 2

def binomListEval3 (wA wB : ℕ) (data : List ((ℕ × ℕ) × ℕ)) : ℕ :=
  (data.map fun p => p.2 * chooseMod3 wA p.1.1 * chooseMod3 wB p.1.2).sum % 3

lemma list_sum_cast2 (data : List ((ℕ × ℕ) × ℕ)) (wA wB : ℕ) :
    (((data.map fun p =>
        p.2 * chooseMod2 wA p.1.1 * chooseMod2 wB p.1.2).sum : ℕ) : ZMod 2) =
      (data.map fun p =>
        (p.2 : ZMod 2) * (wA.choose p.1.1 : ZMod 2) *
          (wB.choose p.1.2 : ZMod 2)).sum := by
  induction data with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih,
      chooseMod2_cast]

lemma list_sum_cast3 (data : List ((ℕ × ℕ) × ℕ)) (wA wB : ℕ) :
    (((data.map fun p =>
        p.2 * chooseMod3 wA p.1.1 * chooseMod3 wB p.1.2).sum : ℕ) : ZMod 3) =
      (data.map fun p =>
        (p.2 : ZMod 3) * (wA.choose p.1.1 : ZMod 3) *
          (wB.choose p.1.2 : ZMod 3)).sum := by
  induction data with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih,
      chooseMod3_cast]

lemma binomListEval2_cast (wA wB : ℕ) (data : List ((ℕ × ℕ) × ℕ)) :
    (binomListEval2 wA wB data : ZMod 2) =
      (data.map fun p =>
        (p.2 : ZMod 2) * (wA.choose p.1.1 : ZMod 2) *
          (wB.choose p.1.2 : ZMod 2)).sum := by
  unfold binomListEval2
  rw [natCast_mod2, list_sum_cast2]

lemma binomListEval3_cast (wA wB : ℕ) (data : List ((ℕ × ℕ) × ℕ)) :
    (binomListEval3 wA wB data : ZMod 3) =
      (data.map fun p =>
        (p.2 : ZMod 3) * (wA.choose p.1.1 : ZMod 3) *
          (wB.choose p.1.2 : ZMod 3)).sum := by
  unfold binomListEval3
  rw [natCast_mod3, list_sum_cast3]

def countCovered (a b : ℕ) (qData fData : List ((ℕ × ℕ) × ℕ)) : Bool :=
  (List.range (a + 1)).all fun wA =>
    (List.range (b + 1)).all fun wB =>
      decide (wA = 0 ∧ wB = 0) ||
        decide (binomListEval2 wA wB qData ≠ 0) ||
        decide (binomListEval3 wA wB fData ≠ 0)

lemma countCovered_spec {a b : ℕ} {qData fData : List ((ℕ × ℕ) × ℕ)}
    (h : countCovered a b qData fData = true) {wA wB : ℕ}
    (hA : wA ≤ a) (hB : wB ≤ b) (hne : wA ≠ 0 ∨ wB ≠ 0) :
    binomListEval2 wA wB qData ≠ 0 ∨ binomListEval3 wA wB fData ≠ 0 := by
  simp only [countCovered, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have hwA : wA < a + 1 := Nat.lt_succ_of_le hA
  have hwB : wB < b + 1 := Nat.lt_succ_of_le hB
  have := h wA hwA wB hwB
  rcases this with (h0 | hq) | hf
  · rcases hne with hne | hne
    · exact False.elim (hne h0.1)
    · exact False.elim (hne h0.2)
  · exact Or.inl hq
  · exact Or.inr hf

lemma natCast_zmod2_eq_zero {n : ℕ} (h : (n : ZMod 2) = 0) (hlt : n < 2) : n = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n 2).mp h) hlt

lemma natCast_zmod3_eq_zero {n : ℕ} (h : (n : ZMod 3) = 0) (hlt : n < 3) : n = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n 3).mp h) hlt

lemma weakORPair_of_countCovered {a b d : ℕ}
    {qTypes fTypes : List (ℕ × ℕ)} {qCoeffs fCoeffs : List ℕ}
    {qZero : lookupCoeff qTypes qCoeffs 0 0 = 0}
    {qDeg : ∀ i j, d < i + j → lookupCoeff qTypes qCoeffs i j = 0}
    {fZero : lookupCoeff fTypes fCoeffs 0 0 = 0}
    {fDeg : ∀ i j, d < i + j → lookupCoeff fTypes fCoeffs i j = 0}
    (qLen : qTypes.length = qCoeffs.length)
    (fLen : fTypes.length = fCoeffs.length)
    (qDist : typesDistinct qTypes = true)
    (fDist : typesDistinct fTypes = true)
    (hcov : countCovered a b (zipData qTypes qCoeffs) (zipData fTypes fCoeffs) = true) :
    WeakORPair
      (twoBlockPoly (ZMod 2) a b d qTypes qCoeffs qZero qDeg)
      (twoBlockPoly (ZMod 3) a b d fTypes fCoeffs fZero fDeg) := by
  intro V hV hboth
  have hne : (partA a b V).card ≠ 0 ∨ (partB a b V).card ≠ 0 :=
    nonempty_iff_parts.mp hV
  have hcover :=
    countCovered_spec hcov (partA_card_le V) (partB_card_le V) hne
  have hqeval :=
    eval_twoBlockPoly (R := ZMod 2) (a := a) (b := b) (d := d)
      (hzero := qZero) (hdeg := qDeg) qLen qDist V
  have hfeval :=
    eval_twoBlockPoly (R := ZMod 3) (a := a) (b := b) (d := d)
      (hzero := fZero) (hdeg := fDeg) fLen fDist V
  rcases hcover with hq | hf
  · have hq0 : eval (twoBlockPoly (ZMod 2) a b d qTypes qCoeffs qZero qDeg) V = 0 :=
      hboth.1
    rw [hqeval, ← binomListEval2_cast] at hq0
    have hlt : binomListEval2 (partA a b V).card (partB a b V).card
        (zipData qTypes qCoeffs) < 2 := Nat.mod_lt _ (by decide)
    exact hq (natCast_zmod2_eq_zero hq0 hlt)
  · have hf0 : eval (twoBlockPoly (ZMod 3) a b d fTypes fCoeffs fZero fDeg) V = 0 :=
      hboth.2
    rw [hfeval, ← binomListEval3_cast] at hf0
    have hlt : binomListEval3 (partA a b V).card (partB a b V).card
        (zipData fTypes fCoeffs) < 3 := Nat.mod_lt _ (by decide)
    exact hf (natCast_zmod3_eq_zero hf0 hlt)

/-! ## The three records -/

def types6 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
    (3, 0), (3, 1), (3, 2), (3, 3),
    (4, 0), (4, 1), (4, 2)]

def q6 : List ℕ :=
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 0, 1, 0,
    1, 0, 1, 0, 0,
    1, 0, 1, 0,
    1, 1, 1]

def f6 : List ℕ :=
  [1, 0, 1, 0, 2, 2,
    1, 0, 2, 0, 2, 1,
    2, 0, 0, 0, 0,
    2, 2, 0, 2,
    2, 0, 0]

def types7 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5),
    (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
    (4, 0), (4, 1), (4, 2), (4, 3),
    (5, 0), (5, 1), (5, 2),
    (6, 0), (6, 1)]

def q7 : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1,
    0, 1, 1, 1, 1, 0, 1,
    1, 0, 1, 0, 1, 0,
    0, 0, 1, 0, 1,
    1, 0, 0, 0,
    1, 1, 0,
    1, 0]

def f7 : List ℕ :=
  [2, 0, 1, 2, 2, 2, 1,
    1, 2, 2, 0, 0, 1, 0,
    0, 2, 0, 1, 2, 1,
    1, 1, 0, 0, 0,
    2, 2, 0, 0,
    1, 1, 0,
    2, 2]

def types8 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
    (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5),
    (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

def q8 : List ℕ :=
  [0, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1,
    0, 0, 1, 0, 0, 0, 1,
    1, 0, 0, 0, 0, 0,
    1, 0, 0, 1, 1]

def f8 : List ℕ :=
  [2, 1, 1, 1, 2, 2, 0, 2,
    2, 0, 1, 1, 0, 0, 0, 1,
    1, 0, 1, 0, 0, 0, 0,
    2, 0, 0, 2, 0, 2,
    0, 1, 1, 0, 1]

lemma types6_ok : typesOk 4 62 6 types6 = true := by decide
lemma types7_ok : typesOk 6 71 7 types7 = true := by decide
lemma types8_ok : typesOk 4 80 8 types8 = true := by decide

lemma types6_len_q : types6.length = q6.length := by decide
lemma types6_len_f : types6.length = f6.length := by decide
lemma types7_len_q : types7.length = q7.length := by decide
lemma types7_len_f : types7.length = f7.length := by decide
lemma types8_len_q : types8.length = q8.length := by decide
lemma types8_len_f : types8.length = f8.length := by decide

lemma types6_dist : typesDistinct types6 = true := by decide
lemma types7_dist : typesDistinct types7 = true := by decide
lemma types8_dist : typesDistinct types8 = true := by decide

lemma q6_zero : lookupCoeff types6 q6 0 0 = 0 :=
  lookup_zero_zero_of_typesOk types6_ok
lemma f6_zero : lookupCoeff types6 f6 0 0 = 0 :=
  lookup_zero_zero_of_typesOk types6_ok
lemma q7_zero : lookupCoeff types7 q7 0 0 = 0 :=
  lookup_zero_zero_of_typesOk types7_ok
lemma f7_zero : lookupCoeff types7 f7 0 0 = 0 :=
  lookup_zero_zero_of_typesOk types7_ok
lemma q8_zero : lookupCoeff types8 q8 0 0 = 0 :=
  lookup_zero_zero_of_typesOk types8_ok
lemma f8_zero : lookupCoeff types8 f8 0 0 = 0 :=
  lookup_zero_zero_of_typesOk types8_ok

lemma q6_deg : ∀ i j, 6 < i + j → lookupCoeff types6 q6 i j = 0 :=
  fun _ _ h => lookup_eq_zero_of_degree types6_ok h
lemma f6_deg : ∀ i j, 6 < i + j → lookupCoeff types6 f6 i j = 0 :=
  fun _ _ h => lookup_eq_zero_of_degree types6_ok h
lemma q7_deg : ∀ i j, 7 < i + j → lookupCoeff types7 q7 i j = 0 :=
  fun _ _ h => lookup_eq_zero_of_degree types7_ok h
lemma f7_deg : ∀ i j, 7 < i + j → lookupCoeff types7 f7 i j = 0 :=
  fun _ _ h => lookup_eq_zero_of_degree types7_ok h
lemma q8_deg : ∀ i j, 8 < i + j → lookupCoeff types8 q8 i j = 0 :=
  fun _ _ h => lookup_eq_zero_of_degree types8_ok h
lemma f8_deg : ∀ i j, 8 < i + j → lookupCoeff types8 f8 i j = 0 :=
  fun _ _ h => lookup_eq_zero_of_degree types8_ok h

/-- Degree-`6` binary two-block polynomial on `66` points, blocks `(4, 62)`. -/
def twoBlockQ6 : Poly (ZMod 2) (Fin (4 + 62)) 6 :=
  twoBlockPoly (ZMod 2) 4 62 6 types6 q6 q6_zero q6_deg

/-- Degree-`6` ternary two-block polynomial on `66` points, blocks `(4, 62)`. -/
def twoBlockF6 : Poly (ZMod 3) (Fin (4 + 62)) 6 :=
  twoBlockPoly (ZMod 3) 4 62 6 types6 f6 f6_zero f6_deg

/-- Degree-`7` binary two-block polynomial on `77` points, blocks `(6, 71)`. -/
def twoBlockQ7 : Poly (ZMod 2) (Fin (6 + 71)) 7 :=
  twoBlockPoly (ZMod 2) 6 71 7 types7 q7 q7_zero q7_deg

/-- Degree-`7` ternary two-block polynomial on `77` points, blocks `(6, 71)`. -/
def twoBlockF7 : Poly (ZMod 3) (Fin (6 + 71)) 7 :=
  twoBlockPoly (ZMod 3) 6 71 7 types7 f7 f7_zero f7_deg

/-- Degree-`8` binary two-block polynomial on `84` points, blocks `(4, 80)`. -/
def twoBlockQ8 : Poly (ZMod 2) (Fin (4 + 80)) 8 :=
  twoBlockPoly (ZMod 2) 4 80 8 types8 q8 q8_zero q8_deg

/-- Degree-`8` ternary two-block polynomial on `84` points, blocks `(4, 80)`. -/
def twoBlockF8 : Poly (ZMod 3) (Fin (4 + 80)) 8 :=
  twoBlockPoly (ZMod 3) 4 80 8 types8 f8 f8_zero f8_deg

set_option maxHeartbeats 4000000 in
lemma countCovered6 : countCovered 4 62 (zipData types6 q6) (zipData types6 f6) = true := by
  decide

set_option maxHeartbeats 4000000 in
lemma countCovered7 : countCovered 6 71 (zipData types7 q7) (zipData types7 f7) = true := by
  decide

set_option maxHeartbeats 4000000 in
lemma countCovered8 : countCovered 4 80 (zipData types8 q8) (zipData types8 f8) = true := by
  decide

lemma twoBlock6_weakORPair : WeakORPair twoBlockQ6 twoBlockF6 :=
  weakORPair_of_countCovered types6_len_q types6_len_f types6_dist types6_dist
    countCovered6

lemma twoBlock7_weakORPair : WeakORPair twoBlockQ7 twoBlockF7 :=
  weakORPair_of_countCovered types7_len_q types7_len_f types7_dist types7_dist
    countCovered7

lemma twoBlock8_weakORPair : WeakORPair twoBlockQ8 twoBlockF8 :=
  weakORPair_of_countCovered types8_len_q types8_len_f types8_dist types8_dist
    countCovered8

end TwoBlock

/-- A degree-`6` mod-6 weak-OR pair on `66` variables. -/
theorem exists_weakORPair_d6_n66 :
    ∃ (q : Poly (ZMod 2) (Fin 66) 6) (F : Poly (ZMod 3) (Fin 66) 6),
      WeakORPair q F :=
  ⟨TwoBlock.twoBlockQ6, TwoBlock.twoBlockF6, TwoBlock.twoBlock6_weakORPair⟩

/-- A degree-`7` mod-6 weak-OR pair on `77` variables. -/
theorem exists_weakORPair_d7_n77 :
    ∃ (q : Poly (ZMod 2) (Fin 77) 7) (F : Poly (ZMod 3) (Fin 77) 7),
      WeakORPair q F :=
  ⟨TwoBlock.twoBlockQ7, TwoBlock.twoBlockF7, TwoBlock.twoBlock7_weakORPair⟩

/-- A degree-`8` mod-6 weak-OR pair on `84` variables. -/
theorem exists_weakORPair_d8_n84 :
    ∃ (q : Poly (ZMod 2) (Fin 84) 8) (F : Poly (ZMod 3) (Fin 84) 8),
      WeakORPair q F :=
  ⟨TwoBlock.twoBlockQ8, TwoBlock.twoBlockF8, TwoBlock.twoBlock8_weakORPair⟩

end Mod6Statements
