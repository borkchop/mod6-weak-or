import Mod6WeakOR.Sections6to9

open Finset

namespace Mod6Statements

/-! ## Cubic zero-union blocks and the constant `4`

For `q` of degree at most `3` over `ZMod 2`, let `K(q)` be the largest `m`
such that `HasZeroUnionBlocks q (m := m)`. The symmetric cubic
`e₁ + e₂ + e₃` satisfies `K = ⌊N / 4⌋`, so any universal inequality
`N ≤ c₃ K + O(1)` has `c₃ ≥ 4`, and `N ≤ 4K + 3` is tight at
`N ≡ 3 (mod 4)`.

Proved here:

* `e1PlusE2PlusE3_blockCount`: that symmetric cubic has `K = ⌊N / 4⌋`.
* `cubic_has_two_blocks`: every cubic on `N ≥ 8` points has `K ≥ 2`.
* `cubic_blocks_le_eleven`: for `N ≤ 11`, `K ≥ ⌊N / 4⌋`, i.e. `N ≤ 4K + 3`.
-/

lemma zmod2_dichotomy (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma zmod2_add_left_cancel_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma zmod2_one_mul_one (x y : ZMod 2) :
    (1 + x) * (1 + y) = 1 ↔ x = 0 ∧ y = 0 := by
  rcases zmod2_dichotomy x with rfl | rfl <;>
    rcases zmod2_dichotomy y with rfl | rfl <;>
    simp

lemma natCast_mod_two (n : ℕ) : (n : ZMod 2) = (n % 2 : ℕ) := by
  rw [← Nat.mod_add_div n 2, Nat.cast_add, Nat.cast_mul]
  simp [show (2 : ZMod 2) = 0 by decide]

lemma choose_two_mod_four (n : ℕ) :
    (Nat.choose n 2 : ZMod 2) =
      if n % 4 = 0 ∨ n % 4 = 1 then 0 else 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hrec, Nat.cast_add, add_comm, ih]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have := Nat.mod_lt n (by decide : 0 < 4)
      omega
    rcases hmod with h | h | h | h
    · have hn : (n : ZMod 2) = 0 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 0 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 1 := by omega
      simp [h, hnext, hn]
    · have hn : (n : ZMod 2) = 1 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 1 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 2 := by omega
      simp [h, hnext, hn, zmod2_add_left_cancel_self]
    · have hn : (n : ZMod 2) = 0 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 0 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 3 := by omega
      simp [h, hnext, hn]
    · have hn : (n : ZMod 2) = 1 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 1 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 0 := by omega
      simp [h, hnext, hn, zmod2_add_left_cancel_self]

lemma choose_three_rec (n : ℕ) :
    Nat.choose (n + 1) 3 = Nat.choose n 2 + Nat.choose n 3 := by
  rw [Nat.choose_succ_succ, add_comm]

/-- `C(n,1) + C(n,2) + C(n,3)` in `ZMod 2`. This is `0` exactly when `4 ∣ n`. -/
lemma symCubic_mod_four (n : ℕ) :
    ((n + Nat.choose n 2 + Nat.choose n 3 : ℕ) : ZMod 2) =
      if n % 4 = 0 then 0 else 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have h3 := choose_three_rec n
    have hsum : (n + 1) + Nat.choose (n + 1) 2 + Nat.choose (n + 1) 3
        = (n + Nat.choose n 2 + Nat.choose n 3) + (1 + n + Nat.choose n 2) := by
      rw [h2, h3]
      omega
    rw [hsum, Nat.cast_add, ih, Nat.cast_add]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have := Nat.mod_lt n (by decide : 0 < 4)
      omega
    have hlow := choose_two_mod_four n
    rcases hmod with h | h | h | h
    · have hn : (n : ZMod 2) = 0 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 0 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 1 := by omega
      simp [h, hnext, hn, hlow]
    · have hn : (n : ZMod 2) = 1 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 1 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 2 := by omega
      simp [h, hnext, hn, hlow, zmod2_add_left_cancel_self]
    · have hn : (n : ZMod 2) = 0 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 0 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 3 := by omega
      simp [h, hnext, hn, hlow, zmod2_add_left_cancel_self]
    · have hn : (n : ZMod 2) = 1 := by
        rw [natCast_mod_two]
        have h2 : n % 2 = 1 := by omega
        simp [h2]
      have hnext : (n + 1) % 4 = 0 := by omega
      simp [h, hnext, hn, hlow, zmod2_add_left_cancel_self]

lemma powersetCard_eq_filter {ι : Type} [DecidableEq ι] (V : Finset ι) (k : ℕ) :
    V.powersetCard k = V.powerset.filter (fun s => s.card = k) := by
  ext s
  simp [mem_powersetCard, mem_filter, mem_powerset]

lemma disjoint_powersetCard {ι : Type} [DecidableEq ι] (V : Finset ι) {a b : ℕ}
    (h : a ≠ b) : Disjoint (V.powersetCard a) (V.powersetCard b) := by
  rw [disjoint_left]
  intro s ha hb
  simp only [mem_powersetCard] at ha hb
  exact h (ha.2.symm.trans hb.2)

/-- Evaluation of a cubic, split by monomial size. Coefficients of size
`≥ 4` vanish, and the empty coefficient is `0`. -/
lemma eval_cubic_by_card {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 3) (V : Finset ι) :
    eval q V = ∑ s ∈ V.powersetCard 1, q.coeff s
      + ∑ s ∈ V.powersetCard 2, q.coeff s
      + ∑ s ∈ V.powersetCard 3, q.coeff s := by
  classical
  unfold eval
  set P0 := V.powersetCard 0
  set P1 := V.powersetCard 1
  set P2 := V.powersetCard 2
  set P3 := V.powersetCard 3
  set Pbig := V.powerset.filter (fun s => 4 ≤ s.card)
  have hU : V.powerset = P0 ∪ P1 ∪ P2 ∪ P3 ∪ Pbig := by
    ext s
    simp only [P0, P1, P2, P3, Pbig, mem_union, mem_powersetCard, mem_filter,
      mem_powerset]
    constructor
    · intro hs
      rcases lt_or_ge s.card 4 with hlt | hge
      · interval_cases h : s.card
        · exact Or.inl (Or.inl (Or.inl (Or.inl (by simp [P0, mem_powersetCard, hs, h]))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [P1, mem_powersetCard, hs, h]))))
        · exact Or.inl (Or.inl (Or.inr (by simp [P2, mem_powersetCard, hs, h])))
        · exact Or.inl (Or.inr (by simp [P3, mem_powersetCard, hs, h]))
      · exact Or.inr ⟨hs, hge⟩
    · rintro ((((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  have hd01 := disjoint_powersetCard (V := V) (a := 0) (b := 1) (by decide)
  have hd02 : Disjoint (P0 ∪ P1) P2 := by
    rw [disjoint_left]
    intro s hs h2
    simp only [P0, P1, P2, mem_union, mem_powersetCard] at hs h2
    rcases hs with hs | hs <;> omega
  have hd03 : Disjoint (P0 ∪ P1 ∪ P2) P3 := by
    rw [disjoint_left]
    intro s hs h3
    simp only [P0, P1, P2, P3, mem_union, mem_powersetCard] at hs h3
    rcases hs with (hs | hs) | hs <;> omega
  have hdB : Disjoint (P0 ∪ P1 ∪ P2 ∪ P3) Pbig := by
    rw [disjoint_left]
    intro s hs hB
    simp only [P0, P1, P2, P3, Pbig, mem_union, mem_powersetCard, mem_filter,
      mem_powerset] at hs hB
    rcases hs with ((hs | hs) | hs) | hs <;> omega
  have h0 : ∑ s ∈ P0, q.coeff s = 0 := by
    have : P0 = {∅} := by
      ext s
      simp only [P0, mem_powersetCard, mem_singleton]
      constructor
      · rintro ⟨-, hcard⟩
        exact card_eq_zero.mp hcard
      · rintro rfl
        exact ⟨empty_subset _, by simp⟩
    simp [this, q.coeff_eq_zero ∅ (Or.inl rfl)]
  have hbig : ∑ s ∈ Pbig, q.coeff s = 0 := by
    apply sum_eq_zero
    intro s hs
    simp only [Pbig, mem_filter, mem_powerset] at hs
    exact q.coeff_eq_zero s (Or.inr hs.2)
  calc ∑ s ∈ V.powerset, q.coeff s
      = ∑ s ∈ P0 ∪ P1 ∪ P2 ∪ P3 ∪ Pbig, q.coeff s := by rw [hU]
    _ = (∑ s ∈ P0, q.coeff s) + (∑ s ∈ P1, q.coeff s)
        + (∑ s ∈ P2, q.coeff s) + (∑ s ∈ P3, q.coeff s)
        + (∑ s ∈ Pbig, q.coeff s) := by
          rw [sum_union hdB, sum_union hd03, sum_union hd02, sum_union hd01]
    _ = ∑ s ∈ P1, q.coeff s + ∑ s ∈ P2, q.coeff s + ∑ s ∈ P3, q.coeff s := by
          rw [h0, hbig]; abel

/-- Every nonempty monomial of degree at most `3` has coefficient `1`. -/
def IsE1PlusE2PlusE3 {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) : Prop :=
  (∀ i : ι, q.coeff {i} = 1) ∧
  (∀ i j : ι, i ≠ j → q.coeff {i, j} = 1) ∧
  (∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → q.coeff {i, j, k} = 1)

lemma sum_powersetCard_one_allOnes {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsE1PlusE2PlusE3 q) (V : Finset ι) :
    ∑ s ∈ V.powersetCard 1, q.coeff s = (V.card : ZMod 2) := by
  classical
  have hone : ∀ s ∈ V.powersetCard 1, q.coeff s = 1 := by
    intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨i, hi⟩ := card_eq_one.mp hs.2
    simpa [hi] using hq.1 i
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, card_powersetCard,
    Nat.choose_one_right]

lemma sum_powersetCard_two_allOnes {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsE1PlusE2PlusE3 q) (V : Finset ι) :
    ∑ s ∈ V.powersetCard 2, q.coeff s = (Nat.choose V.card 2 : ZMod 2) := by
  classical
  have hone : ∀ s ∈ V.powersetCard 2, q.coeff s = 1 := by
    intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨i, j, hij, hsij⟩ := card_eq_two.mp hs.2
    have := hq.2.1 i j hij
    simpa [hsij, Finset.pair_comm] using this
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]

lemma sum_powersetCard_three_allOnes {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsE1PlusE2PlusE3 q) (V : Finset ι) :
    ∑ s ∈ V.powersetCard 3, q.coeff s = (Nat.choose V.card 3 : ZMod 2) := by
  classical
  have hone : ∀ s ∈ V.powersetCard 3, q.coeff s = 1 := by
    intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨i, j, k, hij, hik, hjk, hsijk⟩ := card_eq_three.mp hs.2
    have := hq.2.2 i j k hij hik hjk
    simpa [hsijk] using this
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]

lemma eval_e1PlusE2PlusE3 {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsE1PlusE2PlusE3 q) (V : Finset ι) :
    eval q V = if V.card % 4 = 0 then 0 else 1 := by
  rw [eval_cubic_by_card, sum_powersetCard_one_allOnes hq,
    sum_powersetCard_two_allOnes hq, sum_powersetCard_three_allOnes hq]
  simpa [add_assoc] using symCubic_mod_four V.card

/-- `q = e₁ + e₂ + e₃` has exactly `⌊N / 4⌋` zero-union blocks: every union of
the disjoint `4`-sets has cardinality divisible by `4`, and every block in any
zero-union family has size at least `4`. -/
theorem e1PlusE2PlusE3_blockCount {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsE1PlusE2PlusE3 q) :
    HasZeroUnionBlocks q (m := Fintype.card ι / 4) ∧
      ∀ m, HasZeroUnionBlocks q (m := m) → m ≤ Fintype.card ι / 4 := by
  classical
  constructor
  · obtain ⟨B, hdisj, hcard⟩ := exists_disjoint_blocks_card (ι := ι) (r := 4)
      (by decide)
    refine ⟨B, ?_, hdisj, ?_⟩
    · intro i
      exact card_pos.mp (by rw [hcard i]; decide)
    · intro Y
      have hunion : (Y.biUnion B).card = 4 * Y.card := by
        rw [card_biUnion]
        · rw [sum_congr rfl (fun i _ => hcard i), sum_const, smul_eq_mul, mul_comm]
        · intro i _ j _ hij
          exact hdisj i j hij
      have hmod : (Y.biUnion B).card % 4 = 0 := by
        rw [hunion]
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_right 4 Y.card)
      rw [eval_e1PlusE2PlusE3 hq, if_pos hmod]
  · intro m hm
    obtain ⟨B, hne, hdisj, hzero⟩ := hm
    have hsize : ∀ i, 4 ≤ (B i).card := by
      intro i
      have heval : eval q (B i) = 0 := by
        simpa using hzero {i}
      rw [eval_e1PlusE2PlusE3 hq] at heval
      have hcard0 : (B i).card % 4 = 0 := by
        by_contra h
        simp [h] at heval
      have hpos : 0 < (B i).card := card_pos.mpr (hne i)
      omega
    have hsum : ∑ i, (B i).card = (univ.biUnion B).card := by
      rw [card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    have hle : ∑ i : Fin m, (B i).card ≤ Fintype.card ι := by
      rw [hsum]
      exact card_le_card (subset_univ _)
    have hge : 4 * m ≤ ∑ i : Fin m, (B i).card := by
      have : ∑ i : Fin m, 4 ≤ ∑ i : Fin m, (B i).card :=
        sum_le_sum (fun i _ => hsize i)
      simpa [sum_const, smul_eq_mul, mul_comm, Fintype.card_fin] using this
    have hmul : 4 * m ≤ Fintype.card ι := le_trans hge hle
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by
      simpa [mul_comm] using hmul)

/-- The symmetric cubic meets `N ≤ 4K + 3` with `K = ⌊N / 4⌋`, and no larger
block count exists. Equality holds in the additive constant whenever
`N % 4 = 3` (for instance `N = 11`). -/
theorem e1PlusE2PlusE3_le_four_mul_K_add_three {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsE1PlusE2PlusE3 q) :
    HasZeroUnionBlocks q (m := Fintype.card ι / 4) ∧
      Fintype.card ι ≤ 4 * (Fintype.card ι / 4) + 3 := by
  refine ⟨(e1PlusE2PlusE3_blockCount hq).1, ?_⟩
  have hmod : Fintype.card ι % 4 < 4 := Nat.mod_lt _ (by decide)
  omega

/-! ### Full quadratic part: every linear and pair coefficient is `1` -/

def IsFullQuadPart {ι : Type} [DecidableEq ι] (q : Poly (ZMod 2) ι 3) : Prop :=
  (∀ i : ι, q.coeff {i} = 1) ∧ (∀ i j : ι, i ≠ j → q.coeff {i, j} = 1)

lemma sum_powersetCard_one_full {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsFullQuadPart q) (V : Finset ι) :
    ∑ s ∈ V.powersetCard 1, q.coeff s = (V.card : ZMod 2) := by
  classical
  have hone : ∀ s ∈ V.powersetCard 1, q.coeff s = 1 := by
    intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨i, hi⟩ := card_eq_one.mp hs.2
    simpa [hi] using hq.1 i
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, card_powersetCard,
    Nat.choose_one_right]

lemma sum_powersetCard_two_full {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsFullQuadPart q) (V : Finset ι) :
    ∑ s ∈ V.powersetCard 2, q.coeff s = (Nat.choose V.card 2 : ZMod 2) := by
  classical
  have hone : ∀ s ∈ V.powersetCard 2, q.coeff s = 1 := by
    intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨i, j, hij, hsij⟩ := card_eq_two.mp hs.2
    simpa [hsij, Finset.pair_comm] using hq.2 i j hij
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]

lemma eval_fullQuad {ι : Type} [DecidableEq ι]
    {q : Poly (ZMod 2) ι 3} (hq : IsFullQuadPart q) (V : Finset ι) :
    eval q V = (V.card : ZMod 2) + (Nat.choose V.card 2 : ZMod 2)
      + ∑ s ∈ V.powersetCard 3, q.coeff s := by
  rw [eval_cubic_by_card, sum_powersetCard_one_full hq, sum_powersetCard_two_full hq]

lemma lowBits_of_mod_four (n : ℕ) (h : n % 4 = 0 ∨ n % 4 = 3) :
    (n : ZMod 2) + (Nat.choose n 2 : ZMod 2) = 0 := by
  have hn : (n : ZMod 2) = if n % 4 = 0 then 0 else 1 := by
    rcases h with h | h
    · rw [if_pos h, natCast_mod_two]
      have : n % 2 = 0 := by omega
      simp [this]
    · rw [if_neg (by simp [h]), natCast_mod_two]
      have : n % 2 = 1 := by omega
      simp [this]
  rw [hn, choose_two_mod_four]
  rcases h with h | h <;> simp [h, zmod2_add_left_cancel_self]

/-- On `7` points, if every linear and pair coefficient is `1` and the sum of
the triple coefficients is `0`, then some `3`-set and its complement are
zero-union blocks. -/
theorem seven_fullQuad_two_blocks {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 7) (q : Poly (ZMod 2) ι 3) (hq : IsFullQuadPart q)
    (hSum : ∑ t ∈ (univ : Finset ι).powersetCard 3, q.coeff t = 0) :
    HasZeroUnionBlocks q (m := 2) := by
  classical
  set threes := (univ : Finset ι).powersetCard 3
  have hthrees : threes.card = 35 := by
    simp [threes, card_powersetCard, card_univ, hcard]
    decide
  let phi : Finset ι → ZMod 2 := fun B => ∑ t ∈ B.powersetCard 3, q.coeff t
  let ind : Finset ι → ZMod 2 :=
    fun A => (1 + q.coeff A) * (1 + phi (univ \ A))
  have hphi_filter : ∀ A ∈ threes,
      (univ \ A).powersetCard 3 = threes.filter (fun T => T ⊆ univ \ A) := by
    intro A hA
    ext T
    simp only [threes, mem_powersetCard, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hT
      refine ⟨⟨subset_univ _, ?_⟩, hT.1⟩
      exact hT.2
    · intro hT
      exact ⟨hT.2, hT.1.2⟩
  have hsum_phi : ∑ A ∈ threes, phi (univ \ A) = 0 := by
    have hrewrite : ∑ A ∈ threes, phi (univ \ A)
        = ∑ A ∈ threes, ∑ T ∈ threes, if T ⊆ univ \ A then q.coeff T else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [show phi (univ \ A) = ∑ T ∈ (univ \ A).powersetCard 3, q.coeff T from rfl,
        hphi_filter A hA, sum_filter]
    rw [hrewrite, sum_comm]
    apply sum_eq_zero
    intro T hT
    have hconst : ∑ A ∈ threes, (if T ⊆ univ \ A then q.coeff T else 0)
        = q.coeff T * ((threes.filter (fun A => T ⊆ univ \ A)).card : ZMod 2) := by
      rw [← sum_filter]
      simp [sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    have hcount : (threes.filter (fun A => T ⊆ univ \ A)).card = 4 := by
      have hbij : threes.filter (fun A => T ⊆ univ \ A)
          = (univ \ T).powersetCard 3 := by
        ext A
        simp only [threes, mem_filter, mem_powersetCard, mem_sdiff, mem_univ,
          true_and]
        constructor
        · intro hA
          refine ⟨fun x hx => ?_, hA.1.2⟩
          apply mem_sdiff.mpr
          refine ⟨mem_univ x, ?_⟩
          intro hxT
          have hxcompl := hA.2 hxT
          rw [mem_sdiff] at hxcompl
          exact hxcompl.2 hx
        · intro hA
          refine ⟨⟨subset_univ _, hA.2⟩, fun x hxT => ?_⟩
          apply mem_sdiff.mpr
          refine ⟨mem_univ x, fun hxA => ?_⟩
          have hxcompl := hA.1 hxA
          rw [mem_sdiff] at hxcompl
          exact hxcompl.2 hxT
      rw [hbij, card_powersetCard]
      have hTsub : T ⊆ univ := subset_univ _
      have hTcard : T.card = 3 := (mem_powersetCard.mp hT).2
      rw [card_sdiff, inter_eq_left.mpr hTsub, card_univ, hcard, hTcard]
      decide
    rw [hcount]
    have h4 : (4 : ZMod 2) = 0 := by decide
    simp [h4, mul_zero]
  have hsum_cross : ∑ A ∈ threes, q.coeff A * phi (univ \ A) = 0 := by
    let pairs := (threes.product threes).filter (fun p => p.2 ⊆ univ \ p.1)
    have hpairs : ∑ A ∈ threes, q.coeff A * phi (univ \ A)
        = ∑ p ∈ pairs, q.coeff p.1 * q.coeff p.2 := by
      have hphi : ∀ A ∈ threes, phi (univ \ A)
          = ∑ T ∈ threes.filter (fun T => T ⊆ univ \ A), q.coeff T := by
        intro A hA
        rw [show phi (univ \ A) = ∑ T ∈ (univ \ A).powersetCard 3, q.coeff T from rfl,
          hphi_filter A hA, sum_filter]
      have hstep : ∑ A ∈ threes, q.coeff A * phi (univ \ A)
          = ∑ A ∈ threes, ∑ T ∈ threes,
              if T ⊆ univ \ A then q.coeff A * q.coeff T else 0 := by
        apply sum_congr rfl
        intro A hA
        rw [hphi A hA, mul_sum, sum_filter]
      rw [hstep, ← sum_product']
      simp [pairs, sum_filter]
    rw [hpairs]
    -- Swap the two components. In characteristic `2` the paired terms cancel.
    apply Finset.sum_involution
      (fun p _ => (p.2, p.1))
      (fun p hp => by rw [mul_comm]; exact zmod2_add_left_cancel_self _)
      (fun p hp hnz => by
        intro heq
        rw [mem_filter] at hp
        have hsub : p.2 ⊆ univ \ p.1 := hp.2
        have h12 : p.1 = p.2 := congrArg Prod.snd heq
        have hmems : p.1 ∈ threes ∧ p.2 ∈ threes := mem_product.mp hp.1
        have hcard3 : p.1.card = 3 := (mem_powersetCard.mp hmems.1).2
        obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcard3]; decide)
        have hx2 : x ∈ p.2 := by simpa [h12] using hx
        have hxout := mem_sdiff.mp (hsub hx2)
        exact hxout.2 hx)
      (fun p hp => by
        rw [mem_filter] at hp
        have hmems : p.1 ∈ threes ∧ p.2 ∈ threes := mem_product.mp hp.1
        have hsub : p.2 ⊆ univ \ p.1 := hp.2
        have hsym : p.1 ⊆ univ \ p.2 := by
          intro x hx
          apply mem_sdiff.mpr
          refine ⟨mem_univ x, fun hx2 => ?_⟩
          exact (mem_sdiff.mp (hsub hx2)).2 hx
        rw [mem_filter]
        exact ⟨mem_product.mpr ⟨hmems.2, hmems.1⟩, hsym⟩)
      (fun p hp => rfl)
  have htotal : ∑ A ∈ threes, ind A = 1 := by
    have hsplit : ∑ A ∈ threes, ind A
        = ∑ A ∈ threes, (1 + q.coeff A + phi (univ \ A)
            + q.coeff A * phi (univ \ A)) := by
      apply sum_congr rfl
      intro A _
      -- `(1+a)(1+b) = 1 + a + b + a*b` in any commutative ring.
      ring
    rw [hsplit, sum_add_distrib, sum_add_distrib, sum_add_distrib, hsum_phi,
      hsum_cross, hSum]
    simp [sum_const, nsmul_eq_mul, hthrees]
    decide
  obtain ⟨A, hA, hI⟩ : ∃ A ∈ threes, ind A = 1 := by
    by_contra h
    push_neg at h
    have : ∑ A ∈ threes, ind A = 0 := by
      apply sum_eq_zero
      intro A hA
      rcases zmod2_dichotomy (ind A) with h0 | h1
      · exact h0
      · exact absurd h1 (h A hA)
    exact zero_ne_one (this.symm.trans htotal)
  have hcoeff : q.coeff A = 0 := by
    have := (zmod2_one_mul_one (q.coeff A) (phi (univ \ A))).mp hI
    exact this.1
  have hphi0 : phi (univ \ A) = 0 := by
    have := (zmod2_one_mul_one (q.coeff A) (phi (univ \ A))).mp hI
    exact this.2
  have hAcard : A.card = 3 := (mem_powersetCard.mp hA).2
  have hcomp : (univ \ A).card = 4 := by
    have hAsub : A ⊆ univ := subset_univ _
    rw [card_sdiff, inter_eq_left.mpr hAsub, card_univ, hcard, hAcard]
  have honlyA : A.powersetCard 3 = {A} := by
    ext s
    simp only [mem_powersetCard, mem_singleton]
    constructor
    · intro hs
      exact eq_of_subset_of_card_le hs.1 (by rw [hAcard, hs.2])
    · intro hs
      subst hs
      exact ⟨subset_refl _, hAcard⟩
  have hevalA : eval q A = 0 := by
    rw [eval_fullQuad hq, hAcard, honlyA, sum_singleton, hcoeff]
    decide
  have hevalC : eval q (univ \ A) = 0 := by
    rw [eval_fullQuad hq, hcomp]
    have hbits : ((4 + Nat.choose 4 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [← Nat.cast_add, hbits, zero_add]
    exact hphi0
  have hevalU : eval q univ = 0 := by
    rw [eval_fullQuad hq, card_univ, hcard, hSum]
    decide
  have hunion : A ∪ (univ \ A) = univ := by
    ext x; simp
  let Bfun : Fin 2 → Finset ι := fun i => if i = 0 then A else univ \ A
  have hB0 : Bfun 0 = A := by simp [Bfun]
  have hB1 : Bfun 1 = univ \ A := by simp [Bfun]
  refine ⟨Bfun, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [hB0]
      exact card_pos.mp (by rw [hAcard]; decide)
    · simp [hB1]
      exact card_pos.mp (by rw [hcomp]; decide)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [hB0, hB1, disjoint_left, mem_sdiff]
    · simp [hB0, hB1, disjoint_left, mem_sdiff]
    · exact (hij rfl).elim
  · intro Y
    by_cases h0 : (0 : Fin 2) ∈ Y <;> by_cases h1 : (1 : Fin 2) ∈ Y
    · have hY : Y = univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      have hbu : (univ : Finset (Fin 2)).biUnion Bfun = A ∪ (univ \ A) := by
        ext x
        simp only [mem_biUnion, mem_union, mem_univ, true_and]
        constructor
        · rintro ⟨i, hx⟩
          fin_cases i
          · left
            simpa [hB0] using hx
          · right
            simpa [hB1] using hx
        · rintro (hx | hx)
          · exact ⟨0, by simpa [hB0] using hx⟩
          · exact ⟨1, by simpa [hB1] using hx⟩
      rw [hY, hbu, hunion, hevalU]
    · have hY : Y = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      have hbu : Y.biUnion Bfun = A := by
        rw [hY]
        ext x
        simp [hB0, mem_biUnion]
      rw [hbu, hevalA]
    · have hY : Y = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      have hbu : Y.biUnion Bfun = univ \ A := by
        rw [hY]
        ext x
        simp [hB1, mem_biUnion]
      rw [hbu, hevalC]
    · have hY : Y = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      simp [hY, eval_empty]

end Mod6Statements
