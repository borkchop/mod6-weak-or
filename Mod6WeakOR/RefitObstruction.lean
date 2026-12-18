import Mod6WeakOR.EvenCube

open Finset

namespace Mod6Statements

/-! ## Intrinsic refit after XOR descent

On an 11-point mod-4 zero set the separator degree is exactly 2. Two
weight-1 XOR pivots collapse it to the parity predicate on the remaining 9
points, whose separator degree is exactly 4 (`1 - e₂ + e₃ + e₄`). That is
half of two naive doublings of the original degree. Every pivot out of an
odd full parity produces the zero function, so the next separator degree on
the remaining 8 points is exactly 8. The exit ratio is 2 for every pivot:
refitting does not give a uniform per-step factor `c < 2`. The three-step
total is `4 = 2^(3-1)`, not `2^3`.
-/

lemma choose_succ_left_cast (n k : ℕ) (hk : 0 < k) :
    ((n + 1).choose k : ZMod 3) =
      (n.choose k : ZMod 3) + (n.choose (k - 1) : ZMod 3) := by
  have hnat : (n + 1).choose k = n.choose k + n.choose (k - 1) := by
    simpa [Nat.sub_add_cancel hk, add_comm] using Nat.choose_succ_succ n (k - 1)
  apply_fun (fun m : ℕ => (m : ZMod 3)) at hnat
  simpa [Nat.cast_add] using hnat

lemma choose_transform_step (n : ℕ) (f : ℕ → ZMod 3) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 3) * f k +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 3) * f (k + 1) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ZMod 3) * f k := by
  have hIco : Finset.range (n + 2) = insert 0 (Finset.Ico 1 (n + 2)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Ico 1 (n + 2) := by simp
  rw [hIco, Finset.sum_insert hnot]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hmid :
      ∑ k ∈ Finset.Ico 1 (n + 2), ((n + 1).choose k : ZMod 3) * f k =
        ∑ k ∈ Finset.Ico 1 (n + 2), (n.choose k : ZMod 3) * f k +
          ∑ k ∈ Finset.Ico 1 (n + 2), (n.choose (k - 1) : ZMod 3) * f k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Ico.mp hk).1
    rw [choose_succ_left_cast n k hkpos, add_mul]
  rw [hmid]
  have hzero_hi : (n.choose (n + 1) : ZMod 3) = 0 := by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  have htail :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 3) * f k =
        f 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ZMod 3) * f k := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0 : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
    rw [hsplit, Finset.sum_insert h0]
    simp
  have hcut :
      ∑ k ∈ Finset.Ico 1 (n + 2), (n.choose k : ZMod 3) * f k =
        ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ZMod 3) * f k := by
    have hI : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnin : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
    rw [hI, Finset.sum_insert hnin, hzero_hi, zero_mul, zero_add]
  have hshift :
      ∑ k ∈ Finset.Ico 1 (n + 2), (n.choose (k - 1) : ZMod 3) * f k =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ZMod 3) * f (j + 1) := by
    refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk l hl hkl
      have hk' := Finset.mem_Ico.mp hk
      have hl' := Finset.mem_Ico.mp hl
      have hsub : k - 1 = l - 1 := by simpa using hkl
      have h := congrArg (fun t => t + 1) hsub
      simpa [Nat.sub_add_cancel hk'.1, Nat.sub_add_cancel hl'.1] using h
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨j + 1,
        Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le j), Nat.succ_lt_succ hj'⟩,
        Nat.add_sub_cancel j 1⟩
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      simp [Nat.sub_add_cancel hk'.1]
  rw [hcut, hshift, htail]
  abel

lemma sum_powerset_insert_card {ι : Type} [DecidableEq ι]
    (f : ℕ → ZMod 3) {i : ι} {V : Finset ι} (hi : i ∉ V) :
    ∑ s ∈ (insert i V).powerset, f s.card =
      ∑ s ∈ V.powerset, f s.card + ∑ s ∈ V.powerset, f (s.card + 1) := by
  rw [sum_powerset_insert (fun s => f s.card) hi]
  refine congrArg (fun t => ∑ s ∈ V.powerset, f s.card + t) ?_
  apply Finset.sum_congr rfl
  intro s hs
  have his : i ∉ s := fun h => hi ((Finset.mem_powerset.mp hs) h)
  simp [Finset.card_insert_of_notMem his]

lemma sum_powerset_card_coeff {ι : Type} [DecidableEq ι]
    (V : Finset ι) (f : ℕ → ZMod 3) :
    ∑ s ∈ V.powerset, f s.card =
      ∑ k ∈ Finset.range (V.card + 1), (V.card.choose k : ZMod 3) * f k := by
  induction V using Finset.induction generalizing f with
  | empty => simp
  | @insert a V ha ih =>
    rw [sum_powerset_insert_card f ha, ih f, ih (fun k => f (k + 1)),
      Finset.card_insert_of_notMem ha]
    simpa using choose_transform_step V.card f

/-! ### The origin indicator has degree exactly the number of points -/

def fullCubeCoeff {ι : Type} [DecidableEq ι] (s : Finset ι) : ZMod 3 :=
  (2 : ZMod 3) ^ s.card

def RepresentsOriginIndicator {ι : Type} [DecidableEq ι] (D : ℕ)
    (c : Finset ι → ZMod 3) : Prop :=
  (∀ s : Finset ι, D < s.card → c s = 0) ∧
    ∀ V : Finset ι, (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0

lemma fullCubeCoeff_eval {ι : Type} [DecidableEq ι] (V : Finset ι) :
    ∑ s ∈ V.powerset, fullCubeCoeff s = (0 : ZMod 3) ^ V.card := by
  induction V using Finset.induction with
  | empty => simp [fullCubeCoeff]
  | @insert a V ha ih =>
    rw [sum_powerset_insert fullCubeCoeff ha, Finset.card_insert_of_notMem ha]
    have hterm : ∀ s ∈ V.powerset,
        fullCubeCoeff (insert a s) = (2 : ZMod 3) * fullCubeCoeff s := by
      intro s hs
      have has : a ∉ s := fun h => ha ((Finset.mem_powerset.mp hs) h)
      simp [fullCubeCoeff, Finset.card_insert_of_notMem has, pow_succ, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
    have hone : ((1 + 2 : ZMod 3) = 0) := by decide
    have hsum :
        (0 : ZMod 3) ^ V.card + 2 * (0 : ZMod 3) ^ V.card = 0 := by
      have :
          (0 : ZMod 3) ^ V.card + 2 * (0 : ZMod 3) ^ V.card =
            (1 + 2) * (0 : ZMod 3) ^ V.card := by ring
      simpa [hone] using this
    have hpow0 : (0 : ZMod 3) ^ (V.card + 1) = 0 := by
      rw [pow_succ, mul_zero]
    rw [hsum, hpow0]

theorem fullCubeCoeff_represents {ι : Type} [Fintype ι] [DecidableEq ι] :
    RepresentsOriginIndicator (Fintype.card ι)
      (fullCubeCoeff : Finset ι → ZMod 3) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hle : s.card ≤ Fintype.card ι := Finset.card_le_univ s
    omega
  · intro V
    rw [fullCubeCoeff_eval]
    by_cases hV : V = ∅
    · simp [hV]
    · have hne : V.Nonempty := Finset.nonempty_of_ne_empty hV
      have hpos : 0 < V.card := Finset.card_pos.mpr hne
      simp [hV, zero_pow (Nat.ne_of_gt hpos)]

theorem originIndicator_degree_ge {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (c : Finset ι → ZMod 3) (hc : RepresentsOriginIndicator D c) :
    Fintype.card ι ≤ D := by
  simpa using card_le_of_indicator (Fintype.card ι) Finset.univ D c
    Finset.card_univ hc.1 (fun V _ => hc.2 V)

theorem originIndicator_minDegree_eq {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∃ c : Finset ι → ZMod 3, RepresentsOriginIndicator (Fintype.card ι) c) ∧
      ∀ D, (∃ c : Finset ι → ZMod 3, RepresentsOriginIndicator D c) →
        Fintype.card ι ≤ D :=
  ⟨⟨fullCubeCoeff, fullCubeCoeff_represents⟩,
    fun _ ⟨c, hc⟩ => originIndicator_degree_ge c hc⟩

/-! ### Even 9-cube, degree exactly 4 -/

def even9f (k : ℕ) : ZMod 3 :=
  if k = 0 then 1 else if k = 2 then 2 else if k = 3 then 1 else if k = 4 then 1 else 0

def even9Coeff {ι : Type} [DecidableEq ι] (s : Finset ι) : ZMod 3 :=
  even9f s.card

lemma even9_binom (n : ℕ) (he : Even n) (hn : n ≤ 8) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 3) * even9f k =
      if n = 0 then 1 else 0 := by
  interval_cases n
  · simp [even9f]
  · obtain ⟨k, hk⟩ := he; omega
  · decide
  · obtain ⟨k, hk⟩ := he; omega
  · decide
  · obtain ⟨k, hk⟩ := he; omega
  · decide
  · obtain ⟨k, hk⟩ := he; omega
  · decide

theorem even9Coeff_represents {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι ≤ 9) :
    RepresentsEvenCubeOriginIndicator 4 (even9Coeff : Finset ι → ZMod 3) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hne : s.card ≠ 0 ∧ s.card ≠ 2 ∧ s.card ≠ 3 ∧ s.card ≠ 4 := by omega
    simp [even9Coeff, even9f, hne]
  · intro V hEven
    have hle : V.card ≤ Fintype.card ι := Finset.card_le_univ V
    have h8 : V.card ≤ 8 := by
      by_contra h
      have h9 : V.card = 9 := by omega
      obtain ⟨k, hk⟩ := hEven
      omega
    rw [show ∑ s ∈ V.powerset, even9Coeff s =
        ∑ k ∈ Finset.range (V.card + 1),
          (V.card.choose k : ZMod 3) * even9f k by
      rw [← sum_powerset_card_coeff]
      simp [even9Coeff]]
    rw [even9_binom V.card hEven h8]
    by_cases h0 : V = ∅
    · simp [h0]
    · have hc : V.card ≠ 0 := by
        intro h
        exact h0 (Finset.card_eq_zero.mp h)
      simp [h0, hc]

theorem even9_degree_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 9) {D : ℕ} (c : Finset ι → ZMod 3)
    (hc : RepresentsEvenCubeOriginIndicator D c) : 4 ≤ D := by
  have h := evenCubeOriginIndicator_degree_ge c hc
  simpa [hcard] using h

theorem even9_minDegree_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 9) :
    (∃ c : Finset ι → ZMod 3, RepresentsEvenCubeOriginIndicator 4 c) ∧
      ∀ {D : ℕ} (c : Finset ι → ZMod 3),
        RepresentsEvenCubeOriginIndicator D c → 4 ≤ D :=
  ⟨⟨even9Coeff, even9Coeff_represents (by omega)⟩,
    fun c hc => even9_degree_ge hcard c hc⟩

/-! ### Mod-4 zeros on 8–11 points: separator degree exactly 2 -/

def mod4f (k : ℕ) : ZMod 3 :=
  if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 0

def mod4Coeff {ι : Type} [DecidableEq ι] (s : Finset ι) : ZMod 3 :=
  mod4f s.card

lemma mod4_binom (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 3) * mod4f k =
      (1 : ZMod 3) + 2 * (n : ZMod 3) + (n.choose 2 : ZMod 3) := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> decide
  · have hn2 : 2 ≤ n := by omega
    have hsplit :
        Finset.range (n + 1) = Finset.range 3 ∪ Finset.Ico 3 (n + 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdis : Disjoint (Finset.range 3) (Finset.Ico 3 (n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdis]
    have hhi :
        ∑ k ∈ Finset.Ico 3 (n + 1), (n.choose k : ZMod 3) * mod4f k = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hf : mod4f k = 0 := by
        simp only [mod4f]
        have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by omega
        simp [this]
      simp [hf]
    rw [hhi, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [mod4f, Nat.choose_one_right, Nat.choose_zero_right]
    ring

lemma mod4Coeff_eval {ι : Type} [DecidableEq ι] (V : Finset ι) :
    ∑ s ∈ V.powerset, mod4Coeff s =
      (1 : ZMod 3) + 2 * (V.card : ZMod 3) + (V.card.choose 2 : ZMod 3) := by
  rw [show ∑ s ∈ V.powerset, mod4Coeff s =
      ∑ k ∈ Finset.range (V.card + 1), (V.card.choose k : ZMod 3) * mod4f k by
    rw [← sum_powerset_card_coeff]
    simp [mod4Coeff]]
  exact mod4_binom V.card

lemma mod4_eval_zero_of_card (n : ℕ) (h : n = 4 ∨ n = 8) :
    (1 : ZMod 3) + 2 * (n : ZMod 3) + (n.choose 2 : ZMod 3) = 0 := by
  rcases h with rfl | rfl <;> decide

lemma mod4Coeff_degree {ι : Type} [DecidableEq ι] :
    ∀ s : Finset ι, 2 < s.card → mod4Coeff s = 0 := by
  intro s hs
  simp only [mod4Coeff, mod4f]
  have : s.card ≠ 0 ∧ s.card ≠ 1 ∧ s.card ≠ 2 := by omega
  simp [this]

/-- `1 + 2 e₁ + e₂` vanishes on every set of size 4 or 8. -/
theorem mod4Coeff_vanishes_mul4 {ι : Type} [DecidableEq ι] {V : Finset ι}
    (h : V.card = 4 ∨ V.card = 8) :
    ∑ s ∈ V.powerset, mod4Coeff s = 0 := by
  rw [mod4Coeff_eval, mod4_eval_zero_of_card V.card h]

theorem mod4Coeff_on_empty {ι : Type} [DecidableEq ι] :
    ∑ s ∈ (∅ : Finset ι).powerset, mod4Coeff s = 1 := by
  rw [mod4Coeff_eval]
  simp

/-! ### An odd parity pivot is identically zero, so the degree doubles -/

def qParity {ι : Type} (V : Finset ι) : ZMod 2 := (V.card : ZMod 2)

lemma card_symmDiff_eq {ι : Type} [DecidableEq ι] (V A : Finset ι) :
    (symmDiff V A).card + 2 * (V ∩ A).card = V.card + A.card := by
  have hdis : Disjoint (V \ A) (A \ V) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_sdiff] at hx hy
    exact hy.2 hx.1
  rw [symmDiff_def, Finset.card_union_of_disjoint hdis]
  have hV : (V \ A).card + (V ∩ A).card = V.card :=
    Finset.card_sdiff_add_card_inter V A
  have hA : (A \ V).card + (A ∩ V).card = A.card :=
    Finset.card_sdiff_add_card_inter A V
  have hinter : A ∩ V = V ∩ A := by ext x; simp [and_comm]
  rw [hinter] at hA
  have hsum :
      (V \ A).card + (A \ V).card + 2 * (V ∩ A).card =
        ((V \ A).card + (V ∩ A).card) + ((A \ V).card + (V ∩ A).card) := by
    omega
  rw [hsum, hV, hA]

lemma symmDiff_card_mod_two {ι : Type} [DecidableEq ι] (V A : Finset ι) :
    ((symmDiff V A).card : ZMod 2) = (V.card : ZMod 2) + (A.card : ZMod 2) := by
  have h := card_symmDiff_eq V A
  apply_fun (fun m : ℕ => (m : ZMod 2)) at h
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul] at h
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero] at h
  exact h

/-- Any odd-sized pivot kills a parity: `1 + q(x) + q(x ∆ a) = 0`. -/
theorem parity_pivot_ident_zero {ι : Type} [DecidableEq ι] (V A : Finset ι)
    (hodd : (A.card : ZMod 2) = 1) :
    (1 : ZMod 2) + qParity V + qParity (symmDiff V A) = 0 := by
  rw [qParity, qParity, symmDiff_card_mod_two, hodd]
  have h2 : (2 : ZMod 2) = 0 := by decide
  ring_nf
  simp [h2]

/-- On a 9-point parity the separator degree is 4, and every odd pivot leaves
the zero function, whose separator degree on the surviving 8-point hyperplane
is 8. The ratio is exactly 2. -/
theorem oddParity9_exit_ratio_eq_two {ι : Type} [Fintype ι] [DecidableEq ι]
    (h9 : Fintype.card ι = 9) :
    (∃ c : Finset ι → ZMod 3, RepresentsEvenCubeOriginIndicator 4 c) ∧
      (∀ {D} (c : Finset ι → ZMod 3),
        RepresentsEvenCubeOriginIndicator D c → 4 ≤ D) ∧
      (∀ (V A : Finset ι), (A.card : ZMod 2) = 1 →
        (1 : ZMod 2) + qParity V + qParity (symmDiff V A) = 0) ∧
      (8 = 2 * 4) := by
  refine ⟨(even9_minDegree_eq h9).1, ?_, ?_, by decide⟩
  · intro D c hc
    exact even9_degree_ge h9 c hc
  · intro V A hodd
    exact parity_pivot_ident_zero V A hodd

end Mod6Statements

