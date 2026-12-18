import Mod6WeakOR.RMMinimal

open Finset Nat

namespace Mod6Statements

/-! ## Sharp degree of the even-cube origin indicator

`evenCubeOriginIndicator_degree_ge` says that every multilinear representation
over `ZMod 3` of the origin indicator on the even-weight cube has degree at
least `⌊m / 2⌋`.  For every half-dimension `t = 3^a - 1`, and also for
`t = 1`, an explicit symmetric polynomial meets that bound.  Its degree-`k`
coefficient is `C(t, k)` reduced modulo `3`.  One step of Lucas's theorem
shows this binomial coefficient vanishes at every positive even weight up to
`2t`, so the degree is exactly `⌊m / 2⌋` for `m ∈ {2t, 2t + 1}`.
-/

lemma choose_mod_three (n k : ℕ) :
    (choose n k : ZMod 3) =
      (choose (n % 3) (k % 3) * choose (n / 3) (k / 3) : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)

lemma three_pow_succ_sub_one (a : ℕ) :
    3 ^ (a + 1) - 1 = 3 * (3 ^ a - 1) + 2 := by
  have hone : 1 ≤ 3 ^ a := one_le_pow a 3 (by decide)
  rw [pow_succ, mul_comm]
  omega

lemma three_pow_sub_one_div (a : ℕ) : (3 ^ (a + 1) - 1) / 3 = 3 ^ a - 1 := by
  rw [three_pow_succ_sub_one, mul_add_div (by decide : 0 < 3)]
  simp

lemma three_pow_sub_one_mod (a : ℕ) : (3 ^ (a + 1) - 1) % 3 = 2 := by
  rw [three_pow_succ_sub_one, add_mod, mul_mod_right]

lemma pow_three_pos (a : ℕ) : 0 < 3 ^ a :=
  pow_pos (by decide : 0 < 3) a

/-- If `C(n, 3^a - 1)` is nonzero in `ZMod 3`, then `n ≡ -1` modulo `3^a`. -/
lemma choose_three_pow_ne_zero {a n : ℕ} :
    (choose n (3 ^ a - 1) : ZMod 3) ≠ 0 → n % 3 ^ a = 3 ^ a - 1 := by
  induction a generalizing n with
  | zero =>
      intro _
      simp [mod_one]
  | succ a ih =>
      intro h
      have hstep := choose_mod_three n (3 ^ (a + 1) - 1)
      rw [three_pow_sub_one_mod a, three_pow_sub_one_div a] at hstep
      rw [hstep] at h
      have hmul := mul_ne_zero_iff.mp h
      have hdigit : n % 3 = 2 := by
        have hlt : n % 3 < 3 := mod_lt _ (by decide)
        interval_cases hmod : n % 3
        · simp at hmul
        · simp at hmul
        · rfl
      have hq : (n / 3) % 3 ^ a = 3 ^ a - 1 := ih hmul.2
      have hn : n = 3 * (n / 3) + 2 := by
        simpa [hdigit] using (div_add_mod n 3).symm
      have hdm := div_add_mod (n / 3) (3 ^ a)
      rw [hq, mul_comm] at hdm
      -- hdm : 3^a * quot + (3^a - 1) = n/3
      have hform :
          n = 3 ^ (a + 1) * ((n / 3) / 3 ^ a) + (3 ^ (a + 1) - 1) := by
        have hdis :
            3 * (3 ^ a * ((n / 3) / 3 ^ a) + (3 ^ a - 1)) + 2 =
              3 ^ (a + 1) * ((n / 3) / 3 ^ a) + (3 * (3 ^ a - 1) + 2) := by
          have hpow : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ, mul_comm]
          calc
            3 * (3 ^ a * ((n / 3) / 3 ^ a) + (3 ^ a - 1)) + 2 =
                3 * (3 ^ a * ((n / 3) / 3 ^ a)) + 3 * (3 ^ a - 1) + 2 := by
                  rw [mul_add]
            _ = 3 * 3 ^ a * ((n / 3) / 3 ^ a) + (3 * (3 ^ a - 1) + 2) := by
                  rw [← mul_assoc, add_assoc]
            _ = 3 ^ (a + 1) * ((n / 3) / 3 ^ a) + (3 * (3 ^ a - 1) + 2) := by
                  rw [hpow]
        calc
          n = 3 * (n / 3) + 2 := hn
          _ = 3 * (3 ^ a * ((n / 3) / 3 ^ a) + (3 ^ a - 1)) + 2 := by
                have hdm' : n / 3 = 3 ^ a * ((n / 3) / 3 ^ a) + (3 ^ a - 1) := by
                  simpa [mul_comm] using hdm.symm
                exact congrArg (fun z => 3 * z + 2) hdm'
          _ = 3 ^ (a + 1) * ((n / 3) / 3 ^ a) + (3 * (3 ^ a - 1) + 2) := hdis
          _ = 3 ^ (a + 1) * ((n / 3) / 3 ^ a) + (3 ^ (a + 1) - 1) := by
                rw [three_pow_succ_sub_one]
      have hlt : 3 ^ (a + 1) - 1 < 3 ^ (a + 1) := by
        have := pow_three_pos (a + 1)
        omega
      rw [hform, mul_add_mod, mod_eq_of_lt hlt]

lemma three_pow_not_even (a : ℕ) : ¬ Even (3 ^ a) := by
  rw [even_pow]
  simp [show ¬ Even 3 by decide]

lemma choose_even_three_pow_sub_one (a w : ℕ) (hw : 0 < w)
    (hle : w ≤ 2 * (3 ^ a - 1)) (he : Even w) :
    (choose (w + (3 ^ a - 1)) (3 ^ a - 1) : ZMod 3) = 0 := by
  by_contra hne
  have hmod := choose_three_pow_ne_zero (by simpa [add_comm] using hne)
  have hpow : 0 < 3 ^ a := pow_three_pos a
  have hrem : (3 ^ a - 1) < 3 ^ a := by omega
  have hsum := add_mod w (3 ^ a - 1) (3 ^ a)
  rw [mod_eq_of_lt hrem, hmod] at hsum
  -- hsum : (w % 3^a + (3^a - 1)) % 3^a = 3^a - 1
  have hwlt : w % 3 ^ a < 3 ^ a := mod_lt _ hpow
  have hzero : w % 3 ^ a = 0 := by
    by_cases hsmall : w % 3 ^ a + (3 ^ a - 1) < 3 ^ a
    · rw [mod_eq_of_lt hsmall] at hsum
      omega
    · have hge : 3 ^ a ≤ w % 3 ^ a + (3 ^ a - 1) := le_of_not_gt hsmall
      have hlt2 : w % 3 ^ a + (3 ^ a - 1) - 3 ^ a < 3 ^ a := by omega
      have hrepr :
          w % 3 ^ a + (3 ^ a - 1) =
            3 ^ a + (w % 3 ^ a + (3 ^ a - 1) - 3 ^ a) := by omega
      rw [hrepr, add_mod_left, mod_eq_of_lt hlt2] at hsum
      omega
  have hdvd : 3 ^ a ∣ w := dvd_of_mod_eq_zero hzero
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : m = 1 := by
    have hmpos : 0 < m := by
      rw [hm] at hw
      exact Nat.pos_of_mul_pos_left hw
    have hmle : m * 3 ^ a ≤ 2 * 3 ^ a - 2 := by
      have : 2 * (3 ^ a - 1) = 2 * 3 ^ a - 2 := by
        have : 1 ≤ 3 ^ a := one_le_pow a 3 (by decide)
        omega
      rw [← this]
      simpa [hm, mul_comm] using hle
    have : m < 2 := by
      by_contra h2
      have hm2 : 2 ≤ m := by omega
      have : 2 * 3 ^ a ≤ m * 3 ^ a := mul_le_mul_right (3 ^ a) hm2
      omega
    omega
  have hwpow : w = 3 ^ a := by
    simpa [hm1, mul_comm] using hm
  exact three_pow_not_even a (hwpow ▸ he)

/-- Symmetric coefficient `C(t, |s|)` in `ZMod 3`. -/
def kummerEvenCoeff {ι : Type} (t : ℕ) (s : Finset ι) : ZMod 3 :=
  (choose t s.card : ZMod 3)

lemma sum_choose_mul_choose_card (t w : ℕ) :
    ∑ k ∈ range (w + 1), choose w k * choose t k = choose (t + w) t := by
  rw [← chooseMulSum_eq]
  unfold chooseMulSum
  let N := t + w + 1
  have hN_w : range (w + 1) ⊆ range N := by
    intro k hk
    simp only [mem_range] at hk ⊢
    omega
  have hN_t : range (t + 1) ⊆ range N := by
    intro k hk
    simp only [mem_range] at hk ⊢
    omega
  have hbig_w :
      ∑ k ∈ range (w + 1), choose w k * choose t k =
        ∑ k ∈ range N, choose w k * choose t k := by
    refine sum_subset hN_w ?_
    intro k hk hk'
    simp only [mem_range] at hk hk'
    have : w < k := by omega
    simp [choose_eq_zero_of_lt this]
  have hbig_t :
      ∑ k ∈ range (t + 1), choose t k * choose w k =
        ∑ k ∈ range N, choose t k * choose w k := by
    refine sum_subset hN_t ?_
    intro k hk hk'
    simp only [mem_range] at hk hk'
    have : t < k := by omega
    simp [choose_eq_zero_of_lt this]
  have hcomm :
      ∑ k ∈ range N, choose w k * choose t k =
        ∑ k ∈ range N, choose t k * choose w k := by
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  rw [hbig_w, hcomm, ← hbig_t]

lemma eval_kummerEvenCoeff {ι : Type} (t : ℕ) (V : Finset ι) :
    (∑ s ∈ V.powerset, kummerEvenCoeff t s) =
      (choose (V.card + t) t : ZMod 3) := by
  unfold kummerEvenCoeff
  rw [sum_powerset_apply_card (f := fun n => (choose t n : ZMod 3))]
  simp_rw [nsmul_eq_mul, ← Nat.cast_mul]
  rw [← Nat.cast_sum, sum_choose_mul_choose_card, add_comm]

/-- Half-dimensions covered by the symmetric construction: `1`, and `3^a - 1`. -/
def IsKummerHalf (t : ℕ) : Prop :=
  t = 1 ∨ ∃ a, t = 3 ^ a - 1

lemma kummerHalf_vanishes {t w : ℕ} (ht : IsKummerHalf t) (hw : 0 < w)
    (hle : w ≤ 2 * t) (he : Even w) :
    (choose (w + t) t : ZMod 3) = 0 := by
  rcases ht with ht | ⟨a, ht⟩
  · subst ht
    have hwle : w ≤ 2 := by simpa using hle
    interval_cases w
    · exact absurd he (by decide)
    · decide
  · subst ht
    exact choose_even_three_pow_sub_one a w hw hle he

lemma kummerEven_represents {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (ht : IsKummerHalf t)
    (hm : Fintype.card ι = 2 * t ∨ Fintype.card ι = 2 * t + 1) :
    RepresentsEvenCubeOriginIndicator t (kummerEvenCoeff t : Finset ι → ZMod 3) := by
  refine ⟨?deg, ?ev⟩
  · intro s hs
    simpa [kummerEvenCoeff] using congrArg (fun n : ℕ => (n : ZMod 3))
      (choose_eq_zero_of_lt hs)
  · intro V hEven
    rw [eval_kummerEvenCoeff]
    by_cases hV : V = ∅
    · simp [hV, choose_self]
    · rw [if_neg hV]
      have hpos : 0 < V.card := card_pos.mpr (ne_empty_iff_nonempty.mp hV)
      have hle : V.card ≤ 2 * t := by
        have hcard : V.card ≤ Fintype.card ι := card_le_univ V
        rcases hm with hm | hm
        · omega
        · have hnot : V.card ≠ 2 * t + 1 := by
            intro hEq
            have heven : Even (2 * t + 1) := hEq ▸ hEven
            have hodd : ¬ Even (2 * t + 1) := by
              rw [Nat.even_add_one, not_not]
              exact even_two_mul t
            exact hodd heven
          omega
      simpa [add_comm] using kummerHalf_vanishes ht hpos hle hEven

/-- A coordinate subcube through the origin inside the indicator set forces
the degree to be at least the dimension of the subcube. -/
theorem coordinateSubcube_degree_ge {ι : Type} [DecidableEq ι]
    (T : Finset ι) (D : ℕ) (c : Finset ι → ZMod 3)
    (hdeg : ∀ s : Finset ι, D < s.card → c s = 0)
    (heval : ∀ V : Finset ι, V ⊆ T →
      (∑ s ∈ V.powerset, c s) = if V = ∅ then (1 : ZMod 3) else 0) :
    T.card ≤ D :=
  card_le_of_indicator T.card T D c rfl hdeg heval

/-- On these half-dimensions the even-cube origin indicator has degree
exactly `⌊m / 2⌋`. -/
theorem evenCubeOriginIndicator_degree_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : IsKummerHalf t)
    (hm : Fintype.card ι = 2 * t ∨ Fintype.card ι = 2 * t + 1) :
    (∃ c : Finset ι → ZMod 3, RepresentsEvenCubeOriginIndicator t c) ∧
      ∀ {D : ℕ} (c : Finset ι → ZMod 3),
        RepresentsEvenCubeOriginIndicator D c → t ≤ D := by
  refine ⟨⟨kummerEvenCoeff t, kummerEven_represents ht hm⟩, ?_⟩
  intro D c hc
  have hlow := evenCubeOriginIndicator_degree_ge c hc
  rcases hm with hm | hm
  · rw [hm, mul_comm, mul_div_left t (by decide : 0 < 2)] at hlow
    exact hlow
  · rw [hm] at hlow
    have : (2 * t + 1) / 2 = t := by omega
    rwa [this] at hlow

/-- On seven coordinates, every set whose cardinality is `0` or `1` modulo `4`
is killed by the degree-`2` symmetric polynomial `∑_{k≤2} C(2,k) e_k`, except
the origin where the value is `1`.  Those cardinalities are exactly the
support of `1 + ∑_{i < j} x_i x_j` over `F₂`, a minimal codeword of `RM(2, 7)`
of weight `64` (half the cube).  Its `F₃` origin degree is therefore at most
`2 = ⌊7 / 3⌋`, strictly below the minimum-weight (flat) value `3` on seven
variables. -/
theorem modFourSeven_origin_degree_le_two (V : Finset (Fin 7))
    (hmod : V.card % 4 = 0 ∨ V.card % 4 = 1) :
    (∑ s ∈ V.powerset, kummerEvenCoeff 2 s) =
      if V = ∅ then (1 : ZMod 3) else 0 := by
  rw [eval_kummerEvenCoeff]
  by_cases hV : V = ∅
  · simp [hV, choose_self]
  · rw [if_neg hV]
    have hpos : 0 < V.card := card_pos.mpr (ne_empty_iff_nonempty.mp hV)
    have hle : V.card ≤ 7 := card_le_univ V
    have hcard : V.card = 1 ∨ V.card = 4 ∨ V.card = 5 := by
      revert hmod
      interval_cases n : V.card
      · intro _; exact Or.inl rfl
      · intro hmod; rcases hmod with h | h <;> exact absurd h (by decide)
      · intro hmod; rcases hmod with h | h <;> exact absurd h (by decide)
      · intro _; exact Or.inr (Or.inl rfl)
      · intro _; exact Or.inr (Or.inr rfl)
      · intro hmod; rcases hmod with h | h <;> exact absurd h (by decide)
      · intro hmod; rcases hmod with h | h <;> exact absurd h (by decide)
    rcases hcard with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

end Mod6Statements
