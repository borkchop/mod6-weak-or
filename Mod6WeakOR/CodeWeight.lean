import Mod6WeakOR.CoupledEquiv

open Finset

namespace Mod6Statements
namespace CodeWeight

open CoupledEquiv

/-! ## Theorem A: weak-OR-type pairs from binary linear codes

A binary linear code of length `s` on the points `Fin M` is given by its
columns `T i : Finset (Fin M)`. The codeword of `V` has a `1` in position `i`
exactly when `|T i ∩ V|` is odd, and `codeWeight T V` is its Hamming weight.

If no nonempty `V` has `2^k * 3^r ∣ codeWeight T V`, then:

* the binary polynomial `q = 1 - ∏_{j<k} (1 - e_{2^j}(codeword))` has degree
  at most `2^k - 1` and vanishes exactly on weights divisible by `2^k`;
* the ternary function `b = ∏_{j<r} (1 - e_{3^j}(codeword)^2)` equals `1` at
  `∅`, vanishes on every nonempty zero of `q`, and is an `F_3`-combination of
  the characters `χ_{T_J}`, where `T_J = ∑_{i ∈ J} 1_{T i}` over `F_2` and
  `|J| ≤ 3^r - 1`. There are at most `∑_{j ≤ 3^r - 1} C(s, j)` such characters.

With `T i = {i}` this is the period family `period_weakOR` of
`CoupledEquiv`.
-/

noncomputable section

variable {M s : ℕ}

/-- Support of the codeword of `V`. -/
def codeSupp (T : Fin s → Finset (Fin M)) (V : Finset (Fin M)) : Finset (Fin s) :=
  univ.filter (fun i => (T i ∩ V).card % 2 = 1)

/-- Hamming weight of the codeword of `V`. -/
def codeWeight (T : Fin s → Finset (Fin M)) (V : Finset (Fin M)) : ℕ :=
  (codeSupp T V).card

lemma codeWeight_empty (T : Fin s → Finset (Fin M)) : codeWeight T ∅ = 0 := by
  simp [codeWeight, codeSupp]

/-- Counting `t`-subsets of the codeword support through indicator products. -/
lemma sum_prod_boole_eq_choose {R : Type} [CommRing R] (C : Finset (Fin s)) (t : ℕ) :
    ∑ J ∈ powersetCard t (univ : Finset (Fin s)),
      ∏ i ∈ J, (if i ∈ C then (1 : R) else 0) = (Nat.choose C.card t : R) := by
  classical
  have key : ∀ J ∈ powersetCard t (univ : Finset (Fin s)),
      ∏ i ∈ J, (if i ∈ C then (1 : R) else 0) = if J ∈ powersetCard t C then 1 else 0 := by
    intro J hJ
    by_cases h : J ⊆ C
    · rw [if_pos (mem_powersetCard.mpr ⟨h, (mem_powersetCard.mp hJ).2⟩)]
      exact Finset.prod_eq_one (fun i hi => if_pos (h hi))
    · rw [if_neg (fun hm => h (mem_powersetCard.mp hm).1)]
      obtain ⟨i, hi, hiC⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hi (if_neg hiC)
  rw [Finset.sum_congr rfl key, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfil : (powersetCard t (univ : Finset (Fin s))).filter (fun J => J ∈ powersetCard t C)
      = powersetCard t C := by
    ext J
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩
      exact h2
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2⟩
  rw [hfil, card_powersetCard]

/-! ### Binary half -/

/-- The linear form `x ↦ ∑_{a ∈ S} x_a` over `ZMod 2`. -/
def linForm (S : Finset (Fin M)) : CPoly (ZMod 2) M 1 where
  coeff u := if u.card = 1 ∧ u ⊆ S then 1 else 0
  deg_le := by
    intro u hu
    have : ¬ (u.card = 1 ∧ u ⊆ S) := fun h => by omega
    simp [this]

lemma eval_linForm (S : Finset (Fin M)) (V : Finset (Fin M)) :
    (linForm S).eval V = ((S ∩ V).card : ZMod 2) := by
  classical
  unfold CPoly.eval linForm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfil : V.powerset.filter (fun u => u.card = 1 ∧ u ⊆ S) = powersetCard 1 (S ∩ V) := by
    ext u
    simp only [mem_filter, mem_powerset, mem_powersetCard, subset_inter_iff]
    tauto
  rw [hfil, card_powersetCard, Nat.choose_one_right]

lemma natCast_zmod2_eq_boole (n : ℕ) :
    (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  rw [← ZMod.natCast_mod n 2]
  have h : n % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h' : n % 2 <;> decide

/-- Product of the linear forms of the columns listed in `l`. -/
def prodList (T : Fin s → Finset (Fin M)) : (l : List (Fin s)) → CPoly (ZMod 2) M l.length
  | [] => CPoly.const 1
  | i :: l => ((linForm (T i)).mul (prodList T l)).cast (by
      rw [List.length_cons, Nat.add_comm])

lemma eval_prodList (T : Fin s → Finset (Fin M)) (V : Finset (Fin M)) :
    ∀ l : List (Fin s),
      (prodList T l).eval V = (l.map (fun i => ((T i ∩ V).card : ZMod 2))).prod
  | [] => by simp [prodList, CPoly.eval_const]
  | i :: l => by
      rw [prodList, CPoly.eval_cast, CPoly.eval_mul, eval_linForm, eval_prodList T V l]
      simp

/-- The elementary symmetric polynomial `e_t` of the codeword, as a binary
polynomial of degree at most `t` in the points. -/
def codeSym (T : Fin s → Finset (Fin M)) (t : ℕ) : CPoly (ZMod 2) M t where
  coeff u := ∑ J ∈ powersetCard t (univ : Finset (Fin s)), (prodList T J.toList).coeff u
  deg_le := by
    intro u hu
    apply Finset.sum_eq_zero
    intro J hJ
    have hcard : J.toList.length = t := by
      rw [Finset.length_toList]
      exact (mem_powersetCard.mp hJ).2
    exact (prodList T J.toList).deg_le u (by rw [hcard]; exact hu)

lemma eval_codeSym (T : Fin s → Finset (Fin M)) (t : ℕ) (V : Finset (Fin M)) :
    (codeSym T t).eval V = (Nat.choose (codeWeight T V) t : ZMod 2) := by
  classical
  have hswap : (codeSym T t).eval V
      = ∑ J ∈ powersetCard t (univ : Finset (Fin s)), (prodList T J.toList).eval V := by
    unfold CPoly.eval codeSym
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ J : Finset (Fin s), (prodList T J.toList).eval V
      = ∏ i ∈ J, (if i ∈ codeSupp T V then (1 : ZMod 2) else 0) := by
    intro J
    rw [eval_prodList, Finset.prod_map_toList]
    apply Finset.prod_congr rfl
    intro i _
    rw [natCast_zmod2_eq_boole]
    simp [codeSupp]
  simp_rw [hterm]
  rw [sum_prod_boole_eq_choose, codeWeight]

def factor2 (T : Fin s → Finset (Fin M)) (j : ℕ) : CPoly (ZMod 2) M (2 ^ j) :=
  CPoly.oneMinus (codeSym T (2 ^ j))

lemma eval_factor2 (T : Fin s → Finset (Fin M)) (j : ℕ) (V : Finset (Fin M)) :
    (factor2 T j).eval V = 1 - ((codeWeight T V / 2 ^ j) % 2 : ℕ) := by
  rw [factor2, CPoly.eval_oneMinus, eval_codeSym, choose_digit_zmod]

def prodFactors2 (T : Fin s → Finset (Fin M)) : ∀ k, CPoly (ZMod 2) M (2 ^ k - 1)
  | 0 => CPoly.const 1
  | k + 1 => ((prodFactors2 T k).mul (factor2 T k)).cast (deg_succ_two k)

lemma eval_prodFactors2_bit (T : Fin s → Finset (Fin M)) (V : Finset (Fin M)) :
    ∀ k, ((prodFactors2 T k).eval V = 0 ∨ (prodFactors2 T k).eval V = 1) ∧
      ((prodFactors2 T k).eval V = 1 ↔ ∀ j, j < k → (codeWeight T V / 2 ^ j) % 2 = 0) := by
  intro k
  induction k with
  | zero => simp [prodFactors2, CPoly.eval_const]
  | succ k ih =>
    have hrec : prodFactors2 T (k + 1) =
        ((prodFactors2 T k).mul (factor2 T k)).cast (deg_succ_two k) := rfl
    have hfacbit : ((factor2 T k).eval V = 0 ∨ (factor2 T k).eval V = 1) ∧
        ((factor2 T k).eval V = 1 ↔ (codeWeight T V / 2 ^ k) % 2 = 0) := by
      rw [eval_factor2]
      have hlt : (codeWeight T V / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : (codeWeight T V / 2 ^ k) % 2 <;> decide
    rw [hrec, CPoly.eval_cast, CPoly.eval_mul]
    have hmul : ∀ a b : ZMod 2, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ((a * b = 0 ∨ a * b = 1) ∧ (a * b = 1 ↔ a = 1 ∧ b = 1)) := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hcomb := hmul _ _ ih.1 hfacbit.1
    refine ⟨hcomb.1, ?_⟩
    rw [hcomb.2, ih.2, hfacbit.2]
    constructor
    · rintro ⟨hall, hlast⟩ j hj
      by_cases hjk : j < k
      · exact hall j hjk
      · have : j = k := by omega
        simpa [this] using hlast
    · intro hall
      exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall k (Nat.lt_succ_self k)⟩

/-- The binary component, before dropping the (zero) constant term. -/
def codeC2 (T : Fin s → Finset (Fin M)) (k : ℕ) : CPoly (ZMod 2) M (2 ^ k - 1) :=
  CPoly.oneMinus (prodFactors2 T k)

lemma eval_codeC2 (T : Fin s → Finset (Fin M)) (k : ℕ) (V : Finset (Fin M)) :
    (codeC2 T k).eval V = 0 ↔ 2 ^ k ∣ codeWeight T V := by
  rw [codeC2, CPoly.eval_oneMinus, dvd_two_pow_iff_digits]
  have hbit := eval_prodFactors2_bit T V k
  have hsub : (1 : ZMod 2) - (prodFactors2 T k).eval V = 0 ↔
      (prodFactors2 T k).eval V = 1 := by
    rcases hbit.1 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsub, hbit.2]

lemma codeC2_const (T : Fin s → Finset (Fin M)) (k : ℕ) : (codeC2 T k).coeff ∅ = 0 := by
  have h := (eval_codeC2 T k ∅).2 (by rw [codeWeight_empty]; exact dvd_zero _)
  simpa [CPoly.eval_empty] using h

/-- Binary component of Theorem A: degree at most `2^k - 1`. -/
def codePoly2 (T : Fin s → Finset (Fin M)) (k : ℕ) : Poly (ZMod 2) (Fin M) (2 ^ k - 1) :=
  (codeC2 T k).toPoly (codeC2_const T k)

theorem eval_codePoly2 (T : Fin s → Finset (Fin M)) (k : ℕ) (V : Finset (Fin M)) :
    eval (codePoly2 T k) V = 0 ↔ 2 ^ k ∣ codeWeight T V := by
  rw [codePoly2, CPoly.eval_toPoly]
  exact eval_codeC2 T k V

/-! ### Ternary half: combinations of few characters -/

/-- The character `χ_u(V) = (-1)^{∑_{a ∈ V} u_a}` of `F_2^M`, with values in `ZMod 3`. -/
def chi (u : Fin M → ZMod 2) (V : Finset (Fin M)) : ZMod 3 :=
  if (∑ a ∈ V, u a) = 0 then 1 else -1

lemma chi_zero (V : Finset (Fin M)) : chi (0 : Fin M → ZMod 2) V = 1 := by
  simp [chi]

lemma chi_add (u v : Fin M → ZMod 2) (V : Finset (Fin M)) :
    chi (u + v) V = chi u V * chi v V := by
  unfold chi
  rw [show (∑ a ∈ V, (u + v) a) = (∑ a ∈ V, u a) + ∑ a ∈ V, v a by
    simp [Finset.sum_add_distrib]]
  generalize (∑ a ∈ V, u a) = x
  generalize (∑ a ∈ V, v a) = y
  revert x y; decide

/-- `f` is an `F_3`-linear combination of the characters `χ_u`, `u ∈ U`. -/
def CharComb (U : Finset (Fin M → ZMod 2)) (f : Finset (Fin M) → ZMod 3) : Prop :=
  ∃ c : (Fin M → ZMod 2) → ZMod 3, ∀ V, f V = ∑ u ∈ U, c u * chi u V

lemma CharComb.mono {U U' : Finset (Fin M → ZMod 2)} (hUU : U ⊆ U')
    {f : Finset (Fin M) → ZMod 3} (hf : CharComb U f) : CharComb U' f := by
  classical
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun u => if u ∈ U then c u else 0, fun V => ?_⟩
  rw [hc V]
  symm
  rw [← Finset.sum_subset hUU]
  · apply Finset.sum_congr rfl
    intro u hu
    simp [hu]
  · intro u _ hu
    simp [hu]

lemma CharComb.add {U : Finset (Fin M → ZMod 2)} {f g : Finset (Fin M) → ZMod 3}
    (hf : CharComb U f) (hg : CharComb U g) : CharComb U (fun V => f V + g V) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun u => c u + d u, fun V => ?_⟩
  show f V + g V = ∑ u ∈ U, (c u + d u) * chi u V
  rw [hc V, hd V, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

lemma CharComb.smul {U : Finset (Fin M → ZMod 2)} {f : Finset (Fin M) → ZMod 3}
    (a : ZMod 3) (hf : CharComb U f) : CharComb U (fun V => a * f V) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun u => a * c u, fun V => ?_⟩
  show a * f V = ∑ u ∈ U, (a * c u) * chi u V
  rw [hc V, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

lemma CharComb.zero (U : Finset (Fin M → ZMod 2)) : CharComb U (fun _ => 0) :=
  ⟨fun _ => 0, fun V => by simp⟩

lemma CharComb.sum {ι : Type} (S : Finset ι) {U : Finset (Fin M → ZMod 2)}
    {f : ι → Finset (Fin M) → ZMod 3} (hf : ∀ x ∈ S, CharComb U (f x)) :
    CharComb U (fun V => ∑ x ∈ S, f x V) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CharComb.zero U
  | insert x S hx ih =>
    have h1 := hf x (mem_insert_self x S)
    have h2 := ih (fun y hy => hf y (mem_insert_of_mem hy))
    have := h1.add h2
    simpa [Finset.sum_insert hx] using this

lemma CharComb.mul {U U' : Finset (Fin M → ZMod 2)} {f g : Finset (Fin M) → ZMod 3}
    (hf : CharComb U f) (hg : CharComb U' g) :
    CharComb ((U ×ˢ U').image (fun p => p.1 + p.2)) (fun V => f V * g V) := by
  classical
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun w => ∑ p ∈ (U ×ˢ U').filter (fun p => p.1 + p.2 = w), c p.1 * d p.2,
    fun V => ?_⟩
  show f V * g V = _
  rw [hc V, hd V, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_image']
  intro p _
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with h
  · rw [← h, chi_add]
    ring
  · rfl

/-- The character vector `T_J = ∑_{i ∈ J} 1_{T i}`. -/
def colSum (T : Fin s → Finset (Fin M)) (J : Finset (Fin s)) : Fin M → ZMod 2 :=
  ∑ i ∈ J, fun a => if a ∈ T i then 1 else 0

/-- Index sets of size at most `D`. -/
def smallSets (s D : ℕ) : Finset (Finset (Fin s)) :=
  (univ : Finset (Fin s)).powerset.filter (fun J => J.card ≤ D)

/-- The characters `χ_{T_J}` with `|J| ≤ D`. -/
def charFamily (T : Fin s → Finset (Fin M)) (D : ℕ) : Finset (Fin M → ZMod 2) :=
  (smallSets s D).image (colSum T)

lemma card_smallSets (s D : ℕ) :
    (smallSets s D).card = ∑ j ∈ range (D + 1), Nat.choose s j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun J => J.card) (t := range (D + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have : (smallSets s D).filter (fun J => J.card = j) = powersetCard j univ := by
      ext J
      simp only [smallSets, mem_filter, mem_powerset, subset_univ, true_and,
        mem_powersetCard]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  · intro J hJ
    unfold smallSets at hJ
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hJ).2)

/-- At most `∑_{j ≤ D} C(s, j)` characters. -/
theorem card_charFamily_le (T : Fin s → Finset (Fin M)) (D : ℕ) :
    (charFamily T D).card ≤ ∑ j ∈ range (D + 1), Nat.choose s j := by
  rw [← card_smallSets]
  exact Finset.card_image_le

lemma charFamily_mono (T : Fin s → Finset (Fin M)) {D D' : ℕ} (h : D ≤ D') :
    charFamily T D ⊆ charFamily T D' := by
  intro u hu
  simp only [charFamily, mem_image, smallSets, mem_filter] at hu ⊢
  obtain ⟨J, ⟨hJ1, hJ2⟩, rfl⟩ := hu
  exact ⟨J, ⟨hJ1, le_trans hJ2 h⟩, rfl⟩

lemma sum_symmDiff_char2 {ι : Type} [DecidableEq ι] (g : ι → (Fin M → ZMod 2))
    (J K : Finset ι) : (∑ i ∈ J, g i) + ∑ i ∈ K, g i = ∑ i ∈ symmDiff J K, g i := by
  rw [← Finset.sum_union_inter]
  have hsplit : J ∪ K = symmDiff J K ∪ (J ∩ K) := (symmDiff_sup_inf J K).symm
  rw [hsplit, Finset.sum_union (disjoint_symmDiff_inf J K), add_assoc]
  have h2 : ∀ x : Fin M → ZMod 2, x + x = 0 := fun x => by
    funext a
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize x a = y
    revert y
    decide
  rw [h2, add_zero]

lemma colSum_symmDiff (T : Fin s → Finset (Fin M)) (J K : Finset (Fin s)) :
    colSum T J + colSum T K = colSum T (symmDiff J K) :=
  sum_symmDiff_char2 _ J K

lemma charFamily_mul (T : Fin s → Finset (Fin M)) (D1 D2 : ℕ) :
    ((charFamily T D1 ×ˢ charFamily T D2).image (fun p => p.1 + p.2))
      ⊆ charFamily T (D1 + D2) := by
  classical
  intro w hw
  simp only [mem_image, mem_product, charFamily, smallSets, mem_filter, mem_powerset,
    subset_univ, true_and] at hw ⊢
  obtain ⟨⟨u, v⟩, ⟨⟨J, hJ, rfl⟩, ⟨K, hK, rfl⟩⟩, rfl⟩ := hw
  refine ⟨symmDiff J K, ?_, (colSum_symmDiff T J K).symm⟩
  calc (symmDiff J K).card ≤ (J ∪ K).card := card_le_card Finset.symmDiff_subset_union
    _ ≤ J.card + K.card := card_union_le J K
    _ ≤ D1 + D2 := Nat.add_le_add hJ hK

lemma CharComb.mul_family (T : Fin s → Finset (Fin M)) {D1 D2 : ℕ}
    {f g : Finset (Fin M) → ZMod 3}
    (hf : CharComb (charFamily T D1) f) (hg : CharComb (charFamily T D2) g) :
    CharComb (charFamily T (D1 + D2)) (fun V => f V * g V) :=
  (hf.mul hg).mono (charFamily_mul T D1 D2)

/-- Ternary indicator of the `i`-th codeword bit. -/
def ybit (T : Fin s → Finset (Fin M)) (i : Fin s) (V : Finset (Fin M)) : ZMod 3 :=
  if i ∈ codeSupp T V then 1 else 0

lemma chi_colSum_single (T : Fin s → Finset (Fin M)) (i : Fin s) (V : Finset (Fin M)) :
    chi (colSum T {i}) V = if i ∈ codeSupp T V then -1 else 1 := by
  classical
  unfold chi colSum
  rw [Finset.sum_singleton]
  have hsum : (∑ a ∈ V, (if a ∈ T i then (1 : ZMod 2) else 0)) = ((T i ∩ V).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext a; simp [and_comm]
  rw [hsum, natCast_zmod2_eq_boole]
  simp only [codeSupp, mem_filter, mem_univ, true_and]
  by_cases h : (T i ∩ V).card % 2 = 1
  · rw [if_pos h, if_pos h, if_neg (by decide)]
  · rw [if_neg h, if_neg h, if_pos rfl]

lemma charComb_ybit (T : Fin s → Finset (Fin M)) (i : Fin s) :
    CharComb (charFamily T 1) (ybit T i) := by
  classical
  have h0 : (0 : Fin M → ZMod 2) ∈ charFamily T 1 := by
    simp only [charFamily, mem_image, smallSets, mem_filter, mem_powerset, subset_univ,
      true_and]
    exact ⟨∅, by simp, by simp [colSum]⟩
  have h1 : colSum T {i} ∈ charFamily T 1 := by
    simp only [charFamily, mem_image, smallSets, mem_filter, mem_powerset, subset_univ,
      true_and]
    exact ⟨{i}, by simp, rfl⟩
  by_cases h01 : colSum T {i} = 0
  · -- degenerate column with even intersections everywhere: the bit is identically 0
    refine ⟨fun _ => 0, fun V => ?_⟩
    have := chi_colSum_single T i V
    rw [h01, chi_zero] at this
    simp only [ybit, Finset.sum_const_zero, zero_mul]
    split_ifs at this ⊢ with h
    · exact absurd this (by decide)
    · rfl
  · refine ⟨fun u => if u = colSum T {i} then 1 else if u = 0 then -1 else 0, fun V => ?_⟩
    rw [← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨Ne.symm h01, h0⟩)]
    rw [Finset.sum_eq_zero]
    · rw [chi_colSum_single, chi_zero]
      by_cases hb : i ∈ codeSupp T V <;> simp [ybit, hb, Ne.symm h01]
      all_goals decide
    · intro u hu
      simp only [mem_erase] at hu
      simp [hu.1, hu.2.1]

lemma charComb_one (T : Fin s → Finset (Fin M)) (D : ℕ) :
    CharComb (charFamily T D) (fun _ => 1) := by
  classical
  have h0 : (0 : Fin M → ZMod 2) ∈ charFamily T D := by
    simp only [charFamily, mem_image, smallSets, mem_filter, mem_powerset, subset_univ,
      true_and]
    exact ⟨∅, by simp, by simp [colSum]⟩
  refine ⟨fun u => if u = 0 then 1 else 0, fun V => ?_⟩
  show (1 : ZMod 3) = ∑ u ∈ charFamily T D, (if u = 0 then (1 : ZMod 3) else 0) * chi u V
  simp [h0, chi_zero]

lemma charComb_prod (T : Fin s → Finset (Fin M)) (J : Finset (Fin s)) :
    CharComb (charFamily T J.card) (fun V => ∏ i ∈ J, ybit T i V) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using charComb_one T 0
  | insert i J hi ih =>
    have := CharComb.mul_family T (charComb_ybit T i) ih
    rw [Finset.card_insert_of_notMem hi, Nat.add_comm]
    simpa [Finset.prod_insert hi] using this

/-- `e_t` of the codeword over `ZMod 3`. -/
def codeSym3 (T : Fin s → Finset (Fin M)) (t : ℕ) (V : Finset (Fin M)) : ZMod 3 :=
  ∑ J ∈ powersetCard t (univ : Finset (Fin s)), ∏ i ∈ J, ybit T i V

lemma codeSym3_eq (T : Fin s → Finset (Fin M)) (t : ℕ) (V : Finset (Fin M)) :
    codeSym3 T t V = (Nat.choose (codeWeight T V) t : ZMod 3) := by
  unfold codeSym3 ybit
  rw [sum_prod_boole_eq_choose, codeWeight]

lemma charComb_codeSym3 (T : Fin s → Finset (Fin M)) (t : ℕ) :
    CharComb (charFamily T t) (codeSym3 T t) := by
  apply CharComb.sum
  intro J hJ
  have := charComb_prod T J
  rwa [(mem_powersetCard.mp hJ).2] at this

def factor3 (T : Fin s → Finset (Fin M)) (j : ℕ) (V : Finset (Fin M)) : ZMod 3 :=
  1 - codeSym3 T (3 ^ j) V * codeSym3 T (3 ^ j) V

lemma charComb_factor3 (T : Fin s → Finset (Fin M)) (j : ℕ) :
    CharComb (charFamily T (2 * 3 ^ j)) (factor3 T j) := by
  have hsq := CharComb.mul_family T (charComb_codeSym3 T (3 ^ j)) (charComb_codeSym3 T (3 ^ j))
  rw [← Nat.two_mul] at hsq
  have := (charComb_one T (2 * 3 ^ j)).add (hsq.smul (-1))
  refine ⟨this.choose, fun V => ?_⟩
  rw [← this.choose_spec V, factor3]
  ring

def codeB3 (T : Fin s → Finset (Fin M)) : ℕ → Finset (Fin M) → ZMod 3
  | 0 => fun _ => 1
  | k + 1 => fun V => codeB3 T k V * factor3 T k V

lemma charComb_codeB3 (T : Fin s → Finset (Fin M)) :
    ∀ k, CharComb (charFamily T (3 ^ k - 1)) (codeB3 T k)
  | 0 => by simpa [codeB3] using charComb_one T 0
  | k + 1 => by
      have := CharComb.mul_family T (charComb_codeB3 T k) (charComb_factor3 T k)
      rw [deg_succ_three k] at this
      exact this

lemma eval_codeB3_bit (T : Fin s → Finset (Fin M)) (V : Finset (Fin M)) :
    ∀ k, (codeB3 T k V = 0 ∨ codeB3 T k V = 1) ∧
      (codeB3 T k V = 1 ↔ ∀ j, j < k → (codeWeight T V / 3 ^ j) % 3 = 0) := by
  intro k
  induction k with
  | zero => simp [codeB3]
  | succ k ih =>
    have hfacbit : (factor3 T k V = 0 ∨ factor3 T k V = 1) ∧
        (factor3 T k V = 1 ↔ (codeWeight T V / 3 ^ k) % 3 = 0) := by
      rw [factor3, codeSym3_eq, choose_digit_zmod]
      have hlt : (codeWeight T V / 3 ^ k) % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases h : (codeWeight T V / 3 ^ k) % 3 <;> decide
    have hmul : ∀ a b : ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ((a * b = 0 ∨ a * b = 1) ∧ (a * b = 1 ↔ a = 1 ∧ b = 1)) := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hcomb := hmul _ _ ih.1 hfacbit.1
    show (codeB3 T k V * factor3 T k V = 0 ∨ codeB3 T k V * factor3 T k V = 1) ∧
      (codeB3 T k V * factor3 T k V = 1 ↔ _)
    refine ⟨hcomb.1, ?_⟩
    rw [hcomb.2, ih.2, hfacbit.2]
    constructor
    · rintro ⟨hall, hlast⟩ j hj
      by_cases hjk : j < k
      · exact hall j hjk
      · have : j = k := by omega
        simpa [this] using hlast
    · intro hall
      exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall k (Nat.lt_succ_self k)⟩

theorem codeB3_eq_zero_iff (T : Fin s → Finset (Fin M)) (r : ℕ) (V : Finset (Fin M)) :
    codeB3 T r V = 0 ↔ ¬ 3 ^ r ∣ codeWeight T V := by
  rw [dvd_three_pow_iff_digits]
  have hbit := eval_codeB3_bit T V r
  rw [← hbit.2]
  rcases hbit.1 with h | h <;> simp [h]

theorem codeB3_empty (T : Fin s → Finset (Fin M)) (r : ℕ) : codeB3 T r ∅ = 1 := by
  have hbit := eval_codeB3_bit T ∅ r
  rw [hbit.2]
  intro j _
  simp [codeWeight_empty]

/-! ### Theorem A -/

/-- **Theorem A.** If no nonempty `V` has codeword weight divisible by
`2^k * 3^r`, then the binary polynomial `codePoly2 T k` of degree at most
`2^k - 1` and the ternary function `codeB3 T r` satisfy: `codeB3 T r ∅ = 1`,
`codeB3 T r` vanishes on every nonempty zero of `codePoly2 T k`, and
`codeB3 T r` is an `F_3`-combination of the characters in `charFamily T (3^r - 1)`,
of which there are at most `∑_{j ≤ 3^r - 1} C(s, j)` (`card_charFamily_le`). -/
theorem theoremA (T : Fin s → Finset (Fin M)) (k r : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    CharComb (charFamily T (3 ^ r - 1)) (codeB3 T r) ∧ codeB3 T r ∅ = 1 ∧
      ∀ V : Finset (Fin M), V.Nonempty → eval (codePoly2 T k) V = 0 → codeB3 T r V = 0 := by
  refine ⟨charComb_codeB3 T r, codeB3_empty T r, fun V hV hq => ?_⟩
  rw [codeB3_eq_zero_iff]
  intro h3
  have h2 := (eval_codePoly2 T k V).1 hq
  exact hT V hV (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow k r (by decide : Nat.Coprime 2 3)) h2 h3)


/-- **Theorem A, packaged.**  If no nonzero `V` has codeword weight divisible by
`2^k·3^r`, then there is a degree-`(2^k-1)` polynomial `q = codePoly2 T k` over `F₂` and a
function `b = codeB3 T r` with `b(∅) = 1`, `b = 0` on `Z(q) ∖ {∅}`, and `b` a combination of
at most `∑_{j < 3^r} C(s, j)` characters `chi u` over `F₃`. -/
theorem theoremA_sparse (T : Fin s → Finset (Fin M)) (k r : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    ∃ U : Finset (Fin M → ZMod 2), U.card ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j ∧
      CharComb U (codeB3 T r) ∧ codeB3 T r ∅ = 1 ∧
      ∀ V : Finset (Fin M), V.Nonempty → eval (codePoly2 T k) V = 0 → codeB3 T r V = 0 := by
  obtain ⟨h1, h2, h3⟩ := theoremA T k r hT
  refine ⟨charFamily T (3 ^ r - 1), ?_, h1, h2, h3⟩
  have := card_charFamily_le T (3 ^ r - 1)
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at this

end

end CodeWeight
end Mod6Statements
