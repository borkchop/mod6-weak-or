import Mod6WeakOR.QuadBlocks
import Mod6WeakOR.WittIsotropic

open Finset
open scoped symmDiff

namespace Mod6Statements.Design

/-! # Polar rank 2, column alignment

A quadratic of polar rank at most `2` has the shape `L·R + S`. On the
common kernel of `L` and `R` the form is linear, so the interesting
normal form is

```
orTwo L R x = L x * R x + L x + R x,
```

which is `0` exactly on `ker L ∩ ker R`. Its ternary gate degree is the
minimum, over cosets of the row space, of the heaviest character. With
column classes of sizes `a, b, c` that degree is `⌈(a+b+c)/2⌉`, plus one
when exactly two of those sizes are odd.

`orTwo_gate` and `orTwo_degree_ge` show that this degree is exact.
`orTwo_gate_iff` compares it with `gateBudget`: the form admits a gate of
degree `≤ gateBudget N` if and only if it is not `orTwoBad`. The bad case
is no zero column, exactly two odd classes, and `4 ∣ N`, and then the
degree is exactly `gateBudget N + 1`.

`hot_orTwo_degree` is the witness: `hotLeft` and `hotRight` omit `e₁` and
`e₀` and contain every later coordinate. For every `N ≥ 4` with `4 ∣ N`
(including 12, 16, 20, 24, 28 and 32) the form has polar rank 2, takes the
value `1` on every basis vector, and is costly.

`S ∈ span {L, R}` reduces to a product `L·R`, an affine product `L·(R+1)`,
or `orTwo`. The first two are gated by one parity gate, with no column
hypothesis. A positive derivative that is linear, one of those products, or
an `orTwo` outside `orTwoBad` feeds `gated_weakOR`: `span_rank_two_weakOR`
gives `N ≤ 8k + 3` with no factor `2 ^ d`. An arbitrary extra parity plus
`orTwo` is gated whenever the two degrees sum to at most `gateBudget N`.

Still open: an all-hot `L·R + S` whose linear term lies outside
`span {L, R}` when those two degrees overshoot the budget by one, and every
quadratic of polar rank exactly 4. Polar rank at most 4 is not gated by the
rank bound alone, because this rank-2 witness is already costly and has no
zero column.
-/

variable {N : ℕ}

def orTwo (L R : Form N) (x : Point N) : ZMod 2 :=
  L x * R x + L x + R x

def columnOdd (L R : Form N) : ℕ :=
  (jointBits L R 1 0).card % 2 + (jointBits L R 0 1).card % 2 +
    (jointBits L R 1 1).card % 2

/-- No zero column, exactly two odd classes, and `4 ∣ N`. -/
def orTwoBad (L R : Form N) : Prop :=
  (jointBits L R 0 0).card = 0 ∧ columnOdd L R = 2 ∧ 4 ∣ N

def orTwoDeg (L R : Form N) : ℕ :=
  let M := N - (jointBits L R 0 0).card
  (M + 1) / 2 + if columnOdd L R = 2 then 1 else 0

def orTarget (a b c : ℕ) : ℕ :=
  (a + b + c + 1) / 2 + if a % 2 + b % 2 + c % 2 = 2 then 1 else 0

lemma orTwo_eq_zero_iff (L R : Form N) (x : Point N) :
    orTwo L R x = 0 ↔ L x = 0 ∧ R x = 0 := by
  rcases zmod2_cases (L x) with hL | hL <;>
  rcases zmod2_cases (R x) with hR | hR <;>
  simp [orTwo, hL, hR] <;>
  decide

lemma orTwo_zero (L R : Form N) : orTwo L R 0 = 0 := by
  simp [orTwo]

lemma columns_card (L R : Form N) :
    (jointBits L R 1 0).card + (jointBits L R 0 1).card +
      (jointBits L R 1 1).card + (jointBits L R 0 0).card = N := by
  classical
  simp only [jointBits, card_filter, ← sum_add_distrib]
  conv_rhs => rw [show N = ∑ _ : Fin N, (1 : ℕ) by simp]
  refine sum_congr rfl fun j _ => ?_
  rcases zmod2_cases (L (Pi.single j 1)) with hL | hL <;>
  rcases zmod2_cases (R (Pi.single j 1)) with hR | hR <;>
  simp [hL, hR]

lemma joint_disjoint (L R : Form N) {a b a' b' : ZMod 2} (h : (a, b) ≠ (a', b')) :
    Disjoint (jointBits L R a b) (jointBits L R a' b') := by
  classical
  rw [disjoint_left]
  intro i hi hj
  apply h
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  exact Prod.ext (hi'.1.symm.trans hj'.1) (hi'.2.symm.trans hj'.2)

lemma canon_le (a b c : ℕ) :
    a / 2 + b / 2 + c / 2 ≤ orTarget a b c ∧
    (a - a / 2) + b / 2 + (c - c / 2) ≤ orTarget a b c ∧
    a / 2 + (b - b / 2) + (c - c / 2) ≤ orTarget a b c ∧
    (a - a / 2) + (b - b / 2) + c / 2 ≤ orTarget a b c := by
  have hdiv : (a + b + c + 1) / 2 =
      a / 2 + b / 2 + c / 2 + (a % 2 + b % 2 + c % 2 + 1) / 2 := by
    have hM : a + b + c + 1 =
        2 * (a / 2 + b / 2 + c / 2) + (a % 2 + b % 2 + c % 2 + 1) := by
      have ha := Nat.div_add_mod a 2
      have hb := Nat.div_add_mod b 2
      have hc := Nat.div_add_mod c 2
      omega
    rw [hM, Nat.mul_add_div (by decide : 0 < 2)]
  have ha_sub : a - a / 2 = a / 2 + a % 2 := by
    have := Nat.div_add_mod a 2; omega
  have hb_sub : b - b / 2 = b / 2 + b % 2 := by
    have := Nat.div_add_mod b 2; omega
  have hc_sub : c - c / 2 = c / 2 + c % 2 := by
    have := Nat.div_add_mod c 2; omega
  repeat rw [orTarget, hdiv, ha_sub, hb_sub, hc_sub]
  rcases Nat.mod_two_eq_zero_or_one a with hA | hA <;>
  rcases Nat.mod_two_eq_zero_or_one b with hB | hB <;>
  rcases Nat.mod_two_eq_zero_or_one c with hC | hC <;>
  simp only [hA, hB, hC, ite_true] <;>
  first
    | rw [show (0 + 0 + 0 + 1) / 2 = 0 by decide]; omega
    | rw [show (0 + 0 + 1 + 1) / 2 = 1 by decide]; omega
    | rw [show (0 + 1 + 0 + 1) / 2 = 1 by decide]; omega
    | rw [show (0 + 1 + 1 + 1) / 2 = 1 by decide]; omega
    | rw [show (1 + 0 + 0 + 1) / 2 = 1 by decide]; omega
    | rw [show (1 + 0 + 1 + 1) / 2 = 1 by decide]; omega
    | rw [show (1 + 1 + 0 + 1) / 2 = 1 by decide]; omega
    | rw [show (1 + 1 + 1 + 1) / 2 = 2 by decide]; omega

lemma coset_sum (a b c k m n : ℕ) (hk : k ≤ a) (hm : m ≤ b) (hn : n ≤ c) :
    (k + m + n) + ((a - k) + m + (c - n)) + (k + (b - m) + (c - n)) +
      ((a - k) + (b - m) + n) = 2 * (a + b + c) := by
  omega

/-- Every coset of a two-dimensional row space has a vector at least as heavy
as `orTarget`. -/
lemma coset_ge (a b c k m n : ℕ) (hk : k ≤ a) (hm : m ≤ b) (hn : n ≤ c) :
    orTarget a b c ≤
      max (k + m + n)
        (max ((a - k) + m + (c - n))
          (max (k + (b - m) + (c - n)) ((a - k) + (b - m) + n))) := by
  classical
  let W0 := k + m + n
  let W1 := (a - k) + m + (c - n)
  let W2 := k + (b - m) + (c - n)
  let W3 := (a - k) + (b - m) + n
  let M := a + b + c
  let mx := max W0 (max W1 (max W2 W3))
  have hsum : W0 + W1 + W2 + W3 = 2 * M := by
    simpa [W0, W1, W2, W3, M] using coset_sum a b c k m n hk hm hn
  have h0 : W0 ≤ mx := le_max_left _ _
  have h1 : W1 ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : W2 ≤ mx :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h3 : W3 ≤ mx :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hbase : (M + 1) / 2 ≤ mx := by
    have hdiv : 2 * ((M + 1) / 2) ≤ M + 1 := by
      have := Nat.div_add_mod (M + 1) 2
      omega
    have h2m : 2 * mx ≥ M := by
      have h4 : W0 + W1 + W2 + W3 ≤ 4 * mx := by omega
      omega
    by_cases hge : (M + 1) / 2 ≤ mx
    · exact hge
    · have hlt : mx + 1 ≤ (M + 1) / 2 := by
        have := Nat.lt_of_not_ge hge
        omega
      have hmul : 2 * (mx + 1) ≤ 2 * ((M + 1) / 2) := Nat.mul_le_mul_left 2 hlt
      omega
  by_cases hodd : a % 2 + b % 2 + c % 2 = 2
  · have hMeven : M % 2 = 0 := by
      have ha := Nat.div_add_mod a 2
      have hb := Nat.div_add_mod b 2
      have hc := Nat.div_add_mod c 2
      simp only [M]
      omega
    have hhalf : (M + 1) / 2 = M / 2 := by
      have := Nat.div_add_mod (M + 1) 2
      omega
    have hneed : M / 2 + 1 ≤ mx := by
      by_cases hge : M / 2 + 1 ≤ mx
      · exact hge
      · have hle : mx ≤ M / 2 := by omega
        have e0 : W0 = M / 2 := by omega
        have e1 : W1 = M / 2 := by omega
        have e2 : W2 = M / 2 := by omega
        have e3 : W3 = M / 2 := by omega
        have hAC : a + c = 2 * (k + n) := by
          simp only [W0, W1] at e0 e1
          omega
        have hAB : a + b = 2 * (k + m) := by
          simp only [W0, W3] at e0 e3
          omega
        have hBC : b + c = 2 * (m + n) := by
          simp only [W0, W2] at e0 e2
          omega
        have hmod (t : ℕ) : (2 * t) % 2 = 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp only [ha, hb, hc] at hodd <;>
        first
          | exact absurd hodd (by decide)
          | have hparity : (a + c) % 2 = 1 := by omega
            rw [hAC] at hparity
            rw [hmod (k + n)] at hparity
            exact absurd hparity (by decide)
          | have hparity : (a + b) % 2 = 1 := by omega
            rw [hAB] at hparity
            rw [hmod (k + m)] at hparity
            exact absurd hparity (by decide)
          | have hparity : (b + c) % 2 = 1 := by omega
            rw [hBC] at hparity
            rw [hmod (m + n)] at hparity
            exact absurd hparity (by decide)
    change orTarget a b c ≤ mx
    rw [orTarget, if_pos hodd, hhalf]
    exact hneed
  · simpa [orTarget, hodd, mx] using hbase

lemma orTwoDeg_target (L R : Form N) :
    orTwoDeg L R =
      orTarget (jointBits L R 1 0).card (jointBits L R 0 1).card
        (jointBits L R 1 1).card := by
  have hcard := columns_card L R
  unfold orTwoDeg orTarget columnOdd
  have hM : N - (jointBits L R 0 0).card =
      (jointBits L R 1 0).card + (jointBits L R 0 1).card + (jointBits L R 1 1).card := by
    omega
  rw [hM]

/-! ### Characters -/

lemma two_pow_ne_zero_mod3 (n : ℕ) : (2 : ZMod 3) ^ n ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    exact mul_ne_zero ih (by decide : (2 : ZMod 3) ≠ 0)

lemma signSum_sq (T : Idx N) (x : Point N) : signSum T x * signSum T x = 1 := by
  simp only [signSum]
  split_ifs <;> decide

lemma sign_of_sum (p q : ZMod 2) :
    (if p + q = 0 then (1 : ZMod 3) else -1) =
      (if p = 0 then 1 else -1) * (if q = 0 then 1 else -1) := by
  revert p q
  decide

lemma signSum_add (T : Idx N) (x y : Point N) :
    signSum T (x + y) = signSum T x * signSum T y := by
  classical
  have hsum : ∑ i ∈ T, (x + y) i = (∑ i ∈ T, x i) + ∑ i ∈ T, y i := by
    simp [Pi.add_apply, sum_add_distrib]
  simp only [signSum, hsum, sign_of_sum]

lemma signSum_zero (T : Idx N) : signSum T (0 : Point N) = 1 := by
  simp [signSum]

lemma signSum_eq_prod (T : Idx N) (x : Point N) :
    signSum T x = ∏ i ∈ T, (if x i = 0 then (1 : ZMod 3) else -1) := by
  classical
  induction T using Finset.induction with
  | empty => simp [signSum]
  | @insert i T hi ih =>
    rw [prod_insert hi]
    have hsum : ∑ j ∈ insert i T, x j = x i + ∑ j ∈ T, x j := by
      rw [sum_insert hi]
    simp only [signSum, hsum, sign_of_sum]
    rw [← ih]
    rfl

lemma powerset_univ_eq :
    ((univ : Finset (Fin N)).powerset : Finset (Finset (Fin N))) = univ := by
  ext T
  simp

lemma sum_powerset_prod {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ZMod 3) :
    ∑ T ∈ s.powerset, ∏ i ∈ T, a i = ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hdis : Disjoint s.powerset (s.powerset.image (insert i)) := by
      rw [disjoint_left]
      intro T hT hT'
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hT'
      exact hi ((mem_powerset.mp hT) (mem_insert_self i U))
    have hinj : Set.InjOn (insert i) (s.powerset : Set (Finset α)) := by
      intro U hU V hV h
      have hiU : i ∉ U := fun hiU => hi ((mem_powerset.mp hU) hiU)
      have hiV : i ∉ V := fun hiV => hi ((mem_powerset.mp hV) hiV)
      have h' := congrArg (fun t : Finset α => Finset.erase t i) h
      rw [Finset.erase_insert hiU, Finset.erase_insert hiV] at h'
      exact h'
    rw [powerset_insert, sum_union hdis, prod_insert hi, ih]
    have himage :
        ∑ T ∈ s.powerset.image (insert i), ∏ j ∈ T, a j =
          a i * ∑ U ∈ s.powerset, ∏ j ∈ U, a j := by
      rw [sum_image hinj]
      have hstep : ∑ U ∈ s.powerset, ∏ j ∈ insert i U, a j =
          ∑ U ∈ s.powerset, a i * ∏ j ∈ U, a j := by
        apply Finset.sum_congr rfl
        intro U hU
        have hiU : i ∉ U := fun hiU => hi ((mem_powerset.mp hU) hiU)
        rw [Finset.prod_insert hiU]
      rw [hstep, ← Finset.mul_sum]
    rw [himage, ih, right_distrib, one_mul, add_comm]

lemma sum_signSum (x : Point N) :
    ∑ T : Finset (Fin N), signSum T x =
      if x = 0 then (2 ^ N : ZMod 3) else 0 := by
  classical
  have hsum :
      ∑ T : Finset (Fin N), signSum T x =
        ∑ T ∈ (univ : Finset (Fin N)).powerset,
          ∏ i ∈ T, (if x i = 0 then (1 : ZMod 3) else -1) := by
    rw [powerset_univ_eq]
    refine Fintype.sum_congr _ _ fun T => signSum_eq_prod T x
  rw [hsum, sum_powerset_prod]
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.zero_apply, ite_true]
    have h2 : (1 : ZMod 3) + 1 = 2 := by decide
    simp only [h2, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hzero : (1 : ZMod 3) + (if x i = 0 then 1 else -1) = 0 := by
      rcases zmod2_cases (x i) with h0 | h1
      · exact (hi h0).elim
      · simp [h1]
    rw [Finset.prod_eq_zero (mem_univ i) hzero]
    simp [hx]

lemma single_add_self (i : Fin N) :
    (Pi.single i (1 : ZMod 2) : Point N) + Pi.single i 1 = 0 := by
  ext j
  by_cases h : j = i
  · simp [h, Pi.single_eq_same]
    decide
  · simp [Pi.single_eq_of_ne h]

lemma signSum_flip (T : Idx N) {i : Fin N} (hi : i ∈ T) (x : Point N) :
    signSum T (x + Pi.single i 1) = - signSum T x := by
  classical
  have hsing : ∑ j ∈ T, (Pi.single i (1 : ZMod 2) : Point N) j = 1 := by
    rw [sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j hj hne
      simp [Pi.single_eq_of_ne hne]
    · exact fun h => (h hi).elim
  have hsum : ∑ j ∈ T, (x + (Pi.single i (1 : ZMod 2) : Point N)) j =
      (∑ j ∈ T, x j) + 1 := by
    simp only [Pi.add_apply, sum_add_distrib, hsing]
  simp only [signSum, hsum]
  have hone : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (∑ j ∈ T, x j) with hs | hs <;> simp [hs, hone]

lemma charSum_flip {i : Fin N} {T : Idx N} (hi : i ∈ T)
    {f : Point N → ZMod 3} (hf : ∀ x, f (x + Pi.single i 1) = f x) :
    ∑ x : Point N, f x * signSum T x = 0 := by
  classical
  let g : Point N → Point N := fun x => x + Pi.single i 1
  have hpair : ∀ x, f x * signSum T x + f (g x) * signSum T (g x) = 0 := by
    intro x
    have hsign := signSum_flip T hi x
    have hf' := hf x
    simp only [g, hf', hsign]
    ring
  have hinv : ∀ x, g (g x) = x := by
    intro x
    simp only [g, add_assoc, single_add_self, add_zero]
  have hne : ∀ x, f x * signSum T x ≠ 0 → g x ≠ x := by
    intro x _ h
    have hi' := congrFun h i
    simp only [g, Pi.add_apply, Pi.single_eq_same] at hi'
    have hi'' : x i + 1 = x i + 0 := by simpa using hi'
    exact one_ne_zero (add_left_cancel hi'')
  simpa using (Finset.sum_involution (s := univ)
    (fun x _ => g x)
    (fun x _ => hpair x)
    (fun x _ hx => hne x hx)
    (fun x _ => mem_univ _)
    (fun x _ => hinv x))

lemma charSum_low {k : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N k)
    {T : Idx N} (hT : k < T.card) :
    ∑ x : Point N, f x * signSum T x = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, hdep⟩ := hf
    have hns : ¬ T ⊆ U := fun hs => by
      have := card_le_card hs
      omega
    obtain ⟨i, hiT, hiU⟩ := not_subset.mp hns
    apply charSum_flip (T := T) (i := i) hiT
    intro x
    apply hdep
    intro t ht
    have htne : t ≠ i := fun h => hiU (h ▸ ht)
    simp [Pi.add_apply, Pi.single_eq_of_ne htne]
  | zero => simp
  | add f g _ _ hf hg =>
    have hsplit : ∀ x, (f + g) x * signSum T x =
        f x * signSum T x + g x * signSum T x := by
      intro x
      simp [Pi.add_apply]
      ring
    simp only [hsplit, sum_add_distrib, hf, hg, add_zero]
  | smul c f _ hf =>
    have hsmul : ∀ x, (c • f) x * signSum T x = c * (f x * signSum T x) := by
      intro x
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hsmul]
    rw [← Finset.mul_sum]
    simp [hf]

def charCoeff (f : Point N → ZMod 3) (T : Idx N) : ZMod 3 :=
  (2 ^ N : ZMod 3)⁻¹ * ∑ x : Point N, f x * signSum T x

lemma point_add_self (x : Point N) : x + x = 0 := by
  ext i
  exact (by decide : ∀ u : ZMod 2, u + u = 0) (x i)

lemma add_eq_zero_iff_eq (x y : Point N) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (y + y) := by rw [point_add_self y, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · intro h
    rw [h, point_add_self]

lemma charCoeff_sum (f : Point N → ZMod 3) (y : Point N) :
    ∑ T : Finset (Fin N), charCoeff f T * signSum T y = f y := by
  classical
  unfold charCoeff
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hterm : ∀ x T, f x * signSum T x * signSum T y = f x * signSum T (x + y) := by
    intro x T
    rw [mul_assoc, ← signSum_add, add_comm x y]
  have hmove :
      ∑ T : Finset (Fin N), (∑ x : Point N, f x * signSum T x) * signSum T y =
        ∑ x : Point N, f x * ∑ T : Finset (Fin N), signSum T (x + y) := by
    have hL :
        ∑ T : Finset (Fin N), (∑ x : Point N, f x * signSum T x) * signSum T y =
          ∑ x : Point N, ∑ T : Finset (Fin N), (f x * signSum T x) * signSum T y := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    have hmid :
        ∑ x ∈ (univ : Finset (Point N)),
            ∑ T : Finset (Fin N), (f x * signSum T x) * signSum T y =
          ∑ x ∈ univ, ∑ T : Finset (Fin N), f x * signSum T (x + y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro T _
      exact hterm x T
    have hR :
        ∑ x : Point N, ∑ T : Finset (Fin N), f x * signSum T (x + y) =
          ∑ x : Point N, f x * ∑ T : Finset (Fin N), signSum T (x + y) := by
      simp_rw [← Finset.mul_sum]
    exact (hL.trans hmid).trans hR
  rw [hmove]
  have hchar : ∀ x, ∑ T : Finset (Fin N), signSum T (x + y) =
      if x = y then (2 ^ N : ZMod 3) else 0 := by
    intro x
    rw [sum_signSum]
    by_cases hxy : x = y
    · have h0 : x + y = 0 := (add_eq_zero_iff_eq x y).2 hxy
      rw [if_pos h0, if_pos hxy]
    · have h0 : x + y ≠ 0 := fun h => hxy ((add_eq_zero_iff_eq x y).1 h)
      rw [if_neg h0, if_neg hxy]
  simp_rw [hchar]
  have hsingle :
      ∑ x : Point N, f x * (if x = y then (2 ^ N : ZMod 3) else 0) =
        f y * (2 ^ N : ZMod 3) := by
    rw [Fintype.sum_eq_single y]
    · simp
    · intro x hx
      simp [hx]
  rw [hsingle]
  have hcancel : (2 : ZMod 3) ^ N ≠ 0 := two_pow_ne_zero_mod3 N
  calc
    (2 ^ N : ZMod 3)⁻¹ * (f y * (2 ^ N : ZMod 3))
        = f y * ((2 ^ N : ZMod 3)⁻¹ * (2 ^ N : ZMod 3)) := by ring
    _ = f y * 1 := by rw [inv_mul_cancel₀ hcancel]
    _ = f y := by rw [mul_one]

lemma charCoeff_low {k : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N k)
    {T : Idx N} (hT : k < T.card) : charCoeff f T = 0 := by
  unfold charCoeff
  rw [charSum_low hf hT, mul_zero]

lemma formRow (L R : Form N) (x : Point N) :
    ∑ i ∈ jointBits L R 1 0 ∪ jointBits L R 1 1, x i = L x := by
  classical
  rw [sum_union (joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1)))]
  symm
  exact joint_eval L R x

lemma formRowR (L R : Form N) (x : Point N) :
    ∑ i ∈ jointBits L R 0 1 ∪ jointBits L R 1 1, x i = R x := by
  classical
  have hswap : jointBits R L 1 0 = jointBits L R 0 1 := by
    ext i; simp [jointBits, and_comm]
  have hswap' : jointBits R L 1 1 = jointBits L R 1 1 := by
    ext i; simp [jointBits, and_comm]
  rw [← hswap, ← hswap']
  exact formRow R L x

lemma formRowS (L R : Form N) (x : Point N) :
    ∑ i ∈ jointBits L R 1 0 ∪ jointBits L R 0 1, x i = L x + R x := by
  classical
  have hdis : Disjoint (jointBits L R 1 0) (jointBits L R 0 1) :=
    joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1))
  rw [sum_union hdis]
  have h10 : (∑ i ∈ jointBits L R 1 0, x i) + ∑ i ∈ jointBits L R 1 1, x i = L x := by
    rw [← sum_union (joint_disjoint L R
      (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1)))]
    exact formRow L R x
  have h01 : (∑ i ∈ jointBits L R 0 1, x i) + ∑ i ∈ jointBits L R 1 1, x i = R x := by
    rw [← sum_union (joint_disjoint L R
      (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 1)))]
    exact formRowR L R x
  have hself : ∀ u : ZMod 2, u + u = 0 := by decide
  have h10' : ∑ i ∈ jointBits L R 1 0, x i =
      L x + ∑ i ∈ jointBits L R 1 1, x i := by
    have h := h10
    have h' := congrArg (fun t => t + ∑ i ∈ jointBits L R 1 1, x i) h
    simpa [add_assoc, hself] using h'
  have h01' : ∑ i ∈ jointBits L R 0 1, x i =
      R x + ∑ i ∈ jointBits L R 1 1, x i := by
    have h := h01
    have h' := congrArg (fun t => t + ∑ i ∈ jointBits L R 1 1, x i) h
    simpa [add_assoc, hself] using h'
  rw [h10', h01']
  have hs := hself (∑ i ∈ jointBits L R 1 1, x i)
  calc
    (L x + ∑ i ∈ jointBits L R 1 1, x i) + (R x + ∑ i ∈ jointBits L R 1 1, x i)
        = L x + R x + ((∑ i ∈ jointBits L R 1 1, x i) + ∑ i ∈ jointBits L R 1 1, x i) := by
          abel_nf
    _ = L x + R x + 0 := by rw [hs]
    _ = L x + R x := by rw [add_zero]

lemma classes_cover (L R : Form N) :
    jointBits L R 1 0 ∪ jointBits L R 0 1 ∪ jointBits L R 1 1 ∪ jointBits L R 0 0 = univ := by
  ext i
  simp only [mem_union, mem_univ, jointBits, mem_filter, true_and]
  rcases zmod2_cases (L (Pi.single i 1)) with hL | hL <;>
  rcases zmod2_cases (R (Pi.single i 1)) with hR | hR <;>
  simp [hL, hR]

lemma sum_partition (f : Fin N → ℕ) (L R : Form N) :
    ∑ i : Fin N, f i =
      ∑ i ∈ jointBits L R 1 0, f i + ∑ i ∈ jointBits L R 0 1, f i +
        ∑ i ∈ jointBits L R 1 1, f i + ∑ i ∈ jointBits L R 0 0, f i := by
  classical
  let A := jointBits L R 1 0
  let B := jointBits L R 0 1
  let C := jointBits L R 1 1
  let Z := jointBits L R 0 0
  have hAB := joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1))
  have hAC := joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1))
  have hAZ := joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 0))
  have hBC := joint_disjoint L R (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 1))
  have hBZ := joint_disjoint L R (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ (0, 0))
  have hCZ := joint_disjoint L R (by decide : ((1, 1) : ZMod 2 × ZMod 2) ≠ (0, 0))
  have hABC : Disjoint (A ∪ B) C := by
    rw [disjoint_union_left]
    exact ⟨hAC, hBC⟩
  have hABCZ : Disjoint (A ∪ B ∪ C) Z := by
    rw [disjoint_union_left]
    refine ⟨?_, hCZ⟩
    rw [disjoint_union_left]
    exact ⟨hAZ, hBZ⟩
  have hcov := classes_cover L R
  calc
    ∑ i : Fin N, f i = ∑ i ∈ A ∪ B ∪ C ∪ Z, f i := by rw [hcov]
    _ = ∑ i ∈ A ∪ B ∪ C, f i + ∑ i ∈ Z, f i := sum_union hABCZ
    _ = (∑ i ∈ A ∪ B, f i + ∑ i ∈ C, f i) + ∑ i ∈ Z, f i := by rw [sum_union hABC]
    _ = ((∑ i ∈ A, f i + ∑ i ∈ B, f i) + ∑ i ∈ C, f i) + ∑ i ∈ Z, f i := by
      rw [sum_union hAB]
    _ = ∑ i ∈ A, f i + ∑ i ∈ B, f i + ∑ i ∈ C, f i + ∑ i ∈ Z, f i := by
      simp only [add_assoc]

lemma sum_mem_count (P V : Finset (Fin N)) :
    ∑ i ∈ P, (if i ∈ V then (1 : ℕ) else 0) = (P ∩ V).card := by
  classical
  rw [sum_ite, card_eq_sum_ones]
  simp [sum_const_zero, add_zero, filter_mem_eq_inter]

lemma sum_miss_count (P V : Finset (Fin N)) :
    ∑ i ∈ P, (if i ∈ V then (0 : ℕ) else 1) = (P \ V).card := by
  classical
  rw [sum_ite, card_eq_sum_ones]
  simp [sum_const_zero, zero_add, filter_mem_eq_inter, sdiff_eq_filter]

lemma inside_sum (P S V : Finset (Fin N)) (hsub : P ⊆ S) :
    ∑ i ∈ P, (if i ∈ V ∆ S then (1 : ℕ) else 0) = (P \ V).card := by
  classical
  have hre : ∑ i ∈ P, (if i ∈ V ∆ S then (1 : ℕ) else 0) =
      ∑ i ∈ P, (if i ∈ V then (0 : ℕ) else 1) := by
    refine sum_congr rfl fun i hi => ?_
    have hiS : i ∈ S := hsub hi
    by_cases hV : i ∈ V <;> simp [mem_symmDiff, hiS, hV]
  rw [hre, sum_miss_count]

lemma outside_sum (P S V : Finset (Fin N)) (hdis : Disjoint P S) :
    ∑ i ∈ P, (if i ∈ V ∆ S then (1 : ℕ) else 0) = (P ∩ V).card := by
  classical
  have hre : ∑ i ∈ P, (if i ∈ V ∆ S then (1 : ℕ) else 0) =
      ∑ i ∈ P, (if i ∈ V then (1 : ℕ) else 0) := by
    refine sum_congr rfl fun i hi => ?_
    have hnot : i ∉ S := (disjoint_left.mp hdis) hi
    by_cases hV : i ∈ V <;> simp [mem_symmDiff, hnot, hV]
  rw [hre, sum_mem_count]

lemma symmDiff_weight (L R : Form N) (V : Idx N) :
    orTwoDeg L R ≤
      max V.card
        (max (V ∆ (jointBits L R 1 0 ∪ jointBits L R 1 1)).card
          (max (V ∆ (jointBits L R 0 1 ∪ jointBits L R 1 1)).card
            (V ∆ (jointBits L R 1 0 ∪ jointBits L R 0 1)).card)) := by
  classical
  let A := jointBits L R 1 0
  let B := jointBits L R 0 1
  let C := jointBits L R 1 1
  let Z := jointBits L R 0 0
  let sL := A ∪ C
  let sR := B ∪ C
  let sS := A ∪ B
  let k := (V ∩ A).card
  let m := (V ∩ B).card
  let n := (V ∩ C).card
  let zc := (V ∩ Z).card
  have hk : k ≤ A.card := card_le_card inter_subset_right
  have hm : m ≤ B.card := card_le_card inter_subset_right
  have hn : n ≤ C.card := card_le_card inter_subset_right
  have hge := coset_ge A.card B.card C.card k m n hk hm hn
  have hdeg : orTwoDeg L R = orTarget A.card B.card C.card := orTwoDeg_target L R
  have hind (W : Finset (Fin N)) :
      W.card = ∑ i : Fin N, if i ∈ W then (1 : ℕ) else 0 := by
    classical
    rw [← sum_filter, card_eq_sum_ones]
    simp [filter_mem_eq_inter, inter_univ]
  have hsplit (W : Finset (Fin N)) :
      W.card = (W ∩ A).card + (W ∩ B).card + (W ∩ C).card + (W ∩ Z).card := by
    have hsum := sum_partition (fun i => if i ∈ W then (1 : ℕ) else 0) L R
    rw [hind, hsum]
    simp only [sum_mem_count, A, B, C, Z, inter_comm]
  have hV : V.card = k + m + n + zc := by
    simpa [k, m, n, zc, inter_comm] using hsplit V
  -- Each row-symmetric difference adds the missed part of the row and the hit part of the complement.
  have hLcard : (V ∆ sL).card = (A.card - k) + m + (C.card - n) + zc := by
    have hsubA : A ⊆ sL := subset_union_left
    have hsubC : C ⊆ sL := subset_union_right
    have hdisB : Disjoint B sL := by
      rw [disjoint_union_right]
      exact ⟨joint_disjoint L R (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 0)),
        joint_disjoint L R (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 1))⟩
    have hdisZ : Disjoint Z sL := by
      rw [disjoint_union_right]
      exact ⟨joint_disjoint L R (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (1, 0)),
        joint_disjoint L R (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (1, 1))⟩
    have hpart := sum_partition (fun i => if i ∈ V ∆ sL then (1 : ℕ) else 0) L R
    have hAcard : (A \ V).card = A.card - k := by
      rw [card_sdiff]
    have hCcard : (C \ V).card = C.card - n := by
      rw [card_sdiff]
    have hA := inside_sum A sL V hsubA
    have hC := inside_sum C sL V hsubC
    have hB := outside_sum B sL V hdisB
    have hZ := outside_sum Z sL V hdisZ
    have hcard := hind (V ∆ sL)
    rw [hcard, hpart, hA, hB, hC, hZ, hAcard, hCcard]
    simp [m, n, zc, k, inter_comm]
  have hRcard : (V ∆ sR).card = k + (B.card - m) + (C.card - n) + zc := by
    have hsubB : B ⊆ sR := subset_union_left
    have hsubC : C ⊆ sR := subset_union_right
    have hdisA : Disjoint A sR := by
      rw [disjoint_union_right]
      exact ⟨joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1)),
        joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1))⟩
    have hdisZ : Disjoint Z sR := by
      rw [disjoint_union_right]
      exact ⟨joint_disjoint L R (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (0, 1)),
        joint_disjoint L R (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (1, 1))⟩
    have hpart := sum_partition (fun i => if i ∈ V ∆ sR then (1 : ℕ) else 0) L R
    have hBcard : (B \ V).card = B.card - m := by rw [card_sdiff]
    have hCcard : (C \ V).card = C.card - n := by rw [card_sdiff]
    have hB := inside_sum B sR V hsubB
    have hC := inside_sum C sR V hsubC
    have hA := outside_sum A sR V hdisA
    have hZ := outside_sum Z sR V hdisZ
    rw [hind (V ∆ sR), hpart, hA, hB, hC, hZ, hBcard, hCcard]
    simp [k, m, n, zc, inter_comm]
  have hScard : (V ∆ sS).card = (A.card - k) + (B.card - m) + n + zc := by
    have hsubA : A ⊆ sS := subset_union_left
    have hsubB : B ⊆ sS := subset_union_right
    have hdisC : Disjoint C sS := by
      rw [disjoint_union_right]
      exact ⟨joint_disjoint L R (by decide : ((1, 1) : ZMod 2 × ZMod 2) ≠ (1, 0)),
        joint_disjoint L R (by decide : ((1, 1) : ZMod 2 × ZMod 2) ≠ (0, 1))⟩
    have hdisZ : Disjoint Z sS := by
      rw [disjoint_union_right]
      exact ⟨joint_disjoint L R (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (1, 0)),
        joint_disjoint L R (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (0, 1))⟩
    have hpart := sum_partition (fun i => if i ∈ V ∆ sS then (1 : ℕ) else 0) L R
    have hAcard : (A \ V).card = A.card - k := by rw [card_sdiff]
    have hBcard : (B \ V).card = B.card - m := by rw [card_sdiff]
    have hA := inside_sum A sS V hsubA
    have hB := inside_sum B sS V hsubB
    have hC := outside_sum C sS V hdisC
    have hZ := outside_sum Z sS V hdisZ
    rw [hind (V ∆ sS), hpart, hA, hB, hC, hZ, hAcard, hBcard]
    simp [k, m, n, zc, inter_comm]
  let W0 := k + m + n
  let W1 := (A.card - k) + m + (C.card - n)
  let W2 := k + (B.card - m) + (C.card - n)
  let W3 := (A.card - k) + (B.card - m) + n
  have h0 : W0 ≤ V.card := by rw [hV]; omega
  have h1 : W1 ≤ (V ∆ sL).card := by rw [hLcard]; omega
  have h2 : W2 ≤ (V ∆ sR).card := by rw [hRcard]; omega
  have h3 : W3 ≤ (V ∆ sS).card := by rw [hScard]; omega
  have hmx : max W0 (max W1 (max W2 W3)) ≤
      max V.card (max (V ∆ sL).card (max (V ∆ sR).card (V ∆ sS).card)) := by
    let big := max V.card (max (V ∆ sL).card (max (V ∆ sR).card (V ∆ sS).card))
    have hle0 : W0 ≤ big := le_trans h0 (le_max_left _ _)
    have hle1 : W1 ≤ big := le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have hle2 : W2 ≤ big :=
      le_trans h2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    have hle3 : W3 ≤ big :=
      le_trans h3 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    omega
  rw [hdeg]
  exact le_trans hge hmx

/-! ### Gates -/

lemma half_le_budget {n : ℕ} (hn : n ≤ N) : (n + 1) / 2 ≤ gateBudget N := by
  unfold gateBudget
  have hdiv := Nat.div_add_mod N 4
  have hmod : N % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases N % 4 <;> omega

lemma form_coords (L : Form N) (x : Point N) :
    L x = ∑ i ∈ univ.filter fun j => L (Pi.single j 1) = 1, x i := by
  have he := congrArg L (pi_eq_sum_single x)
  rw [map_sum] at he
  rw [he, sum_filter]
  apply sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  exact (by decide : ∀ a b : ZMod 2, a * b = if b = 1 then a else 0) _ _

theorem linearForm_gate (L : Form N) : GateAt (fun x => L x) (gateBudget N) := by
  classical
  let T := univ.filter fun j => L (Pi.single j 1) = 1
  obtain ⟨g, hg, h0, hg0⟩ := parity_gate T
  have hdeg : (T.card + 1) / 2 ≤ gateBudget N :=
    half_le_budget (by simpa using card_le_univ T)
  refine ⟨g, low_mono hdeg hg, h0, fun x hx => ?_⟩
  apply hg0
  rw [← form_coords L]
  exact hx

theorem mulForm_gate (L R : Form N) :
    GateAt (fun x => L x * R x) (gateBudget N) := by
  classical
  let T := univ.filter fun j => L (Pi.single j 1) = 1
  obtain ⟨g, hg, h0, hg0⟩ := parity_gate T
  have hdeg : (T.card + 1) / 2 ≤ gateBudget N :=
    half_le_budget (by simpa using card_le_univ T)
  refine ⟨g, low_mono hdeg hg, h0, fun x hx => ?_⟩
  apply hg0
  have hL : L x ≠ 0 := by
    intro hL
    apply hx
    simp [hL]
  rw [← form_coords L]
  exact hL

theorem affineMul_gate (L R : Form N) :
    GateAt (fun x => L x * (R x + 1)) (gateBudget N) := by
  classical
  let T := univ.filter fun j => L (Pi.single j 1) = 1
  obtain ⟨g, hg, h0, hg0⟩ := parity_gate T
  have hdeg : (T.card + 1) / 2 ≤ gateBudget N :=
    half_le_budget (by simpa using card_le_univ T)
  refine ⟨g, low_mono hdeg hg, h0, fun x hx => ?_⟩
  apply hg0
  have hL : L x ≠ 0 := by
    intro hL
    apply hx
    simp [hL]
  rw [← form_coords L]
  exact hL

lemma sum_tri {α : Type*} [DecidableEq α] (f : α → ZMod 2) {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∑ i ∈ (A ∪ B) ∪ C, f i =
      (∑ i ∈ A, f i) + ∑ i ∈ B, f i + ∑ i ∈ C, f i := by
  have hABC : Disjoint (A ∪ B) C := by
    rw [disjoint_union_left]
    exact ⟨hAC, hBC⟩
  rw [sum_union hABC, sum_union hAB]

lemma z2_cancel5 (u v w t r : ZMod 2) :
    (u + v + w) + ((u + t) + (w + r)) = t + v + r := by
  decide +revert

lemma z2_cancelR (u v w p r : ZMod 2) :
    (u + v + w) + ((v + p) + (w + r)) = u + p + r := by
  decide +revert

lemma z2_cancelS (u v w t p : ZMod 2) :
    (u + v + w) + ((u + t) + (v + p)) = t + p + w := by
  decide +revert

lemma mods_even (a b c : ℕ) (h : a % 2 + b % 2 + c % 2 = 2) :
    (a + b + c) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  simp only [ha, hb, hc] at h <;>
  first
    | exact absurd h (by decide)
    | omega

theorem orTwo_gate (L R : Form N) : GateAt (orTwo L R) (orTwoDeg L R) := by
  classical
  let A := jointBits L R 1 0
  let B := jointBits L R 0 1
  let C := jointBits L R 1 1
  let sL := A ∪ C
  let sR := B ∪ C
  let sS := A ∪ B
  obtain ⟨HA, hHA, hAeq⟩ := exists_subset_card_eq (show A.card / 2 ≤ A.card by omega)
  obtain ⟨HB, hHB, hBeq⟩ := exists_subset_card_eq (show B.card / 2 ≤ B.card by omega)
  obtain ⟨HC, hHC, hCeq⟩ := exists_subset_card_eq (show C.card / 2 ≤ C.card by omega)
  let HA' := A \ HA
  let HB' := B \ HB
  let HC' := C \ HC
  let U0 := (HA ∪ HB) ∪ HC
  let U1 := (HA' ∪ HB) ∪ HC'
  let U2 := (HA ∪ HB') ∪ HC'
  let U3 := (HA' ∪ HB') ∪ HC
  have hAB : Disjoint A B :=
    joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1))
  have hAC : Disjoint A C :=
    joint_disjoint L R (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1))
  have hBC : Disjoint B C :=
    joint_disjoint L R (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 1))
  have hdAB : Disjoint HA HB := hAB.mono hHA hHB
  have hdAC : Disjoint HA HC := hAC.mono hHA hHC
  have hdBC : Disjoint HB HC := hBC.mono hHB hHC
  have hAsub : HA' ⊆ A := sdiff_subset
  have hBsub : HB' ⊆ B := sdiff_subset
  have hCsub : HC' ⊆ C := sdiff_subset
  have hdA'B : Disjoint HA' HB := hAB.mono hAsub hHB
  have hdA'C' : Disjoint HA' HC' := hAC.mono hAsub hCsub
  have hdBC' : Disjoint HB HC' := hBC.mono hHB hCsub
  have hdAB' : Disjoint HA HB' := hAB.mono hHA hBsub
  have hdAC' : Disjoint HA HC' := hAC.mono hHA hCsub
  have hdB'C' : Disjoint HB' HC' := hBC.mono hBsub hCsub
  have hdA'B' : Disjoint HA' HB' := hAB.mono hAsub hBsub
  have hdB'C : Disjoint HB' HC := hBC.mono hBsub hHC
  have hHA' : HA'.card = A.card - A.card / 2 := by
    rw [card_sdiff_of_subset hHA, hAeq]
  have hHB' : HB'.card = B.card - B.card / 2 := by
    rw [card_sdiff_of_subset hHB, hBeq]
  have hHC' : HC'.card = C.card - C.card / 2 := by
    rw [card_sdiff_of_subset hHC, hCeq]
  have hsplit : Disjoint HA (A \ HA) := by
    rw [disjoint_left]
    intro i hi hni
    exact (mem_sdiff.mp hni).2 hi
  have hunA : HA ∪ HA' = A := by
    simpa [HA'] using union_sdiff_of_subset hHA
  have hunB : HB ∪ HB' = B := by
    simpa [HB'] using union_sdiff_of_subset hHB
  have hunC : HC ∪ HC' = C := by
    simpa [HC'] using union_sdiff_of_subset hHC
  have hdisB : Disjoint HB HB' := by
    rw [disjoint_left]
    intro i hi hni
    exact (mem_sdiff.mp hni).2 hi
  have hdisC : Disjoint HC HC' := by
    rw [disjoint_left]
    intro i hi hni
    exact (mem_sdiff.mp hni).2 hi
  obtain ⟨c0, c1, c2, c3⟩ := canon_le A.card B.card C.card
  have hdeg := orTwoDeg_target L R
  have hU0 : U0.card ≤ orTwoDeg L R := by
    rw [card_union_of_disjoint (by
      rw [disjoint_union_left]; exact ⟨hdAC, hdBC⟩),
      card_union_of_disjoint hdAB, hAeq, hBeq, hCeq, hdeg]
    exact c0
  have hU1 : U1.card ≤ orTwoDeg L R := by
    rw [card_union_of_disjoint (by
      rw [disjoint_union_left]; exact ⟨hdA'C', hdBC'⟩),
      card_union_of_disjoint hdA'B, hHA', hBeq, hHC', hdeg]
    exact c1
  have hU2 : U2.card ≤ orTwoDeg L R := by
    rw [card_union_of_disjoint (by
      rw [disjoint_union_left]; exact ⟨hdAC', hdB'C'⟩),
      card_union_of_disjoint hdAB', hAeq, hHB', hHC', hdeg]
    exact c2
  have hU3 : U3.card ≤ orTwoDeg L R := by
    have hdU : Disjoint (HA' ∪ HB') HC := by
      rw [disjoint_union_left]
      exact ⟨hAC.mono hAsub hHC, hdB'C⟩
    rw [card_union_of_disjoint hdU, card_union_of_disjoint hdA'B', hHA', hHB', hCeq, hdeg]
    exact c3
  let f : Point N → ZMod 3 :=
    fun x => signSum U0 x + signSum U1 x + signSum U2 x + signSum U3 x
  refine ⟨f, ?_, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (sign_low hU0) (sign_low hU1)) (sign_low hU2)) (sign_low hU3)
  · simp [f, signSum_zero]
    decide
  · intro x hx
    have hsumA : ∑ i ∈ A, x i = (∑ i ∈ HA, x i) + ∑ i ∈ HA', x i := by
      rw [← hunA, sum_union hsplit]
    have hsumB : ∑ i ∈ B, x i = (∑ i ∈ HB, x i) + ∑ i ∈ HB', x i := by
      rw [← hunB, sum_union hdisB]
    have hsumC : ∑ i ∈ C, x i = (∑ i ∈ HC, x i) + ∑ i ∈ HC', x i := by
      rw [← hunC, sum_union hdisC]
    have hU0s : ∑ i ∈ U0, x i =
        (∑ i ∈ HA, x i) + ∑ i ∈ HB, x i + ∑ i ∈ HC, x i :=
      sum_tri (fun i => x i) hdAB hdAC hdBC
    have hU1s : ∑ i ∈ U1, x i =
        (∑ i ∈ HA', x i) + ∑ i ∈ HB, x i + ∑ i ∈ HC', x i :=
      sum_tri (fun i => x i) hdA'B hdA'C' hdBC'
    have hU2s : ∑ i ∈ U2, x i =
        (∑ i ∈ HA, x i) + ∑ i ∈ HB', x i + ∑ i ∈ HC', x i :=
      sum_tri (fun i => x i) hdAB' hdAC' hdB'C'
    have hU3s : ∑ i ∈ U3, x i =
        (∑ i ∈ HA', x i) + ∑ i ∈ HB', x i + ∑ i ∈ HC, x i :=
      sum_tri (fun i => x i) hdA'B' (hAC.mono hAsub hHC) hdB'C
    have hsL : ∑ i ∈ sL, x i = (∑ i ∈ A, x i) + ∑ i ∈ C, x i := by
      rw [sum_union hAC]
    have hsR : ∑ i ∈ sR, x i = (∑ i ∈ B, x i) + ∑ i ∈ C, x i := by
      rw [sum_union hBC]
    have hsS : ∑ i ∈ sS, x i = (∑ i ∈ A, x i) + ∑ i ∈ B, x i := by
      rw [sum_union hAB]
    have e1 : ∑ i ∈ U1, x i = (∑ i ∈ U0, x i) + ∑ i ∈ sL, x i := by
      rw [hU1s, hU0s, hsL, hsumA, hsumC]
      exact (z2_cancel5 _ _ _ _ _).symm
    have e2 : ∑ i ∈ U2, x i = (∑ i ∈ U0, x i) + ∑ i ∈ sR, x i := by
      rw [hU2s, hU0s, hsR, hsumB, hsumC]
      exact (z2_cancelR _ _ _ _ _).symm
    have e3 : ∑ i ∈ U3, x i = (∑ i ∈ U0, x i) + ∑ i ∈ sS, x i := by
      rw [hU3s, hU0s, hsS, hsumA, hsumB]
      exact (z2_cancelS _ _ _ _ _).symm
    have hs1 : signSum U1 x = signSum U0 x * signSum sL x := by
      simp only [signSum, e1, sign_of_sum]
    have hs2 : signSum U2 x = signSum U0 x * signSum sR x := by
      simp only [signSum, e2, sign_of_sum]
    have hs3 : signSum U3 x = signSum U0 x * signSum sS x := by
      simp only [signSum, e3, sign_of_sum]
    have hfac : f x =
        signSum U0 x * (1 + signSum sL x + signSum sR x + signSum sS x) := by
      simp only [f, hs1, hs2, hs3]
      ring
    have hLsign : signSum sL x = if L x = 0 then 1 else -1 := by
      simpa [signSum] using congrArg (fun t : ZMod 2 => if t = 0 then (1 : ZMod 3) else -1)
        (formRow L R x)
    have hRsign : signSum sR x = if R x = 0 then 1 else -1 := by
      simpa [signSum] using congrArg (fun t : ZMod 2 => if t = 0 then (1 : ZMod 3) else -1)
        (formRowR L R x)
    have hSsign : signSum sS x = if L x + R x = 0 then 1 else -1 := by
      simpa [signSum] using congrArg (fun t : ZMod 2 => if t = 0 then (1 : ZMod 3) else -1)
        (formRowS L R x)
    have hparen : 1 + signSum sL x + signSum sR x + signSum sS x = 0 := by
      rw [hLsign, hRsign, hSsign]
      have hne : ¬ (L x = 0 ∧ R x = 0) := by
        intro hker
        exact hx ((orTwo_eq_zero_iff L R x).2 hker)
      rcases zmod2_cases (L x) with ha | ha <;> rcases zmod2_cases (R x) with hb | hb
      · exact (hne ⟨ha, hb⟩).elim
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]; decide
    rw [hfac, hparen, mul_zero]

lemma charCoeff_coset (L R : Form N) {f : Point N → ZMod 3}
    (hv : ∀ x, orTwo L R x ≠ 0 → f x = 0)
    {S : Idx N} (hS : ∀ x, orTwo L R x = 0 → signSum S x = 1) (V : Idx N) :
    charCoeff f (V ∆ S) = charCoeff f V := by
  classical
  unfold charCoeff
  have hpt : ∀ x, f x * signSum (V ∆ S) x = f x * signSum V x := by
    intro x
    by_cases hq : orTwo L R x = 0
    · calc
        f x * signSum (V ∆ S) x
            = f x * (signSum V x * signSum S x) := by rw [sign_mul]
        _ = f x * signSum V x * signSum S x := by ring
        _ = f x * signSum V x * 1 := by rw [hS x hq]
        _ = f x * signSum V x := by ring
    · rw [hv x hq, zero_mul, zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => hpt x

theorem orTwo_degree_ge (L R : Form N) (hpos : 0 < orTwoDeg L R) :
    ¬ GateAt (orTwo L R) (orTwoDeg L R - 1) := by
  classical
  intro hg
  obtain ⟨f, hf, h0, hv⟩ := hg
  let sL := jointBits L R 1 0 ∪ jointBits L R 1 1
  let sR := jointBits L R 0 1 ∪ jointBits L R 1 1
  let sS := jointBits L R 1 0 ∪ jointBits L R 0 1
  have hsum : ∑ T : Finset (Fin N), charCoeff f T = f 0 := by
    simpa [signSum_zero] using charCoeff_sum f (0 : Point N)
  have hex : ∃ T : Finset (Fin N), charCoeff f T ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    apply h0
    rw [← hsum]
    exact Fintype.sum_eq_zero _ hnone
  obtain ⟨T, hT⟩ := hex
  have hsL : ∀ x, orTwo L R x = 0 → signSum sL x = 1 := by
    intro x hx
    have hker := (orTwo_eq_zero_iff L R x).1 hx
    have hzero : ∑ i ∈ sL, x i = 0 := by rw [formRow L R x, hker.1]
    simp [signSum, hzero]
  have hsR : ∀ x, orTwo L R x = 0 → signSum sR x = 1 := by
    intro x hx
    have hker := (orTwo_eq_zero_iff L R x).1 hx
    have hzero : ∑ i ∈ sR, x i = 0 := by rw [formRowR L R x, hker.2]
    simp [signSum, hzero]
  have hsS : ∀ x, orTwo L R x = 0 → signSum sS x = 1 := by
    intro x hx
    have hker := (orTwo_eq_zero_iff L R x).1 hx
    have hzero : ∑ i ∈ sS, x i = 0 := by
      rw [formRowS L R x, hker.1, hker.2]
      decide
    simp [signSum, hzero]
  have hL := charCoeff_coset L R hv hsL T
  have hR := charCoeff_coset L R hv hsR T
  have hS := charCoeff_coset L R hv hsS T
  have hbig := symmDiff_weight L R T
  have hheavy : ∃ W : Idx N, charCoeff f W ≠ 0 ∧ orTwoDeg L R ≤ W.card := by
    rcases le_max_iff.mp hbig with h | h
    · exact ⟨T, hT, h⟩
    · rcases le_max_iff.mp h with h | h
      · exact ⟨T ∆ sL, by rwa [hL], h⟩
      · rcases le_max_iff.mp h with h | h
        · exact ⟨T ∆ sR, by rwa [hR], h⟩
        · exact ⟨T ∆ sS, by rwa [hS], h⟩
  obtain ⟨W, hW, hcard⟩ := hheavy
  exact hW (charCoeff_low hf (by omega : orTwoDeg L R - 1 < W.card))

lemma orTwo_budget_eq (L R : Form N) (h : orTwoBad L R) :
    orTwoDeg L R = gateBudget N + 1 := by
  obtain ⟨hz, hodd, h4⟩ := h
  let a := (jointBits L R 1 0).card
  let b := (jointBits L R 0 1).card
  let c := (jointBits L R 1 1).card
  let z := (jointBits L R 0 0).card
  have hsum : a + b + c + z = N := columns_card L R
  have hz0 : z = 0 := hz
  have hmods : a % 2 + b % 2 + c % 2 = 2 := by
    simpa [columnOdd] using hodd
  have heven : (a + b + c) % 2 = 0 := mods_even a b c hmods
  have hM : a + b + c = N := by omega
  have hNeven : N % 2 = 0 := by omega
  have hmod : N % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hdeg : orTwoDeg L R = N / 2 + 1 := by
    unfold orTwoDeg
    rw [show (jointBits L R 0 0).card = 0 from hz, hodd]
    have hhalf : (N + 1) / 2 = N / 2 := by omega
    simpa [hhalf] using hhalf
  have hgb : gateBudget N = N / 2 := by
    have htwo := two_gateBudget N
    rw [hmod] at htwo
    have hdouble : 2 * (N / 2) = N := by omega
    omega
  omega

lemma orTwo_budget_le (L R : Form N) (hn : ¬ orTwoBad L R) :
    orTwoDeg L R ≤ gateBudget N := by
  let a := (jointBits L R 1 0).card
  let b := (jointBits L R 0 1).card
  let c := (jointBits L R 1 1).card
  let z := (jointBits L R 0 0).card
  have hsum : a + b + c + z = N := columns_card L R
  by_cases hodd : columnOdd L R = 2
  · have hmods : a % 2 + b % 2 + c % 2 = 2 := by simpa [columnOdd] using hodd
    have heven : (a + b + c) % 2 = 0 := mods_even a b c hmods
    have hdeg : orTwoDeg L R = (a + b + c) / 2 + 1 := by
      unfold orTwoDeg
      have hM : N - z = a + b + c := by omega
      rw [hM, hodd]
      have hhalf : (a + b + c + 1) / 2 = (a + b + c) / 2 := by omega
      simp [hhalf]
    by_cases hz0 : z = 0
    · have hn4 : ¬ 4 ∣ N := by
        intro h4
        exact hn ⟨hz0, hodd, h4⟩
      have hM : a + b + c = N := by omega
      have hNeven : N % 2 = 0 := by omega
      have hmod : N % 4 = 2 := by
        have hne : N % 4 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn4
        have hlt : N % 4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases h : N % 4
        · exfalso
          exact hne rfl
        · exfalso
          have : N % 2 = 1 := by omega
          rw [hNeven] at this
          exact absurd this (by decide)
        · rfl
        · exfalso
          have : N % 2 = 1 := by omega
          rw [hNeven] at this
          exact absurd this (by decide)
      have hgb : gateBudget N = N / 2 + 1 := by
        have htwo := two_gateBudget N
        rw [hmod] at htwo
        have hdouble : 2 * (N / 2) = N := by omega
        omega
      rw [hdeg, hM, hgb]
    · have hz1 : 1 ≤ z := by omega
      have hM : a + b + c = N - z := by omega
      have htwo := two_gateBudget N
      have hneed : 2 ≤ z + N % 4 := by
        by_cases hone : z = 1
        · have hoddN : N % 2 = 1 := by omega
          have hlt : N % 4 < 4 := Nat.mod_lt _ (by decide)
          interval_cases h : N % 4
          · exfalso
            have : N % 2 = 0 := by omega
            rw [this] at hoddN
            exact absurd hoddN (by decide)
          · omega
          · omega
          · omega
        · omega
      rw [hdeg, hM]
      have hmul : 2 * ((N - z) / 2 + 1) ≤ 2 * gateBudget N := by
        rw [htwo]
        have hdouble : 2 * ((N - z) / 2) = N - z := by omega
        omega
      exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 2)
  · have hdeg : orTwoDeg L R = (a + b + c + 1) / 2 := by
      unfold orTwoDeg
      have hM : N - z = a + b + c := by omega
      rw [hM, ite_eq_right hodd, add_zero]
    rw [hdeg]
    have htwo := two_gateBudget N
    have hmul : 2 * ((a + b + c + 1) / 2) ≤ 2 * gateBudget N := by
      rw [htwo]
      have hhalf : 2 * ((a + b + c + 1) / 2) ≤ a + b + c + 1 := by omega
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 2)

theorem orTwo_within_budget (L R : Form N) (h : ¬ orTwoBad L R) :
    GateAt (orTwo L R) (gateBudget N) :=
  gateAt_mono (orTwo_budget_le L R h) (orTwo_gate L R)

theorem orTwo_exceeds_budget (L R : Form N) (h : orTwoBad L R) :
    ¬ GateAt (orTwo L R) (gateBudget N) ∧
      GateAt (orTwo L R) (gateBudget N + 1) := by
  have heq := orTwo_budget_eq L R h
  have hpos : 0 < orTwoDeg L R := by omega
  have hlow := orTwo_degree_ge L R hpos
  have hstep : orTwoDeg L R - 1 = gateBudget N := by omega
  refine ⟨?_, ?_⟩
  · simpa [hstep] using hlow
  · have hgate := orTwo_gate L R
    simpa [heq] using hgate

/-- A kernel indicator `orTwo` is within `gateBudget` exactly off the bad
column class. -/
theorem orTwo_gate_iff (L R : Form N) :
    GateAt (orTwo L R) (gateBudget N) ↔ ¬ orTwoBad L R := by
  constructor
  · intro hg hb
    exact (orTwo_exceeds_budget L R hb).1 hg
  · exact orTwo_within_budget L R

theorem orTwo_not_multiple (h4 : ¬ 4 ∣ N) (L R : Form N) :
    GateAt (orTwo L R) (gateBudget N) :=
  orTwo_within_budget L R fun hb => h4 hb.2.2

/-- `L·R`, `L·(R+1)`, `R·(L+1)`, or a non-bad `orTwo`. -/
def spanQuad (q : Point N → ZMod 2) : Prop :=
  ∃ L R : Form N,
    (∀ x, q x = L x * R x) ∨
      (∀ x, q x = L x * (R x + 1)) ∨
        (∀ x, q x = R x * (L x + 1)) ∨
          ((∀ x, q x = orTwo L R x) ∧ ¬ orTwoBad L R)

theorem spanQuad_gate {q : Point N → ZMod 2} (hq : spanQuad q) :
    GateAt q (gateBudget N) := by
  obtain ⟨L, R, h⟩ := hq
  rcases h with hmul | haff | haffR | ⟨hor, hbad⟩
  · obtain ⟨f, hf, h0, hv⟩ := mulForm_gate L R
    exact ⟨f, hf, h0, fun x hx => hv x (by
      show L x * R x ≠ 0
      rw [← hmul]; exact hx)⟩
  · obtain ⟨f, hf, h0, hv⟩ := affineMul_gate L R
    exact ⟨f, hf, h0, fun x hx => hv x (by
      show L x * (R x + 1) ≠ 0
      rw [← haff]; exact hx)⟩
  · obtain ⟨f, hf, h0, hv⟩ := affineMul_gate R L
    exact ⟨f, hf, h0, fun x hx => hv x (by
      show R x * (L x + 1) ≠ 0
      rw [← haffR]; exact hx)⟩
  · obtain ⟨f, hf, h0, hv⟩ := orTwo_within_budget L R hbad
    exact ⟨f, hf, h0, fun x hx => hv x (by
      show orTwo L R x ≠ 0
      rw [← hor]; exact hx)⟩

theorem added_parity_orTwo_gate (L R : Form N) (A : Idx N)
    (hdeg : (A.card + 1) / 2 + orTwoDeg L R ≤ gateBudget N) :
    GateAt (fun x => orTwo L R x + ∑ i ∈ A, x i) (gateBudget N) := by
  obtain ⟨g, hg, h0, hg0⟩ := parity_gate A
  have hlin : GateAt (fun x => ∑ i ∈ A, x i) ((A.card + 1) / 2) :=
    ⟨g, hg, h0, hg0⟩
  have hcomm : orTwoDeg L R + (A.card + 1) / 2 ≤ gateBudget N := by
    rw [Nat.add_comm]; exact hdeg
  exact gateAt_mono hcomm (block_xor_gate (orTwo_gate L R) hlin)

/-- Positive derivatives that are linear, or span-shape of rank at most 2
and not `orTwoBad`, force `N ≤ 8k + 3` with no factor `2 ^ d`. -/
theorem span_rank_two_weakOR {d k : ℕ} {Q : Poly (ZMod 2) (Fin N) d}
    {F : Poly (ZMod 3) (Fin N) k} (hpair : WeakORPair Q F)
    (hc : ∀ a, polyEval Q a = 1 →
      (∃ L : Form N, ∀ x, polarD (polyEval Q) a x = L x) ∨
        spanQuad (polarD (polyEval Q) a)) :
    N ≤ 8 * k + 3 := by
  refine gated_weakOR hpair ?_
  intro a ha
  rcases hc a ha with ⟨L, hL⟩ | hq
  · obtain ⟨f, hf, h0, hv⟩ := linearForm_gate L
    exact ⟨f, hf, h0, fun x hx => hv x (by
      show L x ≠ 0
      rw [← hL]; exact hx)⟩
  · exact spanQuad_gate hq

/-! ### The hot rank-2 witness -/

def parityForm (T : Idx N) : Form N where
  toFun x := ∑ i ∈ T, x i
  map_add' x y := by simp [Pi.add_apply, sum_add_distrib]
  map_smul' c x := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma parityForm_single (T : Idx N) (i : Fin N) :
    parityForm T (Pi.single i 1) = if i ∈ T then 1 else 0 := by
  classical
  change (∑ j ∈ T, (Pi.single i (1 : ZMod 2)) j) = if i ∈ T then 1 else 0
  by_cases hi : i ∈ T
  · rw [sum_eq_single i]
    · simp [hi, Pi.single_eq_same]
    · intro j _ hne
      simp [Pi.single_eq_of_ne hne]
    · exact fun h => (h hi).elim
  · rw [Finset.sum_eq_zero (fun j hj => ?_)]
    · simp [hi]
    · have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Pi.single_eq_of_ne hne]

def hotSupportL (N : ℕ) : Idx N := univ.filter fun i => i.val ≠ 1

def hotSupportR (N : ℕ) : Idx N := univ.filter fun i => i.val ≠ 0

def hotLeft (N : ℕ) : Form N := parityForm (hotSupportL N)

def hotRight (N : ℕ) : Form N := parityForm (hotSupportR N)

def finZero (hN : 1 ≤ N) : Fin N := ⟨0, by omega⟩

def finOne (hN : 2 ≤ N) : Fin N := ⟨1, by omega⟩

lemma hotLeft_single (hN : 2 ≤ N) (i : Fin N) :
    hotLeft N (Pi.single i 1) = if i.val = 1 then 0 else 1 := by
  rw [hotLeft, parityForm_single]
  by_cases hi : i.val = 1
  · have hmem : i ∉ hotSupportL N := by simp [hotSupportL, hi]
    simp [hmem, hi]
  · have hmem : i ∈ hotSupportL N := by simp [hotSupportL, hi]
    simp [hmem, hi]

lemma hotRight_single (hN : 2 ≤ N) (i : Fin N) :
    hotRight N (Pi.single i 1) = if i.val = 0 then 0 else 1 := by
  rw [hotRight, parityForm_single]
  by_cases hi : i.val = 0
  · have hmem : i ∉ hotSupportR N := by simp [hotSupportR, hi]
    simp [hmem, hi]
  · have hmem : i ∈ hotSupportR N := by simp [hotSupportR, hi]
    simp [hmem, hi]

lemma hot_orTwo_bad (hN : 4 ≤ N) (h4 : 4 ∣ N) :
    orTwoBad (hotLeft N) (hotRight N) := by
  have h2 : 2 ≤ N := by omega
  have hzN : 1 ≤ N := by omega
  let z0 : Fin N := finZero hzN
  let o : Fin N := finOne h2
  have h10 : jointBits (hotLeft N) (hotRight N) 1 0 = {z0} := by
    ext i
    simp only [jointBits, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      rw [hotLeft_single h2 i, hotRight_single h2 i] at h
      have hval : i.val = 0 := by
        by_contra hne
        simp [hne] at h
      apply Fin.ext
      simpa [z0, finZero] using hval
    · intro hi
      subst hi
      rw [hotLeft_single h2 z0, hotRight_single h2 z0]
      simp [z0, finZero]
  have h01s : jointBits (hotLeft N) (hotRight N) 0 1 = {o} := by
    ext i
    simp only [jointBits, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      rw [hotLeft_single h2 i, hotRight_single h2 i] at h
      have hval : i.val = 1 := by
        by_contra hne
        simp [hne] at h
      apply Fin.ext
      simpa [o, finOne] using hval
    · intro hi
      subst hi
      rw [hotLeft_single h2 o, hotRight_single h2 o]
      simp [o, finOne]
  have h00 : (jointBits (hotLeft N) (hotRight N) 0 0).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [hotLeft_single h2 i, hotRight_single h2 i] at h
    have hL : i.val = 1 := by
      by_contra hne
      simp [hne] at h
    have hR : i.val = 0 := by
      by_contra hne
      simp [hne] at h
    omega
  have h11c : (jointBits (hotLeft N) (hotRight N) 1 1).card = N - 2 := by
    have h10c : (jointBits (hotLeft N) (hotRight N) 1 0).card = 1 := by
      rw [h10]; simp
    have h01c : (jointBits (hotLeft N) (hotRight N) 0 1).card = 1 := by
      rw [h01s]; simp
    have hparts := columns_card (hotLeft N) (hotRight N)
    omega
  have hodd : columnOdd (hotLeft N) (hotRight N) = 2 := by
    unfold columnOdd
    have h10c : (jointBits (hotLeft N) (hotRight N) 1 0).card = 1 := by
      rw [h10]; simp
    have h01c : (jointBits (hotLeft N) (hotRight N) 0 1).card = 1 := by
      rw [h01s]; simp
    rw [h10c, h01c, h11c]
    have hmod : (N - 2) % 2 = 0 := by
      have h0 : N % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
      omega
    simp [hmod]
  exact ⟨h00, hodd, h4⟩

lemma hot_orTwo_basis (hN : 2 ≤ N) (i : Fin N) :
    orTwo (hotLeft N) (hotRight N) (Pi.single i 1) = 1 := by
  rw [orTwo, hotLeft_single hN i, hotRight_single hN i]
  by_cases h0 : i.val = 0
  · have h1 : i.val ≠ 1 := by omega
    simp [h0, h1]
  · by_cases h1 : i.val = 1
    · simp [h0, h1]
    · simp [h0, h1]; decide

def orTwoBilin (L R : Form N) : LinearMap.BilinForm (ZMod 2) (Point N) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => L x * R y + L y * R x)
    (fun x1 x2 y => by
      simp only [map_add, add_mul, mul_add]
      ring)
    (fun c x y => by
      simp only [map_smul, smul_eq_mul]
      ring)
    (fun x y1 y2 => by
      simp only [map_add, add_mul, mul_add]
      ring)
    (fun c x y => by
      simp only [map_smul, smul_eq_mul]
      ring)

lemma orTwoBilin_apply (L R : Form N) (x y : Point N) :
    orTwoBilin L R x y = L x * R y + L y * R x := by
  rfl

lemma orTwo_polar_eval (L R : Form N) (x y : Point N) :
    orTwo L R (x + y) + orTwo L R x + orTwo L R y = orTwoBilin L R x y := by
  rw [orTwoBilin_apply]
  simp only [orTwo, map_add]
  exact (by decide : ∀ a b c d : ZMod 2,
    ((a + b) * (c + d) + (a + b) + (c + d)) + (a * c + a + c) + (b * d + b + d) =
      a * d + b * c) (L x) (L y) (R x) (R y)

theorem orTwo_polar_rank (L R : Form N)
    (h10 : ∃ y, L y = 0 ∧ R y = 1) (h01 : ∃ y, L y = 1 ∧ R y = 0) :
    Module.finrank (ZMod 2) (Point N) -
      Module.finrank (ZMod 2) (bilinRadical (orTwoBilin L R)) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrad : bilinRadical (orTwoBilin L R) =
      LinearMap.ker L ⊓ LinearMap.ker R := by
    ext x
    simp only [bilinRadical, LinearMap.mem_ker, Submodule.mem_inf, Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨y, hyL, hyR⟩ := h10
      obtain ⟨z, hzL, hzR⟩ := h01
      constructor
      · have hx1 := hx y
        rw [orTwoBilin_apply] at hx1
        simpa [hyL, hyR] using hx1
      · have hx2 := hx z
        rw [orTwoBilin_apply] at hx2
        simpa [hzL, hzR] using hx2
    · intro ⟨hL, hR⟩ y
      rw [orTwoBilin_apply]
      simp [hL, hR]
  have hker : LinearMap.ker L ⊓ LinearMap.ker R =
      LinearMap.ker (LinearMap.prod L R) := by
    ext x
    simp [LinearMap.mem_ker, LinearMap.prod_apply]
  have hsurj : Function.Surjective (LinearMap.prod L R) := by
    intro p
    rcases zmod2_cases p.1 with h1 | h1 <;> rcases zmod2_cases p.2 with h2 | h2
    · exact ⟨0, Prod.ext (by simp [h1]) (by simp [h2])⟩
    · obtain ⟨y, hyL, hyR⟩ := h10
      exact ⟨y, Prod.ext (by simp [LinearMap.prod_apply, hyL, h1])
        (by simp [LinearMap.prod_apply, hyR, h2])⟩
    · obtain ⟨y, hyL, hyR⟩ := h01
      exact ⟨y, Prod.ext (by simp [LinearMap.prod_apply, hyL, h1])
        (by simp [LinearMap.prod_apply, hyR, h2])⟩
    · obtain ⟨y, hyL, hyR⟩ := h01
      obtain ⟨z, hzL, hzR⟩ := h10
      refine ⟨y + z, Prod.ext ?_ ?_⟩
      · have hcomp : ((LinearMap.prod L R) (y + z)).1 = L (y + z) := by
          simp [LinearMap.prod_apply]
        rw [hcomp, map_add, hyL, hzL, h1, add_zero]
      · have hcomp : ((LinearMap.prod L R) (y + z)).2 = R (y + z) := by
          simp [LinearMap.prod_apply]
        rw [hcomp, map_add, hyR, hzR, h2, zero_add]
  have hN : Module.finrank (ZMod 2) (Point N) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hprod : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod]
    simp [Module.finrank_self]
  have hrnk := LinearMap.finrank_range_add_finrank_ker (LinearMap.prod L R)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hprod, hN] at hrnk
  rw [hrad, hker]
  omega

/-- For every multiple of four at least 4, including 12, 16, 20, 24, 28 and
32, this rank-2 form is 1 on every basis vector and its gate degree is
`gateBudget N + 1`. -/
theorem hot_orTwo_degree (hN : 4 ≤ N) (h4 : 4 ∣ N) :
    orTwoBad (hotLeft N) (hotRight N) ∧
      orTwoDeg (hotLeft N) (hotRight N) = gateBudget N + 1 ∧
      ¬ GateAt (orTwo (hotLeft N) (hotRight N)) (gateBudget N) ∧
      GateAt (orTwo (hotLeft N) (hotRight N)) (gateBudget N + 1) ∧
      (∀ i : Fin N, orTwo (hotLeft N) (hotRight N) (Pi.single i 1) = 1) ∧
      Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2)
          (bilinRadical (orTwoBilin (hotLeft N) (hotRight N))) = 2 := by
  have hbad := hot_orTwo_bad hN h4
  have hex := orTwo_exceeds_budget _ _ hbad
  refine ⟨hbad, orTwo_budget_eq _ _ hbad, hex.1, hex.2, ?_, ?_⟩
  · intro i
    exact hot_orTwo_basis (by omega) i
  · apply orTwo_polar_rank
    · refine ⟨Pi.single (finOne (by omega : 2 ≤ N)) 1, ?_, ?_⟩
      · rw [hotLeft_single (by omega : 2 ≤ N)]
        simp [finOne]
      · rw [hotRight_single (by omega : 2 ≤ N)]
        simp [finOne]
    · refine ⟨Pi.single (finZero (by omega : 1 ≤ N)) 1, ?_, ?_⟩
      · rw [hotLeft_single (by omega : 2 ≤ N)]
        simp [finZero]
      · rw [hotRight_single (by omega : 2 ≤ N)]
        simp [finZero]

end Design
end Mod6Statements
