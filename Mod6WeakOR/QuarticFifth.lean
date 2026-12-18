import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.QuarticEighth

open Finset

namespace Mod6Statements

/-! ## `e₁ + e₄` has origin degree at least `⌊M / 5⌋` for every `M ≤ 500`

`symE14` vanishes exactly on Hamming weights `w` with `w % 8 ∈ {0, 2, 5, 7}`.
A symmetric `ZMod 3` layer measure, or a two-block measure constant on pairs of
block weights, pairs to `1` against any origin separator and to `0` against
every polynomial whose degree is below the number of vanishing moments.

Disjoint `8`-blocks already give `⌊M / 8⌋`. The certificates below improve
that to `⌊M / 5⌋` for every `M ≤ 609`: symmetric layers on a short chain of
dimensions, monotonicity of `originDegree` along `Fin.castSucc`, and three
two-block certificates that close the window `120 ≤ M ≤ 133`, where no
symmetric layer reaches `⌊M / 5⌋`. The matching weak-OR bound is `M ≤ 10b + 4`.
-/

def weightOk (w : ℕ) : Prop :=
  w % 8 = 0 ∨ w % 8 = 2 ∨ w % 8 = 5 ∨ w % 8 = 7

lemma choose_mod_two (n k : ℕ) :
    n.choose k ≡ (n % 2).choose (k % 2) * (n / 2).choose (k / 2) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)

lemma choose_four_mod_two (w : ℕ) : w.choose 4 % 2 = (w / 4) % 2 := by
  have h1 := choose_mod_two w 4
  have h1' : w.choose 4 % 2 = (w / 2).choose 2 % 2 := by
    simpa [Nat.ModEq, show (4 : ℕ) % 2 = 0 by decide, show (4 : ℕ) / 2 = 2 by decide,
      Nat.choose_zero_right, Nat.one_mul] using h1
  have h2 := choose_mod_two (w / 2) 2
  have h2' : (w / 2).choose 2 % 2 = ((w / 2) / 2) % 2 := by
    simpa [Nat.ModEq, show (2 : ℕ) % 2 = 0 by decide, show (2 : ℕ) / 2 = 1 by decide,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.one_mul] using h2
  have hdiv : (w / 2) / 2 = w / 4 := by
    rw [Nat.div_div_eq_div_mul, show (2 : ℕ) * 2 = 4 by decide]
  rw [h1', h2', hdiv]

lemma div_four_mod_two (w : ℕ) : w / 4 % 2 = (w % 8) / 4 := by
  have h := (Nat.div_add_mod w 8).symm
  set q := w / 8
  set r := w % 8
  have hr : r < 8 := Nat.mod_lt w (by decide)
  have hw : w = 4 * (2 * q) + r := by
    have h8 : 8 * q = 4 * (2 * q) := by ring
    calc
      w = 8 * q + r := by simpa [q, r] using h
      _ = 4 * (2 * q) + r := by rw [h8]
  have hdiv : (4 * (2 * q) + r) / 4 = 2 * q + r / 4 :=
    Nat.mul_add_div (by decide : 0 < 4) (2 * q) r
  rw [hw, hdiv]
  have hmod : (2 * q + r / 4) % 2 = r / 4 % 2 := by
    have h2q : (2 * q) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
    rw [Nat.add_mod, h2q, Nat.zero_add, Nat.mod_mod]
  have hsmall : r / 4 % 2 = r / 4 := Nat.mod_eq_of_lt (by omega)
  rw [hmod, hsmall]

/-- `C(w, 1) + C(w, 4)` is even exactly on the zero weights of `e₁ + e₄`. -/
lemma symE14_weight_even (w : ℕ) :
    (w.choose 1 + w.choose 4) % 2 = 0 ↔ weightOk w := by
  rw [Nat.choose_one_right, Nat.add_mod, choose_four_mod_two, div_four_mod_two]
  have hr : w % 8 < 8 := Nat.mod_lt w (by decide)
  have h2 : w % 2 = (w % 8) % 2 := by
    rw [← Nat.mod_mod_of_dvd w (by decide : 2 ∣ 8)]
  rw [h2]
  have hsuff : ∀ r : ℕ, r < 8 →
      ((r % 2 + r / 4) % 2 = 0 ↔ r = 0 ∨ r = 2 ∨ r = 5 ∨ r = 7) := by
    intro r hr8
    interval_cases r <;> decide
  have hiff := hsuff (w % 8) hr
  simpa [weightOk] using hiff

lemma symE14_eval_zero_of_weightOk {M : ℕ} {V : Finset (Fin M)} (h : weightOk V.card) :
    eval (symE14 M) V = 0 := by
  rw [eval_symE14, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  exact (symE14_weight_even V.card).mpr h

lemma indicator_empty {M : ℕ} : indicator (∅ : Finset (Fin M)) = 0 := by
  funext i
  simp [indicator]

lemma indicator_ne_zero_of_nonempty {M : ℕ} {V : Finset (Fin M)} (hV : V.Nonempty) :
    indicator V ≠ 0 := by
  obtain ⟨i, hi⟩ := hV
  intro h0
  have := congrFun h0 i
  simp [indicator, hi] at this

/-! ### Binomial coefficients modulo 3, by one Lucas step -/

def chooseDigit (n k : ℕ) : ℕ :=
  if k = 0 then 1
  else if n = 2 ∧ k = 1 then 2
  else if n = k then 1
  else 0

lemma chooseDigit_eq {n k : ℕ} (hn : n < 3) (hk : k < 3) :
    chooseDigit n k = n.choose k := by
  interval_cases n <;> interval_cases k <;> decide

/-- Structural recursion on a fuel argument, so the kernel can evaluate it. -/
def chooseMod3Fuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, k =>
      if k > n then 0
      else if n = 0 then 1
      else (chooseDigit (n % 3) (k % 3) * chooseMod3Fuel fuel (n / 3) (k / 3)) % 3

def chooseMod3 (n k : ℕ) : ℕ := chooseMod3Fuel (n + 1) n k

lemma choose_mod_three (n k : ℕ) :
    (n.choose k : ZMod 3) =
      ((n % 3).choose (k % 3) * (n / 3).choose (k / 3) : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)

lemma natCast_mod3 (a : ℕ) : ((a % 3 : ℕ) : ZMod 3) = (a : ZMod 3) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq a 3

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
        rw [chooseDigit_eq hn3 hk3, ih (n / 3) (k / 3) hdiv]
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

/-! ### Layer sums over supersets -/

lemma sum_ext_card {M : ℕ} (T S : Finset (Fin M)) (hS : S ⊆ T) (g : ℕ → ZMod 3) :
    ∑ V ∈ T.powerset.filter (fun V => S ⊆ V), g V.card =
      ∑ i ∈ Finset.range (T.card - S.card + 1),
        g (S.card + i) * ((T.card - S.card).choose i : ZMod 3) := by
  classical
  have hdisj : ∀ U ∈ (T \ S).powerset, Disjoint S U := by
    intro U hU
    rw [Finset.disjoint_left]
    intro x hxS hxU
    exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hU) hxU)).2 hxS
  have hcard : ∀ U ∈ (T \ S).powerset, (S ∪ U).card = S.card + U.card := by
    intro U hU
    rw [Finset.card_union_of_disjoint (hdisj U hU)]
  have hrew : ∑ U ∈ (T \ S).powerset, g (S.card + U.card) =
      ∑ U ∈ (T \ S).powerset, g (S ∪ U).card := by
    refine Finset.sum_congr rfl ?_
    intro U hU
    rw [hcard U hU]
  have hbij : ∑ U ∈ (T \ S).powerset, g (S ∪ U).card =
      ∑ V ∈ T.powerset.filter (fun V => S ⊆ V), g V.card := by
    refine Finset.sum_bij (fun U _ => S ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxU
      · exact hS hxS
      · exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hU) hxU)).1
    · intro U hU V hV hUV
      apply Finset.Subset.antisymm
      · intro x hx
        have hxV : x ∈ S ∪ V := by simpa [hUV] using Finset.mem_union_right S hx
        rcases Finset.mem_union.mp hxV with hxS | hxV
        · exact absurd hxS (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hU) hx)).2
        · exact hxV
      · intro x hx
        have hxU : x ∈ S ∪ U := by simpa [hUV] using Finset.mem_union_right S hx
        rcases Finset.mem_union.mp hxU with hxS | hxU
        · exact absurd hxS (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hV) hx)).2
        · exact hxU
    · intro V hV
      refine ⟨V \ S, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxV, hnS⟩
        have hVT : V ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
        exact Finset.mem_sdiff.mpr ⟨hVT hxV, hnS⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hxS | ⟨hxV, _⟩)
          · exact (Finset.mem_filter.mp hV).2 hxS
          · exact hxV
        · intro hxV
          by_cases hxS : x ∈ S
          · exact Or.inl hxS
          · exact Or.inr ⟨hxV, hxS⟩
    · intro _ _
      rfl
  have hcd : (T \ S).card = T.card - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]
  rw [← hcd]
  rw [← hbij, ← hrew]
  have hmaps : ∀ U ∈ (T \ S).powerset, U.card ∈ Finset.range ((T \ S).card + 1) := by
    intro U hU
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hU))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hconst : ∑ U ∈ (T \ S).powerset.filter (fun U => U.card = j), g (S.card + U.card) =
      ∑ U ∈ (T \ S).powerset.filter (fun U => U.card = j), g (S.card + j) := by
    refine Finset.sum_congr rfl ?_
    intro U hU
    rw [(Finset.mem_filter.mp hU).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hpc : (T \ S).powerset.filter (fun U => U.card = j) = (T \ S).powersetCard j := by
    rw [Finset.powersetCard_eq_filter]
  rw [hpc, Finset.card_powersetCard]
  have hcd' : (T \ S).card = T.card - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]
  rw [hcd']
  exact mul_comm _ _

/-! ### Reading a duplicate-free support list -/

def coeffAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: t, w => if p.1 = w then p.2 else coeffAt t w

def keysDistinct : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: t => t.all (fun q => q.1 != p.1) && keysDistinct t

def entryOk (M : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.2 < 3) && decide (p.1 ≤ M) &&
    decide (p.1 % 8 = 0 ∨ p.1 % 8 = 2 ∨ p.1 % 8 = 5 ∨ p.1 % 8 = 7)

def entriesOk (M : ℕ) (data : List (ℕ × ℕ)) : Bool :=
  data.all (entryOk M)

def termSym (M s : ℕ) (p : ℕ × ℕ) : ℕ :=
  if s ≤ p.1 then p.2 * chooseMod3 (M - s) (p.1 - s) else 0

def momentSym (M s : ℕ) (data : List (ℕ × ℕ)) : ℕ :=
  (data.map (termSym M s)).sum % 3

def symOk (M L : ℕ) (data : List (ℕ × ℕ)) : Bool :=
  keysDistinct data && entriesOk M data && decide (coeffAt data 0 = 1) &&
    (List.range L).all (fun s => decide (momentSym M s data = 0))

lemma keysDistinct_pairwise :
    ∀ data : List (ℕ × ℕ), keysDistinct data = true →
      data.Pairwise (fun p q => p.1 ≠ q.1)
  | [], _ => List.Pairwise.nil
  | p :: t, h => by
      simp only [keysDistinct, Bool.and_eq_true, List.all_eq_true] at h
      refine List.Pairwise.cons ?_ (keysDistinct_pairwise t h.2)
      intro q hq
      have := h.1 q hq
      exact ne_comm.mp (by simpa using this)

lemma coeffAt_cons (p : ℕ × ℕ) (t : List (ℕ × ℕ)) (w : ℕ) :
    coeffAt (p :: t) w = if p.1 = w then p.2 else coeffAt t w := rfl

lemma coeffAt_of_mem {data : List (ℕ × ℕ)} {w a : ℕ}
    (hpair : data.Pairwise (fun p q => p.1 ≠ q.1)) (hmem : (w, a) ∈ data) :
    coeffAt data w = a := by
  induction data with
  | nil => cases hmem
  | cons p t ih =>
      simp only [List.pairwise_cons] at hpair
      simp only [List.mem_cons] at hmem
      rw [coeffAt_cons]
      rcases hmem with rfl | hmem
      · simp
      · have hne : p.1 ≠ w := hpair.1 (w, a) hmem
        simp [hne]
        exact ih hpair.2 hmem

lemma coeffAt_eq_zero_of_forall_not {data : List (ℕ × ℕ)} {w : ℕ}
    (h : ∀ a, (w, a) ∉ data) : coeffAt data w = 0 := by
  induction data with
  | nil => rfl
  | cons p t ih =>
      have hne : p.1 ≠ w := by
        intro hw
        exact h p.2 (List.mem_cons.mpr (Or.inl (Prod.ext hw.symm rfl)))
      rw [coeffAt_cons, if_neg hne]
      exact ih (fun a ha => h a (by simp [ha]))

lemma entryOk_spec {M : ℕ} {p : ℕ × ℕ} (h : entryOk M p = true) :
    p.2 < 3 ∧ p.1 ≤ M ∧ weightOk p.1 := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  refine ⟨ha, hb, ?_⟩
  simpa [weightOk] using hc

lemma coeffAt_zero_of_not_weightOk {M : ℕ} {data : List (ℕ × ℕ)}
    (hok : entriesOk M data = true) {w : ℕ} (hw : ¬ weightOk w) :
    coeffAt data w = 0 := by
  apply coeffAt_eq_zero_of_forall_not
  intro a hmem
  have hent := (List.all_eq_true.mp hok) (w, a) hmem
  have hspec := entryOk_spec hent
  exact hw hspec.2.2

lemma coeff_lt_of_mem {M : ℕ} {data : List (ℕ × ℕ)}
    (hok : entriesOk M data = true) {p : ℕ × ℕ} (hp : p ∈ data) : p.2 < 3 ∧ p.1 ≤ M := by
  have hspec := entryOk_spec ((List.all_eq_true.mp hok) p hp)
  exact ⟨hspec.1, hspec.2.1⟩

lemma cast_termSym {M s : ℕ} {p : ℕ × ℕ} (ha : p.2 < 3) :
    ((termSym M s p : ℕ) : ZMod 3) =
      if s ≤ p.1 then (p.2 : ZMod 3) * ((M - s).choose (p.1 - s) : ZMod 3) else 0 := by
  unfold termSym
  split_ifs with hs
  · rw [chooseMod3_eq, Nat.cast_mul, natCast_mod3]
  · rfl

lemma momentSym_zmod {M s : ℕ} {data : List (ℕ × ℕ)}
    (hcoeff : ∀ p ∈ data, p.2 < 3) :
    ((momentSym M s data : ℕ) : ZMod 3) =
      (data.map fun p =>
        if s ≤ p.1 then (p.2 : ZMod 3) * ((M - s).choose (p.1 - s) : ZMod 3) else 0).sum := by
  unfold momentSym
  induction data with
  | nil => simp
  | cons p t ih =>
    have hp : p ∈ p :: t := List.Mem.head _
    have iht := ih (fun q hq => hcoeff q (List.Mem.tail _ hq))
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    rw [natCast_mod3, Nat.cast_add, cast_termSym (hcoeff p hp)]
    rw [← natCast_mod3 ((t.map (termSym M s)).sum), iht]

lemma binomSum_eq_list {M s : ℕ} (data : List (ℕ × ℕ))
    (hpair : data.Pairwise (fun p q => p.1 ≠ q.1))
    (hbound : ∀ p ∈ data, p.1 ≤ M) (hs : s ≤ M) :
    ∑ j ∈ Finset.range (M - s + 1),
        (coeffAt data (s + j) : ZMod 3) * ((M - s).choose j : ZMod 3) =
      (data.map fun p =>
        if s ≤ p.1 then (p.2 : ZMod 3) * ((M - s).choose (p.1 - s) : ZMod 3) else 0).sum := by
  induction data with
  | nil =>
      simp only [coeffAt, List.find?, List.map_nil, List.sum_nil]
      apply Finset.sum_eq_zero
      intro j _
      simp
  | cons p t ih =>
      simp only [List.pairwise_cons] at hpair
      have hbound_t : ∀ q ∈ t, q.1 ≤ M := fun q hq => hbound q (by simp [hq])
      have ih' := ih hpair.2 hbound_t
      simp_rw [coeffAt_cons]
      simp only [List.map_cons, List.sum_cons]
      have hpM : p.1 ≤ M := hbound p (by simp)
      -- split the range sum into the p.1 slot and the rest
      have hrest : ∑ j ∈ Finset.range (M - s + 1),
          ((if p.1 = s + j then p.2 else coeffAt t (s + j) : ℕ) : ZMod 3) *
            ((M - s).choose j : ZMod 3) =
          (if s ≤ p.1 then (p.2 : ZMod 3) * ((M - s).choose (p.1 - s) : ZMod 3) else 0) +
            ∑ j ∈ Finset.range (M - s + 1),
              (coeffAt t (s + j) : ZMod 3) * ((M - s).choose j : ZMod 3) := by
        -- The `if s+j = p.1` agrees with coeffAt t plus a single spike,
        -- because p.1 is not a key of t.
        have hnot : coeffAt t p.1 = 0 := by
          apply coeffAt_eq_zero_of_forall_not
          intro a hmem
          exact hpair.1 (p.1, a) hmem rfl
        by_cases hsp : s ≤ p.1
        · have hj : p.1 - s ∈ Finset.range (M - s + 1) := by
            rw [Finset.mem_range]
            omega
          have hspike : ∑ j ∈ Finset.range (M - s + 1),
              ((if p.1 = s + j then p.2 else 0 : ℕ) : ZMod 3) *
                ((M - s).choose j : ZMod 3) =
              (p.2 : ZMod 3) * ((M - s).choose (p.1 - s) : ZMod 3) := by
            refine Eq.trans (Finset.sum_eq_single_of_mem (p.1 - s) hj ?_) ?_
            · intro j _ hjne
              have hne : p.1 ≠ s + j := by
                intro heq
                apply hjne
                omega
              rw [if_neg hne]
              simp
            · have hadd : p.1 = s + (p.1 - s) := by omega
              rw [if_pos hadd]
          have hsplit : ∀ j ∈ Finset.range (M - s + 1),
              ((if p.1 = s + j then p.2 else coeffAt t (s + j) : ℕ) : ZMod 3) =
                ((if p.1 = s + j then (p.2 : ℕ) else 0 : ℕ) : ZMod 3) +
                  (coeffAt t (s + j) : ZMod 3) := by
            intro j _
            by_cases heq : p.1 = s + j
            · rw [if_pos heq, if_pos heq]
              have heq' : s + j = p.1 := heq.symm
              rw [heq', hnot]
              simp
            · rw [if_neg heq, if_neg heq]
              simp
          rw [Finset.sum_congr rfl (fun j hj => by rw [hsplit j hj, add_mul])]
          rw [Finset.sum_add_distrib, hspike]
          simp [hsp]
        · have hnone : ∀ j ∈ Finset.range (M - s + 1), p.1 ≠ s + j := by
            intro j _ 
            omega
          have hleft : ∑ j ∈ Finset.range (M - s + 1),
              ((if p.1 = s + j then p.2 else coeffAt t (s + j) : ℕ) : ZMod 3) *
                ((M - s).choose j : ZMod 3) =
              ∑ j ∈ Finset.range (M - s + 1),
                (coeffAt t (s + j) : ZMod 3) * ((M - s).choose j : ZMod 3) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [hnone j hj]
          rw [hleft]
          simp [hsp, zero_add]
      rw [hrest, ih']

lemma symE14_coeff_coupled (M : ℕ) (s : Finset (Fin M)) :
    (symE14 M).coeff s = (CoupledEquiv.symE14 M).coeff s := by
  simp [symE14, CoupledEquiv.symE14]

lemma symE14_originDegree_eq (M : ℕ) :
    CoupledEquiv.originDegree (symE14 M) =
      CoupledEquiv.originDegree (CoupledEquiv.symE14 M) :=
  CoupledEquiv.originDegree_coeff (symE14_coeff_coupled M)

lemma symE14_originDegree_succ (M : ℕ) :
    CoupledEquiv.originDegree (symE14 M) ≤
      CoupledEquiv.originDegree (symE14 (M + 1)) := by
  rw [symE14_originDegree_eq, symE14_originDegree_eq]
  exact CoupledEquiv.symE14_originDegree_mono M

lemma symE14_originDegree_mono_le {m M : ℕ} (h : m ≤ M) :
    CoupledEquiv.originDegree (symE14 m) ≤ CoupledEquiv.originDegree (symE14 M) := by
  have hstep : ∀ n, CoupledEquiv.originDegree (symE14 m) ≤
      CoupledEquiv.originDegree (symE14 (m + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      exact le_trans ih (symE14_originDegree_succ (m + n))
  have hle := hstep (M - m)
  rwa [Nat.add_sub_of_le h] at hle

theorem symCert_degree (M L : ℕ) (data : List (ℕ × ℕ))
    (h : symOk M L data = true) :
    L ≤ CoupledEquiv.originDegree (symE14 M) := by
  classical
  simp only [symOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hkeys, hent⟩, hzero⟩, hmom⟩ := h
  have hpair := keysDistinct_pairwise data hkeys
  by_contra hlt
  have hk : CoupledEquiv.originDegree (symE14 M) < L := Nat.lt_of_not_ge hlt
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec (symE14 M)
  let α : ℕ → ZMod 3 := fun w => coeffAt data w
  have hα0 : α 0 = 1 := by simpa [α, hzero]
  have hαbad : ∀ w, ¬ weightOk w → α w = 0 := by
    intro w hw
    have h0 := coeffAt_zero_of_not_weightOk hent hw
    simp [α, h0]
  have hbound : ∀ p ∈ data, p.1 ≤ M := fun p hp => (coeff_lt_of_mem hent hp).2
  have hlt3 : ∀ p ∈ data, p.2 < 3 := fun p hp => (coeff_lt_of_mem hent hp).1
  have hsepSum : ∑ V ∈ (univ : Finset (Fin M)).powerset,
      α V.card * bpEval P (indicator V) = 1 := by
    have hempty : (∅ : Finset (Fin M)) ∈ univ.powerset := by simp
    refine Eq.trans (Finset.sum_eq_single (∅ : Finset (Fin M)) ?_ ?_) ?_
    · intro V _ hne
      by_cases hok : weightOk V.card
      · have hneV : V.Nonempty := by
          rw [← Finset.card_pos]
          have : V.card ≠ 0 := by
            intro h0
            exact hne (Finset.card_eq_zero.mp h0)
          omega
        have hx := indicator_ne_zero_of_nonempty hneV
        have hq : eval (symE14 M) (bSupp (indicator V)) = 0 := by
          rw [bSupp_indicator]
          exact symE14_eval_zero_of_weightOk hok
        have hbp := hsep.2 (indicator V) hx hq
        simp [hbp]
      · simp [hαbad V.card hok]
    · intro hnot
      exact (hnot hempty).elim
    · simp [Finset.card_empty, indicator_empty, hsep.1, hα0]
  have hkill : ∑ V ∈ (univ : Finset (Fin M)).powerset,
      α V.card * bpEval P (indicator V) = 0 := by
    simp_rw [bpEval_indicator]
    have hL : ∑ V ∈ univ.powerset, α V.card * ∑ S ∈ V.powerset, P.coeff S =
        ∑ V ∈ univ.powerset, ∑ S ∈ univ.powerset,
          if S ⊆ V then α V.card * P.coeff S else 0 := by
      refine Finset.sum_congr rfl ?_
      intro V _
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      have hfilt : univ.powerset.filter (fun S => S ⊆ V) = V.powerset := by
        ext S
        simp [Finset.mem_powerset]
      rw [hfilt]
    rw [hL, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hdeg : CoupledEquiv.originDegree (symE14 M) < S.card
    · apply Finset.sum_eq_zero
      intro V _
      by_cases hsub : S ⊆ V
      · simp [hsub, P.deg_le S hdeg]
      · simp [hsub]
    · have hcard : S.card < L := by omega
      have hsM : S.card ≤ M := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hmomS : ∑ V ∈ univ.powerset.filter (fun V => S ⊆ V), α V.card = 0 := by
        rw [sum_ext_card (univ : Finset (Fin M)) S (Finset.subset_univ _) α]
        have hbin := binomSum_eq_list data hpair hbound hsM
        have hz := momentSym_zmod (M := M) (s := S.card) hlt3
        have hzeroS : momentSym M S.card data = 0 := hmom S.card (List.mem_range.mpr hcard)
        rw [hzeroS, Nat.cast_zero] at hz
        -- sum_ext gives ∑ j, α(s+j) * C. binomSum says that equals the list sum.
        -- hz says the list sum is 0.
        have huniv : (univ : Finset (Fin M)).card = M := by simp
        rw [huniv] at *
        rw [hbin, ← hz]
      have hpull : ∑ V ∈ univ.powerset,
          (if S ⊆ V then α V.card * P.coeff S else 0) =
          P.coeff S * ∑ V ∈ univ.powerset.filter (fun V => S ⊆ V), α V.card := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro V _
        by_cases hsub : S ⊆ V <;> simp [hsub, mul_comm]
      rw [hpull, hmomS, mul_zero]
  exact one_ne_zero (hsepSum.symm.trans hkill)

/-! ### Two-block layer certificates -/

def lowSet {M : ℕ} (a : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun i => i.val < a)

def highSet {M : ℕ} (a : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun i => a ≤ i.val)

lemma low_high_disjoint {M a : ℕ} : Disjoint (lowSet a : Finset (Fin M)) (highSet a) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp [lowSet, highSet] at hi hj
  omega

lemma low_high_union {M a : ℕ} (ha : a ≤ M) :
    (lowSet a : Finset (Fin M)) ∪ highSet a = univ := by
  ext i
  simp [lowSet, highSet]
  omega

lemma lowSet_card {M a : ℕ} (ha : a ≤ M) : (lowSet a : Finset (Fin M)).card = a := by
  classical
  let e : Fin a ↪ Fin M :=
    ⟨fun i => (⟨i.val, by have hi := i.isLt; omega⟩ : Fin M), fun i j h => by
      apply Fin.ext
      exact congrArg (Fin.val : Fin M → ℕ) h⟩
  have himage : (lowSet a : Finset (Fin M)) = Finset.univ.map e := by
    ext x
    constructor
    · intro hx
      have hx' : x.val < a := by simpa [lowSet] using hx
      refine Finset.mem_map.mpr ⟨⟨x.val, hx'⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      simp [lowSet]
      exact i.isLt
  rw [himage, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma highSet_card {M a : ℕ} (ha : a ≤ M) :
    (highSet a : Finset (Fin M)).card = M - a := by
  have hcard := Finset.card_union_of_disjoint (low_high_disjoint (M := M) (a := a))
  rw [low_high_union ha, Finset.card_univ, Fintype.card_fin, lowSet_card ha] at hcard
  omega

def lowPart {M : ℕ} (a : ℕ) (S : Finset (Fin M)) : Finset (Fin M) :=
  S.filter (fun i => i.val < a)

def highPart {M : ℕ} (a : ℕ) (S : Finset (Fin M)) : Finset (Fin M) :=
  S.filter (fun i => a ≤ i.val)

lemma lowPart_subset {M a : ℕ} (S : Finset (Fin M)) :
    lowPart a S ⊆ lowSet a := by
  intro i hi
  simp [lowPart, lowSet] at hi ⊢
  exact hi.2

lemma highPart_subset {M a : ℕ} (S : Finset (Fin M)) :
    highPart a S ⊆ highSet a := by
  intro i hi
  simp [highPart, highSet] at hi ⊢
  exact hi.2

lemma parts_card {M a : ℕ} (S : Finset (Fin M)) :
    S.card = (lowPart a S).card + (highPart a S).card := by
  classical
  have hdisj : Disjoint (lowPart a S) (highPart a S) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp [lowPart, highPart] at hi hj
    omega
  have hunion : lowPart a S ∪ highPart a S = S := by
    ext i
    simp [lowPart, highPart]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      by_cases h : i.val < a
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, by omega⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  exact hcard

def betaAt : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | p :: t, i, j => if p.1 = i ∧ p.2.1 = j then p.2.2 else betaAt t i j

lemma betaAt_cons (p : ℕ × ℕ × ℕ) (t : List (ℕ × ℕ × ℕ)) (i j : ℕ) :
    betaAt (p :: t) i j = if p.1 = i ∧ p.2.1 = j then p.2.2 else betaAt t i j := rfl

def betaDistinct : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | p :: t =>
      t.all (fun q => decide (p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1)) && betaDistinct t

lemma betaDistinct_pairwise :
    ∀ data : List (ℕ × ℕ × ℕ), betaDistinct data = true →
      data.Pairwise (fun p q => p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1)
  | [], _ => List.Pairwise.nil
  | p :: t, h => by
      simp only [betaDistinct, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact List.Pairwise.cons h.1 (betaDistinct_pairwise t h.2)

def betaEntryOk (a b : ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  decide (p.2.2 < 3) && decide (p.1 ≤ a) && decide (p.2.1 ≤ b) &&
    decide ((p.1 + p.2.1) % 8 = 0 ∨ (p.1 + p.2.1) % 8 = 2 ∨
      (p.1 + p.2.1) % 8 = 5 ∨ (p.1 + p.2.1) % 8 = 7)

def betaEntriesOk (a b : ℕ) (data : List (ℕ × ℕ × ℕ)) : Bool :=
  data.all (betaEntryOk a b)

lemma betaEntry_spec {a b : ℕ} {p : ℕ × ℕ × ℕ} (h : betaEntryOk a b p = true) :
    p.2.2 < 3 ∧ p.1 ≤ a ∧ p.2.1 ≤ b ∧ weightOk (p.1 + p.2.1) := by
  simp only [betaEntryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hi⟩, hj⟩, hw⟩ := h
  exact ⟨hc, hi, hj, by simpa [weightOk] using hw⟩

def termBlock (a b s1 s2 : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  if s1 ≤ p.1 ∧ s2 ≤ p.2.1 then
    p.2.2 * chooseMod3 (a - s1) (p.1 - s1) * chooseMod3 (b - s2) (p.2.1 - s2)
  else 0

def momentBlock (a b s1 s2 : ℕ) (data : List (ℕ × ℕ × ℕ)) : ℕ :=
  (data.map (termBlock a b s1 s2)).sum % 3

def rectMod (a b s1 s2 : ℕ) (data : List (ℕ × ℕ × ℕ)) : ℕ :=
  ((List.range (a - s1 + 1)).map fun i =>
    (((List.range (b - s2 + 1)).map fun j =>
      betaAt data (s1 + i) (s2 + j) *
        chooseMod3 (a - s1) i * chooseMod3 (b - s2) j).sum) % 3).sum % 3

def blockSplitsOk (a b L : ℕ) (data : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range L).all fun d =>
    (List.range (d + 1)).all fun s1 =>
      let s2 := d - s1
      if decide (s1 ≤ a) && decide (s2 ≤ b) then
        decide (momentBlock a b s1 s2 data = 0)
      else true

def blockOk (a b L : ℕ) (data : List (ℕ × ℕ × ℕ)) : Bool :=
  betaDistinct data && betaEntriesOk a b data && decide (betaAt data 0 0 = 1) &&
    blockSplitsOk a b L data

lemma cast_termBlock {a b s1 s2 : ℕ} {p : ℕ × ℕ × ℕ} :
    ((termBlock a b s1 s2 p : ℕ) : ZMod 3) =
      if s1 ≤ p.1 ∧ s2 ≤ p.2.1 then
        (p.2.2 : ZMod 3) * ((a - s1).choose (p.1 - s1) : ZMod 3) *
          ((b - s2).choose (p.2.1 - s2) : ZMod 3)
      else 0 := by
  unfold termBlock
  split_ifs with hs
  · rw [chooseMod3_eq, chooseMod3_eq, Nat.cast_mul, Nat.cast_mul, natCast_mod3, natCast_mod3]
  · rfl

lemma momentBlock_zmod {a b s1 s2 : ℕ} {data : List (ℕ × ℕ × ℕ)} :
    ((momentBlock a b s1 s2 data : ℕ) : ZMod 3) =
      (data.map fun p =>
        if s1 ≤ p.1 ∧ s2 ≤ p.2.1 then
          (p.2.2 : ZMod 3) * ((a - s1).choose (p.1 - s1) : ZMod 3) *
            ((b - s2).choose (p.2.1 - s2) : ZMod 3)
        else 0).sum := by
  unfold momentBlock
  induction data with
  | nil => simp
  | cons p t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    rw [natCast_mod3, Nat.cast_add, cast_termBlock]
    rw [← natCast_mod3 ((t.map (termBlock a b s1 s2)).sum), ih]

lemma list_range_sum (n : ℕ) (f : ℕ → ZMod 3) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

def sumZ3 : List ℕ → ZMod 3
  | [] => 0
  | a :: t => (a : ZMod 3) + sumZ3 t

lemma sumZ3_mod (l : List ℕ) : ((l.sum % 3 : ℕ) : ZMod 3) = sumZ3 l := by
  induction l with
  | nil => simp [sumZ3]
  | cons a t ih =>
    rw [List.sum_cons, sumZ3, natCast_mod3 (a + t.sum), Nat.cast_add,
      ← natCast_mod3 t.sum, ih]

lemma sumZ3_append (l₁ l₂ : List ℕ) : sumZ3 (l₁ ++ l₂) = sumZ3 l₁ + sumZ3 l₂ := by
  induction l₁ with
  | nil => simp [sumZ3]
  | cons a t ih =>
    simp [sumZ3, ih, add_assoc]

lemma sumZ3_range (n : ℕ) (f : ℕ → ℕ) :
    sumZ3 ((List.range n).map f) = ∑ i ∈ Finset.range n, (f i : ZMod 3) := by
  induction n with
  | zero => simp [sumZ3]
  | succ n ih =>
    rw [List.range_succ, List.map_append, sumZ3_append, ih, Finset.sum_range_succ,
      List.map_singleton]
    simp [sumZ3]

lemma rectTerm_cast (a b s1 s2 i j : ℕ) (data : List (ℕ × ℕ × ℕ)) :
    ((betaAt data (s1 + i) (s2 + j) * chooseMod3 (a - s1) i *
        chooseMod3 (b - s2) j : ℕ) : ZMod 3) =
      (betaAt data (s1 + i) (s2 + j) : ZMod 3) *
        ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) := by
  rw [chooseMod3_eq, chooseMod3_eq, Nat.cast_mul, Nat.cast_mul, natCast_mod3, natCast_mod3]

lemma rectMod_zmod {a b s1 s2 : ℕ} (data : List (ℕ × ℕ × ℕ))
    (hs1 : s1 ≤ a) (hs2 : s2 ≤ b) :
    ((rectMod a b s1 s2 data : ℕ) : ZMod 3) =
      ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
        (betaAt data (s1 + i) (s2 + j) : ZMod 3) *
          ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) := by
  let inner : ℕ → List ℕ := fun i =>
    (List.range (b - s2 + 1)).map fun j =>
      betaAt data (s1 + i) (s2 + j) * chooseMod3 (a - s1) i * chooseMod3 (b - s2) j
  let zinner : ℕ → ℕ → ZMod 3 := fun i j =>
    (betaAt data (s1 + i) (s2 + j) : ZMod 3) *
      ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3)
  have hinner : ∀ i, sumZ3 (inner i) = ∑ j ∈ Finset.range (b - s2 + 1), zinner i j := by
    intro i
    rw [sumZ3_range]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact rectTerm_cast a b s1 s2 i j data
  have hmod : ((rectMod a b s1 s2 data : ℕ) : ZMod 3) = sumZ3
      ((List.range (a - s1 + 1)).map fun i => (inner i).sum % 3) := by
    unfold rectMod
    rw [sumZ3_mod]
  rw [hmod]
  rw [sumZ3_range (a - s1 + 1) (fun i => (inner i).sum % 3)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [sumZ3_mod (inner i), hinner]

lemma betaAt_zero_of_not {data : List (ℕ × ℕ × ℕ)} {i j : ℕ}
    (h : ∀ c, (i, j, c) ∉ data) : betaAt data i j = 0 := by
  induction data with
  | nil => rfl
  | cons p t ih =>
      rw [betaAt_cons]
      have hne : ¬ (p.1 = i ∧ p.2.1 = j) := by
        intro hp
        apply h p.2.2
        refine List.mem_cons.mpr (Or.inl ?_)
        obtain ⟨i', j', c⟩ := p
        simp only at hp
        simp [hp]
      rw [if_neg hne]
      exact ih (fun c hc => h c (List.mem_cons.mpr (Or.inr hc)))

lemma betaAt_zero_of_not_weightOk {a b : ℕ} {data : List (ℕ × ℕ × ℕ)}
    (hok : betaEntriesOk a b data = true) {i j : ℕ} (hw : ¬ weightOk (i + j)) :
    betaAt data i j = 0 := by
  apply betaAt_zero_of_not
  intro c hmem
  exact hw (betaEntry_spec ((List.all_eq_true.mp hok) (i, j, c) hmem)).2.2.2

lemma blockBinom_eq_list {a b s1 s2 : ℕ} (data : List (ℕ × ℕ × ℕ))
    (hpair : data.Pairwise (fun p q => p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1))
    (hbound : ∀ p ∈ data, p.1 ≤ a ∧ p.2.1 ≤ b) (hs1 : s1 ≤ a) (hs2 : s2 ≤ b) :
    ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
        (betaAt data (s1 + i) (s2 + j) : ZMod 3) *
          ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) =
      (data.map fun p =>
        if s1 ≤ p.1 ∧ s2 ≤ p.2.1 then
          (p.2.2 : ZMod 3) * ((a - s1).choose (p.1 - s1) : ZMod 3) *
            ((b - s2).choose (p.2.1 - s2) : ZMod 3)
        else 0).sum := by
  induction data with
  | nil =>
      simp only [betaAt, List.map_nil, List.sum_nil]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp
  | cons p t ih =>
      simp only [List.pairwise_cons] at hpair
      have hbound_t : ∀ q ∈ t, q.1 ≤ a ∧ q.2.1 ≤ b := fun q hq => hbound q (by simp [hq])
      have ih' := ih hpair.2 hbound_t
      simp_rw [betaAt_cons]
      simp only [List.map_cons, List.sum_cons]
      have hpB : p.1 ≤ a ∧ p.2.1 ≤ b := hbound p (by simp)
      have htail0 : betaAt t p.1 p.2.1 = 0 := by
        apply betaAt_zero_of_not
        intro c hc
        have hq := hpair.1 (p.1, p.2.1, c) hc
        simp at hq
      have hcell : ∀ i ∈ Finset.range (a - s1 + 1), ∀ j ∈ Finset.range (b - s2 + 1),
          ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else betaAt t (s1 + i) (s2 + j) : ℕ) :
              ZMod 3) =
            ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else 0 : ℕ) : ZMod 3) +
              (betaAt t (s1 + i) (s2 + j) : ZMod 3) := by
        intro i _ j _
        by_cases heq : p.1 = s1 + i ∧ p.2.1 = s2 + j
        · rw [if_pos heq, if_pos heq]
          rcases heq with ⟨hi, hj⟩
          rw [← hi, ← hj, htail0]
          simp
        · rw [if_neg heq, if_neg heq]
          simp
      have hsplit : ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
          ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else
              betaAt t (s1 + i) (s2 + j) : ℕ) : ZMod 3) *
            ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) =
          ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
            ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else 0 : ℕ) : ZMod 3) *
              ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) +
          ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
            (betaAt t (s1 + i) (s2 + j) : ZMod 3) *
              ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) := by
        have hinner : ∀ i ∈ Finset.range (a - s1 + 1),
            ∑ j ∈ Finset.range (b - s2 + 1),
              ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else
                  betaAt t (s1 + i) (s2 + j) : ℕ) : ZMod 3) *
                ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) =
            ∑ j ∈ Finset.range (b - s2 + 1),
              ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else 0 : ℕ) : ZMod 3) *
                ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) +
            ∑ j ∈ Finset.range (b - s2 + 1),
              (betaAt t (s1 + i) (s2 + j) : ZMod 3) *
                ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) := by
          intro i hi
          rw [Finset.sum_congr rfl (fun j hj => by rw [hcell i hi j hj, add_mul, add_mul])]
          rw [Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      by_cases hsp : s1 ≤ p.1 ∧ s2 ≤ p.2.1
      · have hspike : ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
            ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else 0 : ℕ) : ZMod 3) *
              ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) =
            (p.2.2 : ZMod 3) * ((a - s1).choose (p.1 - s1) : ZMod 3) *
              ((b - s2).choose (p.2.1 - s2) : ZMod 3) := by
          have hi : p.1 - s1 ∈ Finset.range (a - s1 + 1) := by
            rw [Finset.mem_range]
            omega
          have hj : p.2.1 - s2 ∈ Finset.range (b - s2 + 1) := by
            rw [Finset.mem_range]
            omega
          refine Eq.trans (Finset.sum_eq_single_of_mem (p.1 - s1) hi ?_) ?_
          · intro i _ hine
            apply Finset.sum_eq_zero
            intro j _
            have hne : ¬ (p.1 = s1 + i ∧ p.2.1 = s2 + j) := by
              intro heq
              apply hine
              omega
            rw [if_neg hne]
            simp
          · refine Eq.trans (Finset.sum_eq_single_of_mem (p.2.1 - s2) hj ?_) ?_
            · intro j _ hjne
              have hne : ¬ (p.1 = s1 + (p.1 - s1) ∧ p.2.1 = s2 + j) := by
                intro heq
                apply hjne
                omega
              rw [if_neg hne]
              simp
            · have hadd1 : p.1 = s1 + (p.1 - s1) := by omega
              have hadd2 : p.2.1 = s2 + (p.2.1 - s2) := by omega
              rw [if_pos ⟨hadd1, hadd2⟩]
        rw [hsplit, hspike, ih']
        simp [hsp]
      · have hnone : ∀ i ∈ Finset.range (a - s1 + 1), ∀ j ∈ Finset.range (b - s2 + 1),
            ¬ (p.1 = s1 + i ∧ p.2.1 = s2 + j) := by
          intro i _ j _ heq
          exact hsp ⟨by omega, by omega⟩
        have hleft : ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
            ((if p.1 = s1 + i ∧ p.2.1 = s2 + j then p.2.2 else
                betaAt t (s1 + i) (s2 + j) : ℕ) : ZMod 3) *
              ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) =
            ∑ i ∈ Finset.range (a - s1 + 1), ∑ j ∈ Finset.range (b - s2 + 1),
              (betaAt t (s1 + i) (s2 + j) : ZMod 3) *
                ((a - s1).choose i : ZMod 3) * ((b - s2).choose j : ZMod 3) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [if_neg (hnone i hi j hj)]
        rw [hleft, ih']
        simp [hsp, zero_add]

lemma parts_union {M a : ℕ} (S : Finset (Fin M)) :
    lowPart a S ∪ highPart a S = S := by
  ext i
  simp only [lowPart, highPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hi
    by_cases h : i.val < a
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hi, by omega⟩

lemma lowPart_mono {M a : ℕ} {S V : Finset (Fin M)} (h : S ⊆ V) :
    lowPart a S ⊆ lowPart a V := by
  intro i hi
  simp only [lowPart, Finset.mem_filter] at hi ⊢
  exact ⟨h hi.1, hi.2⟩

lemma highPart_mono {M a : ℕ} {S V : Finset (Fin M)} (h : S ⊆ V) :
    highPart a S ⊆ highPart a V := by
  intro i hi
  simp only [highPart, Finset.mem_filter] at hi ⊢
  exact ⟨h hi.1, hi.2⟩

lemma lowPart_low_high {M a : ℕ} {X Y : Finset (Fin M)}
    (hX : X ⊆ lowSet a) (hY : Y ⊆ highSet a) : lowPart a (X ∪ Y) = X := by
  ext i
  simp only [lowPart, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hXY, hi⟩
    rcases hXY with hx | hy
    · exact hx
    · have : a ≤ i.val := by simpa [highSet] using hY hy
      omega
  · intro hx
    exact ⟨Or.inl hx, by simpa [lowSet] using hX hx⟩

lemma highPart_low_high {M a : ℕ} {X Y : Finset (Fin M)}
    (hX : X ⊆ lowSet a) (hY : Y ⊆ highSet a) : highPart a (X ∪ Y) = Y := by
  ext i
  simp only [highPart, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hXY, hi⟩
    rcases hXY with hx | hy
    · have : i.val < a := by simpa [lowSet] using hX hx
      omega
    · exact hy
  · intro hy
    exact ⟨Or.inr hy, by simpa [highSet] using hY hy⟩

lemma union_sdiff_cancel_of_disjoint {M : ℕ} {A B : Finset (Fin M)} (h : Disjoint A B) :
    (A ∪ B) \ A = B := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hx, hn⟩
    rcases hx with hx | hx
    · exact absurd hx hn
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun hA => (Finset.disjoint_left.mp h) hA hx⟩

lemma union_sdiff_of_subset {M : ℕ} {A B : Finset (Fin M)} (h : A ⊆ B) :
    A ∪ (B \ A) = B := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hx | ⟨hx, _⟩)
    · exact h hx
    · exact hx
  · intro hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr ⟨hx, hxA⟩

lemma lowPart_extend {M a : ℕ} (S U W : Finset (Fin M))
    (hU : U ⊆ lowSet a \ lowPart a S) (hW : W ⊆ highSet a \ highPart a S) :
    lowPart a (S ∪ U ∪ W) = lowPart a S ∪ U := by
  ext i
  simp only [lowPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hi⟩
    rcases hmem with (hS | hUmem) | hWmem
    · exact Or.inl ⟨hS, hi⟩
    · exact Or.inr hUmem
    · have hWi : a ≤ i.val ∧ i ∉ highPart a S := by
        simpa [highSet, Finset.mem_sdiff, Finset.mem_filter] using hW hWmem
      omega
  · rintro (⟨hS, hi⟩ | hUmem)
    · exact ⟨Or.inl (Or.inl hS), hi⟩
    · have hi : i.val < a ∧ i ∉ lowPart a S := by
        simpa [lowSet, Finset.mem_sdiff, Finset.mem_filter] using hU hUmem
      exact ⟨Or.inl (Or.inr hUmem), hi.1⟩

lemma highPart_extend {M a : ℕ} (S U W : Finset (Fin M))
    (hU : U ⊆ lowSet a \ lowPart a S) (hW : W ⊆ highSet a \ highPart a S) :
    highPart a (S ∪ U ∪ W) = highPart a S ∪ W := by
  ext i
  simp only [highPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hi⟩
    rcases hmem with (hS | hUmem) | hWmem
    · exact Or.inl ⟨hS, hi⟩
    · have hUi : i.val < a ∧ i ∉ lowPart a S := by
        simpa [lowSet, Finset.mem_sdiff, Finset.mem_filter] using hU hUmem
      omega
    · exact Or.inr hWmem
  · rintro (⟨hS, hi⟩ | hWmem)
    · exact ⟨Or.inl (Or.inl hS), hi⟩
    · have hi : a ≤ i.val ∧ i ∉ highPart a S := by
        simpa [highSet, Finset.mem_sdiff, Finset.mem_filter] using hW hWmem
      exact ⟨Or.inr hWmem, hi.1⟩

lemma disjoint_low_extension {M a : ℕ} {S U : Finset (Fin M)}
    (hU : U ⊆ lowSet a \ lowPart a S) : Disjoint (lowPart a S) U := by
  rw [Finset.disjoint_left]
  intro i hi hUi
  exact (Finset.mem_sdiff.mp (hU hUi)).2 hi

lemma disjoint_high_extension {M a : ℕ} {S W : Finset (Fin M)}
    (hW : W ⊆ highSet a \ highPart a S) : Disjoint (highPart a S) W := by
  rw [Finset.disjoint_left]
  intro i hi hWi
  exact (Finset.mem_sdiff.mp (hW hWi)).2 hi

lemma block_reindex {M a : ℕ} (g : ℕ → ℕ → ZMod 3) (f : Finset (Fin M) → ZMod 3) :
    ∑ X ∈ (lowSet a : Finset (Fin M)).powerset,
      ∑ Y ∈ (highSet a : Finset (Fin M)).powerset, g X.card Y.card * f (X ∪ Y) =
      ∑ V ∈ (univ : Finset (Fin M)).powerset,
        g (lowPart a V).card (highPart a V).card * f V := by
  classical
  let s := (lowSet a : Finset (Fin M)).powerset
  let t := (highSet a : Finset (Fin M)).powerset
  refine (Finset.sum_product (s := s) (t := t)
    (f := fun p : Finset (Fin M) × Finset (Fin M) =>
      g p.1.card p.2.card * f (p.1 ∪ p.2))).symm.trans ?_
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro p hp q hq hunion
    obtain ⟨hXp, hYp⟩ := Finset.mem_product.mp hp
    obtain ⟨hXq, hYq⟩ := Finset.mem_product.mp hq
    have hXp' : p.1 ⊆ lowSet a := Finset.mem_powerset.mp hXp
    have hYp' : p.2 ⊆ highSet a := Finset.mem_powerset.mp hYp
    have hXq' : q.1 ⊆ lowSet a := Finset.mem_powerset.mp hXq
    have hYq' : q.2 ⊆ highSet a := Finset.mem_powerset.mp hYq
    have hX : p.1 = q.1 := by
      rw [← lowPart_low_high hXp' hYp', ← lowPart_low_high hXq' hYq', hunion]
    have hY : p.2 = q.2 := by
      rw [← highPart_low_high hXp' hYp', ← highPart_low_high hXq' hYq', hunion]
    exact Prod.ext hX hY
  · intro V _
    refine ⟨(lowPart a V, highPart a V), ?_, parts_union V⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (lowPart_subset V),
        Finset.mem_powerset.mpr (highPart_subset V)⟩
  · intro p hp
    obtain ⟨hXp, hYp⟩ := Finset.mem_product.mp hp
    rw [lowPart_low_high (Finset.mem_powerset.mp hXp) (Finset.mem_powerset.mp hYp),
      highPart_low_high (Finset.mem_powerset.mp hXp) (Finset.mem_powerset.mp hYp)]

lemma sum_powerset_card {M : ℕ} (T : Finset (Fin M)) (h : ℕ → ZMod 3) :
    ∑ U ∈ T.powerset, h U.card =
      ∑ i ∈ Finset.range (T.card + 1), h i * (T.card.choose i : ZMod 3) := by
  have hsum := sum_ext_card T ∅ (Finset.empty_subset _) h
  have hfilter : T.powerset.filter (fun V => (∅ : Finset (Fin M)) ⊆ V) = T.powerset := by
    ext V
    simp
  rw [hfilter] at hsum
  rw [Finset.card_empty] at hsum
  rw [Nat.sub_zero] at hsum
  simp only [Nat.zero_add] at hsum
  exact hsum

lemma block_config_binom {M a : ℕ} (ha : a ≤ M) (S : Finset (Fin M)) (g : ℕ → ℕ → ZMod 3) :
    ∑ V ∈ (univ : Finset (Fin M)).powerset.filter (fun V => S ⊆ V),
        g (lowPart a V).card (highPart a V).card =
      ∑ i ∈ Finset.range (a - (lowPart a S).card + 1),
        ∑ j ∈ Finset.range ((M - a) - (highPart a S).card + 1),
          g ((lowPart a S).card + i) ((highPart a S).card + j) *
            ((a - (lowPart a S).card).choose i : ZMod 3) *
            (((M - a) - (highPart a S).card).choose j : ZMod 3) := by
  classical
  let S1 := lowPart a S
  let S2 := highPart a S
  let R1 := (lowSet a : Finset (Fin M)) \ S1
  let R2 := (highSet a : Finset (Fin M)) \ S2
  have hS1 : S1 ⊆ lowSet a := lowPart_subset S
  have hS2 : S2 ⊆ highSet a := highPart_subset S
  have hR1 : R1.card = a - S1.card := by
    dsimp [R1]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS1, lowSet_card ha]
  have hR2 : R2.card = (M - a) - S2.card := by
    dsimp [R2]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS2, highSet_card ha]
  have hbij : ∑ U ∈ R1.powerset, ∑ W ∈ R2.powerset,
      g (S1.card + U.card) (S2.card + W.card) =
      ∑ V ∈ univ.powerset.filter (fun V => S ⊆ V),
        g (lowPart a V).card (highPart a V).card := by
    refine (Finset.sum_product (s := R1.powerset) (t := R2.powerset)
      (f := fun p : Finset (Fin M) × Finset (Fin M) =>
        g (S1.card + p.1.card) (S2.card + p.2.card))).symm.trans ?_
    refine Finset.sum_bij (fun p _ => S ∪ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hU, hW⟩ := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · intro p hp q hq hunion
      obtain ⟨hUp, hWp⟩ := Finset.mem_product.mp hp
      obtain ⟨hUq, hWq⟩ := Finset.mem_product.mp hq
      have hUp' : p.1 ⊆ lowSet a \ S1 := Finset.mem_powerset.mp hUp
      have hWp' : p.2 ⊆ highSet a \ S2 := Finset.mem_powerset.mp hWp
      have hUq' : q.1 ⊆ lowSet a \ S1 := Finset.mem_powerset.mp hUq
      have hWq' : q.2 ⊆ highSet a \ S2 := Finset.mem_powerset.mp hWq
      have hlow : S1 ∪ p.1 = S1 ∪ q.1 := by
        rw [← lowPart_extend S p.1 p.2 hUp' hWp', ← lowPart_extend S q.1 q.2 hUq' hWq', hunion]
      have hhigh : S2 ∪ p.2 = S2 ∪ q.2 := by
        rw [← highPart_extend S p.1 p.2 hUp' hWp', ← highPart_extend S q.1 q.2 hUq' hWq', hunion]
      have hUeq : p.1 = q.1 := by
        rw [← union_sdiff_cancel_of_disjoint (disjoint_low_extension hUp'), hlow,
          union_sdiff_cancel_of_disjoint (disjoint_low_extension hUq')]
      have hWeq : p.2 = q.2 := by
        rw [← union_sdiff_cancel_of_disjoint (disjoint_high_extension hWp'), hhigh,
          union_sdiff_cancel_of_disjoint (disjoint_high_extension hWq')]
      exact Prod.ext hUeq hWeq
    · intro V hV
      have hSV : S ⊆ V := (Finset.mem_filter.mp hV).2
      let U := lowPart a V \ S1
      let W := highPart a V \ S2
      have hUsub : U ⊆ R1 := by
        intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨lowPart_subset V (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hWsub : W ⊆ R2 := by
        intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨highPart_subset V (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      refine ⟨(U, W), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hUsub, Finset.mem_powerset.mpr hWsub⟩, ?_⟩
      have hS1V : S1 ⊆ lowPart a V := lowPart_mono hSV
      have hS2V : S2 ⊆ highPart a V := highPart_mono hSV
      have hcover : S ∪ U ∪ W = (S1 ∪ U) ∪ (S2 ∪ W) := by
        conv_lhs => rw [← parts_union (a := a) S]
        ext i
        simp only [Finset.mem_union]
        constructor
        · intro h
          rcases h with ((hl | hh) | hu) | hw
          · exact Or.inl (Or.inl hl)
          · exact Or.inr (Or.inl hh)
          · exact Or.inl (Or.inr hu)
          · exact Or.inr (Or.inr hw)
        · intro h
          rcases h with (hl | hu) | (hh | hw)
          · exact Or.inl (Or.inl (Or.inl hl))
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl (Or.inr hh))
          · exact Or.inr hw
      rw [hcover, union_sdiff_of_subset hS1V, union_sdiff_of_subset hS2V, parts_union (a := a) V]
    · intro p hp
      obtain ⟨hU, hW⟩ := Finset.mem_product.mp hp
      have hU' : p.1 ⊆ lowSet a \ S1 := Finset.mem_powerset.mp hU
      have hW' : p.2 ⊆ highSet a \ S2 := Finset.mem_powerset.mp hW
      rw [lowPart_extend S p.1 p.2 hU' hW', highPart_extend S p.1 p.2 hU' hW',
        Finset.card_union_of_disjoint (disjoint_low_extension hU'),
        Finset.card_union_of_disjoint (disjoint_high_extension hW')]
  rw [← hbij]
  have hstep : ∑ U ∈ R1.powerset, ∑ W ∈ R2.powerset,
      g (S1.card + U.card) (S2.card + W.card) =
      ∑ i ∈ Finset.range (R1.card + 1), ∑ j ∈ Finset.range (R2.card + 1),
        g (S1.card + i) (S2.card + j) * (R1.card.choose i : ZMod 3) *
          (R2.card.choose j : ZMod 3) := by
    have hW : ∀ U ∈ R1.powerset, ∑ W ∈ R2.powerset, g (S1.card + U.card) (S2.card + W.card) =
        ∑ j ∈ Finset.range (R2.card + 1),
          g (S1.card + U.card) (S2.card + j) * (R2.card.choose j : ZMod 3) := by
      intro U _
      simpa using sum_powerset_card R2 (fun j => g (S1.card + U.card) (S2.card + j))
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hW, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hU := sum_powerset_card R1
      (fun i => g (S1.card + i) (S2.card + j) * (R2.card.choose j : ZMod 3))
    have hmul : ∑ i ∈ Finset.range (R1.card + 1),
        (g (S1.card + i) (S2.card + j) * (R2.card.choose j : ZMod 3)) *
          (R1.card.choose i : ZMod 3) =
        ∑ i ∈ Finset.range (R1.card + 1),
          g (S1.card + i) (S2.card + j) * (R1.card.choose i : ZMod 3) *
            (R2.card.choose j : ZMod 3) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_right_comm]
    rw [hU, hmul]
  rw [hstep, hR1, hR2]

lemma momentBlock_zero_of_splits {a b L s1 s2 : ℕ} {data : List (ℕ × ℕ × ℕ)}
    (h : blockSplitsOk a b L data = true) (hd : s1 + s2 < L) (hs1 : s1 ≤ a) (hs2 : s2 ≤ b) :
    momentBlock a b s1 s2 data = 0 := by
  simp only [blockSplitsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h (s1 + s2) (List.mem_range.mpr hd)
  have h2 := h1 s1 (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right s1 s2)))
  have hs2eq : (s1 + s2) - s1 = s2 := Nat.add_sub_cancel_left s1 s2
  simp [hs2eq, hs1, hs2] at h2
  exact h2

theorem blockCert_degree (a b L : ℕ) (data : List (ℕ × ℕ × ℕ))
    (h : blockOk a b L data = true) :
    L ≤ CoupledEquiv.originDegree (symE14 (a + b)) := by
  classical
  simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hkeys, hent⟩, hzero⟩, hsplits⟩ := h
  have hpair := betaDistinct_pairwise data hkeys
  have hbound : ∀ p ∈ data, p.1 ≤ a ∧ p.2.1 ≤ b := by
    intro p hp
    have hspec := betaEntry_spec ((List.all_eq_true.mp hent) p hp)
    exact ⟨hspec.2.1, hspec.2.2.1⟩
  let M := a + b
  have ha : a ≤ M := Nat.le_add_right a b
  have hb : M - a = b := Nat.add_sub_cancel_left a b
  by_contra hlt
  have hk : CoupledEquiv.originDegree (symE14 M) < L := Nat.lt_of_not_ge hlt
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec (symE14 M)
  let β : ℕ → ℕ → ZMod 3 := fun i j => betaAt data i j
  have hβ0 : β 0 0 = 1 := by simp [β, hzero]
  have hβbad : ∀ i j, ¬ weightOk (i + j) → β i j = 0 := by
    intro i j hw
    simp [β, betaAt_zero_of_not_weightOk hent hw]
  have hempty : (∅ : Finset (Fin M)) ∈ (lowSet a : Finset (Fin M)).powerset := by simp
  have hemptyH : (∅ : Finset (Fin M)) ∈ (highSet a : Finset (Fin M)).powerset := by simp
  have hsepSum : ∑ X ∈ (lowSet a : Finset (Fin M)).powerset,
      ∑ Y ∈ (highSet a : Finset (Fin M)).powerset,
        β X.card Y.card * bpEval P (indicator (X ∪ Y)) = 1 := by
    refine Eq.trans (Finset.sum_eq_single (∅ : Finset (Fin M)) ?_ ?_) ?_
    · intro X hX hneX
      apply Finset.sum_eq_zero
      intro Y hY
      have hXsub : X ⊆ lowSet a := Finset.mem_powerset.mp hX
      have hYsub : Y ⊆ highSet a := Finset.mem_powerset.mp hY
      have hdisj : Disjoint X Y := by
        rw [Finset.disjoint_left]
        intro i hiX hiY
        have hdis := low_high_disjoint (M := M) (a := a)
        rw [Finset.disjoint_left] at hdis
        exact hdis (hXsub hiX) (hYsub hiY)
      have hcard : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
      have hXne : X.Nonempty := by
        rw [← Finset.card_pos]
        have hpos : X.card ≠ 0 := fun h0 => hneX (Finset.card_eq_zero.mp h0)
        omega
      have hU : (X ∪ Y).Nonempty := by
        obtain ⟨i, hi⟩ := hXne
        exact ⟨i, Finset.mem_union_left _ hi⟩
      by_cases hok : weightOk (X.card + Y.card)
      · have hx := indicator_ne_zero_of_nonempty hU
        have hok' : weightOk (X ∪ Y).card := by simpa [hcard] using hok
        have hq : eval (symE14 M) (bSupp (indicator (X ∪ Y))) = 0 := by
          rw [bSupp_indicator]
          exact symE14_eval_zero_of_weightOk hok'
        simp [hsep.2 (indicator (X ∪ Y)) hx hq]
      · simp [hβbad _ _ hok]
    · intro hnot
      exact (hnot hempty).elim
    · refine Eq.trans (Finset.sum_eq_single (∅ : Finset (Fin M)) ?_ ?_) ?_
      · intro Y hY hneY
        have hYsub : Y ⊆ highSet a := Finset.mem_powerset.mp hY
        have hYne : Y.Nonempty := by
          rw [← Finset.card_pos]
          have hpos : Y.card ≠ 0 := fun h0 => hneY (Finset.card_eq_zero.mp h0)
          omega
        by_cases hok : weightOk (0 + Y.card)
        · have hx := indicator_ne_zero_of_nonempty hYne
          have hok' : weightOk Y.card := by simpa using hok
          have hq : eval (symE14 M) (bSupp (indicator Y)) = 0 := by
            rw [bSupp_indicator]
            exact symE14_eval_zero_of_weightOk hok'
          simp [Finset.card_empty, Finset.empty_union, hsep.2 (indicator Y) hx hq]
        · simp [Finset.card_empty, hβbad 0 Y.card hok]
      · intro hnot
        exact (hnot hemptyH).elim
      · simp [Finset.card_empty, Finset.empty_union, indicator_empty, hsep.1, hβ0]
  have hkill : ∑ X ∈ (lowSet a : Finset (Fin M)).powerset,
      ∑ Y ∈ (highSet a : Finset (Fin M)).powerset,
        β X.card Y.card * bpEval P (indicator (X ∪ Y)) = 0 := by
    rw [block_reindex (a := a) β (fun V => bpEval P (indicator V))]
    simp_rw [bpEval_indicator]
    let g : Finset (Fin M) → ZMod 3 := fun V => β (lowPart a V).card (highPart a V).card
    have hL : ∑ V ∈ univ.powerset, g V * ∑ S ∈ V.powerset, P.coeff S =
        ∑ V ∈ univ.powerset, ∑ S ∈ univ.powerset,
          if S ⊆ V then g V * P.coeff S else 0 := by
      refine Finset.sum_congr rfl ?_
      intro V _
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      have hfilt : univ.powerset.filter (fun S => S ⊆ V) = V.powerset := by
        ext S
        simp [Finset.mem_powerset]
      rw [hfilt]
    rw [hL, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hdeg : CoupledEquiv.originDegree (symE14 M) < S.card
    · apply Finset.sum_eq_zero
      intro V _
      by_cases hsub : S ⊆ V
      · simp [hsub, P.deg_le S hdeg]
      · simp [hsub]
    · have hcardL : S.card < L := by omega
      let s1 := (lowPart a S).card
      let s2 := (highPart a S).card
      have hadd : S.card = s1 + s2 := parts_card (a := a) S
      have hs1 : s1 ≤ a := by
        have hle := Finset.card_le_card (lowPart_subset (a := a) S)
        simpa [s1, lowSet_card ha] using hle
      have hs2 : s2 ≤ b := by
        have hle := Finset.card_le_card (highPart_subset (a := a) S)
        rw [highSet_card ha, hb] at hle
        simpa [s2] using hle
      have hmomS : ∑ V ∈ univ.powerset.filter (fun V => S ⊆ V), g V = 0 := by
        rw [block_config_binom ha S β]
        simp_rw [hb]
        have hbin := blockBinom_eq_list data hpair hbound hs1 hs2
        have hz := momentBlock_zmod (a := a) (b := b) (s1 := s1) (s2 := s2) (data := data)
        have hmom0 := momentBlock_zero_of_splits hsplits (by omega : s1 + s2 < L) hs1 hs2
        rw [hmom0, Nat.cast_zero] at hz
        rw [hbin, ← hz]
      have hpull : ∑ V ∈ univ.powerset,
          (if S ⊆ V then g V * P.coeff S else 0) =
          P.coeff S * ∑ V ∈ univ.powerset.filter (fun V => S ⊆ V), g V := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro V _
        by_cases hsub : S ⊆ V <;> simp [hsub, mul_comm]
      rw [hpull, hmomS, mul_zero]
  exact one_ne_zero (hsepSum.symm.trans hkill)

def symData2 : List (Nat × Nat) := [(0, 1), (2, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg2 : 1 ≤ CoupledEquiv.originDegree (symE14 2) :=
  symCert_degree 2 1 symData2 (by decide)

def symData8 : List (Nat × Nat) := [(0, 1), (2, 1), (7, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg8 : 2 ≤ CoupledEquiv.originDegree (symE14 8) :=
  symCert_degree 8 2 symData8 (by decide)

def symData15 : List (Nat × Nat) := [(0, 1), (2, 1), (10, 2), (15, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg15 : 3 ≤ CoupledEquiv.originDegree (symE14 15) :=
  symCert_degree 15 3 symData15 (by decide)

def symData20 : List (Nat × Nat) := [(0, 1), (5, 1), (7, 2), (8, 1), (13, 2), (15, 2), (18, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg20 : 8 ≤ CoupledEquiv.originDegree (symE14 20) :=
  symCert_degree 20 8 symData20 (by decide)

def symData26 : List (Nat × Nat) := [(0, 1), (5, 2), (8, 2), (15, 2), (18, 2), (23, 1), (24, 2), (26, 1)]

set_option maxHeartbeats 8000000 in
theorem symDeg26 : 13 ≤ CoupledEquiv.originDegree (symE14 26) :=
  symCert_degree 26 13 symData26 (by decide)

def symData53 : List (Nat × Nat) := [(0, 1), (2, 2), (5, 1), (8, 2), (15, 1), (18, 2), (21, 2), (23, 2), (24, 1), (26, 1), (39, 2), (47, 1)]

set_option maxHeartbeats 8000000 in
theorem symDeg53 : 16 ≤ CoupledEquiv.originDegree (symE14 53) :=
  symCert_degree 53 16 symData53 (by decide)

def symData80 : List (Nat × Nat) := [(0, 1), (7, 2), (8, 1), (16, 1), (18, 1), (26, 1), (63, 2), (71, 2), (79, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg80 : 20 ≤ CoupledEquiv.originDegree (symE14 80) :=
  symCert_degree 80 20 symData80 (by decide)

def symData105 : List (Nat × Nat) := [(0, 1), (5, 1), (7, 2), (8, 1), (13, 1), (15, 1), (16, 1), (18, 1), (23, 1), (24, 2), (85, 2), (87, 2), (90, 2), (95, 2), (98, 2), (103, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg105 : 21 ≤ CoupledEquiv.originDegree (symE14 105) :=
  symCert_degree 105 21 symData105 (by decide)

def symData107 : List (Nat × Nat) := [(0, 1), (5, 1), (7, 2), (8, 1), (13, 1), (15, 1), (16, 1), (18, 1), (23, 1), (24, 2), (26, 1), (85, 2), (87, 2), (90, 2), (95, 2), (98, 2), (103, 2), (106, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg107 : 23 ≤ CoupledEquiv.originDegree (symE14 107) :=
  symCert_degree 107 23 symData107 (by decide)

def symData135 : List (Nat × Nat) := [(0, 1), (2, 1), (5, 2), (7, 2), (8, 1), (10, 1), (13, 2), (15, 2), (16, 1), (18, 1), (21, 2), (23, 2), (24, 1), (26, 1), (31, 1), (39, 1), (47, 1), (82, 2), (87, 1), (90, 2), (95, 1), (98, 2), (103, 1), (106, 2), (111, 2), (119, 2), (127, 2), (135, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg135 : 27 ≤ CoupledEquiv.originDegree (symE14 135) :=
  symCert_degree 135 27 symData135 (by decide)

def symData140 : List (Nat × Nat) := [(0, 1), (2, 2), (5, 1), (7, 2), (8, 1), (10, 1), (13, 2), (15, 2), (16, 1), (18, 1), (21, 2), (23, 2), (24, 1), (26, 1), (29, 2), (31, 1), (32, 1), (39, 1), (47, 1), (55, 1), (58, 1), (82, 2), (87, 1), (90, 2), (95, 1), (98, 2), (103, 1), (106, 2), (111, 2), (119, 2), (127, 2), (135, 2), (138, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg140 : 32 ≤ CoupledEquiv.originDegree (symE14 140) :=
  symCert_degree 140 32 symData140 (by decide)

def symData165 : List (Nat × Nat) := [(0, 1), (5, 1), (7, 1), (8, 1), (10, 2), (13, 1), (15, 1), (16, 1), (18, 2), (21, 1), (23, 1), (24, 1), (26, 2), (29, 1), (31, 1), (32, 1), (34, 1), (37, 2), (39, 1), (40, 1), (42, 1), (45, 2), (47, 1), (48, 1), (50, 1), (53, 2), (55, 2), (56, 1), (58, 1), (63, 1), (66, 1), (71, 1), (74, 1), (79, 1), (87, 2), (90, 2), (95, 2), (98, 2), (103, 2), (106, 2), (109, 2), (111, 2), (114, 2), (119, 2), (122, 2), (127, 2), (130, 2), (135, 2), (138, 2), (143, 2), (146, 2), (151, 2), (154, 2), (159, 2), (162, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg165 : 57 ≤ CoupledEquiv.originDegree (symE14 165) :=
  symCert_degree 165 57 symData165 (by decide)

def symData242 : List (Nat × Nat) := [(0, 1), (5, 1), (8, 2), (15, 1), (23, 2), (24, 2), (32, 1), (45, 2), (53, 1), (69, 1), (72, 2), (77, 2), (80, 1), (96, 1), (104, 2), (135, 2), (143, 1), (159, 1), (162, 2), (167, 2), (170, 1), (186, 1), (194, 2), (207, 1), (215, 2), (216, 2), (224, 1), (231, 2), (234, 1), (239, 1), (240, 1), (242, 2)]

set_option maxHeartbeats 8000000 in
theorem symDeg242 : 121 ≤ CoupledEquiv.originDegree (symE14 242) :=
  symCert_degree 242 121 symData242 (by decide)

def blockData120 : List (Nat × Nat × Nat) := [(0, 0, 1), (0, 5, 1), (0, 7, 2), (0, 8, 1), (0, 13, 1), (0, 15, 1), (0, 16, 1), (0, 18, 1), (0, 23, 1), (0, 24, 2), (0, 26, 1), (0, 85, 2), (0, 87, 2), (0, 90, 2), (0, 95, 2), (0, 98, 2), (0, 103, 2), (0, 106, 2), (1, 4, 1), (1, 6, 2), (1, 7, 1), (1, 12, 1), (1, 15, 1), (1, 22, 1), (1, 25, 1), (1, 84, 2), (1, 94, 2), (1, 97, 2), (1, 102, 2), (1, 105, 2), (2, 3, 1), (2, 6, 1), (2, 21, 1), (2, 24, 1), (2, 93, 2), (2, 96, 2), (4, 11, 1), (4, 17, 2), (4, 20, 2), (4, 83, 2), (4, 89, 1), (4, 107, 1)]

set_option maxHeartbeats 8000000 in
theorem blockDeg120 : 24 ≤ CoupledEquiv.originDegree (symE14 120) :=
  blockCert_degree 13 107 24 blockData120 (by decide)

def blockData125 : List (Nat × Nat × Nat) := [(0, 0, 1), (0, 5, 2), (0, 8, 2), (0, 21, 1), (0, 23, 1), (0, 87, 1), (0, 93, 2), (0, 95, 2), (0, 101, 2), (1, 4, 2), (1, 6, 1), (1, 7, 1), (1, 12, 2), (1, 14, 1), (1, 15, 2), (1, 20, 1), (1, 22, 2), (1, 23, 2), (1, 84, 1), (1, 89, 2), (1, 92, 2), (1, 97, 2), (1, 100, 2), (1, 102, 1), (1, 105, 1), (2, 3, 2), (2, 11, 2), (2, 13, 2), (2, 14, 2), (2, 19, 2), (2, 88, 2), (2, 93, 1), (2, 96, 1), (2, 99, 2), (2, 101, 2), (2, 104, 2), (3, 2, 1), (3, 4, 2), (3, 5, 1), (3, 10, 2), (3, 12, 2), (3, 13, 2), (3, 21, 2), (3, 23, 1), (3, 82, 2), (3, 84, 1), (3, 87, 2), (3, 90, 1), (3, 98, 2), (4, 1, 1), (4, 4, 1), (4, 17, 1), (4, 22, 1), (4, 83, 1), (4, 86, 2), (4, 97, 2), (4, 107, 2), (5, 0, 1), (5, 3, 1), (5, 10, 1), (5, 19, 2), (5, 21, 1), (5, 85, 2), (5, 88, 1), (5, 96, 2), (6, 2, 1), (6, 17, 2), (6, 20, 1), (6, 26, 1), (6, 81, 1), (6, 84, 2), (6, 87, 1), (6, 95, 2), (7, 1, 1), (7, 8, 2), (7, 16, 2), (7, 19, 1), (7, 25, 1), (7, 83, 2), (7, 86, 1), (7, 94, 2), (8, 0, 1), (8, 7, 2), (8, 15, 2), (8, 18, 1), (8, 24, 1), (8, 82, 2), (8, 85, 1), (8, 93, 2), (9, 6, 2), (9, 12, 2), (9, 14, 2), (9, 20, 1), (9, 23, 1), (9, 81, 2), (9, 84, 2), (9, 89, 1), (9, 102, 1), (10, 5, 2), (10, 8, 1), (10, 13, 1), (10, 16, 1), (10, 19, 1), (10, 83, 1), (10, 88, 2), (11, 2, 1), (11, 5, 1), (11, 7, 1), (11, 10, 1), (11, 13, 1), (11, 15, 2), (11, 18, 1), (11, 20, 2), (11, 21, 2), (11, 23, 2), (11, 82, 2), (12, 1, 2), (12, 3, 1), (12, 4, 2), (12, 6, 1), (12, 9, 2), (12, 11, 2), (12, 12, 2), (12, 14, 2), (12, 17, 1), (12, 19, 1), (12, 20, 1), (12, 22, 1), (13, 2, 2), (13, 5, 1), (13, 8, 2), (13, 10, 2), (13, 13, 2), (13, 16, 1), (13, 19, 1), (14, 1, 2), (14, 4, 1), (14, 7, 2), (14, 9, 2), (14, 12, 2), (14, 15, 1), (14, 18, 1), (15, 0, 2), (15, 3, 1), (15, 6, 2), (15, 8, 1), (15, 11, 2), (15, 14, 1), (16, 2, 1), (16, 5, 2), (16, 7, 1), (16, 8, 1), (16, 10, 2), (16, 13, 1), (17, 1, 1), (17, 4, 2), (17, 6, 1), (17, 7, 1), (17, 9, 2), (17, 12, 1), (18, 0, 1), (18, 3, 2), (18, 5, 1), (18, 6, 1), (18, 8, 2), (18, 101, 2)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem blockDeg125 : 25 ≤ CoupledEquiv.originDegree (symE14 125) :=
  blockCert_degree 18 107 25 blockData125 (by decide)

def blockData130 : List (Nat × Nat × Nat) := [(0, 0, 1), (0, 7, 1), (0, 13, 1), (0, 15, 2), (0, 16, 1), (0, 24, 2), (0, 85, 1), (0, 87, 1), (0, 93, 1), (1, 6, 1), (1, 12, 1), (1, 15, 1), (1, 22, 2), (1, 25, 2), (1, 84, 1), (1, 97, 1), (1, 100, 1), (2, 5, 2), (2, 11, 1), (2, 14, 2), (2, 83, 1), (2, 101, 1), (2, 104, 2), (2, 107, 1), (3, 4, 1), (3, 10, 1), (3, 12, 2), (3, 13, 1), (3, 18, 2), (3, 21, 2), (3, 82, 1), (3, 90, 2), (4, 1, 2), (4, 3, 1), (4, 4, 2), (4, 9, 1), (4, 12, 1), (4, 22, 2), (4, 25, 2), (4, 81, 1), (4, 91, 2), (4, 94, 1), (4, 97, 2), (6, 1, 2), (6, 7, 2), (6, 9, 2), (6, 10, 2), (6, 15, 1), (6, 25, 1), (6, 81, 1), (6, 84, 1), (7, 0, 2), (7, 1, 1), (7, 6, 2), (7, 9, 2), (7, 16, 2), (7, 19, 1), (7, 22, 1), (7, 24, 1), (7, 25, 2), (7, 88, 2), (8, 5, 2), (8, 8, 1), (8, 23, 2), (8, 26, 1), (8, 101, 2), (9, 4, 2), (9, 7, 2), (9, 15, 1), (9, 22, 1), (9, 25, 1), (9, 81, 2), (9, 102, 1), (10, 3, 2), (10, 6, 2), (10, 13, 2), (10, 19, 1), (10, 21, 1), (10, 24, 1), (10, 88, 2), (10, 91, 2), (11, 2, 1), (11, 5, 2), (11, 20, 1), (11, 23, 2), (11, 26, 2), (12, 1, 2), (12, 3, 1), (12, 4, 2), (12, 9, 1), (12, 12, 1), (12, 19, 1), (12, 22, 1), (12, 81, 1), (13, 0, 2), (13, 3, 2), (13, 10, 1), (13, 16, 2), (13, 18, 1), (13, 19, 1), (13, 21, 1), (13, 106, 2), (15, 0, 1), (15, 3, 2), (15, 6, 1), (16, 7, 2), (16, 10, 2), (16, 13, 1), (16, 16, 1), (17, 14, 1), (17, 17, 2), (17, 20, 1), (18, 0, 1), (18, 3, 2), (18, 6, 1), (19, 4, 2), (19, 7, 1), (19, 10, 2), (20, 11, 2), (20, 14, 1), (20, 107, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem blockDeg130 : 26 ≤ CoupledEquiv.originDegree (symE14 130) :=
  blockCert_degree 23 107 26 blockData130 (by decide)

lemma div_le_of_le_mul {M t K : ℕ} (ht : 0 < t) (h : M ≤ t * K + (t - 1)) :
    M / t ≤ K := by
  by_contra hlt
  have hsucc : K + 1 ≤ M / t := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have hmul : t * (K + 1) ≤ M :=
    le_trans (Nat.mul_le_mul_left t hsucc) (Nat.mul_div_le M t)
  have hlt' : t * K + (t - 1) < t * (K + 1) := by
    rw [Nat.mul_succ]
    omega
  omega

lemma fifth_of_cert {m L M : ℕ} (hL : L ≤ CoupledEquiv.originDegree (symE14 m))
    (hm : m ≤ M) (hM : M ≤ 5 * L + 4) :
    M / 5 ≤ CoupledEquiv.originDegree (symE14 M) :=
  le_trans (div_le_of_le_mul (by decide) hM)
    (le_trans hL (symE14_originDegree_mono_le hm))

/-- For every `M ≤ 609`, `e₁ + e₄` has origin degree at least `⌊M / 5⌋`. -/
theorem e1e4_originDegree_ge_fifth {M : ℕ} (hM : M ≤ 609) :
    M / 5 ≤ CoupledEquiv.originDegree (symE14 M) := by
  by_cases h5 : M < 5
  · have hdiv : M / 5 = 0 := Nat.div_eq_of_lt h5
    simp [hdiv]
  · have h5le : 5 ≤ M := Nat.le_of_not_lt h5
    by_cases h9 : M ≤ 9
    · exact fifth_of_cert symDeg2 (by omega) h9
    by_cases h14 : M ≤ 14
    · exact fifth_of_cert symDeg8 (by omega) h14
    by_cases h19 : M ≤ 19
    · exact fifth_of_cert symDeg15 (by omega) h19
    by_cases h44 : M ≤ 44
    · exact fifth_of_cert symDeg20 (by omega) h44
    by_cases h69 : M ≤ 69
    · exact fifth_of_cert symDeg26 (by omega) h69
    by_cases h84 : M ≤ 84
    · exact fifth_of_cert symDeg53 (by omega) h84
    by_cases h104 : M ≤ 104
    · exact fifth_of_cert symDeg80 (by omega) h104
    by_cases h109 : M ≤ 109
    · exact fifth_of_cert symDeg105 (by omega) h109
    by_cases h119 : M ≤ 119
    · exact fifth_of_cert symDeg107 (by omega) h119
    by_cases h124 : M ≤ 124
    · exact fifth_of_cert blockDeg120 (by omega) h124
    by_cases h129 : M ≤ 129
    · exact fifth_of_cert blockDeg125 (by omega) h129
    by_cases h134 : M ≤ 134
    · exact fifth_of_cert blockDeg130 (by omega) h134
    by_cases h139 : M ≤ 139
    · exact fifth_of_cert symDeg135 (by omega) h139
    by_cases h164 : M ≤ 164
    · exact fifth_of_cert symDeg140 (by omega) h164
    by_cases h289 : M ≤ 289
    · exact fifth_of_cert symDeg165 (by omega) h289
    · exact fifth_of_cert symDeg242 (by omega) hM

/-- An origin separator of `e₁ + e₄` has degree at least `⌊M / 5⌋` for `M ≤ 609`. -/
theorem e1e4_origin_ge_fifth {M k : ℕ} (hM : M ≤ 609)
    (h : Embedding.OriginLE (Embedding.zeros (symE14 M)) k) : M / 5 ≤ k := by
  obtain ⟨P, hsep⟩ := originSep_of_originLE (symE14 M) h
  exact le_trans (e1e4_originDegree_ge_fifth hM)
    (CoupledEquiv.originDegree_le_of_originSep (symE14 M) P hsep)

/-- A weak-OR pair for `e₁ + e₄` satisfies `M ≤ 10b + 4` whenever `M ≤ 609`. -/
theorem e1e4_weakOR_fifth {M b : ℕ} (hM : M ≤ 609) (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair (symE14 M) F) : M ≤ 10 * b + 4 := by
  have hsep := originSep_of_weakOR (symE14 M) F hpair
  have hle := originLE_of_originSep (symE14 M) (separatorOf F) hsep
  have hdiv : M / 5 ≤ 2 * b := e1e4_origin_ge_fifth hM hle
  have hbound := fraction_ground_le (t := 5) (by decide) hdiv
  have hsub : 5 - 1 = 4 := by decide
  rw [hsub] at hbound
  have hcoeff : 5 * (2 * b) + 4 = 10 * b + 4 := by ring
  rwa [hcoeff] at hbound

end Mod6Statements
