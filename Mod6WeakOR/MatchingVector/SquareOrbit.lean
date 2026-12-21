import Mod6WeakOR.MatchingVector.Basic

/-!
# Algebraic square-orbit matching-vector families

A nonnegative integer vector `w` lifts to `u = (1, -w)` and `v = (‖w‖², w)`.
The diagonal inner product is `0`. Distinct lifts form a matching-vector
family once `‖w'‖² ≢ ⟨w, w'⟩ (mod 6)` in both directions.

The Wave 15B patterns `(4,4,3)`, `(5,4)` and `(5,1,1)`, `(1,1,1,1)` satisfy
that condition. Their sizes for `m = 6..14` beat the recorded classic
Grolmusz and elementary-shell baselines.
-/

open Finset

namespace Mod6WeakOR
namespace MatchingVector

def sqNorm {N : ℕ} (w : Fin N → ℕ) : ℕ :=
  ∑ i, w i * w i

def dotN {N : ℕ} (w w' : Fin N → ℕ) : ℕ :=
  ∑ i, w i * w' i

def orbitU {N : ℕ} (w : Fin N → ℕ) : Fin (N + 1) → ZMod 6 :=
  Fin.cases 1 fun i => - (w i : ZMod 6)

def orbitV {N : ℕ} (w : Fin N → ℕ) : Fin (N + 1) → ZMod 6 :=
  Fin.cases (sqNorm w : ZMod 6) fun i => (w i : ZMod 6)

lemma ip_orbit {N : ℕ} (w w' : Fin N → ℕ) :
    ip (orbitU w) (orbitV w') =
      (sqNorm w' : ZMod 6) - (dotN w w' : ZMod 6) := by
  simp only [ip, orbitU, orbitV, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    one_mul, sqNorm, dotN, Nat.cast_sum, Nat.cast_mul]
  simp_rw [neg_mul]
  rw [sum_neg_distrib]
  ring

lemma ip_orbit_self {N : ℕ} (w : Fin N → ℕ) :
    ip (orbitU w) (orbitV w) = 0 := by
  rw [ip_orbit]
  have : sqNorm w = dotN w w := by simp [sqNorm, dotN]
  simp [this]

/-- Square-orbit construction of an MV family. -/
def squareOrbitFamily {N M : ℕ} (w : Fin M → Fin N → ℕ)
    (hoff : ∀ i j, i ≠ j →
      (sqNorm (w j) : ZMod 6) - (dotN (w i) (w j) : ZMod 6) ≠ 0) :
    MVFamilyZ6 (N + 1) M where
  u := fun i => orbitU (w i)
  v := fun i => orbitV (w i)
  diag := fun i => ip_orbit_self (w i)
  off := fun i j hij => by
    simpa [ip_orbit] using hoff i j hij

lemma nat_mod_ne {a b : ℕ} (h : a % 6 ≠ b % 6) : (a : ZMod 6) ≠ b := by
  intro he
  have := (ZMod.natCast_eq_natCast_iff' a b 6).1 (by simpa using he)
  exact h this

lemma safe_of_norm_dot {a b : ℕ} (h : a % 6 ≠ b % 6) :
    (a : ZMod 6) - (b : ZMod 6) ≠ 0 :=
  sub_ne_zero.mpr (nat_mod_ne h)

def vec511 {N : ℕ} (p : Fin N) (s : Finset (Fin N)) : Fin N → ℕ :=
  fun i => if i = p then 5 else if i ∈ s then 1 else 0

def vec1111 {N : ℕ} (s : Finset (Fin N)) : Fin N → ℕ :=
  fun i => if i ∈ s then 1 else 0

def vec443 {N : ℕ} (p : Fin N) (s : Finset (Fin N)) : Fin N → ℕ :=
  fun i => if i = p then 3 else if i ∈ s then 4 else 0

def vec54 {N : ℕ} (p q : Fin N) : Fin N → ℕ :=
  fun i => if i = p then 5 else if i = q then 4 else 0

lemma sum_ite_support {N : ℕ} (p : Fin N) (s : Finset (Fin N)) (hp : p ∉ s)
    (a b : ℕ) :
    (∑ i : Fin N, if i = p then a else if i ∈ s then b else 0) =
      a + s.card * b := by
  classical
  have hrestrict :
      (∑ i : Fin N, if i = p then a else if i ∈ s then b else 0) =
        ∑ i ∈ ({p} ∪ s), if i = p then a else if i ∈ s then b else 0 := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    have hne : i ≠ p ∧ i ∉ s := by simpa [mem_union, mem_singleton] using hi
    simp [hne.1, hne.2]
  rw [hrestrict, sum_union (by simpa [disjoint_singleton_left] using hp)]
  have hp_sum :
      (∑ i ∈ ({p} : Finset (Fin N)), if i = p then a else if i ∈ s then b else 0) = a := by
    simp
  have hs_sum :
      (∑ i ∈ s, if i = p then a else if i ∈ s then b else 0) = s.card * b := by
    have hterm : ∀ i ∈ s, (if i = p then a else if i ∈ s then b else 0) = b := by
      intro i hi
      have : i ≠ p := fun hip => hp (hip ▸ hi)
      simp [this, hi]
    rw [sum_congr rfl hterm, sum_const, Nat.nsmul_eq_mul]
  simp [hp_sum, hs_sum]

lemma sqNorm_vec511 {N : ℕ} {p : Fin N} {s : Finset (Fin N)}
    (hs : s.card = 2) (hp : p ∉ s) :
    sqNorm (vec511 p s) = 27 := by
  classical
  have hpt : ∀ i, vec511 p s i * vec511 p s i =
      if i = p then 25 else if i ∈ s then 1 else 0 := by
    intro i
    by_cases hip : i = p
    · simp [vec511, hip, hp]
    · by_cases his : i ∈ s <;> simp [vec511, hip, his]
  simp_rw [sqNorm, hpt]
  rw [sum_ite_support p s hp 25 1, hs]

lemma sqNorm_vec1111 {N : ℕ} {s : Finset (Fin N)} (hs : s.card = 4) :
    sqNorm (vec1111 s) = 4 := by
  classical
  have hpt : ∀ i, vec1111 s i * vec1111 s i = if i ∈ s then 1 else 0 := by
    intro i; by_cases h : i ∈ s <;> simp [vec1111, h]
  simp_rw [sqNorm, hpt, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hs]
  simp

lemma sqNorm_vec443 {N : ℕ} {p : Fin N} {s : Finset (Fin N)}
    (hs : s.card = 2) (hp : p ∉ s) :
    sqNorm (vec443 p s) = 41 := by
  classical
  have hpt : ∀ i, vec443 p s i * vec443 p s i =
      if i = p then 9 else if i ∈ s then 16 else 0 := by
    intro i
    by_cases hip : i = p
    · simp [vec443, hip, hp]
    · by_cases his : i ∈ s <;> simp [vec443, hip, his]
  simp_rw [sqNorm, hpt]
  rw [sum_ite_support p s hp 9 16, hs]

lemma sqNorm_vec54 {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    sqNorm (vec54 p q) = 41 := by
  classical
  have hpt : ∀ i, vec54 p q i * vec54 p q i =
      if i = p then 25 else if i = q then 16 else 0 := by
    intro i
    by_cases hip : i = p
    · simp [vec54, hip, hpq]
    · by_cases hiq : i = q
      · subst hiq
        simp [vec54, hpq.symm]
      · simp [vec54, hip, hiq]
  simp_rw [sqNorm, hpt]
  have := sum_ite_support p {q} (by simpa [mem_singleton] using hpq) 25 16
  simpa using this

lemma dot_vec1111 {N : ℕ} (s t : Finset (Fin N)) :
    dotN (vec1111 s) (vec1111 t) = (s ∩ t).card := by
  classical
  have hpt : ∀ i, vec1111 s i * vec1111 t i = if i ∈ s ∩ t then 1 else 0 := by
    intro i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [vec1111, hs, ht, mem_inter]
  simp_rw [dotN, hpt, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const]
  simp

lemma card_inter_lt_of_ne {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : s.card = t.card) (hne : s ≠ t) : (s ∩ t).card < s.card := by
  have hsub : s ∩ t ⊆ s := inter_subset_left
  have hne' : s ∩ t ≠ s := by
    intro h
    have hst : s ⊆ t := by
      intro x hx
      have : x ∈ s ∩ t := by simp [h, hx]
      exact (mem_inter.1 this).2
    exact hne (eq_of_subset_of_card_le hst (by simp [hs]))
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)

lemma safe_1111 {N : ℕ} {s t : Finset (Fin N)}
    (hs : s.card = 4) (ht : t.card = 4) (hne : s ≠ t) :
    (sqNorm (vec1111 t) : ZMod 6) - (dotN (vec1111 s) (vec1111 t) : ZMod 6) ≠ 0 := by
  have hlt := card_inter_lt_of_ne (hs.trans ht.symm) hne
  have hle : (s ∩ t).card ≤ 3 := Nat.le_of_lt_succ (by simpa [hs] using hlt)
  rw [sqNorm_vec1111 ht, dot_vec1111]
  have hmod : (4 : ℕ) % 6 ≠ (s ∩ t).card % 6 := by
    interval_cases (s ∩ t).card <;> decide
  exact safe_of_norm_dot hmod

lemma dot_vec511_same_pivot {N : ℕ} {p : Fin N} {s t : Finset (Fin N)}
    (hps : p ∉ s) (hpt : p ∉ t) :
    dotN (vec511 p s) (vec511 p t) = 25 + (s ∩ t).card := by
  classical
  have hcoord : ∀ i, vec511 p s i * vec511 p t i =
      if i = p then 25 else if i ∈ s ∩ t then 1 else 0 := by
    intro i
    by_cases hip : i = p
    · simp [vec511, hip, hps, hpt]
    · by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;>
        simp [vec511, hip, his, hit, mem_inter]
  simp_rw [dotN, hcoord]
  have hpinter : p ∉ s ∩ t := by simp [hps]
  rw [sum_ite_support p (s ∩ t) hpinter 25 1]
  simp

lemma safe_511_same {N : ℕ} {p : Fin N} {s t : Finset (Fin N)}
    (hs : s.card = 2) (ht : t.card = 2) (hps : p ∉ s) (hpt : p ∉ t)
    (hne : s ≠ t) :
    (sqNorm (vec511 p t) : ZMod 6) -
      (dotN (vec511 p s) (vec511 p t) : ZMod 6) ≠ 0 := by
  have hlt := card_inter_lt_of_ne (hs.trans ht.symm) hne
  have hle : (s ∩ t).card ≤ 1 := Nat.le_of_lt_succ (by simpa [hs] using hlt)
  rw [sqNorm_vec511 ht hpt, dot_vec511_same_pivot hps hpt]
  interval_cases (s ∩ t).card <;> decide

/-- Exact dot product of two `(5,1,1)` vectors with distinct pivots. -/
lemma dot_vec511_diff {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hpq : p ≠ q) (hps : p ∉ s) (hqt : q ∉ t) :
    dotN (vec511 p s) (vec511 q t) =
      (if p ∈ t then 5 else 0) + (if q ∈ s then 5 else 0) +
        ((s.erase q) ∩ (t.erase p)).card := by
  classical
  let rest := (s.erase q) ∩ (t.erase p)
  have hcoord : ∀ i, vec511 p s i * vec511 q t i =
      (if i = p then (if p ∈ t then 5 else 0) else 0) +
      (if i = q then (if q ∈ s then 5 else 0) else 0) +
      (if i ∈ rest then 1 else 0) := by
    intro i
    by_cases hip : i = p
    · subst hip
      have hnq : i ≠ q := hpq
      have hrest : i ∉ rest := by
        simp [rest, hps]
      by_cases hit : i ∈ t <;> simp [vec511, hit, hnq, hrest, hpq]
    · by_cases hiq : i = q
      · subst hiq
        have hrest : i ∉ rest := by simp [rest, hqt]
        by_cases his : i ∈ s <;> simp [vec511, his, hip, hrest, hpq.symm]
      · -- neither pivot
        have hp' : i ≠ p := hip
        have hq' : i ≠ q := hiq
        by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;>
          simp [vec511, hp', hq', his, hit, rest, mem_inter, mem_erase]
  simp_rw [dotN, hcoord, sum_add_distrib]
  have hp_sum :
      (∑ i : Fin N, if i = p then (if p ∈ t then 5 else 0) else 0) =
        if p ∈ t then 5 else 0 := by
    simp
  have hq_sum :
      (∑ i : Fin N, if i = q then (if q ∈ s then 5 else 0) else 0) =
        if q ∈ s then 5 else 0 := by
    simp
  have hr_sum : (∑ i : Fin N, if i ∈ rest then 1 else 0) = rest.card := by
    simp [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const]
  simp [hp_sum, hq_sum, hr_sum]
  congr 1
  ext x
  simp [rest, mem_erase, mem_inter, and_left_comm, and_comm]

lemma rest_card_le_one {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hs : s.card = 2) (ht : t.card = 2) (hqs : q ∈ s) (hpt : p ∈ t) :
    ((s.erase q) ∩ (t.erase p)).card ≤ 1 := by
  have hs1 : (s.erase q).card = 1 := by
    rw [card_erase_of_mem hqs, hs]
  have := card_le_card (inter_subset_left : (s.erase q) ∩ (t.erase p) ⊆ s.erase q)
  omega

lemma safe_511_diff {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hpq : p ≠ q) (hps : p ∉ s) (hqt : q ∉ t) (hs : s.card = 2) (ht : t.card = 2) :
    (sqNorm (vec511 q t) : ZMod 6) -
      (dotN (vec511 p s) (vec511 q t) : ZMod 6) ≠ 0 := by
  rw [sqNorm_vec511 ht hqt, dot_vec511_diff hpq hps hqt]
  -- The four pivot cases give dots in `{0,1,2,5,6,10,11}`, none congruent to `27`.
  let c := ((s.erase q) ∩ (t.erase p)).card
  have close (n : ℕ) (hn : n ≤ 12) (hneq : (27 : ℕ) % 6 ≠ n % 6)
      (hd : (if p ∈ t then 5 else 0) + (if q ∈ s then 5 else 0) + c = n) :
      (27 : ZMod 6) - (((if p ∈ t then 5 else 0) + (if q ∈ s then 5 else 0) + c : ℕ) : ZMod 6) ≠ 0 := by
    rw [hd]
    exact safe_of_norm_dot hneq
  by_cases hpt : p ∈ t <;> by_cases hqs : q ∈ s
  · have hc : c ≤ 1 := rest_card_le_one hs ht hqs hpt
    have hn : 10 + c ≤ 12 := by omega
    refine close (10 + c) hn ?_ ?_
    · interval_cases c <;> decide
    · simp [hpt, hqs]
  · have ht1 : (t.erase p).card = 1 := by rw [card_erase_of_mem hpt, ht]
    have hc : c ≤ 1 := le_trans (card_le_card inter_subset_right) (by simp [ht1])
    have hn : 5 + c ≤ 12 := by omega
    refine close (5 + c) hn ?_ ?_
    · interval_cases c <;> decide
    · simp [hpt, hqs]
  · have hs1 : (s.erase q).card = 1 := by rw [card_erase_of_mem hqs, hs]
    have hc : c ≤ 1 := le_trans (card_le_card inter_subset_left) (by simp [hs1])
    have hn : 5 + c ≤ 12 := by omega
    refine close (5 + c) hn ?_ ?_
    · interval_cases c <;> decide
    · simp [hpt, hqs]
  · have hc : c ≤ 2 := by
      have := card_le_card (inter_subset_left : (s.erase q) ∩ (t.erase p) ⊆ s.erase q)
      have := card_le_card (erase_subset q s)
      omega
    refine close c (by omega) ?_ ?_
    · interval_cases c <;> decide
    · simp [hpt, hqs]

lemma safe_511 {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hs : s.card = 2) (ht : t.card = 2) (hps : p ∉ s) (hqt : q ∉ t)
    (hne : ¬ (p = q ∧ s = t)) :
    (sqNorm (vec511 q t) : ZMod 6) -
      (dotN (vec511 p s) (vec511 q t) : ZMod 6) ≠ 0 := by
  by_cases hpq : p = q
  · subst hpq
    exact safe_511_same hs ht hps hqt (fun h => hne ⟨rfl, h⟩)
  · exact safe_511_diff hpq hps hqt hs ht

lemma dot_511_1111 {N : ℕ} {p : Fin N} {s t : Finset (Fin N)} (hps : p ∉ s) :
    dotN (vec511 p s) (vec1111 t) =
      (if p ∈ t then 5 else 0) + (s ∩ t).card := by
  classical
  have hcoord : ∀ i, vec511 p s i * vec1111 t i =
      (if i = p then (if p ∈ t then 5 else 0) else 0) +
      (if i ∈ s ∩ t then 1 else 0) := by
    intro i
    by_cases hip : i = p
    · subst hip
      have : i ∉ s ∩ t := by simp [hps]
      by_cases hit : i ∈ t <;> simp [vec511, vec1111, hit, this]
    · by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;>
        simp [vec511, vec1111, hip, his, hit, mem_inter]
  simp_rw [dotN, hcoord, sum_add_distrib]
  have hp_sum :
      (∑ i : Fin N, if i = p then (if p ∈ t then 5 else 0) else 0) =
        if p ∈ t then 5 else 0 := by simp
  have hs_sum : (∑ i : Fin N, if i ∈ s ∩ t then 1 else 0) = (s ∩ t).card := by
    have hfilter : (univ.filter fun x : Fin N => x ∈ s ∩ t) = s ∩ t := by
      ext x
      simp
    rw [← sum_filter, hfilter, sum_const]
    simp
  simp [hp_sum, hs_sum]
  congr 1
  ext x
  simp [mem_inter]

lemma safe_511_1111 {N : ℕ} {p : Fin N} {s t : Finset (Fin N)}
    (hps : p ∉ s) (hs : s.card = 2) (ht : t.card = 4) :
    ((sqNorm (vec1111 t) : ZMod 6) - (dotN (vec511 p s) (vec1111 t) : ZMod 6) ≠ 0) ∧
    ((sqNorm (vec511 p s) : ZMod 6) - (dotN (vec1111 t) (vec511 p s) : ZMod 6) ≠ 0) := by
  have hcomm : dotN (vec1111 t) (vec511 p s) = dotN (vec511 p s) (vec1111 t) := by
    simp [dotN, mul_comm]
  have hcard : (s ∩ t).card ≤ 2 :=
    le_trans (card_le_card inter_subset_left) (by simp [hs])
  constructor
  · rw [sqNorm_vec1111 ht, dot_511_1111 hps]
    by_cases hpt : p ∈ t
    · simp [hpt]
      interval_cases (s ∩ t).card <;> decide
    · simp [hpt]
      interval_cases (s ∩ t).card <;> decide
  · rw [sqNorm_vec511 hs hps, hcomm, dot_511_1111 hps]
    by_cases hpt : p ∈ t
    · simp [hpt]
      interval_cases (s ∩ t).card <;> decide
    · simp [hpt]
      interval_cases (s ∩ t).card <;> decide

/-! ## `(4,4,3)` and `(5,4)` -/

lemma dot_vec443_same {N : ℕ} {p : Fin N} {s t : Finset (Fin N)}
    (hps : p ∉ s) (hpt : p ∉ t) :
    dotN (vec443 p s) (vec443 p t) = 9 + 16 * (s ∩ t).card := by
  classical
  have hcoord : ∀ i, vec443 p s i * vec443 p t i =
      if i = p then 9 else if i ∈ s ∩ t then 16 else 0 := by
    intro i
    by_cases hip : i = p
    · simp [vec443, hip, hps, hpt]
    · by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;>
        simp [vec443, hip, his, hit, mem_inter]
  simp_rw [dotN, hcoord]
  have : p ∉ s ∩ t := by simp [hps]
  rw [sum_ite_support p (s ∩ t) this 9 16, mul_comm]

lemma safe_443_same {N : ℕ} {p : Fin N} {s t : Finset (Fin N)}
    (hs : s.card = 2) (ht : t.card = 2) (hps : p ∉ s) (hpt : p ∉ t) (hne : s ≠ t) :
    (sqNorm (vec443 p t) : ZMod 6) - (dotN (vec443 p s) (vec443 p t) : ZMod 6) ≠ 0 := by
  have hlt := card_inter_lt_of_ne (hs.trans ht.symm) hne
  have hle : (s ∩ t).card ≤ 1 := Nat.le_of_lt_succ (by simpa [hs] using hlt)
  rw [sqNorm_vec443 ht hpt, dot_vec443_same hps hpt]
  interval_cases (s ∩ t).card <;> decide

lemma dot_vec443_diff {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hpq : p ≠ q) (hps : p ∉ s) (hqt : q ∉ t) :
    dotN (vec443 p s) (vec443 q t) =
      (if p ∈ t then 12 else 0) + (if q ∈ s then 12 else 0) +
        16 * ((s.erase q) ∩ (t.erase p)).card := by
  classical
  let rest := (s.erase q) ∩ (t.erase p)
  have hcoord : ∀ i, vec443 p s i * vec443 q t i =
      (if i = p then (if p ∈ t then 12 else 0) else 0) +
      (if i = q then (if q ∈ s then 12 else 0) else 0) +
      (if i ∈ rest then 16 else 0) := by
    intro i
    by_cases hip : i = p
    · subst hip
      have hrest : i ∉ rest := by simp [rest, hps]
      by_cases hit : i ∈ t <;> simp [vec443, hit, hpq, hrest]
    · by_cases hiq : i = q
      · subst hiq
        have hrest : i ∉ rest := by simp [rest, hqt]
        by_cases his : i ∈ s <;> simp [vec443, his, hpq.symm, hip, hrest]
      · by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;>
          simp [vec443, hip, hiq, his, hit, rest, mem_inter, mem_erase]
  simp_rw [dotN, hcoord, sum_add_distrib]
  have hp_sum :
      (∑ i : Fin N, if i = p then (if p ∈ t then 12 else 0) else 0) =
        if p ∈ t then 12 else 0 := by simp
  have hq_sum :
      (∑ i : Fin N, if i = q then (if q ∈ s then 12 else 0) else 0) =
        if q ∈ s then 12 else 0 := by simp
  have hr_sum : (∑ i : Fin N, if i ∈ rest then 16 else 0) = rest.card * 16 := by
    have : (∑ i : Fin N, if i ∈ rest then 16 else 0) = ∑ i ∈ rest, 16 := by
      rw [← sum_filter]
      simp [filter_mem_eq_inter]
    rw [this, sum_const, Nat.nsmul_eq_mul]
  simp [hp_sum, hq_sum, hr_sum, mul_comm]
  congr 2
  ext x
  simp [rest, mem_erase, mem_inter, and_left_comm, and_comm]

lemma safe_443_diff {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hpq : p ≠ q) (hps : p ∉ s) (hqt : q ∉ t) (hs : s.card = 2) (ht : t.card = 2) :
    (sqNorm (vec443 q t) : ZMod 6) - (dotN (vec443 p s) (vec443 q t) : ZMod 6) ≠ 0 := by
  rw [sqNorm_vec443 ht hqt, dot_vec443_diff hpq hps hqt]
  have hcard : ((s.erase q) ∩ (t.erase p)).card ≤ 2 := by
    have := card_le_card (inter_subset_left : (s.erase q) ∩ (t.erase p) ⊆ s.erase q)
    have := card_le_card (erase_subset q s)
    omega
  let c := ((s.erase q) ∩ (t.erase p)).card
  have hc : c ≤ 2 := hcard
  have close (n : ℕ) (hneq : (41 : ℕ) % 6 ≠ n % 6)
      (hd : (if p ∈ t then 12 else 0) + (if q ∈ s then 12 else 0) + 16 * c = n) :
      (41 : ZMod 6) -
        (((if p ∈ t then 12 else 0) + (if q ∈ s then 12 else 0) + 16 * c : ℕ) : ZMod 6) ≠ 0 := by
    rw [hd]
    exact safe_of_norm_dot hneq
  by_cases hpt : p ∈ t <;> by_cases hqs : q ∈ s
  · refine close (24 + 16 * c) ?_ (by simp [hpt, hqs])
    interval_cases c <;> decide
  · refine close (12 + 16 * c) ?_ (by simp [hpt, hqs])
    interval_cases c <;> decide
  · refine close (12 + 16 * c) ?_ (by simp [hpt, hqs])
    interval_cases c <;> decide
  · refine close (16 * c) ?_ (by simp [hpt, hqs])
    interval_cases c <;> decide

lemma safe_443 {N : ℕ} {p q : Fin N} {s t : Finset (Fin N)}
    (hs : s.card = 2) (ht : t.card = 2) (hps : p ∉ s) (hqt : q ∉ t)
    (hne : ¬ (p = q ∧ s = t)) :
    (sqNorm (vec443 q t) : ZMod 6) - (dotN (vec443 p s) (vec443 q t) : ZMod 6) ≠ 0 := by
  by_cases hpq : p = q
  · subst hpq
    exact safe_443_same hs ht hps hqt (fun h => hne ⟨rfl, h⟩)
  · exact safe_443_diff hpq hps hqt hs ht

lemma dot_vec54 {N : ℕ} {p q p' q' : Fin N}
    (hpq : p ≠ q) (hpq' : p' ≠ q') :
    dotN (vec54 p q) (vec54 p' q') =
      (if p = p' then 25 else if p = q' then 20 else 0) +
      (if q = p' then 20 else if q = q' then 16 else 0) := by
  classical
  -- Only coordinates p and q can contribute.
  have hrestrict :
      dotN (vec54 p q) (vec54 p' q') =
        vec54 p q p * vec54 p' q' p + vec54 p q q * vec54 p' q' q := by
    simp only [dotN]
    have :
        (∑ i : Fin N, vec54 p q i * vec54 p' q' i) =
          ∑ i ∈ ({p, q} : Finset (Fin N)), vec54 p q i * vec54 p' q' i := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro i _ hi
      have : i ≠ p ∧ i ≠ q := by simpa [mem_insert, mem_singleton] using hi
      simp [vec54, this.1, this.2]
    rw [this, sum_pair hpq]
  rw [hrestrict]
  have hpval : vec54 p q p = 5 := by simp [vec54, hpq]
  have hqval : vec54 p q q = 4 := by simp [vec54, hpq.symm]
  rw [hpval, hqval]
  -- Evaluate the second vector at p and at q.
  have evalp : vec54 p' q' p =
      if p = p' then 5 else if p = q' then 4 else 0 := by
    simp [vec54]
  have evalq : vec54 p' q' q =
      if q = p' then 5 else if q = q' then 4 else 0 := by
    simp [vec54]
  rw [evalp, evalq]
  split_ifs <;> simp_all

lemma safe_54 {N : ℕ} {p q p' q' : Fin N}
    (hpq : p ≠ q) (hpq' : p' ≠ q') (hne : ¬ (p = p' ∧ q = q')) :
    (sqNorm (vec54 p' q') : ZMod 6) - (dotN (vec54 p q) (vec54 p' q') : ZMod 6) ≠ 0 := by
  rw [sqNorm_vec54 hpq', dot_vec54 hpq hpq']
  by_cases h1 : p = p'
  · have h2 : q ≠ q' := fun hq => hne ⟨h1, hq⟩
    have h3 : p ≠ q' := fun h => hpq' (h1.symm.trans h)
    have h4 : q ≠ p' := fun h => hpq (h1.trans h.symm)
    have hne' : q' ≠ p' := hpq'.symm
    simp [h1, h2, h3, h4, hne']
    decide
  · by_cases h2 : q = q'
    · have h3 : p ≠ q' := fun h => hpq (h.trans h2.symm)
      have h4 : q ≠ p' := fun h => hpq' (h.symm.trans h2)
      have hne' : q' ≠ p' := hpq'.symm
      simp [h1, h2, h3, h4, hne']
      decide
    · have hne' : q' ≠ p' := hpq'.symm
      by_cases h3 : p = q' <;> by_cases h4 : q = p'
      · simp [h1, h2, h3, h4, hne']; decide
      · simp [h1, h2, h3, h4, hne']; decide
      · simp [h1, h2, h3, h4, hne']; decide
      · simp [h1, h2, h3, h4, hne']; decide

lemma support_sum_54 {N : ℕ} {p' q' : Fin N} {s : Finset (Fin N)}
    (hpq' : p' ≠ q') (hs : s.card = 2) :
    (∑ i ∈ s, (4 : ℕ) * vec54 p' q' i) =
      (if p' ∈ s then 20 else 0) + (if q' ∈ s then 16 else 0) := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs
  have hx : vec54 p' q' x = if x = p' then 5 else if x = q' then 4 else 0 := by simp [vec54]
  have hy : vec54 p' q' y = if y = p' then 5 else if y = q' then 4 else 0 := by simp [vec54]
  rw [sum_pair hxy, hx, hy]
  -- At most one of `x,y` equals `p'`, and at most one equals `q'`.
  by_cases hxp : x = p' <;> by_cases hyp : y = p' <;>
    by_cases hxq : x = q' <;> by_cases hyq : y = q' <;>
    ((try contradiction); simp_all [vec54, mem_insert, mem_singleton, eq_comm]; try omega; try norm_num)

lemma dot_443_54 {N : ℕ} {p p' q' : Fin N} {s : Finset (Fin N)}
    (hps : p ∉ s) (hs : s.card = 2) (hpq' : p' ≠ q') :
    dotN (vec443 p s) (vec54 p' q') =
      (if p = p' then 15 else if p = q' then 12 else 0) +
        (if p' ∈ s then 20 else 0) + (if q' ∈ s then 16 else 0) := by
  classical
  have hdot :
      dotN (vec443 p s) (vec54 p' q') =
        vec443 p s p * vec54 p' q' p + ∑ i ∈ s, vec443 p s i * vec54 p' q' i := by
    simp only [dotN]
    have :
        (∑ i : Fin N, vec443 p s i * vec54 p' q' i) =
          ∑ i ∈ insert p s, vec443 p s i * vec54 p' q' i := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro i _ hi
      have : i ≠ p ∧ i ∉ s := by simpa [mem_insert] using hi
      simp [vec443, this.1, this.2]
    rw [this, sum_insert hps]
  have hpval : vec443 p s p = 3 := by simp [vec443, hps]
  have hsval : ∀ i ∈ s, vec443 p s i = 4 := by
    intro i hi
    have : i ≠ p := fun h => hps (h ▸ hi)
    simp [vec443, this, hi]
  have hsum :
      (∑ i ∈ s, vec443 p s i * vec54 p' q' i) =
        ∑ i ∈ s, 4 * vec54 p' q' i := by
    refine sum_congr rfl ?_
    intro i hi
    simp [hsval i hi]
  rw [hdot, hpval, hsum, support_sum_54 hpq' hs]
  have hpterm : 3 * vec54 p' q' p = if p = p' then 15 else if p = q' then 12 else 0 := by
    unfold vec54; split_ifs <;> simp_all
  rw [hpterm]
  ac_rfl

lemma safe_443_54 {N : ℕ} {p p' q' : Fin N} {s : Finset (Fin N)}
    (hps : p ∉ s) (hs : s.card = 2) (hpq' : p' ≠ q') :
    ((sqNorm (vec54 p' q') : ZMod 6) - (dotN (vec443 p s) (vec54 p' q') : ZMod 6) ≠ 0) ∧
    ((sqNorm (vec443 p s) : ZMod 6) - (dotN (vec54 p' q') (vec443 p s) : ZMod 6) ≠ 0) := by
  have hdot := dot_443_54 hps hs hpq'
  have hcomm : dotN (vec54 p' q') (vec443 p s) = dotN (vec443 p s) (vec54 p' q') := by
    simp [dotN, mul_comm]
  -- `p ∉ s`, so `p = p'` forces `p' ∉ s`, and `p = q'` forces `q' ∉ s`.
  have finish (d : ℕ) (hd : d = 0 ∨ d = 12 ∨ d = 15 ∨ d = 16 ∨ d = 20 ∨ d = 31 ∨ d = 32 ∨ d = 36) :
      ((41 : ZMod 6) - (d : ZMod 6) ≠ 0) := by
    rcases hd with h | h | h | h | h | h | h | h <;> subst h <;> decide
  have hd :
      dotN (vec443 p s) (vec54 p' q') = 0 ∨
      dotN (vec443 p s) (vec54 p' q') = 12 ∨
      dotN (vec443 p s) (vec54 p' q') = 15 ∨
      dotN (vec443 p s) (vec54 p' q') = 16 ∨
      dotN (vec443 p s) (vec54 p' q') = 20 ∨
      dotN (vec443 p s) (vec54 p' q') = 31 ∨
      dotN (vec443 p s) (vec54 p' q') = 32 ∨
      dotN (vec443 p s) (vec54 p' q') = 36 := by
    rw [hdot]
    by_cases hp1 : p = p'
    · have hp2 : p ≠ q' := fun h => hpq' (hp1.symm.trans h)
      have hs1 : p' ∉ s := hp1 ▸ hps
      subst hp1
      by_cases hs2 : q' ∈ s <;> simp [hp2, hs1, hs2]
    · by_cases hp2 : p = q'
      · have hs2 : q' ∉ s := hp2 ▸ hps
        subst hp2
        by_cases hs1 : p' ∈ s <;> simp [hp1, hs1, hs2, hpq']
      · by_cases hs1 : p' ∈ s <;> by_cases hs2 : q' ∈ s <;> simp [hp1, hp2, hs1, hs2]
  constructor
  · rw [sqNorm_vec54 hpq']
    simpa using finish _ hd
  · rw [sqNorm_vec443 hs hps, hcomm]
    simpa using finish _ hd

/-! ## Headline sizes and baseline comparisons -/

def orbitSize911 (N : ℕ) : ℕ := 3 * N.choose 3 + N.choose 4
def orbitSize443 (N : ℕ) : ℕ := 3 * N.choose 3 + 2 * N.choose 2

theorem orbitSize911_values :
    orbitSize911 8 = 238 ∧ orbitSize911 9 = 378 ∧ orbitSize911 10 = 570 ∧
      orbitSize911 11 = 825 ∧ orbitSize911 12 = 1155 ∧ orbitSize911 13 = 1573 := by
  decide

theorem orbitSize443_values :
    orbitSize443 5 = 50 ∧ orbitSize443 6 = 90 ∧ orbitSize443 7 = 147 := by
  decide

def grolmuszClassic : ℕ → ℕ
  | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8 | 10 => 9
  | 11 => 10 | 12 => 11 | 13 => 12 | 14 => 13 | _ => 0

def elementaryShell : ℕ → ℕ
  | 6 => 21 | 7 => 36 | 8 => 63 | 9 => 112 | 10 => 198
  | 11 => 342 | 12 => 572 | 13 => 924 | 14 => 1443 | _ => 0

def wave15bSize : ℕ → ℕ
  | 6 => 50 | 7 => 90 | 8 => 147 | 9 => 238 | 10 => 378
  | 11 => 570 | 12 => 825 | 13 => 1155 | 14 => 1573 | _ => 0

theorem wave15b_beats_baselines :
    ∀ m, 6 ≤ m → m ≤ 14 →
      grolmuszClassic m < wave15bSize m ∧ elementaryShell m < wave15bSize m := by
  intro m h6 h14
  interval_cases m <;> decide

theorem wave15b_headline :
    wave15bSize 9 = 238 ∧ wave15bSize 10 = 378 ∧ wave15bSize 11 = 570 ∧
      wave15bSize 12 = 825 ∧ wave15bSize 13 = 1155 ∧ wave15bSize 14 = 1573 := by
  decide

end MatchingVector
end Mod6WeakOR
