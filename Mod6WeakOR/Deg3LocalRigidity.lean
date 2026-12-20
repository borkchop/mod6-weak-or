import Mod6WeakOR.Deg3SymKill

/-!
# Local rigidity of the symmetric `d = 3` seed at `N = 28`

The pair `(symQ28, symF28) = (e₁ + e₂ + e₃, 2 e₂ + e₃)` is the
symmetric degree-`3` seed. A *flip* changes one coefficient of one
polynomial on a nonconstant monomial of degree at most `3`. The
Hamming distance in coefficient space is `flipCount`.

This file formalizes the local lower bound: every weak-OR pair at
`N = 28` differs from the seed in at least `72` coefficients. The
argument has four stages.

* Unchanged-side base cases reuse `e1e2e3_no_weakORPair_N28` and
  `twoE2PlusE3_no_weakORPair_N28`.
* A smallest changed `q`-monomial forces at least `25` flips.
* If the binary delta vanishes on singletons and triples, cut-toggling
  leaves a `25`-bit face on which `b² - 1` vanishes along a weight
  progression. Pascal interpolation of ranks `7, …, 1` forces
  `b² - 1 = 0`, contradicting an untouched `6`-set.
* Greedy closed-neighborhood peeling on the outside-site graph shows
  that the binary delta vanishes on singletons and triples through
  cost `71`, using the two tight histograms `X` and `Y`.
-/

open Finset

namespace Mod6Statements
namespace Deg3LocalRigidity

/-! ## Coefficient space and the flip count -/

/-- Nonconstant monomials of degree at most `3` on `Fin 28`. -/
def monomials28 : Finset (Finset (Fin 28)) :=
  (univ : Finset (Fin 28)).powerset.filter fun s => 1 ≤ s.card ∧ s.card ≤ 3

lemma mem_monomials28 {s : Finset (Fin 28)} :
    s ∈ monomials28 ↔ 1 ≤ s.card ∧ s.card ≤ 3 := by
  simp [monomials28]

lemma card_pos_of_mem_monomials28 {s : Finset (Fin 28)}
    (hs : s ∈ monomials28) : 1 ≤ s.card :=
  (mem_monomials28.mp hs).1

lemma card_le_three_of_mem_monomials28 {s : Finset (Fin 28)}
    (hs : s ∈ monomials28) : s.card ≤ 3 :=
  (mem_monomials28.mp hs).2

lemma nonempty_of_mem_monomials28 {s : Finset (Fin 28)}
    (hs : s ∈ monomials28) : s.Nonempty :=
  card_pos.mp (card_pos_of_mem_monomials28 hs)

/-- Supports at which `q` differs from the symmetric binary seed. -/
def qFlips (q : Poly (ZMod 2) (Fin 28) 3) : Finset (Finset (Fin 28)) :=
  monomials28.filter fun s => q.coeff s ≠ symQ28.coeff s

/-- Supports at which `b` differs from the symmetric ternary seed. -/
def fFlips (b : Poly (ZMod 3) (Fin 28) 3) : Finset (Finset (Fin 28)) :=
  monomials28.filter fun s => b.coeff s ≠ symF28.coeff s

/-- Hamming distance in coefficient space from `(symQ28, symF28)`. -/
def flipCount (q : Poly (ZMod 2) (Fin 28) 3)
    (b : Poly (ZMod 3) (Fin 28) 3) : ℕ :=
  (qFlips q).card + (fFlips b).card

lemma mem_qFlips {q : Poly (ZMod 2) (Fin 28) 3} {s : Finset (Fin 28)} :
    s ∈ qFlips q ↔ s ∈ monomials28 ∧ q.coeff s ≠ symQ28.coeff s := by
  simp [qFlips, mem_filter]

lemma mem_fFlips {b : Poly (ZMod 3) (Fin 28) 3} {s : Finset (Fin 28)} :
    s ∈ fFlips b ↔ s ∈ monomials28 ∧ b.coeff s ≠ symF28.coeff s := by
  simp [fFlips, mem_filter]

lemma qFlips_subset_monomials (q : Poly (ZMod 2) (Fin 28) 3) :
    qFlips q ⊆ monomials28 :=
  filter_subset _ _

lemma fFlips_subset_monomials (b : Poly (ZMod 3) (Fin 28) 3) :
    fFlips b ⊆ monomials28 :=
  filter_subset _ _

/-! ## Deltas from the seed -/

/-- Binary delta `D = q - symQ28`. Over `ZMod 2` this is coefficientwise
addition. -/
def deltaQ (q : Poly (ZMod 2) (Fin 28) 3) : Poly (ZMod 2) (Fin 28) 3 where
  coeff s := q.coeff s + symQ28.coeff s
  coeff_eq_zero := by
    intro s hs
    rw [q.coeff_eq_zero s hs, symQ28.coeff_eq_zero s hs, add_zero]

/-- Ternary delta `E = b - symF28`. -/
def deltaF (b : Poly (ZMod 3) (Fin 28) 3) : Poly (ZMod 3) (Fin 28) 3 where
  coeff s := b.coeff s - symF28.coeff s
  coeff_eq_zero := by
    intro s hs
    rw [b.coeff_eq_zero s hs, symF28.coeff_eq_zero s hs, sub_zero]

lemma deltaQ_coeff (q : Poly (ZMod 2) (Fin 28) 3) (s : Finset (Fin 28)) :
    (deltaQ q).coeff s = q.coeff s + symQ28.coeff s :=
  rfl

lemma deltaF_coeff (b : Poly (ZMod 3) (Fin 28) 3) (s : Finset (Fin 28)) :
    (deltaF b).coeff s = b.coeff s - symF28.coeff s :=
  rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_ne_zero_iff_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with h | h <;> simp [h]

lemma deltaQ_coeff_eq_zero_iff (q : Poly (ZMod 2) (Fin 28) 3)
    (s : Finset (Fin 28)) :
    (deltaQ q).coeff s = 0 ↔ q.coeff s = symQ28.coeff s := by
  constructor
  · intro h
    have := congrArg (fun t => t + symQ28.coeff s) h
    simpa [deltaQ_coeff, add_assoc, zmod2_add_self, add_zero] using this
  · intro h
    simp [deltaQ_coeff, h, zmod2_add_self]

lemma deltaF_coeff_eq_zero_iff (b : Poly (ZMod 3) (Fin 28) 3)
    (s : Finset (Fin 28)) :
    (deltaF b).coeff s = 0 ↔ b.coeff s = symF28.coeff s := by
  simp [deltaF_coeff, sub_eq_zero]

lemma deltaQ_coeff_eq_one_of_flip {q : Poly (ZMod 2) (Fin 28) 3}
    {s : Finset (Fin 28)} (hs : s ∈ qFlips q) :
    (deltaQ q).coeff s = 1 := by
  have hne : (deltaQ q).coeff s ≠ 0 := by
    intro h0
    exact (mem_qFlips.mp hs).2 ((deltaQ_coeff_eq_zero_iff q s).mp h0)
  exact (zmod2_ne_zero_iff_one).mp hne

lemma mem_qFlips_iff_delta {q : Poly (ZMod 2) (Fin 28) 3}
    {s : Finset (Fin 28)} (hs : s ∈ monomials28) :
    s ∈ qFlips q ↔ (deltaQ q).coeff s ≠ 0 := by
  rw [mem_qFlips]
  constructor
  · intro h h0
    exact h.2 ((deltaQ_coeff_eq_zero_iff q s).mp h0)
  · intro h
    exact ⟨hs, fun heq => h ((deltaQ_coeff_eq_zero_iff q s).mpr heq)⟩

lemma mem_fFlips_iff_delta {b : Poly (ZMod 3) (Fin 28) 3}
    {s : Finset (Fin 28)} (hs : s ∈ monomials28) :
    s ∈ fFlips b ↔ (deltaF b).coeff s ≠ 0 := by
  rw [mem_fFlips]
  constructor
  · intro h h0
    exact h.2 ((deltaF_coeff_eq_zero_iff b s).mp h0)
  · intro h
    exact ⟨hs, fun heq => h ((deltaF_coeff_eq_zero_iff b s).mpr heq)⟩

lemma eval_deltaQ (q : Poly (ZMod 2) (Fin 28) 3) (V : Finset (Fin 28)) :
    eval q V = eval symQ28 V + eval (deltaQ q) V := by
  unfold eval
  simp only [deltaQ]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro s _
  have h : ∀ x y : ZMod 2, x = y + (x + y) := by
    intro x y
    fin_cases x <;> fin_cases y <;> rfl
  exact h _ _

lemma eval_deltaF (b : Poly (ZMod 3) (Fin 28) 3) (V : Finset (Fin 28)) :
    eval b V = eval symF28 V + eval (deltaF b) V := by
  unfold eval deltaF
  have :
      ∑ s ∈ V.powerset, b.coeff s =
        ∑ s ∈ V.powerset, (symF28.coeff s + (b.coeff s - symF28.coeff s)) := by
    refine sum_congr rfl ?_
    intro s _
    ring
  rw [this, sum_add_distrib]

/-! ## Seed evaluations depend only on weight -/

/-- Seed value `Q(w) = [4 ∤ w]` in `ZMod 2`. -/
def Qwt (w : ℕ) : ZMod 2 :=
  if w % 4 = 0 then 0 else 1

/-- Seed value `B(w) = 2 C(w,2) + C(w,3)` in `ZMod 3`. -/
def Bwt (w : ℕ) : ZMod 3 :=
  (2 : ZMod 3) * (w.choose 2 : ZMod 3) + (w.choose 3 : ZMod 3)

lemma eval_symQ28 (V : Finset (Fin 28)) :
    eval symQ28 V = Qwt V.card := by
  have h := eval_e1e2e3_eq_zero_iff 28 V
  unfold Qwt
  by_cases h4 : V.card % 4 = 0
  · have : eval (e1e2e3 28) V = 0 := h.mpr h4
    simpa [symQ28, h4] using this
  · have hne : eval (e1e2e3 28) V ≠ 0 := fun hz => h4 (h.mp hz)
    have h01 : eval (e1e2e3 28) V = 0 ∨ eval (e1e2e3 28) V = 1 :=
      zmod2_eq_zero_or_one _
    rcases h01 with h0 | h1
    · exact (hne h0).elim
    · simpa [symQ28, h4] using h1

lemma eval_symF28 (V : Finset (Fin 28)) :
    eval symF28 V = Bwt V.card := by
  simpa [symF28, Bwt] using eval_twoE2PlusE3 28 V

lemma Qwt_eq_one_iff (w : ℕ) : Qwt w = 1 ↔ w % 4 ≠ 0 := by
  unfold Qwt
  split_ifs with h <;> simp [h]

lemma Qwt_eq_zero_iff (w : ℕ) : Qwt w = 0 ↔ w % 4 = 0 := by
  unfold Qwt
  split_ifs with h <;> simp [h]

/-! ## Unchanged-side base cases -/

lemma qFlips_eq_empty_iff (q : Poly (ZMod 2) (Fin 28) 3) :
    qFlips q = ∅ ↔ ∀ s ∈ monomials28, q.coeff s = symQ28.coeff s := by
  constructor
  · intro h s hs
    by_contra hne
    have : s ∈ qFlips q := mem_qFlips.mpr ⟨hs, hne⟩
    simp [h] at this
  · intro h
    ext s
    simp only [mem_qFlips, notMem_empty, iff_false, not_and]
    intro hs
    simp [h s hs]

lemma fFlips_eq_empty_iff (b : Poly (ZMod 3) (Fin 28) 3) :
    fFlips b = ∅ ↔ ∀ s ∈ monomials28, b.coeff s = symF28.coeff s := by
  constructor
  · intro h s hs
    by_contra hne
    have : s ∈ fFlips b := mem_fFlips.mpr ⟨hs, hne⟩
    simp [h] at this
  · intro h
    ext s
    simp only [mem_fFlips, notMem_empty, iff_false, not_and]
    intro hs
    simp [h s hs]

lemma coeff_eq_of_agree_monomials_q {q : Poly (ZMod 2) (Fin 28) 3}
    (h : ∀ s ∈ monomials28, q.coeff s = symQ28.coeff s)
    (s : Finset (Fin 28)) : q.coeff s = symQ28.coeff s := by
  by_cases hs : s ∈ monomials28
  · exact h s hs
  · have hcard : s.card = 0 ∨ 3 < s.card := by
      have : ¬ (1 ≤ s.card ∧ s.card ≤ 3) := by
        simpa [mem_monomials28] using hs
      omega
    rw [q.coeff_eq_zero s hcard, symQ28.coeff_eq_zero s hcard]

lemma coeff_eq_of_agree_monomials_f {b : Poly (ZMod 3) (Fin 28) 3}
    (h : ∀ s ∈ monomials28, b.coeff s = symF28.coeff s)
    (s : Finset (Fin 28)) : b.coeff s = symF28.coeff s := by
  by_cases hs : s ∈ monomials28
  · exact h s hs
  · have hcard : s.card = 0 ∨ 3 < s.card := by
      have : ¬ (1 ≤ s.card ∧ s.card ≤ 3) := by
        simpa [mem_monomials28] using hs
      omega
    rw [b.coeff_eq_zero s hcard, symF28.coeff_eq_zero s hcard]

lemma eval_eq_of_coeff_eq_q {q r : Poly (ZMod 2) (Fin 28) 3}
    (h : ∀ s, q.coeff s = r.coeff s) (V : Finset (Fin 28)) :
    eval q V = eval r V := by
  unfold eval
  exact sum_congr rfl fun s _ => h s

lemma eval_eq_of_coeff_eq_f {b c : Poly (ZMod 3) (Fin 28) 3}
    (h : ∀ s, b.coeff s = c.coeff s) (V : Finset (Fin 28)) :
    eval b V = eval c V := by
  unfold eval
  exact sum_congr rfl fun s _ => h s

/-- If `D = 0`, then `q` evaluates as the symmetric seed. -/
lemma eval_eq_symQ28_of_qFlips_empty {q : Poly (ZMod 2) (Fin 28) 3}
    (h : qFlips q = ∅) (V : Finset (Fin 28)) :
    eval q V = eval symQ28 V :=
  eval_eq_of_coeff_eq_q
    (coeff_eq_of_agree_monomials_q ((qFlips_eq_empty_iff q).mp h)) V

/-- If `E = 0`, then `b` evaluates as the symmetric seed. -/
lemma eval_eq_symF28_of_fFlips_empty {b : Poly (ZMod 3) (Fin 28) 3}
    (h : fFlips b = ∅) (V : Finset (Fin 28)) :
    eval b V = eval symF28 V :=
  eval_eq_of_coeff_eq_f
    (coeff_eq_of_agree_monomials_f ((fFlips_eq_empty_iff b).mp h)) V

lemma weakORPair_congr_eval
    {q q' : Poly (ZMod 2) (Fin 28) 3}
    {b b' : Poly (ZMod 3) (Fin 28) 3}
    (hq : ∀ V, eval q V = eval q' V)
    (hb : ∀ V, eval b V = eval b' V)
    (h : WeakORPair q b) : WeakORPair q' b' := by
  intro V hV hboth
  exact h V hV ⟨(hq V).symm ▸ hboth.1, (hb V).symm ▸ hboth.2⟩

/-- **Unchanged binary side.** If `q = symQ28`, no ternary partner of
degree at most `3` completes a weak-OR pair on `28` points. -/
theorem no_weakORPair_of_qFlips_empty
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (hq : qFlips q = ∅) : ¬ WeakORPair q b := by
  intro hpair
  have hseed : WeakORPair symQ28 b :=
    weakORPair_congr_eval (eval_eq_symQ28_of_qFlips_empty hq)
      (fun _ => rfl) hpair
  exact e1e2e3_no_weakORPair_N28 b hseed

/-- **Unchanged ternary side.** If `b = symF28`, no binary partner of
degree at most `3` completes a weak-OR pair on `28` points. -/
theorem no_weakORPair_of_fFlips_empty
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (hb : fFlips b = ∅) : ¬ WeakORPair q b := by
  intro hpair
  have hseed : WeakORPair q symF28 :=
    weakORPair_congr_eval (fun _ => rfl)
      (eval_eq_symF28_of_fFlips_empty hb) hpair
  exact twoE2PlusE3_no_weakORPair_N28 q hseed

theorem no_weakORPair_of_flipCount_zero
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (h : flipCount q b = 0) : ¬ WeakORPair q b := by
  have hq : qFlips q = ∅ := by
    have : (qFlips q).card = 0 := by
      unfold flipCount at h
      omega
    exact card_eq_zero.mp this
  exact no_weakORPair_of_qFlips_empty q b hq

/-! ## Smallest changed `q`-monomial -/

lemma exists_min_card_mem {α : Type} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) (f : α → ℕ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  classical
  obtain ⟨x, hx, hmin⟩ :=
    exists_min_image S f hS
  exact ⟨x, hx, hmin⟩

lemma exists_smallest_qFlip {q : Poly (ZMod 2) (Fin 28) 3}
    (h : (qFlips q).Nonempty) :
    ∃ S ∈ qFlips q, ∀ T ∈ qFlips q, S.card ≤ T.card :=
  exists_min_card_mem h Finset.card

lemma deltaQ_vanish_of_smaller {q : Poly (ZMod 2) (Fin 28) 3}
    {S T : Finset (Fin 28)}
    (hmin : ∀ U ∈ qFlips q, S.card ≤ U.card)
    (hT : T ∈ monomials28) (hlt : T.card < S.card) :
    (deltaQ q).coeff T = 0 := by
  by_contra hne
  have : T ∈ qFlips q := (mem_qFlips_iff_delta hT).mpr hne
  exact (not_le_of_gt hlt) (hmin T this)

lemma eval_deltaQ_eq_coeff_of_smallest
    {q : Poly (ZMod 2) (Fin 28) 3} {S : Finset (Fin 28)}
    (hS : S ∈ qFlips q)
    (hmin : ∀ T ∈ qFlips q, S.card ≤ T.card) :
    eval (deltaQ q) S = 1 := by
  unfold eval
  have hSmono : S ∈ monomials28 := (mem_qFlips.mp hS).1
  have hsplit : S.powerset = insert S (S.powerset.erase S) :=
    (insert_erase (mem_powerset.mpr subset_rfl)).symm
  rw [hsplit, sum_insert (notMem_erase S S.powerset)]
  have hrest : ∑ T ∈ S.powerset.erase S, (deltaQ q).coeff T = 0 := by
    apply sum_eq_zero
    intro T hT
    have hTsub : T ⊆ S := mem_powerset.mp (mem_of_mem_erase hT)
    have hTne : T ≠ S := ne_of_mem_erase hT
    have hlt : T.card < S.card := card_lt_card (ssubset_of_subset_of_ne hTsub hTne)
    by_cases h0 : T.card = 0
    · exact (deltaQ q).coeff_eq_zero T (Or.inl h0)
    · have hmono : T ∈ monomials28 := by
        refine mem_monomials28.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0), ?_⟩
        exact le_trans (le_of_lt hlt) (card_le_three_of_mem_monomials28 hSmono)
      exact deltaQ_vanish_of_smaller hmin hmono hlt
  rw [hrest, add_zero, deltaQ_coeff_eq_one_of_flip hS]

lemma eval_eq_on_superset_of_flips_inside
    {R : Type} [AddCommMonoid R]
    (p : Poly R (Fin 28) 3) {S V : Finset (Fin 28)}
    (hSV : S ⊆ V)
    (hinside : ∀ T : Finset (Fin 28), T ⊆ V → ¬ T ⊆ S → p.coeff T = 0) :
    eval p V = eval p S := by
  unfold eval
  have hsub : S.powerset ⊆ V.powerset := powerset_mono.mpr hSV
  rw [← sum_subset hsub]
  intro T hTV hTS
  have hTV' : T ⊆ V := mem_powerset.mp hTV
  have hTS' : ¬ T ⊆ S := by
    simpa [mem_powerset] using hTS
  exact hinside T hTV' hTS'

lemma flips_inside_of_no_outside_q
    {q : Poly (ZMod 2) (Fin 28) 3} {S V : Finset (Fin 28)}
    (hout : ∀ T ∈ qFlips q, T ⊆ S) :
    ∀ T : Finset (Fin 28), T ⊆ V → ¬ T ⊆ S → (deltaQ q).coeff T = 0 := by
  intro T _ hTS
  by_cases hcard : T.card = 0 ∨ 3 < T.card
  · exact (deltaQ q).coeff_eq_zero T hcard
  · have hmono : T ∈ monomials28 := by
      have : 1 ≤ T.card ∧ T.card ≤ 3 := by omega
      exact mem_monomials28.mpr this
    by_contra hne
    have hflip : T ∈ qFlips q := (mem_qFlips_iff_delta hmono).mpr hne
    exact hTS (hout T hflip)

lemma flips_inside_of_no_outside_f
    {b : Poly (ZMod 3) (Fin 28) 3} {S V : Finset (Fin 28)}
    (hout : ∀ T ∈ fFlips b, T ⊆ S) :
    ∀ T : Finset (Fin 28), T ⊆ V → ¬ T ⊆ S → (deltaF b).coeff T = 0 := by
  intro T _ hTS
  by_cases hcard : T.card = 0 ∨ 3 < T.card
  · exact (deltaF b).coeff_eq_zero T hcard
  · have hmono : T ∈ monomials28 := by
      have : 1 ≤ T.card ∧ T.card ≤ 3 := by omega
      exact mem_monomials28.mpr this
    by_contra hne
    have hflip : T ∈ fFlips b := (mem_fFlips_iff_delta hmono).mpr hne
    exact hTS (hout T hflip)

/-! ## Witness weights for the `25`-flip cut -/

/-- First weight `w ≥ s` at which the seed can cancel a smallest
`q`-flip of size `s` and ternary evaluation `β`. The value `0` marks
an immediate contradiction at the monomial itself (`w = s` already
cancels, but then the monomial is a common zero only if no further
condition is needed; those two cells are handled separately). -/
def witnessWeight (s : ℕ) (β : ZMod 3) : ℕ :=
  if s = 1 then
    if β = 0 then 1 else if β = 1 then 2 else 3
  else if s = 2 then
    if β = 0 then 5 else if β = 1 then 2 else 3
  else
    if β = 0 then 5 else if β = 1 then 6 else 3

lemma zmod3_eq_zero_or_one_or_two (β : ZMod 3) :
    β = 0 ∨ β = 1 ∨ β = 2 := by
  fin_cases β
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma witnessWeight_spec {s : ℕ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (β : ZMod 3) :
    s ≤ witnessWeight s β ∧
      witnessWeight s β ≤ 6 ∧
      Qwt (witnessWeight s β) = 1 ∧
      Bwt (witnessWeight s β) = -β := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs with rfl | rfl | rfl <;>
    rcases zmod3_eq_zero_or_one_or_two β with rfl | rfl | rfl <;>
    decide

lemma witnessWeight_cost {s : ℕ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (β : ZMod 3)
    (hne : witnessWeight s β ≠ s) :
    25 ≤ 1 + (if β ≠ 0 then 1 else 0) + (29 - witnessWeight s β) := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs with rfl | rfl | rfl <;>
    rcases zmod3_eq_zero_or_one_or_two β with rfl | rfl | rfl
  · exact (hne (by decide)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (hne (by decide)).elim

/-! ## Outside sites of additional flips -/

lemma exists_outside_site {S T : Finset (Fin 28)} (h : ¬ T ⊆ S) :
    ∃ x, x ∈ T ∧ x ∉ S := by
  simpa [subset_iff] using h

noncomputable def outsideSite (S T : Finset (Fin 28)) : Fin 28 :=
  if h : ¬ T ⊆ S then Classical.choose (exists_outside_site h) else 0

lemma outsideSite_mem {S T : Finset (Fin 28)} (h : ¬ T ⊆ S) :
    outsideSite S T ∈ T ∧ outsideSite S T ∉ S := by
  simp only [outsideSite, dite_eq_left h]
  exact Classical.choose_spec (exists_outside_site h)

/-- Additional flips: changed monomials whose support is not contained
in `S`. -/
def outsideQFlips (q : Poly (ZMod 2) (Fin 28) 3) (S : Finset (Fin 28)) :
    Finset (Finset (Fin 28)) :=
  (qFlips q).filter fun T => ¬ T ⊆ S

def outsideFFlips (b : Poly (ZMod 3) (Fin 28) 3) (S : Finset (Fin 28)) :
    Finset (Finset (Fin 28)) :=
  (fFlips b).filter fun T => ¬ T ⊆ S

def insideQFlips (q : Poly (ZMod 2) (Fin 28) 3) (S : Finset (Fin 28)) :
    Finset (Finset (Fin 28)) :=
  (qFlips q).filter fun T => T ⊆ S

def insideFFlips (b : Poly (ZMod 3) (Fin 28) 3) (S : Finset (Fin 28)) :
    Finset (Finset (Fin 28)) :=
  (fFlips b).filter fun T => T ⊆ S

lemma card_flips_split_q (q : Poly (ZMod 2) (Fin 28) 3) (S : Finset (Fin 28)) :
    (qFlips q).card = (insideQFlips q S).card + (outsideQFlips q S).card := by
  have :=
    card_filter_add_card_filter_not (s := qFlips q) (fun T => T ⊆ S)
  simpa [insideQFlips, outsideQFlips] using this.symm

lemma card_flips_split_f (b : Poly (ZMod 3) (Fin 28) 3) (S : Finset (Fin 28)) :
    (fFlips b).card = (insideFFlips b S).card + (outsideFFlips b S).card := by
  have :=
    card_filter_add_card_filter_not (s := fFlips b) (fun T => T ⊆ S)
  simpa [insideFFlips, outsideFFlips] using this.symm

lemma insideQ_pos_of_smallest {q : Poly (ZMod 2) (Fin 28) 3}
    {S : Finset (Fin 28)} (hS : S ∈ qFlips q) :
    1 ≤ (insideQFlips q S).card := by
  have : S ∈ insideQFlips q S := by
    simp [insideQFlips, hS]
  exact card_pos.mpr ⟨S, this⟩

lemma exists_inside_fFlip_of_eval_ne_zero
    {b : Poly (ZMod 3) (Fin 28) 3} {S : Finset (Fin 28)}
    (_hS : S ∈ monomials28) (hβ : eval (deltaF b) S ≠ 0) :
    (insideFFlips b S).Nonempty := by
  by_contra hempty
  have hzero : ∀ T ∈ S.powerset, (deltaF b).coeff T = 0 := by
    intro T hT
    have hTS : T ⊆ S := mem_powerset.mp hT
    by_cases h0 : T.card = 0 ∨ 3 < T.card
    · exact (deltaF b).coeff_eq_zero T h0
    · have hmono : T ∈ monomials28 := by
        have : 1 ≤ T.card ∧ T.card ≤ 3 := by omega
        exact mem_monomials28.mpr this
      by_contra hne
      have hflip : T ∈ fFlips b := (mem_fFlips_iff_delta hmono).mpr hne
      have : T ∈ insideFFlips b S := by
        simp [insideFFlips, hflip, hTS]
      exact hempty ⟨T, this⟩
  have : eval (deltaF b) S = 0 := by
    unfold eval
    exact sum_eq_zero hzero
  exact hβ this

lemma insideF_pos_of_eval_ne_zero
    {b : Poly (ZMod 3) (Fin 28) 3} {S : Finset (Fin 28)}
    (hS : S ∈ monomials28) (hβ : eval (deltaF b) S ≠ 0) :
    1 ≤ (insideFFlips b S).card :=
  card_pos.mpr (exists_inside_fFlip_of_eval_ne_zero hS hβ)

/-- Sites outside `S` picked from additional flips. -/
noncomputable def pickedSites (q : Poly (ZMod 2) (Fin 28) 3)
    (b : Poly (ZMod 3) (Fin 28) 3) (S : Finset (Fin 28)) :
    Finset (Fin 28) :=
  (outsideQFlips q S).image (outsideSite S) ∪
    (outsideFFlips b S).image (outsideSite S)

lemma pickedSites_subset_compl
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (S : Finset (Fin 28)) :
    pickedSites q b S ⊆ univ \ S := by
  intro x hx
  simp only [pickedSites, mem_union, mem_image] at hx
  rcases hx with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · have hnot : ¬ T ⊆ S := (mem_filter.mp hT).2
    have hx := outsideSite_mem (S := S) (T := T) hnot
    simp [mem_sdiff, hx.2]
  · have hnot : ¬ T ⊆ S := (mem_filter.mp hT).2
    have hx := outsideSite_mem (S := S) (T := T) hnot
    simp [mem_sdiff, hx.2]

lemma pickedSites_card_le
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (S : Finset (Fin 28)) :
    (pickedSites q b S).card ≤
      (outsideQFlips q S).card + (outsideFFlips b S).card := by
  unfold pickedSites
  refine (card_union_le _ _).trans ?_
  exact add_le_add card_image_le card_image_le

/-- Evaluation on `V` only sees monomials contained in `V`. If every
flip contained in `V` is contained in `S`, the deltas on `V` equal the
deltas on `S`. -/
lemma eval_delta_eq_of_flips_in_V_inside_S
    {q : Poly (ZMod 2) (Fin 28) 3} {b : Poly (ZMod 3) (Fin 28) 3}
    {S V : Finset (Fin 28)} (hSV : S ⊆ V)
    (hq : ∀ T ∈ qFlips q, T ⊆ V → T ⊆ S)
    (hf : ∀ T ∈ fFlips b, T ⊆ V → T ⊆ S) :
    eval (deltaQ q) V = eval (deltaQ q) S ∧
      eval (deltaF b) V = eval (deltaF b) S := by
  constructor
  · refine eval_eq_on_superset_of_flips_inside (deltaQ q) hSV ?_
    intro T hTV hTS
    by_cases hcard : T.card = 0 ∨ 3 < T.card
    · exact (deltaQ q).coeff_eq_zero T hcard
    · have hmono : T ∈ monomials28 :=
        mem_monomials28.mpr (by omega)
      by_contra hne
      exact hTS (hq T ((mem_qFlips_iff_delta hmono).mpr hne) hTV)
  · refine eval_eq_on_superset_of_flips_inside (deltaF b) hSV ?_
    intro T hTV hTS
    by_cases hcard : T.card = 0 ∨ 3 < T.card
    · exact (deltaF b).coeff_eq_zero T hcard
    · have hmono : T ∈ monomials28 :=
        mem_monomials28.mpr (by omega)
      by_contra hne
      exact hTS (hf T ((mem_fFlips_iff_delta hmono).mpr hne) hTV)

lemma outside_flip_meets_compl
    {S T V : Finset (Fin 28)} (hnot : ¬ T ⊆ S) (hTV : T ⊆ V)
    (_hSV : S ⊆ V) :
    outsideSite S T ∈ V \ S := by
  have hx := outsideSite_mem hnot
  exact mem_sdiff.mpr ⟨hTV hx.1, hx.2⟩

lemma flips_in_V_inside_of_avoid_picked
    {q : Poly (ZMod 2) (Fin 28) 3} {b : Poly (ZMod 3) (Fin 28) 3}
    {S V : Finset (Fin 28)} (hSV : S ⊆ V)
    (havoid : Disjoint (V \ S) (pickedSites q b S)) :
    (∀ T ∈ qFlips q, T ⊆ V → T ⊆ S) ∧
      (∀ T ∈ fFlips b, T ⊆ V → T ⊆ S) := by
  constructor
  · intro T hT hTV
    by_contra hnot
    have hpicked : outsideSite S T ∈ pickedSites q b S := by
      simp only [pickedSites, mem_union, mem_image]
      exact Or.inl ⟨T, mem_filter.mpr ⟨hT, hnot⟩, rfl⟩
    have hx : outsideSite S T ∈ V \ S :=
      outside_flip_meets_compl hnot hTV hSV
    exact (disjoint_left.mp havoid hx) hpicked
  · intro T hT hTV
    by_contra hnot
    have hpicked : outsideSite S T ∈ pickedSites q b S := by
      simp only [pickedSites, mem_union, mem_image]
      exact Or.inr ⟨T, mem_filter.mpr ⟨hT, hnot⟩, rfl⟩
    have hx : outsideSite S T ∈ V \ S :=
      outside_flip_meets_compl hnot hTV hSV
    exact (disjoint_left.mp havoid hx) hpicked

lemma exists_extension_avoiding
    {S P : Finset (Fin 28)} {w : ℕ}
    (hS : S.card ≤ w) (hw : w ≤ 28)
    (hP : P ⊆ univ \ S) (hcard : P.card ≤ 28 - w) :
    ∃ V : Finset (Fin 28),
      S ⊆ V ∧ V.card = w ∧ Disjoint (V \ S) P := by
  have hfree : w - S.card ≤ ((univ \ S) \ P).card := by
    have hScard : S.card ≤ 28 := by
      simpa using card_le_univ S
    have hcompl : (univ \ S).card = 28 - S.card := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ]
      simp
    have hdiff : ((univ \ S) \ P).card = (univ \ S).card - P.card :=
      card_sdiff_of_subset hP
    rw [hdiff, hcompl]
    omega
  obtain ⟨U, hUsub, hUcard⟩ :=
    exists_subset_card_eq hfree
  refine ⟨S ∪ U, subset_union_left, ?_, ?_⟩
  · have hdisj : Disjoint S U := by
      refine disjoint_left.mpr ?_
      intro x hxS hxU
      have : x ∈ (univ \ S) \ P := hUsub hxU
      simp [mem_sdiff] at this
      exact this.1 hxS
    rw [card_union_of_disjoint hdisj, hUcard]
    omega
  · refine disjoint_left.mpr ?_
    intro x hxV hxP
    have hxU : x ∈ U := by
      have : x ∈ S ∪ U := (mem_sdiff.mp hxV).1
      have hxS : x ∉ S := (mem_sdiff.mp hxV).2
      simpa [hxS] using this
    have : x ∈ (univ \ S) \ P := hUsub hxU
    exact (mem_sdiff.mp this).2 hxP

/-! ## The `25`-flip lower bound -/

lemma common_zero_of_witness
    {q : Poly (ZMod 2) (Fin 28) 3} {b : Poly (ZMod 3) (Fin 28) 3}
    {S V : Finset (Fin 28)} {w : ℕ}
    (hS : S ∈ qFlips q)
    (hmin : ∀ T ∈ qFlips q, S.card ≤ T.card)
    (hSV : S ⊆ V) (hVcard : V.card = w)
    (hQ : Qwt w = 1) (hB : Bwt w = -eval (deltaF b) S)
    (hflip :
      (∀ T ∈ qFlips q, T ⊆ V → T ⊆ S) ∧
        (∀ T ∈ fFlips b, T ⊆ V → T ⊆ S)) :
    eval q V = 0 ∧ eval b V = 0 := by
  have hΔ :=
    eval_delta_eq_of_flips_in_V_inside_S hSV hflip.1 hflip.2
  have hD : eval (deltaQ q) V = 1 := by
    rw [hΔ.1, eval_deltaQ_eq_coeff_of_smallest hS hmin]
  have hE : eval (deltaF b) V = eval (deltaF b) S := hΔ.2
  constructor
  · rw [eval_deltaQ, eval_symQ28, hVcard, hQ, hD]
    decide
  · rw [eval_deltaF, eval_symF28, hVcard, hE, hB]
    exact neg_add_cancel _

lemma immediate_common_zero_of_witness_self
    {q : Poly (ZMod 2) (Fin 28) 3} {b : Poly (ZMod 3) (Fin 28) 3}
    {S : Finset (Fin 28)}
    (hS : S ∈ qFlips q)
    (hmin : ∀ T ∈ qFlips q, S.card ≤ T.card)
    (hQ : Qwt S.card = 1)
    (hB : Bwt S.card = -eval (deltaF b) S) :
    eval q S = 0 ∧ eval b S = 0 := by
  have hD := eval_deltaQ_eq_coeff_of_smallest hS hmin
  constructor
  · rw [eval_deltaQ, eval_symQ28, hQ, hD]
    decide
  · rw [eval_deltaF, eval_symF28, hB]
    exact neg_add_cancel _

/-- **Clean `25`-flip lower bound.** A weak-OR pair on `28` points
differs from the symmetric seed in at least `25` coefficients. -/
theorem flipCount_ge_25_of_weakORPair
    {q : Poly (ZMod 2) (Fin 28) 3} {b : Poly (ZMod 3) (Fin 28) 3}
    (hpair : WeakORPair q b) : 25 ≤ flipCount q b := by
  by_cases hqempty : qFlips q = ∅
  · exact (no_weakORPair_of_qFlips_empty q b hqempty hpair).elim
  · have hqne : (qFlips q).Nonempty := ne_empty_iff_nonempty.mp hqempty
    obtain ⟨S, hS, hmin⟩ := exists_smallest_qFlip hqne
    have hSmono : S ∈ monomials28 := (mem_qFlips.mp hS).1
    have hs1 : 1 ≤ S.card := card_pos_of_mem_monomials28 hSmono
    have hs3 : S.card ≤ 3 := card_le_three_of_mem_monomials28 hSmono
    set β := eval (deltaF b) S
    set w := witnessWeight S.card β
    have hw := witnessWeight_spec hs1 hs3 β
    by_cases hwS : w = S.card
    · have hQ : Qwt S.card = 1 := by
        simpa [w, hwS] using hw.2.2.1
      have hB : Bwt S.card = -β := by
        simpa [w, hwS] using hw.2.2.2
      have hzero :=
        immediate_common_zero_of_witness_self hS hmin hQ hB
      have hne : S.Nonempty := nonempty_of_mem_monomials28 hSmono
      exact (hpair S hne hzero).elim
    · have hcost := witnessWeight_cost hs1 hs3 β hwS
      by_cases hbudget :
          (outsideQFlips q S).card + (outsideFFlips b S).card ≤ 28 - w
      · have hPcard : (pickedSites q b S).card ≤ 28 - w :=
          (pickedSites_card_le q b S).trans hbudget
        obtain ⟨V, hSV, hVcard, hdisj⟩ :=
          exists_extension_avoiding (S := S) (P := pickedSites q b S)
            hw.1 (le_trans hw.2.1 (by decide))
            (pickedSites_subset_compl q b S) hPcard
        have hflip :=
          flips_in_V_inside_of_avoid_picked (q := q) (b := b) hSV hdisj
        have hzero :=
          common_zero_of_witness hS hmin hSV hVcard hw.2.2.1 hw.2.2.2 hflip
        have hVne : V.Nonempty := by
          have : 1 ≤ V.card := by
            rw [hVcard]
            exact le_trans hs1 hw.1
          exact card_pos.mp this
        exact (hpair V hVne hzero).elim
      · have houtside :
            29 - w ≤
              (outsideQFlips q S).card + (outsideFFlips b S).card := by
          omega
        have hinsideQ : 1 ≤ (insideQFlips q S).card :=
          insideQ_pos_of_smallest hS
        have hsplitQ := card_flips_split_q q S
        have hsplitF := card_flips_split_f b S
        by_cases hβ : β = 0
        · have : 25 ≤ flipCount q b := by
            have hle : 1 + (29 - w) ≤ flipCount q b := by
              unfold flipCount
              omega
            have hcost' :
                25 ≤ 1 + (if β ≠ 0 then 1 else 0) + (29 - w) := hcost
            simp [hβ] at hcost'
            omega
          exact this
        · have hinsideF : 1 ≤ (insideFFlips b S).card :=
            insideF_pos_of_eval_ne_zero hSmono hβ
          have : 25 ≤ flipCount q b := by
            have hle : 1 + 1 + (29 - w) ≤ flipCount q b := by
              unfold flipCount
              omega
            have hcost' :
                25 ≤ 1 + (if β ≠ 0 then 1 else 0) + (29 - w) := hcost
            simp [hβ] at hcost'
            omega
          exact this

theorem no_weakORPair_near_sym_24
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (h : flipCount q b ≤ 24) : ¬ WeakORPair q b := by
  intro hpair
  have := flipCount_ge_25_of_weakORPair hpair
  omega

/-! ## Multilinear polynomials over `ZMod 3` -/

/-- Multilinear polynomial of degree at most `d` over `ZMod 3`, constant
term allowed. -/
structure MLPoly (ι : Type) [DecidableEq ι] (d : ℕ) where
  coeff : Finset ι → ZMod 3
  deg_le : ∀ s : Finset ι, d < s.card → coeff s = 0

def mlEval {ι : Type} [DecidableEq ι] {d : ℕ}
    (p : MLPoly ι d) (V : Finset ι) : ZMod 3 :=
  ∑ s ∈ V.powerset, p.coeff s

lemma mlEval_eq_zero_of_coeff_zero {ι : Type} [DecidableEq ι] {d : ℕ}
    {p : MLPoly ι d} (h : ∀ s, p.coeff s = 0) (V : Finset ι) :
    mlEval p V = 0 := by
  unfold mlEval
  exact sum_eq_zero fun s _ => h s

/-! ### Determinants over `ZMod 3` -/

/-- Determinant of a square matrix over `ZMod 3`, by cofactor expansion
along the first row. The input is a list of rows. -/
def detZ3 : ℕ → List (List (ZMod 3)) → ZMod 3
  | 0, _ => 1
  | n + 1, rows =>
    match rows with
    | [] => 0
    | row :: rest =>
      (List.range (n + 1)).foldl
        (fun acc j =>
          let minor :=
            rest.map fun r =>
              (List.range (n + 1)).filterMap fun k =>
                if k = j then none else r[k]?
          let sign : ZMod 3 := if j % 2 = 0 then 1 else -1
          acc + sign * (row[j]?.getD 0) * detZ3 n minor)
        0

lemma zmod3_neg_one : (-1 : ZMod 3) = 2 := by decide

/-! ### Pascal matrices for the two progressions -/

/-- Rows of the Pascal matrix at depth `j` for original residue `ρ`.
After `j` swap-differences there are `25 - 2j` bits and degree `6 - j`. -/
def pascalRows (ρ j : ℕ) : List (List (ZMod 3)) :=
  let n := 25 - 2 * j
  let d := 6 - j
  ((List.range (n + 1)).filter fun w => (w + j) % 4 = ρ).map fun w =>
    (List.range (d + 1)).map fun i => (w.choose i : ZMod 3)

/-- A square minor using the first `d+1` available progression weights. -/
def pascalMinor (ρ j : ℕ) : List (List (ZMod 3)) :=
  (pascalRows ρ j).take (7 - j)

def pascalMinorDet (ρ j : ℕ) : ZMod 3 :=
  detZ3 (7 - j) (pascalMinor ρ j)

set_option maxHeartbeats 4000000 in
lemma pascalMinorDet_ne_zero :
    ∀ ρ ∈ ([0, 1] : List ℕ), ∀ j ∈ List.range 7,
      pascalMinorDet ρ j ≠ 0 := by
  decide

/-! ### Symmetric coefficients -/

lemma exists_finset_card {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = k := by
  obtain ⟨s, _, hs⟩ :=
    exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hk)
  exact ⟨s, hs⟩

lemma coeff_eq_of_card_eq_of_swap
    {ι : Type} [DecidableEq ι] {d : ℕ} (p : MLPoly ι d)
    (hswap : ∀ i j : ι, i ≠ j → ∀ s : Finset ι, i ∉ s → j ∉ s →
      p.coeff (insert i s) = p.coeff (insert j s))
    {A B : Finset ι} (hcard : A.card = B.card) :
    p.coeff A = p.coeff B := by
  classical
  -- Induct on the size of the difference `A \ B`.
  suffices ∀ n, ∀ A B : Finset ι,
      A.card = B.card → (A \ B).card = n → p.coeff A = p.coeff B by
    exact this _ A B hcard rfl
  intro n
  induction n with
  | zero =>
    intro A B hAB hdiff
    have hsub : A ⊆ B := by
      intro x hx
      by_contra hxB
      have : x ∈ A \ B := mem_sdiff.mpr ⟨hx, hxB⟩
      have : 0 < (A \ B).card := card_pos.mpr ⟨x, this⟩
      omega
    have : A = B := eq_of_subset_of_card_le hsub (le_of_eq hAB.symm)
    simp [this]
  | succ n ih =>
    intro A B hAB hdiff
    have hne : (A \ B).Nonempty := by
      rw [← card_pos, hdiff]
      omega
    obtain ⟨x, hx⟩ := hne
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxB : x ∉ B := (mem_sdiff.mp hx).2
    have hBdiff : (B \ A).Nonempty := by
      by_contra hempty
      have hBA : B ⊆ A := by
        intro y hy
        by_contra hyA
        exact hempty ⟨y, mem_sdiff.mpr ⟨hy, hyA⟩⟩
      have : B = A := eq_of_subset_of_card_le hBA (le_of_eq hAB)
      exact hxB (this ▸ hxA)
    obtain ⟨y, hy⟩ := hBdiff
    have hyB : y ∈ B := (mem_sdiff.mp hy).1
    have hyA : y ∉ A := (mem_sdiff.mp hy).2
    have hxy : x ≠ y := fun h => hxB (h ▸ hyB)
    let A' : Finset ι := insert y (A.erase x)
    have hy_erase : y ∉ A.erase x := fun h => hyA (mem_of_mem_erase h)
    have hx_erase : x ∉ A.erase x := notMem_erase x A
    have hA : A = insert x (A.erase x) := (insert_erase hxA).symm
    have hswapA : p.coeff A = p.coeff A' := by
      rw [hA]
      exact hswap x y hxy (A.erase x) hx_erase hy_erase
    have hA'card : A'.card = A.card := by
      unfold A'
      rw [card_insert_of_notMem hy_erase, card_erase_of_mem hxA]
      have : 1 ≤ A.card := card_pos.mpr ⟨x, hxA⟩
      omega
    have hdiff' : (A' \ B).card = n := by
      have hxA' : x ∉ A' := by
        intro hx'
        have : x = y ∨ x ∈ A.erase x := by
          simpa [A'] using hx'
        rcases this with h | h
        · exact hxy h
        · exact hx_erase h
      have hyA' : y ∈ A' := mem_insert_self _ _
      have hset : A' \ B = (A \ B).erase x := by
        ext z
        constructor
        · intro hz
          have hzA' : z ∈ A' := (mem_sdiff.mp hz).1
          have hzB : z ∉ B := (mem_sdiff.mp hz).2
          have hz_ne_y : z ≠ y := fun h => hzB (h ▸ hyB)
          have hz_erase : z ∈ A.erase x := by
            have : z = y ∨ z ∈ A.erase x := by simpa [A'] using hzA'
            exact this.resolve_left hz_ne_y
          have hzA : z ∈ A := mem_of_mem_erase hz_erase
          have hz_ne_x : z ≠ x := ne_of_mem_erase hz_erase
          exact mem_erase.mpr ⟨hz_ne_x, mem_sdiff.mpr ⟨hzA, hzB⟩⟩
        · intro hz
          have hz_ne_x : z ≠ x := (mem_erase.mp hz).1
          have hzAB : z ∈ A \ B := (mem_erase.mp hz).2
          have hzA : z ∈ A := (mem_sdiff.mp hzAB).1
          have hzB : z ∉ B := (mem_sdiff.mp hzAB).2
          have hz_erase : z ∈ A.erase x := mem_erase.mpr ⟨hz_ne_x, hzA⟩
          exact mem_sdiff.mpr ⟨mem_insert_of_mem hz_erase, hzB⟩
      rw [hset, card_erase_of_mem hx, hdiff]
      omega
    have := ih A' B (hA'card.trans hAB) hdiff'
    exact hswapA.trans this

/-! ### Restriction and swap differences -/

/-- Sites other than `i` and `j`. -/
abbrev Rest {n : ℕ} (i j : Fin n) := { x : Fin n // x ≠ i ∧ x ≠ j }

lemma card_rest {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card (Rest i j) = n - 2 := by
  classical
  have hpred : ∀ x : Fin n, (x ≠ i ∧ x ≠ j) ↔ x ∉ ({i, j} : Finset (Fin n)) := by
    intro x
    constructor
    · intro hx hmem
      have : x = i ∨ x = j := by
        simpa [mem_insert, mem_singleton] using hmem
      exact this.elim hx.1 hx.2
    · intro hnot
      exact ⟨fun hxi => hnot (by simp [hxi]), fun hxj => hnot (by simp [hxj])⟩
  have : Fintype.card (Rest i j) =
      ((univ : Finset (Fin n)).filter fun x => x ≠ i ∧ x ≠ j).card := by
    rw [Fintype.card_subtype]
  rw [this]
  have hfilter :
      ((univ : Finset (Fin n)).filter fun x => x ≠ i ∧ x ≠ j) =
        univ \ ({i, j} : Finset (Fin n)) := by
    ext x
    constructor
    · intro hx
      have hx' := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hpair
      have : x = i ∨ x = j := by
        simpa [mem_insert, mem_singleton] using hpair
      exact this.elim hx'.1 hx'.2
    · intro hx
      refine mem_filter.mpr ⟨mem_univ _, (hpred x).mpr (mem_sdiff.mp hx).2⟩
  rw [hfilter, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_pair hij]

/-- Lift a finset of remaining sites to `Fin n`. -/
def liftRest {n : ℕ} {i j : Fin n} (s : Finset (Rest i j)) : Finset (Fin n) :=
  s.image Subtype.val

lemma liftRest_card {n : ℕ} {i j : Fin n} (s : Finset (Rest i j)) :
    (liftRest s).card = s.card :=
  card_image_of_injective _ Subtype.val_injective

lemma notMem_liftRest_left {n : ℕ} {i j : Fin n} (s : Finset (Rest i j)) :
    i ∉ liftRest (i := i) (j := j) s := by
  intro hi
  obtain ⟨x, _, hx⟩ := mem_image.mp hi
  exact x.property.1 hx

lemma notMem_liftRest_right {n : ℕ} {i j : Fin n} (s : Finset (Rest i j)) :
    j ∉ liftRest (i := i) (j := j) s := by
  intro hj
  obtain ⟨x, _, hx⟩ := mem_image.mp hj
  exact x.property.2 hx

/-- Swap-difference polynomial on the remaining sites. -/
def swapDiffPoly {n d : ℕ} (p : MLPoly (Fin n) (d + 1))
    (i j : Fin n) : MLPoly (Rest i j) d where
  coeff s :=
    p.coeff (insert i (liftRest s)) - p.coeff (insert j (liftRest s))
  deg_le := by
    intro s hs
    have hi : d + 1 < (insert i (liftRest (i := i) (j := j) s)).card := by
      rw [card_insert_of_notMem (notMem_liftRest_left s), liftRest_card]
      omega
    have hj : d + 1 < (insert j (liftRest (i := i) (j := j) s)).card := by
      rw [card_insert_of_notMem (notMem_liftRest_right s), liftRest_card]
      omega
    rw [p.deg_le _ hi, p.deg_le _ hj, sub_zero]

lemma mlEval_insert_split {n d : ℕ} (p : MLPoly (Fin n) d)
    {i : Fin n} {U : Finset (Fin n)} (hi : i ∉ U) :
    mlEval p (insert i U) =
      mlEval p U + ∑ s ∈ U.powerset, p.coeff (insert i s) := by
  unfold mlEval
  exact sum_powerset_insert_gen (fun s => p.coeff s) hi

lemma mlEval_swapDiff {n d : ℕ} (p : MLPoly (Fin n) (d + 1))
    {i j : Fin n} (_hij : i ≠ j) (U : Finset (Rest i j)) :
    mlEval (swapDiffPoly p i j) U =
      mlEval p (insert i (liftRest U)) -
        mlEval p (insert j (liftRest U)) := by
  have hiU : i ∉ liftRest (i := i) (j := j) U := notMem_liftRest_left U
  have hjU : j ∉ liftRest (i := i) (j := j) U := notMem_liftRest_right U
  have hsame : mlEval p (liftRest U) = mlEval p (liftRest U) := rfl
  rw [mlEval_insert_split p hiU, mlEval_insert_split p hjU]
  unfold mlEval swapDiffPoly
  -- The common sum over subsets of the lift cancels.
  have himg :
      ∑ s ∈ U.powerset,
          (p.coeff (insert i (liftRest s)) - p.coeff (insert j (liftRest s))) =
        ∑ s ∈ (liftRest (i := i) (j := j) U).powerset,
          (p.coeff (insert i s) - p.coeff (insert j s)) := by
    refine sum_bij (fun s _ => liftRest s) ?_ ?_ ?_ ?_
    · intro s hs
      refine mem_powerset.mpr ?_
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨y, mem_powerset.mp hs hy, rfl⟩
    · intro s₁ _ s₂ _ h
      apply eq_of_subset_of_card_le
      · intro x hx
        have hx1 : x.val ∈ s₁.image Subtype.val := mem_image_of_mem _ hx
        have hx2 : x.val ∈ s₂.image Subtype.val := by
          change x.val ∈ liftRest s₁ at hx1
          change x.val ∈ liftRest s₂
          rwa [← h]
        obtain ⟨y, hy, hval⟩ := mem_image.mp hx2
        rwa [← Subtype.val_injective hval]
      · rw [← liftRest_card s₁, ← liftRest_card s₂]
        exact le_of_eq (congrArg Finset.card h.symm)
    · intro t ht
      have htU : t ⊆ liftRest U := mem_powerset.mp ht
      refine ⟨t.preimage Subtype.val (Subtype.val_injective.injOn), ?_, ?_⟩
      · refine mem_powerset.mpr ?_
        intro x hx
        have : x.val ∈ t := mem_preimage.mp hx
        have : x.val ∈ liftRest U := htU this
        obtain ⟨y, hy, hyx⟩ := mem_image.mp this
        have : y = x := Subtype.val_injective hyx
        exact this ▸ hy
      · ext x
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact mem_preimage.mp hy
        · intro hx
          have hxU : x ∈ liftRest U := htU hx
          obtain ⟨y, _, hy⟩ := mem_image.mp hxU
          refine mem_image.mpr ⟨y, ?_, hy⟩
          exact mem_preimage.mpr (hy ▸ hx)
    · intro s _
      rfl
  rw [himg]
  have hsplit :
      ∑ s ∈ (liftRest (i := i) (j := j) U).powerset,
          (p.coeff (insert i s) - p.coeff (insert j s)) =
        (∑ s ∈ (liftRest U).powerset, p.coeff (insert i s)) -
          ∑ s ∈ (liftRest U).powerset, p.coeff (insert j s) := by
    simp [sum_sub_distrib]
  rw [hsplit]
  ring

/-! ### Progression vanishing is preserved by swap differences -/

lemma card_insert_liftRest {n : ℕ} {i j : Fin n} {U : Finset (Rest i j)}
    (_hij : i ≠ j) :
    (insert i (liftRest (j := j) U)).card = U.card + 1 ∧
      (insert j (liftRest (i := i) U)).card = U.card + 1 := by
  constructor
  · rw [card_insert_of_notMem (notMem_liftRest_left U), liftRest_card]
  · rw [card_insert_of_notMem (notMem_liftRest_right U), liftRest_card]

/-- If `p` vanishes on weights congruent to `ρ` mod `4`, the swap
difference vanishes on weights congruent to `ρ - 1` mod `4`. -/
lemma swapDiff_vanish_of_vanish {n d ρ : ℕ}
    (p : MLPoly (Fin n) (d + 1))
    (hvan : ∀ V : Finset (Fin n), V.card % 4 = ρ % 4 → mlEval p V = 0)
    {i j : Fin n} (hij : i ≠ j)
    (U : Finset (Rest i j))
    (hU : (U.card + 1) % 4 = ρ % 4) :
    mlEval (swapDiffPoly p i j) U = 0 := by
  have hcards := card_insert_liftRest (U := U) hij
  have h1 : mlEval p (insert i (liftRest U)) = 0 :=
    hvan _ (by rw [hcards.1, hU])
  have h2 : mlEval p (insert j (liftRest U)) = 0 :=
    hvan _ (by rw [hcards.2, hU])
  rw [mlEval_swapDiff p hij, h1, h2, sub_zero]

/-! ### The Pascal minor has trivial kernel -/

def zmod3Vals : List (ZMod 3) := [0, 1, 2]

def allVecsZ3 : ℕ → List (List (ZMod 3))
  | 0 => [[]]
  | n + 1 => (allVecsZ3 n).flatMap fun v => zmod3Vals.map fun x => x :: v

def dotZ3 (row c : List (ZMod 3)) : ZMod 3 :=
  (row.zip c).foldl (fun acc p => acc + p.1 * p.2) 0

def minorAnnihilates (ρ j : ℕ) (c : List (ZMod 3)) : Bool :=
  (pascalMinor ρ j).all fun row => dotZ3 row c == 0

def vecIsZero (c : List (ZMod 3)) : Bool :=
  c.all fun x => x == 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma pascalMinor_only_zero :
    ∀ ρ ∈ ([0, 1] : List ℕ), ∀ j ∈ List.range 7,
      ∀ c ∈ allVecsZ3 (7 - j),
        minorAnnihilates ρ j c = true → vecIsZero c = true := by
  decide

lemma mem_allVecsZ3 {n : ℕ} {c : List (ZMod 3)} (hc : c.length = n) :
    c ∈ allVecsZ3 n := by
  induction n generalizing c with
  | zero =>
    cases c with
    | nil => simp [allVecsZ3]
    | cons _ _ => cases hc
  | succ n ih =>
    cases c with
    | nil => cases hc
    | cons x xs =>
      have hxs : xs.length = n := by
        simpa using hc
      have hx : x ∈ zmod3Vals := by
        have : ∀ y : ZMod 3, y ∈ zmod3Vals := by decide
        exact this x
      simp only [allVecsZ3, List.mem_flatMap, List.mem_map]
      exact ⟨xs, ih hxs, x, hx, rfl⟩

lemma eq_zero_of_vecIsZero {c : List (ZMod 3)} (h : vecIsZero c = true) :
    ∀ x ∈ c, x = 0 := by
  intro x hx
  have := (List.all_eq_true.mp h) x hx
  simpa using this

/-! ### Interpolation theorem -/

lemma two_le_card_of_pos_degree {ι : Type} [Fintype ι]
    {j : ℕ} (hj : j ≤ 5) (hcard : Fintype.card ι = 25 - 2 * j) :
    2 ≤ Fintype.card ι := by
  rw [hcard]
  omega

lemma exists_two_distinct {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : 2 ≤ Fintype.card ι) : ∃ i j : ι, i ≠ j := by
  have : 1 < (univ : Finset ι).card := by
    simpa using (lt_of_lt_of_le (by decide : 1 < 2) h)
  obtain ⟨i, _, j, _, hij⟩ := one_lt_card.mp this
  exact ⟨i, j, hij⟩

lemma card_rest_fintype {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    Fintype.card { x : ι // x ≠ i ∧ x ≠ j } = Fintype.card ι - 2 := by
  classical
  have hpred : ∀ x : ι, (x ≠ i ∧ x ≠ j) ↔ x ∉ ({i, j} : Finset ι) := by
    intro x
    constructor
    · intro hx hmem
      have : x = i ∨ x = j := by
        simpa [mem_insert, mem_singleton] using hmem
      exact this.elim hx.1 hx.2
    · intro hnot
      exact ⟨fun hxi => hnot (by simp [hxi]), fun hxj => hnot (by simp [hxj])⟩
  have hcard :
      Fintype.card { x : ι // x ≠ i ∧ x ≠ j } =
        ((univ : Finset ι).filter fun x => x ≠ i ∧ x ≠ j).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hfilter :
      ((univ : Finset ι).filter fun x => x ≠ i ∧ x ≠ j) =
        univ \ ({i, j} : Finset ι) := by
    ext x
    constructor
    · intro hx
      have hx' := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hpair
      have : x = i ∨ x = j := by
        simpa [mem_insert, mem_singleton] using hpair
      exact this.elim hx'.1 hx'.2
    · intro hx
      exact mem_filter.mpr ⟨mem_univ _, (hpred x).mpr (mem_sdiff.mp hx).2⟩
  rw [hfilter, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hij]

/-- A chosen `k`-set, used only to read a symmetric coefficient. -/
noncomputable def someCard {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι) : Finset ι :=
  Classical.choose (exists_finset_card (ι := ι) hk)

lemma someCard_card {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (someCard (ι := ι) k hk).card = k :=
  Classical.choose_spec (exists_finset_card (ι := ι) hk)

/-- Symmetric coefficient of degree `k`, or `0` above the degree bound. -/
noncomputable def symCoeff {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (p : MLPoly ι d) (hd : d ≤ Fintype.card ι) (k : ℕ) : ZMod 3 :=
  if hk : k ≤ d then p.coeff (someCard (ι := ι) k (le_trans hk hd)) else 0

lemma coeff_eq_symCoeff {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (p : MLPoly ι d)
    (hsym : ∀ s t : Finset ι, s.card = t.card → p.coeff s = p.coeff t)
    (hd : d ≤ Fintype.card ι) (s : Finset ι) :
    p.coeff s = symCoeff p hd s.card := by
  unfold symCoeff
  by_cases hs : s.card ≤ d
  · simp [hs]
    exact hsym s _ (by rw [someCard_card])
  · have hlt : d < s.card := Nat.lt_of_not_ge hs
    simp [hs, p.deg_le s hlt]

lemma mlEval_symmetric {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (p : MLPoly ι d)
    (hsym : ∀ s t : Finset ι, s.card = t.card → p.coeff s = p.coeff t)
    (hd : d ≤ Fintype.card ι) (V : Finset ι) :
    mlEval p V =
      ∑ k ∈ range (d + 1),
        symCoeff p hd k * (V.card.choose k : ZMod 3) := by
  unfold mlEval
  rw [sum_congr rfl fun s _ => coeff_eq_symCoeff p hsym hd s]
  rw [sum_powerset_apply_card (x := V) (f := symCoeff p hd)]
  -- `∑ k ∈ range (|V|+1), C(|V|,k) • c_k`
  have hnsmul :
      ∑ k ∈ range (V.card + 1), V.card.choose k • symCoeff p hd k =
        ∑ k ∈ range (V.card + 1),
          symCoeff p hd k * (V.card.choose k : ZMod 3) := by
    refine sum_congr rfl ?_
    intro k _
    rw [nsmul_eq_mul, mul_comm]
  rw [hnsmul]
  -- Align the two ranges.
  by_cases hVd : V.card ≤ d
  · -- Extra terms on the right have `C(|V|, k) = 0`.
    have hsub : range (V.card + 1) ⊆ range (d + 1) := by
      intro k hk
      simp only [mem_range] at hk ⊢
      omega
    rw [← sum_subset hsub]
    intro k hk hkV
    have hkgt : V.card < k := by
      simp only [mem_range, not_lt] at hk hkV
      omega
    simp [Nat.choose_eq_zero_of_lt hkgt]
  · -- Extra terms on the left have coefficient `0`.
    have hdV : d < V.card := Nat.lt_of_not_ge hVd
    have hsub : range (d + 1) ⊆ range (V.card + 1) := by
      intro k hk
      simp only [mem_range] at hk ⊢
      omega
    rw [← sum_subset hsub]
    intro k hk hkd
    have hkgt : d < k := by
      simp only [mem_range, not_lt] at hk hkd
      omega
    have : ¬ k ≤ d := not_le_of_gt hkgt
    simp [symCoeff, this]

/-! ### Reindexing along an equivalence -/

def reindexML {ι : Type} [DecidableEq ι] {n d : ℕ}
    (e : ι ≃ Fin n) (p : MLPoly ι d) : MLPoly (Fin n) d where
  coeff t := p.coeff (t.map e.symm.toEmbedding)
  deg_le := by
    intro t ht
    have : d < (t.map e.symm.toEmbedding).card := by
      simpa [card_map] using ht
    exact p.deg_le _ this

lemma image_symm_image {ι : Type} [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (t : Finset (Fin n)) :
    (t.image e.symm).image e = t := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
    obtain ⟨z, hz, hzx⟩ := mem_image.mp hx
    have : z = y := by
      calc z = e (e.symm z) := by simp
        _ = e x := by rw [hzx]
        _ = y := hxy
    exact this ▸ hz
  · intro hy
    refine mem_image.mpr ⟨e.symm y, mem_image.mpr ⟨y, hy, rfl⟩, by simp⟩

lemma image_image_symm {ι : Type} [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (s : Finset ι) :
    (s.image e).image e.symm = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
    have : z = x := by
      calc z = e.symm (e z) := by simp
        _ = e.symm y := by rw [hzy]
        _ = x := hyx
    exact this ▸ hz
  · intro hx
    exact mem_image.mpr ⟨e x, mem_image.mpr ⟨x, hx, rfl⟩, by simp⟩

lemma map_eq_image_emb {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (s : Finset α) :
    s.map f = s.image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact mem_image.mpr ⟨a, ha, rfl⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_map.mpr ⟨a, ha, rfl⟩

lemma map_eq_image_equiv {ι : Type} [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (s : Finset ι) :
    s.map e.toEmbedding = s.image e :=
  map_eq_image_emb e.toEmbedding s

lemma powerset_map_equiv {ι : Type} [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (V : Finset ι) :
    (V.map e.toEmbedding).powerset =
      V.powerset.map ⟨fun s => s.map e.toEmbedding,
        Finset.map_injective e.toEmbedding⟩ := by
  ext t
  constructor
  · intro ht
    have htV : t ⊆ V.image (e : ι → Fin n) := by
      intro y hy
      have : y ∈ V.map e.toEmbedding := (mem_powerset.mp ht) hy
      simpa [map_eq_image_equiv] using this
    refine mem_map.mpr ⟨t.image e.symm, ?_, ?_⟩
    · refine mem_powerset.mpr ?_
      intro x hx
      have hex : e x ∈ t := by
        have hback := image_symm_image e t
        rw [← hback]
        exact mem_image.mpr ⟨x, hx, rfl⟩
      have : e x ∈ V.image (e : ι → Fin n) := htV hex
      obtain ⟨z, hz, hzx⟩ := mem_image.mp this
      have : z = x := e.injective hzx
      exact this ▸ hz
    · simp [map_eq_image_equiv, image_symm_image]
  · intro ht
    obtain ⟨s, hs, rfl⟩ := mem_map.mp ht
    refine mem_powerset.mpr ?_
    intro y hy
    have : y ∈ s.image (e : ι → Fin n) := by
      simpa [map_eq_image_equiv] using hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp this
    have : e x ∈ V.map e.toEmbedding :=
      mem_map.mpr ⟨x, mem_powerset.mp hs hx, rfl⟩
    exact this

lemma mlEval_reindexML {ι : Type} [DecidableEq ι] {n d : ℕ}
    (e : ι ≃ Fin n) (p : MLPoly ι d) (V : Finset ι) :
    mlEval (reindexML e p) (V.map e.toEmbedding) = mlEval p V := by
  unfold mlEval reindexML
  rw [powerset_map_equiv e V, sum_map]
  refine sum_congr rfl ?_
  intro s _
  have : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
    rw [map_eq_image_equiv, map_eq_image_emb]
    exact image_image_symm e s
  simp [this]

lemma coeff_eq_zero_of_reindex {ι : Type} [DecidableEq ι] {n d : ℕ}
    (e : ι ≃ Fin n) (p : MLPoly ι d)
    (h : ∀ t, (reindexML e p).coeff t = 0) :
    ∀ s, p.coeff s = 0 := by
  intro s
  have := h (s.map e.toEmbedding)
  simpa [reindexML, map_map] using this

/-! ### The interpolation theorem on `Fin n` -/

lemma degree_zero_interpolation {n ρ j : ℕ}
    (hcard : n = 25 - 2 * j) (hj : j = 6)
    (hρ : ρ = 0 ∨ ρ = 1)
    (p : MLPoly (Fin n) 0)
    (hvan : ∀ V : Finset (Fin n), (V.card + j) % 4 = ρ % 4 → mlEval p V = 0) :
    ∀ s, p.coeff s = 0 := by
  have hn : n = 13 := by omega
  subst hn
  subst hj
  -- A weight whose shift lands on the progression.
  let w : ℕ := if ρ = 0 then 2 else 3
  have hw : w ≤ 13 := by
    rcases hρ with rfl | rfl <;> decide
  obtain ⟨V, hV⟩ := exists_finset_card (ι := Fin 13) (k := w) (by simpa using hw)
  have hprog : (V.card + 6) % 4 = ρ % 4 := by
    rw [hV]
    rcases hρ with rfl | rfl <;> decide
  have hzero : mlEval p V = 0 := hvan V hprog
  have hconst : mlEval p V = p.coeff ∅ := by
    unfold mlEval
    have : ∀ s ∈ V.powerset, p.coeff s = if s = ∅ then p.coeff ∅ else 0 := by
      intro s _
      by_cases hs : s = ∅
      · simp [hs]
      · have : 0 < s.card := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
        simp [hs, p.deg_le s this]
    rw [sum_congr rfl this, sum_ite_eq']
    simp
  have hempty : p.coeff ∅ = 0 := by
    rw [← hconst, hzero]
  intro s
  by_cases hs : s = ∅
  · simp [hs, hempty]
  · have : 0 < s.card := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
    exact p.deg_le s this

/-- The finite identity used to read a Pascal row as a dot product. -/
lemma dotZ3_range_eq {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (m w : ℕ) (p : MLPoly ι d) (hd : d ≤ Fintype.card ι) :
    dotZ3 ((List.range (m + 1)).map fun i => (w.choose i : ZMod 3))
        ((List.range (m + 1)).map fun k => symCoeff p hd k) =
      ∑ k ∈ range (m + 1),
        (w.choose k : ZMod 3) * symCoeff p hd k := by
  induction m with
  | zero =>
    simp [dotZ3]
  | succ m ih =>
    have hrow :
        (List.range (m + 2)).map (fun i => (w.choose i : ZMod 3)) =
          ((List.range (m + 1)).map fun i => (w.choose i : ZMod 3)) ++
            [(w.choose (m + 1) : ZMod 3)] := by
      simp [List.range_succ]
    have hcol :
        (List.range (m + 2)).map (fun k => symCoeff p hd k) =
          ((List.range (m + 1)).map fun k => symCoeff p hd k) ++
            [symCoeff p hd (m + 1)] := by
      simp [List.range_succ]
    rw [hrow, hcol]
    unfold dotZ3
    rw [List.zip_append]
    · rw [List.foldl_append]
      -- The fold over the prefix is the previous dot product.
      have hpref :
          List.foldl (fun acc p => acc + p.1 * p.2) 0
              (((List.range (m + 1)).map fun i => (w.choose i : ZMod 3)).zip
                ((List.range (m + 1)).map fun k => symCoeff p hd k)) =
            dotZ3 ((List.range (m + 1)).map fun i => (w.choose i : ZMod 3))
              ((List.range (m + 1)).map fun k => symCoeff p hd k) :=
        rfl
      rw [hpref, ih, sum_range_succ]
      simp [sum_range_succ]
    · simp

lemma interpolation_fin :
    ∀ d, d ≤ 6 →
      ∀ ρ, ρ = 0 ∨ ρ = 1 →
        ∀ p : MLPoly (Fin (2 * d + 13)) d,
          (∀ V : Finset (Fin (2 * d + 13)),
              (V.card + (6 - d)) % 4 = ρ % 4 → mlEval p V = 0) →
          ∀ s, p.coeff s = 0 := by
  intro d
  induction d with
  | zero =>
    intro _ ρ hρ p hvan
    exact degree_zero_interpolation (n := 13) (ρ := ρ) (j := 6)
      (by decide) rfl hρ p (by
        intro V hV
        exact hvan V (by simpa using hV))
  | succ d ih =>
    intro hd ρ hρ p hvan
    have hd6 : d ≤ 6 := Nat.le_of_succ_le hd
    have hcard2 : 2 ≤ 2 * (d + 1) + 13 := by omega
    obtain ⟨i, j, hij⟩ := exists_two_distinct (ι := Fin (2 * (d + 1) + 13))
      (by simp)
    -- Every swap difference vanishes, by the inductive hypothesis.
    have hswap : ∀ a b : Fin (2 * (d + 1) + 13), a ≠ b →
        ∀ s : Finset (Fin (2 * (d + 1) + 13)), a ∉ s → b ∉ s →
          p.coeff (insert a s) = p.coeff (insert b s) := by
      intro a b hab s ha hb
      -- Transport the swap difference to `Fin (2*d+13)`.
      have hrest : Fintype.card (Rest a b) = 2 * d + 13 := by
        rw [card_rest hab]
        omega
      let e : Rest a b ≃ Fin (2 * d + 13) :=
        Fintype.equivFinOfCardEq hrest
      let q : MLPoly (Rest a b) d := swapDiffPoly (n := 2 * (d + 1) + 13) p a b
      have hqvan :
          ∀ U : Finset (Rest a b),
            (U.card + (6 - d)) % 4 = ρ % 4 → mlEval q U = 0 := by
        intro U hU
        have hshift : (U.card + 1 + (6 - (d + 1))) % 4 = ρ % 4 := by
          have : 6 - d = (6 - (d + 1)) + 1 := by omega
          -- `(U.card + 1) + (5 - d) = U.card + (6 - d)`
          have hj : 6 - (d + 1) = 5 - d := by omega
          have : U.card + 1 + (6 - (d + 1)) = U.card + (6 - d) := by omega
          rw [this, hU]
        have hcards := card_insert_liftRest (U := U) hab
        have h1 :
            mlEval p (insert a (liftRest U)) = 0 := by
          apply hvan
          rw [hcards.1]
          have : U.card + 1 + (6 - (d + 1)) = U.card + (6 - d) := by omega
          rwa [this]
        have h2 :
            mlEval p (insert b (liftRest U)) = 0 := by
          apply hvan
          rw [hcards.2]
          have : U.card + 1 + (6 - (d + 1)) = U.card + (6 - d) := by omega
          rwa [this]
        rw [mlEval_swapDiff p hab, h1, h2, sub_zero]
      let qFin : MLPoly (Fin (2 * d + 13)) d := reindexML e q
      have hqFin_van :
          ∀ V : Finset (Fin (2 * d + 13)),
            (V.card + (6 - d)) % 4 = ρ % 4 → mlEval qFin V = 0 := by
        intro V hV
        let U : Finset (Rest a b) := V.map e.symm.toEmbedding
        have hUcard : U.card = V.card := card_map _
        have : mlEval qFin V = mlEval q U := by
          have := mlEval_reindexML e q U
          -- `U.map e = V`
          have hmap : U.map e.toEmbedding = V := by
            ext x
            simp [U, map_map]
          rw [← hmap]
          exact this
        rw [this]
        exact hqvan U (by rw [hUcard]; exact hV)
      have hq0 : ∀ t, qFin.coeff t = 0 :=
        ih hd6 ρ hρ qFin hqFin_van
      have hqcoeff : ∀ t, q.coeff t = 0 :=
        coeff_eq_zero_of_reindex e q hq0
      -- Recover the swap equality on the lifted set `s`.
      have hsrest : ∃ t : Finset (Rest a b), liftRest t = s := by
        refine ⟨s.preimage Subtype.val (Subtype.val_injective.injOn), ?_⟩
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact mem_preimage.mp hy
        · intro hx
          have hx' : x ≠ a ∧ x ≠ b := ⟨fun h => ha (h ▸ hx), fun h => hb (h ▸ hx)⟩
          refine mem_image.mpr ⟨⟨x, hx'⟩, ?_, rfl⟩
          exact mem_preimage.mpr hx
      obtain ⟨t, ht⟩ := hsrest
      have := hqcoeff t
      simp only [q, swapDiffPoly] at this
      rw [ht] at this
      exact sub_eq_zero.mp this
    have hsym : ∀ s t : Finset (Fin (2 * (d + 1) + 13)),
        s.card = t.card → p.coeff s = p.coeff t :=
      fun s t hst => coeff_eq_of_card_eq_of_swap p hswap hst
    -- Symmetric coefficients are killed by the Pascal minor.
    have hdcard : d + 1 ≤ Fintype.card (Fin (2 * (d + 1) + 13)) := by
      simp [Fintype.card_fin]
      omega
    let cList : List (ZMod 3) :=
      (List.range (d + 2)).map fun k => symCoeff p hdcard k
    have hcLen : cList.length = 7 - (6 - (d + 1)) := by
      simp [cList]
      omega
    have hdepth : 6 - (d + 1) ≤ 6 := by omega
    have hρmem : ρ ∈ ([0, 1] : List ℕ) := by
      rcases hρ with rfl | rfl <;> simp
    have hminor :
        minorAnnihilates ρ (6 - (d + 1)) cList = true := by
      -- Each minor row is the evaluation on a progression weight.
      unfold minorAnnihilates
      rw [List.all_eq_true]
      intro row hrow
      -- Identify the weight that produced this row.
      have hrows : row ∈ pascalMinor ρ (6 - (d + 1)) := hrow
      -- Use the definition of `pascalMinor` / `pascalRows`.
      simp only [pascalMinor, pascalRows] at hrows
      obtain ⟨w, hw, hrow_eq0⟩ := List.mem_map.mp (List.mem_of_mem_take hrows)
      have hwmem := List.mem_filter.mp hw
      have hwrange : w ≤ 2 * (d + 1) + 13 := by
        have := List.mem_range.mp hwmem.1
        omega
      obtain ⟨V, hV⟩ :=
        exists_finset_card (ι := Fin (2 * (d + 1) + 13)) (k := w)
          (by simpa [Fintype.card_fin] using hwrange)
      have hprog : (V.card + (6 - (d + 1))) % 4 = ρ % 4 := by
        rw [hV]
        have hwρ : (w + (6 - (d + 1))) % 4 = ρ := by
          simpa using hwmem.2
        have hρ4 : ρ % 4 = ρ := by
          rcases hρ with rfl | rfl <;> decide
        rw [hwρ, hρ4]
      have heval : mlEval p V = 0 := hvan V hprog
      have hsymEval := mlEval_symmetric p hsym hdcard V
      rw [hsymEval, hV] at heval
      -- The dot product equals the symmetric evaluation.
      have hdot :
          dotZ3
              ((List.range (d + 2)).map fun i => (w.choose i : ZMod 3))
              cList = 0 := by
        -- Expand both sides.
        have hsum :
            ∑ k ∈ range (d + 2),
                symCoeff p hdcard k * (w.choose k : ZMod 3) = 0 := heval
        -- Convert the list fold to the finset sum.
        have hfold :
            dotZ3
                ((List.range (d + 2)).map fun i => (w.choose i : ZMod 3))
                cList =
              ∑ k ∈ range (d + 2),
                (w.choose k : ZMod 3) * symCoeff p hdcard k := by
          simpa [cList] using dotZ3_range_eq (d + 1) w p hdcard
        rw [hfold]
        convert hsum using 1
        refine sum_congr rfl ?_
        intro k _
        ring
      have hcols : 6 - (6 - (d + 1)) + 1 = d + 2 := by omega
      rw [← hrow_eq0, hcols]
      simp [hdot]
    have hmemc : cList ∈ allVecsZ3 (7 - (6 - (d + 1))) :=
      mem_allVecsZ3 hcLen
    have hzeroList : vecIsZero cList = true :=
      pascalMinor_only_zero ρ hρmem (6 - (d + 1))
        (List.mem_range.mpr (by omega)) cList hmemc hminor
    have hc0 : ∀ k, k ≤ d + 1 → symCoeff p hdcard k = 0 := by
      intro k hk
      have : symCoeff p hdcard k ∈ cList := by
        simp only [cList, List.mem_map, List.mem_range]
        exact ⟨k, by omega, rfl⟩
      exact eq_zero_of_vecIsZero hzeroList _ this
    intro s
    have hs : s.card ≤ d + 1 ∨ d + 1 < s.card := le_or_gt s.card (d + 1)
    rcases hs with hs | hs
    · have := coeff_eq_symCoeff p hsym hdcard s
      rw [this]
      exact hc0 s.card hs
    · exact p.deg_le s hs

/-- Interpolation on the `25`-bit faces that arise after cut-toggling. -/
theorem interpolation_fin25 (ρ : ℕ) (hρ : ρ = 0 ∨ ρ = 1)
    (p : MLPoly (Fin 25) 6)
    (hvan : ∀ V : Finset (Fin 25), V.card % 4 = ρ % 4 → mlEval p V = 0) :
    ∀ s, p.coeff s = 0 :=
  interpolation_fin 6 (by decide) ρ hρ p (by
    intro V hV
    exact hvan V (by simpa using hV))

/-! ## Binary graph of changed pairs -/

/-- Changed `q`-pairs: the edges of the binary graph `G`. -/
def changedPairs (q : Poly (ZMod 2) (Fin 28) 3) : Finset (Finset (Fin 28)) :=
  (qFlips q).filter fun s => s.card = 2

lemma mem_changedPairs {q : Poly (ZMod 2) (Fin 28) 3} {s : Finset (Fin 28)} :
    s ∈ changedPairs q ↔ s ∈ qFlips q ∧ s.card = 2 := by
  simp [changedPairs, mem_filter]

/-- Number of changed pairs contained in `V`. -/
def pairCount (q : Poly (ZMod 2) (Fin 28) 3) (V : Finset (Fin 28)) : ℕ :=
  ((V.powersetCard 2).filter fun s => s ∈ changedPairs q).card

/-- `D` vanishes on every singleton and every triple. -/
def deltaVanishesOnSmall (q : Poly (ZMod 2) (Fin 28) 3) : Prop :=
  (∀ i : Fin 28, eval (deltaQ q) {i} = 0) ∧
    ∀ T : Finset (Fin 28), T.card = 3 → eval (deltaQ q) T = 0

lemma deltaQ_singleton_coeff {q : Poly (ZMod 2) (Fin 28) 3} (i : Fin 28) :
    eval (deltaQ q) {i} = (deltaQ q).coeff {i} := by
  unfold eval
  have : ({i} : Finset (Fin 28)).powerset = {∅, {i}} := by
    ext s
    simp [subset_singleton_iff]
  rw [this]
  simp [(deltaQ q).coeff_eq_zero ∅ (Or.inl rfl)]

lemma deltaQ_triple_coeff_eq_pair_sum
    {q : Poly (ZMod 2) (Fin 28) 3}
    (hsmall : deltaVanishesOnSmall q)
    {T : Finset (Fin 28)} (hT : T.card = 3) :
    (deltaQ q).coeff T =
      ∑ s ∈ T.powersetCard 2, (deltaQ q).coeff s := by
  have heval : eval (deltaQ q) T = 0 := hsmall.2 T hT
  have hsplit := eval_cubic_by_card (deltaQ q) T
  -- `eval_cubic_by_card` is stated for `ZMod 2` polynomials of degree 3.
  have hsing : ∑ s ∈ T.powersetCard 1, (deltaQ q).coeff s = 0 := by
    apply sum_eq_zero
    intro s hs
    have hcard : s.card = 1 := (mem_powersetCard.mp hs).2
    obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
    have := hsmall.1 i
    rwa [deltaQ_singleton_coeff] at this
  have hpair_triple :
      ∑ s ∈ T.powersetCard 2, (deltaQ q).coeff s +
        ∑ s ∈ T.powersetCard 3, (deltaQ q).coeff s = 0 := by
    have := hsplit
    -- eval = sing + pairs + triples
    rw [heval] at this
    -- this : 0 = sing + pairs + triples
    rw [hsing, zero_add] at this
    exact this.symm
  have htrip : T.powersetCard 3 = {T} := by
    ext s
    constructor
    · intro hs
      have hsub : s ⊆ T := (mem_powersetCard.mp hs).1
      have hcard : s.card = 3 := (mem_powersetCard.mp hs).2
      have : s = T := eq_of_subset_of_card_le hsub (by omega)
      simp [this]
    · intro hs
      have : s = T := mem_singleton.mp hs
      subst this
      exact mem_powersetCard.mpr ⟨subset_rfl, hT⟩
  rw [htrip] at hpair_triple
  simp at hpair_triple
  -- pairs + triple = 0, so triple = pairs over `ZMod 2`.
  have hneg : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
  exact hneg _ _ hpair_triple

lemma pair_coeff_eq_ite_changed
    {q : Poly (ZMod 2) (Fin 28) 3} {s : Finset (Fin 28)}
    (hs : s.card = 2) :
    (deltaQ q).coeff s = if s ∈ changedPairs q then 1 else 0 := by
  by_cases h : s ∈ changedPairs q
  · have hflip : s ∈ qFlips q := (mem_changedPairs.mp h).1
    simp [h, deltaQ_coeff_eq_one_of_flip hflip]
  · have hmono : s ∈ monomials28 :=
      mem_monomials28.mpr ⟨by omega, by omega⟩
    have hnot : s ∉ qFlips q := fun hf => h (mem_changedPairs.mpr ⟨hf, hs⟩)
    have : (deltaQ q).coeff s = 0 := by
      by_contra hne
      exact hnot ((mem_qFlips_iff_delta hmono).mpr hne)
    simp [h, this]

/-- On an even set, vanishing of `D` on singletons and triples forces
`D` to equal the parity of changed pairs. -/
lemma eval_deltaQ_even_eq_pair_parity
    {q : Poly (ZMod 2) (Fin 28) 3}
    (hsmall : deltaVanishesOnSmall q)
    {V : Finset (Fin 28)} (hV : V.card % 2 = 0) :
    eval (deltaQ q) V = (pairCount q V : ZMod 2) := by
  by_cases hsmallV : V.card < 2
  · have hpairs : V.powersetCard 2 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      have : s.card ≤ V.card := card_le_card (mem_powersetCard.mp hs).1
      have : s.card = 2 := (mem_powersetCard.mp hs).2
      omega
    have htrip : V.powersetCard 3 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      have : s.card ≤ V.card := card_le_card (mem_powersetCard.mp hs).1
      have : s.card = 3 := (mem_powersetCard.mp hs).2
      omega
    have hsing : ∑ s ∈ V.powersetCard 1, (deltaQ q).coeff s = 0 := by
      apply sum_eq_zero
      intro s hs
      obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      have := hsmall.1 i
      rwa [deltaQ_singleton_coeff] at this
    rw [eval_cubic_by_card, hsing, hpairs, htrip]
    simp [pairCount, hpairs]
  · have hge : 2 ≤ V.card := Nat.le_of_not_gt hsmallV
    have hsplit := eval_cubic_by_card (deltaQ q) V
    have hsing : ∑ s ∈ V.powersetCard 1, (deltaQ q).coeff s = 0 := by
      apply sum_eq_zero
      intro s hs
      obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      have := hsmall.1 i
      rwa [deltaQ_singleton_coeff] at this
    have htrip :
        ∑ T ∈ V.powersetCard 3, (deltaQ q).coeff T =
          ∑ T ∈ V.powersetCard 3,
            ∑ s ∈ T.powersetCard 2, (deltaQ q).coeff s := by
      refine sum_congr rfl ?_
      intro T hT
      exact deltaQ_triple_coeff_eq_pair_sum hsmall (mem_powersetCard.mp hT).2
    have hswap :
        ∑ T ∈ V.powersetCard 3,
            ∑ s ∈ T.powersetCard 2, (deltaQ q).coeff s =
          ∑ s ∈ V.powersetCard 2,
            ∑ T ∈ V.powersetCard 3,
              if s ⊆ T then (deltaQ q).coeff s else 0 := by
      have h1 :
          ∑ T ∈ V.powersetCard 3,
              ∑ s ∈ T.powersetCard 2, (deltaQ q).coeff s =
            ∑ T ∈ V.powersetCard 3,
              ∑ s ∈ V.powersetCard 2,
                if s ⊆ T then (deltaQ q).coeff s else 0 := by
        refine sum_congr rfl ?_
        intro T hT
        have hTsub : T ⊆ V := (mem_powersetCard.mp hT).1
        have hsub :
            T.powersetCard 2 = (V.powersetCard 2).filter fun s => s ⊆ T := by
          ext s
          constructor
          · intro hs
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp hs).2⟩,
              (mem_powersetCard.mp hs).1⟩
            exact (mem_powersetCard.mp hs).1.trans hTsub
          · intro hs
            exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2,
              (mem_powersetCard.mp (mem_filter.mp hs).1).2⟩
        rw [hsub, sum_filter]
      rw [h1, sum_comm]
    have hcount :
        ∑ s ∈ V.powersetCard 2,
            ∑ T ∈ V.powersetCard 3,
              (if s ⊆ T then (deltaQ q).coeff s else 0) =
          ∑ s ∈ V.powersetCard 2,
            ((V.card - 2 : ℕ) : ZMod 2) * (deltaQ q).coeff s := by
      refine sum_congr rfl ?_
      intro s hs
      have hscard : s.card = 2 := (mem_powersetCard.mp hs).2
      have hssub : s ⊆ V := (mem_powersetCard.mp hs).1
      have hfilter :
          ∑ T ∈ V.powersetCard 3, (if s ⊆ T then (deltaQ q).coeff s else 0) =
            (((V.powersetCard 3).filter fun T => s ⊆ T).card : ZMod 2) *
              (deltaQ q).coeff s := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hfilter]
      have hcard_triples' :
          ((V.powersetCard 3).filter fun T => s ⊆ T).card = V.card - 2 := by
        let f : { x // x ∈ V \ s } → Finset (Fin 28) := fun x => insert x.1 s
        have hinj : Function.Injective f := by
          intro x y hxy
          apply Subtype.ext
          have hx : x.1 ∉ s := (mem_sdiff.mp x.2).2
          have : x.1 ∈ insert y.1 s := by
            have : x.1 ∈ insert x.1 s := mem_insert_self _ _
            change insert x.1 s = insert y.1 s at hxy
            rwa [hxy] at this
          rcases mem_insert.mp this with h | h
          · exact h
          · exact (hx h).elim
        have himage :
            (V.powersetCard 3).filter (fun T => s ⊆ T) =
              ((V \ s).attach).image f := by
          ext T
          constructor
          · intro hT
            have hmem := mem_filter.mp hT
            have hTcard : T.card = 3 := (mem_powersetCard.mp hmem.1).2
            have hTsub : T ⊆ V := (mem_powersetCard.mp hmem.1).1
            have hsT : s ⊆ T := hmem.2
            have hdiff : (T \ s).card = 1 := by
              rw [card_sdiff_of_subset hsT, hTcard, hscard]
            obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
            have hxmem : x ∈ T \ s := by simp [hx]
            have hxVs : x ∈ V \ s :=
              mem_sdiff.mpr ⟨hTsub (mem_sdiff.mp hxmem).1, (mem_sdiff.mp hxmem).2⟩
            refine mem_image.mpr ⟨⟨x, hxVs⟩, mem_attach _ _, ?_⟩
            apply eq_of_subset_of_card_le
            · intro y hy
              rcases mem_insert.mp hy with rfl | hys
              · exact (mem_sdiff.mp hxmem).1
              · exact hsT hys
            · rw [card_insert_of_notMem (mem_sdiff.mp hxmem).2, hscard, hTcard]
          · intro hT
            obtain ⟨x, _, rfl⟩ := mem_image.mp hT
            have hxs : x.1 ∉ s := (mem_sdiff.mp x.2).2
            have hxV : x.1 ∈ V := (mem_sdiff.mp x.2).1
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_insert _ _⟩
            · intro y hy
              rcases mem_insert.mp hy with rfl | hys
              · exact hxV
              · exact hssub hys
            · rw [card_insert_of_notMem hxs, hscard]
        rw [himage, card_image_of_injective _ hinj, card_attach,
          card_sdiff_of_subset hssub, hscard]
      rw [hcard_triples']
    rw [hsplit, hsing, zero_add, htrip, hswap, hcount]
    have heven : ((V.card - 2 : ℕ) : ZMod 2) = 0 := by
      have : (V.card - 2) % 2 = 0 := by omega
      rw [natCast_mod_two, this]
      rfl
    have hzero :
        ∑ s ∈ V.powersetCard 2,
            ((V.card - 2 : ℕ) : ZMod 2) * (deltaQ q).coeff s = 0 := by
      simp [heven]
    have hpairs :
        ∑ s ∈ V.powersetCard 2, (deltaQ q).coeff s =
          (pairCount q V : ZMod 2) := by
      have hrew :
          ∑ s ∈ V.powersetCard 2, (deltaQ q).coeff s =
            ∑ s ∈ V.powersetCard 2,
              (if s ∈ changedPairs q then (1 : ZMod 2) else 0) := by
        refine sum_congr rfl ?_
        intro s hs
        exact pair_coeff_eq_ite_changed (mem_powersetCard.mp hs).2
      rw [hrew, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hzero, add_zero, hpairs]

/-! ### Cut toggling -/

/-- Unordered pairs with one endpoint in `A` and one outside `A`. -/
def cutPairs (A : Finset (Fin 28)) : Finset (Finset (Fin 28)) :=
  ((univ : Finset (Fin 28)).powersetCard 2).filter fun e =>
    (e ∩ A).card = 1

/-- Toggle the cut of `A`: symmetric difference with the cut pairs. -/
def toggleCut (G : Finset (Finset (Fin 28))) (A : Finset (Fin 28)) :
    Finset (Finset (Fin 28)) :=
  (G ∪ cutPairs A).filter fun e => ¬ (e ∈ G ∧ e ∈ cutPairs A)

lemma mem_cutPairs {A e : Finset (Fin 28)} :
    e ∈ cutPairs A ↔ e.card = 2 ∧ (e ∩ A).card = 1 := by
  simp [cutPairs, mem_filter, mem_powersetCard, subset_univ]

lemma cut_meets_triple_even {A T : Finset (Fin 28)} (hT : T.card = 3) :
    ((T.powersetCard 2).filter fun e => e ∈ cutPairs A).card % 2 = 0 := by
  -- A cut meets a triangle in 0 or 2 edges.
  let tA := T ∩ A
  have hcases : tA.card = 0 ∨ tA.card = 1 ∨ tA.card = 2 ∨ tA.card = 3 := by
    have : tA.card ≤ 3 := (card_le_card inter_subset_left).trans_eq hT
    omega
  have hcount :
      ((T.powersetCard 2).filter fun e => e ∈ cutPairs A).card =
        tA.card * (T.card - tA.card) := by
    -- Cut edges inside `T` are pairs with exactly one end in `T ∩ A`.
    have himage :
        (T.powersetCard 2).filter (fun e => e ∈ cutPairs A) =
          (tA ×ˢ (T \ tA)).image fun p => ({p.1, p.2} : Finset (Fin 28)) := by
      ext e
      constructor
      · intro he
        have he' := mem_filter.mp he
        have hecard : e.card = 2 := (mem_powersetCard.mp he'.1).2
        have hesub : e ⊆ T := (mem_powersetCard.mp he'.1).1
        have hcut : (e ∩ A).card = 1 := (mem_cutPairs.mp he'.2).2
        obtain ⟨x, hx⟩ := card_eq_one.mp hcut
        have hxmem : x ∈ e ∩ A := by simp [hx]
        have hxE : x ∈ e := (mem_inter.mp hxmem).1
        have hxA : x ∈ A := (mem_inter.mp hxmem).2
        have hdiff : (e \ {x}).card = 1 := by
          rw [card_sdiff_of_subset (by simp [hxE]), hecard]
          simp
        obtain ⟨y, hy⟩ := card_eq_one.mp hdiff
        have hymem : y ∈ e \ {x} := by simp [hy]
        have hyE : y ∈ e := (mem_sdiff.mp hymem).1
        have hyx : y ≠ x := by
          intro h
          exact (mem_sdiff.mp hymem).2 (by simp [h])
        have hyA : y ∉ A := by
          intro hyA
          have : y ∈ e ∩ A := mem_inter.mpr ⟨hyE, hyA⟩
          have : y = x := by simpa [hx] using this
          exact hyx this
        have heq : e = {x, y} := by
          apply eq_of_subset_of_card_le
          · intro z hz
            by_cases hzx : z = x
            · simp [hzx]
            · have : z ∈ e \ {x} := mem_sdiff.mpr ⟨hz, by simp [hzx]⟩
              have : z = y := by simpa [hy] using this
              simp [this]
          · rw [hecard, card_pair hyx.symm]
        refine mem_image.mpr ⟨(x, y), ?_, heq.symm⟩
        refine mem_product.mpr ⟨?_, ?_⟩
        · exact mem_inter.mpr ⟨hesub hxE, hxA⟩
        · refine mem_sdiff.mpr ⟨hesub hyE, ?_⟩
          intro hyTA
          exact hyA (mem_inter.mp hyTA).2
      · intro he
        obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp he
        have hx := (mem_product.mp hp).1
        have hy := (mem_product.mp hp).2
        have hxT : x ∈ T := (mem_inter.mp hx).1
        have hxA : x ∈ A := (mem_inter.mp hx).2
        have hyT : y ∈ T := (mem_sdiff.mp hy).1
        have hyA : y ∉ A := fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨hyT, h⟩)
        have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hxy⟩, ?_⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hxT
          · rw [mem_singleton.mp hz]
            exact hyT
        · refine mem_cutPairs.mpr ⟨card_pair hxy, ?_⟩
          have : ({x, y} ∩ A) = {x} := by
            ext z
            constructor
            · intro hz
              have hzA : z ∈ A := (mem_inter.mp hz).2
              have : z = x ∨ z = y := by simpa using (mem_inter.mp hz).1
              rcases this with rfl | rfl
              · simp
              · exact (hyA hzA).elim
            · intro hz
              have : z = x := mem_singleton.mp hz
              subst this
              exact mem_inter.mpr ⟨by simp, hxA⟩
          simp [this]
    rw [himage, card_image_of_injOn]
    · rw [card_product, card_sdiff_of_subset inter_subset_left, hT]
    · intro p hp q hq hpq
      -- `{p.1,p.2} = {q.1,q.2}` with `p.1,q.1 ∈ tA` and `p.2,q.2 ∉ tA`.
      have hp1 : p.1 ∈ tA := (mem_product.mp hp).1
      have hq1 : q.1 ∈ tA := (mem_product.mp hq).1
      have hp2 : p.2 ∉ tA := (mem_sdiff.mp (mem_product.mp hp).2).2
      have hq2 : q.2 ∉ tA := (mem_sdiff.mp (mem_product.mp hq).2).2
      have hpq' : ({p.1, p.2} : Finset (Fin 28)) = {q.1, q.2} := hpq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin 28)) := by
        have hpMem : p.1 ∈ ({p.1, p.2} : Finset (Fin 28)) := by simp
        rwa [hpq'] at hpMem
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin 28)) := by
        have hpMem : p.2 ∈ ({p.1, p.2} : Finset (Fin 28)) := by simp
        rwa [hpq'] at hpMem
      have hp1q : p.1 = q.1 := by
        rcases mem_insert.mp h1 with h | h
        · exact h
        · have heq : p.1 = q.2 := mem_singleton.mp h
          exact (hq2 (heq ▸ hp1)).elim
      have hp2q : p.2 = q.2 := by
        rcases mem_insert.mp h2 with h | h
        · have heq : p.2 = q.1 := h
          exact (hp2 (heq ▸ hq1)).elim
        · exact mem_singleton.mp h
      exact Prod.ext hp1q hp2q
  rw [hcount]
  rcases hcases with h | h | h | h <;> simp [h, hT]

/-- Edges of `G` contained in `T`. -/
def edgesIn (G : Finset (Finset (Fin 28))) (T : Finset (Fin 28)) :
    Finset (Finset (Fin 28)) :=
  (T.powersetCard 2).filter fun e => e ∈ G

lemma toggleCut_subset_pairs {G : Finset (Finset (Fin 28))}
    {A : Finset (Fin 28)}
    (hG : ∀ e ∈ G, e.card = 2) :
    ∀ e ∈ toggleCut G A, e.card = 2 := by
  intro e he
  have := (mem_filter.mp he).1
  rcases mem_union.mp this with h | h
  · exact hG e h
  · exact (mem_cutPairs.mp h).1

lemma edgesIn_toggle_card_mod_two
    {G : Finset (Finset (Fin 28))} {A T : Finset (Fin 28)}
    (hT : T.card = 3) :
    (edgesIn (toggleCut G A) T).card % 2 = (edgesIn G T).card % 2 := by
  -- Symmetric difference changes the edge count by the even cut contribution,
  -- up to the usual inclusion of edges outside `G`.
  let C := (T.powersetCard 2).filter fun e => e ∈ cutPairs A
  have hC : C.card % 2 = 0 := cut_meets_triple_even hT
  have hset :
      edgesIn (toggleCut G A) T =
        ((edgesIn G T) ∪ C).filter fun e => ¬ (e ∈ edgesIn G T ∧ e ∈ C) := by
    ext e
    constructor
    · intro he
      have heT : e ∈ T.powersetCard 2 := (mem_filter.mp he).1
      have heTog : e ∈ toggleCut G A := (mem_filter.mp he).2
      have hmem := mem_filter.mp heTog
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rcases mem_union.mp hmem.1 with hG | hCmem
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨heT, hG⟩))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨heT, hCmem⟩))
      · intro hboth
        apply hmem.2
        exact ⟨(mem_filter.mp hboth.1).2, (mem_filter.mp hboth.2).2⟩
    · intro he
      have hmem := mem_filter.mp he
      have heT : e ∈ T.powersetCard 2 := by
        rcases mem_union.mp hmem.1 with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
      refine mem_filter.mpr ⟨heT, ?_⟩
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rcases mem_union.mp hmem.1 with h | h
        · exact mem_union.mpr (Or.inl (mem_filter.mp h).2)
        · exact mem_union.mpr (Or.inr (mem_filter.mp h).2)
      · intro hboth
        apply hmem.2
        exact ⟨mem_filter.mpr ⟨heT, hboth.1⟩, mem_filter.mpr ⟨heT, hboth.2⟩⟩
  -- `|X Δ Y| ≡ |X| + |Y| (mod 2)`.
  have hmod :
      (((edgesIn G T) ∪ C).filter fun e => ¬ (e ∈ edgesIn G T ∧ e ∈ C)).card % 2 =
        ((edgesIn G T).card + C.card) % 2 := by
    let X := edgesIn G T
    have hdisj : Disjoint (X \ C) (C \ X) := disjoint_sdiff_sdiff
    have hunion :
        ((X ∪ C).filter fun e => ¬ (e ∈ X ∧ e ∈ C)) = (X \ C) ∪ (C \ X) := by
      ext e
      simp [mem_sdiff, mem_union]
      tauto
    rw [hunion, card_union_of_disjoint hdisj]
    have hX : (X \ C).card = X.card - (X ∩ C).card := by
      rw [card_sdiff, inter_comm]
    -- Use the standard identity `|X \ C| + |C \ X| + 2|X ∩ C| = |X| + |C|`.
    have hsum :
        (X \ C).card + (C \ X).card + 2 * (X ∩ C).card = X.card + C.card := by
      have h1 := card_sdiff_add_card_inter X C
      have h2 := card_sdiff_add_card_inter C X
      -- `|X \ C| + |X ∩ C| = |X|`, `|C \ X| + |C ∩ X| = |C|`.
      rw [inter_comm C X] at h2
      omega
    have hmod2 :
        ((X \ C).card + (C \ X).card) % 2 = (X.card + C.card) % 2 := by
      rw [← hsum]
      omega
    exact hmod2
  rw [hset, hmod, Nat.add_mod, hC]
  simp

/-- Odd triples of a pair graph. -/
def oddTriples (G : Finset (Finset (Fin 28))) : Finset (Finset (Fin 28)) :=
  ((univ : Finset (Fin 28)).powersetCard 3).filter fun T =>
    (edgesIn G T).card % 2 = 1

lemma toggleCut_preserves_oddTriples
    (G : Finset (Finset (Fin 28))) (A : Finset (Fin 28)) :
    oddTriples (toggleCut G A) = oddTriples G := by
  ext T
  simp only [oddTriples, mem_filter]
  constructor
  · intro h
    exact ⟨h.1, by rw [← edgesIn_toggle_card_mod_two (G := G) (A := A)
      (mem_powersetCard.mp h.1).2, h.2]⟩
  · intro h
    exact ⟨h.1, by rw [edgesIn_toggle_card_mod_two (G := G) (A := A)
      (mem_powersetCard.mp h.1).2, h.2]⟩

/-- Neighbours of `v` in the pair graph `G`. -/
def graphNeighbors (G : Finset (Finset (Fin 28))) (v : Fin 28) :
    Finset (Fin 28) :=
  (univ : Finset (Fin 28)).filter fun u => u ≠ v ∧ ({u, v} : Finset (Fin 28)) ∈ G

lemma card_univ_fin28 : (univ : Finset (Fin 28)).card = 28 := by
  simp

/-- Odd triples containing `v`. -/
def oddTriplesThrough (G : Finset (Finset (Fin 28))) (v : Fin 28) :
    Finset (Finset (Fin 28)) :=
  (oddTriples G).filter fun T => v ∈ T

lemma sum_oddTriplesThrough (G : Finset (Finset (Fin 28))) :
    ∑ v : Fin 28, (oddTriplesThrough G v).card = 3 * (oddTriples G).card := by
  have hswap :
      ∑ v : Fin 28, (oddTriplesThrough G v).card =
        ∑ T ∈ oddTriples G, ∑ v : Fin 28, if v ∈ T then 1 else 0 := by
    simp only [oddTriplesThrough]
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [hswap]
  have hinner : ∀ T ∈ oddTriples G,
      ∑ v : Fin 28, (if v ∈ T then 1 else 0) = 3 := by
    intro T hT
    have hcard : T.card = 3 :=
      (mem_powersetCard.mp (mem_filter.mp hT).1).2
    have hfilter : (univ : Finset (Fin 28)).filter (fun v => v ∈ T) = T := by
      ext v
      simp
    rw [← sum_filter, hfilter, ← card_eq_sum_ones, hcard]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
  simp [mul_comm]

lemma exists_vertex_few_odd_triples (G : Finset (Finset (Fin 28))) :
    ∃ v : Fin 28, 28 * (oddTriplesThrough G v).card ≤ 3 * (oddTriples G).card := by
  by_contra h
  have h : ∀ v : Fin 28, 3 * (oddTriples G).card < 28 * (oddTriplesThrough G v).card := by
    intro v
    exact Nat.not_le.mp (fun hv => h ⟨v, hv⟩)
  have hsum := sum_oddTriplesThrough G
  have hlt :
      ∑ v : Fin 28, 3 * (oddTriples G).card <
        ∑ v : Fin 28, 28 * (oddTriplesThrough G v).card := by
    refine sum_lt_sum ?_ ?_
    · intro v _
      exact le_of_lt (h v)
    · exact ⟨0, mem_univ _, h 0⟩
  have hleft : ∑ v : Fin 28, 3 * (oddTriples G).card =
      28 * (3 * (oddTriples G).card) := by
    simp [sum_const]
  have hright : ∑ v : Fin 28, 28 * (oddTriplesThrough G v).card =
      28 * ∑ v : Fin 28, (oddTriplesThrough G v).card := by
    rw [mul_sum]
  rw [hleft, hright, hsum] at hlt
  omega

lemma pair_swap (x y : Fin 28) :
    ({x, y} : Finset (Fin 28)) = {y, x} := by
  ext z
  simp [or_comm]

lemma card_triple_of_ne {v a b : Fin 28}
    (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b) :
    ({v, a, b} : Finset (Fin 28)).card = 3 := by
  have hv : v ∉ ({a, b} : Finset (Fin 28)) := by
    simp [ha.symm, hb.symm]
  rw [show ({v, a, b} : Finset (Fin 28)) = insert v {a, b} by
    ext z; simp]
  rw [card_insert_of_notMem hv, card_pair hab]

/-- Edges of a triple are exactly the three pairs. -/
lemma powersetCard_two_triple {v a b : Fin 28}
    (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b) :
    ({v, a, b} : Finset (Fin 28)).powersetCard 2 =
      {({v, a} : Finset (Fin 28)), {v, b}, {a, b}} := by
  ext e
  constructor
  · intro he
    have hecard : e.card = 2 := (mem_powersetCard.mp he).2
    have hesub : e ⊆ ({v, a, b} : Finset (Fin 28)) :=
      (mem_powersetCard.mp he).1
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hecard
    have hx : x = v ∨ x = a ∨ x = b := by
      simpa using hesub (show x ∈ ({x, y} : Finset (Fin 28)) by simp)
    have hy : y = v ∨ y = a ∨ y = b := by
      simpa using hesub (show y ∈ ({x, y} : Finset (Fin 28)) by simp)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · simp
    · simp
    · simp [pair_swap]
    · exact (hxy rfl).elim
    · simp
    · simp [pair_swap]
    · simp [pair_swap]
    · exact (hxy rfl).elim
  · intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine mem_powersetCard.mpr ⟨?_, card_pair ha.symm⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp
    · refine mem_powersetCard.mpr ⟨?_, card_pair hb.symm⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp
    · refine mem_powersetCard.mpr ⟨?_, card_pair hab⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp

lemma edgesIn_triple_card {G : Finset (Finset (Fin 28))} {v a b : Fin 28}
    (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b) :
    (edgesIn G ({v, a, b} : Finset (Fin 28))).card =
      (if ({v, a} : Finset (Fin 28)) ∈ G then 1 else 0) +
      (if ({v, b} : Finset (Fin 28)) ∈ G then 1 else 0) +
      (if ({a, b} : Finset (Fin 28)) ∈ G then 1 else 0) := by
  have hdist1 : ({v, a} : Finset (Fin 28)) ≠ {v, b} := by
    intro h
    have : a ∈ ({v, b} : Finset (Fin 28)) := by
      have : a ∈ ({v, a} : Finset (Fin 28)) := by simp
      rwa [h] at this
    rcases mem_insert.mp this with h' | h'
    · exact ha h'
    · exact hab (mem_singleton.mp h')
  have hdist2 : ({v, a} : Finset (Fin 28)) ≠ {a, b} := by
    intro h
    have : v ∈ ({a, b} : Finset (Fin 28)) := by
      have : v ∈ ({v, a} : Finset (Fin 28)) := by simp
      rwa [h] at this
    simp [ha.symm, hb.symm] at this
  have hdist3 : ({v, b} : Finset (Fin 28)) ≠ {a, b} := by
    intro h
    have : v ∈ ({a, b} : Finset (Fin 28)) := by
      have : v ∈ ({v, b} : Finset (Fin 28)) := by simp
      rwa [h] at this
    simp [ha.symm, hb.symm] at this
  unfold edgesIn
  rw [powersetCard_two_triple ha hb hab]
  -- Cardinality of a filtered three-element set.
  have hcard3 :
      ∀ P : Finset (Fin 28) → Prop, ∀ [DecidablePred P],
        ((({({v, a} : Finset (Fin 28)), ({v, b} : Finset (Fin 28)),
            ({a, b} : Finset (Fin 28))} : Finset (Finset (Fin 28)))).filter P).card =
          (if P ({v, a} : Finset (Fin 28)) then 1 else 0) +
          (if P ({v, b} : Finset (Fin 28)) then 1 else 0) +
          (if P ({a, b} : Finset (Fin 28)) then 1 else 0) := by
    intro P _
    have hva_not : ({v, a} : Finset (Fin 28)) ∉
        ({({v, b} : Finset (Fin 28)), {a, b}} : Finset (Finset (Fin 28))) := by
      simp [hdist1, hdist2]
    have hvb_not : ({v, b} : Finset (Fin 28)) ∉
        ({({a, b} : Finset (Fin 28))} : Finset (Finset (Fin 28))) := by
      simp [hdist3]
    have hcard_all :
        (({({v, a} : Finset (Fin 28)), ({v, b} : Finset (Fin 28)),
            ({a, b} : Finset (Fin 28))} : Finset (Finset (Fin 28)))).card = 3 := by
      rw [card_insert_of_notMem hva_not, card_insert_of_notMem hvb_not,
        card_singleton]
    let S : Finset (Finset (Fin 28)) :=
      {({v, a} : Finset (Fin 28)), {v, b}, {a, b}}
    have hmemS : ∀ e, e ∈ S ↔
        e = ({v, a} : Finset (Fin 28)) ∨ e = {v, b} ∨ e = {a, b} := by
      intro e; simp [S]
    by_cases h1 : P ({v, a} : Finset (Fin 28)) <;>
      by_cases h2 : P ({v, b} : Finset (Fin 28)) <;>
        by_cases h3 : P ({a, b} : Finset (Fin 28))
    · have hfilter : S.filter P = S := by
        ext e; constructor
        · intro he; exact (mem_filter.mp he).1
        · intro he
          refine mem_filter.mpr ⟨he, ?_⟩
          rcases (hmemS e).mp he with rfl | rfl | rfl
          · exact h1
          · exact h2
          · exact h3
      change (S.filter P).card = _
      rw [hfilter, hcard_all]
      simp [h1, h2, h3]
    · have hfilter : S.filter P = {({v, a} : Finset (Fin 28)), {v, b}} := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · simp
          · simp
          · exact (h3 this.2).elim
        · intro he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inl rfl), h1⟩
          · exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inr (Or.inl rfl)), h2⟩
      change (S.filter P).card = _
      rw [hfilter]
      have : ({v, a} : Finset (Fin 28)) ∉ ({({v, b} : Finset (Fin 28))} : Finset _) := by
        simp [hdist1]
      rw [card_insert_of_notMem this, card_singleton]
      simp [h1, h2, h3]
    · -- h1, ¬h2, h3
      have hfilter : S.filter P = {({v, a} : Finset (Fin 28)), {a, b}} := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · simp
          · exact (h2 this.2).elim
          · simp
        · intro he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inl rfl), h1⟩
          · exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inr (Or.inr rfl)), h3⟩
      change (S.filter P).card = _
      rw [hfilter]
      have : ({v, a} : Finset (Fin 28)) ∉ ({({a, b} : Finset (Fin 28))} : Finset _) := by
        simp [hdist2]
      rw [card_insert_of_notMem this, card_singleton]
      simp [h1, h2, h3]
    · -- h1, ¬h2, ¬h3
      have hfilter : S.filter P = {({v, a} : Finset (Fin 28))} := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · simp
          · exact (h2 this.2).elim
          · exact (h3 this.2).elim
        · intro he
          have : e = ({v, a} : Finset (Fin 28)) := mem_singleton.mp he
          subst this
          exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inl rfl), h1⟩
      change (S.filter P).card = _
      rw [hfilter, card_singleton]
      simp [h1, h2, h3]
    · -- ¬h1, h2, h3
      have hfilter : S.filter P = {({v, b} : Finset (Fin 28)), {a, b}} := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · exact (h1 this.2).elim
          · simp
          · simp
        · intro he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inr (Or.inl rfl)), h2⟩
          · exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inr (Or.inr rfl)), h3⟩
      change (S.filter P).card = _
      rw [hfilter, card_insert_of_notMem hvb_not, card_singleton]
      simp [h1, h2, h3]
    · -- ¬h1, h2, ¬h3
      have hfilter : S.filter P = {({v, b} : Finset (Fin 28))} := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · exact (h1 this.2).elim
          · simp
          · exact (h3 this.2).elim
        · intro he
          have : e = ({v, b} : Finset (Fin 28)) := mem_singleton.mp he
          subst this
          exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inr (Or.inl rfl)), h2⟩
      change (S.filter P).card = _
      rw [hfilter, card_singleton]
      simp [h1, h2, h3]
    · -- ¬h1, ¬h2, h3
      have hfilter : S.filter P = {({a, b} : Finset (Fin 28))} := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · exact (h1 this.2).elim
          · exact (h2 this.2).elim
          · simp
        · intro he
          have : e = ({a, b} : Finset (Fin 28)) := mem_singleton.mp he
          subst this
          exact mem_filter.mpr ⟨(hmemS _).mpr (Or.inr (Or.inr rfl)), h3⟩
      change (S.filter P).card = _
      rw [hfilter, card_singleton]
      simp [h1, h2, h3]
    · -- none
      have hfilter : S.filter P = ∅ := by
        ext e; constructor
        · intro he
          have := mem_filter.mp he
          rcases (hmemS e).mp this.1 with rfl | rfl | rfl
          · exact (h1 this.2).elim
          · exact (h2 this.2).elim
          · exact (h3 this.2).elim
        · intro he
          exact (notMem_empty e he).elim
      change (S.filter P).card = _
      rw [hfilter]
      simp [h1, h2, h3]
  exact hcard3 (fun e => e ∈ G)

lemma neighbor_iff_star {G : Finset (Finset (Fin 28))} {v u : Fin 28}
    (hu : u ≠ v) :
    u ∈ graphNeighbors G v ↔ ({v, u} : Finset (Fin 28)) ∈ G := by
  simp [graphNeighbors, hu, pair_swap u v]

/-- Intersection of `{a,b}` with the neighbourhood of `v`. -/
lemma inter_pair_neighbors {G : Finset (Finset (Fin 28))} {v a b : Fin 28}
    (hab : a ≠ b) :
    ({a, b} ∩ graphNeighbors G v).card =
      (if a ∈ graphNeighbors G v then 1 else 0) +
      (if b ∈ graphNeighbors G v then 1 else 0) := by
  by_cases ha : a ∈ graphNeighbors G v <;>
    by_cases hb : b ∈ graphNeighbors G v
  · have : ({a, b} ∩ graphNeighbors G v) = {a, b} := by
      ext z; constructor
      · intro hz; exact (mem_inter.mp hz).1
      · intro hz
        refine mem_inter.mpr ⟨hz, ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact ha
        · rw [mem_singleton.mp hz]
          exact hb
    simp [this, card_pair hab, ha, hb]
  · have : ({a, b} ∩ graphNeighbors G v) = {a} := by
      ext z; constructor
      · intro hz
        have hzN : z ∈ graphNeighbors G v := (mem_inter.mp hz).2
        have : z = a ∨ z = b := by simpa using (mem_inter.mp hz).1
        rcases this with rfl | rfl
        · simp
        · exact (hb hzN).elim
      · intro hz
        have : z = a := mem_singleton.mp hz
        subst this
        exact mem_inter.mpr ⟨by simp, ha⟩
    simp [this, ha, hb]
  · have : ({a, b} ∩ graphNeighbors G v) = {b} := by
      ext z; constructor
      · intro hz
        have hzN : z ∈ graphNeighbors G v := (mem_inter.mp hz).2
        have : z = a ∨ z = b := by simpa using (mem_inter.mp hz).1
        rcases this with rfl | rfl
        · exact (ha hzN).elim
        · simp
      · intro hz
        have : z = b := mem_singleton.mp hz
        subst this
        exact mem_inter.mpr ⟨by simp, hb⟩
    simp [this, ha, hb]
  · have : ({a, b} ∩ graphNeighbors G v) = ∅ := by
      ext z; constructor
      · intro hz
        have hzN : z ∈ graphNeighbors G v := (mem_inter.mp hz).2
        have : z = a ∨ z = b := by simpa using (mem_inter.mp hz).1
        rcases this with rfl | rfl
        · exact (ha hzN).elim
        · exact (hb hzN).elim
      · intro hz
        exact (notMem_empty z hz).elim
    simp [this, ha, hb]

/-- After toggling the neighbourhood cut of `v`, an edge disjoint from `v`
remains precisely when the triple through `v` is odd. -/
lemma residual_edge_iff_odd_triple
    {G : Finset (Finset (Fin 28))} {v a b : Fin 28}
    (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b) :
    ({a, b} : Finset (Fin 28)) ∈ toggleCut G (graphNeighbors G v) ↔
      ({v, a, b} : Finset (Fin 28)) ∈ oddTriples G := by
  let N := graphNeighbors G v
  have hcardN := inter_pair_neighbors (G := G) (v := v) (a := a) (b := b) hab
  have hcount := edgesIn_triple_card (G := G) ha hb hab
  have htriple := card_triple_of_ne ha hb hab
  constructor
  · intro hres
    have hodd : (edgesIn G ({v, a, b} : Finset (Fin 28))).card % 2 = 1 := by
      rw [hcount]
      by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N
      · have hnotcut : ({a, b} : Finset (Fin 28)) ∉ cutPairs N := by
          intro hc
          have hcutcard := (mem_cutPairs.mp hc).2
          have hNcard : ({a, b} ∩ N).card = 2 := by
            simp [N, haN, hbN, card_pair hab]
          rw [hNcard] at hcutcard
          exact absurd hcutcard (by decide)
        have hG : ({a, b} : Finset (Fin 28)) ∈ G := by
          rcases mem_union.mp (mem_filter.mp hres).1 with hG | hc
          · exact hG
          · exact (hnotcut hc).elim
        have haG : ({v, a} : Finset (Fin 28)) ∈ G := (neighbor_iff_star ha).mp haN
        have hbG : ({v, b} : Finset (Fin 28)) ∈ G := (neighbor_iff_star hb).mp hbN
        simp [haG, hbG, hG]
      · have hcut : ({a, b} : Finset (Fin 28)) ∈ cutPairs N := by
          refine mem_cutPairs.mpr ⟨card_pair hab, ?_⟩
          simp [N, haN, hbN]
        have hnotG : ({a, b} : Finset (Fin 28)) ∉ G := by
          intro hG
          exact (mem_filter.mp hres).2 ⟨hG, hcut⟩
        have haG : ({v, a} : Finset (Fin 28)) ∈ G := (neighbor_iff_star ha).mp haN
        have hbG : ({v, b} : Finset (Fin 28)) ∉ G :=
          fun hbG => hbN ((neighbor_iff_star hb).mpr hbG)
        simp [haG, hbG, hnotG]
      · have hcut : ({a, b} : Finset (Fin 28)) ∈ cutPairs N := by
          refine mem_cutPairs.mpr ⟨card_pair hab, ?_⟩
          simp [N, haN, hbN]
        have hnotG : ({a, b} : Finset (Fin 28)) ∉ G := by
          intro hG
          exact (mem_filter.mp hres).2 ⟨hG, hcut⟩
        have haG : ({v, a} : Finset (Fin 28)) ∉ G :=
          fun haG => haN ((neighbor_iff_star ha).mpr haG)
        have hbG : ({v, b} : Finset (Fin 28)) ∈ G := (neighbor_iff_star hb).mp hbN
        simp [haG, hbG, hnotG]
      · have hnotcut : ({a, b} : Finset (Fin 28)) ∉ cutPairs N := by
          intro hc
          have hcutcard := (mem_cutPairs.mp hc).2
          have hNcard : ({a, b} ∩ N).card = 0 := by
            simp [N, haN, hbN]
          rw [hNcard] at hcutcard
          exact absurd hcutcard (by decide)
        have hG : ({a, b} : Finset (Fin 28)) ∈ G := by
          rcases mem_union.mp (mem_filter.mp hres).1 with hG | hc
          · exact hG
          · exact (hnotcut hc).elim
        have haG : ({v, a} : Finset (Fin 28)) ∉ G :=
          fun haG => haN ((neighbor_iff_star ha).mpr haG)
        have hbG : ({v, b} : Finset (Fin 28)) ∉ G :=
          fun hbG => hbN ((neighbor_iff_star hb).mpr hbG)
        simp [haG, hbG, hG]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, htriple⟩, hodd⟩
  · intro hodd
    have hpar := (mem_filter.mp hodd).2
    rw [hcount] at hpar
    refine mem_filter.mpr ⟨?_, ?_⟩
    · by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N
      · have haG : ({v, a} : Finset (Fin 28)) ∈ G := (neighbor_iff_star ha).mp haN
        have hbG : ({v, b} : Finset (Fin 28)) ∈ G := (neighbor_iff_star hb).mp hbN
        have hG : ({a, b} : Finset (Fin 28)) ∈ G := by
          by_contra hnot
          simp [haG, hbG, hnot] at hpar
        exact mem_union.mpr (Or.inl hG)
      · have haG : ({v, a} : Finset (Fin 28)) ∈ G := (neighbor_iff_star ha).mp haN
        have hbG : ({v, b} : Finset (Fin 28)) ∉ G :=
          fun hbG => hbN ((neighbor_iff_star hb).mpr hbG)
        have hnotG : ({a, b} : Finset (Fin 28)) ∉ G := by
          by_contra hG
          simp [haG, hbG, hG] at hpar
        have hcut : ({a, b} : Finset (Fin 28)) ∈ cutPairs N := by
          refine mem_cutPairs.mpr ⟨card_pair hab, ?_⟩
          simp [N, haN, hbN]
        exact mem_union.mpr (Or.inr hcut)
      · have haG : ({v, a} : Finset (Fin 28)) ∉ G :=
          fun haG => haN ((neighbor_iff_star ha).mpr haG)
        have hbG : ({v, b} : Finset (Fin 28)) ∈ G := (neighbor_iff_star hb).mp hbN
        have hnotG : ({a, b} : Finset (Fin 28)) ∉ G := by
          by_contra hG
          simp [haG, hbG, hG] at hpar
        have hcut : ({a, b} : Finset (Fin 28)) ∈ cutPairs N := by
          refine mem_cutPairs.mpr ⟨card_pair hab, ?_⟩
          simp [N, haN, hbN]
        exact mem_union.mpr (Or.inr hcut)
      · have haG : ({v, a} : Finset (Fin 28)) ∉ G :=
          fun haG => haN ((neighbor_iff_star ha).mpr haG)
        have hbG : ({v, b} : Finset (Fin 28)) ∉ G :=
          fun hbG => hbN ((neighbor_iff_star hb).mpr hbG)
        have hG : ({a, b} : Finset (Fin 28)) ∈ G := by
          by_contra hnot
          simp [haG, hbG, hnot] at hpar
        exact mem_union.mpr (Or.inl hG)
    · intro hboth
      by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N
      · have hcutcard := (mem_cutPairs.mp hboth.2).2
        have hNcard : ({a, b} ∩ N).card = 2 := by
          simp [N, haN, hbN, card_pair hab]
        rw [hNcard] at hcutcard
        exact absurd hcutcard (by decide)
      · have haG : ({v, a} : Finset (Fin 28)) ∈ G := (neighbor_iff_star ha).mp haN
        have hbG : ({v, b} : Finset (Fin 28)) ∉ G :=
          fun hbG => hbN ((neighbor_iff_star hb).mpr hbG)
        simp [haG, hbG, hboth.1] at hpar
      · have haG : ({v, a} : Finset (Fin 28)) ∉ G :=
          fun haG => haN ((neighbor_iff_star ha).mpr haG)
        have hbG : ({v, b} : Finset (Fin 28)) ∈ G := (neighbor_iff_star hb).mp hbN
        simp [haG, hbG, hboth.1] at hpar
      · have hcutcard := (mem_cutPairs.mp hboth.2).2
        have hNcard : ({a, b} ∩ N).card = 0 := by
          simp [N, haN, hbN]
        rw [hNcard] at hcutcard
        exact absurd hcutcard (by decide)

/-- Residual edges after toggling the neighbourhood cut of `v`. -/
def residualEdges (G : Finset (Finset (Fin 28))) (v : Fin 28) :
    Finset (Finset (Fin 28)) :=
  (toggleCut G (graphNeighbors G v)).filter fun e => v ∉ e

lemma v_isolated_after_toggle
    {G : Finset (Finset (Fin 28))} (v : Fin 28) (u : Fin 28) (hu : u ≠ v) :
    ({u, v} : Finset (Fin 28)) ∉ toggleCut G (graphNeighbors G v) := by
  intro h
  let N := graphNeighbors G v
  by_cases huN : u ∈ N
  · -- star edge was present and crosses the cut, so it is removed
    have hG : ({u, v} : Finset (Fin 28)) ∈ G := by
      have := (neighbor_iff_star hu).mp huN
      simpa [pair_swap u v] using this
    have hcut : ({u, v} : Finset (Fin 28)) ∈ cutPairs N := by
      refine mem_cutPairs.mpr ⟨card_pair hu, ?_⟩
      have : ({u, v} ∩ N) = {u} := by
        ext z; constructor
        · intro hz
          have hz' : z = u ∨ z = v := by simpa using (mem_inter.mp hz).1
          rcases hz' with hz' | hz'
          · simp [hz']
          · have hvN : v ∉ N := by
              simp [N, graphNeighbors]
            exact (hvN (hz' ▸ (mem_inter.mp hz).2)).elim
        · intro hz
          have : z = u := mem_singleton.mp hz
          subst this
          exact mem_inter.mpr ⟨by simp, huN⟩
      simp [this]
    exact (mem_filter.mp h).2 ⟨hG, hcut⟩
  · -- star edge was absent and does not cross the cut
    have hnotG : ({u, v} : Finset (Fin 28)) ∉ G := by
      intro hG
      exact huN ((neighbor_iff_star hu).mpr (by simpa [pair_swap u v] using hG))
    have hnotcut : ({u, v} : Finset (Fin 28)) ∉ cutPairs N := by
      intro hc
      have hcard := (mem_cutPairs.mp hc).2
      have : ({u, v} ∩ N) = ∅ := by
        ext z; constructor
        · intro hz
          have hzN : z ∈ N := (mem_inter.mp hz).2
          have hz' : z = u ∨ z = v := by simpa using (mem_inter.mp hz).1
          rcases hz' with hz' | hz'
          · exact (huN (hz' ▸ hzN)).elim
          · have hvN : v ∉ N := by simp [N, graphNeighbors]
            exact (hvN (hz' ▸ hzN)).elim
        · intro hz
          exact (notMem_empty z hz).elim
      simp [this] at hcard
    have hu' := mem_filter.mp h
    rcases mem_union.mp hu'.1 with hG | hc
    · exact hnotG hG
    · exact hnotcut hc

lemma toggleCut_pair_card
    {G : Finset (Finset (Fin 28))} {A : Finset (Fin 28)}
    (hG : ∀ e ∈ G, e.card = 2) {e : Finset (Fin 28)}
    (he : e ∈ toggleCut G A) : e.card = 2 :=
  toggleCut_subset_pairs hG e he

lemma residualEdges_eq_oddTriplesThrough
    {G : Finset (Finset (Fin 28))}
    (hG : ∀ e ∈ G, e.card = 2) (v : Fin 28) :
    (residualEdges G v).card = (oddTriplesThrough G v).card := by
  refine card_bij (fun e _ => insert v e) ?_ ?_ ?_
  · intro e he
    have he' := mem_filter.mp he
    have hv : v ∉ e := he'.2
    have hcard : e.card = 2 := toggleCut_pair_card hG he'.1
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    have ha : a ≠ v := fun h => hv (by simp [h])
    have hb : b ≠ v := fun h => hv (by simp [h])
    have hodd := (residual_edge_iff_odd_triple (G := G) ha hb hab).mp he'.1
    have hins : insert v ({a, b} : Finset (Fin 28)) = {v, a, b} := by
      ext z; simp
    refine mem_filter.mpr ⟨?_, by simp⟩
    rwa [hins]
  · intro e1 h1 e2 h2 heq
    have hv1 : v ∉ e1 := (mem_filter.mp h1).2
    have hv2 : v ∉ e2 := (mem_filter.mp h2).2
    have : e1 = insert v e1 \ {v} := by
      ext z; constructor
      · intro hz; exact mem_sdiff.mpr ⟨mem_insert_of_mem hz, fun h => hv1 (by
          have : z = v := mem_singleton.mp h
          exact this ▸ hz)⟩
      · intro hz
        have := (mem_sdiff.mp hz).1
        rcases mem_insert.mp this with rfl | hz'
        · exact ((mem_sdiff.mp hz).2 (by simp)).elim
        · exact hz'
    have h2' : e2 = insert v e2 \ {v} := by
      ext z; constructor
      · intro hz; exact mem_sdiff.mpr ⟨mem_insert_of_mem hz, fun h => hv2 (by
          have : z = v := mem_singleton.mp h
          exact this ▸ hz)⟩
      · intro hz
        have := (mem_sdiff.mp hz).1
        rcases mem_insert.mp this with rfl | hz'
        · exact ((mem_sdiff.mp hz).2 (by simp)).elim
        · exact hz'
    rw [this, h2', heq]
  · intro T hT
    have hT' := mem_filter.mp hT
    have hcard : T.card = 3 :=
      (mem_powersetCard.mp (mem_filter.mp hT'.1).1).2
    have hv : v ∈ T := hT'.2
    let e := T.erase v
    have hecard : e.card = 2 := by
      rw [card_erase_of_mem hv, hcard]
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hecard
    have ha : a ≠ v := by
      intro h; have : a ∈ T.erase v := by simp [e, heq]
      exact (notMem_erase v T) (h ▸ this)
    have hb : b ≠ v := by
      intro h; have : b ∈ T.erase v := by simp [e, heq]
      exact (notMem_erase v T) (h ▸ this)
    have hres : ({a, b} : Finset (Fin 28)) ∈ toggleCut G (graphNeighbors G v) := by
      apply (residual_edge_iff_odd_triple (G := G) ha hb hab).mpr
      have : ({v, a, b} : Finset (Fin 28)) = T := by
        apply eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]; exact hv
          · rw [hz]
            have : a ∈ T.erase v := by simp [e, heq]
            exact mem_of_mem_erase this
          · rw [hz]
            have : b ∈ T.erase v := by simp [e, heq]
            exact mem_of_mem_erase this
        · rw [hcard, card_triple_of_ne ha hb hab]
      rw [this]
      exact hT'.1
    refine ⟨{a, b}, ?_, ?_⟩
    · refine mem_filter.mpr ⟨hres, ?_⟩
      simp [ha.symm, hb.symm]
    · have : insert v ({a, b} : Finset (Fin 28)) = T := by
        rw [← heq]
        ext z; constructor
        · intro hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hv
          · exact mem_of_mem_erase hz
        · intro hz
          by_cases hzv : z = v
          · simp [hzv]
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hzv, hz⟩)
      exact this

/-- Changed pairs are genuine pairs. -/
lemma changedPairs_card {q : Poly (ZMod 2) (Fin 28) 3}
    {e : Finset (Fin 28)} (he : e ∈ changedPairs q) : e.card = 2 :=
  (mem_changedPairs.mp he).2

lemma pairCount_eq_edgesIn (q : Poly (ZMod 2) (Fin 28) 3)
    (V : Finset (Fin 28)) :
    pairCount q V = (edgesIn (changedPairs q) V).card := by
  rfl

/-- If `D` vanishes on singletons and triples, every odd triple is a
changed `q`-monomial, so `|G| + T ≤ flipCount`. -/
lemma changedPairs_add_oddTriples_le_flipCount
    {q : Poly (ZMod 2) (Fin 28) 3} {b : Poly (ZMod 3) (Fin 28) 3}
    (hsmall : deltaVanishesOnSmall q) :
    (changedPairs q).card + (oddTriples (changedPairs q)).card ≤
      flipCount q b := by
  have hdisj : Disjoint (changedPairs q) (oddTriples (changedPairs q)) := by
    refine disjoint_left.mpr ?_
    intro e heP heT
    have h2 : e.card = 2 := changedPairs_card heP
    have h3 : e.card = 3 :=
      (mem_powersetCard.mp (mem_filter.mp heT).1).2
    omega
  have hsub : changedPairs q ∪ oddTriples (changedPairs q) ⊆ qFlips q := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact (mem_changedPairs.mp he).1
    · have hcard : e.card = 3 :=
        (mem_powersetCard.mp (mem_filter.mp he).1).2
      have hodd : (edgesIn (changedPairs q) e).card % 2 = 1 :=
        (mem_filter.mp he).2
      have hcoeff : (deltaQ q).coeff e = 1 := by
        rw [deltaQ_triple_coeff_eq_pair_sum hsmall hcard]
        have hsum :
            ∑ s ∈ e.powersetCard 2, (deltaQ q).coeff s =
              ((e.powersetCard 2).filter fun s => s ∈ changedPairs q).card := by
          have hrew :
              ∑ s ∈ e.powersetCard 2, (deltaQ q).coeff s =
                ∑ s ∈ e.powersetCard 2,
                  (if s ∈ changedPairs q then (1 : ZMod 2) else 0) := by
            refine sum_congr rfl ?_
            intro s hs
            exact pair_coeff_eq_ite_changed (mem_powersetCard.mp hs).2
          rw [hrew, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        -- The sum is the edge count, which is odd, hence `1` in `ZMod 2`.
        have hcast :
            (((e.powersetCard 2).filter fun s => s ∈ changedPairs q).card : ZMod 2) =
              1 := by
          have hmod : ((e.powersetCard 2).filter fun s => s ∈ changedPairs q).card % 2 = 1 := by
            simpa [edgesIn] using hodd
          rw [natCast_mod_two, hmod]
          rfl
        rw [hsum]
        exact hcast
      have hmono : e ∈ monomials28 := mem_monomials28.mpr ⟨by omega, by omega⟩
      exact (mem_qFlips_iff_delta hmono).mpr (by simp [hcoeff])
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcard
  exact hcard.trans (Nat.le_add_right _ _)

/-- Summing edges over triples counts each residual edge `26` times. -/
lemma sum_edgesIn_triples
    {G : Finset (Finset (Fin 28))}
    (hG : ∀ e ∈ G, e.card = 2) :
    ∑ T ∈ (univ : Finset (Fin 28)).powersetCard 3, (edgesIn G T).card =
      26 * G.card := by
  have hswap :
      ∑ T ∈ (univ : Finset (Fin 28)).powersetCard 3, (edgesIn G T).card =
        ∑ e ∈ G, ∑ T ∈ (univ : Finset (Fin 28)).powersetCard 3,
          if e ⊆ T then 1 else 0 := by
    have hinner : ∀ T ∈ (univ : Finset (Fin 28)).powersetCard 3,
        (edgesIn G T).card =
          ∑ e ∈ G, if e ⊆ T then 1 else 0 := by
      intro T _
      unfold edgesIn
      rw [card_eq_sum_ones, sum_filter]
      -- Count pairs of `T` that lie in `G`.
      have hsub : T.powersetCard 2 ∩ G = G.filter fun e => e ⊆ T := by
        ext e
        constructor
        · intro he
          have he' := mem_inter.mp he
          exact mem_filter.mpr ⟨he'.2, (mem_powersetCard.mp he'.1).1⟩
        · intro he
          have he' := mem_filter.mp he
          refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨he'.2, hG e he'.1⟩, he'.1⟩
      -- `|T.powersetCard 2 ∩ G| = ∑_{e ∈ G} [e ⊆ T]`
      rw [← card_filter]
      -- `edgesIn` filters pairs of `T`; relate to filtering `G`.
      have : (T.powersetCard 2).filter (fun e => e ∈ G) = G.filter fun e => e ⊆ T := by
        ext e
        constructor
        · intro he
          have he' := mem_filter.mp he
          exact mem_filter.mpr ⟨he'.2, (mem_powersetCard.mp he'.1).1⟩
        · intro he
          have he' := mem_filter.mp he
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he'.2, hG e he'.1⟩, he'.1⟩
      rw [this, card_eq_sum_ones, sum_filter]
    rw [sum_congr rfl hinner, sum_comm]
  rw [hswap]
  have hcount : ∀ e ∈ G,
      ∑ T ∈ (univ : Finset (Fin 28)).powersetCard 3,
        (if e ⊆ T then 1 else 0) = 26 := by
    intro e he
    have hcard := hG e he
    -- Triples containing `e` are `insert x e` for `x ∉ e`.
    have himage :
        ((univ : Finset (Fin 28)).powersetCard 3).filter (fun T => e ⊆ T) =
          ((univ : Finset (Fin 28)) \ e).image fun x => insert x e := by
      ext T
      constructor
      · intro hT
        have hmem := mem_filter.mp hT
        have hTcard : T.card = 3 := (mem_powersetCard.mp hmem.1).2
        have heT : e ⊆ T := hmem.2
        have hdiff : (T \ e).card = 1 := by
          rw [card_sdiff_of_subset heT, hTcard, hcard]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxmem : x ∈ T \ e := by simp [hx]
        refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxmem).2⟩, ?_⟩
        apply eq_of_subset_of_card_le
        · intro z hz
          rcases mem_insert.mp hz with hz | hz
          · rw [hz]; exact (mem_sdiff.mp hxmem).1
          · exact heT hz
        · rw [hTcard, card_insert_of_notMem (mem_sdiff.mp hxmem).2, hcard]
      · intro hT
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
        have hxe : x ∉ e := (mem_sdiff.mp hx).2
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_insert _ _⟩
        rw [card_insert_of_notMem hxe, hcard]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, himage,
      card_image_of_injOn]
    · rw [card_sdiff_of_subset (subset_univ _), card_univ_fin28, hcard]
      decide
    · intro x hx y hy hxy
      have hxy' : insert x e = insert y e := hxy
      have hxe : x ∉ e := (mem_sdiff.mp hx).2
      have : x ∈ insert y e := by
        have : x ∈ insert x e := mem_insert_self _ _
        rwa [hxy'] at this
      rcases mem_insert.mp this with h | h
      · exact h
      · exact (hxe h).elim
  rw [sum_congr rfl hcount, sum_const, nsmul_eq_mul]
  simp [mul_comm]

/-- A triple with two or three edges determines a unique pair of its edges. -/
lemma card_heavy_triples_le_choose
    {G : Finset (Finset (Fin 28))}
    (hG : ∀ e ∈ G, e.card = 2) :
    (((univ : Finset (Fin 28)).powersetCard 3).filter fun T =>
        2 ≤ (edgesIn G T).card).card ≤ G.card.choose 2 := by
  -- Inject heavy triples into unordered pairs of edges.
  let heavy := ((univ : Finset (Fin 28)).powersetCard 3).filter fun T =>
    2 ≤ (edgesIn G T).card
  have hpick : ∀ T ∈ heavy, ∃ e1 ∈ edgesIn G T, ∃ e2 ∈ edgesIn G T, e1 ≠ e2 := by
    intro T hT
    have hcard : 2 ≤ (edgesIn G T).card := (mem_filter.mp hT).2
    obtain ⟨e1, he1, e2, he2, hne⟩ := one_lt_card.mp (by omega : 1 < (edgesIn G T).card)
    exact ⟨e1, he1, e2, he2, hne⟩
  -- The two edges determine the triple as the union of their endpoints.
  have hinj : ∀ T1 ∈ heavy, ∀ T2 ∈ heavy,
      (∃ e1 e2, e1 ∈ edgesIn G T1 ∧ e2 ∈ edgesIn G T1 ∧ e1 ≠ e2 ∧
        e1 ∈ edgesIn G T2 ∧ e2 ∈ edgesIn G T2) → T1 = T2 := by
    intro T1 hT1 T2 hT2 ⟨e1, e2, he11, he12, hne, he21, he22⟩
    have hsub1 : e1 ⊆ T1 := (mem_powersetCard.mp (mem_filter.mp he11).1).1
    have hsub2 : e2 ⊆ T1 := (mem_powersetCard.mp (mem_filter.mp he12).1).1
    have hsub1' : e1 ⊆ T2 := (mem_powersetCard.mp (mem_filter.mp he21).1).1
    have hsub2' : e2 ⊆ T2 := (mem_powersetCard.mp (mem_filter.mp he22).1).1
    have hcard1 : T1.card = 3 := (mem_powersetCard.mp (mem_filter.mp hT1).1).2
    have hcard2 : T2.card = 3 := (mem_powersetCard.mp (mem_filter.mp hT2).1).2
    have he1card : e1.card = 2 := hG e1 (mem_filter.mp he11).2
    have he2card : e2.card = 2 := hG e2 (mem_filter.mp he12).2
    have hunion : (e1 ∪ e2).card = 3 := by
      have hle : (e1 ∪ e2).card ≤ 3 := by
        have : e1 ∪ e2 ⊆ T1 := union_subset hsub1 hsub2
        exact (card_le_card this).trans_eq hcard1
      have hge : 3 ≤ (e1 ∪ e2).card := by
        -- Two distinct pairs cannot have union of size ≤ 2.
        by_contra hlt
        have hle2 : (e1 ∪ e2).card ≤ 2 := by omega
        have hU : e1 = e1 ∪ e2 :=
          eq_of_subset_of_card_le subset_union_left (by omega)
        have hsub : e2 ⊆ e1 := by
          intro z hz
          have hzU : z ∈ e1 ∪ e2 := mem_union_right _ hz
          rwa [← hU] at hzU
        have : e2 = e1 := eq_of_subset_of_card_le hsub (by omega)
        exact hne this.symm
      omega
    have hU1 : e1 ∪ e2 = T1 :=
      eq_of_subset_of_card_le (union_subset hsub1 hsub2) (by omega)
    have hU2 : e1 ∪ e2 = T2 :=
      eq_of_subset_of_card_le (union_subset hsub1' hsub2') (by omega)
    exact hU1.symm.trans hU2
  -- Bound by the number of pairs of edges.
  have hpairs : (G.powersetCard 2).card = G.card.choose 2 := card_powersetCard _ _
  -- Choose, for each heavy triple, one pair of its edges.
  classical
  let pick : (T : Finset (Fin 28)) → T ∈ heavy → Finset (Finset (Fin 28)) :=
    fun T hT =>
      let h := hpick T hT
      {Classical.choose h, Classical.choose (Classical.choose_spec h).2}
  have hpick_mem : ∀ T hT, pick T hT ∈ G.powersetCard 2 := by
    intro T hT
    have h := hpick T hT
    let e1 := Classical.choose h
    let he1 := (Classical.choose_spec h).1
    let e2 := Classical.choose (Classical.choose_spec h).2
    let he2 := (Classical.choose_spec (Classical.choose_spec h).2).1
    let hne := (Classical.choose_spec (Classical.choose_spec h).2).2
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro e he
      simp only [pick, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (mem_filter.mp he1).2
      · exact (mem_filter.mp he2).2
    · rw [card_pair]
      exact hne
  have hpick_inj : ∀ T1 h1 T2 h2, pick T1 h1 = pick T2 h2 → T1 = T2 := by
    intro T1 h1 T2 h2 heq
    have hp1 := hpick T1 h1
    have hp2 := hpick T2 h2
    let e1 := Classical.choose hp1
    let e2 := Classical.choose (Classical.choose_spec hp1).2
    have he1 : e1 ∈ pick T1 h1 := by simp [pick, e1]
    have he2 : e2 ∈ pick T1 h1 := by simp [pick, e2]
    have he1' : e1 ∈ pick T2 h2 := by rwa [← heq]
    have he2' : e2 ∈ pick T2 h2 := by rwa [← heq]
    -- Both chosen edges of `T1` are edges of `T2`.
    have hedge : ∀ e ∈ pick T2 h2, e ∈ edgesIn G T2 := by
      intro e he
      have hp := hpick T2 h2
      simp only [pick, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Classical.choose_spec hp).1
      · exact (Classical.choose_spec (Classical.choose_spec hp).2).1
    have hne : e1 ≠ e2 :=
      (Classical.choose_spec (Classical.choose_spec hp1).2).2
    exact hinj T1 h1 T2 h2 ⟨e1, e2,
      (Classical.choose_spec hp1).1,
      (Classical.choose_spec (Classical.choose_spec hp1).2).1,
      hne, hedge e1 he1', hedge e2 he2'⟩
  -- The image of heavy under `pick` injects into pairs of edges.
  let f : {T // T ∈ heavy} → Finset (Finset (Fin 28)) := fun T => pick T.1 T.2
  have hf : Function.Injective f := by
    intro T1 T2 h
    exact Subtype.ext (hpick_inj T1.1 T1.2 T2.1 T2.2 h)
  have himage : (univ : Finset {T // T ∈ heavy}).image f ⊆ G.powersetCard 2 := by
    intro P hP
    obtain ⟨T, _, rfl⟩ := mem_image.mp hP
    exact hpick_mem T.1 T.2
  have hcard_heavy : heavy.card = (univ : Finset {T // T ∈ heavy}).card := by
    simp
  have := card_le_card himage
  rw [card_image_of_injective _ hf, ← hcard_heavy, hpairs] at this
  exact this

lemma edgesIn_card_le_three
    {G : Finset (Finset (Fin 28))} {T : Finset (Fin 28)}
    (hT : T.card = 3) :
    (edgesIn G T).card ≤ 3 := by
  have : edgesIn G T ⊆ T.powersetCard 2 := filter_subset _ _
  have hcard := card_le_card this
  rw [card_powersetCard, hT] at hcard
  exact hcard.trans (by decide)

/-- Edge count equals odd parity plus twice the heavy indicator. -/
lemma edgesIn_eq_parity_add_heavy
    {G : Finset (Finset (Fin 28))} {T : Finset (Fin 28)}
    (hT : T.card = 3) :
    (edgesIn G T).card =
      (edgesIn G T).card % 2 + 2 * (if 2 ≤ (edgesIn G T).card then 1 else 0) := by
  have hle := edgesIn_card_le_three (G := G) hT
  interval_cases h : (edgesIn G T).card <;> simp

end Deg3LocalRigidity
end Mod6Statements
