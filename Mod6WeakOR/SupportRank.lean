import Mod6WeakOR.BiasedBarrier

open Finset
open scoped symmDiff

namespace Mod6Statements.Embedding

/-! # Binary interpolation using the size of the whole support

The sharp lower bound at size n counts the numbers below n with
fewer than k one-bits, for polynomials of degree less than k.
We define it by splitting into the even and odd numbers.
-/

def lexCount (n k : ℕ) : ℕ :=
  if n < 2 then (if k = 0 then 0 else n)
  else lexCount ((n+1)/2) k + lexCount (n/2) (k-1)
termination_by n
decreasing_by all_goals omega

@[simp] lemma prefix_empty (k : ℕ) : lexCount 0 k = 0 := by rw [lexCount]; simp

@[simp] lemma prefix_single (d : ℕ) : lexCount 1 (d+1) = 1 := by rw [lexCount]; simp

@[simp] lemma prefix_zero (n : ℕ) : lexCount n 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [lexCount]
    split
    · simp
    · rw [ih _ (by omega), show 0 - 1 = (0 : ℕ) from rfl, ih _ (by omega), add_zero]

lemma prefix_split (n k : ℕ) :
    lexCount n k = lexCount ((n+1)/2) k + lexCount (n/2) (k-1) := by
  by_cases hn : n < 2
  · interval_cases n <;> simp
  rw [lexCount, ite_eq_right hn]

lemma prefix_unit (n : ℕ) (hn : 0 < n) : lexCount n 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 2
    · rw [show n = 1 by omega]; exact prefix_single 0
    rw [prefix_split, ih _ (by omega) (by omega), show 1-1 = (0 : ℕ) from rfl,
      prefix_zero,add_zero]

lemma prefix_delta (n k : ℕ) :
    lexCount n k + lexCount (n+1) (k-1) ≤ lexCount (n+1) k + lexCount n (k-1) := by
  by_cases he : n = 0
  · subst n
    cases k with
    | zero => simp
    | succ k => cases k <;> simp
  have h := prefix_delta (n/2) k
  have h' := prefix_delta (n/2) (k-1)
  rw [prefix_split n k,prefix_split (n+1) k,prefix_split n (k-1),prefix_split (n+1) (k-1),
      show (n+1+1)/2 = n/2+1 by omega]
  rcases show (n+1)/2 = n/2 ∨ (n+1)/2 = n/2+1 by omega with hn|hn <;> rw [hn] <;> omega
termination_by n
decreasing_by all_goals omega

/-- Unequal slices can always be combined with the higher degree
assigned to the larger of the two. -/
theorem prefix_add (a b k : ℕ) (h : b ≤ a) :
    lexCount (a+b) k ≤ lexCount a k + lexCount b (k-1) := by
  by_cases he : a = b
  · subst b
    rw [prefix_split (a+a), show (a+a+1)/2 = a by omega, show (a+a)/2 = a by omega]
  by_cases hb : b = 0
  · simp [hb]
  have h1 := prefix_add ((a+1)/2) (b/2) k (by omega)
  have h2 := prefix_add (a/2) ((b+1)/2) (k-1) (by omega)
  have h3 := prefix_add ((a+1)/2) ((b+1)/2) k (by omega)
  have h4 := prefix_add (a/2) (b/2) (k-1) (by omega)
  rw [prefix_split (a+b), prefix_split a k, prefix_split b (k-1)]
  by_cases hh : (a+b+1)/2 = (a+1)/2 + (b+1)/2
  · rw [hh, show (a+b)/2 = a/2 + b/2 by omega]
    omega
  have ht := prefix_delta (b/2) (k-1)
  rw [← show (b+1)/2 = b/2+1 by omega] at ht
  rw [show (a+b+1)/2 = (a+1)/2 + b/2 by omega,
      show (a+b)/2 = a/2 + (b+1)/2 by omega]
  omega
termination_by a+b
decreasing_by all_goals omega

variable {N M d : ℕ} {A B S : Family N}

lemma LowWord.xor (ha : LowWord d A) (hb : LowWord d B) : LowWord d (A ∆ B) := by
  have he (x : Face N) : bit (A ∆ B) x = bit A x + bit B x := by
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;>
      simp [bit,mem_symmDiff,hx,hy,show (1 : ZMod 2) + 1 = 0 by decide]
  intro U V hV
  unfold mass
  simp_rw [he]
  rw [sum_add_distrib]
  exact (congrArg₂ (· + ·) (ha U V hV) (hb U V hV)).trans (zero_add _)

def gate (B : Family N) (i : Fin N) (b : Bool) : Family N :=
  B.filter fun x => decide (i ∈ x) = b

lemma gate_mass (i : Fin N) (b : Bool) (U V : Face N) (hi : i ∉ V)
    (h : mass B U V = 0) : mass (gate B i b) U V = 0 := by
  have he (W : Face N) (hw : W ∈ V.powerset) :
      (i ∈ U ∆ W) = (i ∈ U) := by
    have hn : i ∉ W := fun h => hi (mem_powerset.mp hw h)
    simp [mem_symmDiff,hn]
  by_cases hb : decide (i ∈ U) = b
  · refine Eq.trans ?_ h
    apply sum_congr rfl
    intro W hw
    simp only [bit,gate,mem_filter,he W hw,hb,and_true]
  · apply sum_eq_zero
    intro W hw
    simp only [bit,gate,mem_filter,he W hw,hb,and_false,ite_false]

lemma LowWord.gate (h : LowWord d B) (i : Fin N) (b : Bool) :
    LowWord (d+1) (Embedding.gate B i b) := by
  intro U V hv
  by_cases hi : i ∈ V
  · rw [← insert_erase hi,mass_insert _ _ _ (notMem_erase i V)]
    have ht : d < (V.erase i).card := by rw [card_erase_of_mem hi]; omega
    rw [gate_mass i b _ _ (notMem_erase i V) (h _ _ ht),
        gate_mass i b _ _ (notMem_erase i V) (h _ _ ht),zero_add]
  exact gate_mass i b _ _ hi (h _ _ (by omega))

/-- A collection of low-degree words separated by evaluations on S. -/
structure Spread (d : ℕ) (S : Family N) (W : Finset (Family N)) : Prop where
  low : ∀ A ∈ W, LowWord d A
  inj : ∀ A ∈ W, ∀ B ∈ W, (∀ x ∈ S, x ∈ A ↔ x ∈ B) → A = B

def merge (i : Fin N) (b : Bool) (p : Family N × Family N) :=
  p.1 ∆ gate p.2 i b

lemma merge_inj {i : Fin N} {b : Bool} {U V : Finset (Family N)}
    (hu : Spread (d+1) (gate S i (!b)) U) (hv : Spread d (gate S i b) V)
    {p q : Family N × Family N} (hp : p ∈ U ×ˢ V) (hq : q ∈ U ×ˢ V)
    (he : ∀ x ∈ S, x ∈ merge i b p ↔ x ∈ merge i b q) : p = q := by
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have h1 : p.1 = q.1 := by
    apply hu.inj _ hp₁ _ hq₁
    intro x hx
    obtain ⟨hs,hx⟩ := mem_filter.mp hx
    simpa only [merge,mem_symmDiff,gate,mem_filter,hx,Bool.not_eq_self,
      and_false,not_false_eq_true,and_true,false_and,or_false] using he x hs
  apply Prod.ext h1
  apply hv.inj _ hp₂ _ hq₂
  intro x hx
  obtain ⟨hs,hx⟩ := mem_filter.mp hx
  have ht := he x hs
  simp only [merge,mem_symmDiff,gate,mem_filter,hx,and_true,h1] at ht
  tauto

lemma merge_spread {i : Fin N} {b : Bool} {U V : Finset (Family N)}
    (hu : Spread (d+1) (gate S i (!b)) U) (hv : Spread d (gate S i b) V) :
    ∃ W, Spread (d+1) S W ∧ W.card = U.card * V.card := by
  refine ⟨(U ×ˢ V).image (merge i b),⟨?_,?_⟩,?_⟩
  · intro A ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    exact (hu.low _ hp₁).xor ((hv.low _ hp₂).gate i b)
  · intro A ha B hb he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact congrArg _ (merge_inj hu hv hp hq he)
  rw [card_image_of_injOn,card_product]
  intro p hp q hq he
  exact merge_inj hu hv hp hq (by rw [he]; simp)

lemma split_slices (hs : 1 < S.card) :
    ∃ i b, 0 < (gate S i b).card ∧ (gate S i b).card ≤ (gate S i (!b)).card ∧
      (gate S i (!b)).card + (gate S i b).card = S.card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
    by_contra! h
    exact hxy (Finset.ext h)
  have he : gate S i true ∪ gate S i false = S := by
    ext v
    by_cases hv : i ∈ v <;> simp [gate,hv]
  have hd : Disjoint (gate S i true) (gate S i false) := by
    apply disjoint_left.mpr
    simp [gate]
    exact fun _ _ hi _ => hi
  have hc := card_union_of_disjoint hd
  rw [he] at hc
  have hn : 0 < (gate S i true).card ∧ 0 < (gate S i false).card := by
    by_cases hh : i ∈ x
    · have h : i ∉ y := by tauto
      exact ⟨card_pos.mpr ⟨x,by simp [gate,hx,hh]⟩,card_pos.mpr ⟨y,by simp [gate,hy,h]⟩⟩
    have h : i ∈ y := by tauto
    exact ⟨card_pos.mpr ⟨y,by simp [gate,hy,h]⟩,card_pos.mpr ⟨x,by simp [gate,hx,hh]⟩⟩
  rcases le_total (gate S i false).card (gate S i true).card with h|h
  · exact ⟨i,false,hn.2,h,hc.symm⟩
  exact ⟨i,true,hn.1,h,(add_comm _ _).trans hc.symm⟩

lemma constant_spread (S : Family N) (d : ℕ) :
    ∃ W, Spread d S W ∧ 2 ^ lexCount S.card 1 ≤ W.card := by
  have hz : LowWord d (∅ : Family N) := by intro U V _; simp [mass,bit]
  by_cases hs : S.Nonempty
  · have hn : (∅ : Family N) ≠ univ := by simp
    refine ⟨{∅,univ},⟨?_,?_⟩,?_⟩
    · intro A ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hz
      simpa using hz.compl
    · intro A ha B hb he
      obtain ⟨x,hx⟩ := hs
      specialize he x hx
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
    simp [prefix_unit _ (card_pos.mpr hs),hn]
  rw [not_nonempty_iff_eq_empty.mp hs]
  exact ⟨{∅},⟨by simpa using hz,by simp⟩,by simp⟩

/-- At least this many distinct evaluations, on any set of the given size. -/
theorem rank_by_size (S : Family N) (d : ℕ) :
    ∃ W, Spread d S W ∧ 2 ^ lexCount S.card (d+1) ≤ W.card := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    by_cases hs : 1 < S.card
    · cases d with
      | zero => exact constant_spread _ _
      | succ d =>
        obtain ⟨i,b,hp,hl,he⟩ := split_slices hs
        have sub (c : Bool) (h : (gate S i c).card < S.card) : gate S i c ⊂ S :=
          ⟨filter_subset _ _, fun heq => h.not_ge (card_le_card heq)⟩
        obtain ⟨U,hu,hcu⟩ := ih _ (sub (!b) (by omega)) (d+1)
        obtain ⟨V,hv,hcv⟩ := ih _ (sub b (by omega)) d
        obtain ⟨W,hw,hcw⟩ := merge_spread hu hv
        refine ⟨W,hw,?_⟩
        rw [hcw,← he]
        apply le_trans _ (Nat.mul_le_mul hcu hcv)
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (prefix_add _ _ _ hl)
    obtain ⟨W,hw,hc⟩ := constant_spread S d
    refine ⟨W,hw,?_⟩
    rcases show S.card = 0 ∨ S.card = 1 by omega with h|h <;> simpa [h] using hc

lemma zeros_injective : Function.Injective (fun a : Code N d => zeros (decode a)) := by
  intro a b h
  change zeros (decode a) = zeros (decode b) at h
  have hc : ∀ X, (decode a).coeff X = (decode b).coeff X := by
    intro X
    induction X using Finset.strongInductionOn with
    | _ X ih =>
      have hx : X ∈ zeros (decode a) ↔ X ∈ zeros (decode b) := by rw [h]
      simp [zeros] at hx
      have he : eval (decode a) X = eval (decode b) X :=
        (by decide : ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v) _ _ hx
      unfold eval at he
      rw [← sum_erase_add _ _ (mem_powerset_self X),
          ← sum_erase_add _ (decode b).coeff (mem_powerset_self X)] at he
      have hs : ∑ Y ∈ X.powerset.erase X, (decode a).coeff Y =
          ∑ Y ∈ X.powerset.erase X, (decode b).coeff Y := by
        refine sum_congr rfl fun Y hy => ih _ ?_
        exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp hy).2,(mem_erase.mp hy).1⟩
      rw [hs] at he
      exact add_left_cancel he
  funext X
  obtain ⟨hn,_,hd⟩ := mem_slots.mp X.property
  have he : X.val ≠ ∅ ∧ X.val.card ≤ d := ⟨hn,hd⟩
  have hs := hc X.val
  simp only [decode,draw] at hs
  split at hs
  · simpa only [X.property,dite_true] using hs
  · contradiction

def badCodes (S : Family N) (d : ℕ) : Finset (Code N d) :=
  univ.filter fun a => S ⊆ zeros (decode a)

lemma bad_product {W : Finset (Family N)} (hw : Spread d S W) :
    (badCodes S d).card * W.card ≤ 2 ^ (ball N d).card := by
  let f := fun p : Code N d × Family N => zeros (decode p.1) ∆ p.2
  let F := fun p => traceOn d ∅ (f p)
  have hl (p) (hp : p ∈ badCodes S d ×ˢ W) : LowWord d (f p) :=
    (low_zeros _).xor (hw.low _ (mem_product.mp hp).2)
  have hin : Set.InjOn F ↑(badCodes S d ×ˢ W) := by
    intro p hp q hq he
    have h := trace_injective (hl _ hp) (hl _ hq) he
    have h2 : p.2 = q.2 := by
      apply hw.inj _ (mem_product.mp hp).2 _ (mem_product.mp hq).2
      intro x hx
      have he : x ∈ f p ↔ x ∈ f q := by rw [h]
      have h1 := (mem_filter.mp (mem_product.mp hp).1).2 hx
      have h2 := (mem_filter.mp (mem_product.mp hq).1).2 hx
      simp [f,mem_symmDiff,h1,h2] at he
      tauto
    apply Prod.ext _ h2
    unfold f at h
    rw [h2] at h
    exact zeros_injective (by simpa using congrArg (· ∆ q.2) h)
  have hm : Set.MapsTo F ↑(badCodes S d ×ˢ W) ↑(ball N d).powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  simpa only [card_product,card_powerset] using card_le_card_of_injOn F hm hin

theorem bad_rank (S : Family N) (d : ℕ) :
    (badCodes S d).card * 2 ^ lexCount S.card (d+1) ≤ 2 ^ (budget N d + 1) := by
  obtain ⟨W,hw,h⟩ := rank_by_size S d
  rw [← ball_count]
  exact (Nat.mul_le_mul_left _ h).trans (bad_product hw)

lemma average_trace (A : Family M) (d : ℕ) :
    ∃ U, 2^M*(traceOn d U A).card ≤ (ball M d).card*A.card := by
  have he : ∑ U : Face M, (traceOn d U A).card = (ball M d).card * A.card := by
    simp only [traceOn,card_filter]
    rw [sum_comm]
    have hin (V : Face M) : ∑ U : Face M, (if U ∆ V ∈ A then 1 else 0 : ℕ) = A.card := by
      let e : Face M ≃ Face M := ⟨(· ∆ V),(· ∆ V),
        fun _ => symmDiff_symmDiff_cancel_right _ _, fun _ => symmDiff_symmDiff_cancel_right _ _⟩
      have hx := e.sum_comp (fun U : Face M => if U ∈ A then (1 : ℕ) else 0)
      refine hx.trans ?_
      rw [← card_filter, show univ.filter (fun U => U ∈ A) = A by ext; simp]
    simp_rw [hin]
    simp
  by_contra! hn
  have ht : (∑ _U : Face M, (ball M d).card*A.card) < ∑ U : Face M, 2^M*(traceOn d U A).card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun U _ => hn U)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,he] at ht
  simp [Face,Fintype.card_finset] at ht

def lists (M d s : ℕ) : Finset (Family M) :=
  (ball M d).powerset.filter fun T => 2^M*T.card ≤ (ball M d).card*s

noncomputable def shelf (M d s : ℕ) : Finset (Family M) := by
  classical
  exact univ.filter fun A => LowWord d A ∧ A.card = s

lemma mem_shelf {s : ℕ} : A ∈ shelf N d s ↔ LowWord d A ∧ A.card = s := by
  classical
  simp [shelf]

lemma shelf_count (M d s : ℕ) :
    (shelf M d s).card ≤ 2^M * (lists M d s).card := by
  classical
  let R := lists M d s
  let code := (univ : Family M) ×ˢ R
  have h : ∀ a : ↥(shelf M d s), ∃ U,
      2^M*(traceOn d U a.val).card ≤ (ball M d).card*s :=
    fun a => by simpa only [(mem_shelf.mp a.property).2] using average_trace a.val d
  choose u hu using h
  let f : ↥(shelf M d s) → ↥code := fun a =>
    ⟨(u a, traceOn d (u a) a.val), mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), hu a⟩⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    have hh : (u a,traceOn d (u a) a.val) = (u b,traceOn d (u b) b.val) :=
      congrArg Subtype.val he
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    rw [h1] at h2
    exact Subtype.ext (trace_injective (mem_shelf.mp a.property).1
      (mem_shelf.mp b.property).1 h2)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe,show code = univ ×ˢ R from rfl, card_product,
    card_univ] at hc
  simpa [Face,Fintype.card_finset,R] using hc


lemma shelf_min (M d s : ℕ) :
    (shelf M d s).card ≤ 2^M * (lists M d (min s (2^M-s))).card := by
  rcases le_total s (2^M-s) with h|h
  · rw [min_eq_left h]; exact shelf_count _ _ _
  rw [min_eq_right h]
  apply le_trans _ (shelf_count _ _ _)
  apply card_le_card_of_injOn (·ᶜ)
  · intro A ha
    obtain ⟨hl,hc⟩ := mem_shelf.mp ha
    exact mem_shelf.mpr ⟨hl.compl, by rw [card_compl,hc]; simp [Face,Fintype.card_finset]⟩
  exact compl_injective.injOn

lemma lift_inj {f : Labels N M} (hf : UsesAll f) : Function.Injective (liftPoint f) := by
  intro x y he
  ext i
  obtain ⟨j,hj⟩ := hf i
  have h : j ∈ liftPoint f x ↔ j ∈ liftPoint f y := by rw [he]
  simpa [liftPoint,hj] using h

noncomputable def images (N M d s : ℕ) : Finset (Family N) := by
  classical
  let good := univ.filter (fun f : Labels N M => UsesAll f)
  exact (shelf M d s ×ˢ good).image (fun p => p.1.image (liftPoint p.2))

lemma image_size {s : ℕ} (h : S ∈ images N M d s) : S.card = s := by
  classical
  obtain ⟨⟨A,f⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hf⟩ := mem_product.mp hp
  exact (card_image_of_injective _ (lift_inj (mem_filter.mp hf).2)).trans (mem_shelf.mp ha).2

lemma images_count (N M d s : ℕ) :
    (images N M d s).card ≤ 2^M * (lists M d (min s (2^M-s))).card * (M+1)^N := by
  classical
  unfold images
  apply card_image_le.trans
  rw [card_product]
  apply Nat.mul_le_mul (shelf_min _ _ _)
  apply (card_le_card (filter_subset _ _)).trans
  simp [Labels]

def costs (N M d s : ℕ) :=
  2 * ((2^M+1)*(N+1)) * (2^M * (lists M d (min s (2^M-s))).card * (M+1)^N)

/-- Finite numerical test using the full size of each candidate support. -/
def SizeTest (N M d : ℕ) : Prop :=
  ∀ s, 2^(M-d) ≤ s → s ≤ 2^M → (3*s ≤ 2^M ∨ 2*2^M ≤ 3*s) →
    costs N M d s < 2 ^ lexCount s (d+1)

noncomputable def failures (N M d s : ℕ) : Finset (Code N d) :=
  (images N M d s).biUnion (fun S => badCodes S d)

lemma failure_bound {s : ℕ} (ht : costs N M d s < 2 ^ lexCount s (d+1)) :
    ((2^M+1)*(N+1))*(failures N M d s).card < Fintype.card (Code N d) := by
  have h : (failures N M d s).card * 2 ^ lexCount s (d+1) ≤
      (images N M d s).card * 2 ^ (budget N d+1) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro S hs
    simpa only [image_size hs] using bad_rank S d
  have hc : Fintype.card (Code N d) = 2 ^ budget N d := by
    simp [Code,ZMod.card,slots_card]
  rw [hc]
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ lexCount s (d+1))
  calc
    _ * 2 ^ lexCount s (d+1) ≤
        ((2^M+1)*(N+1)) * ((images N M d s).card * 2 ^ (budget N d+1)) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ = 2 ^ budget N d * (2 * ((2^M+1)*(N+1)) * (images N M d s).card) := by rw [pow_succ]; ring
    _ < 2 ^ budget N d * 2 ^ lexCount s (d+1) := Nat.mul_lt_mul_of_pos_left
      ((Nat.mul_le_mul_left _ (images_count N M d s)).trans_lt ht) (by positivity)

def tested (M d : ℕ) := (range (2^M+1)).filter fun s =>
  2^(M-d) ≤ s ∧ (3*s ≤ 2^M ∨ 2*2^M ≤ 3*s)

lemma union_cap {ι α : Type} [DecidableEq α] (R : Finset ι) (B : ι → Finset α)
    {p k C : ℕ} (hC : 0 < C) (hk : 0 < k) (hr : R.card ≤ k)
    (hf : ∀ i ∈ R, (k*p)*(B i).card < C) : p*(R.biUnion B).card < C := by
  have hb (i) (hi : i ∈ R) : (k*p)*(B i).card ≤ C-1 := Nat.le_pred_of_lt (hf i hi)
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt
  rw [mul_sum]
  apply (sum_le_sum hb).trans_lt
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hr).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hk)

/-- All block counts satisfying the test are covered by one polynomial. -/
lemma avoid_failures (N d : ℕ) :
    ∃ a : Code N d, ∀ M ≤ N, SizeTest N M d → ∀ s ∈ tested M d, a ∉ failures N M d s := by
  classical
  let J := (range (N+1)).filter fun M => SizeTest N M d
  let B (M) := (tested M d).biUnion (failures N M d)
  let C := Fintype.card (Code N d)
  have hc : 0 < C := Fintype.card_pos
  have hf (M) (hm : M ∈ J) : ((N+1)*1)*(B M).card < C := by
    rw [mul_one]
    apply union_cap _ _ hc (k := 2^M+1) (Nat.succ_pos _)
      ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
    intro s hs
    obtain ⟨hh,h1,h2⟩ := mem_filter.mp hs
    exact failure_bound ((mem_filter.mp hm).2 s h1 (Nat.le_of_lt_succ (mem_range.mp hh)) h2)
  have hl := union_cap J B hc (k := N+1) (Nat.succ_pos _)
    ((card_le_card (filter_subset _ _)).trans_eq (card_range _)) hf
  by_contra! he
  have hu : J.biUnion B = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨M,hm,ht,s,hs,ha⟩ := he a
    exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩,
      mem_biUnion.mpr ⟨s,hs,ha⟩⟩
  exact hl.not_ge (by rw [hu,card_univ,one_mul])

lemma low_minimum (ha : LowWord d A) (hn : A.Nonempty) : 2^(N-d) ≤ A.card := by
  obtain ⟨T,hT,hs⟩ := ha.shatters hn
  rw [← hT,← card_powerset,← shatters_iff.mp hs]
  exact card_image_le

theorem sized_density (N d : ℕ) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ M ≤ N, SizeTest N M d →
      ∀ f : Labels N M, UsesAll f →
      ∀ A : Family M, LowWord d A → A.Nonempty → A ⊆ (restricted q f)ᶜ →
        2^M < 3*A.card ∧ 3*A.card < 2*2^M := by
  classical
  obtain ⟨a,ha⟩ := avoid_failures N d
  refine ⟨decode a,?_⟩
  intro M hm ht f hf A hl hn hs
  by_contra he
  have hc : A.card ≤ 2^M := by simpa [Face,Fintype.card_finset] using card_le_univ A
  have hx : A.card ∈ tested M d := mem_filter.mpr
    ⟨mem_range.mpr (by omega),low_minimum hl hn,by omega⟩
  apply ha M hm ht A.card hx
  have hi : A.image (liftPoint f) ∈ images N M d A.card :=
    mem_image.mpr ⟨(A,f),mem_product.mpr ⟨mem_shelf.mpr ⟨hl,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,hf⟩⟩,rfl⟩
  apply mem_biUnion.mpr
  refine ⟨_,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  simpa [restricted,zeros] using hs hx

/-- A proper contained zero set and the discarded part would partition the
host zeros into two disjoint, nonempty low-degree words, each too large. -/
theorem size_no_proper_word
    (N d : ℕ) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ M ≤ N, SizeTest N M d →
      ∀ f : Labels N M, UsesAll f →
      ∀ A : Family M, LowWord d A → A.Nonempty → A ⊆ (restricted q f)ᶜ →
        A = (restricted q f)ᶜ ∧
        2^M < 3*A.card ∧ 3*A.card < 2*2^M := by
  obtain ⟨q,hq⟩ := sized_density N d
  refine ⟨q, ?_⟩
  intro M hm ht f hf A ha hn hs
  specialize hq M hm ht
  have h1 := hq f hf A ha hn hs
  refine ⟨?_,h1⟩
  let Z := (restricted q f)ᶜ
  have hz := hq f hf Z (low_restricted q f).compl (hn.mono hs) (Subset.refl _)
  by_contra hne
  have hnot : ¬ Z ⊆ A := fun h => hne (Subset.antisymm hs h)
  have hdis : Disjoint (restricted q f) A :=
    disjoint_left.mpr fun i hi hi' => mem_compl.mp (hs hi') hi
  have hl : LowWord d (Z \ A) := by
    have he : Z \ A = (restricted q f ∪ A)ᶜ := by ext; simp [Z]
    rw [he]
    exact ((low_restricted q f).union ha hdis).compl
  have h2 := hq f hf (Z \ A) hl (sdiff_nonempty.mpr hnot) sdiff_subset
  have h3 : (Z \ A).card + A.card = Z.card := card_sdiff_add_card_eq_card hs
  omega

theorem support_barrier
    (N d : ℕ) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ M ≤ N, SizeTest N M d →
      ∀ f : Labels N M, UsesAll f →
      ∀ p : Poly (ZMod 2) (Fin M) d, zeros p ⊆ (restricted q f)ᶜ →
        zeros p = (restricted q f)ᶜ ∧
        2^M < 3*(zeros p).card ∧ 3*(zeros p).card < 2*2^M := by
  obtain ⟨q,hq⟩ := size_no_proper_word N d
  refine ⟨q, fun M hm ht f hf p hs => ?_⟩
  have hn : (zeros p).Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_univ _,by simp [eval,p.coeff_eq_zero ∅ (Or.inl rfl)]⟩⟩
  exact hq M hm ht f hf _ (low_zeros p) hn hs

/-- If the test holds above K, even adaptive proper embedded words
through the origin have ternary origin degree at most K. -/
theorem proper_origin_cap {K : ℕ} (ht : ∀ M ≤ N, K < M → SizeTest N M d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ M ≤ N, ∀ f : Labels N M, UsesAll f →
      ∀ A : Family M, LowWord d A → ∅ ∈ A → A ⊂ (restricted q f)ᶜ → OriginLE A K := by
  obtain ⟨q,hq⟩ := size_no_proper_word N d
  refine ⟨q,?_⟩
  intro M hm f hf A hl hn hs
  have hM : M ≤ K := by
    by_contra! h
    have he := (hq M hm (ht M hm h) f hf A hl ⟨_,hn⟩ hs.1).1
    exact hs.2 (by rw [he])
  apply origin_le
  intro T _
  exact (card_le_univ T).trans (by simpa using hM)

/-- Even equality with the host is impossible one degree lower.
A nonconstant coordinate cuts such a word into two admissible pieces. -/
theorem support_lower (N d : ℕ) :
    ∃ q : Poly (ZMod 2) (Fin N) (d+1), ∀ M ≤ N, d < M → SizeTest N M (d+1) →
      ∀ f : Labels N M, UsesAll f → ∀ A : Family M, LowWord d A → A.Nonempty →
        ¬ A ⊆ (restricted q f)ᶜ := by
  obtain ⟨q,hq⟩ := size_no_proper_word N (d+1)
  refine ⟨q,?_⟩
  intro M hm hd ht f hf A hl hn hs
  have hc : 1 < A.card := lt_of_lt_of_le
    (Nat.one_lt_two_pow (n := M-d) (by omega)) (low_minimum hl hn)
  obtain ⟨i,b,hp,hle,_⟩ := split_slices hc
  have hg (c : Bool) (h : 0 < (gate A i c).card) :=
    (hq M hm ht f hf _ (hl.gate i c) (card_pos.mp h) ((filter_subset _ _).trans hs)).1
  have he := (hg b hp).trans (hg (!b) (hp.trans_le hle)).symm
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have hu := (mem_filter.mp hx).2
  rw [he] at hx
  have hv := (mem_filter.mp hx).2
  rw [hu] at hv
  cases b <;> contradiction

end Mod6Statements.Embedding
