import Mod6WeakOR.CutM6Sound

/-!
Completeness of the packed searches.

A sorted valid instance follows one branch of `coverUntil`, so a successful
cover places its key in the certificate list. The same instance forces
`extendB8` and `extendA1` to succeed.
-/

namespace Mod6Statements
namespace CutM6Exact

/-! ### Packing from raw labels and edges -/

def packLabs (c : Nat → Nat) (v : Nat) : Nat :=
  (List.range v).foldl (fun acc i => acc ||| ((c i &&& 3) <<< (2 * i))) 0

def packBits (e : Nat → Nat → Nat) (v : Nat) : Nat :=
  (List.range v).foldl (fun acc j =>
    (List.range j).foldl (fun acc i =>
      if e i j == 2 then acc ||| (1 <<< pairIdx i j) else acc) acc) 0

def edgeMask (e : Nat → Nat → Nat) (v : Nat) : Nat :=
  (List.range v).foldl (fun acc i =>
    if e i v == 2 then acc ||| (1 <<< i) else acc) 0

def packA (eA : Nat → Nat) (k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc ||| ((eA i &&& 3) <<< (2 * i))) 0

theorem packLabs_succ (c : Nat → Nat) (v : Nat) :
    packLabs c (v + 1) = packLabs c v ||| ((c v &&& 3) <<< (2 * v)) := by
  unfold packLabs
  rw [List.range_succ, List.foldl_append]
  simp

theorem packLabs_lt : ∀ (c : Nat → Nat) (v : Nat), v ≤ 8 → packLabs c v < 2 ^ (2 * v) := by
  intro c v
  induction v with
  | zero =>
    intro _
    simp [packLabs]
  | succ v ih =>
    intro hv
    have hlt := ih (Nat.le_of_succ_le hv)
    have hterm : (c v &&& 3) <<< (2 * v) < 2 ^ (2 * (v + 1)) := by
      rw [Nat.shiftLeft_eq]
      have hlab : c v &&& 3 < 4 :=
        Nat.and_lt_two_pow (c v) (by decide : 3 < 2 ^ 2)
      have : (c v &&& 3) * 2 ^ (2 * v) < 4 * 2 ^ (2 * v) :=
        Nat.mul_lt_mul_of_pos_right hlab (Nat.pow_pos (by decide))
      have hpow : 2 ^ (2 * (v + 1)) = 4 * 2 ^ (2 * v) := by
        rw [Nat.mul_succ, Nat.pow_add]
        ring
      omega
    have hold : packLabs c v < 2 ^ (2 * (v + 1)) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [packLabs_succ]
    exact Nat.or_lt_two_pow hold hterm

theorem testBit_packLabs : ∀ (c : Nat → Nat) (v b : Nat), v ≤ 8 → b < 2 * v →
    (packLabs c v).testBit b = (c (b / 2) &&& 3).testBit (b % 2) := by
  intro c v
  induction v with
  | zero =>
    intro b _ hb
    cases hb
  | succ v ih =>
    intro b hv hb
    rw [packLabs_succ, Nat.testBit_or]
    by_cases hbv : b < 2 * v
    · have ihb := ih b (Nat.le_of_succ_le hv) hbv
      have hshift : ((c v &&& 3) <<< (2 * v)).testBit b = false := by
        rw [Nat.testBit_shiftLeft]
        have : ¬ b ≥ 2 * v := Nat.not_le_of_gt hbv
        simp [this]
      simp [ihb, hshift]
    · have hbge : 2 * v ≤ b := Nat.le_of_not_gt hbv
      have hb2 : b < 2 * v + 2 := by omega
      have hold : (packLabs c v).testBit b = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (packLabs_lt c v (Nat.le_of_succ_le hv))
            (Nat.pow_le_pow_right (by decide) hbge))
      have hshift : ((c v &&& 3) <<< (2 * v)).testBit b =
          (c v &&& 3).testBit (b - 2 * v) := by
        rw [Nat.testBit_shiftLeft]
        simp [hbge]
      have hdiv : b / 2 = v := by omega
      have hmod : b % 2 = b - 2 * v := by omega
      simp [hold, hshift, hdiv, hmod]

theorem and_three_of_le_two {n : Nat} (hn : n ≤ 2) : n &&& 3 = n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 2
  · have h3 : (3 : Nat).testBit k = true := by
      interval_cases k <;> decide
    simp [h3]
  · have hk2 : 2 ≤ k := Nat.le_of_not_gt hk
    have h3 : (3 : Nat).testBit k = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2))
    have hnk : n.testBit k = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_le_of_lt hn
          (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)))
    simp [h3, hnk]

theorem labAt_packLabs {c : Nat → Nat} {v i : Nat} (hi : i < v) (hv : v ≤ 8)
    (hc : c i ≤ 2) : labAt (packLabs c v) i = c i := by
  have hmod : c i &&& 3 = c i := and_three_of_le_two hc
  apply Nat.eq_of_testBit_eq
  intro k
  unfold labAt
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hk : k < 2
  · have hb : 2 * i + k < 2 * v := by omega
    have henc := testBit_packLabs c v (2 * i + k) hv hb
    have hdiv : (2 * i + k) / 2 = i := by omega
    have hmodk : (2 * i + k) % 2 = k := by omega
    have h3 : (3 : Nat).testBit k = true := by
      interval_cases k <;> decide
    simp [henc, hdiv, hmodk, h3, hmod]
  · have hk2 : 2 ≤ k := Nat.le_of_not_gt hk
    have h3 : (3 : Nat).testBit k = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2))
    have hck : (c i).testBit k = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_le_of_lt hc
          (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)))
    simp [h3, hck]

theorem packBits_succ (e : Nat → Nat → Nat) (v : Nat) :
    packBits e (v + 1) =
      (List.range v).foldl (fun acc i =>
        if e i v == 2 then acc ||| (1 <<< pairIdx i v) else acc) (packBits e v) := by
  unfold packBits
  rw [List.range_succ, List.foldl_append]
  simp

theorem packBits_bound : ∀ (e : Nat → Nat → Nat) (v : Nat), v ≤ 8 → packBits e v < 2 ^ 28 := by
  intro e v
  induction v with
  | zero =>
    intro _
    simp [packBits]
  | succ v ih =>
    intro hv
    have hv' : v ≤ 8 := Nat.le_of_succ_le hv
    have hlt := ih hv'
    have hv8 : v < 8 := by omega
    rw [packBits_succ]
    have hfold : ∀ (xs : List Nat) (acc : Nat), acc < 2 ^ 28 → (∀ i ∈ xs, i < v) →
        xs.foldl (fun acc i =>
          if e i v == 2 then acc ||| (1 <<< pairIdx i v) else acc) acc < 2 ^ 28 := by
      intro xs
      induction xs with
      | nil =>
        intro acc hacc _
        simpa using hacc
      | cons i xs ihxs =>
        intro acc hacc hmem
        have hi : i < v := hmem i (by simp)
        have hidx : pairIdx i v < 28 := pairIdx_lt hi hv8
        have hnext : (if e i v == 2 then acc ||| (1 <<< pairIdx i v) else acc) < 2 ^ 28 := by
          by_cases h : e i v == 2
          · simp [h]
            have h1 : 1 <<< pairIdx i v < 2 ^ 28 := by
              rw [Nat.shiftLeft_eq, one_mul]
              exact Nat.pow_lt_pow_right (by decide) hidx
            exact Nat.or_lt_two_pow hacc h1
          · simp [h]
            exact hacc
        exact ihxs _ hnext (fun j hj => hmem j (by simp [hj]))
    exact hfold (List.range v) (packBits e v) hlt (fun i hi => List.mem_range.mp hi)

theorem fold_edgeMask_lt (e : Nat → Nat → Nat) (t v : Nat) :
    (List.range v).foldl (fun acc i =>
      if e i t == 2 then acc ||| (1 <<< i) else acc) 0 < 2 ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : e v t = 2
    · simp [h]
      have h1 : 1 <<< v < 2 ^ (v + 1) := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self v)
      have ih' : (List.range v).foldl (fun acc i =>
          if e i t = 2 then acc ||| (1 <<< i) else acc) 0 < 2 ^ v := by
        simpa [beq_iff_eq] using ih
      exact Nat.or_lt_two_pow
        (lt_of_lt_of_le ih' (Nat.pow_le_pow_right (by decide) (Nat.le_succ v))) h1
    · simp [h]
      have ih' : (List.range v).foldl (fun acc i =>
          if e i t = 2 then acc ||| (1 <<< i) else acc) 0 < 2 ^ v := by
        simpa [beq_iff_eq] using ih
      exact lt_of_lt_of_le ih' (Nat.pow_le_pow_right (by decide) (Nat.le_succ v))

theorem edgeMask_lt' (e : Nat → Nat → Nat) (v : Nat) : edgeMask e v < 2 ^ v :=
  fold_edgeMask_lt e v v

theorem testBit_fold_edgeMask (e : Nat → Nat → Nat) (t : Nat) :
    ∀ (v i : Nat), i < v →
      ((List.range v).foldl (fun acc j =>
        if e j t == 2 then acc ||| (1 <<< j) else acc) 0).testBit i = (e i t == 2) := by
  intro v
  induction v with
  | zero =>
    intro i hi
    cases hi
  | succ v ih =>
    intro i hi
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hiv : i < v
    · have ih' := ih i hiv
      by_cases h : e v t = 2
      · simp [h, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hne : ¬ i ≥ v := Nat.not_le_of_gt hiv
        have ih'' : (List.foldl (fun acc j => if e j t = 2 then acc ||| 1 <<< j else acc) 0
            (List.range v)).testBit i = (e i t == 2) := by
          simpa [beq_iff_eq] using ih'
        simp [hne, ih'']
      · simp [h]
        have ih'' : (List.foldl (fun acc j => if e j t = 2 then acc ||| 1 <<< j else acc) 0
            (List.range v)).testBit i = (e i t == 2) := by
          simpa [beq_iff_eq] using ih'
        simp [ih'']
    · have hi' : i = v := by omega
      subst hi'
      by_cases h : e i t = 2
      · simp [h, Nat.testBit_or, Nat.testBit_shiftLeft]
      · have hne : (e i t == 2) = false := by simp [h]
        have hbit := Nat.testBit_eq_false_of_lt
          (by simpa [beq_iff_eq] using fold_edgeMask_lt e t i)
        simp [hne, hbit]

theorem testBit_edgeMask {e : Nat → Nat → Nat} {v i : Nat} (hi : i < v) :
    (edgeMask e v).testBit i = (e i v == 2) :=
  testBit_fold_edgeMask e v v i hi

/-! ### `packBits` recovers pair values -/

def setEdge (e : Nat → Nat → Nat) (v acc i : Nat) : Nat :=
  if e i v == 2 then acc ||| (1 <<< pairIdx i v) else acc

theorem setEdge_testBit_same {e : Nat → Nat → Nat} {v acc i : Nat}
    (hi : i < v) (hv : v < 8) (hacc : acc.testBit (pairIdx i v) = false) :
    (setEdge e v acc i).testBit (pairIdx i v) = (e i v == 2) := by
  unfold setEdge
  by_cases h : e i v == 2
  · simp [h, Nat.testBit_or, Nat.testBit_shiftLeft]
  · simp [h, hacc]

theorem setEdge_testBit_other {e : Nat → Nat → Nat} {v acc i i' j' : Nat}
    (hi : i < v) (hv : v < 8) (hij' : i' < j') (hj' : j' < 8)
    (hne : pairIdx i' j' ≠ pairIdx i v) :
    (setEdge e v acc i).testBit (pairIdx i' j') = acc.testBit (pairIdx i' j') := by
  unfold setEdge
  by_cases h : e i v == 2
  · simp [h, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hge : pairIdx i' j' ≥ pairIdx i v
    · have hne' : pairIdx i' j' - pairIdx i v ≠ 0 :=
        Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hge (Ne.symm hne))
      simp [hge]
      have : (1 : Nat).testBit (pairIdx i' j' - pairIdx i v) = false := by
        apply Nat.testBit_eq_false_of_lt
        exact Nat.one_lt_pow hne' (by decide)
      simp [this]
    · simp [hge]
  · simp [h]

theorem fold_setEdge_other {e : Nat → Nat → Nat} {v : Nat} (hv : v < 8) :
    ∀ (xs : List Nat) (acc : Nat) (i' j' : Nat),
      (∀ i ∈ xs, i < v) → i' < j' → j' < v →
      (xs.foldl (setEdge e v) acc).testBit (pairIdx i' j') =
        acc.testBit (pairIdx i' j') := by
  intro xs
  induction xs with
  | nil =>
    intro acc i' j' _ _ _
    rfl
  | cons i xs ih =>
    intro acc i' j' hmem hij' hj'
    have hi : i < v := hmem i (by simp)
    have hne : pairIdx i' j' ≠ pairIdx i v := by
      intro heq
      have := pairIdx_inj hij' (by omega) hi (by omega) heq
      omega
    have hstep := setEdge_testBit_other (e := e) (acc := acc) hi hv hij' (by omega) hne
    simp only [List.foldl_cons]
    rw [ih (setEdge e v acc i) i' j' (fun x hx => hmem x (by simp [hx])) hij' hj', hstep]

theorem fold_setEdge_same {e : Nat → Nat → Nat} {v : Nat} (hv : v < 8) :
    ∀ (xs : List Nat) (acc : Nat) (i : Nat),
      (∀ x ∈ xs, x < v) → xs.Nodup → i ∈ xs →
      acc.testBit (pairIdx i v) = false →
      (∀ x ∈ xs, x ≠ i → acc.testBit (pairIdx x v) = false) →
      (xs.foldl (setEdge e v) acc).testBit (pairIdx i v) = (e i v == 2) := by
  intro xs
  induction xs with
  | nil =>
    intro acc i _ _ hi
    cases hi
  | cons x xs ih =>
    intro acc i hmem hnodup hi hacc hrest
    have hx : x < v := hmem x (by simp)
    have hnodup' : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnodup).1
    by_cases hix : i = x
    · subst hix
      have hset := setEdge_testBit_same (e := e) (acc := acc) hx hv hacc
      -- later updates do not touch pairIdx i v, because later indices differ
      have hkeep : ∀ (ys : List Nat) (acc' : Nat),
          (∀ y ∈ ys, y < v) → i ∉ ys →
          (ys.foldl (setEdge e v) acc').testBit (pairIdx i v) =
            acc'.testBit (pairIdx i v) := by
        intro ys
        induction ys with
        | nil =>
          intro acc' _ _
          rfl
        | cons y ys ihy =>
          intro acc' hys hnin
          have hy : y < v := hys y (by simp)
          have hne : pairIdx i v ≠ pairIdx y v := by
            intro heq
            have := pairIdx_inj hx (by omega) hy (by omega) heq
            exact hnin (by simp [this.1])
          simp only [List.foldl_cons]
          rw [ihy (setEdge e v acc' y) (fun z hz => hys z (by simp [hz]))
            (fun hmem' => hnin (List.mem_cons_of_mem y hmem'))]
          exact setEdge_testBit_other (e := e) (acc := acc') hy hv hx (by omega) hne
      simp only [List.foldl_cons]
      rw [hkeep xs (setEdge e v acc i) (fun y hy => hmem y (by simp [hy])) hxnot, hset]
    · have hi' : i ∈ xs := by
        simp only [List.mem_cons] at hi
        exact hi.resolve_left hix
      have hi_lt : i < v := hmem i (by simp [hi])
      have hne : pairIdx i v ≠ pairIdx x v := by
        intro heq
        have := pairIdx_inj hi_lt (by omega) hx (by omega) heq
        exact hix this.1
      have hacc' : (setEdge e v acc x).testBit (pairIdx i v) = false := by
        rw [setEdge_testBit_other (e := e) (acc := acc) hx hv hi_lt (by omega) hne]
        exact hacc
      have hrest' : ∀ y ∈ xs, y ≠ i →
          (setEdge e v acc x).testBit (pairIdx y v) = false := by
        intro y hy hyi
        have hy_lt : y < v := hmem y (by simp [hy])
        have hne' : pairIdx y v ≠ pairIdx x v := by
          intro heq
          have := pairIdx_inj hy_lt (by omega) hx (by omega) heq
          exact hxnot (this.1 ▸ hy)
        rw [setEdge_testBit_other (e := e) (acc := acc) hx hv hy_lt (by omega) hne']
        exact hrest y (by simp [hy]) hyi
      simp only [List.foldl_cons]
      exact ih (setEdge e v acc x) i (fun y hy => hmem y (by simp [hy])) hnodup' hi' hacc' hrest'

theorem range_nodup (v : Nat) : (List.range v).Nodup :=
  List.nodup_range

theorem packBits_succ' (e : Nat → Nat → Nat) (v : Nat) :
    packBits e (v + 1) = (List.range v).foldl (setEdge e v) (packBits e v) := by
  rw [packBits_succ]
  refine congrArg (fun f => (List.range v).foldl f (packBits e v)) ?_
  funext acc i
  simp [setEdge, beq_iff_eq]

/-- Pairs whose larger endpoint is still at least `v` are absent from the
packing of the first `v` vertices. -/
theorem packBits_unset_high : ∀ (e : Nat → Nat → Nat) (v : Nat), v ≤ 8 →
    ∀ i w, i < w → v ≤ w → w < 8 →
      (packBits e v).testBit (pairIdx i w) = false := by
  intro e v
  induction v with
  | zero =>
    intro _ i w _ _ _
    simp [packBits]
  | succ v ih =>
    intro hv i w hi hw hw8
    have hv8 : v < 8 := by omega
    have ihv : v ≤ 8 := Nat.le_of_succ_le hv
    have hwv : v ≤ w := Nat.le_of_succ_le hw
    rw [packBits_succ']
    have hkeep : ∀ (xs : List Nat) (acc : Nat), (∀ x ∈ xs, x < v) →
        (xs.foldl (setEdge e v) acc).testBit (pairIdx i w) = acc.testBit (pairIdx i w) := by
      intro xs
      induction xs with
      | nil =>
        intro acc _
        rfl
      | cons x xs ihx =>
        intro acc hxs
        have hx : x < v := hxs x (by simp)
        have hne : pairIdx i w ≠ pairIdx x v := by
          intro heq
          have := pairIdx_inj hi hw8 hx (by omega) heq
          omega
        simp only [List.foldl_cons]
        rw [ihx (setEdge e v acc x) (fun y hy => hxs y (by simp [hy]))]
        exact setEdge_testBit_other (e := e) (acc := acc) hx hv8 hi hw8 hne
    rw [hkeep (List.range v) (packBits e v) (fun x hx => List.mem_range.mp hx)]
    exact ih ihv i w hi hwv hw8

theorem testBit_packBits : ∀ (e : Nat → Nat → Nat) (v : Nat), v ≤ 8 →
    ∀ i j, i < j → j < v →
      (packBits e v).testBit (pairIdx i j) = (e i j == 2) := by
  intro e v
  induction v with
  | zero =>
    intro _ i j _ hj
    cases hj
  | succ v ih =>
    intro hv i j hij hj
    have hv8 : v < 8 := by omega
    have ihv : v ≤ 8 := Nat.le_of_succ_le hv
    rw [packBits_succ']
    by_cases hjv : j < v
    · rw [fold_setEdge_other hv8 (List.range v) (packBits e v) i j
        (fun x hx => List.mem_range.mp hx) hij hjv]
      exact ih ihv i j hij hjv
    · have hj' : j = v := by omega
      subst hj'
      have hi : i < j := hij
      have hfalse : (packBits e j).testBit (pairIdx i j) = false :=
        packBits_unset_high e j ihv i j hi (le_refl j) (by omega)
      have hrest : ∀ x ∈ List.range j, x ≠ i →
          (packBits e j).testBit (pairIdx x j) = false := by
        intro x hx _
        exact packBits_unset_high e j ihv x j (List.mem_range.mp hx) (le_refl j) (by omega)
      exact fold_setEdge_same hv8 (List.range j) (packBits e j) i
        (fun x hx => List.mem_range.mp hx) (range_nodup j) (List.mem_range.mpr hi)
        hfalse hrest

theorem edge_packBits {e : Nat → Nat → Nat} {v i j : Nat}
    (hv : v ≤ 8) (hij : i < j) (hj : j < v)
    (he : e i j = 1 ∨ e i j = 2) :
    edge (packBits e v) i j = e i j := by
  rw [edge_eq_ite, testBit_packBits e v hv i j hij hj]
  rcases he with h | h <;> simp [h]

theorem edge_packBits_symm {e : Nat → Nat → Nat} {v i j : Nat}
    (hv : v ≤ 8) (hi : i < v) (hj : j < v) (hne : i ≠ j)
    (he : ∀ a b, a < b → b < v → e a b = 1 ∨ e a b = 2)
    (hsym : ∀ a b, e a b = e b a) :
    edge (packBits e v) i j = e i j := by
  by_cases hij : i < j
  · exact edge_packBits hv hij hj (he i j hij hj)
  · have hji : j < i := lt_of_le_of_ne (Nat.le_of_not_gt hij) (Ne.symm hne)
    have := edge_packBits (e := e) hv hji hi (he j i hji hi)
    -- `edge` is symmetric in its vertex arguments
    have hedge : edge (packBits e v) i j = edge (packBits e v) j i := by
      simp [edge, pairIdx, min_comm, max_comm]
    rw [hedge, this, hsym]

/-! ### Raw interpolation and masks -/

def bRaw (c : Nat → Nat) (e : Nat → Nat → Nat) (S : List Nat) : Nat :=
  let k := S.length
  let cs := S.foldl (fun acc i => acc + c i) 0
  let es := S.foldl (fun acc i =>
    acc + S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0) 0
  let km2 := (k + 1) % 3
  ((es % 3) + 3 - (km2 * (cs % 3)) % 3) % 3

theorem bOn_pack {c : Nat → Nat} {e : Nat → Nat → Nat} {v : Nat} {S : List Nat}
    (hv : v ≤ 8) (hS : ∀ i ∈ S, i < v)
    (hc : ∀ i < v, c i ≤ 2)
    (he : ∀ i j, i < j → j < v → e i j = 1 ∨ e i j = 2)
    (hsym : ∀ i j, e i j = e j i) :
    bOn (packLabs c v) (packBits e v) S = bRaw c e S := by
  have hlab : ∀ i ∈ S, labAt (packLabs c v) i = c i :=
    fun i hi => labAt_packLabs (hS i hi) hv (hc i (hS i hi))
  have hedge : ∀ i ∈ S, ∀ j ∈ S, i < j → edge (packBits e v) i j = e i j :=
    fun i hi j hj hij => edge_packBits hv hij (hS j hj) (he i j hij (hS j hj))
  have hcs :
      S.foldl (fun acc i => acc + labAt (packLabs c v) i) 0 =
        S.foldl (fun acc i => acc + c i) 0 :=
    foldl_congr_mem S _ _ (fun i hi _ => by simp [hlab i hi]) _
  have hes :
      S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j =>
            if i < j then acc2 + edge (packBits e v) i j else acc2) 0) 0 =
        S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0) 0 :=
    foldl_congr_mem S _ _ (fun i hi _ => by
      congr 1
      exact foldl_congr_mem S _ _ (fun j hj _ => by
        by_cases hij : i < j
        · simp [hij, hedge i hi j hj hij]
        · simp [hij]) _) _
  simp [bOn, bRaw, hcs, hes]

def RawValid (c : Nat → Nat) (e : Nat → Nat → Nat) (v : Nat) : Prop :=
  ∀ mask < 2 ^ v, mask ≠ 0 → (vertsOf v mask).length % 2 = 0 →
    bRaw c e (vertsOf v mask) ≠ 0

theorem mem_vertsOf {n mask i : Nat} :
    i ∈ vertsOf n mask ↔ i < n ∧ bitOn mask i = true := by
  simp [vertsOf, List.mem_filter, List.mem_range]

theorem vertsOf_lt {n mask i : Nat} (h : i ∈ vertsOf n mask) : i < n :=
  (mem_vertsOf.mp h).1

theorem bitOn_eq_false_of_lt {mask i v : Nat} (hm : mask < 2 ^ v) (hi : v ≤ i) :
    bitOn mask i = false := by
  have ht : mask.testBit i = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))
  cases h : bitOn mask i
  · rfl
  · exact absurd ((bitOn_iff mask i).mp h) (by simp [ht])

theorem vertsOf_widen {n v mask : Nat} (hv : v ≤ n) (hm : mask < 2 ^ v) :
    vertsOf n mask = vertsOf v mask := by
  unfold vertsOf
  have hrange : List.range n = List.range v ++ (List.range (n - v)).map (fun k => k + v) := by
    have hn : v + (n - v) = n := Nat.add_sub_of_le hv
    rw [← hn, List.range_add]
    simp [Nat.add_comm]
  rw [hrange, List.filter_append]
  have hnil : ((List.range (n - v)).map (fun k => k + v)).filter (fun i => bitOn mask i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    have hle : v ≤ k + v := Nat.le_add_left _ _
    simp [bitOn_eq_false_of_lt hm hle]
  rw [hnil, List.append_nil]

theorem prefixValid_pack {c : Nat → Nat} {e : Nat → Nat → Nat} {v : Nat}
    (hv : v ≤ 8) (hc : ∀ i < v, c i ≤ 2)
    (he : ∀ i j, i < j → j < v → e i j = 1 ∨ e i j = 2)
    (hsym : ∀ i j, e i j = e j i)
    (hraw : RawValid c e v) :
    PrefixValid (packLabs c v) (packBits e v) v := by
  intro mask hmask hne heven
  have hS : ∀ i ∈ vertsOf v mask, i < v := fun i hi => vertsOf_lt hi
  rw [bOn_pack hv hS hc he hsym]
  exact hraw mask hmask hne heven

theorem okNew_pack {c : Nat → Nat} {e : Nat → Nat → Nat} {v : Nat}
    (hv : v + 1 ≤ 8) (hc : ∀ i < v + 1, c i ≤ 2)
    (he : ∀ i j, i < j → j < v + 1 → e i j = 1 ∨ e i j = 2)
    (hsym : ∀ i j, e i j = e j i)
    (hraw : RawValid c e (v + 1)) :
    okNew (packLabs c (v + 1)) (packBits e (v + 1)) v = true :=
  okNew_of_prefixValid (prefixValid_pack hv hc he hsym hraw)

theorem rawValid_mono {c : Nat → Nat} {e : Nat → Nat → Nat} {v t : Nat}
    (hv : v ≤ t) (ht : t ≤ 8) (hc : ∀ i < t, c i ≤ 2)
    (he : ∀ i j, i < j → j < t → e i j = 1 ∨ e i j = 2)
    (hsym : ∀ i j, e i j = e j i)
    (hraw : RawValid c e t) : RawValid c e v := by
  intro mask hmask hne heven
  have hmaskt : mask < 2 ^ t :=
    lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by decide) hv)
  have hverts : vertsOf t mask = vertsOf v mask := vertsOf_widen hv hmask
  have heven' : (vertsOf t mask).length % 2 = 0 := by simpa [hverts] using heven
  have hb := hraw mask hmaskt hne heven'
  have hS : ∀ i ∈ vertsOf t mask, i < t := fun i hi => vertsOf_lt hi
  have hSv : ∀ i ∈ vertsOf v mask, i < v := fun i hi => vertsOf_lt hi
  have hct : ∀ i < t, c i ≤ 2 := hc
  -- bRaw depends only on the listed vertices, so the two masks agree
  simpa [hverts] using hb

/-! ### Search updates match packing -/

theorem lab_update {c : Nat → Nat} {v : Nat} (hc : c v ≤ 2) :
    packLabs c v ||| (c v <<< (2 * v)) = packLabs c (v + 1) := by
  rw [packLabs_succ, and_three_of_le_two hc]

theorem edgeMask_bit {e : Nat → Nat → Nat} {v i : Nat} (hi : i < v) :
    ((edgeMask e v >>> i) &&& 1 == 1) = (e i v == 2) := by
  have ht := testBit_edgeMask (e := e) hi
  change bitOn (edgeMask e v) i = (e i v == 2)
  apply Bool.eq_iff_iff.mpr
  rw [bitOn_iff, ht]

theorem bits_update {e : Nat → Nat → Nat} {v : Nat} :
    (List.range v).foldl (fun bits i =>
      if (edgeMask e v >>> i) &&& 1 == 1 then bits ||| (1 <<< pairIdx i v) else bits)
      (packBits e v) = packBits e (v + 1) := by
  rw [packBits_succ']
  exact foldl_congr_mem (List.range v) _ _ (fun i hi _ => by
    have hi' : i < v := List.mem_range.mp hi
    have hbit := edgeMask_bit (e := e) hi'
    have hmod : ((edgeMask e v >>> i) % 2 = 1) ↔ e i v = 2 := by
      constructor
      · intro hp
        have hand : (edgeMask e v >>> i) &&& 1 = 1 := by
          rw [Nat.and_one_is_mod, hp]
        have hb : ((edgeMask e v >>> i) &&& 1 == 1) = true := by simp [hand]
        have : (e i v == 2) = true := by rw [← hbit, hb]
        exact beq_iff_eq.mp this
      · intro h2
        have hb : ((edgeMask e v >>> i) &&& 1 == 1) = true := by
          rw [hbit]
          simp [h2]
        have hand : (edgeMask e v >>> i) &&& 1 = 1 := beq_iff_eq.mp hb
        rwa [Nat.and_one_is_mod] at hand
    simp [setEdge]
    by_cases h2 : e i v = 2
    · simp [h2, hmod.mpr h2]
    · have hm : (edgeMask e v >>> i) % 2 ≠ 1 := fun hp => h2 (hmod.mp hp)
      have hm0 : (edgeMask e v >>> i) % 2 = 0 := by
        have hlt : (edgeMask e v >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      simp [h2, hm0]) _

theorem all_range_true {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) {k : Nat} (hk : k < n) : p k = true :=
  (List.all_eq_true.mp h) k (List.mem_range.mpr hk)

/-! ### Completeness of `coverUntil` -/

theorem coverUntil_complete
    (c : Nat → Nat) (e : Nat → Nat → Nat) (target : Nat) (keys : List Nat) :
    ∀ (fuel v : Nat),
      target ≤ 7 →
      v ≤ target →
      target + 1 ≤ v + fuel →
      (∀ i < target, c i ≤ 2) →
      (∀ i, i + 1 < target → c i ≤ c (i + 1)) →
      (∀ i j, i < j → j < target → e i j = 1 ∨ e i j = 2) →
      (∀ i j, e i j = e j i) →
      RawValid c e target →
      coverUntil target keys fuel v (packLabs c v) (packBits e v)
        (if v = 0 then 0 else c (v - 1)) = true →
      keyOf (packLabs c target) (packBits e target) ∈ keys := by
  intro fuel
  induction fuel with
  | zero =>
    intro v _ _ hfuel _ _ _ _ _ hcover
    simp [coverUntil] at hcover
  | succ fuel ih =>
    intro v ht hv hfuel hc hsort he hsym hraw hcover
    simp only [coverUntil] at hcover
    by_cases hvt : v = target
    · subst hvt
      simp at hcover
      exact mem_of_memKey 20 keys _ hcover
    · have hvlt : v < target := lt_of_le_of_ne hv hvt
      have hvne : (v == target) = false := by simp [hvt]
      simp [hvne, List.all_eq_true, List.mem_range] at hcover
      have hL : c v < 3 := Nat.lt_succ_of_le (hc v hvlt)
      have hprev : ¬ c v < (if v = 0 then 0 else c (v - 1)) := by
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hle : c (v - 1) ≤ c v := by
            have hs := hsort (v - 1) (by omega)
            have hsucc : v - 1 + 1 = v := Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)
            simpa [hsucc] using hs
          simpa [hv0] using Nat.not_lt.mpr hle
      have hLmem := hcover (c v) hL
      simp [hprev] at hLmem
      have heb : edgeMask e v < 2 ^ v := edgeMask_lt' e v
      have hE := hLmem (edgeMask e v) heb
      -- the chosen edge mask produces the next packed state
      have hbits :
          (List.range v).foldl (fun bits i =>
            if (edgeMask e v >>> i) &&& 1 == 1 then bits ||| (1 <<< pairIdx i v) else bits)
            (packBits e v) = packBits e (v + 1) := bits_update
      have hlabs : packLabs c v ||| (c v <<< (2 * v)) = packLabs c (v + 1) :=
        lab_update (hc v hvlt)
      have hv1 : v + 1 ≤ target := Nat.succ_le_of_lt hvlt
      have hraw' : RawValid c e (v + 1) :=
        rawValid_mono hv1 (le_trans ht (by decide))
          (fun i hi => hc i (by omega))
          (fun i j hij hj => he i j hij (by omega)) hsym hraw
      have hok : okNew (packLabs c (v + 1)) (packBits e (v + 1)) v = true :=
        okNew_pack (by omega)
          (fun i hi => hc i (by omega))
          (fun i j hij hj => he i j hij (by omega))
          hsym hraw'
      have hfold :
          (List.range v).foldl (fun bits i =>
            if (edgeMask e v >>> i) % 2 = 1 then bits ||| (1 <<< pairIdx i v) else bits)
            (packBits e v) =
          (List.range v).foldl (fun bits i =>
            if ((edgeMask e v >>> i) &&& 1 == 1) = true then bits ||| (1 <<< pairIdx i v) else bits)
            (packBits e v) :=
        foldl_congr_mem (List.range v) _ _ (fun i _ _ => by
          by_cases hp : (edgeMask e v >>> i) % 2 = 1
          · have hb : ((edgeMask e v >>> i) &&& 1 == 1) = true := by
              have : (edgeMask e v >>> i) &&& 1 = 1 := by rwa [Nat.and_one_is_mod]
              simp [this]
            simp [hp, hb]
          · have hb : ((edgeMask e v >>> i) &&& 1 == 1) = false := by
              cases hb : ((edgeMask e v >>> i) &&& 1 == 1)
              · rfl
              · have hand : (edgeMask e v >>> i) &&& 1 = 1 := beq_iff_eq.mp hb
                have : (edgeMask e v >>> i) % 2 = 1 := by rwa [← Nat.and_one_is_mod]
                exact absurd this hp
            have hp0 : (edgeMask e v >>> i) % 2 = 0 := by
              have hlt : (edgeMask e v >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
              omega
            simp [hp0, hb]) _
      simp [hlabs] at hE
      rcases hE with hbad | hgood
      · rw [hfold, hbits] at hbad
        simp [hok] at hbad
      · rw [hfold, hbits] at hgood
        have hgood' :
            coverUntil target keys fuel (v + 1) (packLabs c (v + 1)) (packBits e (v + 1)) (c v) = true :=
          hgood
        have hfuel' : target + 1 ≤ (v + 1) + fuel := by omega
        have hprev' : (if v + 1 = 0 then 0 else c (v + 1 - 1)) = c v := by simp
        have hnext :
            coverUntil target keys fuel (v + 1) (packLabs c (v + 1)) (packBits e (v + 1))
              (if v + 1 = 0 then 0 else c (v + 1 - 1)) = true := by
          simpa [hprev'] using hgood'
        exact ih (v + 1) ht hv1 hfuel' hc hsort he hsym hraw hnext

/-! ### Completeness of `extendB8` -/

theorem any_range_true {n : Nat} {p : Nat → Bool} {k : Nat}
    (hk : k < n) (hp : p k = true) : (List.range n).any p = true := by
  apply List.any_eq_true.mpr
  exact ⟨k, List.mem_range.mpr hk, hp⟩

set_option maxHeartbeats 800000

theorem extendB8_complete
    (c : Nat → Nat) (e : Nat → Nat → Nat)
    (hc : ∀ i < 8, c i ≤ 2)
    (hsort : ∀ i, i + 1 < 8 → c i ≤ c (i + 1))
    (he : ∀ i j, i < j → j < 8 → e i j = 1 ∨ e i j = 2)
    (hsym : ∀ i j, e i j = e j i)
    (hraw : RawValid c e 8) :
    extendB8 (packLabs c 7) (packBits e 7) (c 6) = true := by
  have hL : c 7 < 3 := Nat.lt_succ_of_le (hc 7 (by decide))
  have hprev : ¬ c 7 < c 6 := Nat.not_lt.mpr (hsort 6 (by decide))
  have hlabs : packLabs c 7 ||| (c 7 <<< 14) = packLabs c 8 := by
    simpa using lab_update (c := c) (v := 7) (hc 7 (by decide))
  have hbits :
      (List.range 7).foldl (fun bits i =>
        if (edgeMask e 7 >>> i) &&& 1 == 1 then bits ||| (1 <<< pairIdx i 7) else bits)
        (packBits e 7) = packBits e 8 := bits_update
  have hok : okNew (packLabs c 8) (packBits e 8) 7 = true :=
    okNew_pack (by decide) hc he hsym hraw
  have heb : edgeMask e 7 < 128 := by
    simpa using edgeMask_lt' e 7
  unfold extendB8
  apply any_range_true hL
  simp [hprev]
  refine ⟨edgeMask e 7, heb, ?_⟩
  -- the checker uses `% 2 = 1`; identify that fold with the packed update
  have hfold :
      (List.range 7).foldl (fun bits i =>
        if (edgeMask e 7 >>> i) % 2 = 1 then bits ||| (1 <<< pairIdx i 7) else bits)
        (packBits e 7) =
      (List.range 7).foldl (fun bits i =>
        if ((edgeMask e 7 >>> i) &&& 1 == 1) = true then bits ||| (1 <<< pairIdx i 7) else bits)
        (packBits e 7) :=
    foldl_congr_mem (List.range 7) _ _ (fun i _ _ => by
      by_cases hp : (edgeMask e 7 >>> i) % 2 = 1
      · have hb : ((edgeMask e 7 >>> i) &&& 1 == 1) = true := by
          have : (edgeMask e 7 >>> i) &&& 1 = 1 := by rwa [Nat.and_one_is_mod]
          simp [this]
        simp [hp, hb]
      · have hb : ((edgeMask e 7 >>> i) &&& 1 == 1) = false := by
          cases hb : ((edgeMask e 7 >>> i) &&& 1 == 1)
          · rfl
          · have hand : (edgeMask e 7 >>> i) &&& 1 = 1 := beq_iff_eq.mp hb
            have : (edgeMask e 7 >>> i) % 2 = 1 := by rwa [← Nat.and_one_is_mod]
            exact absurd this hp
        have hp0 : (edgeMask e 7 >>> i) % 2 = 0 := by
          have hlt : (edgeMask e 7 >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
          omega
        simp [hp0, hb]) _
  rw [hfold, hbits, hlabs, hok]

/-! ### `|B| = 7`, `|A| = 1` packing -/

theorem packA_succ (eA : Nat → Nat) (k : Nat) :
    packA eA (k + 1) = packA eA k ||| ((eA k &&& 3) <<< (2 * k)) := by
  unfold packA
  rw [List.range_succ, List.foldl_append]
  simp

theorem packA_lt : ∀ (eA : Nat → Nat) (k : Nat), k ≤ 7 → packA eA k < 2 ^ (2 * k) := by
  intro eA k
  induction k with
  | zero =>
    intro _
    simp [packA]
  | succ k ih =>
    intro hk
    have hlt := ih (Nat.le_of_succ_le hk)
    have hterm : (eA k &&& 3) <<< (2 * k) < 2 ^ (2 * (k + 1)) := by
      rw [Nat.shiftLeft_eq]
      have hlab : eA k &&& 3 < 4 := Nat.and_lt_two_pow _ (by decide : 3 < 2 ^ 2)
      have : (eA k &&& 3) * 2 ^ (2 * k) < 4 * 2 ^ (2 * k) :=
        Nat.mul_lt_mul_of_pos_right hlab (Nat.pow_pos (by decide))
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_succ, Nat.pow_add]; ring
      omega
    have hold : packA eA k < 2 ^ (2 * (k + 1)) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [packA_succ]
    exact Nat.or_lt_two_pow hold hterm

theorem testBit_packA : ∀ (eA : Nat → Nat) (k b : Nat), k ≤ 7 → b < 2 * k →
    (packA eA k).testBit b = (eA (b / 2) &&& 3).testBit (b % 2) := by
  intro eA k
  induction k with
  | zero =>
    intro b _ hb
    cases hb
  | succ k ih =>
    intro b hk hb
    rw [packA_succ, Nat.testBit_or]
    by_cases hbk : b < 2 * k
    · have ihb := ih b (Nat.le_of_succ_le hk) hbk
      have hshift : ((eA k &&& 3) <<< (2 * k)).testBit b = false := by
        rw [Nat.testBit_shiftLeft]
        simp [Nat.not_le_of_gt hbk]
      simp [ihb, hshift]
    · have hbge : 2 * k ≤ b := Nat.le_of_not_gt hbk
      have hold : (packA eA k).testBit b = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (packA_lt eA k (Nat.le_of_succ_le hk))
            (Nat.pow_le_pow_right (by decide) hbge))
      have hshift : ((eA k &&& 3) <<< (2 * k)).testBit b =
          (eA k &&& 3).testBit (b - 2 * k) := by
        rw [Nat.testBit_shiftLeft]; simp [hbge]
      have hdiv : b / 2 = k := by omega
      have hmod : b % 2 = b - 2 * k := by omega
      simp [hold, hshift, hdiv, hmod]

theorem edgeA_packA {eA : Nat → Nat} {k i : Nat} (hi : i < k) (hk : k ≤ 7)
    (he : eA i ≤ 2) :
    (packA eA k >>> (2 * i)) &&& 3 = eA i := by
  have hmod : eA i &&& 3 = eA i := and_three_of_le_two he
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases ht : t < 2
  · have hb : 2 * i + t < 2 * k := by omega
    have henc := testBit_packA eA k (2 * i + t) hk hb
    have hdiv : (2 * i + t) / 2 = i := by omega
    have hmd : (2 * i + t) % 2 = t := by omega
    have h3 : (3 : Nat).testBit t = true := by interval_cases t <;> decide
    simp [henc, hdiv, hmd, h3, hmod]
  · have h3 : (3 : Nat).testBit t = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt ht)))
    have hck : (eA i).testBit t = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_le_of_lt he
          (lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt ht))))
    simp [h3, hck]

def bRawA1 (c : Nat → Nat) (e : Nat → Nat → Nat) (eA : Nat → Nat) (S : List Nat) : Nat :=
  let k := S.length
  let cs := S.foldl (fun acc i => acc + c i) 0
  let es := S.foldl (fun acc i =>
    acc + S.foldl (fun acc2 j =>
      if i < j then
        acc2 + (if j = 7 then eA i else e i j)
      else acc2) 0) 0
  let km2 := (k + 1) % 3
  ((es % 3) + 3 - (km2 * (cs % 3)) % 3) % 3

theorem edgeA1_pack {e : Nat → Nat → Nat} {eA : Nat → Nat} {i j : Nat}
    (hij : i < j) (hj : j ≤ 7)
    (he : ∀ a b, a < b → b < 7 → e a b = 1 ∨ e a b = 2)
    (heA : ∀ a < 7, eA a ≤ 2) :
    edgeA1 (packBits e 7) (packA eA 7) i j =
      if j = 7 then eA i else e i j := by
  unfold edgeA1
  have hmin : min i j = i := min_eq_left (le_of_lt hij)
  have hmax : max i j = j := max_eq_right (le_of_lt hij)
  simp [hmin, hmax]
  by_cases hj7 : j = 7
  · subst hj7
    simp
    exact edgeA_packA (by omega) (by decide) (heA i (by omega))
  · have hj7' : j < 7 := by omega
    simp [hj7]
    exact edge_packBits (by decide) hij hj7' (he i j hij hj7')

theorem bOnA1_pack {c : Nat → Nat} {e : Nat → Nat → Nat} {eA : Nat → Nat} {S : List Nat}
    (hS : ∀ i ∈ S, i < 8)
    (hc : ∀ i < 8, c i ≤ 2)
    (he : ∀ i j, i < j → j < 7 → e i j = 1 ∨ e i j = 2)
    (heA : ∀ i < 7, eA i ≤ 2) :
    bOnA1 (packLabs c 8) (packBits e 7) (packA eA 7) S = bRawA1 c e eA S := by
  have hlab : ∀ i ∈ S, labAt (packLabs c 8) i = c i :=
    fun i hi => labAt_packLabs (hS i hi) (by decide) (hc i (hS i hi))
  have hcs :
      S.foldl (fun acc i => acc + labAt (packLabs c 8) i) 0 =
        S.foldl (fun acc i => acc + c i) 0 :=
    foldl_congr_mem S _ _ (fun i hi _ => by simp [hlab i hi]) _
  have hes :
      S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j =>
            if i < j then acc2 + edgeA1 (packBits e 7) (packA eA 7) i j else acc2) 0) 0 =
        S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j =>
            if i < j then acc2 + (if j = 7 then eA i else e i j) else acc2) 0) 0 :=
    foldl_congr_mem S _ _ (fun i hi _ => by
      congr 1
      exact foldl_congr_mem S _ _ (fun j hj _ => by
        by_cases hij : i < j
        · have hj8 : j ≤ 7 := Nat.le_of_lt_succ (hS j hj)
          have hedge := edgeA1_pack hij hj8 he heA
          simp [hij, hedge]
        · simp [hij]) _) _
  simp [bOnA1, bRawA1, hcs, hes]

def A1Valid (c : Nat → Nat) (e : Nat → Nat → Nat) (eA : Nat → Nat) : Prop :=
  RawValid c e 7 ∧
  (∀ i < 8, c i ≤ 2) ∧
  (∀ i j, i < j → j < 7 → e i j = 1 ∨ e i j = 2) ∧
  (∀ i < 7, eA i ≤ 2) ∧
  ∀ mask < 2 ^ 7, (vertsOf 7 mask).length % 2 = 0 →
    bRawA1 c e eA (vertsOf 7 mask ++ [7]) ≠ 0

theorem okA1New_pack {c : Nat → Nat} {e : Nat → Nat → Nat} {eA : Nat → Nat} {k : Nat}
    (hk : k ≤ 7) (hval : A1Valid c e eA) :
    okA1New (packLabs c 8) (packBits e 7) (packA eA k) k = true := by
  obtain ⟨_, hc, he, heA, hA⟩ := hval
  unfold okA1New
  refine List.all_eq_true.mpr ?_
  intro mask hmask
  have hmask' : mask < 2 ^ k := List.mem_range.mp hmask
  by_cases heven : (vertsOf k mask).length % 2 = 0
  · have hmask7 : mask < 2 ^ 7 :=
      lt_of_lt_of_le hmask' (Nat.pow_le_pow_right (by decide) hk)
    have hverts : vertsOf 7 mask = vertsOf k mask := vertsOf_widen hk hmask'
    have hb := hA mask hmask7 (by simpa [hverts] using heven)
    have hS : ∀ i ∈ vertsOf k mask ++ [7], i < 8 := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact lt_of_lt_of_le (vertsOf_lt hi) (le_trans hk (by decide))
      · decide
    have hpackA : ∀ i < k, (packA eA k >>> (2 * i)) &&& 3 = eA i :=
      fun i hi => edgeA_packA hi hk (heA i (lt_of_lt_of_le hi hk))
    -- edges used by `vertsOf k mask ++ [7]` only touch vertices `< k` and `7`
    have hedgeEq : ∀ i ∈ vertsOf k mask ++ [7], ∀ j ∈ vertsOf k mask ++ [7], i < j →
        edgeA1 (packBits e 7) (packA eA k) i j =
          edgeA1 (packBits e 7) (packA eA 7) i j := by
      intro i hi j hj hij
      by_cases hj7 : j = 7
      · subst hj7
        have hik : i < k := by
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with hi' | rfl
          · exact vertsOf_lt hi'
          · omega
        have hi7 : i < 7 := lt_of_lt_of_le hik hk
        unfold edgeA1
        have hmin : min i 7 = i := min_eq_left (by omega)
        have hmax : max i 7 = 7 := max_eq_right (by omega)
        simp [hmin, hmax, hpackA i hik, edgeA_packA (eA := eA) hi7 (by decide) (heA i hi7)]
      · unfold edgeA1
        have hmax : max i j = j := max_eq_right (le_of_lt hij)
        simp [hmax, hj7]
    have hagree :
        bOnA1 (packLabs c 8) (packBits e 7) (packA eA k) (vertsOf k mask ++ [7]) =
          bOnA1 (packLabs c 8) (packBits e 7) (packA eA 7) (vertsOf k mask ++ [7]) := by
      have hes :
          (vertsOf k mask ++ [7]).foldl (fun acc i =>
            acc + (vertsOf k mask ++ [7]).foldl (fun acc2 j =>
              if i < j then acc2 + edgeA1 (packBits e 7) (packA eA k) i j else acc2) 0) 0 =
          (vertsOf k mask ++ [7]).foldl (fun acc i =>
            acc + (vertsOf k mask ++ [7]).foldl (fun acc2 j =>
              if i < j then acc2 + edgeA1 (packBits e 7) (packA eA 7) i j else acc2) 0) 0 :=
        foldl_congr_mem _ _ _ (fun i hi _ => by
          congr 1
          exact foldl_congr_mem _ _ _ (fun j hj _ => by
            by_cases hij : i < j
            · simp [hij, hedgeEq i hi j hj hij]
            · simp [hij]) _) _
      unfold bOnA1
      rw [hes]
    have hS7 : ∀ i ∈ vertsOf 7 mask ++ [7], i < 8 := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact lt_of_lt_of_le (vertsOf_lt hi) (by decide)
      · decide
    have hb' :
        bOnA1 (packLabs c 8) (packBits e 7) (packA eA 7) (vertsOf 7 mask ++ [7]) ≠ 0 := by
      rw [bOnA1_pack hS7 hc he heA]
      exact hb
    have : bOnA1 (packLabs c 8) (packBits e 7) (packA eA k) (vertsOf k mask ++ [7]) ≠ 0 := by
      rw [hagree, ← hverts]
      exact hb'
    simp [heven, this]
  · simp [heven]

theorem packA_update {eA : Nat → Nat} {k : Nat} (hk : eA k ≤ 2) :
    packA eA k ||| (eA k <<< (2 * k)) = packA eA (k + 1) := by
  rw [packA_succ, and_three_of_le_two hk]

theorem searchA1_complete
    (c : Nat → Nat) (e : Nat → Nat → Nat) (eA : Nat → Nat)
    (hval : A1Valid c e eA) :
    ∀ (fuel i : Nat), i ≤ 7 → 8 ≤ i + fuel →
      searchA1 fuel (packLabs c 8) (packBits e 7) (packA eA i) i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi hfuel
    omega
  | succ fuel ih =>
    intro i hi hfuel
    simp only [searchA1]
    by_cases hi7 : i = 7
    · subst hi7
      simp
    · have hilt : i < 7 := lt_of_le_of_ne hi hi7
      have hvalA : eA i < 3 := Nat.lt_succ_of_le (hval.2.2.2.1 i hilt)
      simp [hi7]
      refine ⟨eA i, hvalA, ?_⟩
      have hupd : packA eA i ||| (eA i <<< (2 * i)) = packA eA (i + 1) :=
        packA_update (hval.2.2.2.1 i hilt)
      have hok : okA1New (packLabs c 8) (packBits e 7) (packA eA (i + 1)) (i + 1) = true :=
        okA1New_pack (by omega) hval
      simp [hupd, hok]
      exact ih (i + 1) (by omega) (by omega)

theorem extendA1_complete
    (c : Nat → Nat) (e : Nat → Nat → Nat) (eA : Nat → Nat)
    (hval : A1Valid c e eA) :
    extendA1 (packLabs c 7) (packBits e 7) = true := by
  have hL : c 7 < 3 := Nat.lt_succ_of_le (hval.2.1 7 (by decide))
  have hlabs : packLabs c 7 ||| (c 7 <<< 14) = packLabs c 8 := by
    simpa using lab_update (c := c) (v := 7) (hval.2.1 7 (by decide))
  have hok0 : okA1New (packLabs c 8) (packBits e 7) 0 0 = true := by
    simpa [packA] using okA1New_pack (c := c) (e := e) (eA := eA) (k := 0) (by decide) hval
  have hsearch : searchA1 8 (packLabs c 8) (packBits e 7) 0 0 = true := by
    simpa [packA] using searchA1_complete c e eA hval 8 0 (by decide) (by decide)
  unfold extendA1
  apply any_range_true hL
  simp [hlabs, hok0, hsearch]

end CutM6Exact
end Mod6Statements

